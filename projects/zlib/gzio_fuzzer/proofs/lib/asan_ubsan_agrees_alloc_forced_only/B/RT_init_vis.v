(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/RT_init_vis.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 83 of its 242 lines of code are new or changed and 63 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_init_vis.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound AsanPlanCore
  AsanPlan AsanPlanSound AsanPlanSoundSums.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface RT_state RT_rep. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import HandoffKit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_init.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Local Instance rvis_fx : PropExec.FPState := PropExec.fx0.

Lemma shreg_noseg : forall z, shreg z -> find_segment bsegs z 1 = None.
Proof.
  intros z Hs.
  unfold bsegs, Tgt_gzio_fuzzer_both.M.loaded_segments, Tgt_gzio_fuzzer_both.Tgt_gzio_fuzzer_both_loaded_segments.
  cbn [find_segment].
  unfold Tgt_gzio_fuzzer_both.Tgt_gzio_fuzzer_both_segment_000, Tgt_gzio_fuzzer_both.Tgt_gzio_fuzzer_both_segment_001,
    Tgt_gzio_fuzzer_both.Tgt_gzio_fuzzer_both_segment_002, Tgt_gzio_fuzzer_both.Tgt_gzio_fuzzer_both_segment_003.
  cbn [seg_base seg_size]. unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Hs.
  destruct Hs as [Hs|Hs];
    repeat match goal with |- context [Z.leb ?x ?y] =>
      first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]; cbn [andb] end; reflexivity.
Qed.

Definition vslice (k : list kentry) (p : expr * expr) : bool :=
  (expr_eqb (eadd (fst p) (snd p)) e_band && match xhi_each k (snd p) with Some h => Z.ltb h 4096 | None => false end
   && fact_ok k (KAlign (fst p) 4096))%bool.

Definition vis_p (A : atable) (ch : acs) (p : expr * expr) : bool :=
  let k := kn ch in
  let '(pb, pk) := split_lit (fst p) in
  let '(sb, sk, sn) := shadow_of A k (fst p) (snd p) in
  let '(bb, bk) := split_lit e_band in

  (fact_ok k (KAlign (fst p) 8) && (if flat_x k pb pk (snd p) then true else flat_xe k pb pk (snd p))
   && (if (if (if xinside k pb pk (snd p) bb bk e_bandlen then (if flat_x k bb bk e_bandlen then true else flat_xe k bb bk e_bandlen)
               else false) then true
           else vslice k p) then true
       else (if ranges_apart_x k pb pk (snd p) (ELit 0) K_LOW_SHADOW_lo (ELit (K_HIGH_SHADOW_hi - K_LOW_SHADOW_lo))
             then (if kwritable_x k k sb sk sn then true
                   else existsb (fun mp => negb (is_fog mp) && xinside k pb pk (snd p) (am_base mp) 0 (am_len mp)) (a_maps ch))
             else false)))%bool.

Definition hs_vis_ok (A : atable) (ch : acs) : bool := forallb (vis_p A ch) (a_vis ch).

Section Vis.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis Hsegtop : img_hi A = SEGTOP_A.
Hypothesis Hshoff : shadow_off A = SHB.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).

#[local] Notation M := (APS.Mr A argH E ch model FULL).

Lemma rv_know : know_ok bsegs E M (kn ch).
Proof. exact (APS.co_know _ _ _ _ _ _ _ _ _ _ _ _ HC). Qed.

Lemma rv_shadow_den : forall b n sb sk sn, shadow_of A (kn ch) b n = (sb, sk, sn) -> 0 <= estart E (SA sb sk) <= 2 ^ 64 ->
  estart E (SA sb sk) = SHB + uE E b / 8 /\ elenZ E sn = uE E n / 8.
Proof.
  intros b n sb sk sn H Hst. unfold shadow_of in H.
  destruct (split_lit (eadd (mkSrl (kn ch) b 3) (ELit (shadow_off A)))) as [sb' sk'] eqn:Hss. injection H as <- <- <-.
  assert (Usrl : forall e, bv_unsigned (edenot E (mkSrl (kn ch) e 3)) = uE E e / 8).
  { intros e. rewrite (mkSrl_denot bsegs E M (kn ch) e 3 (Z_to_bv 64 3) rv_know) by (rewrite unsigned_lit by lia; reflexivity).
    rewrite u_srl64. rewrite unsigned_lit by lia. reflexivity. }
  split; [|unfold elenZ; apply Usrl].
  pose proof (APS.split_lit_denot E _ sb' sk' Hss) as D. unfold eadd in D. rewrite mkAlu_denot in D. cbn [edenot] in D.
  apply (f_equal bv_unsigned) in D. rewrite u_add64, Usrl, !u_lit64 in D.
  pose proof (u64_range (edenot E b)) as Rb. unfold two64 in D. rewrite Hshoff in D. rewrite (Z.mod_small SHB) in D by (unfold SHB; lia).
  assert (Hb8 : 0 <= uE E b / 8 < 2 ^ 61).
  { unfold uE. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
  rewrite (Z.mod_small (uE E b / 8 + SHB)) in D by (unfold SHB; lia).
  unfold estart in *. cbn [a_base a_off] in *.
  destruct (Z.eq_dec (bv_unsigned (edenot E sb') + sk') (2 ^ 64)) as [Eq|Ne].
  - rewrite Eq, Z_mod_same_full in D. unfold SHB in D. lia.
  - rewrite Z.mod_small in D by lia. lia.
Qed.

Lemma rv_wr_present : forall sb sk sn (a : word), kwritable_x (kn ch) (kn ch) sb sk sn = true ->
  estart E (SA sb sk) <= bv_unsigned a < estart E (SA sb sk) + elenZ E sn -> shreg (bv_unsigned a) -> M a <> None.
Proof.
  intros sb sk sn a Hk Ha Hs.
  destruct (APSX.kwritable_x_sound bsegs E M (kn ch) (kn ch) sb sk sn rv_know rv_know Hk) as (W & W1 & W2).
  pose proof (W (Z.to_nat (elenZ E sn)) ltac:(rewrite Z2Nat.id by (unfold elenZ; pose proof (u64_range (edenot E sn)); lia); lia)) as Wj.
  pose proof (store_ok_wview bsegs M _ _ (Z.to_nat (bv_unsigned a - estart E (SA sb sk))) Wj ltac:(lia)) as Wi.
  rewrite unsigned_lit in Wi by lia. rewrite Z2Nat.id in Wi by lia.
  replace (estart E (SA sb sk) + (bv_unsigned a - estart E (SA sb sk))) with (bv_unsigned a) in Wi by lia.
  unfold wa in Wi. rewrite Z_to_bv_bv_unsigned in Wi. unfold wview in Wi. rewrite (shreg_noseg _ Hs) in Wi.
  destruct (M a); [discriminate | exact Wi].
Qed.

Lemma rv_case : forall p, In p (a_vis ch) -> hs_vis_ok A ch = true ->
  let b := bv_unsigned (edenot E (fst p)) in let n := bv_unsigned (edenot E (snd p)) in
  b mod 8 = 0 /\ 0 <= b /\ b + n <= 2 ^ 64
  /\ (pg_dn (bv_unsigned (vm_init_sp (m_vmmaps model)) - STACK_WIN) <= b
      \/ ((b + n <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= b)
          /\ ((forall a : word, SHB + b / 8 <= bv_unsigned a < SHB + (b + n) / 8 -> shreg (bv_unsigned a) -> M a <> None)
              \/ exists e, In e (vm_maps (m_vmmaps model)) /\ bv_unsigned (fst e) <= b /\ b + n <= bv_unsigned (fst e) + bv_unsigned (snd e)))).
Proof.
  intros p Hp HV. cbv zeta.
  pose proof rv_know as HK.
  unfold hs_vis_ok in HV. pose proof (proj1 (forallb_forall _ _) HV p Hp) as Hx.
  unfold vis_p in Hx. cbv zeta in Hx.
  destruct (split_lit (fst p)) as [pb pk] eqn:Hps.
  destruct (shadow_of A (kn ch) (fst p) (snd p)) as [[sb sk] sn] eqn:Hsh.
  destruct (split_lit e_band) as [bb bk] eqn:Hbs.
  apply andb_prop in Hx as [Hx H3]. apply andb_prop in Hx as [Hal Hfl].
  assert (HA8 : bv_unsigned (edenot E (fst p)) mod 8 = 0)
    by (pose proof (APS.fact_ok_sound bsegs E _ (kn ch) _ HK Hal) as K8; cbn [kentry_ok] in K8; lia).
  assert (Fl : 0 <= estart E (SA pb pk) /\ estart E (SA pb pk) + bv_unsigned (edenot E (snd p)) <= 2 ^ 64
               /\ estart E (SA pb pk) < 2 ^ 64)
    by (eapply APS.flat_x_or_e_sound; [exact HK | exact Hfl]).
  assert (HP : bv_unsigned (edenot E (fst p)) = estart E (SA pb pk)).
  { rewrite (APS.split_lit_denot E _ pb pk Hps). unfold estart in Fl |- *. cbn [a_base a_off] in Fl |- *.
    apply unsigned_lit. lia. }
  pose proof (u64_range (edenot E (snd p))) as Nr.
  split; [exact HA8|]. split; [lia|]. split; [lia|].
  pose proof (ri_band A nx0 LIMIT SINV argH FS0 E ch R FULL model HC) as Hb. unfold uE, APS.uE in Hb.
  assert (H3' : (((xinside (kn ch) pb pk (snd p) bb bk e_bandlen && (flat_x (kn ch) bb bk e_bandlen || flat_xe (kn ch) bb bk e_bandlen))
                  || vslice (kn ch) p)
                 || (ranges_apart_x (kn ch) pb pk (snd p) (ELit 0) K_LOW_SHADOW_lo (ELit (K_HIGH_SHADOW_hi - K_LOW_SHADOW_lo))
                     && (kwritable_x (kn ch) (kn ch) sb sk sn
                         || existsb (fun mp => negb (is_fog mp) && xinside (kn ch) pb pk (snd p) (am_base mp) 0 (am_len mp)) (a_maps ch))))%bool
                = true) by exact H3.
  apply orb_prop in H3' as [H3'|H3']; [apply orb_prop in H3' as [H3'|H3']|].
  - (* inside the stack band *)
    left. apply andb_prop in H3' as [Xi Fb].
    destruct (AX2S.xinside_sound bsegs E _ (kn ch) pb pk (snd p) bb bk e_bandlen HK Xi) as [X1 X2].
    assert (Fb' : 0 <= estart E (SA bb bk) /\ estart E (SA bb bk) + bv_unsigned (edenot E e_bandlen) <= 2 ^ 64
                  /\ estart E (SA bb bk) < 2 ^ 64)
      by (eapply APS.flat_x_or_e_sound; [exact HK | exact Fb]).
    assert (HBd : bv_unsigned (edenot E e_band) = estart E (SA bb bk)).
    { rewrite (APS.split_lit_denot E _ bb bk Hbs). unfold estart in Fb' |- *. cbn [a_base a_off] in Fb' |- *.
      apply unsigned_lit. lia. }
    assert (PG : pg_dn (bv_unsigned (vm_init_sp (m_vmmaps model)) - STACK_WIN)
                 <= bv_unsigned (vm_init_sp (m_vmmaps model)) - STACK_WIN).
    { unfold pg_dn. pose proof (Z.mul_div_le (bv_unsigned (vm_init_sp (m_vmmaps model)) - STACK_WIN) 4096 ltac:(lia)). lia. }
    unfold STACK_WIN in *. lia.
  - (* a slice that ends at the band, page aligned *)
    left. unfold vslice in H3'. apply andb_prop in H3' as [H3' K4]. apply andb_prop in H3' as [R1 R2]. apply expr_eqb_eq in R1.
    destruct (xhi_each (kn ch) (snd p)) as [h|] eqn:Hh; [|discriminate]. apply Z.ltb_lt in R2.
    assert (Nh : bv_unsigned (edenot E (snd p)) <= h) by (eapply APS.xhi_each_sound; [exact HK | exact Hh]).
    assert (HA4 : bv_unsigned (edenot E (fst p)) mod 4096 = 0)
      by (pose proof (APS.fact_ok_sound bsegs E _ (kn ch) _ HK K4) as K; cbn [kentry_ok] in K; lia).
    assert (Hbd : bv_unsigned (edenot E e_band) = (bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p))) mod 2 ^ 64).
    { rewrite <- R1. unfold eadd. rewrite mkAlu_denot. apply u_add64. }
    unfold pg_dn, STACK_WIN.
    pose proof (Z.div_mod (bv_unsigned (edenot E (fst p))) 4096 ltac:(lia)) as DB. rewrite HA4 in DB.
    pose proof (Z.div_mod (bv_unsigned (vm_init_sp (m_vmmaps model)) - 0x800000) 4096 ltac:(lia)) as DX.
    pose proof (Z.mod_pos_bound (bv_unsigned (vm_init_sp (m_vmmaps model)) - 0x800000) 4096 ltac:(lia)) as MX.
    destruct (Z.eq_dec (bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p))) (2 ^ 64)) as [Heq|Hne].
    + rewrite Heq, Z.mod_same in Hbd by lia. lia.
    + rewrite Z.mod_small in Hbd by lia. lia.
  - (* apart from both shadow regions *)
    apply andb_prop in H3' as [Ra Kx]. right. split.
    + assert (Hk0 : estart E (SA (ELit 0) K_LOW_SHADOW_lo) = K_LOW_SHADOW_lo)
        by (unfold estart; cbn [a_base a_off edenot]; rewrite (unsigned_lit 0) by lia; lia).
      assert (Hk1 : elenZ E (ELit (K_HIGH_SHADOW_hi - K_LOW_SHADOW_lo)) = K_HIGH_SHADOW_hi - K_LOW_SHADOW_lo)
        by (unfold elenZ; cbn [edenot]; apply unsigned_lit; unfold K_HIGH_SHADOW_hi, K_LOW_SHADOW_lo; lia).
      destruct (AX2S.ranges_apart_x_sound bsegs E _ (kn ch) pb pk (snd p) (ELit 0) K_LOW_SHADOW_lo
                  (ELit (K_HIGH_SHADOW_hi - K_LOW_SHADOW_lo)) HK Ra) as [C|C];
        rewrite ?Hk0, ?Hk1 in C; unfold elenZ in C; lia.
    + apply orb_prop in Kx as [KW|EX].
      * left. destruct (APSX.kwritable_x_sound bsegs E M (kn ch) (kn ch) sb sk sn rv_know rv_know KW) as (_ & W1 & W2).
        assert (Hst : 0 <= estart E (SA sb sk) <= 2 ^ 64) by (pose proof (u64_range (edenot E sn)); unfold elenZ in W2; lia).
        destruct (rv_shadow_den (fst p) (snd p) sb sk sn Hsh Hst) as [S1 S2].
        assert (D8 : (bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p))) / 8
                     = bv_unsigned (edenot E (fst p)) / 8 + bv_unsigned (edenot E (snd p)) / 8).
        { Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
          Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
        intros a Ha Hs. apply (rv_wr_present sb sk sn a KW); [|exact Hs]. rewrite S1, S2. unfold uE. lia.
      * right. apply existsb_exists in EX as (mp & Hmp & Hm). apply andb_prop in Hm as [Hnf Hxi]. apply negb_true_iff in Hnf.
        destruct (AX2S.xinside_sound bsegs E _ (kn ch) pb pk (snd p) (am_base mp) 0 (am_len mp) HK Hxi) as [X1 X2].
        assert (Hm0 : estart E (SA (am_base mp) 0) = bv_unsigned (edenot E (am_base mp))) by (unfold estart; cbn [a_base a_off]; lia).
        rewrite Hm0 in X1, X2. unfold elenZ in X2.
        exists (APS.amap_den E mp). split.
        -- eapply APS.maps_match_In; [exact (APS.co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) | exact Hmp | exact Hnf].
        -- unfold APS.amap_den. cbn [fst snd]. lia.
Qed.

Theorem rim_vis : hs_vis_ok A ch = true -> hs_shlazy_ok ch = true ->
  forall a : word, shreg (bv_unsigned a) -> page_allowedb A' (page_base a) = true ->
    bv_unsigned a < shad (pg_dn (bv_unsigned (vm_init_sp (m_vmmaps model)) - STACK_WIN)) ->
    (forall e, In e (vm_maps (m_vmmaps model)) ->
       ~ (shad (bv_unsigned (fst e)) <= bv_unsigned a < shad (bv_unsigned (fst e) + bv_unsigned (snd e)))) ->
    mH FULL model A' a <> None.
Proof.
  intros HV HL a Ha Hpa HAC HX.
  assert (Hlt : bv_unsigned a < 2 ^ 47) by (unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Ha; lia).
  assert (Hm : mH FULL model A' a = FULL a).
  { unfold mH, mrestrict, HID, mkH. rewrite Hpa. cbn [negb]. rewrite andb_false_r. cbn [orb].
    replace (2 ^ 47 <=? bv_unsigned a) with false by (symmetry; apply Z.leb_gt; exact Hlt). reflexivity. }
  rewrite Hm.
  (* E2 / E4: a tracked rw-lazy entry *)
  assert (HE : exists mp, In mp (a_maps ch) /\ am_kind mp = KRWLAZY
                          /\ bv_unsigned (edenot E (am_base mp)) <= bv_unsigned a < bv_unsigned (edenot E (am_base mp)) + bv_unsigned (edenot E (am_len mp))).
  { unfold hs_shlazy_ok in HL. apply andb_prop in HL as [H2 H4].
    assert (K : forall b l, existsb (amap_rwlazy b l) (a_maps ch) = true -> 0 <= b -> 0 <= l -> b + l < 2 ^ 64 -> b <= bv_unsigned a < b + l ->
              exists mp, In mp (a_maps ch) /\ am_kind mp = KRWLAZY
                         /\ bv_unsigned (edenot E (am_base mp)) <= bv_unsigned a < bv_unsigned (edenot E (am_base mp)) + bv_unsigned (edenot E (am_len mp))).
    { intros b l Hx Hb Hl Hbl Hab. apply existsb_exists in Hx as (mp & Hmp & Hok). unfold amap_rwlazy in Hok.
      apply andb_prop in Hok as [Hok Hk]. apply andb_prop in Hok as [Hb' Hl'].
      apply expr_eqb_eq in Hb'. apply expr_eqb_eq in Hl'. apply APS.mkind_eqb_eq in Hk.
      exists mp. split; [exact Hmp|]. split; [exact Hk|]. rewrite Hb', Hl'. cbn [edenot]. rewrite !unsigned_lit by lia. lia. }
    unfold shreg in Ha. destruct Ha as [Ha|Ha].
    - apply (K _ _ H2); unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi in *; lia.
    - apply (K _ _ H4); unfold K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *; lia. }
  destruct HE as (mp & Hmp & Hk & Hz).
  destruct (proj1 (Forall_forall _ _) (APS.co_kinds _ _ _ _ _ _ _ _ _ _ _ _ HC) mp Hmp Hk a Hz) as [Hna Hlz].
  assert (Hnf : is_fog mp = false) by (unfold is_fog, is_tok_kind; rewrite Hk; reflexivity).
  assert (Hm1 : APS.in_ivs (bv_unsigned a) (vm_maps (m_vmmaps model)) = true)
    by (eapply APS.in_ivs_maps_match; [exact (APS.co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) | exact Hmp | exact Hnf | exact Hz]).
  assert (Hsw : APS.in_sw (bv_unsigned a) = true).
  { unfold APS.in_sw. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt];
      unfold shreg, SW_LO, KHI, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *; lia. }
  destruct (APS.hid A argH E ch model a) eqn:Hh.
  { (* hidden for the certificate: lazy, not protected, hence zero *)
    rewrite (APS.co_zero _ _ _ _ _ _ _ _ _ _ _ _ HC a Hh Hm1 Hna Hlz (or_intror Hsw)). discriminate. }
  (* visible for the certificate *)
  assert (HMa : M a = FULL a) by (unfold APS.Mr, mrestrict; rewrite Hh; reflexivity).
  rewrite <- HMa.
  unfold APS.hid in Hh. apply orb_false_iff in Hh as [_ Hvis]. apply negb_false_iff in Hvis. unfold APS.vis in Hvis.
  assert (Hih : APS.in_hull A (bv_unsigned a) = false).
  { unfold APS.in_hull. apply andb_false_iff. right. apply Z.ltb_ge. rewrite Hsegtop.
    unfold shreg, SEGTOP_A, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *; lia. }
  pose proof (APS.alloc_top_cs _ _ _ _ _ _ _ _ _ _ _ _ HC) as HaC. unfold CEIL, ATOPMAX in HaC.
  assert (Hat : (alloc_top (m_vmmaps model) <=? bv_unsigned a) = false).
  { apply Z.leb_gt. unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *; lia. }
  rewrite Hih, Hat, Hm1, Hna, Hlz in Hvis. cbn [negb orb andb] in Hvis.
  pose proof (APS.cs_isp _ _ _ _ _ _ _ _ _ _ _ _ HC) as (_ & Hsp0lo & _). unfold sp_window_lo in Hsp0lo.
  set (sp0 := bv_unsigned (vm_init_sp (m_vmmaps model))) in *.
  assert (PG : sp0 - STACK_WIN - 4096 < pg_dn (sp0 - STACK_WIN)).
  { unfold pg_dn. pose proof (Z.mod_pos_bound (sp0 - STACK_WIN) 4096 ltac:(lia)). pose proof (Z.div_mod (sp0 - STACK_WIN) 4096 ltac:(lia)). lia. }
  unfold APS.in_allow in Hvis. apply orb_prop in Hvis as [Hv|Hs].
  - (* inside a visible application range: none meets the shadow span *)
    exfalso. unfold APS.in_vis in Hv. apply existsb_exists in Hv as (p & Hp & Hpz).
    apply andb_prop in Hpz as [P1 P2]. apply Z.leb_le in P1. apply Z.ltb_lt in P2. unfold APS.uE in P1, P2.
    destruct (rv_case p Hp HV) as (_ & _ & _ & [C|(C & _)]); try (change (bv_unsigned (vm_init_sp (m_vmmaps model))) with sp0 in C); unfold STACK_WIN in *;
      unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *; lia.
  - (* in the exact shadow of a visible range *)
    unfold APS.in_sh in Hs. apply existsb_exists in Hs as (p & Hp & Hpz).
    apply andb_prop in Hpz as [P1 P2]. apply Z.leb_le in P1. apply Z.ltb_lt in P2.
    unfold APS.sh_lo, APS.sh_hi, APS.uE in P1, P2. rewrite Hshoff in P1, P2.
    destruct (rv_case p Hp HV) as (Al & B0 & B1 & [C|(_ & [C|(e & He & E1 & E2)])]).
    + exfalso. change (bv_unsigned (vm_init_sp (m_vmmaps model))) with sp0 in C. unfold shad in HAC. assert (pg_dn (sp0 - STACK_WIN) / 8 <= bv_unsigned (edenot E (fst p)) / 8) by (apply Z.div_le_mono; lia). lia.
    + exact (C a ltac:(lia) Ha).
    + exfalso. apply (HX e He). unfold shad. split.
      * assert (bv_unsigned (fst e) / 8 <= bv_unsigned (edenot E (fst p)) / 8) by (apply Z.div_le_mono; lia). lia.
      * assert ((bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p))) / 8 <= (bv_unsigned (fst e) + bv_unsigned (snd e)) / 8)
          by (apply Z.div_le_mono; lia). lia.
Qed.

End Vis.
