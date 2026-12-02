(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate F_afree_tailRC to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/AsanW/F_afree_tailR.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AQConst. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKitQ. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_apoison. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_aenqueue. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_aenqueueR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_adrain. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_aput. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_tail. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_adrainR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_afreeC_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
 
Local Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof. induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto]. Qed.
Local Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof.
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Local Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ]; Stdlib.micromega.Lia.lia.
Local Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Local Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; first [left; fp_cheap8 | right; fp_find8c | right; fp_find8] | ]); apply Forall_nil.
Local Ltac transport_after_call segs m m' MU WM ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= 65536 + k * 18446744073709551616 /\ AddrAS.img_hi * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma ablk_int {rc : runConstT} : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ AddrAS.img_hi <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Ltac band_int H :=
  let k := fresh "k" H in let A := fresh "KA" H in let B := fresh "KB" H in let C := fresh "KC" H in let D := fresh "KD" H in
  let G1 := fresh "G" in let G2 := fresh "G" in
  lazymatch type of H with
  | sclr ?a ?n =>
      assert (G1 : 0 <= a) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia); assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (sclr_int a n H G1 G2) as (k & A & B & C); clear G1 G2
  | iclr ?a ?n =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | 4096 <= ?a /\ (?a + ?n <= _ \/ _ <= ?a) =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | ablk ?lo ?hi => let E := fresh "KE" H in destruct (ablk_int lo hi H) as (k & A & B & E & C & D)
  end.
Local Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.
Local Ltac clear_disj := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac rng_spq := lazymatch goal with |- rng ?R (bv_unsigned ?s) ?n => match goal with H : rng R ?lo (bv_unsigned ?sp - ?lo) |- _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub' R lo (bv_unsigned sp - lo) (bv_unsigned s) n H); reglia end end.
Local Tactic Notation "call_spq" uconstr(SPEC) :=
  lazymatch goal with
  | |- evtF _ _ _ (MS (TNode _ None (TNode _ (Some (Z_to_bv 64 (bv_unsigned ?sp + ?k))) _)) _ _ _ _ _ _) => name_sp sp k
  | |- evtF _ _ _ (MS (mkR _ (Z_to_bv 64 (bv_unsigned ?sp + ?k)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) => name_sp sp k
  end;
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) =>
      eapply evtF_cut; [ eapply SPEC | post_call segs m ];
      try (lazymatch goal with |- rng _ _ _ => first [ assumption | rng_spq | solve_rng ] end)
  end;
  unname_sp.

Section CANSEC1. Context {rc : runConstT}.

Local Lemma put_from_refill_torec_spec_case1 : forall (full : bool) (g : gqd), full = true -> g_full g = true ->
  ltac:(let T := eval cbv beta delta [F_afreeC_iface.put_from_refill_torec_stmt] in F_afreeC_iface.put_from_refill_torec_stmt in
        lazymatch T with forall (f : _) (h : _), @?B f h => let B2 := eval cbv beta in (B full g) in exact B2 end).
Proof.
  intros full g HSelU HSelF.
  
  intros until j0. cbv zeta. intros ST CEIL LO MI -> FRP FRE QK HD N AL HLO HHI HCE SH' QC NB QB QBN FST LST T0 T1 TAL DHT
    FULL SB CR CH LCH CNT NTH IXS STS HB BJ SBP B0 BL1 DTB DTL DBL DHB DHL RB DK RIMG RSTK RT RH RSH TI.
  band_int TI. pose proof (ablk_lin _ _ HLO) as (HL1 & HL2 & HL3 & HL4). unfold AIMG_HI in HL1. band_int HLO. band_lin. band_int T0.
  assert (SHB : (addr! (shad AddrAS.img_hi)) <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= (addr! LibA.Shadow.KHIGH)).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold Q_MAX in N. clear_disj. Z.div_mod_to_equations. lia. }
  assert (RUP : n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0) by (clear; unfold rup; Z.div_mod_to_equations; lia).
  assert (SHL : 0 < shlen (rup n 8) < (addr! Q_MAX)) by (generalize N RUP; clear; intros N RUP; unfold shlen; rewrite Z.shiftr_div_pow2 by lia; unfold Q_MAX in N; Z.div_mod_to_equations; lia).
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
              (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
              (lst, lst + qsz lst); (b, b + 8192);
              ((AddrAS.d__ZN6__asanL8instanceE + 0x370), (AddrAS.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAS.d__ZN6__asanL8instanceE + 0x378), (AddrAS.d__ZN6__asanL8instanceE + 0x378) + 32); (dk_glst g lst, dk_glst g lst + 8)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
   
  pose proof QK as QK0. rw_split QK0 2%nat QMX QK2. clear QK2.
  box DHT. box DTB. box DTL. box DBL. box DHB. box DHL.
  destruct BJ as [junkb BJ].
  destruct full; [destruct FULL as (NB1 & LB & NX & BSZ & L0 & L1 & LA0 & LEN0 & RL) | destruct FULL as [NB0 LST0]];
  unfold dk_glst in *; cbn [ek_pre F_afreeC_iface.dk_preC ek_b ek_nb ek_fst ek_lst ek_delta] in *;
  destruct DK as (GD & MX & GC & GNB & GQB & GFST & GLST & QB1 & GQ & GQ2 & GFULL);
  (destruct (g_full g) eqn:EGF;
   [destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9); box G5; box G6; box G7; box G8 | destruct GFULL as [GNB0 GLST0]]);
  rewrite ?GD in *; cbn [ek_pre F_afreeC_iface.dk_preC ek_b ek_nb ek_fst ek_lst ek_delta dk_glst] in *; unfold AIMG_HI in *.
  all: first [assert (QZE : qsz lst = 8192) by (apply qsz_pos; generalize L0; clear; intros; lia) | assert (QZE : qsz lst = 8) by (apply qsz_eq0; exact LST0)]; rewrite QZE in *.
  -  
    box HD. box CH. box SH'. box GLB. box LA0. box FRP.
    snapshot [(t + 80, t + 112); (t + 2128, t + 2128 + 4); (t + 2784, t + 2784 + 8); (lst, lst + 8); (b, b + 8192)]%Z MUe WMe.
    box BJ. box STS. box CR. box LB. box QC.
    box ST.
    call_spq (enqueue_from_refill_spec true t lst b RNG _ _ _ _ _ _ _
               (Z_to_bv 64 (AddrAS.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m + 0x1a4)) (Z_to_bv 64 (AddrAS.d__ZN6__asanL8instanceE + 0x2d8)) (Z_to_bv 64 (t + 80)) (Z_to_bv 64 n) a3 (Z_to_bv 64 (t + 208)) (Z_to_bv 64 hm)
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ nb fst0 qb hm n nx bsz cnt spacebeg lo maxc csz stj idxw chunks j0).
      all: [>unboxed ST| exact CEIL| lia| lia| exact MI| exact FRE| unboxed QC| lia| lia| unfold Q_BATCH_BYTES, Q_MAX in *; lia
      | lia| lia| lia| lia
      | split; [lia|]; split; [unboxed LB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try assumption; lia
      | exact SB| unboxed CR| ub CH; exact Y| exact LCH| exact CNT| exact NTH| exact IXS| unboxed STS| unfold K_BATCH_CLASS; lia| exists junkb; unboxed BJ
      | exact TI| atop_facts; lia| exact TAL| lia| unfold AIMG_HI; lia| unfold Q_BATCH_BYTES; lia
      | ub DTB; unfold Q_BATCH_BYTES; lia| ub DTL; unfold Q_BATCH_BYTES; lia| ub DBL; unfold Q_BATCH_BYTES; lia|].
    clear BJ STS CR LB QC.
    try rename MI0 into MI.
    replace (bv_unsigned sp + -144 + 64) with (bv_unsigned sp + -80) in * by lia.
    clear ST. match goal with H : stk asegs ?mm lo (bv_unsigned sp + -80) |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUe WMe ltac:(ub DHT; ub DHL; ub DHB; lia_keep3). carry CH MUe WMe ltac:(rewrite LCH; ub DTL; ub DTB; lia_keep2). carry SH' MUe WMe ltac:(lia). carry LA0 MUe WMe ltac:(rewrite LEN0; ub DTL; ub DBL; lia_keep2). carry GLB MUe WMe ltac:(ub G5; ub G7; ub G8; lia_keep3). carry FRP MUe WMe ltac:(lia). clear MUe WMe.
    rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
    step.
    step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
    step. step. step. step.
    box HD.  box PC3. box PC4. box PC5. box POST. box PC1. box STS'. box LA0.
    snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112); ((AddrAS.d__ZN6__asanL8instanceE + 0x370), (AddrAS.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAS.d__ZN6__asanL8instanceE + 0x378), (AddrAS.d__ZN6__asanL8instanceE + 0x378) + 32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
    box QC'. box GLB. box GC. box MX. box FRE. box CH.
    box ST.
    step. call_sp (drain_torec_spec true t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (nb + 1) fst0 b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
      [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX| unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia| lia
      | exact QMX| split; [lia|]; split; [unboxed GLB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try lia; ub G5; lia_keep1| exact TI| atop_facts; lia|].
    try clear ST.
    clear QC' GLB GC MX FRE CH.
    try rename MI0 into MI.
    match goal with H : stk asegs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUd WMd ltac:(ub DHT; ub G6; lia_keep2). carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry POST MUd WMd ltac:(ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2). carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). carry LA0 MUd WMd ltac:(rewrite LEN0; ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2). clear MUd WMd.
    unfold F_afreeC_iface.put_torec_post. rewrite ?QZE. unfold F_afreeC_iface.dk_postC, dk_glst. rewrite ?GD. rewrite ?EGF. cbn [ek_post ek_nb ek_fst ek_lst ek_delta ek_b]. finish.
    all: try assumption. all: try exact I. all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ => match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end). all: try (eexists; eassumption).
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
Qed.

Local Lemma put_from_refill_torec_spec_case2 : forall (full : bool) (g : gqd), full = true -> g_full g = false ->
  ltac:(let T := eval cbv beta delta [F_afreeC_iface.put_from_refill_torec_stmt] in F_afreeC_iface.put_from_refill_torec_stmt in
        lazymatch T with forall (f : _) (h : _), @?B f h => let B2 := eval cbv beta in (B full g) in exact B2 end).
Proof.
  intros full g HSelU HSelF.
  
  intros until j0. cbv zeta. intros ST CEIL LO MI -> FRP FRE QK HD N AL HLO HHI HCE SH' QC NB QB QBN FST LST T0 T1 TAL DHT
    FULL SB CR CH LCH CNT NTH IXS STS HB BJ SBP B0 BL1 DTB DTL DBL DHB DHL RB DK RIMG RSTK RT RH RSH TI.
  band_int TI. pose proof (ablk_lin _ _ HLO) as (HL1 & HL2 & HL3 & HL4). unfold AIMG_HI in HL1. band_int HLO. band_lin. band_int T0.
  assert (SHB : (addr! (shad AddrAS.img_hi)) <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= (addr! LibA.Shadow.KHIGH)).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold Q_MAX in N. clear_disj. Z.div_mod_to_equations. lia. }
  assert (RUP : n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0) by (clear; unfold rup; Z.div_mod_to_equations; lia).
  assert (SHL : 0 < shlen (rup n 8) < (addr! Q_MAX)) by (generalize N RUP; clear; intros N RUP; unfold shlen; rewrite Z.shiftr_div_pow2 by lia; unfold Q_MAX in N; Z.div_mod_to_equations; lia).
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
              (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
              (lst, lst + qsz lst); (b, b + 8192);
              ((AddrAS.d__ZN6__asanL8instanceE + 0x370), (AddrAS.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAS.d__ZN6__asanL8instanceE + 0x378), (AddrAS.d__ZN6__asanL8instanceE + 0x378) + 32); (dk_glst g lst, dk_glst g lst + 8)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
   
  pose proof QK as QK0. rw_split QK0 2%nat QMX QK2. clear QK2.
  box DHT. box DTB. box DTL. box DBL. box DHB. box DHL.
  destruct BJ as [junkb BJ].
  destruct full; [destruct FULL as (NB1 & LB & NX & BSZ & L0 & L1 & LA0 & LEN0 & RL) | destruct FULL as [NB0 LST0]];
  unfold dk_glst in *; cbn [ek_pre F_afreeC_iface.dk_preC ek_b ek_nb ek_fst ek_lst ek_delta] in *;
  destruct DK as (GD & MX & GC & GNB & GQB & GFST & GLST & QB1 & GQ & GQ2 & GFULL);
  (destruct (g_full g) eqn:EGF;
   [destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9); box G5; box G6; box G7; box G8 | destruct GFULL as [GNB0 GLST0]]);
  rewrite ?GD in *; cbn [ek_pre F_afreeC_iface.dk_preC ek_b ek_nb ek_fst ek_lst ek_delta dk_glst] in *; unfold AIMG_HI in *.
  all: first [assert (QZE : qsz lst = 8192) by (apply qsz_pos; generalize L0; clear; intros; lia) | assert (QZE : qsz lst = 8) by (apply qsz_eq0; exact LST0)]; rewrite QZE in *.
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
  -  
    box HD. box CH. box SH'. box LA0. box FRP.
    snapshot [(t + 80, t + 112); (t + 2128, t + 2128 + 4); (t + 2784, t + 2784 + 8); (lst, lst + 8); (b, b + 8192)]%Z MUe WMe.
    box BJ. box STS. box CR. box LB. box QC.
    box ST.
    call_spq (enqueue_from_refill_spec true t lst b RNG _ _ _ _ _ _ _
               (Z_to_bv 64 (AddrAS.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m + 0x1a4)) (Z_to_bv 64 (AddrAS.d__ZN6__asanL8instanceE + 0x2d8)) (Z_to_bv 64 (t + 80)) (Z_to_bv 64 n) a3 (Z_to_bv 64 (t + 208)) (Z_to_bv 64 hm)
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ nb fst0 qb hm n nx bsz cnt spacebeg lo maxc csz stj idxw chunks j0).
      all: [>unboxed ST| exact CEIL| lia| lia| exact MI| exact FRE| unboxed QC| lia| lia| unfold Q_BATCH_BYTES, Q_MAX in *; lia
      | lia| lia| lia| lia
      | split; [lia|]; split; [unboxed LB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try assumption; lia
      | exact SB| unboxed CR| ub CH; exact Y| exact LCH| exact CNT| exact NTH| exact IXS| unboxed STS| unfold K_BATCH_CLASS; lia| exists junkb; unboxed BJ
      | exact TI| atop_facts; lia| exact TAL| lia| unfold AIMG_HI; lia| unfold Q_BATCH_BYTES; lia
      | ub DTB; unfold Q_BATCH_BYTES; lia| ub DTL; unfold Q_BATCH_BYTES; lia| ub DBL; unfold Q_BATCH_BYTES; lia|].
    clear BJ STS CR LB QC.
    try rename MI0 into MI.
    replace (bv_unsigned sp + -144 + 64) with (bv_unsigned sp + -80) in * by lia.
    clear ST. match goal with H : stk asegs ?mm lo (bv_unsigned sp + -80) |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUe WMe ltac:(ub DHT; ub DHL; ub DHB; lia_keep3). carry CH MUe WMe ltac:(rewrite LCH; ub DTL; ub DTB; lia_keep2). carry SH' MUe WMe ltac:(lia). carry LA0 MUe WMe ltac:(rewrite LEN0; ub DTL; ub DBL; lia_keep2). carry FRP MUe WMe ltac:(lia). clear MUe WMe.
    rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
    step.
    step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
    step. step. step. step.
    box HD.  box PC3. box PC4. box PC5. box POST. box PC1. box STS'. box LA0.
    snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112); ((AddrAS.d__ZN6__asanL8instanceE + 0x370), (AddrAS.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAS.d__ZN6__asanL8instanceE + 0x378), (AddrAS.d__ZN6__asanL8instanceE + 0x378) + 32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
    box QC'. box GC. box MX. box FRE.
    box ST.
    step. call_sp (drain_torec_spec false t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (nb + 1) fst0 b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
      [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX| unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia| lia
      | exact QMX| exact GNB0| exact TI| atop_facts; lia| exact I|].
    try clear ST.
    clear QC' GC MX FRE.
    try rename MI0 into MI.
    match goal with H : stk asegs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUd WMd ltac:(ub DHT;  lia_keep1). carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry POST MUd WMd ltac:(ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2). carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). carry LA0 MUd WMd ltac:(rewrite LEN0; ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2). clear MUd WMd.
    unfold F_afreeC_iface.put_torec_post. rewrite ?QZE. unfold F_afreeC_iface.dk_postC, dk_glst. rewrite ?GD. rewrite ?EGF. cbn [ek_post ek_nb ek_fst ek_lst ek_delta ek_b]. finish.
    all: try assumption. all: try exact I. all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ => match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end). all: try (eexists; eassumption).
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
Qed.

Local Lemma put_from_refill_torec_spec_case3 : forall (full : bool) (g : gqd), full = false -> g_full g = true ->
  ltac:(let T := eval cbv beta delta [F_afreeC_iface.put_from_refill_torec_stmt] in F_afreeC_iface.put_from_refill_torec_stmt in
        lazymatch T with forall (f : _) (h : _), @?B f h => let B2 := eval cbv beta in (B full g) in exact B2 end).
Proof.
  intros full g HSelU HSelF.
  
  intros until j0. cbv zeta. intros ST CEIL LO MI -> FRP FRE QK HD N AL HLO HHI HCE SH' QC NB QB QBN FST LST T0 T1 TAL DHT
    FULL SB CR CH LCH CNT NTH IXS STS HB BJ SBP B0 BL1 DTB DTL DBL DHB DHL RB DK RIMG RSTK RT RH RSH TI.
  band_int TI. pose proof (ablk_lin _ _ HLO) as (HL1 & HL2 & HL3 & HL4). unfold AIMG_HI in HL1. band_int HLO. band_lin. band_int T0.
  assert (SHB : (addr! (shad AddrAS.img_hi)) <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= (addr! LibA.Shadow.KHIGH)).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold Q_MAX in N. clear_disj. Z.div_mod_to_equations. lia. }
  assert (RUP : n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0) by (clear; unfold rup; Z.div_mod_to_equations; lia).
  assert (SHL : 0 < shlen (rup n 8) < (addr! Q_MAX)) by (generalize N RUP; clear; intros N RUP; unfold shlen; rewrite Z.shiftr_div_pow2 by lia; unfold Q_MAX in N; Z.div_mod_to_equations; lia).
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
              (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
              (lst, lst + qsz lst); (b, b + 8192);
              ((AddrAS.d__ZN6__asanL8instanceE + 0x370), (AddrAS.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAS.d__ZN6__asanL8instanceE + 0x378), (AddrAS.d__ZN6__asanL8instanceE + 0x378) + 32); (dk_glst g lst, dk_glst g lst + 8)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
   
  pose proof QK as QK0. rw_split QK0 2%nat QMX QK2. clear QK2.
  box DHT. box DTB. box DTL. box DBL. box DHB. box DHL.
  destruct BJ as [junkb BJ].
  destruct full; [destruct FULL as (NB1 & LB & NX & BSZ & L0 & L1 & LA0 & LEN0 & RL) | destruct FULL as [NB0 LST0]];
  unfold dk_glst in *; cbn [ek_pre F_afreeC_iface.dk_preC ek_b ek_nb ek_fst ek_lst ek_delta] in *;
  destruct DK as (GD & MX & GC & GNB & GQB & GFST & GLST & QB1 & GQ & GQ2 & GFULL);
  (destruct (g_full g) eqn:EGF;
   [destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9); box G5; box G6; box G7; box G8 | destruct GFULL as [GNB0 GLST0]]);
  rewrite ?GD in *; cbn [ek_pre F_afreeC_iface.dk_preC ek_b ek_nb ek_fst ek_lst ek_delta dk_glst] in *; unfold AIMG_HI in *.
  all: first [assert (QZE : qsz lst = 8192) by (apply qsz_pos; generalize L0; clear; intros; lia) | assert (QZE : qsz lst = 8) by (apply qsz_eq0; exact LST0)]; rewrite QZE in *.
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
  -  
    box HD. box CH. box SH'. box GLB. box FRP.
    snapshot [(t + 80, t + 112); (t + 2128, t + 2128 + 4); (t + 2784, t + 2784 + 8); (lst, lst + 8); (b, b + 8192)]%Z MUe WMe.
    box BJ. box STS. box CR. box QC.
    box ST.
    call_spq (enqueue_from_refill_spec false t lst b RNG _ _ _ _ _ _ _
               (Z_to_bv 64 (AddrAS.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m + 0x1a4)) (Z_to_bv 64 (AddrAS.d__ZN6__asanL8instanceE + 0x2d8)) (Z_to_bv 64 (t + 80)) (Z_to_bv 64 n) a3 (Z_to_bv 64 (t + 208)) (Z_to_bv 64 hm)
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ nb fst0 qb hm n nx bsz cnt spacebeg lo maxc csz stj idxw chunks j0).
      all: [>unboxed ST| exact CEIL| lia| lia| exact MI| exact FRE| unboxed QC| lia| lia| unfold Q_BATCH_BYTES, Q_MAX in *; lia
      | lia| lia| lia| lia
      | exact NB0
      | exact SB| unboxed CR| ub CH; exact Y| exact LCH| exact CNT| exact NTH| exact IXS| unboxed STS| unfold K_BATCH_CLASS; lia| exists junkb; unboxed BJ
      | exact TI| atop_facts; lia| exact TAL| lia| unfold AIMG_HI; lia| unfold Q_BATCH_BYTES; lia
      | ub DTB; unfold Q_BATCH_BYTES; lia| ub DTL; unfold Q_BATCH_BYTES; lia| ub DBL; unfold Q_BATCH_BYTES; lia| exact I|].
    clear BJ STS CR QC.
    try rename MI0 into MI.
    replace (bv_unsigned sp + -144 + 64) with (bv_unsigned sp + -80) in * by lia.
    clear ST. match goal with H : stk asegs ?mm lo (bv_unsigned sp + -80) |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUe WMe ltac:(ub DHT; ub DHL; ub DHB; lia_keep3). carry CH MUe WMe ltac:(rewrite LCH; ub DTL; ub DTB; lia_keep2). carry SH' MUe WMe ltac:(lia). carry GLB MUe WMe ltac:(ub G5; ub G7; ub G8; lia_keep3). carry FRP MUe WMe ltac:(lia). clear MUe WMe.
    rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
    step.
    step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
    step. step. step. step.
    box HD.  box PC3. box PC4. box PC5. box PC1. box STS'.
    snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112); ((AddrAS.d__ZN6__asanL8instanceE + 0x370), (AddrAS.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAS.d__ZN6__asanL8instanceE + 0x378), (AddrAS.d__ZN6__asanL8instanceE + 0x378) + 32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
    box QC'. box GLB. box GC. box MX. box FRE. box CH.
    box ST.
    step. call_sp (drain_torec_spec true t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (nb + 1) b b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
      [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX| unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia| lia
      | exact QMX| split; [lia|]; split; [unboxed GLB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try lia; ub G5; lia_keep1| exact TI| atop_facts; lia|].
    try clear ST.
    clear QC' GLB GC MX FRE CH.
    try rename MI0 into MI.
    match goal with H : stk asegs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUd WMd ltac:(ub DHT; ub G6; lia_keep2). carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). clear MUd WMd.
    unfold F_afreeC_iface.put_torec_post. rewrite ?QZE. unfold F_afreeC_iface.dk_postC, dk_glst. rewrite ?GD. rewrite ?EGF. cbn [ek_post ek_nb ek_fst ek_lst ek_delta ek_b]. finish.
    all: try assumption. all: try exact I. all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ => match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end). all: try (eexists; eassumption).
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
Qed.

Local Lemma put_from_refill_torec_spec_case4 : forall (full : bool) (g : gqd), full = false -> g_full g = false ->
  ltac:(let T := eval cbv beta delta [F_afreeC_iface.put_from_refill_torec_stmt] in F_afreeC_iface.put_from_refill_torec_stmt in
        lazymatch T with forall (f : _) (h : _), @?B f h => let B2 := eval cbv beta in (B full g) in exact B2 end).
Proof.
  intros full g HSelU HSelF.
  
  intros until j0. cbv zeta. intros ST CEIL LO MI -> FRP FRE QK HD N AL HLO HHI HCE SH' QC NB QB QBN FST LST T0 T1 TAL DHT
    FULL SB CR CH LCH CNT NTH IXS STS HB BJ SBP B0 BL1 DTB DTL DBL DHB DHL RB DK RIMG RSTK RT RH RSH TI.
  band_int TI. pose proof (ablk_lin _ _ HLO) as (HL1 & HL2 & HL3 & HL4). unfold AIMG_HI in HL1. band_int HLO. band_lin. band_int T0.
  assert (SHB : (addr! (shad AddrAS.img_hi)) <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= (addr! LibA.Shadow.KHIGH)).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold Q_MAX in N. clear_disj. Z.div_mod_to_equations. lia. }
  assert (RUP : n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0) by (clear; unfold rup; Z.div_mod_to_equations; lia).
  assert (SHL : 0 < shlen (rup n 8) < (addr! Q_MAX)) by (generalize N RUP; clear; intros N RUP; unfold shlen; rewrite Z.shiftr_div_pow2 by lia; unfold Q_MAX in N; Z.div_mod_to_equations; lia).
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
              (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
              (lst, lst + qsz lst); (b, b + 8192);
              ((AddrAS.d__ZN6__asanL8instanceE + 0x370), (AddrAS.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAS.d__ZN6__asanL8instanceE + 0x378), (AddrAS.d__ZN6__asanL8instanceE + 0x378) + 32); (dk_glst g lst, dk_glst g lst + 8)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
   
  pose proof QK as QK0. rw_split QK0 2%nat QMX QK2. clear QK2.
  box DHT. box DTB. box DTL. box DBL. box DHB. box DHL.
  destruct BJ as [junkb BJ].
  destruct full; [destruct FULL as (NB1 & LB & NX & BSZ & L0 & L1 & LA0 & LEN0 & RL) | destruct FULL as [NB0 LST0]];
  unfold dk_glst in *; cbn [ek_pre F_afreeC_iface.dk_preC ek_b ek_nb ek_fst ek_lst ek_delta] in *;
  destruct DK as (GD & MX & GC & GNB & GQB & GFST & GLST & QB1 & GQ & GQ2 & GFULL);
  (destruct (g_full g) eqn:EGF;
   [destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9); box G5; box G6; box G7; box G8 | destruct GFULL as [GNB0 GLST0]]);
  rewrite ?GD in *; cbn [ek_pre F_afreeC_iface.dk_preC ek_b ek_nb ek_fst ek_lst ek_delta dk_glst] in *; unfold AIMG_HI in *.
  all: first [assert (QZE : qsz lst = 8192) by (apply qsz_pos; generalize L0; clear; intros; lia) | assert (QZE : qsz lst = 8) by (apply qsz_eq0; exact LST0)]; rewrite QZE in *.
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
  - exfalso; first [ discriminate HSelU | discriminate HSelD | discriminate HSelF | (rewrite EGD in HSelD; discriminate HSelD) | (rewrite EGF in HSelF; discriminate HSelF) ].
  -  
    box HD. box CH. box SH'. box FRP.
    snapshot [(t + 80, t + 112); (t + 2128, t + 2128 + 4); (t + 2784, t + 2784 + 8); (lst, lst + 8); (b, b + 8192)]%Z MUe WMe.
    box BJ. box STS. box CR. box QC.
    box ST.
    call_spq (enqueue_from_refill_spec false t lst b RNG _ _ _ _ _ _ _
               (Z_to_bv 64 (AddrAS.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m + 0x1a4)) (Z_to_bv 64 (AddrAS.d__ZN6__asanL8instanceE + 0x2d8)) (Z_to_bv 64 (t + 80)) (Z_to_bv 64 n) a3 (Z_to_bv 64 (t + 208)) (Z_to_bv 64 hm)
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ nb fst0 qb hm n nx bsz cnt spacebeg lo maxc csz stj idxw chunks j0).
      all: [>unboxed ST| exact CEIL| lia| lia| exact MI| exact FRE| unboxed QC| lia| lia| unfold Q_BATCH_BYTES, Q_MAX in *; lia
      | lia| lia| lia| lia
      | exact NB0
      | exact SB| unboxed CR| ub CH; exact Y| exact LCH| exact CNT| exact NTH| exact IXS| unboxed STS| unfold K_BATCH_CLASS; lia| exists junkb; unboxed BJ
      | exact TI| atop_facts; lia| exact TAL| lia| unfold AIMG_HI; lia| unfold Q_BATCH_BYTES; lia
      | ub DTB; unfold Q_BATCH_BYTES; lia| ub DTL; unfold Q_BATCH_BYTES; lia| ub DBL; unfold Q_BATCH_BYTES; lia| exact I|].
    clear BJ STS CR QC.
    try rename MI0 into MI.
    replace (bv_unsigned sp + -144 + 64) with (bv_unsigned sp + -80) in * by lia.
    clear ST. match goal with H : stk asegs ?mm lo (bv_unsigned sp + -80) |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUe WMe ltac:(ub DHT; ub DHL; ub DHB; lia_keep3). carry CH MUe WMe ltac:(rewrite LCH; ub DTL; ub DTB; lia_keep2). carry SH' MUe WMe ltac:(lia). carry FRP MUe WMe ltac:(lia). clear MUe WMe.
    rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
    step.
    step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
    step. step. step. step.
    box HD.  box PC3. box PC4. box PC5. box PC1. box STS'.
    snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112); ((AddrAS.d__ZN6__asanL8instanceE + 0x370), (AddrAS.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAS.d__ZN6__asanL8instanceE + 0x378), (AddrAS.d__ZN6__asanL8instanceE + 0x378) + 32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
    box QC'. box GC. box MX. box FRE.
    box ST.
    step. call_sp (drain_torec_spec false t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (nb + 1) b b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
      [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX| unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia| lia
      | exact QMX| exact GNB0| exact TI| atop_facts; lia| exact I|].
    try clear ST.
    clear QC' GC MX FRE.
    try rename MI0 into MI.
    match goal with H : stk asegs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUd WMd ltac:(ub DHT;  lia_keep1). carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2). carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). clear MUd WMd.
    unfold F_afreeC_iface.put_torec_post. rewrite ?QZE. unfold F_afreeC_iface.dk_postC, dk_glst. rewrite ?GD. rewrite ?EGF. cbn [ek_post ek_nb ek_fst ek_lst ek_delta ek_b]. finish.
    all: try assumption. all: try exact I. all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ => match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end). all: try (eexists; eassumption).
Qed.

Lemma put_from_refill_torec_spec : F_afreeC_iface.put_from_refill_torec_stmt.
Proof.
  unfold F_afreeC_iface.put_from_refill_torec_stmt. intros full g.
  destruct full; destruct (g_full g) eqn:HSelF;
  [ exact (put_from_refill_torec_spec_case1 true g eq_refl HSelF) | exact (put_from_refill_torec_spec_case2 true g eq_refl HSelF)
  | exact (put_from_refill_torec_spec_case3 false g eq_refl HSelF) | exact (put_from_refill_torec_spec_case4 false g eq_refl HSelF) ].
Qed.

End CANSEC1.
