(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*         (Part D, SEQ_INFL16,          ,           ): inflate's SEQ congruence on a CAR state, for the same call and
   the same window grant, data_type included: the DU lift's named model premise SEQ_INFL16 (      's infl_R_core, first
   premise), stated with exactly its text at ivar_16 and proved at any variant with the auxiliary fields (iv_aux).
   InflateIeqHarness.inflate_cong2 (ivar_ref, from UI) is the template; what differs:
   - CAR gives only the carrier invariant UIc of the head-erased state: the loop runs under InflateInvC.pinvc on the
     padded entry record (InfcCall.entryc), by InflateIeqLoopC.I_loopc, and InflatePad.inf_loop_pad takes both runs
     back to the plain records; the head comes back by InflatePHead.inflate_p_head;
   - the window grant is a value (any one is some oracle's), so InflateIeqHarness.inf_leave_cong2 gives the leave;
   - data_type: the leave writes it from bits / last / mode, which SEQ keeps; on the other paths it is the call's own,
     which the loop keeps (InflateIeqFrame.inf_loop_dt) *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.InflateInv ubsan_halts.ZlibSpec.zmodel.InflateInvW
  Core.ZlibSpec.zmodel.InflateInvC Core.ZlibSpec.zmodel.InflateInvCall Core.ZlibSpec.zmodel.InflateInvApi
  Core.ZlibSpec.zmodel.InflateIeq Core.ZlibSpec.zmodel.InflateIeqApi ubsan_halts.ZlibSpec.zmodel.HarnessKit
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateCarDef
  Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflatePad
  Core.ZlibSpec.zmodel.InflateTin Core.ZlibSpec.zmodel.InfcCall Core.ZlibSpec.zmodel.InflateIeqHarness
  Core.ZlibSpec.zmodel.InflateIeqFrame Core.ZlibSpec.zmodel.InflateIeqLoopC.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** ** the head pointer: SEQ is blind to a common change of it *)
Lemma iset_head_eta : forall s, iset_head s (is_head s) = s.        Proof. intros []. reflexivity. Qed.
Lemma iset_head_head : forall s h h', iset_head (iset_head s h) h' = iset_head s h'. Proof. intros [] h h'. reflexivity. Qed.

Lemma SEQ_sethead : forall a1 a2 h, SEQ a1 a2 -> SEQ (iset_head a1 h) (iset_head a2 h).
Proof.
  intros a1 a2 h (C & R). split; [| exact R].
  unfold icoreq in *. destruct a1, a2. cbn in *. injection C. intros. congruence.
Qed.
Lemma SEQ_unhead : forall a1 a2 h, is_head a2 = is_head a1 -> SEQ (iset_head a1 h) (iset_head a2 h) -> SEQ a1 a2.
Proof.
  intros a1 a2 h Eh S. pose proof (SEQ_sethead _ _ (is_head a1) S) as S'.
  rewrite !iset_head_head, iset_head_eta, <- Eh, iset_head_eta in S'. exact S'.
Qed.

(** inflate_p keeps the head pointer *)
Lemma inflate_p_keephead : forall iv ans s zc fl, is_head (fst (fst (inflate_p iv ans s zc fl))) = is_head s.
Proof.
  intros iv ans s zc fl. pose proof (InflatePHead.inflate_p_head iv ans s zc fl (is_head s)) as E.
  rewrite iset_head_eta in E. destruct (inflate_p iv ans s zc fl) as [[s' z] a]. cbn [fst].
  apply (f_equal (fun p => is_head (fst (fst p)))) in E. cbn [fst] in E. rewrite E. reflexivity.
Qed.

(** ** the leave, at two window grants of the same block (their garbage may differ: InflateIeqHarness.AQ) *)
Lemma cdt_self : forall c, cdt c (ic_data_type c) = c.     Proof. intros []. reflexivity. Qed.
Lemma AQ_refl : forall ans, InflateIeqHarness.AQ ans ans.  Proof. intros [[b g]|]; cbn; [reflexivity | exact I]. Qed.

(** two such grants are two oracles' grants at one count, the oracles failing alike *)
Lemma ans_hans2 : forall ans1 ans2 : option (blk * (Z -> Z)), InflateIeqHarness.AQ ans1 ans2 ->
  exists o1 o2 n, InflateIeqHarness.hq o1 o2 /\ ans1 = hans o1 n /\ ans2 = hans o2 n.
Proof.
  intros [[b1 g1]|] [[b2 g2]|] A; cbn in A; try contradiction.
  - subst b2. exists (mkHO (fun _ => false) (fun _ => g1) (fun _ => zstrm0)), (mkHO (fun _ => false) (fun _ => g2) (fun _ => zstrm0)),
      (Z.of_N b1). split; [intros k; reflexivity|]. unfold hans, hgrant. cbn [ho_fail ho_garb]. rewrite N2Z.id. split; reflexivity.
  - exists (mkHO (fun _ => true) (fun _ _ => 0) (fun _ => zstrm0)), (mkHO (fun _ => true) (fun _ _ => 0) (fun _ => zstrm0)), 0.
    split; [intros k; reflexivity|]. split; reflexivity.
Qed.

Lemma leave_p_cong : forall ans1 ans2 flush s1 s2 c r, InflateIeqHarness.AQ ans1 ans2 -> SEQX (chk_guard s1 r) s1 s2 ->
  snd (inf_leave_p ans2 flush (mkW s2 c r)) = snd (inf_leave_p ans1 flush (mkW s1 c r))
  /\ RZS (fst (inf_leave_p ans1 flush (mkW s1 c r))) (fst (inf_leave_p ans2 flush (mkW s2 c r))).
Proof.
  intros ans1 ans2 flush s1 s2 c r A SQ. destruct (ans_hans2 ans1 ans2 A) as (o1 & o2 & n & HQ & -> & ->).
  destruct (InflateIeqHarness.inf_leave_cong2 flush s1 s2 c (ic_data_type c) r SQ o1 o2 n [] false HQ)
    as (a & b & n' & log' & bad' & E1 & E2 & R).
  rewrite inf_leave_hz in E1, E2. rewrite cdt_self in E2.
  destruct (inf_leave_p (hans o1 n) flush (mkW s1 c r)) as [p1 a1].
  destruct (inf_leave_p (hans o2 n) flush (mkW s2 c r)) as [p2 a2].
  cbn [fst snd]. unfold hstep in E1, E2. rewrite (InflateIeqHarness.hq_hgrant o1 o2 n HQ) in E2.
  destruct a1 as [z1|], a2 as [z2|]; injection E1; injection E2; intros; subst; split; try exact R; try reflexivity.
  - congruence.
  - exfalso. lia.
  - exfalso. lia.
Qed.

(** the leave's data_type: from bits / last / mode after the window update, or the call's own on the MEM path *)
Lemma uw_core_dtv : forall s src e cp,
  is_bits (uw_core s src e cp) = is_bits s /\ is_last (uw_core s src e cp) = is_last s /\ is_mode (uw_core s src e cp) = is_mode s.
Proof.
  intros [] src e cp. unfold uw_core. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; repeat split; reflexivity.
Qed.

Lemma leave_tail_dt : forall flush s c r,
  zs_data_type (zr_strm (snd (leave_tail flush s c r))) =
  is_bits s + (if negb (is_last s =? 0) then 64 else 0) + (if is_mode s =? TYPE then 128 else 0)
  + (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0).
Proof. intros flush s c r. unfold leave_tail. cbv zeta. destruct (_ && _); destruct s; reflexivity. Qed.

Lemma leave_p_dt : forall ans1 ans2 flush s1 s2 c r, InflateIeqHarness.AQ ans1 ans2 -> icoreq s2 = icoreq s1 ->
  zs_data_type (zr_strm (snd (fst (inf_leave_p ans2 flush (mkW s2 c r)))))
  = zs_data_type (zr_strm (snd (fst (inf_leave_p ans1 flush (mkW s1 c r))))).
Proof.
  intros ans1 ans2 flush s1 s2 c r A E. unfold icoreq in E.
  assert (Ews : is_wsize s2 = is_wsize s1) by congruence.
  assert (Em : is_mode s2 = is_mode s1) by congruence.
  assert (Ewb : is_window_blk s2 = is_window_blk s1) by congruence.
  assert (El : is_last s2 = is_last s1) by congruence.
  unfold inf_leave_p, RESTORE, leave_need. cbv zeta. cbn [w_s w_c w_r].
  cbn [is_wsize is_mode is_window_blk is_last is_bits iset_bits iset_hold].
  rewrite Ews, Em, Ewb.
  destruct (_ || _); cbn [fst snd].
  2:{ rewrite !leave_tail_dt. cbn [is_bits is_last is_mode iset_bits iset_hold]. rewrite El, Em. reflexivity. }
  destruct (is_window_blk s1) as [wb|]; cbn [fst snd].
  - rewrite !leave_tail_dt. rewrite !(proj1 (uw_core_dtv _ _ _ _)), !(proj1 (proj2 (uw_core_dtv _ _ _ _))),
      !(proj2 (proj2 (uw_core_dtv _ _ _ _))). cbn [is_bits is_last is_mode iset_bits iset_hold]. rewrite El, Em. reflexivity.
  - destruct ans1 as [[b1 g1]|], ans2 as [[b2 g2]|]; cbn in A; try contradiction; cbn [fst snd]; [| reflexivity].
    rewrite !leave_tail_dt. rewrite !(proj1 (uw_core_dtv _ _ _ _)), !(proj1 (proj2 (uw_core_dtv _ _ _ _))),
      !(proj2 (proj2 (uw_core_dtv _ _ _ _))). unfold uw_fresh. cbn [is_bits is_last is_mode iset_bits iset_hold iset_window iset_window_blk].
    rewrite El, Em. reflexivity.
Qed.

(** ** the two padded runs, back on the plain records *)
Lemma padr_inj : forall r1 r2, InflatePad.padr r2 = InflatePad.padr r1 -> r2 = r1.
Proof.
  intros [a1 b1 c1 d1 e1 f1 g1 h1 i1] [a2 b2 c2 d2 e2 f2 g2 h2 i2] E. unfold InflatePad.padr, irset_in, irset_next in E.
  cbn in E. injection E. intros. f_equal; lia.
Qed.
Lemma padc_eq : forall c1 c2, InflatePad.padc c2 = cdt (InflatePad.padc c1) (ic_data_type (InflatePad.padc c2)) ->
  InflateIeqFrame.cfr c2 = InflateIeqFrame.cfr c1 -> c2 = c1.
Proof.
  intros [a1 b1 c1 d1 e1 f1 g1 h1 i1 j1 k1] [a2 b2 c2 d2 e2 f2 g2 h2 i2 j2 k2] E D.
  unfold InflatePad.padc, cdt, icset_next_in, icset_input, icset_data_type, InflateIeqFrame.cfr in E, D. cbn in E, D.
  injection E. injection D. intros. subst. f_equal. lia.
Qed.
(* [14]                            the same with the padded records carrying any total_in, the plain ones equal on it *)
Lemma padc_eq_tin : forall c1 c2 t1 t2,
  InflatePad.padc (icset_total_in c2 t2)
  = cdt (InflatePad.padc (icset_total_in c1 t1)) (ic_data_type (InflatePad.padc (icset_total_in c2 t2))) ->
  InflateIeqFrame.cfr c2 = InflateIeqFrame.cfr c1 -> ic_total_in c2 = ic_total_in c1 -> c2 = c1.
Proof.
  intros [a1 b1 c1 d1 e1 f1 g1 h1 i1 j1 k1] [a2 b2 c2 d2 e2 f2 g2 h2 i2 j2 k2] t1 t2 E D T.
  unfold InflatePad.padc, cdt, icset_next_in, icset_input, icset_data_type, icset_total_in, InflateIeqFrame.cfr in E, D.
  cbn in E, D, T. injection E. injection D. intros. subst. f_equal. lia.
Qed.

(** ** THE CONGRUENCE, at any variant with the auxiliary fields, for two window grants of the same block *)
Theorem inflate_p_seq2 : forall iv, iv_aux iv = true -> forall ans1 ans2 s1 s2 zc fl, InflateIeqHarness.AQ ans1 ans2 ->
  InflateCarDef.CAR s1 -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> SEQ s1 s2 ->
  snd (inflate_p iv ans2 s2 zc fl) = snd (inflate_p iv ans1 s1 zc fl)
  /\ RZS (fst (inflate_p iv ans1 s1 zc fl)) (fst (inflate_p iv ans2 s2 zc fl))
  /\ zs_data_type (zr_strm (snd (fst (inflate_p iv ans2 s2 zc fl)))) = zs_data_type (zr_strm (snd (fst (inflate_p iv ans1 s1 zc fl)))).
Proof.
  intros iv AUX ans1 ans2 s1 s2 zc fl A (U & WC & _ & _) ZC N4 SQ0.
  (* the head-erased states: UIc and WCL hold of the first, SEQ of the pair *)
  set (t1 := iset_head s1 0). set (t2 := iset_head s2 0).
  assert (UT : UIc t1) by exact U. assert (WT : WCL t1) by exact WC.
  assert (SQ : SEQ t1 t2) by (apply SEQ_sethead; exact SQ0).
  assert (EH : is_head s2 = is_head s1) by (destruct SQ0 as [C _]; unfold icoreq in C; congruence).
  pose proof (InflatePHead.inflate_p_head iv ans1 s1 zc fl 0) as H1. pose proof (InflatePHead.inflate_p_head iv ans2 s2 zc fl 0) as H2.
  pose proof (inflate_p_keephead iv ans1 s1 zc fl) as K1. pose proof (inflate_p_keephead iv ans2 s2 zc fl) as K2.
  fold t1 in H1. fold t2 in H2.
  enough (G : snd (inflate_p iv ans2 t2 zc fl) = snd (inflate_p iv ans1 t1 zc fl)
              /\ RZS (fst (inflate_p iv ans1 t1 zc fl)) (fst (inflate_p iv ans2 t2 zc fl))
              /\ zs_data_type (zr_strm (snd (fst (inflate_p iv ans2 t2 zc fl))))
                 = zs_data_type (zr_strm (snd (fst (inflate_p iv ans1 t1 zc fl))))).
  { rewrite H1, H2 in G. clear H1 H2.
    destruct (inflate_p iv ans1 s1 zc fl) as [[a1 z1] q1]. destruct (inflate_p iv ans2 s2 zc fl) as [[a2 z2] q2].
    cbn [fst snd] in G, K1, K2 |- *. destruct G as (Eq & (Z & S) & D). cbn [fst snd] in Z, S.
    split; [exact Eq|]. split; [| exact D]. split; [exact Z|]. cbn [fst].
    apply (SEQ_unhead _ _ 0); [congruence | exact S]. }
  clearbody t1 t2. clear H1 H2 K1 K2 EH SQ0 U WC s1 s2.
  (* a stream error: both runs return at once *)
  assert (EC : inflateStateCheck t2 = inflateStateCheck t1) by (unfold inflateStateCheck; rewrite (SEQ_mode t1 t2 SQ); reflexivity).
  destruct (inflateStateCheck t1) eqn:Hc.
  { unfold inflate_p. rewrite Hc, EC. cbn [fst snd]. split; [reflexivity|]. split; [| reflexivity].
    split; [| exact SQ]. unfold zret_dteq. repeat split; reflexivity. }
  rewrite (InflateCall.inflate_p_W1M iv ans1 t1 zc fl Hc), (InflateCall.inflate_p_W1M iv ans2 t2 zc fl EC).
  set (c0 := icall_of_zcall zc).
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc t1 zc UT ZC N4 WT) as PI. fold c0 in PI.
  (* the padded entry records are twins *)
  assert (WQ : WEQ (wpad (W1M t1 c0)) (wpad (W1M t2 c0))).
  { rewrite !InflatePad.wpad_eq. unfold W1M. cbn [w_s w_c w_r].
    pose proof (s_entryM_fields t1) as (E1 & E2 & _). pose proof (s_entryM_fields t2) as (F1 & F2 & _).
    rewrite E1, E2, F1, F2.
    replace (is_hold t2) with (is_hold t1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    replace (is_bits t2) with (is_bits t1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    rewrite <- (cdt_self (InflatePad.padc c0)) at 2.
    apply WEQ_SEQ; [apply SEQ_entryM; exact SQ | reflexivity]. }
  pose proof (InflateIeqLoopC.I_loopc iv fl _ _ _ _ HNI4 HNO AUX _ _ PI WQ) as [EF WQ'].
  (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in): the padded exit records are
     the plain ones but for total_in; the two plain total_ins agree by InflateTin.inf_loop_tinS (both kept, or both
     the DICT sum over the same entry total_in, registers and avail_in) *)
  destruct (InflatePad.inf_loop_pad_ex iv fl (W1M t1 c0)) as (tq1 & EQ1 & _).
  destruct (InflatePad.inf_loop_pad_ex iv fl (W1M t2 c0)) as (tq2 & EQ2 & _).
  pose proof (InflateTin.inf_loop_tinS iv fl (W1M t1 c0)) as T1. pose proof (InflateTin.inf_loop_tinS iv fl (W1M t2 c0)) as T2.
  rewrite EQ1, EQ2 in EF, WQ'. cbn [fst snd] in EF, WQ'.
  pose proof (InflateIeqFrame.inf_loop_cfr iv fl (W1M t1 c0)) as D1. pose proof (InflateIeqFrame.inf_loop_cfr iv fl (W1M t2 c0)) as D2.
  destruct (inf_loop iv fl (W1M t1 c0)) as [stop [sa ca ra]]. destruct (inf_loop iv fl (W1M t2 c0)) as [stop' [sb cb rb]].
  cbn [fst snd w_c] in EF, D1, D2. subst stop'. cbn [W1M w_c] in D1, D2. cbn [fst snd] in T1, T2.
  cbn [fst snd] in WQ'. rewrite !InflatePad.tin_set_eq, !InflatePad.wpad_eq in WQ'. destruct WQ' as (Ec & Er & SQ'). cbn [fst snd w_s w_c w_r] in Ec, Er, SQ'.
  apply padr_inj in Er. subst rb.
  assert (Eai : ic_avail_in cb = ic_avail_in ca) by exact (f_equal ic_avail_in Ec).
  assert (Etin : ic_total_in cb = ic_total_in ca).
  { destruct stop as [|rc]; cbn [InflateTin.tinS] in T1, T2.
    - unfold InflateTin.tinw in T1, T2. cbn [W1M w_c] in T1, T2. congruence.
    - unfold InflateTin.tinR in T1, T2. revert T1 T2. destruct (rc =? Z_NEED_DICT); intros T1 T2;
        unfold InflateTin.tinw in T1, T2; cbn [W1M w_c w_r] in T1, T2; [rewrite T1, T2, Eai; reflexivity | congruence]. }
  assert (Ecb : cb = ca) by (apply (padc_eq_tin ca cb tq1 tq2); [exact Ec | congruence | exact Etin]). subst cb.
  replace (chk_guard sa (InflatePad.padr ra)) with (chk_guard sa ra) in SQ' by (destruct ra; reflexivity).
  destruct stop as [|rc].
  - (* the leave *)
    destruct (leave_p_cong ans1 ans2 fl sa sb ca ra A SQ') as [EA R]. split; [exact EA|]. split; [exact R|].
    apply leave_p_dt; [exact A|]. destruct SQ' as [C _]. exact C.
  - (* a return: the loop's own call record *)
    cbn [fst snd w_s w_c]. split; [reflexivity|]. split; [| reflexivity].
    split; [unfold zret_dteq; repeat split; reflexivity|].
    cbn [fst]. unfold SEQ. eapply SEQX_mono; [| exact SQ']. unfold chk_guard. intros ->. reflexivity.
Qed.

(** the same window grant on both sides *)
Corollary inflate_p_seq : forall iv, iv_aux iv = true -> forall ans' s1 s2 zc fl,
  InflateCarDef.CAR s1 -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> SEQ s1 s2 ->
  snd (inflate_p iv ans' s2 zc fl) = snd (inflate_p iv ans' s1 zc fl)
  /\ RZS (fst (inflate_p iv ans' s1 zc fl)) (fst (inflate_p iv ans' s2 zc fl))
  /\ zs_data_type (zr_strm (snd (fst (inflate_p iv ans' s2 zc fl)))) = zs_data_type (zr_strm (snd (fst (inflate_p iv ans' s1 zc fl)))).
Proof. intros iv AUX ans' s1 s2 zc fl. exact (inflate_p_seq2 iv AUX ans' ans' s1 s2 zc fl (AQ_refl ans')). Qed.

(** ** SEQ_INFL16,       's text: the driver's model (ivar_16) *)
Theorem SEQ_INFL16 : forall ans' s1 s2 zc fl, InflateCarDef.CAR s1 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateIeq.SEQ s1 s2 ->
  snd (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl) = snd (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)
  /\ InflateIeqApi.RZS (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)) (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))
  /\ zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))))
     = zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)))).
Proof. exact (inflate_p_seq ivar_16 eq_refl). Qed.

(**              , the W case: the model's grant and J6U's carry the same block but different garbage (hooksD's G0
    against the memory bytes). InflateIeqHarness.AQ ans1 ans2: both None, or Some (b, g1) and Some (b, g2), any g1 g2 *)
Theorem SEQ_INFL16G : forall ans1 ans2 s1 s2 zc fl, InflateIeqHarness.AQ ans1 ans2 ->
  InflateCarDef.CAR s1 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateIeq.SEQ s1 s2 ->
  snd (HarnessFacts.inflate_p ivar_16 ans2 s2 zc fl) = snd (HarnessFacts.inflate_p ivar_16 ans1 s1 zc fl)
  /\ InflateIeqApi.RZS (fst (HarnessFacts.inflate_p ivar_16 ans1 s1 zc fl)) (fst (HarnessFacts.inflate_p ivar_16 ans2 s2 zc fl))
  /\ zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans2 s2 zc fl))))
     = zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans1 s1 zc fl)))).
Proof. exact (inflate_p_seq2 ivar_16 eq_refl). Qed.
(* LIA_LEAK firewall: the kits loaded above set zify's division flag to false; every loader of this file gets back the
   default *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
