(*         (RDI r3,          ;           ): RDI_PARAMS_SWITCH on             's r17g text (ZdRdiStmtU         ):
   deflateParams' switch keeps dsk_rdi. The switch is put in one canonical form [swU] (level, strategy, matches, head,
   prev and the four tuning fields replaced; every other field kept), whose DI / dwf follow from per-field premises
   ([dcfg_swU], [dinv_swU], [dwf_swU]). The theorem supplies them per branch of the switch: the level kept; the level
   changed without a hash change; from level 0 with one match (slide_hash: HZ1's chain at strstart + w_size, then
   hc_inv_slide); from level 0 with two (clear_hash: an empty chain). A func-class or strategy change brings
   ss = bs /\ la = 0 /\ (level = 0 -> sym_next = 0), and with it LZ0s' short lengths and no pending match; without one,
   the level stays in its class and the strategy is kept. Model-level, image free. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateParams DeflateInv DeflateInvKeep DeflateInvHash
     RefDeflateRel DeflateDeqLz DeflInvTally FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdDeqBaseU.   (* ZdDeqBaseU: pj only *)
Import ListNotations.
Local Open Scope Z_scope.

(** the switch's canonical form: the fields it may write, all at once *)
Definition swU (t : deflate_state) (l st m : Z) (h p : arr) (g lz n c : Z) : deflate_state :=
  set_strategy (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match
    (set_level (set_matches (set_prev (set_head t h) p) m) l) lz) g) n) c) st.

(** clear_hash zeroes the whole head table *)
Definition clrh (t : deflate_state) : arr :=
  arr_fill (arr_set (ds_head t) (ds_hash_size t - 1) NIL) 0 (ds_hash_size t - 1) 0.
Definition slh (t : deflate_state) : arr :=
  slide_hash_loop (Z.to_nat (ds_hash_size t)) (ds_head t) (ds_hash_size t) (ds_w_size t).
Definition slp (t : deflate_state) : arr :=
  slide_hash_loop (Z.to_nat (ds_w_size t)) (ds_prev t) (ds_w_size t) (ds_w_size t).

Lemma sw_form : forall t l st, DeflateParams.deflateParams_switch t l st =
  if ds_level t =? l then
    swU t l st (ds_matches t) (ds_head t) (ds_prev t) (ds_good_match t) (ds_max_lazy_match t) (ds_nice_match t)
        (ds_max_chain_length t)
  else
    let '(g, lz, n, c) := configuration_table l in
    if (ds_level t =? 0) && negb (ds_matches t =? 0) then
      (* zlib 1.4 (                 , the slid landing): slide_hash ends slid := 1, CLEAR_HASH slid := 0 *)
      if ds_matches t =? 1 then set_slid (swU t l st 0 (slh t) (slp t) g lz n c) 1
      else set_slid (swU t l st 0 (clrh t) (ds_prev t) g lz n c) 0
    else swU t l st (ds_matches t) (ds_head t) (ds_prev t) g lz n c.
Proof.
  intros t l st. unfold DeflateParams.deflateParams_switch.
  destruct (ds_level t =? l) eqn:EL; cbn [negb].
  - apply Z.eqb_eq in EL. subst l. destruct t; reflexivity.
  - destruct (configuration_table l) as [[[g lz] n] c].
    destruct ((ds_level t =? 0) && negb (ds_matches t =? 0)); [destruct (ds_matches t =? 1)|];
      destruct t; reflexivity.
Qed.

Lemma zin_swU : forall t l st m h p g lz n c,
  DeflateInv.zin (swU t l st m h p g lz n c) = swU (DeflateInv.zin t) l st m h p g lz n c.
Proof. intros. destruct t; reflexivity. Qed.

(** zlib 1.4 (                 ): a store to slid keeps dcfg / dinv / DI / dwf (none of them reads the field) *)
Lemma dcfg_set_slid : forall s v, DeflateInv.dcfg s -> DeflateInv.dcfg (set_slid s v).
Proof. intros s v C. destruct C; constructor; assumption. Qed.

Lemma dinv_set_slid : forall rm hb fz s v, DeflateInv.dinvR rm hb fz s -> DeflateInv.dinvR rm hb fz (set_slid s v).
Proof.
  intros rm hb fz s v I. pose proof (DeflateInv.di_syms _ _ _ _ I) as (sy & Dy & Cv).
  pose proof (DeflateInvKeep.cty_set_slid s v (DeflateInv.di_cty _ _ _ _ I)) as CT.
  assert (DS : DeflateInv.dsyms sy (set_slid s v)) by (eapply DeflInvTally.dsyms_keep; [exact Dy | reflexivity ..]).
  destruct I; constructor; try exact CT; try (exists sy; split; [exact DS | exact Cv]); assumption.
Qed.

Lemma DI_set_slid : forall s v, DeflateInv.DI s -> DeflateInv.DI (set_slid s v).
Proof.
  intros s v [C I]. split; [exact (dcfg_set_slid s v C)|].
  replace (DeflateInv.zin (set_slid s v)) with (set_slid (DeflateInv.zin s) v) by (destruct s; reflexivity).
  exact (dinv_set_slid _ _ _ _ v I).
Qed.

Lemma dwf_set_slid : forall s v, RefDeflateRel.dwf s -> RefDeflateRel.dwf (set_slid s v).
Proof. intros s v W. destruct W; constructor; assumption. Qed.

Lemma clrh_len : forall t, arr_len (clrh t) = arr_len (ds_head t).
Proof. intros t. unfold clrh. rewrite arr_len_fill, arr_len_set. reflexivity. Qed.
Lemma clrh_get : forall t j, arr_len (ds_head t) = ds_hash_size t -> 0 <= j < ds_hash_size t -> arr_get (clrh t) j = 0.
Proof.
  intros t j L Hj. unfold clrh. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, L.
  destruct (Z.ltb_spec j (0 + Z.max 0 (ds_hash_size t - 1))) as [Lt|Ge].
  - replace ((0 <=? j) && true && ((0 <=? j) && (j <? ds_hash_size t))) with true; [reflexivity|].
    symmetry. repeat (apply andb_true_iff; split); try apply Z.leb_le; try apply Z.ltb_lt; lia.
  - replace ((0 <=? j) && false && ((0 <=? j) && (j <? ds_hash_size t))) with false by (rewrite andb_false_r; reflexivity).
    replace j with (ds_hash_size t - 1) by lia. rewrite arr_get_set_same by lia. reflexivity.
Qed.
Lemma clrh_u16 : forall t, arr_len (ds_head t) = ds_hash_size t -> DeflateInvKeep.u16a (clrh t).
Proof. intros t L i Hi. rewrite clrh_len, L in Hi. rewrite (clrh_get t i L Hi). lia. Qed.
Lemma slh_len : forall t, arr_len (slh t) = arr_len (ds_head t).
Proof. intros t. unfold slh. apply FillWinModel.slide_hash_loop_len. Qed.
Lemma slp_len : forall t, arr_len (slp t) = arr_len (ds_prev t).
Proof. intros t. unfold slp. apply FillWinModel.slide_hash_loop_len. Qed.
Lemma slh_u16 : forall t, arr_len (ds_head t) = ds_hash_size t -> 0 <= ds_hash_size t ->
  DeflateInvKeep.u16a (ds_head t) -> DeflateInvKeep.u16a (slh t).
Proof.
  intros t L H0 U i Hi. rewrite slh_len in Hi. unfold slh.
  apply FillWinModel.slide_hash_loop_wf16; [rewrite Z2Nat.id by lia; reflexivity| lia| exact U| exact Hi].
Qed.
Lemma slp_u16 : forall t, arr_len (ds_prev t) = ds_w_size t -> 0 <= ds_w_size t ->
  DeflateInvKeep.u16a (ds_prev t) -> DeflateInvKeep.u16a (slp t).
Proof.
  intros t L H0 U i Hi. rewrite slp_len in Hi. unfold slp.
  apply FillWinModel.slide_hash_loop_wf16; [rewrite Z2Nat.id by lia; reflexivity| lia| exact U| exact Hi].
Qed.

(** dcfg through the canonical form *)
Lemma dcfg_swU : forall t l st m h p g lz n c, DeflateInv.dcfg t ->
  arr_len h = ds_hash_size t -> arr_len p = ds_w_size t -> DeflateInv.cfg_okt g lz n c l ->
  0 <= l <= 9 -> 0 <= st <= 4 ->
  DeflateInv.dcfg (swU t l st m h p g lz n c).
Proof.
  intros t l st m h p g lz n c C HL PL OK LR SR. destruct t.
  destruct C as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27].
  cbn in HL, PL.
  eapply DeflateInv.MkDCFG;
    [ exact c1 | exact c2 | exact c3 | exact c4 | exact c5 | exact c6 | exact c7 | exact c8 | exact c9 | exact c10
    | exact c11 | exact c12 | exact c13 | exact c14 | exact c15 | exact c16 | exact c17
    | cbn; exact PL | cbn; exact HL
    | exact c20 | exact c21 | exact c22 | exact c23 | cbn; exact LR | cbn; exact SR | exact c26
    | unfold DeflateInv.cfg_ok; cbn; exact OK ].
Qed.

(** dwf through the canonical form *)
Lemma dwf_swU : forall t l st m h p g lz n c, RefDeflateRel.dwf t ->
  arr_len h = ds_hash_size t -> arr_len p = ds_w_size t -> DeflateInvKeep.u16a h -> DeflateInvKeep.u16a p ->
  0 <= l <= 9 -> 0 <= st <= Z_FIXED ->
  RefDeflateRel.dwf (swU t l st m h p g lz n c).
Proof.
  intros t l st m h p g lz n c W HL PL HU PU LR SR. destruct t.
  destruct W as [f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
                 f30 f31 f32 f33 f34 f35 f36 f37].
  cbn in HL, PL.
  eapply RefDeflateRel.DWF;
    [ exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact f7 | exact f8 | exact f9 | exact f10
    | exact f11 | exact f12 | exact f13 | exact f14 | exact f15 | exact f16 | exact f17
    | cbn; exact PL | cbn; exact HL
    | exact f20 | exact f21 | exact f22 | exact f23 | cbn; exact LR | cbn; exact SR | exact f26 | exact f27 | exact f28
    | exact f29 | exact f30 | exact f31 | exact f32 | exact f33 | exact f34 | exact f35
    | cbn; intros i Hi; apply PU; lia
    | cbn; intros i Hi; apply HU; lia ].
Qed.

(** dinv through the canonical form: the fields that read level / strategy / matches / head / prev get their facts as
    premises; every other field is the old one *)
Lemma dinv_swU : forall t l st m h p g lz n c, DeflateInv.dinv t ->
  0 <= m <= 2 -> DeflateInvKeep.u16a h -> DeflateInvKeep.u16a p ->
  (l = 0 -> 0 <= ds_block_start t) ->
  (ds_match_available t = 1 -> l <> 0 -> 1 <= ds_strstart t) ->
  (1 <= l <= 3 -> st <> Z_HUFFMAN_ONLY /\ st <> Z_RLE -> ds_match_length t < MIN_MATCH) ->
  (1 <= l <= 3 -> st <> Z_HUFFMAN_ONLY /\ st <> Z_RLE -> ds_prev_length t = 0 \/ ds_prev_length t = MIN_MATCH - 1) ->
  (4 <= l -> st <> Z_HUFFMAN_ONLY /\ st <> Z_RLE -> MIN_MATCH <= ds_match_length t ->
     1 <= ds_strstart t
     /\ 1 <= wrap32 (ds_strstart t - 1 - ds_match_start t) <= ds_w_size t - MIN_LOOKAHEAD
     /\ ds_match_length t <= ds_lookahead t + 1) ->
  (l <> 0 -> exists Ins, DeflateInvHash.hc_inv Ins (ds_strstart t + 0) (ds_w_size t) h p (ds_hash_size t)) ->
  (exists syms, DeflateInv.dsyms syms t
     /\ (l <> 0 -> ds_strstart t - ds_block_start t <= DeflateInv.zcovS syms + ds_match_available t)) ->
  (l = 0 -> ds_lookahead t = 0) ->
  (l = 0 -> ds_sym_next t = 0) ->
  (ds_match_available t <> 0 -> 4 <= l /\ (st <> Z_HUFFMAN_ONLY /\ st <> Z_RLE)) ->
  DeflateInv.dinv (swU t l st m h p g lz n c).
Proof.
  intros t l st m h p g lz n c D MR HU PU PBS PMA PFA PFL PSL PHA PSY PLK PSN PMS.
  destruct t.
  destruct D as [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
                 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41].
  cbn in PBS, PMA, PFA, PFL, PSL, PHA, PLK, PSN, PMS.
  eapply (DeflateInv.MkDINV 3 0 true);
    [ (* di_cty: the new head / prev tables *)
      destruct H1 as [k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13];
      eapply DeflateInvKeep.CTY;
        [ exact k1 | exact k2 | exact k3 | exact k4 | exact k5 | exact k6 | exact k7 | exact k8 | exact k9
        | exact k10 | exact PU | exact HU | exact k13 ]
    | exact H2 | exact H3 | exact H4 | exact H5 | exact H6
    | cbn; exact PBS
    | exact H8 | exact H9 | exact H10 | exact H11 | exact H12 | exact H13 | exact H14
    | cbn; exact PMA
    | cbn; exact MR
    | unfold DeflateInv.lz_strat; cbn; intros _; exact PFA
    | unfold DeflateInv.fastpl_ok, DeflateInv.lz_strat; cbn; exact PFL
    | unfold DeflateInv.lz_strat; cbn; intros _; exact PSL
    | unfold DeflateInv.slow1_ok; cbn; intros _ _; exact (proj1 H12)
    | unfold DeflateInv.dhashb; cbn; exact PHA
    | destruct PSY as (syms & DS & COV); exists syms; split;
        [ eapply DeflInvTally.dsyms_keep;
            [ exact DS | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
            | reflexivity | reflexivity ]
        | cbn; exact COV ]
    | exact H23 | exact H24 | exact H25 | exact H26 | exact H27 | exact H28 | exact H29 | exact H30 | exact H31
    | exact H32 | exact H33 | exact H34 | exact H35
    | cbn; exact PLK
    | cbn; exact PSN
    | exact H38 | exact H39
    | unfold DeflateInv.lz_strat; cbn; exact PMS
    | exact H41 ].
Qed.

(** a level in the same func class *)
Lemma cls_same : forall L l, 0 <= L <= 9 -> 0 <= l <= 9 -> DeflateParams.cfg_func l = DeflateParams.cfg_func L ->
  (l = 0 <-> L = 0) /\ (1 <= l <= 3 <-> 1 <= L <= 3) /\ (4 <= l <-> 4 <= L).
Proof.
  intros L l HL Hl E. unfold DeflateParams.cfg_func in E.
  destruct (Z.eqb_spec l 0), (Z.eqb_spec L 0), (Z.leb_spec l 3), (Z.leb_spec L 3); try discriminate E; lia.
Qed.

(** the class-change premise of RDI_PARAMS_SWITCH (r17g) *)
Definition swcc (ds : deflate_state) (l st : Z) : Prop :=
  (negb (st =? ds_strategy ds) || negb (DeflateParams.cfg_func l =? DeflateParams.cfg_func (ds_level ds))) = true ->
  ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0 /\ (l = 0 -> ds_sym_next ds = 0).

(** what a class or strategy change gives (CC and LZ0s), and what keeping both gives *)
Lemma sw_cases : forall ds l st, 0 <= ds_level ds <= 9 -> ZdRdiDefU.r_lz0s ds -> 0 <= l <= 9 -> swcc ds l st ->
  (ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0 /\ (l = 0 -> ds_sym_next ds = 0)
   /\ ds_match_length ds < MIN_MATCH /\ (ds_prev_length ds = 0 \/ ds_prev_length ds = MIN_MATCH - 1)
   /\ ds_match_available ds = 0)
  \/ (st = ds_strategy ds /\ (l = 0 <-> ds_level ds = 0) /\ (1 <= l <= 3 <-> 1 <= ds_level ds <= 3)
      /\ (4 <= l <-> 4 <= ds_level ds)).
Proof.
  intros ds l st LvR (LZ1 & LZ2 & LZ3 & LZ4 & LZ5) LR CC.
  destruct (negb (st =? ds_strategy ds) || negb (DeflateParams.cfg_func l =? DeflateParams.cfg_func (ds_level ds))) eqn:CH.
  - left. destruct (CC CH) as (SS & LA & SN). destruct (LZ3 (or_introl LA)) as (ML & PL).
    split; [exact SS|]. split; [exact LA|]. split; [exact SN|]. split; [exact ML|].
    split; [unfold MIN_MATCH in *; lia|].
    destruct (Z.eq_dec (ds_match_available ds) 0) as [M0|M0]; [exact M0|]. specialize (LZ4 M0). lia.
  - right. apply orb_false_iff in CH as [C1 C2]. apply negb_false_iff, Z.eqb_eq in C1. apply negb_false_iff, Z.eqb_eq in C2.
    split; [exact C1|]. exact (cls_same (ds_level ds) l LvR LR C2).
Qed.

(** dinv through the switch's canonical form, the level-dependent premises discharged from DI, LZ0s and the class-change
    premise; the branch supplies the matches, the tables and their chain *)
Lemma dinv_sw_gen : forall ds l st m h p g lz n c, DeflateInv.DI ds -> ZdRdiDefU.r_lz0s ds -> 0 <= l <= 9 ->
  swcc ds l st -> 0 <= m <= 2 -> DeflateInvKeep.u16a h -> DeflateInvKeep.u16a p ->
  (l <> 0 -> exists Ins, DeflateInvHash.hc_inv Ins (ds_strstart ds + 0) (ds_w_size ds) h p (ds_hash_size ds)) ->
  DeflateInv.dinv (DeflateInv.zin (swU ds l st m h p g lz n c)).
Proof.
  intros ds l st m h p g lz n c DI0 LZ LR CC MR HU PU HA.
  pose proof (sw_cases ds l st (DeflateInv.cf_level _ (proj1 DI0)) LZ LR CC) as CS.
  destruct DI0 as [C D]. rewrite zin_swU.
  pose proof (DeflateInv.di_str _ _ _ _ D) as STR. pose proof (DeflateInv.di_bs0 _ _ _ _ D) as BS0.
  pose proof (DeflateInv.di_ma _ _ _ _ D) as MA. pose proof (DeflateInv.di_ma1 _ _ _ _ D) as MA1.
  pose proof (DeflateInv.di_fast _ _ _ _ D) as FA. pose proof (DeflateInv.di_fastpl _ _ _ _ D) as FPL.
  pose proof (DeflateInv.di_slow _ _ _ _ D) as SL. pose proof (DeflateInv.di_syms _ _ _ _ D) as SY.
  pose proof (DeflateInv.di_look0 _ _ _ _ D) as LK0. pose proof (DeflateInv.di_sn0 _ _ _ _ D) as SN0.
  pose proof (DeflateInv.di_maslow _ _ _ _ D) as MS.
  unfold DeflateInv.fastpl_ok, DeflateInv.lz_strat in FPL. unfold DeflateInv.lz_strat in FA, SL, MS.
  unfold DeflateInv.zin in STR, BS0, MA, MA1, FA, FPL, SL, LK0, SN0, MS.
  ZdDeqBaseU.pj_in STR. ZdDeqBaseU.pj_in BS0. ZdDeqBaseU.pj_in MA. ZdDeqBaseU.pj_in MA1. ZdDeqBaseU.pj_in FA.
  ZdDeqBaseU.pj_in FPL. ZdDeqBaseU.pj_in SL. ZdDeqBaseU.pj_in LK0. ZdDeqBaseU.pj_in SN0. ZdDeqBaseU.pj_in MS.
  apply dinv_swU; [exact D | exact MR | exact HU | exact PU | | | | | | exact HA | | | | ];
    unfold DeflateInv.zin; ZdDeqBaseU.pj.
  - (* bs0 *) intros L0. destruct CS as [(SS & _)|(_ & E0 & _)]; [rewrite <- SS; exact STR| exact (BS0 (proj1 E0 L0))].
  - (* ma1 *) intros M1 Hl. destruct CS as [(_ & _ & _ & _ & _ & M0)|(_ & E0 & _)]; [lia|].
    apply MA1; [exact M1|]. intros L0. apply Hl. exact (proj2 E0 L0).
  - (* fast *) intros Hl Hs. destruct CS as [(_ & _ & _ & ML & _)|(ES & _ & E1 & _)]; [exact ML|].
    subst st. exact (FA eq_refl (proj1 E1 Hl) Hs).
  - (* fastpl *) intros Hl Hs. destruct CS as [(_ & _ & _ & _ & PL & _)|(ES & _ & E1 & _)]; [exact PL|].
    subst st. exact (FPL (proj1 E1 Hl) Hs).
  - (* slow *) intros Hl Hs Hm. destruct CS as [(_ & _ & _ & ML & _)|(ES & _ & _ & E2)]; [clear -ML Hm; lia|].
    subst st. exact (SL eq_refl (proj1 E2 Hl) Hs Hm).
  - (* syms and the coverage *) destruct SY as (syms & DS & COV). exists syms. split; [exact DS|].
    intros Hl. unfold DeflateInv.zin in COV. ZdDeqBaseU.pj_in COV.
    destruct CS as [(SS & _)|(_ & E0 & _)].
    + (*                (      G12,     speed fix): lia on the two facts it needs (was: the whole context, up to 4.6 s u) *)
      pose proof (DeflInvTally.zcovS_nonneg syms (DeflateInv.sy_valid _ _ DS)) as ZN. rewrite SS. clear -ZN MA. lia.
    + apply COV. intros L0. apply Hl. exact (proj2 E0 L0).
  - (* look0 *) intros L0. destruct CS as [(_ & LA & _)|(_ & E0 & _)]; [exact LA| exact (LK0 (proj1 E0 L0))].
  - (* sn0 *) intros L0. destruct CS as [(_ & _ & SN & _)|(_ & E0 & _)]; [exact (SN L0)| exact (SN0 (proj1 E0 L0))].
  - (* maslow *) intros M.
    (*                (      G12,      cold re-measure       ): lia on the case fact and M only, the old lia as fallback
       (lia over the whole context: 3.7 s u in a COLD build; the 0.88 of z15 was a warm lia cache) *)
    destruct CS as [(_ & _ & _ & _ & _ & M0)|(ES & _ & _ & E2)]; [first [ (clear - M M0; lia) | lia ]|].
    subst st. destruct (MS M) as (L4 & LS). split; [exact (proj2 E2 L4)| exact LS].
Qed.

(** DI through the switch *)
Lemma DI_switch : forall ds l st, DeflateInv.DI ds -> ZdRdiStmtU.HZ1 ds -> ZdRdiDefU.r_lz0s ds ->
  0 <= l <= 9 -> 0 <= st <= Z_FIXED -> swcc ds l st ->
  DeflateInv.DI (DeflateParams.deflateParams_switch ds l st).
Proof.
  intros ds l st DI0 HZ LZ LR SR CC. pose proof DI0 as [C D].
  pose proof (DeflateInv.cf_hl _ C) as HL. pose proof (DeflateInv.cf_pl _ C) as PL.
  pose proof (DeflateInv.cf_hsize _ C) as HS. pose proof (DeflateInv.cf_wsize _ C) as WS.
  pose proof (DeflateInv.cf_hbits _ C) as HB. pose proof (DeflateInv.cf_wbits _ C) as WB.
  pose proof (DeflateInv.cf_table _ C) as TB.
  pose proof (DeflateInv.di_cty _ _ _ _ D) as CT.
  pose proof (DeflateInvKeep.ct_head _ CT) as CTH. pose proof (DeflateInvKeep.ct_prev _ CT) as CTP.
  pose proof (DeflateInv.di_hash _ _ _ _ D) as HH. pose proof (DeflateInv.di_matches _ _ _ _ D) as MT.
  pose proof (DeflateInv.di_str _ _ _ _ D) as STR.
  unfold DeflateInv.zin in CTH, CTP, HH, MT, STR. ZdDeqBaseU.pj_in CTH. ZdDeqBaseU.pj_in CTP.
  ZdDeqBaseU.pj_in MT. ZdDeqBaseU.pj_in STR.
  assert (HSP : 0 < ds_hash_size ds) by (rewrite HS; apply Z.pow_pos_nonneg; lia).
  assert (WSP : 0 < ds_w_size ds) by (rewrite WS; apply Z.pow_pos_nonneg; lia).
  assert (SR4 : 0 <= st <= 4) by (unfold Z_FIXED in SR; lia).
  rewrite sw_form.
  destruct (Z.eqb_spec (ds_level ds) l) as [EL|NEL].
  - (* the level kept: only the strategy changes *)
    split.
    + apply dcfg_swU; [exact C | exact HL | exact PL | | exact LR | exact SR4]. rewrite <- EL. exact TB.
    + apply dinv_sw_gen; [exact DI0 | exact LZ | exact LR | exact CC | exact MT | exact CTH | exact CTP |].
      intros Hl. rewrite <- EL in Hl. exact (HH Hl).
  - destruct (configuration_table l) as [[[g lz] n] c] eqn:ECT.
    pose proof (DeflateInv.cfg_table_ok l LR) as TOK. rewrite ECT in TOK.
    assert (OK : DeflateInv.cfg_okt g lz n c l) by exact TOK.
    destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)) eqn:EZ.
    + apply andb_true_iff in EZ as [L0 M0]. apply Z.eqb_eq in L0. apply negb_true_iff, Z.eqb_neq in M0.
      destruct (Z.eqb_spec (ds_matches ds) 1) as [M1|M1].
      * (* from level 0 with one match: slide_hash *)
        apply DI_set_slid. split.
        -- apply dcfg_swU; [exact C | rewrite slh_len; exact HL | rewrite slp_len; exact PL | exact OK | exact LR | exact SR4].
        -- apply dinv_sw_gen;
             [ exact DI0 | exact LZ | exact LR | exact CC | lia | apply slh_u16; [exact HL| lia| exact CTH]
             | apply slp_u16; [exact PL| lia| exact CTP] |].
           intros Hl. destruct (HZ L0 ltac:(lia)) as (Ins & HC). rewrite M1 in HC.
           exists (fun q => Ins (q + ds_w_size ds) /\ 0 < q).
           replace (ds_strstart ds + 0) with (ds_strstart ds + 1 * ds_w_size ds - ds_w_size ds) by lia.
           unfold slh, slp.
           apply DeflateInvHash.hc_inv_slide;
             [ exact HC | exact WSP | lia | lia | symmetry; exact HL | symmetry; exact PL
             | intros j Hj; apply CTH; lia | intros j Hj; apply CTP; lia ].
      * (* from level 0 with two matches: clear_hash *)
        apply DI_set_slid. split.
        -- apply dcfg_swU; [exact C | rewrite clrh_len; exact HL | exact PL | exact OK | exact LR | exact SR4].
        -- apply dinv_sw_gen;
             [ exact DI0 | exact LZ | exact LR | exact CC | lia | exact (clrh_u16 ds HL) | exact CTP |].
           intros Hl. exists (fun _ => False). apply DeflateInvHash.hc_inv_empty.
           intros j Hj. exact (clrh_get ds j HL Hj).
    + (* the tables kept *)
      split.
      * apply dcfg_swU; [exact C | exact HL | exact PL | exact OK | exact LR | exact SR4].
      * apply dinv_sw_gen; [exact DI0 | exact LZ | exact LR | exact CC | exact MT | exact CTH | exact CTP |].
        intros Hl. destruct (Z.eq_dec (ds_level ds) 0) as [L0|L0].
        -- assert (M0 : ds_matches ds = 0).
           { rewrite L0 in EZ. cbn [Z.eqb andb] in EZ. apply negb_false_iff, Z.eqb_eq in EZ. exact EZ. }
           destruct (HZ L0 ltac:(lia)) as (Ins & HC). rewrite M0, Z.mul_0_l in HC. exists Ins. exact HC.
        -- exact (HH L0).
Qed.

(** dwf through the switch: the tables keep their lengths and their u16 cells *)
Lemma dwf_switch : forall ds l st, RefDeflateRel.dwf ds -> 0 <= l <= 9 -> 0 <= st <= Z_FIXED ->
  RefDeflateRel.dwf (DeflateParams.deflateParams_switch ds l st).
Proof.
  intros ds l st W LR SR.
  pose proof (RefDeflateRel.df_hl _ W) as HL. pose proof (RefDeflateRel.df_pl _ W) as PL.
  pose proof (RefDeflateRel.df_hsize _ W) as HS. pose proof (RefDeflateRel.df_wsize _ W) as WS.
  pose proof (RefDeflateRel.df_hbits _ W) as HB. pose proof (RefDeflateRel.df_wbits _ W) as WB.
  assert (UH : DeflateInvKeep.u16a (ds_head ds)).
  { intros i Hi. apply (RefDeflateRel.df_hbv _ W). rewrite <- HL. exact Hi. }
  assert (UP : DeflateInvKeep.u16a (ds_prev ds)).
  { intros i Hi. apply (RefDeflateRel.df_pbv _ W). rewrite <- PL. exact Hi. }
  assert (HSP : 0 < ds_hash_size ds) by (rewrite HS; apply Z.pow_pos_nonneg; lia).
  assert (WSP : 0 < ds_w_size ds) by (rewrite WS; apply Z.pow_pos_nonneg; lia).
  rewrite sw_form.
  destruct (ds_level ds =? l); [apply dwf_swU; [exact W | exact HL | exact PL | exact UH | exact UP | exact LR | exact SR]|].
  destruct (configuration_table l) as [[[g lz] n] c].
  destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)); [destruct (ds_matches ds =? 1)|].
  - apply dwf_set_slid.
    apply dwf_swU; [exact W | rewrite slh_len; exact HL | rewrite slp_len; exact PL | apply slh_u16; [exact HL| lia| exact UH]
                   | apply slp_u16; [exact PL| lia| exact UP] | exact LR | exact SR].
  - apply dwf_set_slid.
    apply dwf_swU; [exact W | rewrite clrh_len; exact HL | exact PL | exact (clrh_u16 ds HL) | exact UP | exact LR | exact SR].
  - apply dwf_swU; [exact W | exact HL | exact PL | exact UH | exact UP | exact LR | exact SR].
Qed.

(** the fields the switch keeps, and its level / strategy *)
Lemma sw_keep : forall ds l st,
  ds_level (DeflateParams.deflateParams_switch ds l st) = l
  /\ ds_strategy (DeflateParams.deflateParams_switch ds l st) = st
  /\ ds_gzhead (DeflateParams.deflateParams_switch ds l st) = ds_gzhead ds
  /\ ds_wrap (DeflateParams.deflateParams_switch ds l st) = ds_wrap ds
  /\ ds_status (DeflateParams.deflateParams_switch ds l st) = ds_status ds
  /\ ds_strstart (DeflateParams.deflateParams_switch ds l st) = ds_strstart ds
  /\ ds_block_start (DeflateParams.deflateParams_switch ds l st) = ds_block_start ds
  /\ ds_lookahead (DeflateParams.deflateParams_switch ds l st) = ds_lookahead ds
  /\ ds_high_water (DeflateParams.deflateParams_switch ds l st) = ds_high_water ds
  /\ ds_window_size (DeflateParams.deflateParams_switch ds l st) = ds_window_size ds
  /\ ds_match_length (DeflateParams.deflateParams_switch ds l st) = ds_match_length ds
  /\ ds_prev_length (DeflateParams.deflateParams_switch ds l st) = ds_prev_length ds
  /\ ds_match_available (DeflateParams.deflateParams_switch ds l st) = ds_match_available ds
  /\ ds_pending (DeflateParams.deflateParams_switch ds l st) = ds_pending ds
  /\ ds_bi_valid (DeflateParams.deflateParams_switch ds l st) = ds_bi_valid ds
  /\ ds_bi_buf (DeflateParams.deflateParams_switch ds l st) = ds_bi_buf ds
  /\ ds_sym_next (DeflateParams.deflateParams_switch ds l st) = ds_sym_next ds.
Proof.
  intros ds l st. rewrite sw_form.
  destruct (Z.eqb_spec (ds_level ds) l) as [EL|NEL].
  - unfold swU. ZdDeqBaseU.pj. repeat split; reflexivity.
  - destruct (configuration_table l) as [[[g lz] n] c].
    destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)); [destruct (ds_matches ds =? 1)|];
      unfold swU; ZdDeqBaseU.pj; repeat split; reflexivity.
Qed.

(** the header normalization r_hn commutes with the switch (they write disjoint fields) *)
Lemma rhs_sw : forall ds l st,
  ZdRdiDefU.r_hs (DeflateParams.deflateParams_switch ds l st) = DeflateParams.deflateParams_switch (ZdRdiDefU.r_hs ds) l st.
Proof.
  intros ds l st. rewrite !sw_form. unfold ZdRdiDefU.r_hs, ZdRdiDefU.r_sg. ZdDeqBaseU.pj.
  destruct (ds_level ds =? l); [destruct ds; reflexivity|].
  destruct (configuration_table l) as [[[g lz] n] c].
  destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)); [destruct (ds_matches ds =? 1)|]; destruct ds; reflexivity.
Qed.
Lemma rzb_sw : forall ds l st,
  ZdRdiDefU.r_zb (DeflateParams.deflateParams_switch ds l st) = DeflateParams.deflateParams_switch (ZdRdiDefU.r_zb ds) l st.
Proof.
  intros ds l st. rewrite !sw_form. unfold ZdRdiDefU.r_zb. ZdDeqBaseU.pj.
  destruct (ds_level ds =? l); [destruct ds; reflexivity|].
  destruct (configuration_table l) as [[[g lz] n] c].
  destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)); [destruct (ds_matches ds =? 1)|]; destruct ds; reflexivity.
Qed.
Lemma rhn_sw : forall ds l st,
  ZdRdiDefU.r_hn (DeflateParams.deflateParams_switch ds l st) = DeflateParams.deflateParams_switch (ZdRdiDefU.r_hn ds) l st.
Proof.
  intros ds l st.
  pose proof (sw_keep ds l st) as (_ & _ & _ & _ & KST & _ & _ & _ & _ & _ & _ & _ & _ & KP & KBV & _).
  assert (HZ : ZdRdiDefU.r_hz (DeflateParams.deflateParams_switch ds l st) = ZdRdiDefU.r_hz ds)
    by (unfold ZdRdiDefU.r_hz, ZdRdiDefU.r_hdr4; rewrite KST, KP, KBV; reflexivity).
  unfold ZdRdiDefU.r_hn. rewrite HZ.
  destruct (ZdRdiDefU.r_hz ds); [rewrite rhs_sw, rzb_sw; reflexivity| apply rhs_sw].
Qed.

(** the fields the switch's premises read, through r_hn *)
Lemma rhn_keep : forall ds,
  ds_level (ZdRdiDefU.r_hn ds) = ds_level ds /\ ds_matches (ZdRdiDefU.r_hn ds) = ds_matches ds
  /\ ds_strategy (ZdRdiDefU.r_hn ds) = ds_strategy ds /\ ds_strstart (ZdRdiDefU.r_hn ds) = ds_strstart ds
  /\ ds_block_start (ZdRdiDefU.r_hn ds) = ds_block_start ds /\ ds_lookahead (ZdRdiDefU.r_hn ds) = ds_lookahead ds
  /\ ds_sym_next (ZdRdiDefU.r_hn ds) = ds_sym_next ds /\ ds_w_size (ZdRdiDefU.r_hn ds) = ds_w_size ds
  /\ ds_head (ZdRdiDefU.r_hn ds) = ds_head ds /\ ds_prev (ZdRdiDefU.r_hn ds) = ds_prev ds
  /\ ds_hash_size (ZdRdiDefU.r_hn ds) = ds_hash_size ds /\ ds_match_length (ZdRdiDefU.r_hn ds) = ds_match_length ds
  /\ ds_prev_length (ZdRdiDefU.r_hn ds) = ds_prev_length ds
  /\ ds_match_available (ZdRdiDefU.r_hn ds) = ds_match_available ds.
Proof.
  intros ds. unfold ZdRdiDefU.r_hn.
  destruct (ZdRdiDefU.r_hz ds); unfold ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg; ZdDeqBaseU.pj;
    repeat split; reflexivity.
Qed.

Theorem rdi_params_switch : ZdRdiStmtU.RDI_PARAMS_SWITCH.
Proof.
  intros ds z level strategy R4 RD HZ LR SR CC.
  change (swcc ds level strategy) in CC.
  destruct RD as (DW & DI0 & DG & HW & DA & LZ).
  pose proof (sw_keep ds level strategy)
    as (KL & KS & KG & KW & KST & KSS & KBS & KLA & KHW & KWS & KML & KPL & KMA & KP & KBV & KBB & KSN).
  (* the old level's range, from DI or from the header's DI *)
  assert (LvR : 0 <= ds_level ds <= 9).
  { destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G].
    - exact (DeflateInv.cf_level _ (proj1 (DI0 G))).
    - destruct (DG G) as ((DIG & _) & _). pose proof (DeflateInv.cf_level _ (proj1 DIG)) as X.
      pose proof (rhn_keep ds) as (E & _). rewrite E in X. exact X. }
  split; [| split; [| split; [| split; [| split]]]].
  - (* dwf *) intros G. rewrite KG in G. exact (dwf_switch ds level strategy (DW G) LR SR).
  - (* DI *) intros G. rewrite KG in G. exact (DI_switch ds level strategy (DI0 G) HZ LZ LR SR CC).
  - (* a header record: DIG through r_hn, the wrap facts kept *)
    intros G. rewrite KG in G. destruct (DG G) as ((DIG & BV & BB & H4 & GZ) & FW & W2).
    rewrite KST, KW. split; [| split; [exact FW| exact W2]].
    pose proof (rhn_keep ds) as (EL & EM & ES & ESS & EBS & ELA & ESN & EWS & EH & EP & EHS & EML & EPL & EMA).
    unfold ZdRdiDefU.r_DIG. rewrite rhn_sw, KBV, KBB, KST, KSN, KW.
    split; [| split; [exact BV| split; [exact BB| split; [exact H4| exact GZ]]]].
    apply DI_switch; [exact DIG | | | exact LR | exact SR |].
    + unfold ZdRdiStmtU.HZ1. rewrite EL, EM, ESS, EWS, EH, EP, EHS. exact HZ.
    + unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz, DeflateInv.lz_strat. rewrite EML, EPL, ELA, EL, ES, EMA, EBS, ESS. exact LZ.
    + unfold swcc. rewrite ES, EL, ESS, EBS, ELA, ESN. exact CC.
  - (* HWI *)
    unfold DeflateDeqLz.HWI. rewrite KSS, KLA, KHW, KWS, KL. destruct HW as (HW1 & HW2). split; [exact HW1|].
    intros Hl Hla. destruct (Z.eq_dec (ds_level ds) 0) as [L0|L0]; [| exact (HW2 L0 Hla)].
    exfalso.
    destruct (sw_cases ds level strategy LvR LZ LR CC) as [(_ & LA & _)|(_ & E0 & _)]; [unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hla; lia|].
    exact (Hl (proj2 E0 L0)).
  - (* the stream's adler: the wrap is kept *) rewrite KW. exact DA.
  - (* LZ0s: the lengths and the pending match are kept; the slow class may change only with no lookahead *)
    unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz, DeflateInv.lz_strat. rewrite KML, KPL, KLA, KMA, KBS, KSS, KL, KS.
    pose proof LZ as (LZ1 & LZ2 & LZ3 & LZ4 & LZ5). unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat in LZ3.
    split; [exact LZ1|]. split; [exact LZ2|]. split; [| split; [exact LZ4| exact LZ5]].
    intros [LA|NS]; [exact (LZ3 (or_introl LA))|].
    destruct (sw_cases ds level strategy LvR LZ LR CC) as [(_ & _ & _ & ML & PL & _)|(EST & _ & _ & E2)].
    + split; [exact ML|]. unfold MIN_MATCH in *. lia.
    + apply LZ3. right. intros (L4 & LS). apply NS. split; [exact (proj2 E2 L4)| rewrite EST; exact LS].
Qed.

