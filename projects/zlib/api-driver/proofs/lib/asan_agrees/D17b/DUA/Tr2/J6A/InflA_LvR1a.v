(*                      (                     C5 DUA group A06, batch B7, written OK of the A06 planner          
         ,                  ):                                = the r2 ASan edition of         (     )                       
   (replay-free by grep -c), made by           's               (relabel log: -) +              ({'from': 17});
                   none. No statement line changed;      speed, proof only: the AmF assert(s) run lia on the cleared context {Am_F or AmFr, Fa1} first, and the RESTORE application's arithmetic arguments without the separation disjunctions. Users:          's B3 / B4 (the InflA_Call texts) and my
                  walks. The 11-15 header follows. *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): inf_leave's first leg over the relation, the twin of           's
   lv_T1 up to the totals: from pca_leave (LMEMA, LREGA_leave) to lv1_A, with LMEMA for the model's RESTORE then the
   totals (J6U's sR / cR, then sT / cT; cTA is cT over icvA's input length):
   - ia_lv1r (InflA_Lv1a) with InflA_LenF4a's lmemA_restore (its store chain lf_mem1 is lv_memR);
   - ia_lv1t with lmemA_zw (the z_stream's two totals, lmemA_zagree) and lmemA_upd_total (state->total). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbRt6a IbLib6a IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMem6a InflMemS6a InflA_LenF4a InflA_Lv1a InflA_En1a InflA_LvR0a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section LvR1.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** the model's totals (J6U's cT over icvA's input length; the input counts the 4-byte pad) *)
  Definition cTA (c : icall) (r : iregs) : icall :=
    icset_total_out (icset_total_in c (wrap64 (ic_total_in c + wrap32 (NI - 4 - ir_have r))))
                    (wrap64 (ic_total_out c + (ir_out r - ir_left r))).
  Lemma cTA_fields : forall c r,
    ic_next_in (cTA c r) = ic_next_in c /\ ic_avail_in (cTA c r) = ic_avail_in c
    /\ ic_next_out (cTA c r) = ic_next_out c /\ ic_avail_out (cTA c r) = ic_avail_out c
    /\ ic_input (cTA c r) = ic_input c /\ ic_outbuf (cTA c r) = ic_outbuf c /\ ic_adler (cTA c r) = ic_adler c
    /\ ic_msg (cTA c r) = ic_msg c /\ ic_data_type (cTA c r) = ic_data_type c
    /\ ic_total_in (cTA c r) = wrap64 (ic_total_in c + wrap32 (NI - 4 - ir_have r))
    /\ ic_total_out (cTA c r) = wrap64 (ic_total_out c + (ir_out r - ir_left r)).
  Proof. intros c r. destruct c. repeat split; reflexivity. Qed.

  (** every range LMEMA reads outside the z_stream is apart from all of it (InflA_LenF4a's ia_rd_z_zs36, whole) *)
  Lemma ia_rd_z_Z : ictxA v -> forall a n, ia_rd_z v a n -> disj_franges [(ZP, 112)] a n.
  Proof.
    intros C.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_o_Z v C) as OZ.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_z in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - unfold ia_frd in H. exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
    - destruct H.
    - pose proof (ia_d_ZS v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZI v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZO v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZW v C) as D. unfold sep in D. lia.
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS ZP 112 P len x Am_Z (ia_shz_am v C P len HinP HL) HL ltac:(lia) Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS ZP 112 NF IA_NFR x Am_Z Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

  (** a change inside the z_stream keeps LMEMA, for the icall the z_stream now states *)
  Lemma lmemA_zw : forall (w : iw) (c' : icall) (M M' : word -> option byte),
    ictxA v -> LMEMA v w M -> (forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) -> M' x = M x) ->
    (forall x : word, M x <> None -> M' x <> None) -> 0 <= ir_put (w_r w) <= NO ->
    ic_input c' = ic_input (w_c w) -> ic_outbuf c' = ic_outbuf (w_c w) -> izsA v M' c' ->
    LMEMA v (wset_c w c') M'.
  Proof.
    intros w c' M M' C HM HO HG Hput Ei Eo Hzs.
    pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_am v C) as (Am_C & _ & _ & Am_Z & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    assert (HA : agree_out [(ZP, 112)] M M').
    { intros x Hx. apply HO. intros Hin. apply Hx. cbn [in_franges]. lia. }
    apply (lmemA_zagree v w c' M M' _ C HM HA HG); [| exact (ia_rd_z_Z C) | | exact Hput | exact Ei | exact Eo | exact Hzs].
    - apply (mem_inv_agree _ M M' HA); [| exact (la_inv _ _ _ HM)].
      intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]]. apply (la_map_Z _ _ _ HM). lia.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS ZP 112 CS IA_CSTK y Am_Z Am_C ltac:(unfold IA_CSTK; lia) Hin Hy).
  Qed.

  Local Ltac fs Fsl := apply Fsl; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
  Local Ltac cwo := apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                             | rewrite length_Z_to_le_bytes'; cbn; lia].

  (** RESTORE and the totals *)
  (* r7: the loop leaves with LMEMAN (frame 496 may hold a stale next n0, InflCtx6a r5), so LMEMA's record carries
     n0 here and in the post; the model reads the true next from s5 (LVARSA) *)
  Lemma lv_T1A : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (n0 rt : Z) (R : bvmap 5 word)
                        (M : word -> option byte),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c (irset_ret (irset_next r n0) rt)) M -> LREGA_leave v (mkW s c r) R ->
    0 <= ir_put r <= NO -> 0 <= ir_next r <= NI -> 0 <= ir_have r < 2 ^ 31 -> 0 <= ir_left r <= ir_out r ->
    ir_out r < 2 ^ 31 -> 0 <= ir_hold r < 2 ^ 64 -> 0 <= ir_bits r < 64 ->
    0 <= ic_total_in c < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 -> 0 <= is_total s < 2 ^ 64 ->
    exists R2 M2,
      mstepsF s6a_segs RNG (mkst R (zw pca_leave) M s6a_rom) (mkst R2 (zw lv1_A) M2 s6a_rom)
      /\ LMEMA v (mkW (Infl6B.sT (Infl6B.sR s r) r) (cTA (Infl6B.cR c r) r) (irset_ret (irset_next r n0) rt)) M2
      (* zlib 1.4 (                 ): a4 = &wrap, s4 = out - left (InflA_Lv1a.ia_lv1t) *)
      /\ getr R2 14 = zw (S + 16) /\ getr R2 20 = zw (ir_out r - ir_left r)
      /\ getr R2 11 = zw (ir_out r - ir_left r)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 20]%bv = false -> getr R2 q = getr R q)
      /\ agree_out [(ZP, 112); (S, 7176)] M M2 /\ (forall x, M x <> None -> M2 x <> None).
  Proof.
    intros RNG s c r n0 rt R M C FP HM HR Hput Hnx Hhv Hlf Hout Hhd Hbt Htin Htout Htot.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    destruct HR as (LF & LV & H27).
    destruct LF as (G2 & G8 & G9 & G18 & G25 & G23 & G20 & G7 & G22 & G29 & G3 & G4 & G10).
    destruct LV as (G21 & G24 & G26 & G19 & G30). cbn [w_r] in G21, G24, G26, G19, G30.
    pose proof (la_fr _ _ _ HM) as (Fsv & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _).
    pose proof (la_putc _ _ _ HM) as C448. cbn [w_r] in C448.
    assert (Rf : rng RNG FA 512) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA 512) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia)
      | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    (** RESTORE *)
    destruct (ia_lv1r M R FA ZP S (P0 + ir_put r) (ir_left r) (I0 + ir_next r) (ir_have r) (ir_hold r) (ir_bits r) RNG
                G9 G18 G25 G30 G21 G24 G26 G19 ltac:(first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ]) ltac:(first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ]) ltac:(first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ]) ltac:(first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ]) ltac:(first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ]) ltac:(first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ])
                ltac:(first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ]) Hhd Hbt ltac:(first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ]) ltac:(first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ]) DZS AmF Am_Z Am_S ZZ ZS
                ltac:(fs Fsl) C448 ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl)
                ltac:(fs Fsl) ltac:(fs Fsl) (la_map_Z _ _ _ HM) (la_map_S _ _ _ HM) Rf Rz Rs Rzsh Rsh)
      as (R1 & MS1 & Fr1).
    pose proof (lmemA_restoreN v s c (irset_ret r rt) n0 M C HM Hput Hnx ltac:(cbn [ir_have irset_ret]; lia)
                  ltac:(cbn [ir_left irset_ret]; lia)) as HM1.
    change (LMEMA v (mkW (Infl6B.sR s r) (Infl6B.cR c r) (irset_ret (irset_next r n0) rt))
                  (lv_memR M ZP S (P0 + ir_put r) (ir_left r) (I0 + ir_next r) (ir_have r) (ir_hold r) (ir_bits r)))
      in HM1.
    set (M1 := lv_memR M ZP S (P0 + ir_put r) (ir_left r) (I0 + ir_next r) (ir_have r) (ir_hold r) (ir_bits r))
      in *.
    (** the totals *)
    pose proof (la_fr _ _ _ HM1) as (_ & Fsl1).
    pose proof (la_outc _ _ _ HM1) as C376. cbn [w_r] in C376.
    pose proof (la_zs _ _ _ HM1) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    pose proof (isl_total _ _ _ _ _ _ _ (la_sc _ _ _ HM1)) as CT40.
    pose proof (Infl6B.cR_fields c r) as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11).
    destruct (ia_lv1t M1 R1 FA ZP S (ir_left r) (ir_have r) (ir_out r) (NI - 4) (ic_total_in (Infl6B.cR c r))
                (ic_total_out (Infl6B.cR c r)) (is_total s) RNG
                ltac:(rewrite (Fr1 9%bv eq_refl); exact G9) ltac:(rewrite (Fr1 18%bv eq_refl); exact G18)
                ltac:(rewrite (Fr1 21%bv eq_refl); exact G25) ltac:(rewrite (Fr1 29%bv eq_refl); exact G30)
                ltac:(rewrite (Fr1 27%bv eq_refl); exact G24) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(rewrite X7; lia) ltac:(rewrite X8; lia) Htot
                ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S
                (proj1 (proj2 (la_sh _ _ _ HM1))) (proj1 (la_sh _ _ _ HM1))
                ltac:(fs Fsl1) C376 ltac:(fs Fsl1) ltac:(fs Fsl1) ltac:(fs Fsl1) Y16 Y40 CT40
                (la_map_Z _ _ _ HM1) (la_map_S _ _ _ HM1) Rf Rz Rs Rzsh Rsh)
      as (R2 & MS2 & B14 & B20 & B11 & Fr2).
    (* the z_stream's totals, then state->total *)
    set (T1 := ic_total_in (Infl6B.cR c r) + (NI - 4 - ir_have r) mod 2 ^ 32) in *.
    set (T2 := ic_total_out (Infl6B.cR c r) + (ir_out r - ir_left r)) in *.
    set (M1z := wbytes (wbytes M1 (zw (ZP + 16)) (Z_to_le_bytes 8 T1)) (zw (ZP + 40)) (Z_to_le_bytes 8 T2)).
    pose proof (cTA_fields (Infl6B.cR c r) r) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    assert (HZ : izsA v M1z (cTA (Infl6B.cR c r) r)).
    { unfold izsA. rewrite E1, E2, E3, E4, E7, E9, E10, E11. subst M1z.
      change (8 * Z.of_nat 8) with 64.
      split; [cwo; cwo; exact Y0|]. split; [cwo; cwo; exact Y8|].
      split; [cwo; apply cell_write_same_eqA; [lia | change (8 * Z.of_nat 8) with 64; subst T1;
                rewrite wrap64_mod, wrap32_mod, Z.mod_mod by lia; reflexivity | lia | cbn; lia]|].
      split; [cwo; cwo; exact Y24|]. split; [cwo; cwo; exact Y32|].
      split; [apply cell_write_same_eqA; [lia | change (8 * Z.of_nat 8) with 64; subst T2;
                rewrite wrap64_mod, Z.mod_mod by lia; reflexivity | lia | cbn; lia]|].
      split; [exists ma; split; [cwo; cwo; exact Ym | exact Yok]|]. split; [cwo; cwo; exact Y56|]. split; [cwo; cwo; exact Y64|].
      split; [cwo; cwo; exact Y72|]. split; [cwo; cwo; exact Y80|]. split; [cwo; cwo; exact Y96 | cwo; cwo; exact Y88]. }
    assert (HO : forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) -> M1z x = M1 x).
    { intros x Hx. subst M1z.
      rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia).
      rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia). reflexivity. }
    pose proof (lmemA_zw (mkW (Infl6B.sR s r) (Infl6B.cR c r) (irset_ret (irset_next r n0) rt)) (cTA (Infl6B.cR c r) r) M1 M1z C HM1 HO
                  ltac:(intros x Hx; subst M1z; apply wbytes_grows; apply wbytes_grows; exact Hx) ltac:(cbn [w_r irset_ret irset_next ir_put]; lia)
                  ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZ) as K1.
    cbn [wset_c w_s w_r] in K1.
    pose proof (lmemA_upd_total v (mkW (Infl6B.sR s r) (cTA (Infl6B.cR c r) r) (irset_ret (irset_next r n0) rt)) M1z
                  (wrap64 (is_total s + (ir_out r - ir_left r))) C K1 ltac:(cbn [w_r irset_ret irset_next ir_put]; lia)) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    replace (Z_to_le_bytes 8 (wrap64 (is_total s + (ir_out r - ir_left r))))
      with (Z_to_le_bytes 8 (is_total s + (ir_out r - ir_left r))) in K2
      by (rewrite wrap64_mod; symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.Z_to_le_bytes_mod; lia).
    exists R2, (lv_memT M1 ZP S T1 T2 (is_total s + (ir_out r - ir_left r))).
    split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
    split; [unfold lv_memT; exact K2|].
    split; [exact B14|]. split; [exact B20|]. split; [exact B11|].
    split; [intros q Hq; rewrite (Fr2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)); apply Fr1; eapply reg_in_sub; [| exact Hq]; reflexivity|].
    split.
    { subst M1. unfold lv_memT, lv_memR.
      repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                       | rewrite length_Z_to_le_bytes'; intros y Hy; cbn [in_franges]; cbn in Hy; lia]).
      apply agree_out_refl. }
    intros x Hx. subst M1. unfold lv_memT, lv_memR. repeat apply wbytes_grows. exact Hx.
  Qed.
End LvR1.
End FXG.
