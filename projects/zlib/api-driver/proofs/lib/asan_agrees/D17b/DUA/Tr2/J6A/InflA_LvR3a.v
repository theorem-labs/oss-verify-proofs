(*                      (                     C5 DUA group A06, batch B7, written OK of the A06 planner          
         ,                  ):                                = the r2 ASan edition of         (     )                       
   (replay-free by grep -c), made by           's               (relabel log: -) +              ({'from': 19});
                   none. No statement line changed;      speed, proof only: the AmF assert(s) run lia on the cleared context {Am_F or AmFr, Fa1} first. Users:          's B3 / B4 (the InflA_Call texts) and my
                  walks. The 11-15 header follows. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): inf_leave's data_type store and updatewindow decision over the
   relation, the twin of           's lv_T3:
   - lv_T4A: strm->data_type := dtv s (InflA_Lv4a.ia_lv4_dt with lmemA_zw), lv2_K -> lv4_D;
   - lv_T5A: the decision (InflA_Lv5a's six walks): updatewindow's entry when needvA (J6U's needv over icvA's flush),
     else lv5_S; memory unchanged. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbRt6a IbLib6a IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMem6a InflMemS6a InflA_Lv2a InflA_Lv4a InflA_Lv5a InflA_En1a InflA_LvR0a InflA_LvR1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma icset_data_type_fieldsA : forall c m,
  ic_next_in (icset_data_type c m) = ic_next_in c /\ ic_avail_in (icset_data_type c m) = ic_avail_in c
  /\ ic_next_out (icset_data_type c m) = ic_next_out c /\ ic_avail_out (icset_data_type c m) = ic_avail_out c
  /\ ic_input (icset_data_type c m) = ic_input c /\ ic_outbuf (icset_data_type c m) = ic_outbuf c
  /\ ic_total_in (icset_data_type c m) = ic_total_in c /\ ic_total_out (icset_data_type c m) = ic_total_out c
  /\ ic_msg (icset_data_type c m) = ic_msg c /\ ic_adler (icset_data_type c m) = ic_adler c
  /\ ic_data_type (icset_data_type c m) = m.
Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section LvR3.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation flush := (ca_flush v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** J6U's needv, with icvA's flush *)
  Definition needvA (s : inflate_state) (r : iregs) : bool :=
    negb (is_wsize s =? 0)
    || (negb (ir_out r - ir_left r =? 0) && (is_mode s <? BAD) && ((is_mode s <? CHECK) || negb (flush =? Z_FINISH))).

  Local Ltac fs Fsl := apply Fsl; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
  Local Ltac cwo := apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                             | rewrite length_Z_to_le_bytes'; cbn; lia].

  (** strm->data_type := dtv s *)
  Lemma lv_T4A : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                        (M : word -> option byte),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO ->
    0 <= is_bits s < 64 -> - 2 ^ 31 <= is_last s < 2 ^ 31 -> 0 <= is_mode s < 2 ^ 31 ->
    getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 21 = zw SHB -> getr R 30 = zw (shadow_of (S + 8)) ->
    getr R 1 = zw (S + 8) ->
    (* zlib 1.4 (                 ): no a4 premise (InflA_Lv4a reloads bits' shadow pointer from frame 368) *)
    exists R' bs, mstepsF s6a_segs RNG (mkst R (zw lv2_K) M s6a_rom) (mkst R' (zw lv4_D) (wbytes M (zw (ZP + 88)) bs) s6a_rom)
      /\ bs = Z_to_le_bytes 4 (Infl6B.dtv s)
      /\ LMEMA v (mkW s (icset_data_type c (Infl6B.dtv s)) r) (wbytes M (zw (ZP + 88)) bs)
      /\ getr R' 16 = zw (S + 72) /\ getr R' 12 = zw (is_mode s)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 16]%bv = false -> getr R' q = getr R q).
  Proof.
    intros RNG s c r R M C FP HM Hput Hb Hl Hm G9 G18 G25 G22 G7.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_bits _ _ _ _ _ _ _ Sc) as CB. pose proof (isl_mode _ _ _ _ _ _ _ Sc) as CM.
    pose proof (isl_last _ _ _ _ _ _ _ Sc) as CL0.
    assert (CL : cell s6a_segs M (S + 12) 4 (is_last s mod 2 ^ 32)).
    { eapply cell_mod; [exact CL0 | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Rf : rng RNG FA 512) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA 512) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia)
      | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    destruct (ia_lv4_dt M R FA ZP S (is_bits s) (is_last s mod 2 ^ 32) (is_mode s) RNG G9 G18 G25 G22 G7
                ltac:(lia) ltac:(lia) ltac:(lia) Hb ltac:(apply Z.mod_pos_bound; lia) Hm ltac:(lia) ltac:(lia) DZS
                AmF Am_Z Am_S ZZ ZS ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) CB CL CM
                (la_map_Z _ _ _ HM) Rf Rz Rs Rzsh Rsh)
      as (R' & dt & MS & Edt & B16 & B12 & Fr).
    assert (Edt' : dt = Infl6B.dtv s).
    { rewrite Edt. unfold Infl6B.dtv. f_equal. f_equal. f_equal.
      destruct (Z.eqb_spec (is_last s mod 2 ^ 32) 0) as [E|E]; destruct (Z.eqb_spec (is_last s) 0) as [E'|E'];
        try reflexivity; exfalso.
      - apply E'. pose proof (Z.mod_pos_bound (is_last s) (2 ^ 32) ltac:(lia)). Z.div_mod_to_equations. lia.
      - apply E. rewrite E'. reflexivity. }
    rewrite Edt' in MS. clear Edt.
    exists R', (Z_to_le_bytes 4 (Infl6B.dtv s)). split; [exact MS|]. split; [reflexivity|].
    split.
    { pose proof (icset_data_type_fieldsA c (Infl6B.dtv s)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      pose proof (la_zs _ _ _ HM) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
      cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
      assert (HZ : izsA v (wbytes M (zw (ZP + 88)) (Z_to_le_bytes 4 (Infl6B.dtv s))) (icset_data_type c (Infl6B.dtv s))).
      { unfold izsA. rewrite E1, E2, E3, E4, E7, E8, E10, E11.
        split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [cwo; exact Y16|]. split; [cwo; exact Y24|].
        split; [cwo; exact Y32|]. split; [cwo; exact Y40|]. split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
        split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
        split; [cwo; exact Y96 | apply cell_write_same; [lia | cbn; lia]]. }
      pose proof (lmemA_zw v (mkW s c r) (icset_data_type c (Infl6B.dtv s)) M (wbytes M (zw (ZP + 88)) (Z_to_le_bytes 4 (Infl6B.dtv s))) C HM
                    ltac:(intros x Hx; rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia); reflexivity)
                    ltac:(intros x Hx; apply wbytes_grows; exact Hx) ltac:(cbn [w_r]; exact Hput)
                    ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZ) as K.
      cbn [wset_c w_s w_r] in K. exact K. }
    split; [exact B16|]. split; [exact B12 | exact Fr].
  Qed.

  (** updatewindow or not *)
  Lemma lv_T5A : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                        (M : word -> option byte),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO -> ic_next_out c = ir_put r ->
    0 <= ir_left r <= ir_out r -> ir_out r < 2 ^ 31 -> 0 <= is_wsize s < 2 ^ 31 -> 0 <= is_mode s < 2 ^ 31 ->
    getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 21 = zw SHB -> getr R 16 = zw (S + 72) ->
    (* zlib 1.4: s4 (x20) = out - left; the call's ra is x1 *)
    getr R 12 = zw (is_mode s) -> getr R 20 = zw (ir_out r - ir_left r) -> getr R 29 = zw (ir_left r) ->
    (needvA s r = true ->
       exists R', mstepsF s6a_segs RNG (mkst R (zw lv4_D) M s6a_rom) (mkst R' (zw AddrA.f_updatewindow) M s6a_rom)
         /\ getr R' 1 = zw lv5_RU /\ getr R' 10 = zw ZP /\ getr R' 11 = zw (P0 + ir_put r)
         /\ getr R' 12 = zw (ir_out r - ir_left r) /\ getr R' 19 = zw (ir_left r)
         /\ (forall q, reg_in q [1; 10; 11; 12; 13; 19]%bv = false -> getr R' q = getr R q))
    /\ (needvA s r = false ->
       exists R', mstepsF s6a_segs RNG (mkst R (zw lv4_D) M s6a_rom) (mkst R' (zw lv5_S) M s6a_rom)
         /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q)).
  Proof.
    intros RNG s c r R M C FP HM Hput Hno Hlo Hout Hws Hm G9 G18 G25 G16 G12 G26 G30.
    pose proof (la_outc _ _ _ HM) as C432. cbn [w_r] in C432.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_flush v C) as Cfl.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _).
    pose proof (isl_wsize _ _ _ _ _ _ _ (la_sc _ _ _ HM)) as CWS.
    pose proof (la_zs _ _ _ HM) as (_ & _ & _ & Y24 & _). cbn [w_c] in Y24. rewrite Hno in Y24.
    assert (Rf : rng RNG FA 512) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA 512) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia)
      | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    assert (C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (ZP + 24))) by (fs Fsl).
    assert (C232 : cell s6a_segs M (FA + 232) 8 flush) by (fs Fsl).
    pose proof (ia_lv5_callw M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush RNG
                  G9 G18 G25 G16 G12 G26 G30 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C368 C232 C432 Y24 Rf Rz Rs Rzsh) as Lw.
    pose proof (ia_lv5_skipo M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush RNG
                  G9 G18 G25 G16 G12 G26 G30 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C368 C232 C432 Y24 Rf Rz Rs Rzsh) as Lo.
    pose proof (ia_lv5_skipm M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush RNG
                  G9 G18 G25 G16 G12 G26 G30 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C368 C232 C432 Y24 Rf Rz Rs Rzsh) as Lm.
    pose proof (ia_lv5_callf M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush RNG
                  G9 G18 G25 G16 G12 G26 G30 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C368 C232 C432 Y24 Rf Rz Rs Rzsh) as Lf.
    pose proof (ia_lv5_callm M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush RNG
                  G9 G18 G25 G16 G12 G26 G30 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C368 C232 C432 Y24 Rf Rz Rs Rzsh) as Lcm.
    pose proof (ia_lv5_skipc M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush RNG
                  G9 G18 G25 G16 G12 G26 G30 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C368 C232 C432 Y24 Rf Rz Rs Rzsh) as Lc.
    unfold lv5_call_post in Lw, Lf, Lcm.
    unfold needvA, BAD, CHECK, Z_FINISH.
    destruct (Z.eqb_spec (is_wsize s) 0) as [W|W]; cbn [negb orb].
    - destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [O|O]; cbn [negb andb].
      + split; [intros Hc; discriminate Hc|]. intros _. destruct (Lo W ltac:(lia)) as (R' & MS & Fr).
        exists R'. split; [exact MS | intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].
      + destruct (Z.ltb_spec (is_mode s) 16209) as [B|B]; cbn [andb].
        * destruct (Z.eqb_spec flush 4) as [F|F]; cbn [negb orb].
          -- destruct (Z.ltb_spec (is_mode s) 16206) as [K|K]; cbn [orb].
             ++ split; [| intros Hc; discriminate Hc]. intros _. exact (Lcm W ltac:(lia) ltac:(lia) F).
             ++ split; [intros Hc; discriminate Hc|]. intros _. exact (Lc W ltac:(lia) ltac:(lia) F).
          -- rewrite orb_true_r. split; [| intros Hc; discriminate Hc]. intros _. exact (Lf W ltac:(lia) ltac:(lia) F).
        * split; [intros Hc; discriminate Hc|]. intros _. destruct (Lm W ltac:(lia) ltac:(lia)) as (R' & MS & Fr).
          exists R'. split; [exact MS | intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].
    - split; [| intros Hc; discriminate Hc]. intros _. exact (Lw W).
  Qed.
End LvR3.
End FXG.
