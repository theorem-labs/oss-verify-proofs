(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsStmtA ZdStmtA ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module FK:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module P:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdParamsStmtA.
Module Rep:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Definition stream_area L pv ds a := Rep.fp_strmA pv a \/ Rep.fp_blksA L (Rep.def_blksA ds) a.
Definition touched L pv ds so oc a := stream_area L pv ds a \/ so<=a<so+oc.
Lemma outside_append (w1 w2:list (Z*Z)) x : outside w1 x -> outside w2 x -> outside (w1++w2) x.
Proof. induction w1 as [|[l h] w1 ih];cbn;intuition. Qed.
Section Preserve.
Context {rc:runConstT}.
#[local] Abbreviation CI := (I.aci AI).
  Lemma in_ranges : forall L pv ds outp oc a,
    MemRel.in_franges (P.strm_rngsA L pv ds ++ [(outp, oc)]) a -> touched L pv ds outp oc a.
  Proof.
    intros L pv ds outp oc a. unfold P.strm_rngsA, touched, stream_area.
    cbn [app MemRel.in_franges]. intros [H|H]; [left; left; unfold Rep.fp_strmA; lia|].
    assert (G : forall ids, (forall b, In b ids -> In b (Rep.def_blksA ds)) ->
               MemRel.in_franges (flat_map (fun b => match L b with Some blk => [(snd (fst blk), snd blk)] | None => [] end)
                                           ids ++ [(outp, oc)]) a ->
               Rep.fp_blksA L (Rep.def_blksA ds) a \/ outp <= a < outp + oc).
    { induction ids as [|b ids IH]; intros SUB R; cbn [flat_map app MemRel.in_franges] in R.
      - destruct R as [R|[]]. right. lia.
      - revert R. destruct (L b) as [blk|] eqn:E; cbn [app MemRel.in_franges]; intros R.
        + destruct R as [R|R].
          * left. exists b, blk. split; [apply SUB; left; reflexivity|]. split; [exact E|].
            unfold ab3_addr, ab3_size. exact R.
          * apply IH; [intros b' Hb'; apply SUB; right; exact Hb'| exact R].
        + apply IH; [intros b' Hb'; apply SUB; right; exact Hb'| exact R]. }
    destruct (G (Rep.def_blksA ds) (fun b Hb => Hb) H) as [X|X]; [left; right; exact X| right; exact X].
  Qed.
  Lemma preserve : forall F RNG (s:PStateA) LA LBL m m' (X : Z -> Prop) (W WK : list (Z * Z)) sp,
    actx_siteA F -> (I.AHEAP AI) (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    FK.afake_geom (ac_L F) ->
    munch ((W ++ P.fake_ivlsA (ac_L F)) ++ [(ac_lo F, sp)]) m m' -> wmono psegsAUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> X a) W -> ac_lo F <= sp <= ac_sp F ->
    FrameA.fk_keep_out WK (LBa F LA LBL) m m' -> (forall a, MemRel.in_franges WK a -> X a) ->
    forall a, 0 <= a < 2^64 ->
      I.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None).
  Proof.
    intros F RNG s LA LBL m m' X W WK sp AOK HP GEO MU WM FW SPS FK WKX a Ha HC NX.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof GEO as (G4096 & GBLK & GTOP & _).
    set (FK0 := B.al_fake (ac_L F)) in *.
    unfold B.ablk, B.AIMG_HI,
      B.KLS in GBLK.
    unfold FK.FAKESZ in GTOP, GBLK.
    assert (F8 : FK0 mod 8 = 0) by (clear - G4096; Z.div_mod_to_equations; lia).
    split; [| intros Y; exact (WM _ Y)].
    assert (NWK : ~ MemRel.in_franges WK a) by (intros R; exact (NX (WKX a R))).
    assert (OW : outside W a).
    { clear - FW NX. induction FW as [|[lo hi] W' H1 _ IH]; cbn [outside]; [exact I|].
      split; [intros R; exact (NX (H1 a R))| exact IH]. }
    assert (MUa : ~ (FK0 <= a < FK0 + 11571200) -> ~ (shadow_of FK0 <= a < shadow_of FK0 + 11571200 / 8) ->
                  ~ (ac_lo F <= a < sp) -> m' (Mem.wa a) = m (Mem.wa a)).
    { intros N1 N2 N3. apply MU. rewrite Mem.wa_unsigned by lia.
      apply outside_append; [apply outside_append; [exact OW|]|].
      - unfold P.fake_ivlsA, FK.FAKESZ. fold FK0.
        cbn [outside]. split; [exact N1| split; [exact N2| exact I]].
      - cbn [outside]. split; [exact N3| exact I]. }
    unfold I.aclient_addr in HC.
    destruct HC as [H|[(iv & Hiv & Hr)|[HB|(a' & Ha' & Ea)]]].
    -
      apply MUa; [lia| |lia]. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      unfold HIGHMEM_LO in *. clear - H SPS ALO AL GBLK GTOP. Z.div_mod_to_equations. lia.
    -
      pose proof (I.AI_aci_img AI iv Hiv) as X1.
      unfold B.AIMG_HI in X1.
      apply MUa; [lia| |lia]. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - Hr X1 GBLK. Z.div_mod_to_equations. lia.
    -
      exact (FK a Ha NWK (or_introl HB)).
    -
      destruct Ha' as [STK|[(iv & Hiv & Hr)|FKa]].
      + apply MUa.
        * rewrite Ea. unfold AsanEmbed.shad,
            AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - STK AH GBLK. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold AsanEmbed.shad,
            AsanEmbed.ASHOFF, shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - STK AH GBLK GTOP F8. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold AsanEmbed.shad,
            AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          unfold HIGHMEM_LO in *. clear - STK AH ALO AL SPS. Z.div_mod_to_equations. lia.
      + pose proof (I.AI_aci_img AI iv Hiv) as X1.
        pose proof (I.AI_aci_lo AI iv Hiv) as X2.
        unfold B.AIMG_HI in X1.
        apply MUa.
        * rewrite Ea. unfold AsanEmbed.shad,
            AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - Hr X1 X2 GBLK. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold AsanEmbed.shad,
            AsanEmbed.ASHOFF, shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - Hr X1 X2 GBLK F8. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold AsanEmbed.shad,
            AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          unfold HIGHMEM_LO in *. clear - Hr X1 X2 ALO AL SPS. Z.div_mod_to_equations. lia.
      + apply (FK a Ha NWK). right. exists a'. split; [exact FKa|].
        rewrite Ea. unfold AsanEmbed.shad,
          AsanEmbed.ASHOFF, shadow_of, SHB. lia.
  Qed.
End Preserve.
