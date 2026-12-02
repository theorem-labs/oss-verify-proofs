(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCtxAU GzipOutputCallFAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry A_infwHPtop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InflateArms Inflate
  GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import Callee6iaF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import ItRec6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_ItBra. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflHdSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_En6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_infwHPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHpA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcItBraA.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Section HPZm.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
   
Section Shadow.
  Variable v : icvA.
  Context (C : GzipOutputCtxAU.ictxA v).
  Local Notation NO := (ca_NO v). Local Notation P0 := (ca_P0 v).
  Local Notation CS := (ca_CSP v - IA_CSTK).
  Lemma table_shadow : forall P n, AddrAUS.d_inflate_table__lbase <= P -> P + n <= (addr! (AddrAUS.d_inflate_table__dext + 0x40)) -> 0 < n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (ia_mf_rngs v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P n)).
  Proof using C rc.
    intros P n H1 H2 H3 x Hx Hin.
    pose proof (GzipOutputCtxAU.ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & _).
    pose proof (GzipOutputCtxAU.ia_CShi v C) as Chi.
    assert (AmP : NO = 0 \/ amem_rng P0 NO).
    { destruct (Z.eq_dec NO 0) as [E|E]; [left; exact E | right; apply Am_P; pose proof (GzipOutputCtxAU.ia_P0 v C); lia]. }
    clear Am_P.
     
    assert (Hx' : 2147450880 + (addr! (AddrAUS.d_inflate_table__lbase / 8)) <= x < 2147450880 + (addr! ((AddrAUS.d_inflate_table__dext + 0x40 + 7) / 8))).
    { rewrite ShadowSym.shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
      change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.to_euclidean_division_equations; lia).
      Z.to_euclidean_division_equations; lia. }
    unfold ia_mf_rngs in Hin. cbn [in_franges] in Hin.
     
    assert (ShC : 2147450880 + (addr! ((AddrAUS.d_inflate_table__dext + 0x40 + 7) / 8)) <= shadow_of CS).
    { rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. unfold HIGHMEM_LO in Chi.
      Z.to_euclidean_division_equations; lia. }
    unfold amem_rng, SHB, HIGHMEM_LO, IA_NFR in *. destruct Hin as [H|[H|[H|[H|[H|[H|[H|[]]]]]]]]; lia.
  Qed.
End Shadow.
  Hypothesis FSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameShA.frame_sh_a AI.
  Hypothesis FBLK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameShA.frame_blk_a AI.

  

  Lemma HP_mfXZ : forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (put0 put1 : Z) (M M' : word -> option byte)
      (XW : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.ivl),
    GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI v RNG M -> Forall (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHPA.xw_okI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_LB v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_L v)) XW ->
    (forall x : word, M x <> None -> M' x <> None) ->
    (forall x : word,
       ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v) <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v) -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v + 32 <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v + 36)
       -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v)
       -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK) <= bv_unsigned x
             < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK))
       -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_S v <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_S v + 7176) -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v + 112)
       -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v + put0 <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v + put1)
       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside XW (bv_unsigned x)
       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.scr_keepA v (bv_unsigned x) -> M' x = M x) ->
    0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI v RNG M'.
  Proof using FBLK FSH.
    intros v RNG put0 put1 M M' XW C (HC & st & HM) HXB G E H0 H1. split; [exact HC|]. exists st.
    destruct HC as (CST & _ & _ & DJF & NFB & HCL & SCRF). destruct HM as [Hh T1 T2 T3 T4 Sw].
    pose proof (ic_fk _ _ _ _ _ CST) as GBLK. pose proof (ic_lb _ _ _ _ _ CST) as CLB.
    pose proof (ABase.ablk_lin _ _ GBLK) as (GL1 & GL2 & GL3 & GL4).
    

    assert (DJM : forall a0 n0, (ia_rdn v a0 n0 \/ (fa_ofA (ca_sp v) <= a0 /\ a0 + n0 <= ca_sp v)
                     \/ (a0 = ca_CSP v - IA_CSTK /\ n0 = IA_CSTK)
                     \/ (a0 = shadow_of (ca_CSP v - IA_CSTK) /\ n0 = Z.of_nat (nshz (ca_CSP v - IA_CSTK) IA_CSTK))) ->
              forall x, a0 <= x < a0 + n0 -> ABase.al_fake (ca_L v) + 88 <= x < ABase.al_fake (ca_L v) + 36864 ->
              in_franges (fake_out (ca_L v)) x -> False).
    { intros a0 n0 Hr x Hx Hm Hf. destruct (DJF a0 n0 Hr) as [D|(_ & K)]; [exact (D x Hx Hf)|].
      destruct (K x Hx) as [(cls & A & n & Hin & HA)|(x' & (cls & A & n & Hin & HA) & Ex)].
      - destruct (FBLK _ _ _ _ _ _ Hh Hin) as [B|B]; cbn [ABase.ab_addr ABase.ab_size] in B; lia.
      - pose proof (ABase.ablk_lin _ _ (CLB _ Hin)) as AB. cbn [ABase.ab_addr ABase.ab_size] in AB.
        subst x. rewrite ShadowSym.shadow_of_div in Hm. change (2 ^ 3) with 8 in Hm.
        clear -AB HA Hm GBLK. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
        Z.to_euclidean_division_equations; lia. }
     
    assert (FIX : forall a, ABase.al_fake (ca_L v) + 88 <= a < ABase.al_fake (ca_L v) + 36864 ->
              fk_metaA v a -> M' (Mem.wa a) = M (Mem.wa a)).
    { intros a Ha Hk.
      assert (Ua : bv_unsigned (Mem.wa a) = a).
      { apply Mem.wa_unsigned. unfold AFake_iface.FAKESZ in GL4. change (2 ^ 47) with 140737488355328 in GL4.
        change (2 ^ 64) with 18446744073709551616. lia. }
      assert (Fa : in_franges (fake_out (ca_L v)) a)
        by (unfold fake_out; cbn [in_franges]; left; unfold AFake_iface.FAKESZ; lia).
      apply E; rewrite Ua.
      - intros Hx. refine (DJM (fa_ofA (ca_sp v)) (ca_sp v - fa_ofA (ca_sp v)) _ a _ Ha Fa); [|lia].
        right. left. lia.
      - intros Hx. destruct NFB as [NFK|[_ NFR]].
        + destruct (NFK a ltac:(unfold IA_NFR; lia)) as (cls & A & n & Hin & Ha').
          destruct (FBLK _ _ _ _ _ _ Hh Hin) as [B|B]; cbn [ABase.ab_addr ABase.ab_size] in B; lia.
        + exact (NFR a ltac:(unfold IA_NFR; lia) Fa).
      - intros Hx. refine (DJM (ca_CSP v - IA_CSTK) IA_CSTK _ a _ Ha Fa); [|lia].
        right. right. left. split; reflexivity.
      - intros Hx. refine (DJM (shadow_of (ca_CSP v - IA_CSTK)) (Z.of_nat (nshz (ca_CSP v - IA_CSTK) IA_CSTK)) _ a _ Ha Fa);
          [|lia].
        right. right. right. split; reflexivity.
      - intros Hx. refine (DJM (ca_S v) 7176 _ a _ Ha Fa); [|lia].
        left. unfold ia_rdn. right. right. right. left. lia.
      - intros Hx. refine (DJM (ca_ZP v) 112 _ a _ Ha Fa); [|lia].
        left. unfold ia_rdn. right. right. left. lia.
      - intros Hx. refine (DJM (ca_P0 v) (ca_NO v) _ a _ Ha Fa); [|lia].
        left. unfold ia_rdn. right. right. right. right. right. left. lia.
      - apply (xw_outsideI (ca_LB v) (ca_L v) XW a HXB).
        + intros b Hin. destruct (FBLK _ _ _ _ _ _ Hh Hin) as [B|B]; lia.
        +  
          clear -Ha GBLK. rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8.
          unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
          Z.to_euclidean_division_equations; lia.
      - right. right. right. exact Hk. }
    assert (HDR : AInstanceF.fk_hdr_same (ca_L v) M M').
    { intros a Ha. apply FIX; [lia | left; exact Ha]. }
    assert (FLG : AInstanceF.fk_flags_same (ca_L v) M M').
    { intros c pos Hc Hp. pose proof (AFake_iface.fk_flag_range (ca_L v) c pos Hc Hp).
      apply FIX; [lia|]. right. exists c, pos. split; [exact Hc|]. split; [exact Hp | reflexivity]. }
     
    assert (HA : agree_out (ia_mf_rngs v ++ ivl_fr XW ++ fake_out (ca_L v)) M M').
    { intros x Hn.
      assert (Hn1 : ~ in_franges (ia_mf_rngs v) (bv_unsigned x))
        by (intros H; apply Hn, in_franges_appA; left; exact H).
      assert (Hn2 : ~ in_franges (ivl_fr XW) (bv_unsigned x))
        by (intros H; apply Hn, in_franges_appA; right; apply in_franges_appA; left; exact H).
      assert (Hn3 : ~ in_franges (fake_out (ca_L v)) (bv_unsigned x))
        by (intros H; apply Hn, in_franges_appA; right; apply in_franges_appA; right; exact H).
      clear Hn. unfold ia_mf_rngs in Hn1. cbn [in_franges] in Hn1.
      apply E; try (intros H; apply Hn1; lia).
      - exact (outside_of_frI XW _ Hn2).
      - left. intros Hin. exact (Hn3 (SCRF _ Hin)). }
    

    assert (TD : forall P n, AddrAUS.d_inflate_table__lbase <= P -> P + n <= (addr! (AddrAUS.d_inflate_table__dext + 0x40)) -> 0 < n ->
              disj_franges (ia_mf_rngs v ++ ivl_fr XW ++ fake_out (ca_L v)) (shadow_of P) (Z.of_nat (nshz P n))).
    { intros P n Hp1 Hp2 Hn x Hx Hin.
      

      assert (Hx' : 2147450880 + addr! (AddrAUS.d_inflate_table__lbase / 8) <= x
                    < 2147450880 + addr! ((AddrAUS.d_inflate_table__dext + 0x40 - 1) / 8 + 1)).
      { rewrite ShadowSym.shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
        change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.to_euclidean_division_equations; lia).
        Z.to_euclidean_division_equations; lia. }
      apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [exact (table_shadow v C P n Hp1 Hp2 Hn x Hx Hin)|].
      apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
      - destruct (xw_frI _ XW x HXB Hin) as ([lo hi] & [(b & Hb & B1 & B2)|[B1 B2]] & Bx); cbn [fst snd] in *.
        + pose proof (CLB b Hb) as AB. clear -Hx' B1 B2 Bx AB. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in AB. lia.
        + clear -Hx' B1 B2 Bx GBLK. rewrite ShadowSym.shadow_of_div in B1, B2. change (2 ^ 3) with 8 in B1, B2.
          unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
          Z.to_euclidean_division_equations; lia.
      - unfold fake_out in Hin. cbn [in_franges] in Hin. rewrite ShadowSym.shadow_of_div in Hin.
        change (2 ^ 3) with 8 in Hin.
        clear -Hx' Hin GBLK. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
        Z.to_euclidean_division_equations; lia. }
    constructor.
    - refine (FSH (ca_L v) RNG st (ca_LB v) M M'
                (ivl_ne (ia_mf_ivls v) ++ XW ++ [(ABase.al_fake (ca_L v), ABase.al_fake (ca_L v) + AFake_iface.FAKESZ);
                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (ABase.al_fake (ca_L v)),
                                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (ABase.al_fake (ca_L v))
                                          + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen AFake_iface.FAKESZ)])
                Hh _ _ _ HDR FLG).
      + intros x Hout. apply outside_appI in Hout. destruct Hout as [Hout HoutF].
        apply outside_neI in Hout.
        apply outside_appI in HoutF. destruct HoutF as [OX HoutF].
        unfold ia_mf_ivls in Hout. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hout, HoutF.
        destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _). destruct HoutF as (O8 & O9 & _).
        apply E; [exact O1 | exact O2 | exact O3 | exact O4 | exact O5 | exact O6 | intros Hp; apply O7; lia | exact OX |].
        left. intros Hin. apply SCRF in Hin. unfold fake_out in Hin. cbn [in_franges] in Hin.
        rewrite shad_shadow_ofI in O9. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen in O9.
        change (Z.shiftr AFake_iface.FAKESZ 3) with (AFake_iface.FAKESZ / 8) in O9. lia.
      + intros x Hx. exact (wview_grows _ M M' x G Hx).
      + apply Forall_app. split; [apply Forall_neI; refine (Forall_impl _ _ HCL); intros iv Hiv Hne; left; exact (Hiv Hne)|].
        apply Forall_app. split.
        * refine (Forall_impl _ _ HXB). intros iv [Hiv|[B1 B2]]; [left; right; left; exact Hiv|].
          right. right. rewrite shad_shadow_ofI. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen.
          change (Z.shiftr AFake_iface.FAKESZ 3) with (AFake_iface.FAKESZ / 8). lia.
        * constructor; [cbv beta; right; left; cbn [fst snd]; lia|].
          constructor; [cbv beta; right; right; cbn [fst snd]; lia|]. constructor.
    - exact (shz_agree s6a_segs _ M M' AddrAUS.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) HA (TD AddrAUS.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz_agree s6a_segs _ M M' AddrAUS.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) HA (TD AddrAUS.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs _ M M' AddrAUS.d_inflate_table__dbase 64 HA (TD AddrAUS.d_inflate_table__dbase 64 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
    - exact (shz0_agree s6a_segs _ M M' AddrAUS.d_inflate_table__dext 64 HA (TD AddrAUS.d_inflate_table__dext 64 ltac:(lia) ltac:(lia) ltac:(lia)) T4).
    - unfold stk_shw, shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *. destruct Sw as (A1 & A2 & A3).
      split; [exact A1|]. split; [exact A2|]. intros i Hi. exact (wview_grows s6a_segs M M' _ G (A3 i Hi)).
  Qed.

   
  Theorem HP_mfIZ : forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (put0 put1 : Z) (M M' : word -> option byte),
    GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI v RNG M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI v RNG M'.
  Proof using FBLK FSH.
    intros v RNG put0 put1 M M' C HM (_ & G & E) H0 H1.
    refine (HP_mfXZ v RNG put0 put1 M M' [] C HM (Forall_nil _) G _ H0 H1).
    intros x O1 O2 O3 O4 O5 O6 O7 _ _. exact (E x O1 O2 O3 O4 O5 O6 O7).
  Qed.

   
  Theorem HP_mfSIZ : forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (put0 put1 : Z) (M M' : word -> option byte),
    GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI v RNG M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.MFRAMEA v put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI v RNG M'.
  Proof using FBLK FSH.
    intros v RNG put0 put1 M M' C HM (_ & G & E) H0 H1.
    refine (HP_mfXZ v RNG put0 put1 M M' [] C HM (Forall_nil _) G _ H0 H1).
    intros x O1 O2 O3 O4 O5 O6 O7 _ K. exact (E x O1 O2 O3 O4 O5 O6 O7 K).
  Qed.

   
  Theorem HP_enIZ : forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M M1 : word -> option byte),
    GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI v RNG M ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHPA.inblkI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_LB v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v) 24 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_L v)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v) + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_L v)) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_En6a.en_F v ++ [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_S v + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI v RNG M1.
  Proof using FBLK FSH.
    intros v RNG M M1 C HM HB HS1 HS2 AG G.
    pose proof (GzipOutputCtxAU.ia_P0 v C) as (_ & _ & HNO & _).
    refine (HP_mfXZ v RNG 0 0 M M1 [(ca_NF v, ca_NF v + 24); (shadow_of (ca_NF v), shadow_of (ca_NF v) + 8)] C HM _ G _
              ltac:(lia) ltac:(lia)).
    - constructor; [left; cbn [fst snd]; replace (ca_NF v + 24 - ca_NF v) with 24 by lia; exact HB|].
      constructor; [right; cbn [fst snd]; lia|]. constructor.
    - intros x O1 O2 O3 O4 O5 O6 _ OX _. apply AG. unfold InflA_En6a.en_F.
      cbn [app in_franges OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in *.
      destruct OX as (OX1 & OX2 & _). intros [H|[H|[H|[H|[H|[]]]]]].
      + apply O1. lia.
      + apply OX1. lia.
      + apply OX2. lia.
      + apply O3. lia.
      + apply O5. lia.
  Qed.
Local Notation ablk3 := (AsanCtrl.aptr * Z * Z)%type.
Local Notation FKBo0 F := (ABase.mkABlock (ABase.ABFake 0) F (AFake_iface.fk_fsize 0)).
  Theorem hook_frame : forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (LB LBL : list ablk3) (FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (m' : word -> option byte) (put0 : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_LB v = FKBo0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v) :: map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwEntry.infw_fkokA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_L v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_L v) mod 8 = 0 ->
    GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI v RNG m' -> 0 <= put0 ->
    GzipOutputCallFAU.hpkA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI) RNG m' put0.
  Proof using FSH FBLK.
    intros v RNG LB LBL FK m' put0 ELB FOK F8 C HM H0 M1 M2 p Hp AG1 GR1 MF.
    destruct (A_infwHPtop.nf_okA v LB LBL FK ELB FOK F8) as (NB & S1 & S2).
    pose proof (HP_enIZ v RNG m' M1 C HM NB S1 S2 AG1 GR1) as HM1.
    exact (HP_mfSIZ v RNG put0 p M1 M2 C HM1 MF H0 Hp).
  Qed.
End HPZm.
End FXG.
