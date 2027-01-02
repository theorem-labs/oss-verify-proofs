(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Arr Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflMemS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_uwLmA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInflateStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcUwKitA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Unset Lia Cache. Local Unset Nia Cache. Local Unset Nra Cache.
                                                                                                                  
                                                                                            
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section ClientZ.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA.
  Variable CI : list (Z * Z).
  Variable LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK).
  Local Notation aclient := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB).

                                                                                                                     
                                                   
  Definition hk_okZA (a : Z) : Prop :=
    aclient CSP a /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressInflateStmtA.zcXA a /\ ~ (S + 68 <= a < S + 96)
    /\ ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (CSP - 112 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (CSP - 112)).

  Lemma agree_of_okZA : forall M M' a n,
    (forall a0, 0 <= a0 < 2 ^ 64 -> hk_okZA a0 -> M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a0) = M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a0)) ->
    (forall x, a <= x < a + n -> hk_okZA x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' a n.
  Proof.
    intros M M' a n H HX x Hx. pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
    rewrite <- (MState.Z_to_bv_bv_unsigned x). apply H; [lia | apply HX; lia].
  Qed.

  Lemma not_hookZA : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= a -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressInflateStmtA.zcXA a.
  Proof. intros a H X. pose proof (ZcUwKitA.zcXA_imgZ a X). lia. Qed.

                                                                                         
  Lemma ok_app_safe : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> aclient CSP x -> ~UncompressInflateStmtA.zcXA x -> ~ (S + 68 <= x < S + 96) ->
    x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= x -> hk_okZA x.
  Proof.
    intros x C Hc Hi Hs Ha. pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    split; [exact Hc|]. split; [exact Hi|]. split; [exact Hs|].
    unfold Callee6a.AM_STK, IA_CSTK, HIGHMEM_LO in *. unfold shadow_of, SHB in *.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.to_euclidean_division_equations. lia.
  Qed.
  Lemma ok_appZA : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> aclient CSP x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= x -> ~ (S + 68 <= x < S + 96) ->
    x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= x -> hk_okZA x.
  Proof. intros;apply ok_app_safe;auto using not_hookZA. Qed.

                                                                        
  Lemma ok_shadowZA : forall a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= a' < 2 ^ 47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a'
     \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake LB a') -> 0 <= a' < 2 ^ 47 ->
    ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (CSP - 112 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (CSP - 112)) -> hk_okZA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a').
  Proof.
    intros a' C Ha' Hr He. pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
    { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.to_euclidean_division_equations. lia. }
    split.
    - do 3 right. exists a'. split; [exact Ha'|].
      unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. lia.
    - split; [apply not_hookZA; unfold SHB in SR; lia|]. split; [|exact He].
      unfold amem_rng in Am_S. unfold SHB, HIGHMEM_LO in *. lia.
  Qed.

                                                                       
  Lemma shadow_inv8ZA : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (8 * (x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)) = x.
  Proof.
    intros x H. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z.mul_comm, Z.div_mul by lia. lia.
  Qed.

  Lemma lmemA_agreeZA : forall (M M' : word -> option byte) (lo : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v ->
    (forall a, 0 <= a < 2 ^ 64 -> hk_okZA a -> M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)) ->
    CSP <= FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo <= CS ->
    (exists cls k, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) NF k) LB /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_NFR <= k) ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= ZP
               /\ ZP + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b) ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= I0+4
               /\ I0 + NI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                             + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b) ->
    (0 < NO -> (exists b, In b LB /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= P0
               /\ P0 + NO <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                             + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b) \/ GzipUserPlacement.fixed CI P0 NO) ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= S
               /\ S + 7176 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b) ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_ORDER /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_DISTFIX + 128 <= snd iv) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' ZP 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' (I0+4) (NI-4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' P0 NO /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' FA (sp - FA)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' NF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_NFR /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' S 68 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' (S + 96) 7080
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_LENFIX) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_LENFIX 2048))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_DISTFIX) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_DISTFIX 128))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_ORDER) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_ORDER 38))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF) 8
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (CSP - 112 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.agree_onA M M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (CSP - 112)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CSP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (CSP - 112)).
  Proof.
    intros M M' lo C HF HFA HLO HCS (cls & kN & INF & KN) (bZ & INZ & BZ1 & BZ2) (bI & INI & BI1 & BI2) HPb
      (bS & INS & BS1 & BS2) (iv & INC & IV1 & IV2).
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2).
    pose proof (ia_o_Z v C) as OZ. pose proof (ia_o_S v C) as OS. pose proof (ia_d_NC v C) as DNC.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold IA_SAVE, IA_NFR, IA_CSTK, Callee6a.AM_STK in *. unfold amem_rng in Am_C, Am_F, Am_N, Am_Z, Am_S, Am_I.
    unfold ATOP_MAX, ATOP_MIN in *.
                                
    assert (OBJ : forall b P n, In b LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= P ->
                  P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                           + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b ->
                  AddrAUS.img_hi <= P -> (forall x, P <= x < P + n -> ~ (S + 68 <= x < S + 96)) ->
                  (P + n <= SHB \/ HIGHMEM_LO <= P) -> 0 <= P -> P + n <= 2 ^ 64 -> agree_onA M M' P n).
    { intros b P n Hb H1 H2 H3 H4 H5 H6 H7. apply (agree_of_okZA M M' P n HF). intros x Hx.
      apply ok_appZA; [exact C | | | exact (H4 x Hx) |].
      2: lia.
      2: unfold SHB in *; lia.
      do 2 right; left. exists b. split; [exact Hb | lia]. }
    split.
    { apply (OBJ bZ); [exact INZ | lia | lia | lia | | unfold SHB in *; lia | lia | lia].
      intros x Hx Hs. pose proof (ia_d_ZS v C) as D. unfold sep in D. lia. }
    split.
    { apply (OBJ bI); [exact INI | lia | lia | | | unfold SHB in *; lia | lia | lia].
      - pose proof (ia_o_I v C ltac:(lia)). lia.
      - intros x Hx Hs. pose proof (ia_d_SI v C ltac:(lia)) as D. unfold sep in D. lia. }
    split.
    { destruct (Z_lt_le_dec 0 NO) as [Hn|Hn].
      - apply (agree_of_okZA M M' P0 NO HF). intros x hx. apply ok_app_safe.
        + exact C.
        + destruct (HPb Hn) as [(block & live & low & high)|fixed].
          * do 2 right;left;exists block;split;[exact live|lia].
          * exact (GzipUserPlacement.client CI LB CSP P0 NO x fixed hx).
        + destruct (ia_output_location v C Hn) as [heap|fixed].
          * apply not_hookZA;lia.
          * exact (GzipUserPlacement.counters P0 NO x fixed hx).
        + pose proof (ia_d_SP v C Hn) as apart;unfold sep in apart;lia.
        + specialize (Am_P Hn);unfold amem_rng,SHB in *;lia.
      - intros x Hx. exfalso. lia. }
    split.
    { apply (agree_of_okZA M M' FA (sp - FA) HF). intros x Hx.
      apply ok_appZA; [exact C | left; lia | lia | | unfold SHB, HIGHMEM_LO in *; lia].
      intros Hs. exact (proj1 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(lia)). }
    split.
    { apply (agree_of_okZA M M' NF 64 HF). intros x Hx.
      apply ok_appZA; [exact C | | lia | | unfold SHB, HIGHMEM_LO in *; lia].
      - do 2 right; left. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) NF kN).
        split; [exact INF | cbn; lia].
      - intros Hs. exact (proj2 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(unfold IA_NFR; lia)). }
    split.
    { apply (OBJ bS); [exact INS | lia | lia | lia | intros x Hx Hs; lia | unfold SHB in *; lia | lia | lia]. }
    split.
    { apply (OBJ bS); [exact INS | lia | lia | lia | intros x Hx Hs; lia | unfold SHB in *; lia | lia | lia]. }
                           
    assert (SHR : forall lo8 n8, SHB <= lo8 -> lo8 + n8 <= HIGHMEM_LO ->
                  (forall x, lo8 <= x < lo8 + n8 ->
                     (ATOP <= 8 * (x - SHB) < 2 ^ 47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI (8 * (x - SHB))
                      \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake LB (8 * (x - SHB)))
                     /\ ~ (shadow_of (CSP - 112 - 4096) <= x < shadow_of (CSP - 112))) ->
                  agree_onA M M' lo8 n8).
    { intros lo8 n8 H1 H2 H3. apply (agree_of_okZA M M' lo8 n8 HF). intros x Hx.
      destruct (H3 x Hx) as (Hk & He).
      rewrite <- (shadow_inv8ZA x ltac:(lia)). apply ok_shadowZA; [exact C | exact Hk | unfold SHB, HIGHMEM_LO in *; lia |].
      rewrite (shadow_inv8ZA x ltac:(lia)). exact He. }
    assert (SHO : forall P, 0 <= P -> shadow_of P = P / 8 + SHB)
      by (intros P HP; unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (TAB : forall P len, IA_ORDER <= P -> P + len <= IA_DISTFIX + 128 -> 0 < len -> P mod 8 = 0 ->
                  agree_onA M M' (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H1 H2 H3 H4. unfold IA_ORDER, IA_DISTFIX in *.
      assert (NZ : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.to_euclidean_division_equations; lia). reflexivity. }
      rewrite NZ, SHO by lia. apply SHR; [unfold SHB; Z.to_euclidean_division_equations; lia
                                        | unfold SHB, HIGHMEM_LO; Z.to_euclidean_division_equations; lia|].
      intros x Hx. split.
      - right; left. exists iv. split; [exact INC|]. unfold SHB in *. Z.to_euclidean_division_equations. lia.
      - rewrite !SHO by lia. unfold SHB in *. Z.to_euclidean_division_equations. lia. }
    split; [apply TAB; unfold IA_LENFIX, IA_ORDER, IA_DISTFIX; first [reflexivity | lia]|].
    split; [apply TAB; unfold IA_LENFIX, IA_ORDER, IA_DISTFIX; first [reflexivity | lia]|].
    split; [apply TAB; unfold IA_LENFIX, IA_ORDER, IA_DISTFIX; first [reflexivity | lia]|].
    split.
    { rewrite SHO by lia. apply SHR; [unfold SHB; Z.to_euclidean_division_equations; lia
                                    | unfold SHB, HIGHMEM_LO; Z.to_euclidean_division_equations; lia|].
      intros x Hx. split.
      - do 2 right. exists cls, NF, kN. split; [exact INF|]. unfold SHB in *. Z.to_euclidean_division_equations. lia.
      - rewrite !SHO by lia. unfold SHB in *. Z.to_euclidean_division_equations. lia. }
    split.
    { rewrite !SHO by lia. apply SHR; [unfold SHB; Z.to_euclidean_division_equations; lia
                                     | unfold SHB, HIGHMEM_LO; Z.to_euclidean_division_equations; lia|].
      intros x Hx. split.
      - left. unfold SHB in *. Z.to_euclidean_division_equations. lia.
      - rewrite !SHO by lia. unfold SHB in *. Z.to_euclidean_division_equations. lia. }
    { rewrite !SHO by lia. apply SHR; [unfold SHB; Z.to_euclidean_division_equations; lia
                                     | unfold SHB, HIGHMEM_LO; Z.to_euclidean_division_equations; lia|].
      intros x Hx. split.
      - left. unfold SHB in *. Z.to_euclidean_division_equations. lia.
      - rewrite !SHO by lia. unfold SHB in *. Z.to_euclidean_division_equations. lia. }
  Qed.
End ClientZ.
End FXG.
