(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DecodeTable Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInputBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InflateArms Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbStk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import Rod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import Callee6ia. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import Callee6iaF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import ItRec6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputArmsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_ItBra.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHpA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Unset Lia Cache. Local Unset Nia Cache. Local Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Section BrAF.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v.
  Variable F0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges.
  Hypothesis DJF : forall a n, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_ItBra.ia_rdn v a n \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v) <= a /\ a + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v)
               \/ (a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK /\ n = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK)
               \/ (a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK) /\ n = Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges F0 a n.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_WB v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK).

  Lemma ITSTK_eqA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a = 4528.
  Proof using. unfold ITSTK_a, ITFR_a, Callee6a.AM_STK. reflexivity. Qed.

  Lemma stk_it_subA : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a) x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK) x.
  Proof using C.
    intros x H. pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). rewrite ITSTK_eqA in H. unfold stk_out, IA_CSTK in *.
    assert (Hm0 : (CSP - 16384) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    assert (Hm4 : (CSP - 4528) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    pose proof (shadow_of_al (CSP - 16384) 1482 Hm0 ltac:(lia) ltac:(lia)) as E1.
    replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in E1 by lia.
    pose proof (nshz8A (CSP - 4528) 4528 ltac:(lia) Hm4 ltac:(lia) eq_refl) as E2. change (4528 / 8) with 566 in E2.
    pose proof (nshz8A (CSP - 16384) 16384 ltac:(lia) Hm0 ltac:(lia) eq_refl) as E3. change (16384 / 8) with 2048 in E3.
    rewrite E1, E2 in H. rewrite E3. cbn [in_franges] in *. lia.
  Qed.

   
  Lemma iaA_rd_cstk : forall a n, InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK) a n.
  Proof using C.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (ia_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (ia_CShi v C) as Chi.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & Am_lf & Am_df & Am_or & Am_g & Am_v).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n Hrd x Hx Hin. unfold stk_out in Hin. cbn [in_franges] in Hin.
    unfold InflMem6a.ia_rd, InflMem6a.ia_frd in Hrd.
    destruct Hin as [Hin | [Hin | []]].
    -  
      destruct Hrd as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
      + unfold HIGHMEM_LO, IA_CSTK in *. lia.
      + pose proof (ia_d_fC v C). unfold IA_CSTK in *. lia.
      + exact (proj1 (ia_d_sZ v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (ia_d_sS v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (ia_d_sI v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (ia_d_sP v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (ia_d_sW v C x ltac:(lia)) ltac:(lia)).
      + destruct H as (P & len & HinP & HL & -> & ->).
        assert (AmP : amem_rng P len).
        { unfold ia_shz_rngs in HinP. cbn in HinP.
          repeat (destruct HinP as [HinP|HinP];
                    [injection HinP as <- <-; first [assumption | apply Am_P; exact HL | apply Am_W; exact HL]|]).
          contradiction. }
        exact (ShadowSym.shadow_rng_apart (CSP - IA_CSTK) IA_CSTK P len Am_C AmP HL x Hx
                 ltac:(cbn [in_franges]; left; exact Hin)).
      + destruct H as [-> ->].
        assert (EN : Z.of_nat (nshz NF IA_NFR) = 8).
        { unfold IA_NFR. rewrite nshz8A by (Z.to_euclidean_division_equations; lia). reflexivity. }
        apply (ShadowSym.shadow_rng_apart (CSP - IA_CSTK) IA_CSTK NF IA_NFR Am_C Am_N ltac:(unfold IA_NFR; lia) x);
          [rewrite EN; exact Hx | cbn [in_franges]; left; exact Hin].
    -  
      assert (HCL : 0 < IA_CSTK) by (unfold IA_CSTK; lia).
      destruct Hrd as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
      + rewrite ShadowSym.shadow_of_div in Hin. change (2 ^ 3) with 8 in Hin.
        assert (0 <= (CSP - IA_CSTK) / 8) by (apply Z.div_pos; unfold IA_CSTK in *; lia). lia.
      + assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
        exact (no_shadow_inA FA (sp - FA) _ _ x Am_F' Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_inA _ _ _ _ x Am_Z Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_inA _ _ _ _ x Am_S Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_inA _ _ _ _ x Am_I Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_inA _ _ _ _ x (Am_P ltac:(lia)) Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_inA _ _ _ _ x (Am_W ltac:(lia)) Am_C HCL ltac:(lia) Hin).
      + destruct H as (P & len & HinP & HL & -> & ->).
        pose proof (ia_sh_Cx v C P len) as Hx'.
        assert (HinP' : (P, len) = (ZP, 112) \/ (P, len) = (S, 7176) \/ (P, len) = (I0, NI) \/ (P, len) = (P0, NO)
                        \/ (P, len) = (WB, WN) \/ (P, len) = (IA_LENFIX, 2048) \/ (P, len) = (IA_DISTFIX, 128)
                        \/ (P, len) = (IA_ORDER, 38)).
        { unfold ia_shz_rngs in HinP. cbn in HinP.
          repeat (destruct HinP as [HinP|HinP]; [symmetry in HinP; tauto|]). contradiction. }
        specialize (Hx' HinP'). lia.
      + destruct H as [-> ->].
        pose proof (ia_sh_CN v C) as Hcn. lia.
  Qed.

  Lemma rd_stkA : forall a n, InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a) a n.
  Proof using C. intros a n H x Hx Hin. exact (iaA_rd_cstk a n H x Hx (stk_it_subA x Hin)). Qed.

   
  Lemma rd_outA : forall pb a n, (pb = S + 136 \/ pb = S + 140) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_ItBra.ia_rdn v a n ->
    (forall x, a <= x < a + n -> ~ (S <= x < S + 7176)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (F0 ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_ItBra.it_areasA S pb) a n.
  Proof using C DJF.
    intros pb a n Hpb H HS x Hx Hin. apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
    - exact (DJF a n ltac:(left; exact H) x Hx Hin).
    - apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [exact (rd_stkA a n (ia_rdn_rd v a n H) x Hx Hin)|].
      apply (HS x Hx). unfold it_areasA in Hin. cbn [in_franges] in Hin. lia.
  Qed.

   
  Lemma S_outA : forall pb o k, 0 <= o -> o + k <= 7176 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_ItBra.it_areasA S pb) (S + o) k ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (F0 ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_ItBra.it_areasA S pb) (S + o) k.
  Proof using C DJF.
    intros pb o k Ho Hk Hd x Hx Hin.
    assert (Hrd : ia_rdn v (S + o) k) by (unfold ia_rdn; right; right; right; left; lia).
    apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [exact (DJF _ _ ltac:(left; exact Hrd) x Hx Hin)|].
    apply in_franges_appA in Hin. destruct Hin as [Hin|Hin];
      [exact (rd_stkA _ _ (ia_rdn_rd v _ _ Hrd) x Hx Hin) | exact (Hd x Hx Hin)].
  Qed.

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
   
  Local Ltac inshzA := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputMemAU.ia_shz_rngs; cbn [In]; repeat (first [left; reflexivity | right]).

  

  Local Ltac itb_cell Cnx Cbt TS :=
    match goal with
    | |- cell _ _ ?a _ _ =>
      first [ lazymatch type of Cnx with cell _ _ a _ _ => exact Cnx end
            | lazymatch type of Cbt with cell _ _ a _ _ => exact Cbt end
            | apply TS; [zl | zl | intros y Hy Hin; unfold it_areasA in Hin; cbn [in_franges] in Hin; zl
                        | match goal with Hq : cell _ ?Mx a _ _ |- _ => exact Hq end]
            | match goal with |- ?G => idtac "SC-LEFT" G end; fail ]
    | |- ?G => idtac "SC-NOTCELL" G; fail
    end.

   
  Lemma lmemA_itcall : forall (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (M M' : word -> option byte) (pb : Z) (lenb : bool) (tbl wk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr) (nn nb : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v w M -> (pb = S + 136 /\ lenb = true \/ pb = S + 140 /\ lenb = false) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (F0 ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_ItBra.it_areasA S pb) M M' ->
    (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA M' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 168) 2 2 320 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 1384) 4 4 1444 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get tbl) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 808) 2 2 288 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get wk) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 160) 8 (S + 1384 + 4 * nn) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' pb 4 nb ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ia_hbuf_sh ->    
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_work (if lenb then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_lenbits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_codes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) tbl) nn) nb
                                  else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_distbits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_codes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) tbl) nn) nb) wk)) M'.
  Proof using C DJF.
    intros w M M' pb lenb tbl wk nn nb HM Hpb HA HG Hinv Hstk HzS Hrt Cl Ct Cw Cnx Cbt Hput HNF.
    assert (Hpb' : pb = S + 136 \/ pb = S + 140) by (destruct Hpb as [[-> _]|[-> _]]; [left|right]; reflexivity).
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_CSP v C) as (CQ1 & CQ2 & CQ3).
    pose proof (ia_o_S v C) as OS.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    set (F := F0 ++ stk_out CSP ITSTK_a ++ it_areasA S pb) in *.
    destruct HM as [Mrod Msc Mlens Mwork Mcodes Mwin Min Mout Mzs Mfr Mputc Mnextc Moutc Mretc Mleftc Msh Mrt Minv Mawin
                    MmF MmN MmZ MmS MmP MmW Mmcs].
     
    assert (T : forall a (w0 : nat) v0, ia_rdn v a (Z.of_nat w0) ->
                (forall x, a <= x < a + Z.of_nat w0 -> ~ (S <= x < S + 7176)) -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 Hr HS Ha Haw Hc. exact (cell_agree_out s6a_segs F M M' a w0 v0 HA (rd_outA pb a _ Hpb' Hr HS) Ha Haw Hc). }
     
    assert (TS : forall o (w0 : nat) v0, 0 <= o -> o + Z.of_nat w0 <= 7176 ->
                 disj_franges (it_areasA S pb) (S + o) (Z.of_nat w0) ->
                 cell s6a_segs M (S + o) w0 v0 -> cell s6a_segs M' (S + o) w0 v0).
    { intros o w0 v0 Ho Hw Hd Hc. apply (cell_agree_out s6a_segs F M M' (S + o) w0 v0 HA); [| lia | lia | exact Hc].
      exact (S_outA pb o _ Ho Hw Hd). }
    constructor.
    - intros x Hx. rewrite (HA x); [exact (Mrod x Hx)|].
      apply (rd_outA pb 0 AddrAUS.img_hi Hpb'); [left; lia | intros y Hy; lia | unfold RODA_LO, RODA_HI in Hx; lia].
    -  
      unfold isl_scalars, isl_layout, isl_vals in *. cbn [fields] in Msc |- *.
      destruct Msc as (Q0 & Q8 & Q12 & Q16 & Q20 & Q24 & Q28 & Q32 & Q40 & Q48 & Q56 & Q60 & Q64 & Q68 & Q72 & Q80 & Q88
                       & Q92 & Q96 & Q100 & Q104 & Q112 & Q120 & Q124 & Q128 & Q132 & Q136 & Q140 & Q144 & Q7144 & Q7148
                       & Q7152 & Qrw & Qrb & _).    
      

      destruct Hpb as [[E Hl] | [E Hl]]; subst pb lenb.
      all: cbv beta iota delta [wset_s w_s iset_head iset_work iset_lenbits iset_distbits iset_next iset_codes
                             is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits
                             is_wsize is_whave is_wnext is_hold is_bits is_length is_offset is_extra is_lencode
                             is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_sane
                             is_back is_was is_reqwrap is_reqbits] in *.    
        

      all: repeat (match goal with |- _ /\ _ => split | |- True => exact I end).
         
      1-17: itb_cell Cnx Cbt TS.
      1-17: itb_cell Cnx Cbt TS.
      1-17: itb_cell Cnx Cbt TS.
      all: itb_cell Cnx Cbt TS.
    - cbn [wset_s w_s]. destruct lenb; exact Cl.
    - cbn [wset_s w_s]. destruct lenb; exact Cw.
    - cbn [wset_s w_s]. destruct lenb; exact Ct.
    - intros HW. cbn [wset_s w_s]. pose proof (ia_d_SW v C) as D. unfold sep in D.
      destruct lenb; (eapply cells_agree_out; [exact HA | apply (rd_outA pb WB _ Hpb');
                        [right; right; right; right; right; right; left; lia | intros y Hy; lia]
                      | lia | lia | lia | exact (Mwin HW)]).
    - cbn [wset_s w_c]. pose proof (ia_d_SI v C ltac:(lia)) as D. unfold sep in D.
      eapply GzipInputBytes.preserve; [exact HA | apply (rd_outA pb I0 _ Hpb');
                                [right; right; right; right; left; lia | intros y Hy; lia]
                              | lia | lia | exact Min].
    - cbn [wset_s w_c w_r]. destruct (Z.eq_dec (ir_put (w_r w)) 0) as [E0|E0].
      + intros i Hi. lia.
      + pose proof (ia_d_SP v C ltac:(lia)) as D. unfold sep in D.
        eapply cells_agree_out; [exact HA | apply (rd_outA pb P0 _ Hpb');
                                  [right; right; right; right; right; left; lia | intros y Hy; lia]
                                | lia | lia | lia | exact Mout].
    - cbn [wset_s w_c]. pose proof (ia_d_ZS v C) as D. unfold sep in D.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & (ma & Zm & Zok) & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      unfold izsA.
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z0]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z8]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z16]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z24]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z32]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z40]|].
      split; [exists ma; split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Zm] | exact Zok]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z56]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z64]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z72]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z80]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z96]|].
      apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z88].
    - destruct Mfr as (Fsv & Fsl). split.
      + intros r o Hin. specialize (Fsv r o Hin). pose proof (ia_saved_rng r o Hin) as Ho. unfold IA_SAVE in *.
        apply T; [right; left; unfold ia_frd; right; right; right; zl
                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl | exact Fsv].
      + intros o c Hin. specialize (Fsl o c Hin). pose proof (ia_fslots_rng v o c Hin) as Ho.
        apply T; [right; left; unfold ia_frd; destruct Ho as [Ho|[Ho|Ho]]; [left | right; left | right; right; left]; zl
                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl | exact Fsl].
    - cbn [wset_s w_r]. apply T; [right; left; unfold ia_frd; right; left; zl
                                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl
                                 | exact Mputc].
    - cbn [wset_s w_r]. apply T; [right; left; unfold ia_frd; right; left; zl
                                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl
                                 | exact Mnextc].
    - cbn [wset_s w_r]. apply T; [right; left; unfold ia_frd; right; left; zl
                                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl
                                 | exact Moutc].
    - cbn [wset_s w_r]. apply T; [right; left; unfold ia_frd; right; left; zl
                                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl
                                 | exact Mretc].
    -  
      cbn [wset_s w_r]. apply T; [right; left; unfold ia_frd; right; left; zl
                                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl
                                 | exact Mleftc].
    - destruct Msh as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & Sstk).
      assert (DS : forall P len, In (P, len) (ia_shz_rngs v) -> 0 < len -> (0 < len -> amem_rng P len) ->
                   disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len Hin Hl HAm. apply (rd_outA pb _ _ Hpb'); [right; right; right; right; right; right; right; left;
                                                               exists P, len; tauto|].
        intros y Hy HyS. exact (no_shadow_inA S 7176 P len y Am_S (HAm Hl) Hl HyS Hy). }
      unfold iashA.
      split; [exact HzS|].
      split; [exact (shz0_agree s6a_segs F M M' ZP 112 HA (DS ZP 112 ltac:(inshzA) ltac:(lia) (fun _ => Am_Z)) Sz)|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' (I0+4) (NI-4) ltac:(lia) ltac:(lia) HA (GzipOutputCtxAU.shadow_suffix F I0 NI Hn (DS I0 NI ltac:(inshzA) ltac:(lia) (fun _ => Am_I))) (Si Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' P0 NO ltac:(lia) Hn HA
                                  (DS P0 NO ltac:(inshzA) Hn Am_P) (Sp Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' WB WN ltac:(lia) Hn HA
                                  (DS WB WN ltac:(inshzA) Hn Am_W) (Sw Hn))|].
      pose proof (ia_am v C) as (_ & _ & _ & _ & _ & _ & _ & _ & Am_lf & Am_df & Am_or & _).
      split; [exact (shz0_agree s6a_segs F M M' IA_LENFIX 2048 HA
                       (DS IA_LENFIX 2048 ltac:(inshzA) ltac:(lia) (fun _ => Am_lf)) Slf)|].
      split; [exact (shz0_agree s6a_segs F M M' IA_DISTFIX 128 HA
                       (DS IA_DISTFIX 128 ltac:(inshzA) ltac:(lia) (fun _ => Am_df)) Sdf)|].
      split; [exact (shz_agree s6a_segs F M M' IA_ORDER 38 ltac:(unfold IA_ORDER; lia) ltac:(lia) HA
                       (DS IA_ORDER 38 ltac:(inshzA) ltac:(lia) (fun _ => Am_or)) Sor)|].
      split.
      + exact HNF.
      +  
        unfold StackA.stk_shz0 in *. rewrite ITSTK_eqA in Hstk. unfold IA_CSTK in *.
        assert (Hm0 : (CSP - 16384) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
        assert (Hm4 : (CSP - 4528) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
        assert (HP0 : 0 <= CSP - 16384) by lia. assert (HP4 : 0 <= CSP - 4528) by lia.
        pose proof (nshz8A (CSP - 16384) 11856 HP0 Hm0 ltac:(lia) eq_refl) as N11. change (11856 / 8) with 1482 in N11.
        pose proof (nshz8A (CSP - 16384) 16384 HP0 Hm0 ltac:(lia) eq_refl) as N16. change (16384 / 8) with 2048 in N16.
        pose proof (nshz8A (CSP - 4528) 4528 HP4 Hm4 ltac:(lia) eq_refl) as N4. change (4528 / 8) with 566 in N4.
        pose proof (shadow_of_al (CSP - 16384) 1482 Hm0 ltac:(lia) ltac:(lia)) as E1.
        replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in E1 by lia.
        pose proof (shz0_split M (CSP - 16384) 1482 566 Hm0 ltac:(lia) ltac:(lia) ltac:(lia)) as SPM.
        pose proof (shz0_split M' (CSP - 16384) 1482 566 Hm0 ltac:(lia) ltac:(lia) ltac:(lia)) as SPM'.
        replace (8 * (1482 + 566)) with 16384 in SPM, SPM' by lia.
        replace (8 * 1482) with 11856 in SPM, SPM' by lia. replace (8 * 566) with 4528 in SPM, SPM' by lia.
        replace (CSP - 16384 + 11856) with (CSP - 4528) in SPM, SPM' by lia.
        destruct (proj1 SPM Sstk) as (Lo & _).
        apply (proj2 SPM'). split; [| exact Hstk].
        apply (shz0_agree s6a_segs F M M' _ _ HA); [| exact Lo].
        rewrite N11. intros x Hx Hin. apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
        * apply (DJF (shadow_of (CSP - IA_CSTK)) (Z.of_nat (nshz (CSP - IA_CSTK) IA_CSTK))
                   ltac:(right; right; right; split; reflexivity) x); [| exact Hin].
          unfold IA_CSTK. rewrite N16. lia.
        * apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
          -- rewrite ITSTK_eqA in Hin. unfold stk_out in Hin. rewrite N4, E1 in Hin.
             cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]]; [| lia].
             assert (AmT : amem_rng (CSP - 4528) 4528) by (unfold amem_rng in *; lia).
             assert (AmL : amem_rng (CSP - 16384) 11856) by (unfold amem_rng in *; lia).
             apply (ShadowSym.shadow_rng_apart (CSP - 4528) 4528 (CSP - 16384) 11856 AmT AmL ltac:(lia) x);
               [rewrite N11; exact Hx | cbn [in_franges]; left; exact Hin].
          -- unfold it_areasA in Hin. cbn [in_franges] in Hin.
             assert (AmL : amem_rng (CSP - 16384) 11856) by (unfold amem_rng in *; lia).
             apply (no_shadow_inA S 7176 (CSP - 16384) 11856 x Am_S AmL ltac:(lia) ltac:(lia)).
             rewrite N11. exact Hx.
    - exact Hrt.
    - exact Hinv.
    - destruct Mawin as (A1 & A2 & A3).
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A1 H))|].
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A2 H)) | intros H; exact (asan_win_grow M M' _ _ HG (A3 H))].
    - intros x Hx. exact (HG x (MmF x Hx)).
    - intros x Hx. exact (HG x (MmN x Hx)).
    - intros x Hx. exact (HG x (MmZ x Hx)).
    - intros x Hx. exact (HG x (MmS x Hx)).
    - exact (GzipDecompStaticOutputAU.grow _ _ _ _ HG MmP).
    - intros HW x Hx. exact (HG x (MmW HW x Hx)).
    - intros x Hx. exact (HG x (Mmcs x Hx)).
  Qed.
End BrAF.

 
 
 
 
Fixpoint fr_minusZ (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges) (a m : Z) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges :=
  match F with
  | [] => []
  | (lo, n) :: F' => (lo, Z.max 0 (Z.min (lo + n) a - lo)) :: (Z.max lo (a + m), lo + n - Z.max lo (a + m))
                      :: fr_minusZ F' a m
  end.

Lemma in_fr_minusZ : forall F a m x, 0 <= m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (fr_minusZ F a m) x <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges F x /\ ~ (a <= x < a + m).
Proof using.
  induction F as [|[lo n] F IH]; intros a m x Hm; cbn [fr_minusZ in_franges]; [tauto|].
  rewrite (IH a m x Hm). split.
  - intros [H|[H|(H1 & H2)]]; [split; [left; lia| lia] | split; [left; lia| lia] | split; [right; exact H1| exact H2]].
  - intros ([H|H] & H2).
    + destruct (Z_lt_le_dec x a) as [X|X]; [left; lia| right; left; lia].
    + right; right. split; [exact H| exact H2].
Qed.

 
Definition F0Z (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges :=
  fr_minusZ (fr_minusZ (fr_minusZ (fr_minusZ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v) 112) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v))
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v)) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v) 112)))
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v)) (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v =? 0 then 0 else Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v))).

Definition punchedZ (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (x : Z) : Prop :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v + 112) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v)
  \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v) <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v) 112))
  \/ (0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v) <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v))).

Lemma in_F0Z : forall v L x, 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (F0Z v L) x <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L) x /\ ~ punchedZ v x.
Proof using.
  intros v L x HN. unfold F0Z, punchedZ.
  destruct (Z.eqb_spec (ca_NO v) 0) as [E|E]; cbv iota; rewrite !in_fr_minusZ by lia;
    (split; intros H;
     [destruct H as ((((Hf & H1) & H2) & H3) & H4); split; [exact Hf| lia]
     | destruct H as (Hf & Hn); split; [split; [split; [split; [exact Hf| lia] | lia] | lia] | lia]]).
Qed.

 
Lemma djf_punchZ : forall v L, 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.ia_fkapartZ v L ->
  forall a n, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_ItBra.ia_rdn v a n \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v) <= a /\ a + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v)
               \/ (a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK /\ n = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK)
               \/ (a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK) /\ n = Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (F0Z v L) a n.
Proof using.
  intros v L HN DJ a n Hp x Hx Hin. apply (in_F0Z v L x HN) in Hin. destruct Hin as (Hf & Hnp).
  destruct (DJ a n Hp) as [D|(Zr & _)]; [exact (D x Hx Hf)|].
  apply Hnp. unfold ZcHpA.zpp_rngZ in Zr. unfold punchedZ. lia.
Qed.

 
Lemma in_block_of_fakeZ : forall LB a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake LB a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB a.
Proof using.
  intros LB a (cls & A & n & Hin & Ha). exists (ABase.mkABlock (ABase.ABFake cls) A n). split; [exact Hin|]. cbn. lia.
Qed.



Lemma agree_punchZ : forall v L LB (M M' : word -> option byte) S pb CSP,
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.ia_fkapartZ v L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_LB v = LB ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_ItBra.it_areasA S pb) M M' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_ItBra.it_areasA S pb) LB M M' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (F0Z v L ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_ItBra.it_areasA S pb) M M'.
Proof using.
  intros v L LB M M' S pb CSP HN DJ ELB HA FK x Hx.
  assert (N1 : ~ in_franges (F0Z v L) (bv_unsigned x)) by (intros H; apply Hx; apply in_franges_appA; left; exact H).
  assert (N23 : ~ in_franges (stk_out CSP ITSTK_a ++ it_areasA S pb) (bv_unsigned x))
    by (intros H; apply Hx; apply in_franges_appA; right; exact H).
  assert (N3 : ~ in_franges (it_areasA S pb) (bv_unsigned x))
    by (intros H; apply N23; apply in_franges_appA; right; exact H).
  pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR. change (2 ^ Z.of_N 64) with (2 ^ 64) in XR.
   
  assert (KR : forall a n, (ia_rdn v a n \/ (fa_ofA (ca_sp v) <= a /\ a + n <= ca_sp v)
                            \/ (a = ca_CSP v - IA_CSTK /\ n = IA_CSTK)
                            \/ (a = shadow_of (ca_CSP v - IA_CSTK) /\ n = Z.of_nat (nshz (ca_CSP v - IA_CSTK) IA_CSTK))) ->
               a <= bv_unsigned x < a + n -> M' x = M x).
  { intros a n Hp Hr. destruct (DJ a n Hp) as [D|(_ & K)].
    - apply HA. intros Hin. apply in_franges_appA in Hin. destruct Hin as [Hf|Hin]; [exact (D _ Hr Hf)| exact (N23 Hin)].
    - rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.Z_to_bv_bv_unsigned x).
      apply FK; [lia| exact N3|]. rewrite <- ELB.
      destruct (K (bv_unsigned x) Hr) as [HF|HS]; [left; exact (in_block_of_fakeZ _ _ HF)| right; exact HS]. }
  assert (DEC : punchedZ v (bv_unsigned x) \/ ~ punchedZ v (bv_unsigned x)) by (unfold punchedZ; lia).
  destruct DEC as [P|NP].
  - unfold punchedZ in P. destruct P as [P|[P|[P|P]]].
    + apply (KR (ca_ZP v) 112); [left; unfold ia_rdn; right; right; left; lia| exact P].
    + apply (KR (ca_P0 v) (ca_NO v)); [left; unfold ia_rdn; right; right; right; right; right; left; lia| exact P].
    + apply (KR (shadow_of (ca_ZP v)) (Z.of_nat (nshz (ca_ZP v) 112))); [| exact P].
      left. unfold ia_rdn. right; right; right; right; right; right; right; left.
      exists (ca_ZP v), 112. split; [unfold ia_shz_rngs; cbn [In]; left; reflexivity|]. lia.
    + destruct P as (NP0 & P).
      apply (KR (shadow_of (ca_P0 v)) (Z.of_nat (nshz (ca_P0 v) (ca_NO v)))); [| exact P].
      left. unfold ia_rdn. right; right; right; right; right; right; right; left.
      exists (ca_P0 v), (ca_NO v). split; [unfold ia_shz_rngs; cbn [In]; right; right; right; left; reflexivity|]. lia.
  - apply HA. intros Hin. apply in_franges_appA in Hin. destruct Hin as [Hf|Hin]; [| exact (N23 Hin)].
    apply N1. apply (in_F0Z v L _ HN). split; [exact Hf| exact NP].
Qed.




Section BrTZ.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG.
  Variable AHEAPa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
  Hypothesis ITF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6iaF.itable_run6aF AHEAPa.
  Variable L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
  Variable st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
  Variable LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
  Hypothesis CST : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.ItRec6a.itb_cst L LB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_S v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_R0 v) 4).
  Hypothesis FPK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.ItRec6a.itb_fp L RNG.
   
  Hypothesis SCR : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L) x -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v + 56 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v + 64) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_SCR v) x.
  Hypothesis DJF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.ia_fkapartZ v L.
  

  Hypothesis NFB : (forall a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_NFR -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake LB a')
                   \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v)) 8 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_NFR).
  

  Hypothesis EL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_L v = L.
  Hypothesis ELB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_LB v = LB.
  Hypothesis FFIX : forall L0 RNG0 RNG1 st0 st1 LB0 (m m' : word -> option byte),
    AHEAPa L0 RNG0 st0 LB0 m -> AHEAPa L0 RNG1 st1 LB0 m' ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L0 + 88 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L0 + 97 -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a))
    /\ (forall c pos, 0 <= c < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FK_NCLS -> 0 <= pos < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_nframes c ->
          m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_flag L0 c pos)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_flag L0 c pos))).
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v). Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_S v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK).

  Theorem itcall_ia_of_itableZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputArmsAU.itcall_ia v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.ItRec6a.itb_mem AHEAPa L RNG st LB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v)) RNG.
  Proof using C FP ITF CST FPK SCR DJF NFB EL ELB FFIX.
    unfold itcall_ia.
    intros w M R ty lo codes nx bits pb ra HM HP Hput Ll Lc Lw AB HF2 HF4 G10 G11 G12 G13 G14 G15 G1 GRET Gpb Gnx Glo
           Gloc Gc GL15 GtyC GtyD Gbits Gnx0 Groom.
    cbv zeta.
    destruct HP as [Hheap Htlb Htle Htdb Htde Hstw].
    pose proof CST as [Ctp Clo Chi CSu Clb Cfk CSb CSf].
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_CSP v C) as (CQ1 & CQ2 & CQ3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (la_sh _ _ _ HM) as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    destruct AB as (Bl & Bw & Bc).
    pose proof ITSTK_eqA as HK.
    unfold IA_CSTK in Am_C, CQ1.
    assert (Hm0 : (CSP - 16384) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    assert (Hm4 : (CSP - 4528) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    assert (HP0 : 0 <= CSP - 16384) by lia. assert (HP4 : 0 <= CSP - 4528) by lia.
     
    assert (Stk4 : stk_shz0 s6a_segs M CSP ITSTK_a).
    { unfold stk_shz0 in *. rewrite HK. unfold IA_CSTK in Stk.
      pose proof (shz0_split M (CSP - 16384) 1482 566 Hm0 HP0 ltac:(lia) ltac:(lia)) as SPM.
      replace (8 * (1482 + 566)) with 16384 in SPM by lia. replace (8 * 566) with 4528 in SPM by lia.
      replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in SPM by lia.
      exact (proj2 (proj1 SPM Stk)). }
    assert (Map4 : mapped M (CSP - ITSTK_a) ITSTK_a).
    { apply (mapped_sub M _ _ _ _ (la_map_cs _ _ _ HM)); rewrite HK; unfold IA_CSTK; lia. }
    assert (Am4 : amem_rng (CSP - ITSTK_a) ITSTK_a) by (rewrite HK; unfold amem_rng in *; lia).
    assert (Fp4 : rng RNG (CSP - ITSTK_a) ITSTK_a).
    { apply (rng_sub RNG _ _ _ _ (fa_obj _ _ FP CS IA_CSTK ltac:(unfold ia_objs; cbn [In]; do 4 right; left; reflexivity)));
        rewrite HK; unfold IA_CSTK; lia. }
    assert (Fs4 : rng RNG (shadow_of (CSP - ITSTK_a)) (Z.of_nat (nshz (CSP - ITSTK_a) ITSTK_a))).
    { pose proof (fa_sh _ _ FP CS IA_CSTK ltac:(left; unfold ia_objs; cbn [In]; do 4 right; left; reflexivity)) as H.
      unfold IA_CSTK in H. rewrite HK.
      pose proof (nshz8A (CSP - 16384) 16384 HP0 Hm0 ltac:(lia) eq_refl) as N16. change (16384 / 8) with 2048 in N16.
      pose proof (nshz8A (CSP - 4528) 4528 HP4 Hm4 ltac:(lia) eq_refl) as N4. change (4528 / 8) with 566 in N4.
      pose proof (shadow_of_al (CSP - 16384) 1482 Hm0 HP0 ltac:(lia)) as E1.
      replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in E1 by lia.
      rewrite N16 in H. rewrite N4, E1. apply (rng_sub RNG _ _ _ _ H); lia. }
    assert (FsT : rng RNG (shadow_of AddrAUS.d_inflate_table__lbase) (Z.of_nat (nshz AddrAUS.d_inflate_table__lbase 352))).
    { pose proof (fa_shimg _ _ FP) as H.
      rewrite (nshz8A AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ltac:(lia) eq_refl ltac:(lia) eq_refl) in H.
      rewrite (nshz8A AddrAUS.d_inflate_table__lbase 352 ltac:(lia) eq_refl ltac:(lia) eq_refl).
      rewrite !ShadowSym.shadow_of_div in *. change (2 ^ 3) with 8 in *.
      apply (rng_sub RNG _ _ _ _ H); Z.to_euclidean_division_equations; lia. }
     
    assert (C144 : cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * nx)).
    { rewrite <- Gnx. exact (isl_next s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)). }
    assert (Cpb : cell s6a_segs M pb 4 bits).
    { destruct Gpb as [[-> Eb] | [-> Eb]]; rewrite <- Eb;
        [exact (isl_lenbits s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM))
        | exact (isl_distbits s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM))]. }
    assert (Hpb2 : pb = S + 136 /\ (pb =? S + 136) = true \/ pb = S + 140 /\ (pb =? S + 136) = false).
    { destruct Gpb as [[E _]|[E _]]; [left | right]; split;
        [exact E | apply Z.eqb_eq; exact E | exact E | apply Z.eqb_neq; lia]. }
    assert (Bl' : forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens (w_s w)) i < 65536).
    { intros i Hi. specialize (Bl i Hi). change (2 ^ 16) with 65536 in Bl. exact Bl. }
    assert (Bw' : forall i, 0 <= i < 288 -> 0 <= arr_get (is_work (w_s w)) i < 65536).
    { intros i Hi. specialize (Bw i Hi). change (2 ^ 16) with 65536 in Bw. exact Bw. }
    pose proof (ITF L RNG st LB M R ty S lo codes nx bits pb CSP ra (is_lens (w_s w)) (is_codes (w_s w)) (is_work (w_s w))
                  G10 G11 G12 G13 G14 G15 HF2 G1 GRET ltac:(destruct Gpb as [[E _]|[E _]]; [left|right]; exact E)
                  CS1 CS2 CS3 ltac:(right; exact (ia_o_S v C)) (la_map_S _ _ _ HM)
                  ltac:(intros x Hx; apply (la_rod _ _ _ HM); unfold ROD6a_LO, ROD6a_HI in Hx; unfold RODA_LO, RODA_HI;
                        lia)
                  ltac:(rewrite HF4; exact Ctp) Clo Chi CQ3 CSu Map4 Hheap (la_rt _ _ _ HM) (la_inv _ _ _ HM) ZS Stk4
                  Hstw Am_S Am4 Htlb Htle Htdb Htde Clb Cfk CSb CSf Ll Lc Lw (la_lens _ _ _ HM) (la_codes _ _ _ HM)
                  (la_work _ _ _ HM) C144 Cpb Bl' Bc Bw' Glo Gloc Gc GL15 GtyC GtyD Gbits Gnx0 Groom (fa_img _ _ FP) FPK
                  Fp4 Fs4 (fa_obj _ _ FP S 7176 ltac:(unfold ia_objs; cbn [In]; do 3 right; left; reflexivity))
                  (fa_sh _ _ FP S 7176 ltac:(left; unfold ia_objs; cbn [In]; do 3 right; left; reflexivity)) FsT) as P.
    cbv zeta in P.
    destruct P as (R' & M' & MS & R10 & Hret & R2 & Rcl & Cl' & Ct' & Cw' & C144' & Cpb' & Lt' & Lw' & Bt' & Bw2 & Hok
                   & HG & TableFrame & FK & Hheap' & Hrt' & Hinv' & ZS' & Stk' & Stw' & Tlb' & Tle' & Tdb' & Tde').
    pose proof (DecodeTable.Spec.outside TableFrame) as HA.
    unfold DecodeTable.Spec.fields in HA.
     
    pose proof (ia_P0 v C) as (_ & _ & NO0 & _).
    assert (HA0 : agree_out (F0Z v L ++ stk_out CSP ITSTK_a ++ it_areasA S pb) M M')
      by exact (agree_punchZ v L LB M M' S pb CSP ltac:(lia) DJF ELB HA FK).
    pose proof (djf_punchZ v L ltac:(lia) DJF) as DJF0.
    exists R', M'.
    split; [exact MS|]. split; [exact R10|]. split; [exact Hret|]. split; [exact Rcl|].
     
    assert (HNF : Arr.u8ro s6a_segs M' (shadow_of (ca_NF v)) ia_hbuf_sh).
    { pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & Shb & _).
      pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_am v C) as (_ & _ & Am_N' & _).
      assert (EN : Z.of_nat (nshz (ca_NF v) IA_NFR) = 8).
      { unfold IA_NFR. rewrite nshz8A by (Z.to_euclidean_division_equations; lia). reflexivity. }
      assert (KEEP : forall i, (i < 8)%nat ->
                M' (Z_to_bv 64 (shadow_of (ca_NF v) + Z.of_nat i)) = M (Z_to_bv 64 (shadow_of (ca_NF v) + Z.of_nat i))).
      { intros i Hi. rewrite !ShadowSym.shadow_of_div in *. change (2 ^ 3) with 8 in *. fold SHB in *.
        assert (SB : 0 <= ca_NF v / 8 + SHB + Z.of_nat i < 2 ^ 64) by (clear - CN1 CN2 Hi; unfold SHB, IA_NFR in *; Z.to_euclidean_division_equations; lia).
        assert (NW : ~ in_franges (it_areasA S pb) (ca_NF v / 8 + SHB + Z.of_nat i)).
        { pose proof (no_shadow_inA S 7176 (ca_NF v) IA_NFR) as NS. unfold it_areasA. cbn [in_franges].
          destruct Gpb as [[-> _]|[-> _]]; intros HH;
            (apply (NS (ca_NF v / 8 + SHB + Z.of_nat i) Am_S Am_N' ltac:(unfold IA_NFR; lia)); [lia|]);
            rewrite ShadowSym.shadow_of_div, EN; change (2 ^ 3) with 8; fold SHB; lia. }
        destruct NFB as [NFK|[NFD _]].
        - apply FK; [exact SB| exact NW|]. right. exists (ca_NF v + 8 * Z.of_nat i). split.
          + apply NFK. unfold IA_NFR. lia.
          + rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. fold SHB. clear - CN3 Hi.
            Z.to_euclidean_division_equations; lia.
        - apply HA. change (Z_to_bv 64 (ca_NF v / 8 + SHB + Z.of_nat i)) with (Mem.wa (ca_NF v / 8 + SHB + Z.of_nat i)).
          rewrite Mem.wa_unsigned by exact SB. intros Hin. apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
          + exact (NFD (ca_NF v / 8 + SHB + Z.of_nat i) ltac:(rewrite ?ShadowSym.shadow_of_div; try change (2 ^ 3) with 8; try fold SHB; lia) Hin).
          + apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [| exact (NW Hin)].
            refine (rd_stkA v C (shadow_of (ca_NF v)) 8 _ (ca_NF v / 8 + SHB + Z.of_nat i) _ Hin).
            * unfold InflMem6a.ia_rd. right; right; right; right; right; right; right; right. split; reflexivity.
            * rewrite ?ShadowSym.shadow_of_div. try change (2 ^ 3) with 8. try fold SHB. lia. }
      unfold Arr.u8ro in *. destruct Shb as (B0 & B1 & B). split; [exact B0|]. split; [exact B1|].
      intros i Hi. rewrite <- (B i Hi). unfold Mem.mrd. change (Mem.wa (shadow_of (ca_NF v) + Z.of_nat i))
        with (Z_to_bv 64 (shadow_of (ca_NF v) + Z.of_nat i)).
      unfold ia_hbuf_sh in Hi. cbn [length map] in Hi. rewrite KEEP by lia. reflexivity. }
    split; [exact (lmemA_itcall v C (F0Z v L) DJF0 w M M' pb (pb =? S + 136) _ _ _ _ HM Hpb2 HA0 HG Hinv' Stk' ZS' Hrt' Cl' Ct' Cw'
                     C144' Cpb' Hput HNF)|].
    split; [constructor; assumption|].
    split; [exact Hok|]. split; [exact Lt'|]. split; [exact Lw'|].
    split; [split; [exact Bl | split; [| exact Bt']]|].
    { intros i Hi. specialize (Bw2 i Hi). change (2 ^ 16) with 65536. exact Bw2. }
    split; [exact HG|].
    split.
    { intros x Hx. apply HA0. intros Hin.
      pose proof (fa_ofA_bounds (ca_sp v)) as (Fa1 & Fa2). pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
      unfold IA_SAVE in *.
      apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
      { assert (DJ : disj_franges (F0Z v L) FA (sp - FA)) by (apply DJF0; right; left; split; lia).
        exact (DJ (bv_unsigned x) ltac:(lia) Hin). }
      apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
      - pose proof (stk_it_subA v C _ Hin) as H. unfold stk_out in H. cbn [in_franges] in H.
        pose proof (ia_d_fC v C) as DFC.
        destruct H as [H|[H|[]]]; [unfold IA_CSTK in *; lia|].
        exact (no_shadow_inA FA (sp - FA) CS IA_CSTK (bv_unsigned x) Am_F Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) H).
      - unfold it_areasA in Hin. cbn [in_franges] in Hin.
        assert (HxS : S <= bv_unsigned x < S + 7176) by (destruct Gpb as [[-> _]|[-> _]]; lia).
        exact (proj1 (proj2 (ia_d_sS v C _ HxS)) ltac:(lia)). }
    split; swap 1 2.
    {  
      intros x HKx Hn.
      pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR.
      change (2 ^ Z.of_N 64) with (2 ^ 64) in XR.
      rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.Z_to_bv_bv_unsigned x).
      destruct HKx as [HB|[HF|HMt]].
      - rewrite ELB in HB. apply FK; [lia | exact Hn | left; exact HB].
      - rewrite ELB in HF. apply FK; [lia | exact Hn | right; exact HF].
      - destruct (FFIX _ _ _ _ _ _ _ _ Hheap Hheap') as (FH & FF).
        unfold fk_metaA in HMt. rewrite EL in HMt.
        destruct HMt as [HH|(c0 & pos & Hc & Hpos & HE)].
        + exact (FH _ HH).
        + rewrite HE. exact (FF c0 pos Hc Hpos). }
    intros x Hfk Hcs Hcsh Hn.
    

    assert (OUTF : M' x = M x \/ ~ in_franges (fake_out L) (bv_unsigned x)).
    { destruct (ltac:(lia) : (ca_NF v + 56 <= bv_unsigned x < ca_NF v + 64)
                             \/ ~ (ca_NF v + 56 <= bv_unsigned x < ca_NF v + 64)) as [Hw|Hw].
      - destruct NFB as [NFK|[_ NFR]]; [left|right].
        + pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR.
          change (2 ^ Z.of_N 64) with (2 ^ 64) in XR.
          rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.Z_to_bv_bv_unsigned x).
          apply FK; [lia| exact Hn|]. left.
          destruct (NFK (bv_unsigned x) ltac:(unfold IA_NFR; lia)) as (cls & A & n & Hin & Ha).
          exists (ABase.mkABlock (ABase.ABFake cls) A n). split; [exact Hin|]. cbn. lia.
        + intros Hin. exact (NFR (bv_unsigned x) ltac:(unfold IA_NFR; lia) Hin).
      - right. intros Hin. exact (Hfk (SCR _ Hin Hw)). }
    destruct OUTF as [E|OUTF]; [exact E|].
    apply HA. intros Hin.
    apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [exact (OUTF Hin)|].
    apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
    - pose proof (stk_it_subA v C _ Hin) as H. unfold stk_out in H. cbn [in_franges] in H.
      destruct H as [H|[H|[]]]; [apply Hcs; lia | exact (Hcsh H)].
    - exact (Hn Hin).
  Qed.
End BrTZ.

End FXG.
