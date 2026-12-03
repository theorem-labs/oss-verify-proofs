(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflMem6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwUwc. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwLmA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_aefXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require UncompressShadowA.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation EPI F flagp := [(F, 8); (shadow_of F, 8); (flagp, 1)].
Local Notation FKBo0 F := (ABase.mkABlock (ABase.ABFake 0) F (AFake_iface.fk_fsize 0)).

 
Lemma shz0_keep_pt : forall (m M : mem) P len, shz0 psegsAUS m P len ->
  (forall y, shadow_of P <= y < shadow_of P + Z.of_nat (nshz P len) -> M (wa y) = m (wa y)) ->
  shz0 psegsAUS M P len.
Proof.
  intros m M P len H E. unfold shz0, u8ro, bytes_at in *. destruct H as (H0 & H1 & H).
  split; [exact H0|]. split; [exact H1|]. intros i Hi.
  rewrite <- (H i Hi). rewrite repeat_length in Hi. unfold mrd.
  rewrite (E (shadow_of P + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma wr_at_of_mapped : forall (M : mem) a n, MemRel.mapped M a n -> AddrAUS.img_hi <= a -> a + n <= 2 ^ 64 ->
  wr_at psegsAUS M a n.
Proof.
  intros M a n H Ha Hn. split; [lia|]. split; [lia|]. intros i Hi.
  assert (U : bv_unsigned (wa (a + i)) = a + i) by (apply wa_unsigned; lia).
  rewrite ref_wview_overlay by lia. apply H. lia.
Qed.

Lemma stk_of_mapped : forall (M : mem) lo hi, MemRel.mapped M lo (hi - lo) -> AddrAUS.img_hi <= lo -> lo <= hi <= 2 ^ 64 ->
  stk psegsAUS M lo hi.
Proof.
  intros M lo hi H Hl Hh. split; [lia|]. split; [lia|]. intros a Ha.
  assert (U : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
  assert (NN : M (wa a) <> None) by (apply H; lia).
  split.
  - rewrite ref_wview_overlay by lia. exact NN.
  - rewrite ref_mrd_overlay by lia. destruct (M (wa a)) as [b|]; [exists b; reflexivity | contradiction].
Qed.

Lemma in_franges_appW : forall (A B : MemRel.franges) x,
  MemRel.in_franges (A ++ B) x -> MemRel.in_franges A x \/ MemRel.in_franges B x.
Proof.
  induction A as [|[lo n] A IH]; intros B x H; cbn [app MemRel.in_franges] in *; [right; exact H|].
  destruct H as [H|H]; [left; left; exact H|].
  destruct (IH B x H) as [H'|H']; [left; right; exact H' | right; exact H'].
Qed.

Section Wx.
Context {rc : runConstT}.

 
Lemma aclient_weakenW : forall (CI : list (Z * Z)) (LB LB' : list ABase.ablock) (sp sp' a : Z),
  AMalloc_iface.aclient_addr CI LB sp a -> sp' <= sp -> (forall b, In b LB -> In b LB') ->
  AMalloc_iface.aclient_addr CI LB' sp' a.
Proof using .    
  intros CI LB LB' sp sp' a Hc HS HL.
  destruct Hc as [Hc|[Hc|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
  - left; lia.
  - right; left; exact Hc.
  - right; right; left. exists b. split; [apply HL; exact Hb| exact Hr].
  - right; right; right. exists a'. split; [|reflexivity].
    destruct Ha' as [X|[X|(c & A & n & Hin & X)]]; [left; exact X| right; left; exact X| right; right].
    exists c, A, n. split; [apply HL; exact Hin| exact X].
Qed.

 
Lemma wx_stk : forall (m3 M5 m2 : mem) lo FA sp,
  stk psegsAUS m3 lo FA -> AddrAUS.img_hi <= lo -> (forall x, m3 x <> None -> m2 x <> None) ->
  MemRel.mapped M5 FA (sp - FA) -> (forall x, M5 x <> None -> m2 x <> None) -> lo <= FA <= sp -> sp <= 2 ^ 64 ->
  stk psegsAUS m2 lo sp.
Proof using .    
  intros m3 M5 m2 lo FA sp S3 Hl G3 MP G5 H1 H2.
  apply (stk_merge psegsAUS m2 lo FA sp); [exact (A_aefXF.stk_grow m3 m2 lo FA S3 Hl G3) | | lia].
  apply (stk_of_mapped m2 FA sp); [| lia | lia].
  intros x Hx. apply G5, MP, Hx.
Qed.

 
Lemma client_not_epi : forall (CI : list (Z * Z)) (LBk : list ABase.ablock) (L : ABase.alayout) (sp lo F flagp a : Z),
  AMalloc_iface.aclient_addr CI LBk sp a ->
  A_infwX1.xlayA L sp F flagp -> A_infwX1.fgeoA L -> ATOP + 4096 <= lo -> lo + 17152 <= sp ->
  ABase.ablk F (F + 64) -> ABase.ablk flagp (flagp + 1) -> A_infwX4.hblA LBk F flagp ->
  (forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= ABase.AIMG_HI) ->
  ~ MemRel.in_franges (EPI F flagp) a.
Proof using .    
  intros CI LBk L sp lo F flagp a Hcl LY FG ALO LOSP BF BL HBL HCI.
  unfold A_infwX1.xlayA in LY. destruct LY as (SP16 & SPr & F1 & F2 & F64 & FL & AF0).
  destruct FG as (FKB & FKT).
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  pose proof (UncompressShadowA.sh_rng F) as RF.
  destruct (UncompressShadowA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
  assert (EKS : AFake_iface.FAKESZ = 11571200) by reflexivity.
  cbn [MemRel.in_franges]. unfold AMalloc_iface.aclient_addr in Hcl.
  destruct Hcl as [H | [(iv & Hiv & H1 & H2) | [(b & Hb & B1 & B2) | (a' & Ha' & ->)]]].
  - unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. lia.
  - pose proof (HCI iv Hiv) as (C1 & C2). unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, SHB in *. lia.
  - pose proof (HBL b Hb) as (Bk & _ & _ & B5 & B6).
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. lia.
  - rewrite UncompressShadowA.shad_shadow. pose proof (UncompressShadowA.sh_rng a') as RS.
    destruct Ha' as [H | [(iv & Hiv & H1 & H2) | (c & A & n & Hb & B1 & B2)]].
    + unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. lia.
    + pose proof (HCI iv Hiv) as (C1 & C2). unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. lia.
    + pose proof (HBL _ Hb) as (Bk & _ & _ & B5 & B6). cbn [ABase.ab_addr ABase.ab_size] in Bk, B5, B6.
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. lia.
Qed.

 
Lemma wx_frame : forall (CI : list (Z * Z)) (LBk : list ABase.ablock) (L : ABase.alayout) (m m' M4 m3 m2 : mem)
    (OX : Z -> Prop) (sp lo F flagp S pv outp ocap put W WN : Z) (WX : MemRel.franges),
   
  MemRel.agree_out (A_infwX1.xbigA L sp (InflCtx6a.fa_ofA sp) S pv outp put W WN) m M4 ->
  FrameA.fk_keep LBk m m' ->
  FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, ocap); (W, WN); (F, 64); (shadow_of F, 8)] LBk m' M4 ->
  wmono psegsAUS m M4 ->
  stk_shz0 psegsAUS m sp 17152 -> stk_shz0 psegsAUS M4 sp 17152 ->
  A_infwX1.xlayA L sp F flagp -> A_infwX1.fgeoA L -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 17152 <= sp ->
  ABase.ablk F (F + 64) -> ABase.ablk flagp (flagp + 1) -> A_infwX4.hblA LBk F flagp ->
  (forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= ABase.AIMG_HI) ->
  amem_rng S 7176 -> amem_rng pv 112 -> (0 < ocap -> amem_rng outp ocap) -> (0 < WN -> amem_rng W WN) ->
  0 <= put <= ocap ->
  (forall a, (S <= a < S + 7176) \/ (pv <= a < pv + 112) \/ (outp <= a < outp + ocap) \/ (W <= a < W + WN)
             \/ A_hookStmt.hook_XA a -> OX a) ->
   
  (forall a, 0 <= a < 2 ^ 64 ->
     AMalloc_iface.aclient_addr CI (FKBo0 F :: LBk) (InflCtx6a.fa_ofA sp) a -> ~ A_hookStmt.hook_XA a ->
     ~ (S + 68 <= a < S + 96) ->
     ~ (shadow_of (InflCtx6a.fa_ofA sp - InflCtx6a.IA_CSTK) <= a < shadow_of (InflCtx6a.fa_ofA sp)) ->
     A_infwUwc.eqonUA M4 m3 a) ->
   
  MemRel.agree_out (WX ++ EPI F flagp) m3 m2 -> (forall a, MemRel.in_franges WX a -> S <= a < S + 7176) ->
  wmono psegsAUS m3 m2 ->
  shz0 psegsAUS m2 (InflCtx6a.fa_ofA sp - 16384) 16384 ->
  forall a, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI LBk sp a -> ~ OX a ->
    m2 (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m2 (wa a) <> None).
Proof using .    
  intros CI LBk L m m' M4 m3 m2 OX sp lo F flagp S pv outp ocap put W WN WX KA K0 K1 WM Z0 Z4 LY FG ALO HLO LOSP
    BF BL HBL HCI AS AP AO AW PC OBJ FR3 AG2 WXS WM2 ZC a Ha Hcl Hx.
  pose proof LY as (SP16 & SPr & F1 & F2 & F64 & FL & AF0).
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
  unfold InflCtx6a.IA_CSTK in FR3.
  set (FA := InflCtx6a.fa_ofA sp) in *.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  assert (UA : bv_unsigned (wa a) = a) by (apply wa_unsigned; exact Ha).
  destruct (UncompressShadowA.in_dec (shadow_of (FA - 16384)) (shadow_of FA) a) as [IN | OUT].
  -  
    unfold stk_shz0 in Z0.
    destruct (UncompressShadowA.mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa).
    destruct (UncompressShadowA.mod_ex sp 16 ltac:(lia) SP16) as (qs & Eqs).
    pose proof (UncompressShadowA.sh_rng (FA - 16384)) as RA. pose proof (UncompressShadowA.sh_rng (sp - 17152)) as RP.
    pose proof (UncompressShadowA.sh_rng FA) as RFA. pose proof (UncompressShadowA.sh_rng sp) as RS.
    assert (NP : Z.of_nat (nshz (sp - 17152) 17152) = 2144).
    { replace (sp - 17152) with (8 * (2 * qs - 2144)) by lia. change 17152 with (8 * 2144). apply UncompressShadowA.nshz_al8; lia. }
    assert (E2048 : Z.of_nat (nshz (FA - 16384) 16384) = 2048).
    { replace (FA - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048).
      apply UncompressShadowA.nshz_al8; lia. }
    assert (Y0 : 2147450880 <= a) by lia.
    assert (B2 : m2 (wa a) = Some (Z_to_bv 8 0)) by (unfold wa; exact (UncompressShadowA.shz0_byte m2 _ _ a ZC ltac:(lia) Y0)).
    assert (B0 : m (wa a) = Some (Z_to_bv 8 0)) by (unfold wa; exact (UncompressShadowA.shz0_byte m _ _ a Z0 ltac:(lia) Y0)).
    split; [rewrite B2, B0; reflexivity|]. intros _.
    rewrite ref_wview_overlay by lia. rewrite B2. discriminate.
  -  
    assert (OBJ4 : forall a0, (S <= a0 < S + 7176) \/ (pv <= a0 < pv + 112) \/ (outp <= a0 < outp + ocap)
                              \/ (W <= a0 < W + WN) -> OX a0).
    { intros a0 [H0|[H0|[H0|H0]]]; apply OBJ;
        [left | right; left | right; right; left | right; right; right; left]; exact H0. }
    destruct (A_infwX4.x_frame CI LBk L m m' M4 M4 OX sp lo F flagp S pv outp ocap put W WN KA K0 K1
                (MemRel.agree_out_refl _ M4) WM Z0 Z4 LY FG ALO HLO LOSP BF BL HBL HCI AS AP AO AW PC OBJ4
                a Ha Hcl Hx) as (E1 & W1).
    assert (NH : ~ A_hookStmt.hook_XA a) by (intros H; apply Hx, OBJ; right; right; right; right; exact H).
    assert (NS : ~ (S + 68 <= a < S + 96)) by (intros H; apply Hx, OBJ; left; lia).
    destruct (FR3 a Ha (aclient_weakenW CI LBk (FKBo0 F :: LBk) sp FA a Hcl ltac:(lia) (fun b Hb => or_intror Hb))
                NH NS OUT) as (E2 & W2).
    assert (E3 : m2 (wa a) = m3 (wa a)).
    { apply AG2. rewrite UA. intros D. destruct (in_franges_appW _ _ _ D) as [D1|D2].
      - apply Hx, OBJ. left. exact (WXS a D1).
      - exact (client_not_epi CI LBk L sp lo F flagp a Hcl LY FG ALO LOSP BF BL HBL HCI D2). }
    split; [rewrite E3, E2, E1; reflexivity|].
    intros Hw. apply WM2, W2, W1, Hw.
Qed.

 
Lemma wx_stz : forall (CI : list (Z * Z)) (LBk : list ABase.ablock) (L : ABase.alayout) (M4 m3 m2 : mem)
    (sp lo F flagp S : Z) (WX : MemRel.franges),
  stk_shz0 psegsAUS M4 sp 17152 ->
  A_infwX1.xlayA L sp F flagp -> A_infwX1.fgeoA L -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 17152 <= sp ->
  ABase.ablk F (F + 64) -> ABase.ablk flagp (flagp + 1) -> amem_rng S 7176 ->
  (forall a, 0 <= a < 2 ^ 64 ->
     AMalloc_iface.aclient_addr CI (FKBo0 F :: LBk) (InflCtx6a.fa_ofA sp) a -> ~ A_hookStmt.hook_XA a ->
     ~ (S + 68 <= a < S + 96) ->
     ~ (shadow_of (InflCtx6a.fa_ofA sp - InflCtx6a.IA_CSTK) <= a < shadow_of (InflCtx6a.fa_ofA sp)) ->
     A_infwUwc.eqonUA M4 m3 a) ->
  MemRel.agree_out (WX ++ EPI F flagp) m3 m2 -> (forall a, MemRel.in_franges WX a -> S <= a < S + 7176) ->
  shz0 psegsAUS m2 (InflCtx6a.fa_ofA sp - 16384) 16384 ->
  stk_shz0 psegsAUS m2 sp 17152.
Proof using .    
  intros CI LBk L M4 m3 m2 sp lo F flagp S WX Z4 LY FG ALO HLO LOSP BF BL AS FR3 AG2 WXS ZC.
  pose proof LY as (SP16 & SPr & F1 & F2 & F64 & FL & AF0). destruct FG as (FKB & FKT).
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
  unfold InflCtx6a.IA_CSTK in FR3.
  set (FA := InflCtx6a.fa_ofA sp) in *.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  destruct (UncompressShadowA.mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa).
  destruct (UncompressShadowA.mod_ex sp 16 ltac:(lia) SP16) as (qs & Eqs).
  pose proof (UncompressShadowA.sh_rng (FA - 16384)) as RA. pose proof (UncompressShadowA.sh_rng (sp - 17152)) as RP.
  pose proof (UncompressShadowA.sh_rng FA) as RFA. pose proof (UncompressShadowA.sh_rng sp) as RS. pose proof (UncompressShadowA.sh_rng F) as RF.
  assert (NP : Z.of_nat (nshz (sp - 17152) 17152) = 2144).
  { replace (sp - 17152) with (8 * (2 * qs - 2144)) by lia. change 17152 with (8 * 2144). apply UncompressShadowA.nshz_al8; lia. }
  assert (E2048 : Z.of_nat (nshz (FA - 16384) 16384) = 2048).
  { replace (FA - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048).
    apply UncompressShadowA.nshz_al8; lia. }
  assert (EKS : AFake_iface.FAKESZ = 11571200) by reflexivity.
  unfold stk_shz0 in Z4 |- *.
  apply (shz0_keep_pt M4 m2 (sp - 17152) 17152 Z4). intros y Hy. rewrite NP in Hy.
  assert (Y0 : 2147450880 <= y) by lia.
  assert (UY : bv_unsigned (wa y) = y) by (apply wa_unsigned; lia).
  destruct (UncompressShadowA.in_dec (shadow_of (FA - 16384)) (shadow_of FA) y) as [IN | OUT].
  -  
    unfold wa. rewrite (UncompressShadowA.shz0_byte m2 _ _ y ZC ltac:(lia) Y0).
    rewrite (UncompressShadowA.shz0_byte M4 _ _ y Z4 ltac:(lia) Y0). reflexivity.
  -  
    assert (E3 : m2 (wa y) = m3 (wa y)).
    { apply AG2. rewrite UY. intros D. destruct (in_franges_appW _ _ _ D) as [D1|D2].
      - pose proof (WXS y D1) as HS. unfold amem_rng, SHB, HIGHMEM_LO in AS. lia.
      - cbn [MemRel.in_franges] in D2. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. lia. }
    rewrite E3.
    assert (CL : AMalloc_iface.aclient_addr CI (FKBo0 F :: LBk) FA y).
    { right; right; right. exists (8 * (y - 2147450880)). split.
      - left. lia.
      - rewrite UncompressShadowA.shad_shadow. pose proof (UncompressShadowA.sh_rng (8 * (y - 2147450880))) as RY. lia. }
    assert (EQ : A_infwUwc.eqonUA M4 m3 y).
    { apply FR3; [lia | exact CL | unfold A_hookStmt.hook_XA, PAEF_BLOCK; lia
                 | unfold amem_rng, SHB, HIGHMEM_LO in AS; lia | exact OUT]. }
    destruct EQ as (E & _). exact E.
Qed.



Lemma wx_fkf : forall (CI : list (Z * Z)) (LBk : list ABase.ablock) (M4 m3 : mem) (F flagp S CSP : Z),
  (forall x : word, shadow_of F <= bv_unsigned x < shadow_of F + 8 -> M4 x <> None) ->
  MemRel.cell psegsAUS M4 (F + 56) 8 flagp ->
  (forall a, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (FKBo0 F :: LBk) CSP a -> ~ A_hookStmt.hook_XA a ->
     ~ (S + 68 <= a < S + 96) -> ~ (shadow_of (CSP - InflCtx6a.IA_CSTK) <= a < shadow_of CSP) ->
     A_infwUwc.eqonUA M4 m3 a) ->
  F mod 64 = 0 -> ABase.ablk F (F + 64) -> F + 64 + 16384 <= CSP -> CSP <= 2 ^ 47 ->
  (S + 7176 <= F \/ F + 64 <= S) -> amem_rng S 7176 ->
  (forall x : word, shadow_of F <= bv_unsigned x < shadow_of F + 8 -> m3 x <> None)
  /\ MemRel.cell psegsAUS m3 (F + 56) 8 flagp.
Proof using .    
  intros CI LBk M4 m3 F flagp S CSP N4 C4 FR3 F64 BF FC CH SF AS.
  unfold InflCtx6a.IA_CSTK in FR3.
  destruct (UncompressShadowA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
  pose proof (UncompressShadowA.sh_rng F) as RF. pose proof (UncompressShadowA.sh_rng (CSP - 16384)) as RC.
  pose proof (UncompressShadowA.sh_rng CSP) as RC2.
  assert (EKF : AFake_iface.fk_fsize 0 = 64) by reflexivity.
  assert (F0 : 0 <= F) by (unfold ABase.ablk, ABase.AIMG_HI in BF; lia).
  split.
  - intros x Hx.
    pose proof (bv_unsigned_in_range 64 x) as XR. change (bv_modulus 64) with (2 ^ 64) in XR.
    assert (E : A_infwUwc.eqonUA M4 m3 (bv_unsigned x)).
    { apply FR3; [lia | | | | ].
      - right; right; right. exists (8 * (bv_unsigned x - 2147450880)). split.
        + right; right. exists 0, F, (AFake_iface.fk_fsize 0). split; [left; reflexivity|]. rewrite EKF. lia.
        + rewrite UncompressShadowA.shad_shadow. pose proof (UncompressShadowA.sh_rng (8 * (bv_unsigned x - 2147450880))) as RY. lia.
      - unfold A_hookStmt.hook_XA, PAEF_BLOCK. lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in AS. lia.
      - lia. }
    destruct E as (E & _). unfold Mem.wa in E. rewrite Z_to_bv_bv_unsigned in E. rewrite E. exact (N4 x Hx).
  - apply (A_uwLmA.cell_onA M4 m3 (F + 56) 8 (F + 56) 8%nat flagp); [| lia | lia | lia | change (Z.of_nat 8) with 8; lia
                                                                     | exact C4].
    intros x Hx. pose proof (bv_unsigned_in_range 64 x) as XR. change (bv_modulus 64) with (2 ^ 64) in XR.
    assert (E : A_infwUwc.eqonUA M4 m3 (bv_unsigned x)).
    { apply FR3; [lia | | | | ].
      - right; right; left. exists (FKBo0 F). split; [left; reflexivity|]. cbn [ABase.ab_addr ABase.ab_size].
        rewrite EKF. lia.
      - unfold A_hookStmt.hook_XA, PAEF_BLOCK. unfold ABase.ablk, ABase.AIMG_HI in BF. lia.
      - lia.
      - unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. lia. }
    destruct E as (E & _). unfold Mem.wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E.
Qed.

 
Variable AI : AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (AMalloc_iface.AHEAP AI).
Hypothesis FSH : A_infwX5.frame_sh_aX AI.
Hypothesis FREL : FrameA.fake_release_a AHEAPa.

Lemma wx_heapD : forall (L : ABase.alayout) (RNG : footprint) (st : AsanCtrl.astate) (LBk : list ABase.ablock)
    (m3 M5 m2 : mem) (F flagp S : Z),
  AHEAPa L RNG st (FKBo0 F :: LBk) m3 ->
  MemRel.agree_out [(S + 8, 4)] m3 M5 -> (forall x, m3 x <> None -> M5 x <> None) ->
  A_infwX5.inblkA (FKBo0 F :: LBk) S 7176 ->
  0 <= ABase.al_fake L -> ABase.al_fake L + 36864 <= 2 ^ 64 ->
  (forall a, ABase.al_fake L + 88 <= a < ABase.al_fake L + 36864 -> ~ (S <= a < S + 7176)) ->
  MemRel.agree_out [(F, 8); (shadow_of F, 8); (flagp, 1)] M5 m2 -> (forall x, M5 x <> None -> m2 x <> None) ->
  flagp = AFake_iface.fflag L 0 F -> m2 (Z_to_bv 64 flagp) = Some (Z_to_bv 8 0) ->
  AHEAPa L RNG st LBk m2.
Proof using FREL FSH.    
  intros L RNG st LBk m3 M5 m2 F flagp S HP AG5 G5 BS K0 K1 AP AG3 GR3 EFL FL0.
  assert (HM : AHEAPa L RNG st (FKBo0 F :: LBk) M5).
  { apply (FSH L RNG st (FKBo0 F :: LBk) m3 M5 [(S + 8, S + 12)] HP).
    - intros x Hout. apply AG5. cbn [outside] in Hout. cbn [MemRel.in_franges]. lia.
    - exact (ShadowKitA.wmono_grow AImg.asegs m3 M5 G5).
    - repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      destruct BS as (b & Hb & B1 & B2). left. right. left. exists b. split; [exact Hb| lia].
    - intros a Ha. apply AG5. rewrite wa_unsigned by lia. cbn [MemRel.in_franges].
      pose proof (AP a ltac:(lia)). lia.
    - intros c pos Hc Hp. pose proof (AFake_iface.fk_flag_range L c pos Hc Hp) as FR. apply AG5.
      rewrite wa_unsigned by lia. cbn [MemRel.in_franges]. pose proof (AP (AFake_iface.fk_flag L c pos) ltac:(lia)). lia. }
  apply (FREL L RNG st LBk M5 m2 0 F HM).
  - intros x Hx. apply AG3. intros Hin. apply Hx. cbn [MemRel.in_franges] in Hin |- *.
    unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. change (64 / 8) with 8. rewrite <- EFL. lia.
  - exact GR3.
  - rewrite <- EFL. exact FL0.
Qed.
End Wx.
