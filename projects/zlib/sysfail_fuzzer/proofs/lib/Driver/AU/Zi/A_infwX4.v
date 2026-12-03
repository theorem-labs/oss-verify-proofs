(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflMem6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require UncompressShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation EPI F flagp := [(F, 8); (shadow_of F, 8); (flagp, 1)].

Section Fr.
Context {rc : runConstT}.

 
Definition hblA (LBk : list ABase.ablock) (F flagp : Z) : Prop :=
  forall b, In b LBk ->
    ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b) /\ 0 <= ABase.ab_size b
    /\ ABase.ab_addr b + ABase.ab_size b <= ATOP
    /\ (ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b)
    /\ (flagp + 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= flagp).

Lemma x_kb : forall (LBk : list ABase.ablock) (m m' M' m2 : mem) (S pv outp ocap W WN F flagp : Z),
  FrameA.fk_keep LBk m m' ->
  FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, ocap); (W, WN); (F, 64); (shadow_of F, 8)] LBk m' M' ->
  MemRel.agree_out (EPI F flagp) M' m2 ->
  F mod 64 = 0 -> ABase.ablk F (F + 64) -> ABase.ablk flagp (flagp + 1) -> hblA LBk F flagp ->
  forall a, 0 <= a < 2 ^ 64 ->
    (ABase.in_block LBk a \/ exists a', ABase.in_fake LBk a' /\ a = shadow_of a') ->
    ~ (S <= a < S + 7176) -> ~ (pv <= a < pv + 112) -> ~ (outp <= a < outp + ocap) -> ~ (W <= a < W + WN) ->
    m2 (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Proof using .    
  intros LBk m m' M' m2 S pv outp ocap W WN F flagp K0 K1 AG F64 BF BL HBL a Ha Hcl NS NZ NO NW.
  assert (UX : bv_unsigned (Z_to_bv 64 a) = a) by exact (wa_unsigned a Ha).
  destruct (UncompressShadowA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf). pose proof (UncompressShadowA.sh_rng F) as RF.
  pose proof (@ATOP_hi rc) as AH.
   
  assert (KF : ~ (F <= a < F + 64) /\ ~ (shadow_of F <= a < shadow_of F + 8) /\ ~ (flagp <= a < flagp + 1)).
  { destruct Hcl as [(b & Hb & B1 & B2) | (a' & (c & A & n & Hb & B1 & B2) & ->)].
    - pose proof (HBL b Hb) as (Bk & _ & _ & B5 & B6).
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in Bk, BF. lia.
    - pose proof (HBL _ Hb) as (Bk & _ & _ & B5 & B6). cbn [ABase.ab_addr ABase.ab_size] in Bk, B5, B6.
      pose proof (UncompressShadowA.sh_rng a') as RS.
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in Bk, BF, BL. lia. }
  destruct KF as (K2 & K3 & K4).
  rewrite (AG (Z_to_bv 64 a)) by (rewrite UX; cbn [MemRel.in_franges]; lia).
  rewrite (K1 a Ha) by (cbn [MemRel.in_franges]; lia || exact Hcl).
  exact (K0 a Ha Hcl).
Qed.

 
Lemma x_frame : forall (CI : list (Z * Z)) (LBk : list ABase.ablock) (L : ABase.alayout) (m m' M' m2 : mem)
    (OX : Z -> Prop) (sp lo F flagp S pv outp ocap put W WN : Z),
  MemRel.agree_out (A_infwX1.xbigA L sp (InflCtx6a.fa_ofA sp) S pv outp put W WN) m m2 ->
  FrameA.fk_keep LBk m m' ->
  FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, ocap); (W, WN); (F, 64); (shadow_of F, 8)] LBk m' M' ->
  MemRel.agree_out (EPI F flagp) M' m2 ->
  wmono psegsAUS m m2 ->
  stk_shz0 psegsAUS m sp 17152 -> stk_shz0 psegsAUS m2 sp 17152 ->
  A_infwX1.xlayA L sp F flagp -> A_infwX1.fgeoA L -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 17152 <= sp ->
  ABase.ablk F (F + 64) -> ABase.ablk flagp (flagp + 1) -> hblA LBk F flagp ->
  (forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= ABase.AIMG_HI) ->
  amem_rng S 7176 -> amem_rng pv 112 -> (0 < ocap -> amem_rng outp ocap) -> (0 < WN -> amem_rng W WN) ->
  0 <= put <= ocap ->
  (forall a, (S <= a < S + 7176) \/ (pv <= a < pv + 112) \/ (outp <= a < outp + ocap) \/ (W <= a < W + WN) -> OX a) ->
  forall a, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI LBk sp a -> ~ OX a ->
    m2 (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m2 (wa a) <> None).
Proof using .    
  intros CI LBk L m m' M' m2 OX sp lo F flagp S pv outp ocap put W WN KA K0 K1 AG WM Z0 Z7 LY FG ALO HLO LOSP
    BF BL HBL HCI AS AP AO AW PC OBJ a Ha Hcl Hx.
  split; [| exact (WM (wa a))].
  assert (NS : ~ (S <= a < S + 7176)) by (intros H; apply Hx; apply OBJ; left; exact H).
  assert (NZ : ~ (pv <= a < pv + 112)) by (intros H; apply Hx; apply OBJ; right; left; exact H).
  assert (NO : ~ (outp <= a < outp + ocap)) by (intros H; apply Hx; apply OBJ; right; right; left; exact H).
  assert (NW : ~ (W <= a < W + WN)) by (intros H; apply Hx; apply OBJ; right; right; right; exact H).
  clear Hx OBJ.
  unfold A_infwX1.xlayA in LY. destruct LY as (SP16 & SPr & F1 & F2 & F64 & FL & AF0).
  destruct FG as (FKB & FKT).
   
  assert (AO' : ocap <= 0 \/ amem_rng outp ocap) by (destruct (Z_lt_le_dec 0 ocap); [right; exact (AO l) | left; lia]).
  assert (AW' : WN <= 0 \/ amem_rng W WN) by (destruct (Z_lt_le_dec 0 WN); [right; exact (AW l) | left; lia]).
  clear AO AW.
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
  set (FA := InflCtx6a.fa_ofA sp) in *.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  destruct (UncompressShadowA.mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa). destruct (UncompressShadowA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
  destruct (UncompressShadowA.mod_ex sp 16 ltac:(lia) SP16) as (qs & Eqs). destruct (UncompressShadowA.fake_al L) as (qk & Eqk).
  pose proof (UncompressShadowA.sh_rng (FA - 16384)) as RA. pose proof (UncompressShadowA.sh_rng (sp - 17152)) as RP.
  pose proof (UncompressShadowA.sh_rng (ABase.al_fake L)) as RK. pose proof (UncompressShadowA.sh_rng F) as RF.
  assert (NP : Z.of_nat (nshz (sp - 17152) 17152) = 2144).
  { replace (sp - 17152) with (8 * (2 * qs - 2144)) by lia. change 17152 with (8 * 2144). apply UncompressShadowA.nshz_al8; lia. }
  assert (EKS : AFake_iface.FAKESZ = 11571200) by reflexivity.
  assert (EKS8 : AFake_iface.FAKESZ / 8 = (addr! (AFake_iface.FAKESZ / 8))) by reflexivity.
  unfold stk_shz0 in Z0, Z7.
  clear Fa2 SP16.
  unfold AMalloc_iface.aclient_addr in Hcl.
  destruct Hcl as [H | [(iv & Hiv & H1 & H2) | [H | (a' & Ha' & ->)]]].
  -  
    apply KA. rewrite wa_unsigned by lia.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *. A_infwX1.hide_x.
    unfold A_infwX1.xbigA. A_infwX1.kill_not_x.
  -  
    apply KA. rewrite wa_unsigned by lia. pose proof (HCI iv Hiv) as (C1 & C2).
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *. A_infwX1.hide_x.
    unfold A_infwX1.xbigA. A_infwX1.kill_not_x.
  -  
    exact (x_kb LBk m m' M' m2 S pv outp ocap W WN F flagp K0 K1 AG F64 BF BL HBL
             a Ha (or_introl H) NS NZ NO NW).
  - rewrite UncompressShadowA.shad_shadow in Ha |- *. pose proof (UncompressShadowA.sh_rng a') as RS.
    destruct Ha' as [H | [(iv & Hiv & H1 & H2) | Hf]].
    +  
      destruct (UncompressShadowA.in_dec (shadow_of (sp - 17152)) (shadow_of (sp - 17152) + Z.of_nat (nshz (sp - 17152) 17152))
                  (shadow_of a')) as [IN | OUT].
      * unfold wa. rewrite (UncompressShadowA.shz0_byte m2 (sp - 17152) 17152 _ Z7 IN ltac:(lia)).
        rewrite (UncompressShadowA.shz0_byte m (sp - 17152) 17152 _ Z0 IN ltac:(lia)). reflexivity.
      * apply KA. rewrite wa_unsigned by lia.
        unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *. A_infwX1.hide_x.
        unfold A_infwX1.xbigA. A_infwX1.kill_not_x.
    +  
      apply KA. rewrite wa_unsigned by lia. pose proof (HCI iv Hiv) as (C1 & C2).
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *. A_infwX1.hide_x.
      unfold A_infwX1.xbigA. A_infwX1.kill_not_x.
    +  
      pose proof Hf as (c & A & n & Hb & B1 & B2). pose proof (HBL _ Hb) as (Bk & _ & B4 & _).
      cbn [ABase.ab_addr ABase.ab_size] in Bk, B4.
      unfold wa. apply (x_kb LBk m m' M' m2 S pv outp ocap W WN F flagp K0 K1 AG
                         F64 BF BL HBL); [exact Ha | right; exists a'; split; [exact Hf | reflexivity] | | | |].
      all: unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *; A_infwX1.hide_x; A_infwX1.kill_x.
Qed.
End Fr.
