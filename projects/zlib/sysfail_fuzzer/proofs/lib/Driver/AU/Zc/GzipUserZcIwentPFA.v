(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipInputLayoutAU GzipUserFootprintAU GzipUserMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef InflateCarrier InflateIeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwJRe. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwWE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ientM. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ientX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInflateStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfWEA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfWEHA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserGeometryAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcIentFA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcIentKA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcIentMA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcIentMFA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcFkKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfJReA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfSEA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require IbE3aA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputMemAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputEntryMemoryAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipUserBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0)).



Definition hidP (P : Prop) : Prop := P.
Ltac hide_propP := repeat match goal with
  | H : ?A \/ ?B |- _ => change (hidP (A \/ B)) in H
  | H : ?A <-> ?B |- _ => change (hidP (A <-> B)) in H
  | H : ?A -> ?B |- _ => change (hidP (A -> B)) in H
  end.

 
Lemma apart_strmP : forall (BM : N -> option ablk3) pv ist lo (sp : word), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_apartA BM pv ist lo sp ->
  pv >= bv_unsigned sp \/ pv + 112 <= lo.
Proof. intros BM pv ist lo sp H. unfold A_irwStmt.zi_apartA, A_irwStmt.strm_ivlsIA in H. exact (Forall_inv H). Qed.

Lemma apart_blkP : forall (BM : N -> option ablk3) pv ist lo (sp : word) b blk,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_apartA BM pv ist lo sp -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) -> BM b = Some blk ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk >= bv_unsigned sp \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size blk <= lo.
Proof.
  intros BM pv ist lo sp b blk H Hb E. unfold A_irwStmt.zi_apartA, A_irwStmt.strm_ivlsIA in H.
  rewrite Forall_forall in H. apply (H (ArmStmtSAU.ab3_addr blk, ArmStmtSAU.ab3_addr blk + ArmStmtSAU.ab3_size blk)).
  right. unfold A_irwStmt.blk_ivlsIA. apply in_flat_map. exists b. split; [exact Hb|]. rewrite E. left. reflexivity.
Qed.

 
Lemma fp_selfP : forall (BM : N -> option ablk3) ist bs a, BM (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_self_blk ist) = Some bs ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bs <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bs + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bs ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA BM (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) a.
Proof. intros BM ist bs a E H. exists (is_self_blk ist), bs. split; [left; reflexivity|]. split; [exact E | exact H]. Qed.

Lemma fp_winP : forall (BM : N -> option ablk3) ist b bw a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk ist = Some b -> BM b = Some bw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bw <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bw + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA BM (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) a.
Proof.
  intros BM ist b bw a Ew E H. exists b, bw. split; [| split; [exact E | exact H]].
  unfold LibRepA.inf_blksA, LibRepA.oblkA. rewrite Ew. right. left. reflexivity.
Qed.

 
Lemma sep_ofP : forall A n B k, 0 < n -> 0 < k -> (forall a, A <= a < A + n -> ~ (B <= a < B + k)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep A n B k.
Proof.
  intros A n B k Hn Hk H. unfold sep. destruct (Z_le_gt_dec (A + n) B) as [X|X]; [left; exact X|].
  destruct (Z_le_gt_dec (B + k) A) as [Y|Y]; [right; exact Y|].
  exfalso. destruct (Z_le_gt_dec A B) as [Z|Z]; [apply (H B) | apply (H A)]; lia.
Qed.

 
Lemma win_caseP : forall ist sT W, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR ist -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateIeq.SEQ ist sT -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_rangesA sT ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head sT = 0 -> (W = 0 <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk sT = None) ->
  (W = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window sT) = 0)
  \/ (W <> 0 /\ (exists b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk sT = Some b) /\ 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits sT <= 15
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window sT) = 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits sT).
Proof.
  intros ist sT W CI SQ RG H0 WZ.
  pose proof (A_ientX.car_twinX ist sT CI SQ RG) as CT.
  destruct (proj1 (InflateCarrier.CAR_UIc sT) CT) as (UT & WT & W15 & _ & LX).
  rewrite (A_ientX.iset_head0X sT H0) in UT.
  pose proof UT as ((_ & _ & WS) & _).
  destruct (Z.eq_dec W 0) as [W0 | W0].
  - left. split; [exact W0|]. pose proof (proj1 WZ W0) as EN. rewrite EN in WS. exact (proj1 WS).
  - right. split; [exact W0|]. destruct (is_window_blk sT) as [b|] eqn:EB.
    + destruct WS as (EL & _). split; [exists b; reflexivity|]. split; [| exact EL].
      destruct LX as (_ & LW & _). destruct LW as [(Wz & _) | Wr]; [| lia].
      exfalso. destruct (WT Wz) as (_ & _ & EN). rewrite EB in EN. discriminate.
    + exfalso. exact (W0 (proj2 WZ eq_refl)).
Qed.

Section EntP.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FFA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

   
  Lemma frame_apartP : forall L RNG st (LB3 : list ablk3) (FK : list ablock) (M : mem) F b P n,
    AHEAPa L RNG st (FKBo0 F :: map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) M -> In b LB3 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= P -> P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b -> 0 <= n ->
    P + n <= F \/ F + 64 <= P.
  Proof using.
    intros L RNG st LB3 FK M F b P n HM Hb B1 B2 Hn.
    assert (Hb' : In (ArmStmtSAU.to_ablock b) (FKBo0 F :: map ArmStmtSAU.to_ablock LB3 ++ FK))
      by (right; apply in_or_app; left; apply in_map; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI L RNG st _ M
                  (FKBo0 F) (ArmStmtSAU.to_ablock b) HM (or_introl eq_refl) Hb'
                  ltac:(unfold ArmStmtSAU.to_ablock; discriminate)) as D.
    cbn [ABase.ab_addr ABase.ab_size ArmStmtSAU.to_ablock] in D. change (AFake_iface.fk_fsize 0) with 64 in D.
    unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size in B1, B2. lia.
  Qed.

  Theorem infw_entryWZA_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipUserZcInfWEA.infw_entryWZA AI RESV.
  Proof using FFA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6 FR fc lo pv flush inp outp out_cap inb z ist junk sT S W ans pd.
    intros PRE SP47 _ _ _ _ _ _ AFR FKA _ PV8 PVB ZAP ZFP CI H0i CUR INB _ N31 PB II IA IIB IL ISL
      ISEP.
    intros OUT OC OP0 OI OL _ OAM OPOS OSEP OZ FL TLF TDF TOR CKT SQ NS SRT.
    intros m' F AGo FKK GR MI RT _ SZM FOK HM _ SWF FRC.
    intros v c flagp.
    subst flagp.
    destruct PRE as (HMm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & AL & HL & LS & SPT & SPm & SZ0 & _ & RAm & _
                     & RS & RSS & RI & RIS).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (fa_ofA_bounds (bv_unsigned sp)) as (Fa1 & Fa2). unfold IA_SAVE in Fa1.
    pose proof LS as LS'. unfold UncompressInflateStmtA.INFZ_STACK_A, A_infwStmt.INFW_STACK_A in LS'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HMm)
      as (_ & ATm & _ & _ & _ & _ & _ & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HM)
      as (_ & _ & _ & _ & _ & _ & _ & AF2).
    assert (SP47' : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (ZI0 : 0 <= zlength inb) by (unfold zlength; lia).
    pose proof FOK as (F0 & F64 & FB & FF & FT).
    assert (FI : AddrAUS.img_hi <= F) by (unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in FB; lia).
     
    assert (BMI : forall b blk, LibRepA.bmapA (DState.d_blocks d) LBL b = Some blk -> In blk (LB ++ LBL))
      by (intros b blk E; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ E)).
     
    pose proof SQ as (EC & _). unfold InflateIeq.icoreq in EC.
    injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etot Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc
      Enext Esane Eback Eself.
     
    pose proof SRT as (ZS & GZ & _ & _ & _ & _ & _ & RG & (GS & GW) & _ & (APs & APw) & IV & _).
    destruct IV as (Sm & SI & _ & SAM & PVI & PVA & WZ & WP & _).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in APs, SAM.
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & ZSm & _ & _ & TO & _ & _ & PV0 & _ & _).
    hide_propP.
    assert (H0 : is_head sT = 0).
    { unfold ZRepA.gzh_addrA in GZ. revert GZ. destruct (Z.eqb_spec (is_head sT) 0) as [E|E]; intros GZ;
        [exact E | destruct GZ as (_ & _ & X); lia]. }
    assert (MSG : -1 <= zs_msg z <= 27).
    { destruct ZSm as (ma & [(E & _) | (E & _)] & _); [rewrite E; unfold MSG_NULL; lia | lia]. }
    pose proof (win_caseP ist sT W CI SQ RG H0 WZ) as WCASE. hide_propP.
     
    destruct GS as (bs & EbS & ES & ENS). change (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) with 0 in ES, ENS.
    assert (EbS' : LibRepA.bmapA (DState.d_blocks d) LBL (is_self_blk ist) = Some bs) by (rewrite <- Eself; exact EbS).
    assert (SB1 : ArmStmtSAU.ab3_addr bs <= S) by (unfold ArmStmtSAU.ab3_addr; lia).
    assert (SB2 : S + 7176 <= ArmStmtSAU.ab3_addr bs + ArmStmtSAU.ab3_size bs)
      by (unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENS; unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size; lia).
    pose proof (BMI _ _ EbS) as IbS.
    assert (WBK : W <> 0 -> exists b bw, is_window_blk ist = Some b /\ LibRepA.bmapA (DState.d_blocks d) LBL b = Some bw
                                         /\ ArmStmtSAU.ab3_addr bw <= W
                                         /\ W + arr_len (is_window sT) <= ArmStmtSAU.ab3_addr bw + ArmStmtSAU.ab3_size bw).
    { intros W0. unfold ZRepA.ogrant_atA in GW. revert GW.
      destruct (is_window_blk sT) as [b|] eqn:EB; intros GW; [| exfalso; exact (W0 GW)].
      destruct GW as (bw & Eb & E1 & E2). change (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) with 0 in E1, E2.
      exists b, bw. split; [rewrite <- Ewblk; first [reflexivity | exact EB]|]. split; [exact Eb|].
      unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size. lia. }
    pose proof IIB as (actual & positive & outside).
    pose proof (GzipUserFootprintAU.input_end RNG m inp (zlength inb) positive ISL) as input_limit.
     
    pose proof (apart_strmP _ pv ist lo sp ZAP) as PVL.
    pose proof (apart_blkP _ pv ist lo sp (is_self_blk ist) bs ZAP ltac:(left; reflexivity) EbS') as SAP.
    hide_propP.
     
    destruct ZFP as (ZFPz & ZFPb).
    pose proof (ZFPz pv 112 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RP & RPS).
    pose proof (ZFPb (is_self_blk ist) bs ltac:(left; reflexivity) EbS' S 7176 SB1 SB2 ltac:(lia)) as (_ & _ & RSt & RStS).
    pose proof (ISL inp (zlength inb) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & IAW & RIN & RINS).
     
    assert (WF : W <> 0 -> 0 < arr_len (is_window sT) ->
                 Callee6a.asan_win m W (arr_len (is_window sT)) /\ rng RNG W (arr_len (is_window sT))
                 /\ CalleeF6a.win_shad_rng RNG W (arr_len (is_window sT))).
    { intros W0 Hw. destruct (WBK W0) as (b & bw & Eb & Ebw & W1 & W2).
      pose proof (ZFPb b bw ltac:(unfold LibRepA.inf_blksA, LibRepA.oblkA; rewrite Eb; right; left; reflexivity) Ebw
                    W _ W1 W2 Hw) as (_ & X1 & X2 & X3).
      split; [exact X1|]. split; [exact X2 | exact X3]. }
    assert (WNZ : arr_len (is_window sT) <> 0 -> W <> 0)
      by (intros Hn; destruct WCASE as [(_ & E) | (W0 & _)]; [lia | exact W0]).
    assert (W0' : 0 <= W) by (destruct WCASE as [(E & _) | (W0 & _)]; [lia | destruct (WP W0) as (_ & _ & _ & X & _); lia]).
    hide_propP.
     
    assert (OPF : 0 < out_cap -> amem_rng outp out_cap /\ (outp + out_cap <= F \/ F + 64 <= outp)).
    { intros Ho. destruct (OPOS Ho) as (X & OB & _). split; [exact X|].
      destruct OB as [heap | [fake | fixed]].
      - exact (ZcFkKitA.frame_apart_placeZ AI L RNG _ (LB ++ LBL) FK m' F outp out_cap HM (or_introl heap) ltac:(lia)).
      - exact (ZcFkKitA.frame_apart_placeZ AI L RNG _ (LB ++ LBL) FK m' F outp out_cap HM (or_intror fake) ltac:(lia)).
      - left;destruct fixed as [_ fixed];clear - fixed FI;unfold GzipDecompStaticOutputAU.inside in fixed;lia. }
    hide_propP.
     
    assert (TD : forall P len, 0 <= P -> P + len <= AddrAUS.img_hi -> 0 < len ->
              MemRel.disj_franges ([(bv_unsigned sp - 672, 672)]   ++ FrameA.fake_out L
                                   ++ stk_out (fa_ofA (bv_unsigned sp)) FrameA.SM_STK)
                (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len X0 X1 X2 x Hx.
      exact (A_ientM.tab_disjM (bv_unsigned sp) lo (fa_ofA (bv_unsigned sp)) (ABase.al_fake L) P len x AL
               ltac:(lia) ltac:(lia) FKA X0 X1 X2 Hx). }
    assert (CKT' : Ck6aStmt.ck_tabs_shz0 m').
    { destruct CKT as (C1 & C2 & C3). split; [| split].
      - exact (ShadowE1.shz0_agree s6a_segs _ m m' _ _ AGo (TD AddrAUS.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) C1).
      - exact (ShadowE1.shz0_agree s6a_segs _ m m' _ _ AGo
                 (TD AddrAUS.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) C2).
      - exact (ShadowE1.shz0_agree s6a_segs _ m m' _ _ AGo (TD AddrAUS.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) C3). }
     
    pose proof (FFA L RNG _ _ m' 0 F (AFake_iface.fk_fsize 0) HM (or_introl eq_refl))
      as (FLc & FLr & FLb & FLt & _ & _ & FLa1 & FLa2 & _).
    assert (FLM : forall x : word, bv_unsigned x = AFake_iface.fflag L 0 F -> m' x <> None).
    { intros x Hx. assert (FLI : AddrAUS.img_hi <= AFake_iface.fflag L 0 F)
        by (unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in FLb; lia).
      pose proof (IbE3aA.mapped_of_wr_atA m' _ 1 (IbE3aA.rw_cells_wrA m' _ _ FLc) (or_intror FLI)) as MP.
      exact (MP x ltac:(lia)). }
     
    pose proof (A_ientX.ent_modelA v ist sT inb out_cap z CI SQ NS RG H0 eq_refl eq_refl MSG)
      as (LXv & MR & WB15 & UT & WT).
     
    pose proof (ZcFkKitA.frame_apart_placeZ AI L RNG _ (LB ++ LBL) FK m' F pv 112 HM PVB ltac:(lia)) as PVF.
    pose proof (frame_apartP L RNG _ (LB ++ LBL) FK m' F bs S 7176 HM IbS SB1 SB2 ltac:(lia)) as SF.
    pose proof (GzipInputLayoutAU.allocated_frame AI L RNG _ _ m' _ inp (zlength inb) F IIB HM (or_introl eq_refl)) as IFr.
    hide_propP.
    split.
    {  
      assert (WIN : arr_len (is_window sT) = 0 /\ W = 0
                    \/ 0 < arr_len (is_window sT) <= 2 ^ 23 /\ arr_len (is_window sT) mod 8 = 0 /\ 0 < W
                       /\ W mod 16 = 0 /\ AddrAUS.img_hi <= W /\ amem_rng W (arr_len (is_window sT))
                       /\ (W + arr_len (is_window sT) <= lo \/ bv_unsigned sp <= W)
                       /\ (W + arr_len (is_window sT) <= F \/ F + 64 <= W)).
      { destruct WCASE as [(E0 & E1) | (W0 & _ & Wb & EW)]; [left; split; assumption|]. right.
        destruct (WP W0) as (_ & _ & Wm & WI & _ & WA).
        destruct (WBK W0) as (b & bw & Eb & Ebw & W1 & W2).
        assert (WPOS : 0 < arr_len (is_window sT)) by (rewrite EW; apply Z.pow_pos_nonneg; lia).
        pose proof (apart_blkP _ pv ist lo sp b bw ZAP
                      ltac:(unfold LibRepA.inf_blksA, LibRepA.oblkA; rewrite Eb; right; left; reflexivity) Ebw) as WAP.
        pose proof (frame_apartP L RNG _ (LB ++ LBL) FK m' F bw W _ HM (BMI _ _ Ebw) W1 W2 ltac:(lia)) as WFr.
        unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size in W1, W2, WAP.
        split; [split; [exact WPOS | rewrite EW; apply Z.pow_le_mono_r; lia]|].
        split.
        { rewrite EW. replace (is_wbits sT) with ((is_wbits sT - 3) + 3) by lia. rewrite Z.pow_add_r by lia.
          change (2 ^ 3) with 8. apply Z.mod_mul. lia. }
        split; [lia|]. split; [exact Wm|]. split; [exact WI|]. split; [exact WA|]. split; [lia | exact WFr]. }
      assert (DZS : sep pv 112 S 7176) by (unfold sep; exact APs).
      assert (DZI : sep pv 112 (inp - 4) (zlength inb + 4)).
      { apply sep_ofP; [lia | lia |]. intros a Ha Hin. apply (proj1 (ISEP a ltac:(lia))). exact Ha. }
      assert (DZO : sep pv 112 outp out_cap).
      { destruct (Z.eq_dec out_cap 0) as [E0 | E0].
        - destruct (OZ E0) as (X & _ & _). unfold sep. rewrite E0. lia.
        - apply sep_ofP; [lia | lia |]. intros a Ha Hin. apply (proj1 (OSEP a Hin)). exact Ha. }
      assert (DZW : sep pv 112 W (arr_len (is_window sT))).
      { destruct WCASE as [(E0 & E1) | (W0 & _)]; unfold sep; [right; lia | exact (proj1 (APw W0))]. }
      assert (DSI : sep S 7176 (inp - 4) (zlength inb + 4)).
      { apply sep_ofP; [lia | lia |]. intros a Ha Hin. apply (proj2 (ISEP a ltac:(lia))).
        apply (fp_selfP _ ist bs a EbS'). lia. }
      assert (DSO : 0 < out_cap -> sep S 7176 outp out_cap).
      { intros Ho. apply sep_ofP; [lia | lia |]. intros a Ha Hin. apply (proj1 (proj2 (OSEP a Hin))).
        apply (fp_selfP _ ist bs a EbS'). lia. }
      assert (DSW : sep S 7176 W (arr_len (is_window sT))).
      { destruct WCASE as [(E0 & E1) | (W0 & _)]; unfold sep; [right; lia | exact (proj2 (APw W0))]. }
      assert (DIO : sep (inp - 4) (zlength inb + 4) outp out_cap).
      { destruct (Z.eq_dec out_cap 0) as [E0 | E0].
        - destruct (OZ E0) as (_ & X & _). unfold sep. rewrite E0. lia.
        - apply sep_ofP; [lia | lia |]. intros a Ha Hin. apply (proj1 (proj2 (proj2 (OSEP a Hin)))). lia. }
      assert (DIW : sep (inp - 4) (zlength inb + 4) W (arr_len (is_window sT))).
      { destruct WCASE as [(E0 & E1) | (W0 & _ & Wb & EW)]; [unfold sep; right; lia|].
        destruct (WBK W0) as (b & bw & Eb & Ebw & W1 & W2).
        assert (WPOS : 0 < arr_len (is_window sT)) by (rewrite EW; apply Z.pow_pos_nonneg; lia).
        apply sep_ofP; [lia | exact WPOS |]. intros a Ha Hin. apply (proj2 (ISEP a ltac:(lia))).
        apply (fp_winP _ ist b bw a Eb Ebw). lia. }
      assert (DOW : 0 < out_cap -> sep outp out_cap W (arr_len (is_window sT))).
      { intros Ho. destruct WCASE as [(E0 & E1) | (W0 & _ & Wb & EW)]; [unfold sep; right; lia|].
        destruct (WBK W0) as (b & bw & Eb & Ebw & W1 & W2).
        assert (WPOS : 0 < arr_len (is_window sT)) by (rewrite EW; apply Z.pow_pos_nonneg; lia).
        apply sep_ofP; [lia | exact WPOS |]. intros a Ha Hin. apply (proj1 (proj2 (OSEP a Ha))).
        apply (fp_winP _ ist b bw a Eb Ebw). lia. }
      assert (PVL' : pv + 112 <= lo \/ bv_unsigned sp <= pv) by (unfold hidP in PVL; lia).
      assert (SAP' : S + 7176 <= lo \/ bv_unsigned sp <= S)
        by (unfold hidP in SAP; unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size in SB1, SB2, SAP; lia).
      assert (IFr' : inp + zlength inb <= F \/ F + 64 <= inp - 4) by (unfold hidP in IFr; lia).
      assert (OP63 : outp + out_cap < 2 ^ 63) by (unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia).
      assert (FL' : 0 <= flush <= 6) by (unfold Z_NO_FLUSH, Z_TREES in FL; lia).
      refine (GzipUserGeometryAU.ent_ctxA (ca_R0 v) L (bv_unsigned sp) lo pv S inp (zlength inb) outp out_cap W
                (arr_len (is_window sT)) flush (zs_total_out z) F _ AL HL LS SP47' SPm FB F64 PV0 PV8 PVA PVI PVL' PVF
                Sm SI SAM SAP' SF WIN ZI0 N31 II IA IL IFr' OP0 OC OP63 OI OL OPF DZS DZI DZO DZW DSI DSO DSW DIO DIW DOW
                FL' TO).
      exact RAm. }
    split.
    {  
      assert (AT8 : ABase.al_top L mod 8 = 0) by (clear - ATm; Z.div_mod_to_equations; lia).
      refine (GzipUserFootprintAU.ent_fpA L RNG (ca_R0 v) (bv_unsigned sp) lo pv S inp (zlength inb) outp out_cap W
                (arr_len (is_window sT)) flush (zs_total_out z) F _ LS SPT AT8 FF F64 FT RS RSS RI RIS AFR _ RP RPS _
                RSt RStS _ positive input_limit RIN RINS _ _ W0' _); try lia.
      - intros Ho. destruct (OPOS Ho) as (_ & _ & SLo).
        pose proof (SLo outp out_cap ltac:(lia) ltac:(lia) Ho) as (_ & _ & X1 & X2). split; [exact X1 | exact X2].
      - intros Hw. destruct (WF (WNZ ltac:(lia)) Hw) as (_ & X1 & X2). split; [exact X1 | exact X2]. }
    split.
    {  
      assert (OPOS' : 0 < out_cap -> (A_infwStmt.in_blocksA (LB ++ LBL) outp out_cap
                                      \/ ZiBackStmtA.in_fake_listA FK outp out_cap \/ GzipDecompStaticOutputAU.inside outp out_cap)
                                     /\ Callee6a.asan_win m outp out_cap /\ shz psegsAUS m outp out_cap).
      { intros Ho. destruct (OPOS Ho) as (_ & X & SLo). split; [destruct X as [heap|[fake|fixed]];[now left|right;now left|right;right;exact (proj2 fixed)]|].
        pose proof (SLo outp out_cap ltac:(lia) ltac:(lia) Ho) as SL1.
        split; [exact (proj1 (proj2 SL1)) | exact (proj1 SL1)]. }
      assert (WAW : 0 < arr_len (is_window sT) -> Callee6a.asan_win m W (arr_len (is_window sT)))
        by (intros Hw; exact (proj1 (WF (WNZ ltac:(lia)) Hw))).
      exact (GzipUserMemoryAU.ent_memA AI (ca_R0 v) L RNG _ (LB ++ LBL) FK _ HA m m' (bv_unsigned sp) lo pv S inp outp W
               out_cap flush F inb z sT junk pd BMI ST AL LS SP47' SPm SZ0 SRT PVB CUR INB (proj1 PB) actual IAW OUT (proj1 OC) OI
               OPOS' ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia) WNZ WAW TLF TDF TOR FKA AGo FKK GR MI RT SZM HM FOK FRC). }
    split; [exact LXv|]. split; [exact MR|].
    split.
    {  
      exact (ZcIentKA.ent_fkpA (ca_R0 v) L RNG (bv_unsigned sp) lo pv S inp (zlength inb) outp out_cap W
               (arr_len (is_window sT)) flush (zs_total_out z) F (AFake_iface.fflag L 0 F) AL LS FLb FLt
               ltac:(left; lia) FLr). }
    split.
    {  
      intros M2 put1 Hp HK HG. destruct FRC as (j0 & j1 & j2 & jk & FRC').
      assert (Pz : ir_put (w_r (GzipOutputEntryMemoryAU.W1A sT c)) = 0) by reflexivity.
      rewrite Pz in HK.
      exact (ZcIentKA.ent_keepA (ca_R0 v) L m' (bv_unsigned sp) lo pv S inp (zlength inb) outp out_cap W
               (arr_len (is_window sT)) flush (zs_total_out z) F (AFake_iface.fflag L 0 F) j0 j1 j2 jk AL HL LS SP47'
               FB F64 FKA FF FT PVA PVF SAM SF (proj1 OC) OPF FRC' SWF FLM CKT' M2 0 put1 ltac:(lia) Hp HK HG). }
    split; [exact WB15|].
    split; [intros Hw; exact (proj2 (proj2 (WF (WNZ ltac:(lia)) Hw)))|].
    split.
    { intros P n0 H1 H2 H3. destruct (OPOS ltac:(lia)) as (_ & _ & SLo).
      exact (proj2 (proj2 (proj2 (SLo P n0 H1 H2 H3)))). }
    split; [unfold hidP in OL; unfold IA_CSTK; lia|].
    split; [exact UT|]. split; [exact WT|].
     
    intros x Hx.
    assert (MSF : MemRel.mapped m' (shadow_of F) 8).
    { apply (IbE3aA.mapped_of_wr_atA m' (shadow_of F) 8).
      - unfold shw in SWF. replace (Z.of_nat (nshz F 64)) with 8 in SWF; [exact SWF|].
        unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((F + 64 - 1) / 8 - F / 8 + 1) with 8 by (clear - F64; Z.div_mod_to_equations; lia). reflexivity.
      - right. pose proof (A_ientM.sh_lowerM F FI) as X. unfold SHB in X. lia. }
    exact (MSF x Hx).
  Qed.
End EntP.
