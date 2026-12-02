(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b1 (                ), seat of             ,             the both twin (ASan + UBSan) of                     no
   machine step. It differs from its template in ONE NUMBER, in one zone: inflate's save area below sp is 672 bytes on both (the laid Both/J6A/InflCtx6a.IA_SAVE = 672;       's laid Both/DUA/Zi/A_ientM.tab_disjM states the zone so), 640 on ASan.
   And one more number: the lower bound of a heap address's shadow is SHB plus an eighth of the image's end (      's laid Both/DUA/Zi/A_ientM.sh_lowerM); this AU port writes it (addr! (AddrAU.img_hi / 8)) (         's             ).
   Comments below are the ASan text's and may name ASan numbers. *)
(* reloc14 2e3e05fea0904f1a5d5f819dc2ec6477 *)
(* g-residue (inflate() G6 case H-W,           ): A_infwHWE.infw_entryHWA by           's A_ientHP r1 proof (        ),
   copied word for word but for the statement's name and the one binder less (the ask premise A_ientHP never reads).
   A_ientHP's header follows.
              (ENT-H = A_infwHJRe.infw_entry2HA, part P;          ): THE ASSEMBLY,        's A_ientP at a header
   record hp <> 0. Section hypotheses:        's FFA (FrameFlagA.fake_flag_a) and FHB (FrameShA.frame_hb_a: a live
   heap block lies apart from the whole fake region; the instance meets both). What changes against        's:
   - the J6A world is at the head-erased twin iset_head sT 0 (parts X and M); the window case is        's win_caseP
     at the head-erased pair;
   - the call constants carry ca_hd = hp (ictxA / IAFP / fkpA moved by part X);
   - the record: hrepA at m with its ranges in live blocks gives hb and hrepA6 at m' (part R); each byte of the record
     lies below ATOP (heap blocks), apart from the frame F (AI_blocks_disjoint) and from the fake region (FHB), in
     client memory, and apart from the stream, its blocks, the input and the output (ENT-H's record premises); hctxA
     follows (part R), with the struct's shadow off the scratch ranges (sh_scrH);
   - the KEEP clause over bodyXAH (part K). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflateCarrier InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHWE.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientHX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientHM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientHR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientHK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbE3aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallH. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac clear_dm := repeat match goal with
  | H : _ \/ _ |- _ => clear H
  | H : context [Z.modulo] |- _ => clear H end.
Local Ltac clear_dnm := clear_dm; repeat match goal with H : ~ _ |- _ => clear H end.
Local Ltac dlia :=
  first [ solve [clear_dnm; lia]
        | solve [clear_dm; lia]
        | match goal with H : _ \/ _ |- _ => solve [revert H; clear_dm; intros H; lia] end
        | lia ].
Local Ltac dlia12 := first [ solve [clear_dnm; lia] | solve [clear_dm; lia] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0)).

Section EntHP.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FFA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_hb_a AI.

  (** a byte of the record: below ATOP, apart from the frame F and from the fake region, client memory *)
  Lemma rec_ptP : forall L RNG st (LB3 : list ablk3) (FK : list ablock) (M : mem) F HA id g x,
    AHEAPa L RNG st (FKBo0 F :: map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LB3 ++ FK) M ->
    (forall r, In r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.head_rangesA HA (id, g)) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA LB3 (fst r) (snd r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (fst r) (snd r)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.hfpA HA id g x ->
    x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP /\ ~ (F <= x < F + 64) /\ ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ)
    /\ (0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= x < 2 ^ 47).
  Proof using FHB.
    intros L RNG st LB3 FK M F HA id g x HM HRG (r & Hin & Hx).
    destruct (HRG r Hin) as ((blk & Hb & B1 & B2) & AM).
    assert (Hb' : In (ArmStmtA.to_ablock blk) (FKBo0 F :: map ArmStmtA.to_ablock LB3 ++ FK))
      by (right; apply in_or_app; left; apply in_map; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st _ M _ HM Hb')
      as (BB1 & BB2 & BB3).
    pose proof (A_ientP.frame_apartP AI L RNG st LB3 FK M F blk (fst r) (snd r) HM Hb B1 B2 ltac:(lia)) as FAP.
    pose proof (A_ientHR.blk_fakeH AI FHB L RNG st _ M blk (fst r) (snd r) HM Hb' B1 B2) as FKP.
    unfold ArmStmtA.to_ablock, ArmStmtA.ab3_addr, ArmStmtA.ab3_size in *. cbn [ABase.ab_addr ABase.ab_size] in BB1, BB2, BB3.
    split; [lia|]. split; [lia|]. split; [lia|].
    unfold amem_rng in AM. lia.
  Qed.

  Theorem infw_entryHWA_okA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHWE.infw_entryHWA AI RESV.
  Proof using FFA FHB.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk sT S W ans.
    intros PRE SP47 _ _ _ _ _ AFR FKA _ PV8 PVB ZAP ZFP CI CUR INB _ N31 IN0 II IA IIB IL ISL ISEP.
    intros OUT OC OP0 OI OL _ OAM OPOS OSEP OZ FL HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR CKT HN SQ NS SRT.
    intros m' F AGo FKK GR MI RT _ SZM FOK HM _ SWF FRC.
    intros v c flagp.
    subst flagp.
    destruct PRE as (HMm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & AL & HL & LS & SPT & SPm & SZ0 & _ & RAm & _
                     & RS & RSS & RI & RIS).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (fa_ofA_bounds (bv_unsigned sp)) as (Fa1 & Fa2). unfold IA_SAVE in Fa1.
    pose proof LS as LS'. unfold A_infwStmt.INFW_STACK_A in LS'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HMm)
      as (_ & ATm & _ & _ & _ & _ & _ & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HM)
      as (_ & _ & _ & _ & _ & _ & _ & AF2).
    assert (SP47' : bv_unsigned sp <= 2 ^ 47) by dlia.
    assert (ZI0 : 0 <= zlength inb) by (unfold zlength; dlia).
    pose proof FOK as (F0 & F64 & FB & FF & FT).
    assert (FI : AddrAU.img_hi <= F) by (unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in FB; dlia).
    (* the block map's blocks are LB ++ LBL's *)
    assert (BMI : forall b blk, LibRepA.bmapA (DState.d_blocks d) LBL b = Some blk -> In blk (LB ++ LBL))
      by (intros b blk E; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ E)).
    (* SEQ keeps the block ids and the head *)
    pose proof SQ as (EC & _). unfold InflateIeq.icoreq in EC.
    injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etot Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc
      Enext Esane Eback Eself.
    (* the twin's representation at m *)
    pose proof SRT as (ZS & GZ & _ & _ & _ & _ & _ & RG & (GS & GW) & _ & (APs & APw) & IV & _).
    destruct IV as (Sm & SI & _ & SAM & PVI & PVA & WZ & WP & _).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in APs, SAM.
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & ZSm & _ & _ & TO & _ & _ & PV0 & _ & _).
    A_ientP.hide_propP.
    (* the header record's id and address *)
    assert (HID : is_head ist <> 0).
    { intros E. unfold A_infwStmt.head_atA in HAT. rewrite E in HAT. cbn in HAT. exact (HN HAT). }
    assert (EHA : HA (is_head ist) = Some hp).
    { unfold A_infwStmt.head_atA in HAT. destruct (Z.eqb_spec (is_head ist) 0) as [E|E];
        [exfalso; exact (HID E) | exact HAT]. }
    assert (MSG : -1 <= zs_msg z <= 27).
    { destruct ZSm as (ma & [(E & _) | (E & _)] & _); [rewrite E; unfold MSG_NULL; dlia | dlia]. }
    (* the window, from        's win_caseP at the head-erased pair *)
    assert (WCASE : (W = 0 /\ arr_len (is_window sT) = 0)
                    \/ (W <> 0 /\ (exists b, is_window_blk sT = Some b) /\ 8 <= is_wbits sT <= 15
                        /\ arr_len (is_window sT) = 2 ^ is_wbits sT)).
    { exact (A_ientP.win_caseP (iset_head ist 0) (iset_head sT 0) W CI (A_ientHX.seq_head0H ist sT SQ) RG eq_refl WZ). }
    A_ientP.hide_propP.
    (* the blocks: the z_stream's, the state's, the window's, the input's *)
    pose proof PVB as (bz & Hbz & Z1 & Z2).
    destruct GS as (bs & EbS & ES & ENS). change (ZRepA.hka_hdr ZRepA.HKA_FA) with 32 in ES, ENS.
    assert (EbS' : LibRepA.bmapA (DState.d_blocks d) LBL (is_self_blk ist) = Some bs) by (rewrite <- Eself; exact EbS).
    assert (SB1 : ArmStmtA.ab3_addr bs <= S) by (unfold ArmStmtA.ab3_addr; dlia).
    assert (SB2 : S + 7176 <= ArmStmtA.ab3_addr bs + ArmStmtA.ab3_size bs)
      by (unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENS; unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size; dlia).
    pose proof (BMI _ _ EbS) as IbS.
    assert (WBK : W <> 0 -> exists b bw, is_window_blk ist = Some b /\ LibRepA.bmapA (DState.d_blocks d) LBL b = Some bw
                                         /\ ArmStmtA.ab3_addr bw <= W
                                         /\ W + arr_len (is_window sT) <= ArmStmtA.ab3_addr bw + ArmStmtA.ab3_size bw).
    { intros W0. unfold ZRepA.ogrant_atA in GW. revert GW.
      destruct (is_window_blk sT) as [b|] eqn:EB; intros GW; [| exfalso; exact (W0 GW)].
      destruct GW as (bw & Eb & E1 & E2). change (ZRepA.hka_hdr ZRepA.HKA_FA) with 32 in E1, E2.
      exists b, bw. split; [rewrite <- Ewblk; first [reflexivity | exact EB]|]. split; [exact Eb|].
      unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size. dlia. }
    pose proof IIB as (bi & Hbi & I1 & I2).
    (* the stream apart from the free stack *)
    pose proof (A_ientP.apart_strmP _ pv ist lo sp ZAP) as PVL.
    pose proof (A_ientP.apart_blkP _ pv ist lo sp (is_self_blk ist) bs ZAP ltac:(left; reflexivity) EbS') as SAP.
    A_ientP.hide_propP.
    (* the footprint *)
    destruct ZFP as (ZFPz & ZFPb).
    pose proof (ZFPz pv 112 ltac:(dlia) ltac:(dlia) ltac:(dlia)) as (_ & _ & RP & RPS).
    pose proof (ZFPb (is_self_blk ist) bs ltac:(left; reflexivity) EbS' S 7176 SB1 SB2 ltac:(dlia)) as (_ & _ & RSt & RStS).
    pose proof (ISL (inp - 4) (zlength inb + 4) ltac:(dlia) ltac:(dlia) ltac:(dlia)) as (_ & IAW & RIN & RINS).
    (* the window, if any *)
    assert (WF : W <> 0 -> 0 < arr_len (is_window sT) ->
                 Callee6a.asan_win m W (arr_len (is_window sT)) /\ rng RNG W (arr_len (is_window sT))
                 /\ CalleeF6a.win_shad_rng RNG W (arr_len (is_window sT))).
    { intros W0 Hw. destruct (WBK W0) as (b & bw & Eb & Ebw & W1 & W2).
      pose proof (ZFPb b bw ltac:(unfold LibRepA.inf_blksA, LibRepA.oblkA; rewrite Eb; right; left; reflexivity) Ebw
                    W _ W1 W2 Hw) as (_ & X1 & X2 & X3).
      split; [exact X1|]. split; [exact X2 | exact X3]. }
    assert (WNZ : arr_len (is_window sT) <> 0 -> W <> 0)
      by (intros Hn; destruct WCASE as [(_ & E) | (W0 & _)]; [dlia | exact W0]).
    assert (W0' : 0 <= W) by (destruct WCASE as [(E & _) | (W0 & _)]; [dlia | destruct (WP W0) as (_ & _ & _ & X & _); dlia]).
    A_ientP.hide_propP.
    (* the output's footprint and block *)
    assert (OPF : 0 < out_cap -> amem_rng outp out_cap /\ (outp + out_cap <= F \/ F + 64 <= outp)).
    { intros Ho. destruct (OPOS Ho) as (X & (bo & Hbo & O1 & O2) & _). split; [exact X|].
      exact (A_ientP.frame_apartP AI L RNG _ (LB ++ LBL) FK m' F bo outp out_cap HM Hbo O1 O2 ltac:(dlia)). }
    A_ientP.hide_propP.
    (* the crc tables' and the image tables' shadow at m' *)
    assert (TD : forall P len, 0 <= P -> P + len <= AddrAU.img_hi -> 0 < len ->
              MemRel.disj_franges ([(bv_unsigned sp - 672, 672)] ++ FrameA.fake_out L
                                   ++ stk_out (fa_ofA (bv_unsigned sp)) FrameA.SM_STK)
                (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len X0 X1 X2 x Hx.
      exact (A_ientM.tab_disjM (bv_unsigned sp) lo (fa_ofA (bv_unsigned sp)) (ABase.al_fake L) P len x AL
               ltac:(dlia) ltac:(dlia) FKA X0 X1 X2 Hx). }
    assert (CKT' : Ck6aStmt.ck_tabs_shz0 m').
    { destruct CKT as (C1 & C2 & C3). split; [| split].
      - exact (ShadowE1.shz0_agree s6a_segs _ m m' _ _ AGo (TD AddrAU.d_crc_table 1024 ltac:(dlia) ltac:(dlia) ltac:(dlia)) C1).
      - exact (ShadowE1.shz0_agree s6a_segs _ m m' _ _ AGo
                 (TD AddrAU.d_crc_braid_table 4096 ltac:(dlia) ltac:(dlia) ltac:(dlia)) C2).
      - exact (ShadowE1.shz0_agree s6a_segs _ m m' _ _ AGo (TD AddrAU.d_x2n_table 128 ltac:(dlia) ltac:(dlia) ltac:(dlia)) C3). }
    (* the hbuf frame's flag *)
    pose proof (FFA L RNG _ _ m' 0 F (AFake_iface.fk_fsize 0) HM (or_introl eq_refl))
      as (FLc & FLr & FLb & FLt & _ & _ & FLa1 & FLa2 & _).
    assert (FLM : forall x : word, bv_unsigned x = AFake_iface.fflag L 0 F -> m' x <> None).
    { intros x Hx. assert (FLI : AddrAU.img_hi <= AFake_iface.fflag L 0 F)
        by (unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in FLb; dlia).
      pose proof (IbE3aA.mapped_of_wr_atA m' _ 1 (IbE3aA.rw_cells_wrA m' _ _ FLc) (or_intror FLI)) as MP.
      exact (MP x ltac:(dlia)). }
    (* the model: LXA, the mode, the window bound, UIc / WCL at the head-erased twin *)
    pose proof (A_ientHX.ent_modelAh v ist sT inb out_cap z CI SQ NS RG eq_refl eq_refl MSG)
      as (LXv & MR & WB15 & UT & WT).
    (* the objects' frame-apartness *)
    pose proof (A_ientP.frame_apartP AI L RNG _ (LB ++ LBL) FK m' F bz pv 112 HM Hbz Z1 Z2 ltac:(dlia)) as PVF.
    pose proof (A_ientP.frame_apartP AI L RNG _ (LB ++ LBL) FK m' F bs S 7176 HM IbS SB1 SB2 ltac:(dlia)) as SF.
    pose proof (A_ientP.frame_apartP AI L RNG _ (LB ++ LBL) FK m' F bi (inp - 4) (zlength inb + 4) HM Hbi I1 I2
                  ltac:(dlia)) as IFr.
    A_ientP.hide_propP.
    (* ---- the header record ---- *)
    pose proof (HREP HN) as HR. pose proof (HFIT HID) as HF. pose proof (HRNG HID) as HRG.
    pose proof (HAPT HID) as HAP. pose proof (HDJ HID) as HDJ'.
    destruct (A_ientHR.hrepA6H AI L RNG _ (LB ++ LBL) FK m m' F HA (is_head ist) hp hd HR EHA
                ltac:(intros r Hin; destruct (HRG r Hin) as (X1 & X2 & X3 & _ & X5); exact (conj X1 (conj X2 (conj X3 X5))))
                FKK GR HM) as (hb & HR6 & HBO).
    assert (RPT : forall x, A_infwStmt.hfpA HA (is_head ist) hd x ->
              x < ATOP /\ ~ (F <= x < F + 64) /\ ~ (ABase.al_fake L <= x < ABase.al_fake L + AFake_iface.FAKESZ)
              /\ (0 <= x < SHB \/ HIGHMEM_LO <= x < 2 ^ 47)).
    { intros x Hx. apply (rec_ptP L RNG _ (LB ++ LBL) FK m' F HA (is_head ist) hd x HM); [| exact Hx].
      intros r Hin. destruct (HRG r Hin) as (X1 & X2 & _). exact (conj X1 X2). }
    assert (SHF : SHB + (addr! (AddrAU.img_hi / 8)) <= shadow_of (ABase.al_fake L)
                  /\ shadow_of (ABase.al_fake L) + AFake_iface.FAKESZ / 8 <= HIGHMEM_LO).
    { pose proof FKA as FKA'. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ in FKA' |- *.
      assert (K1 : AddrAU.img_hi <= ABase.al_fake L) by (clear - FKA'; dlia).
      assert (K2 : ABase.al_fake L + 11571200 <= 2 ^ 47)
        by (clear - FKA' AHi; change (2 ^ 47) with 140737488355328 in *; dlia).
      split; [exact (A_ientM.sh_lowerM (ABase.al_fake L) K1)|].
      pose proof (A_ientM.sh_fakeM (ABase.al_fake L) (2 ^ 47) ltac:(clear - K1; dlia) K2) as X1.
      pose proof (A_ientM.sh_hiM (2 ^ 47) ltac:(clear; lia)) as X2. change (11571200 / 8) with (addr! (AFake_iface.FAKESZ / 8)).
      clear - X1 X2. dlia. }
    assert (FPD : forall x, A_infwStmt.hfpA HA (is_head ist) hd x ->
       ~ (fa_ofA (bv_unsigned sp) <= x < bv_unsigned sp) /\ ~ (F <= x < F + IA_NFR)
       /\ ~ (fa_ofA (bv_unsigned sp) - IA_CSTK <= x < fa_ofA (bv_unsigned sp))
       /\ ~ (S <= x < S + 7176) /\ ~ (pv <= x < pv + 112) /\ ~ (inp - 4 <= x < inp - 4 + (zlength inb + 4))
       /\ ~ (outp <= x < outp + out_cap) /\ ~ (W <= x < W + arr_len (is_window sT))
       /\ ~ MemRel.in_franges (A_infwEntry.fk_scrA L F) x /\ x + 8 <= fa_ofA (bv_unsigned sp) - IA_CSTK).
    { intros x Hx. destruct (RPT x Hx) as (XA & XF & XK & XC). destruct (HDJ' x Hx) as (D1 & D2 & D3).
      unfold IA_NFR, IA_CSTK.
      assert (XS : x + 8 <= fa_ofA (bv_unsigned sp) - 16384) by (clear - XA AL LS' Fa1; dlia).
      split; [clear - XS Fa1; dlia|]. split; [exact XF|]. split; [clear - XS; dlia|].
      split; [intros Y; apply D2; apply (A_ientP.fp_selfP _ ist bs x EbS'); clear - Y SB1 SB2; dlia|].
      split; [exact D1|]. split; [clear - D3; dlia|].
      split; [intros Y; destruct (OSEP x Y) as (_ & _ & _ & O4 & _); exact (O4 HN Hx)|].
      split.
      { intros Y. assert (W0 : W <> 0) by (apply WNZ; clear - Y; dlia). destruct (WBK W0) as (b & bw & Eb & Ebw & W1 & W2).
        apply D2. apply (A_ientP.fp_winP _ ist b bw x Eb Ebw). clear - Y W1 W2; dlia. }
      split; [| exact XS].
      unfold A_infwEntry.fk_scrA. cbn [MemRel.in_franges]. pose proof SHF as (SH1 & SH2).
      clear - XK XC SH1 SH2 FF FT.
      unfold AFake_iface.FAKESZ in *. change (11571200 / 8) with (addr! (AFake_iface.FAKESZ / 8)) in *.
      unfold SHB, HIGHMEM_LO in *. change (2 ^ 47) with 140737488355328 in XC. dlia. }
    (* the struct's range *)
    assert (HR0 : In (hp, Z.of_N SIZEOF_gz_header) (ZtRepA.head_rangesA HA (is_head ist, hd)))
      by (unfold ZtRepA.head_rangesA; rewrite EHA; left; reflexivity).
    destruct (HRG _ HR0) as ((bh & Hbh & BH1 & BH2) & AMh & OIh & _ & _). cbn [fst snd] in BH1, BH2, AMh, OIh.
    change (Z.of_N SIZEOF_gz_header) with 80 in BH1, BH2, AMh, OIh.
    pose proof (A_ientHR.blk_fakeH AI FHB L RNG _ _ m' bh hp 80 HM
                  ltac:(right; apply in_or_app; left; apply in_map; exact Hbh) BH1 BH2) as HFK.
    pose proof HR6 as (Hh0 & Hh8 & _).
    pose proof (A_ientHR.sh_scrH L F hp HFK Hh8 AMh OIh FKA FF FT) as DSH.
    (* r2: every buffer's shadow off the scratch ranges (heap blocks apart from the fake region) *)
    assert (DSB : forall p (l : list Z), In (p, Z.of_nat (length l)) (ZtRepA.head_rangesA HA (is_head ist, hd)) ->
              MemRel.disj_franges (A_infwEntry.fk_scrA L F) (shadow_of p) (Z.of_nat (nshz p (Z.of_nat (length l))))).
    { intros p l Hin. destruct (HRG _ Hin) as ((bb & Hbb & BB1 & BB2) & AMb & OIb & _ & _).
      cbn [fst snd] in BB1, BB2, AMb, OIb.
      pose proof (A_ientHR.blk_fakeH AI FHB L RNG _ _ m' bb p _ HM
                    ltac:(right; apply in_or_app; left; apply in_map; exact Hbb) BB1 BB2) as BFK.
      exact (A_ientHR.sh_scr_rngH L F p _ BFK (Nat2Z.is_nonneg _) AMb OIb FKA FF FT). }
    A_ientP.hide_propP.
    exists hb.
    split; [exact HBO|].
    split.
    { (* hctxA *)
      apply (A_ientHR.hctxAH (ca_R0 v) (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT))
               flush (zs_total_out z) F L RNG m HA (is_head ist) hp hd hb (Z.lt_le_incl _ _ Hh0) EHA HBO);
        [| exact FPD | exact HAP
               | exact HF | exact DSH | exact DSB].
      intros r Hin. destruct (HRG r Hin) as (_ & _ & _ & _ & X5). exact X5. }
    split; [exact (A_ientHR.hfitH hd HF)|].
    split; [exact HR6|].
    split.
    { (* ictxA *)
      apply A_ientHX.ictxA_hdH.
      assert (WIN : arr_len (is_window sT) = 0 /\ W = 0
                    \/ 0 < arr_len (is_window sT) <= 2 ^ 23 /\ arr_len (is_window sT) mod 8 = 0 /\ 0 < W
                       /\ W mod 16 = 0 /\ AddrAU.img_hi <= W /\ amem_rng W (arr_len (is_window sT))
                       /\ (W + arr_len (is_window sT) <= lo \/ bv_unsigned sp <= W)
                       /\ (W + arr_len (is_window sT) <= F \/ F + 64 <= W)).
      { destruct WCASE as [(E0 & E1) | (W0 & _ & Wb & EW)]; [left; split; assumption|]. right.
        destruct (WP W0) as (_ & _ & Wm & WI & _ & WA).
        destruct (WBK W0) as (b & bw & Eb & Ebw & W1 & W2).
        assert (WPOS : 0 < arr_len (is_window sT)) by (rewrite EW; apply Z.pow_pos_nonneg; dlia).
        pose proof (A_ientP.apart_blkP _ pv ist lo sp b bw ZAP
                      ltac:(unfold LibRepA.inf_blksA, LibRepA.oblkA; rewrite Eb; right; left; reflexivity) Ebw) as WAP.
        pose proof (A_ientP.frame_apartP AI L RNG _ (LB ++ LBL) FK m' F bw W _ HM (BMI _ _ Ebw) W1 W2 ltac:(dlia))
          as WFr.
        unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size in W1, W2, WAP.
        split; [split; [exact WPOS | rewrite EW; apply Z.pow_le_mono_r; dlia]|].
        split.
        { rewrite EW. replace (is_wbits sT) with ((is_wbits sT - 3) + 3) by dlia. rewrite Z.pow_add_r by dlia.
          change (2 ^ 3) with 8. apply Z.mod_mul. dlia. }
        split; [dlia|]. split; [exact Wm|]. split; [exact WI|]. split; [exact WA|]. split; [dlia | exact WFr]. }
      assert (DZS : sep pv 112 S 7176) by (unfold sep; exact APs).
      assert (DZI : sep pv 112 (inp - 4) (zlength inb + 4)).
      { apply A_ientP.sep_ofP; [dlia | dlia |]. intros a Ha Hin. apply (proj1 (ISEP a ltac:(dlia))). exact Ha. }
      assert (DZO : sep pv 112 outp out_cap).
      { destruct (Z.eq_dec out_cap 0) as [E0 | E0].
        - destruct (OZ E0) as (X & _ & _). unfold sep. rewrite E0. dlia.
        - apply A_ientP.sep_ofP; [dlia | dlia |]. intros a Ha Hin. apply (proj1 (OSEP a Hin)). exact Ha. }
      assert (DZW : sep pv 112 W (arr_len (is_window sT))).
      { destruct WCASE as [(E0 & E1) | (W0 & _)]; unfold sep; [right; dlia | exact (proj1 (APw W0))]. }
      assert (DSI : sep S 7176 (inp - 4) (zlength inb + 4)).
      { apply A_ientP.sep_ofP; [dlia | dlia |]. intros a Ha Hin. apply (proj2 (ISEP a ltac:(dlia))).
        apply (A_ientP.fp_selfP _ ist bs a EbS'). dlia. }
      assert (DSO : 0 < out_cap -> sep S 7176 outp out_cap).
      { intros Ho. apply A_ientP.sep_ofP; [dlia | dlia |]. intros a Ha Hin. apply (proj1 (proj2 (OSEP a Hin))).
        apply (A_ientP.fp_selfP _ ist bs a EbS'). dlia. }
      assert (DSW : sep S 7176 W (arr_len (is_window sT))).
      { destruct WCASE as [(E0 & E1) | (W0 & _)]; unfold sep; [right; dlia | exact (proj2 (APw W0))]. }
      assert (DIO : sep (inp - 4) (zlength inb + 4) outp out_cap).
      { destruct (Z.eq_dec out_cap 0) as [E0 | E0].
        - destruct (OZ E0) as (_ & X & _). unfold sep. rewrite E0. dlia.
        - apply A_ientP.sep_ofP; [dlia | dlia |]. intros a Ha Hin. apply (proj1 (proj2 (proj2 (OSEP a Hin)))). dlia. }
      assert (DIW : sep (inp - 4) (zlength inb + 4) W (arr_len (is_window sT))).
      { destruct WCASE as [(E0 & E1) | (W0 & _ & Wb & EW)]; [unfold sep; right; dlia|].
        destruct (WBK W0) as (b & bw & Eb & Ebw & W1 & W2).
        assert (WPOS : 0 < arr_len (is_window sT)) by (rewrite EW; apply Z.pow_pos_nonneg; dlia).
        apply A_ientP.sep_ofP; [dlia | exact WPOS |]. intros a Ha Hin. apply (proj2 (ISEP a ltac:(dlia))).
        apply (A_ientP.fp_winP _ ist b bw a Eb Ebw). dlia. }
      assert (DOW : 0 < out_cap -> sep outp out_cap W (arr_len (is_window sT))).
      { intros Ho. destruct WCASE as [(E0 & E1) | (W0 & _ & Wb & EW)]; [unfold sep; right; dlia|].
        destruct (WBK W0) as (b & bw & Eb & Ebw & W1 & W2).
        assert (WPOS : 0 < arr_len (is_window sT)) by (rewrite EW; apply Z.pow_pos_nonneg; dlia).
        apply A_ientP.sep_ofP; [dlia | exact WPOS |]. intros a Ha Hin. apply (proj1 (proj2 (OSEP a Ha))).
        apply (A_ientP.fp_winP _ ist b bw a Eb Ebw). dlia. }
      assert (PVL' : pv + 112 <= lo \/ bv_unsigned sp <= pv) by (unfold A_ientP.hidP in PVL; dlia).
      assert (SAP' : S + 7176 <= lo \/ bv_unsigned sp <= S)
        by (unfold A_ientP.hidP in SAP; unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size in SB1, SB2, SAP; dlia).
      assert (IFr' : inp + zlength inb <= F \/ F + 64 <= inp - 4) by (unfold A_ientP.hidP in IFr; dlia).
      assert (OP63 : outp + out_cap < 2 ^ 63) by (unfold amem_rng, SHB, HIGHMEM_LO in OAM; dlia).
      assert (FL' : 0 <= flush <= 6) by (unfold Z_NO_FLUSH, Z_TREES in FL; dlia).
      refine (A_ientC.ent_ctxA (ca_R0 v) L (bv_unsigned sp) lo pv S inp (zlength inb) outp out_cap W
                (arr_len (is_window sT)) flush (zs_total_out z) F _ AL HL LS SP47' SPm FB F64 PV0 PV8 PVA PVI PVL' PVF
                Sm SI SAM SAP' SF WIN ZI0 N31 II IA IL IFr' OP0 OC OP63 OI OL OPF DZS DZI DZO DZW DSI DSO DSW DIO DIW DOW
                FL' TO).
      exact RAm. }
    split.
    { (* IAFP *)
      apply A_ientHX.IAFP_hdH.
      assert (AT8 : ABase.al_top L mod 8 = 0) by (clear - ATm; Z.div_mod_to_equations; dlia).
      refine (A_ientF.ent_fpA L RNG (ca_R0 v) (bv_unsigned sp) lo pv S inp (zlength inb) outp out_cap W
                (arr_len (is_window sT)) flush (zs_total_out z) F _ LS SPT AT8 FF F64 FT RS RSS RI RIS AFR _ RP RPS _
                RSt RStS _ ZI0 RIN RINS _ _ W0' _); try dlia12.
      - intros Ho. destruct (OPOS Ho) as (_ & _ & SLo).
        pose proof (SLo outp out_cap ltac:(dlia) ltac:(dlia) Ho) as (_ & _ & X1 & X2). split; [exact X1 | exact X2].
      - intros Hw. destruct (WF (WNZ ltac:(dlia)) Hw) as (_ & X1 & X2). split; [exact X1 | exact X2]. }
    split.
    { (* CMEMA at the head-erased twin *)
      assert (OPOS' : 0 < out_cap -> A_infwStmt.in_blocksA (LB ++ LBL) outp out_cap
                                     /\ Callee6a.asan_win m outp out_cap).
      { intros Ho. destruct (OPOS Ho) as (_ & X & SLo). split; [exact X|].
        exact (proj1 (proj2 (SLo outp out_cap ltac:(dlia) ltac:(dlia) Ho))). }
      assert (WAW : 0 < arr_len (is_window sT) -> Callee6a.asan_win m W (arr_len (is_window sT)))
        by (intros Hw; exact (proj1 (WF (WNZ ltac:(dlia)) Hw))).
      exact (A_ientHM.ent_memAh AI (ca_R0 v) L RNG _ (LB ++ LBL) FK _ HA m m' (bv_unsigned sp) lo pv S inp outp W
               out_cap flush F hp inb z sT junk BMI ST AL LS SP47' SPm SZ0 SRT PVB CUR INB IN0 IIB IAW OUT (proj1 OC) OI
               OPOS' WNZ WAW TLF TDF TOR FKA AGo FKK GR MI RT SZM HM FOK FRC). }
    split; [exact LXv|]. split; [exact MR|].
    split.
    { (* fkpA *)
      apply A_ientHX.fkpA_hdH.
      exact (A_ientK.ent_fkpA (ca_R0 v) L RNG (bv_unsigned sp) lo pv S inp (zlength inb) outp out_cap W
               (arr_len (is_window sT)) flush (zs_total_out z) F (AFake_iface.fflag L 0 F) AL LS FLb FLt
               ltac:(left; dlia) FLr). }
    split.
    { (* KEEP, over the final record's footprint inside the entry's *)
      intros M2 g' put1 Hp HINC HK HG. destruct FRC as (j0 & j1 & j2 & jk & FRC').
      assert (Pz : ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) c)) = 0) by reflexivity.
      rewrite Pz in HK.
      assert (RECF : forall x, InflHdSA.hfpA6 hp hb hd x ->
                     ~ (F <= x < F + 64) /\ (0 <= x < SHB \/ HIGHMEM_LO <= x < 2 ^ 47)).
      { intros x Hx. destruct (RPT x (A_ientHR.hfp_hfpAH HA (is_head ist) hp hd hb x EHA HBO Hx)) as (_ & X2 & _ & X4).
        split; [exact X2 | exact X4]. }
      exact (A_ientHK.ent_keepAh (ca_R0 v) L m' (bv_unsigned sp) lo pv S inp (zlength inb) outp out_cap W
               (arr_len (is_window sT)) flush (zs_total_out z) F (AFake_iface.fflag L 0 F) j0 j1 j2 jk hp hb hd AL HL LS
               SP47' FB F64 FKA FF FT PVA PVF SAM SF (proj1 OC) OPF FRC' SWF FLM CKT' RECF M2 g' 0 put1 (Z.le_refl 0) Hp HINC
               HK HG). }
    split; [exact WB15|].
    split; [intros Hw; exact (proj2 (proj2 (WF (WNZ ltac:(dlia)) Hw)))|].
    split.
    { intros P n0 H1 H2 H3. destruct (OPOS ltac:(dlia)) as (_ & _ & SLo).
      exact (proj2 (proj2 (proj2 (SLo P n0 H1 H2 H3)))). }
    split; [unfold A_ientP.hidP in OL; unfold IA_CSTK; dlia|].
    split; [exact UT|]. split; [exact WT|].
    (* F's shadow mapped *)
    intros x Hx.
    assert (MSF : MemRel.mapped m' (shadow_of F) 8).
    { apply (IbE3aA.mapped_of_wr_atA m' (shadow_of F) 8).
      - unfold shw in SWF. replace (Z.of_nat (nshz F 64)) with 8 in SWF; [exact SWF|].
        unfold nshz. rewrite !Z.shiftr_div_pow2 by dlia. change (2 ^ 3) with 8.
        replace ((F + 64 - 1) / 8 - F / 8 + 1) with 8 by (clear - F64; Z.div_mod_to_equations; dlia). reflexivity.
      - right. pose proof (A_ientM.sh_lowerM F FI) as X. unfold SHB in X. dlia. }
    exact (MSF x Hx).
  Qed.
End EntHP.
