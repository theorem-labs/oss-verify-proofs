(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import FreeShadowLaw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.

 

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobRelroA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmKeepKitSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitOkA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitLibA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.

Section Mid.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Context `{!FreeShadowLaw AI}.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI).

  Definition midA (L : alayout) (RNG0 RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (ps0 ps : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock)
      (NL : list ablk3) (m mk : mem) (sp lo pv : Z) : Prop :=
    AHEAPa L RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m ps) (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (NL ++ LB ++ LBL) ++ FK) mk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so ps = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so ps0
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG0 RNG /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk lo (sp - 176)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk sp 8192 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_configuration_table 160
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_z_errmsg + 48) 8 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk pv 112
    /\ (forall a, 0 <= a < 2^64 -> aclient (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK) sp a -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.d2wX pv a ->
          mk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)).

  Lemma aclient_superA : forall (NL OB : list ablk3) (FK : list ablock) SP SP' a, SP' <= SP ->
    aclient (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock OB ++ FK) SP a -> aclient (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (NL ++ OB) ++ FK) SP' a.
  Proof.
    intros NL OB FK SP SP' a LE [X|[X|[X|X]]].
    - left. lia.
    - right; left. exact X.
    - right; right; left. destruct X as (b & Hb & R). exists b. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitOkA2.in_oldA NL OB FK b Hb)| exact R].
    - right; right; right. destruct X as (a' & Ha' & E). exists a'. split; [| exact E].
      destruct Ha' as [Y|[Y|(cls & A & n & Hin & R)]]; [left; exact Y| right; left; exact Y|].
      right; right. exists cls, A, n. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitOkA2.in_oldA NL OB FK _ Hin)| exact R].
  Qed.

   
  Lemma hk_shz_clientA : forall LH SP (m m' : mem) P len,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI LH SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P len ->
    0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2^47 ->
    (forall a, P <= a < P + len -> aclient LH SP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' P len.
  Proof.
    intros LH SP m m' P len HPR SZ P0 P8 L0 PH CL.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [exact P0| exact P8| exact L0| exact SZ|]. intros a Ha.
    assert (SR : SHB <= shadow_of a < SHB + 2^44)
      by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    refine (proj1 (HPR (shadow_of a) ltac:(unfold SHB in SR; lia) (CL a Ha) _)).
    assert (FIpos : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_n + 4 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by (vm_compute; congruence). assert (AEpos : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_BLOCK + 24 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by (vm_compute; congruence). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_BLOCK, SHB in *. lia.
  Qed.

   
  Lemma relro_shzA : forall L RNG st LH (m : mem), AHEAPa L RNG st LH m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_configuration_table 160 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_z_errmsg + 48) 8.
  Proof.
    intros L RNG st LH m HA.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI L RNG st LH m HA) as AC.
    split; [exact (GlobRelroA.cfg_shz_artA m AC)|].
    apply (ShadowKitA.shz0_sub psegsAUS m AddrAUS.d_z_errmsg 80); [lia| lia| lia| lia| lia|].
    exact (GlobRelroA.zerrmsg_shz_artA m AC).
  Qed.

  Lemma inv_hookA : forall L RNG0 RNG RNG' ps0 ps ps' LB LBL FK (NL NLg : list ablk3) (m mk mk' : mem) sp lo pv
      (bz : ablk3),
    midA L RNG0 RNG ps0 ps LB LBL FK NL m mk sp lo pv ->
    AHEAPa L RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m ps') (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock NLg ++ map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (NL ++ LB ++ LBL) ++ FK) mk' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so ps' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so ps -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mk' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk' lo (sp - 176) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (NL ++ LB ++ LBL) ++ FK) (sp - 176) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA mk mk' ->
    In bz LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bz -> pv mod 8 = 0 ->
    0 <= pv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + 8192 <= sp -> sp <= 2^47 -> sp mod 16 = 0 ->
    midA L RNG0 RNG' ps0 ps' LB LBL FK (NLg ++ NL) m mk' sp lo pv.
  Proof.
    intros L RNG0 RNG RNG' ps0 ps ps' LB LBL FK NL NLg m mk mk' sp lo pv bz
      (HA & SO & LE & MI & RT & ST & SZ & _ & _ & SHZ & KEEP) HA' SO' LE' MI' RT' ST' HPR IZ Z1 Z2 PV8
      PV0 LOA LOS SP47 SP16.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (relro_shzA _ _ _ _ _ HA') as [CFG' SHE'].
    unfold midA.
    split.
    { replace (map to_ablock ((NLg ++ NL) ++ LB ++ LBL) ++ FK)
        with (map to_ablock NLg ++ map to_ablock (NL ++ LB ++ LBL) ++ FK)
        by (rewrite !map_app, <- !app_assoc; reflexivity).
      exact HA'. }
    split; [rewrite SO'; exact SO|].
    split; [exact (ITreeAU2.fp_le_trans _ _ _ LE LE')|].
    split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
    split.
    { unfold stk_shz0 in *.
      apply (hk_shz_clientA _ _ mk mk' (sp - 8192) 8192 HPR SZ); [lia| clear - SP16; Z.div_mod_to_equations; lia| lia
                                                                | lia|].
      intros a Ha. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitOkA2.shadow_client2A AI). lia. }
    split; [exact CFG'|]. split; [exact SHE'|].
    split.
    { destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2.
      assert (IN : In (to_ablock (pz, Az, nz)) (map to_ablock (NL ++ LB ++ LBL) ++ FK)).
      { apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; left. exact IZ. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| exact PV8| lia| exact SHZ|]. intros a Ha.
      exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pz Az nz a HA IN HA'
                      (in_or_app _ _ _ (or_intror IN)) ltac:(lia))). }
    intros a Ha HC NX. destruct (KEEP a Ha HC NX) as [E W].
    destruct (HPR a Ha (aclient_superA NL (LB ++ LBL) FK sp (sp - 176) a ltac:(lia) HC)
                (fun X => NX (or_intror X))) as [E' W'].
    split; [rewrite E', E; reflexivity| intros X; apply W', W, X].
  Qed.

  Lemma inv_munchA : forall L RNG0 RNG ps0 ps LB LBL FK (NL : list ablk3) (m mk mk' : mem) sp lo pv (bz : ablk3) W,
    midA L RNG0 RNG ps0 ps LB LBL FK NL m mk sp lo pv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W mk mk' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk mk' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mk' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mk' lo (sp - 176) ->
    Forall (fun iv => (exists p A k, In (p, A, k) NL /\ A <= fst iv /\ snd iv <= A + k)
                      \/ (pv <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= sp)) W ->
    In bz LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bz -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng pv 112 -> 0 <= pv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= lo -> lo + 8192 <= sp -> sp <= 2^47 ->
    midA L RNG0 RNG ps0 ps LB LBL FK NL m mk' sp lo pv.
  Proof.
    intros L RNG0 RNG ps0 ps LB LBL FK NL m mk mk' sp lo pv bz W
      (HA & SO & LE & MI & RT & ST & SZ & CFG & SHE & SHZ & KEEP) MU WM MI' RT' ST' FW IZ Z1 Z2 PVR PV0 LOA LOH LOS SP47.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (INB : forall b, In b (NL ++ LB ++ LBL) -> In (to_ablock b) (map to_ablock (NL ++ LB ++ LBL) ++ FK))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
     
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside W x).
    { intros x Hx. clear - FW HA INB PVR LOH Hx. induction FW as [|[l h] W' Hiv FW' IH]; cbn [outside]; [exact I|].
      split; [| exact IH]. cbn [fst snd] in Hiv. intros R.
      destruct Hiv as [(p & A & k & IN & B1 & B2)|[(B1 & B2)|(B1 & B2)]].
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitOkA2.blk_bandA AI _ _ _ _ _ (p, A, k) x HA (INB _ (in_or_app _ _ _ (or_introl IN))) Hx).
        unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in PVR, Hx. lia.
      - lia. }
    unfold midA.
    split.
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ mk mk' _ HA MU WM _).
      eapply Forall_impl; [| exact FW]. intros [l h] Hiv. cbn [fst snd] in Hiv |- *.
      destruct Hiv as [(p & A & k & IN & B1 & B2)|[(B1 & B2)|(B1 & B2)]].
      - right; left. exists (to_ablock (p, A, k)). split; [exact (INB _ (in_or_app _ _ _ (or_introl IN)))| cbn; lia].
      - right; left. exists (to_ablock bz).
        split; [apply INB; apply in_or_app; right; apply in_or_app; left; exact IZ|].
        destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2. cbn. lia.
      - left; left. lia. }
    split; [exact SO|]. split; [exact LE|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
    split; [unfold stk_shz0 in *;
            exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ mk mk' (sp - 8192) 8192 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZ MU)|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ mk mk' AddrAUS.d_configuration_table 160 ltac:(lia) ltac:(lia)
                     ltac:(lia) BAND CFG MU)|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ mk mk' (AddrAUS.d_z_errmsg + 48) 8 ltac:(lia) ltac:(lia)
                     ltac:(lia) BAND SHE MU)|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ mk mk' pv 112 ltac:(lia) ltac:(unfold amem_rng, SHB in PVR; lia)
                     ltac:(lia) BAND SHZ MU)|].
    intros a Ha HC NX. destruct (KEEP a Ha HC NX) as [E Wv].
    assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
    split; [| intros X; apply WM, Wv, X].
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitOkA2.munch_keep_newA AI L RNG (psa_m ps) NL (LB ++ LBL) FK mk mk mk' W sp pv a HA ltac:(lia) MU
               ltac:(eapply Forall_impl; [| exact FW]; intros [l h] Hiv; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitOkA2.kiv; cbn [fst snd] in *;
                     destruct Hiv as [Y|[Y|(B1 & B2)]]; [left; exact Y| right; left; exact Y| right; right; lia])
               Ha HC NP).
    exact E.
  Qed.

   
  Lemma inv_startA : forall L RNG ps LB LBL FK (m m1 : mem) sp lo pv (bz : ablk3) W,
    AHEAPa L RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m ps) (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK) m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 lo (sp - 176) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp 8192 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 pv 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m1 ->
    Forall (fun iv => (pv <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= sp)) W ->
    In bz LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bz -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng pv 112 -> 0 <= pv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= lo -> lo + 8192 <= sp -> sp <= 2^47 ->
    midA L RNG RNG ps ps LB LBL FK [] m m1 sp lo pv.
  Proof.
    intros L RNG ps LB LBL FK m m1 sp lo pv bz W HA MI1 RT1 ST1 SZ SHZ1 MU WM FW IZ Z1 Z2 PVR PV0 LOA LOH LOS SP47.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside W x).
    { intros x Hx. clear - FW PVR LOH Hx. induction FW as [|[l h] W' Hiv FW' IH]; cbn [outside]; [exact I|].
      split; [| exact IH]. cbn [fst snd] in Hiv. intros R.
      destruct Hiv as [(B1 & B2)|(B1 & B2)]; [unfold amem_rng, SHB, HIGHMEM_LO in PVR, Hx; lia| lia]. }
    assert (HA1 : AHEAPa L RNG (psa_m ps) (map to_ablock (LB ++ LBL) ++ FK) m1).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 _ HA MU WM _).
      eapply Forall_impl; [| exact FW]. intros [l h] Hiv. cbn [fst snd] in Hiv |- *.
      destruct Hiv as [(B1 & B2)|(B1 & B2)].
      - right; left. exists (to_ablock bz).
        split; [apply in_or_app; left; apply in_map; apply in_or_app; left; exact IZ|].
        destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2. cbn. lia.
      - left; left. lia. }
    destruct (relro_shzA _ _ _ _ _ HA1) as [CFG1 SHE1].
    unfold midA. cbn [app].
    split; [exact HA1|].
    split; [reflexivity|]. split; [exact (ITreeAU2.fp_le_refl RNG)|]. split; [exact MI1|]. split; [exact RT1|].
    split; [exact ST1|].
    split; [unfold stk_shz0 in *;
            exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m1 (sp - 8192) 8192 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZ MU)|].
    split; [exact CFG1|]. split; [exact SHE1|].
    split; [exact SHZ1|].
    intros a Ha HC NX.
    assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
    split; [| intros X; apply WM, X].
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitOkA2.munch_keep_newA AI L RNG (psa_m ps) [] (LB ++ LBL) FK m m m1 W sp pv a HA ltac:(lia) MU
             ltac:(eapply Forall_impl; [| exact FW]; intros [l h] Hiv; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitOkA2.kiv; cbn [fst snd] in *;
                   destruct Hiv as [Y|(B1 & B2)]; [right; left; exact Y| right; right; lia])
             Ha HC NP).
  Qed.

   
  Lemma obody_munchA : forall L RNG st (l : list ablk3) (FK : list ablock) (m0 m m' : mem)
      (o : option (aptrA * Z * list byte)) sz n W,
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock l ++ FK) m0 ->
    (exists pre post, l = pre ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.onlA o sz ++ post
       /\ Forall (fun iv => (exists blk, In blk (pre ++ post) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk <= fst iv
                                         /\ snd iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size blk)
                            \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= fst iv) W) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.obodyA m o n -> 32 + Z.of_nat n <= sz ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.obodyA m' o n.
  Proof.
    intros L RNG st l FK m0 m m' [[[p A] b]|] sz n W HA (pre & post & El & FW) OB SZ MU WM; [| exact I].
    destruct OB as [RW LN]. split; [| exact LN].
    subst l. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.onlA] in HA.
    assert (INX : In (to_ablock (p, A, sz)) (map to_ablock (pre ++ [(p, A, sz)] ++ post) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    apply NoDup_app_remove_r in ND. rewrite map_app in ND. cbn [map app] in ND.
    apply NoDup_remove_2 in ND.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INX)
      as (XB0 & _ & XBT).
    cbn in XB0, XBT.
    eapply rw_cells_transport; [exact RW| exact MU| exact WM|].
    clear MU WM RW. induction FW as [|[l h] W' Hiv FW' IH]; cbn [disjoint_from]; [exact I|]. split; [| exact IH].
    cbn [fst snd] in Hiv. cbn [cells_size csize]. rewrite Nat.add_0_r.
    destruct Hiv as [(blk & INB & B1 & B2)|B1]; [| lia].
    assert (INB' : In (to_ablock blk) (map to_ablock (pre ++ [(p, A, sz)] ++ post) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_app_or in INB as [INB|INB];
        [apply in_or_app; left; exact INB| apply in_or_app; right; right; exact INB]. }
    assert (NE : to_ablock (p, A, sz) <> to_ablock blk).
    { intros E. apply ND. rewrite E, <- map_app. apply in_map. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA INX INB' NE)
      as DJ.
    destruct blk as [[pk Ak] nk]. unfold ab3_addr, ab3_size in B1, B2. cbn in DJ, B1, B2. lia.
  Qed.
End Mid.
