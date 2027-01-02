(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA A_hsiteS ShadowKitA A_u32 ASpKitSA ASpPresSA BlkFactsKA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdDeflRepA ZdStmtA ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require Import deflatePending_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

Lemma img_hi_lowSA : AddrAS.img_hi <= 0x7fff7f800000.
Proof. intro X. vm_compute in X. discriminate X. Qed.

Lemma pay_arena_InSA : forall (b : ablk3) LA, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.pay_arenaA LA) -> In b LA.
Proof.
  intros b LA H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.pay_arenaA in H.
  rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H.
Qed.

Lemma bmapA_InSA : forall bl (LBL : list ablk3) b blk,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' x] bl IH]; intros LBL b blk E; [discriminate E|].
  destruct LBL as [|blk0 LBL]; [discriminate E|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA] in E.
  destruct (N.eqb b' b); [injection E as <-; left; reflexivity| right; exact (IH _ _ _ E)].
Qed.

Lemma blk_ivlsSA : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.



Definition cposA (loc : bool) (F : actxA) (FB sp P : Z) : Prop :=
  (loc = true /\ FB + SA_DS_LOC <= P /\ P + 4 <= FB + SA_DS_FKN) \/ (sp <= P /\ P + 4 <= ac_sp F).

 
Lemma stk_keepSA : forall W (m m' : mem) lo hi pp pb vp vb,
  stk psegsAS m lo hi -> munch W m m' -> wmono psegsAS m m' ->
  rw_cells psegsAS m' pp [C4 vp] -> rw_cells psegsAS m' pb [C4 vb] ->
  (forall a, lo <= a < hi -> ~ (pp <= a < pp + 4) -> ~ (pb <= a < pb + 4) -> outside W a) ->
  stk psegsAS m' lo hi.
Proof.
  intros W m m' lo hi pp pb vp vb (S0 & S1 & S2) MU WM CP CB OUT.
  pose proof (stk_of_rw_cells psegsAS m' pp [C4 vp] CP) as (_ & _ & KP).
  pose proof (stk_of_rw_cells psegsAS m' pb [C4 vb] CB) as (_ & _ & KB).
  change (Z.of_nat (cells_size [C4 vp])) with 4 in KP. change (Z.of_nat (cells_size [C4 vb])) with 4 in KB.
  split; [exact S0|]. split; [exact S1|]. intros a Ha.
  destruct (S2 a Ha) as (WV & b & Hb). split; [apply WM; exact WV|].
  assert (DEC : (pp <= a < pp + 4) \/ (pb <= a < pb + 4) \/ (~ (pp <= a < pp + 4) /\ ~ (pb <= a < pb + 4))) by lia.
  destruct DEC as [X|[X|(N1 & N2)]].
  - exact (proj2 (KP a X)).
  - exact (proj2 (KB a X)).
  - exists b. rewrite <- Hb. unfold Mem.mrd. rewrite (MU (Mem.wa a)); [reflexivity|].
    rewrite Mem.wa_unsigned by lia. exact (OUT a Ha N1 N2).
Qed.

 
Lemma warm_cellSA : forall loc F FB sp P, ac_lo F + 4096 <= sp -> cposA loc F FB sp P ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warm_bodyA loc F FB [] (P, P + 4).
Proof.
  intros loc F FB sp P LS [(LT & H1 & H2)|(H1 & H2)].
  - subst loc. cbv beta iota delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warm_bodyA].
    right. left. cbn [fst snd]. lia.
  - destruct loc; cbv beta iota delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warm_bodyA
                                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warm_baseA];
      [left|]; left; cbn [fst snd]; lia.
Qed.

Lemma warm_stkSA : forall loc F FB lo sp, ac_lo F + 4096 <= lo -> sp <= ac_sp F ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warm_bodyA loc F FB [] (lo, sp).
Proof.
  intros loc F FB lo sp H1 H2.
  destruct loc; cbv beta iota delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warm_bodyA
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warm_baseA];
    [left|]; left; cbn [fst snd]; lia.
Qed.

Section DPendSiteSAProof.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinvA : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).
  #[local] Abbreviation LBa := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.LBa.

  

  Hypothesis PEND : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA m L HA pv z ds.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA LIB hp.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  

  Lemma fb_factsSA : forall F RNG st LA LBL m FB,
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> actx_siteA F -> In (ds_fkblkA FB) (ac_fk F) -> FB <> ac_fr F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F) <= FB
    /\ FB + 1024 <= ATOP
    /\ AddrAS.img_hi <= FB
    /\ ((0 <= FB /\ FB + 1024 <= SHB) \/ (HIGHMEM_LO <= FB /\ FB + 1024 <= 2 ^ 47))
    /\ (V_A F + SA_V_SIZE <= FB \/ FB + 1024 <= V_A F)
    /\ (forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= FB \/ FB + 1024 <= ab3_addr b).
  Proof.
    intros F RNG st LA LBL m FB HP AOK INF NE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INC & VS) & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_fk F LA LBL _ INF) as INL.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & ZN).
    pose proof (ZN _ _ _ INL) as (Z1 & Z2 & Z3).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & LY1 & LY2).
    pose proof (FKA _ INF) as FK. unfold ds_fkblkA in FK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FK.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in Z2, FK.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (DV : V_A F + SA_V_SIZE <= FB \/ FB + 1024 <= V_A F).
    { assert (NEB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake cf) (ac_fr F)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf) <> ds_fkblkA FB)
        by (unfold ds_fkblkA; intros E; injection E; intros; apply NE; symmetry; assumption).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_fk F LA LBL _ INC) INL NEB) as [D|D];
        unfold ds_fkblkA in D;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in D;
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in D;
        unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia. }
    assert (DB : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= FB \/ FB + 1024 <= ab3_addr b).
    { intros b Hb.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_l _ _ _ _ Hb) INL
                  ltac:(unfold to_ablock, ds_fkblkA; discriminate)) as [D|D];
        unfold to_ablock, ds_fkblkA in D;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in D;
        unfold ab3_addr, ab3_size;
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in D; lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK, LY1.
    unfold SHB, HIGHMEM_LO.
    refine (conj Z1 (conj _ (conj _ (conj _ (conj DV DB))))); lia.
  Qed.

  

  Lemma cell_factsSA : forall F RNG st LA LBL m loc FB sp P,
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> actx_siteA F ->
    (loc = true -> In (ds_fkblkA FB) (ac_fk F) /\ FB mod 32 = 0 /\ FB <> ac_fr F) ->
    ac_lo F + 4096 <= sp -> cposA loc F FB sp P ->
    AddrAS.img_hi <= P /\ (P + 4 <= ac_lo F \/ sp <= P) /\ 0 <= P /\ P + 4 <= 2 ^ 47
    /\ (P + 4 <= SHB \/ HIGHMEM_LO <= P)
    /\ (P + 4 <= V_A F \/ V_A F + SA_V_SIZE <= P)
    /\ (forall b, In b (ac_lb F ++ LA ++ LBL) -> P + 4 <= ab3_addr b \/ ab3_addr b + ab3_size b <= P).
  Proof.
    intros F RNG st LA LBL m loc FB sp P HP AOK FBK LS CPOS.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INC & VS) & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof img_hi_lowSA as IMGT.
    unfold ARM_STACK_A in *.
    destruct CPOS as [(LT & L1 & L2)|(S1 & S2)].
    - destruct (FBK LT) as (FBI & FB32 & FBN).
      destruct (fb_factsSA F RNG st LA LBL m FB HP AOK FBI FBN) as (FZ1 & FT & IMGF & AM & DV & DB).
      unfold SA_DS_LOC, SA_DS_FKN in L1, L2.
      split; [lia|]. split; [left; lia|].
      split; [unfold SHB, HIGHMEM_LO in AM; lia|]. split; [unfold SHB, HIGHMEM_LO in AM; lia|].
      split; [unfold SHB, HIGHMEM_LO in *; lia|]. split; [lia|].
      intros b Hb. destruct (DB b Hb); lia.
    - pose proof (FKA _ INC) as FV.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FV.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in FV.
      split; [lia|]. split; [right; exact S1|]. split; [lia|]. split; [lia|].
      split; [right; unfold HIGHMEM_LO; lia|].
      split; [right; unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia|].
      intros b Hb. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP Hb) as (_ & _ & B3).
      right. lia.
  Qed.

   
  Lemma callpreSA : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ds hn pv lo sp (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo LIB hp AI F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m d (pws c) LA LBL HA ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F + 4096 = lo -> sp <= ac_sp F - 32 -> sp mod 16 = 0 -> ac_sp F - 131072 + 16384 <= sp ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA (d_blocks d) LBL) HA pv z ds
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.zd_preA m lo (wz sp) ra fc 16
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.stk_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds lo (wz sp)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.zd_fpA RNG m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds (wz sp) 16.
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ds hn pv lo sp ra fc AOK FP MO LX SLT NTH PWS LO1 SPT SP16 SPD RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & _).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof img_hi_lowSA as IMGT.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.slot_repA in SR.
    cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.kind_ofA] in SR.
    destruct SR as (_ & _ & ILA & SRD).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InSA; exact Hbi).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.def_blksA ds) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right. exact (bmapA_InSA _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegsAS m P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m P n
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ m pb Ab kb P n HP
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact (proj1 (SREP_DA _ _ _ _ _ _) SRD)|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.zd_preA. rewrite MState.unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)) as [X _].
        exact (proj2 (stk_split psegsAS m (ac_lo F) lo sp X ltac:(lia))). }
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS]. }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.stk_apartA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.strm_ivlsA.
      rewrite MState.unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsSA. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X).
        lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.zd_fpA. rewrite MState.unsigned_lit by lia.
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmtF.IMG6A_RLO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmtF.IMG6A_RLEN; exact FIMG|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmtF.IMGSH6A_RLO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmtF.IMGSH6A_RLEN; exact FIMGS|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split.
    - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
    - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3).
  Qed.

   
  Lemma pres_dpdSA : forall RNG st F LA LBL m m' loc FB pp pb lo sp (X : Z -> Prop),
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> actx_siteA F ->
    (loc = true -> In (ds_fkblkA FB) (ac_fk F) /\ FB mod 32 = 0 /\ FB <> ac_fr F) ->
    cposA loc F FB sp pp -> cposA loc F FB sp pb ->
    ac_lo F + 4096 <= lo -> lo <= sp -> sp <= ac_sp F ->
    (forall a, pp <= a < pp + 4 -> X a) -> (forall a, pb <= a < pb + 4 -> X a) ->
    munch ([(pp, pp + 4); (pb, pb + 4)] ++ [(lo, sp)]) m m' -> wmono psegsAS m m' -> presFA AI F X m m'.
  Proof.
    intros RNG st F LA LBL m m' loc FB pp pb lo sp X HP AOK FBK CPP CPB LO LS SP XD1 XD2 MU WM a Ha HC.
    split; [| intros Y; apply WM; exact Y].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (cell_factsSA F RNG st LA LBL m loc FB sp pp HP AOK FBK ltac:(lia) CPP)
      as (PI1 & PL1 & P01 & PH1 & PA1 & PV1 & PB1).
    destruct (cell_factsSA F RNG st LA LBL m loc FB sp pb HP AOK FBK ltac:(lia) CPB)
      as (PI2 & PL2 & P02 & PH2 & PA2 & PV2 & PB2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & LY1 & LY2).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in LY1.
    apply MU. rewrite Mem.wa_unsigned by lia.
    unfold ARM_STACK_A in *.
    cbn [outside app]. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NX)|[[(iv & Hiv & Hr) _]|(a' & Ha' & NX & ->)]]]].
    - refine (conj (fun D => H2 (XD1 a D)) (conj (fun D => H2 (XD2 a D)) (conj _ I))); lia.
    - assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (PB1 b HbA) as D1. pose proof (PB2 b HbA) as D2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP HbA) as (_ & _ & D3).
      refine (conj _ (conj _ (conj _ I))); lia.
    - pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in FK.
      refine (conj (fun D => NX (XD1 a D)) (conj (fun D => NX (XD2 a D)) (conj _ I))); lia.
    - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI1.
      refine (conj _ (conj _ (conj _ I))); lia.
    - assert (A'0 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [H1|(b & Hb & Hr)]; [lia|].
        pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in FK.
        lia. }
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
      assert (DV : 0 <= a' / 8 < 2 ^ 44) by (clear - A'0; Z.div_mod_to_equations; lia).
      unfold SHB, HIGHMEM_LO in *.
      refine (conj _ (conj _ (conj _ I))); lia.
  Qed.

   
  Theorem deflatePending_coreSA : forall (F : actxA) (loc : bool) (FB : Z) (RNG : footprint) (sp pp pb : Z) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv : Z) (jp jb : word)
      (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAc LIB hp AI F RNG d s m c ->
    sp <= ac_sp F - 32 -> sp mod 16 = 0 -> ac_sp F - ARM_STACK_A + DPD_DEPTH_SA <= sp ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
    (loc = true -> In (ds_fkblkA FB) (ac_fk F) /\ FB mod 32 = 0 /\ FB <> ac_fr F) ->
    cposA loc F FB sp pp -> cposA loc F FB sp pb ->
    rw_cells psegsAS m pp [C4 jp] -> rw_cells psegsAS m pb [C4 jb] -> pp mod 4 = 0 -> pb mod 4 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.slice_okA RNG m pp 4 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.slice_okA RNG m pb 4 ->
    (pp + 4 <= pb \/ pb + 4 <= pp) ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    evtF psegsAS RNG
      (dpd_postSA LIB hp AI F RNG sp pp pb d s m c ds jp jb FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz pp) (wz pb)
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz A_DEFLATEPENDING) fc None m (seg_rom psegsAS)).
  Proof.
    intros F loc FB RNG sp pp pb d s m c slot z ds hnv jp jb x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MC SPT SP16 SPD SLT NTH FBK CPP CPB CP CB P4 Q4 SLP SLB APT RA FC.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LIB hp AI F RNG d s m c) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZ & ASTR).
    fold (LBa F LA LBL) in HP.
    destruct LRp as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof img_hi_lowSA as IMGT.
    unfold ARM_STACK_A, DPD_DEPTH_SA in *.
    set (pv := nthN slot (pws c) 0).
    set (lo := ac_lo F + 4096).
    destruct (callpreSA F RNG d s m c LA LBL errv HA slot z ds hnv pv lo sp x1 fc AOK FP MO LX SLT NTH eq_refl eq_refl
                SPT SP16 SPD RA FC) as (SR & ZP & SA & ZF).
    destruct (cell_factsSA F RNG (psa_m s) LA LBL m loc FB sp pp HP AOK FBK ltac:(lia) CPP)
      as (PI1 & PL1 & P01 & PH1 & PA1 & PV1 & PB1).
    destruct (cell_factsSA F RNG (psa_m s) LA LBL m loc FB sp pb HP AOK FBK ltac:(lia) CPB)
      as (PI2 & PL2 & P02 & PH2 & PA2 & PV2 & PB2).
    assert (DJ : forall A n, 0 <= n -> A + n <= ATOP -> (A + n <= pp \/ pp + 4 <= A) -> (A + n <= pb \/ pb + 4 <= A) ->
                 disjoint_from ([(pp, pp + 4); (pb, pb + 4)] ++ [(lo, sp)]) A n).
    { intros A n N0 H1 H2 H3. cbn [disjoint_from app]. unfold lo. refine (conj _ (conj _ (conj _ I))); lia. }
    assert (IMG : forall A n, 0 <= n -> A + n <= AddrAS.img_hi ->
                  disjoint_from ([(pp, pp + 4); (pb, pb + 4)] ++ [(lo, sp)]) A n)
      by (intros A n N0 H; apply DJ; [exact N0| lia| lia| lia]).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (PEND RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA (d_blocks d) LBL) HA m FR fc)
        with (lo := lo) (pv := pv) (z := z) (ds := ds) (pendc := pp) (bitsc := pb) (jp := jp) (jb := jb).
      1: exact SR. 1: exact ZP. 1: exact SA. 1: exact ZF. 1: exact CP. 1: exact CB. 1: exact P4. 1: exact Q4.
      1: exact PI1. 1: exact PI2.
      1: { rewrite MState.unsigned_lit by lia. destruct PL1 as [X|X]; [left; unfold lo; lia| right; exact X]. }
      1: { rewrite MState.unsigned_lit by lia. destruct PL2 as [X|X]; [left; unfold lo; lia| right; exact X]. }
      1: exact APT.
      1: { pose proof LX as (_ & (_ & SLOTS) & _).
           assert (HI : (N.to_nat slot < 16)%nat) by lia.
           pose proof (SLOTS (N.to_nat slot) HI) as SRL. rewrite <- !nthN_nth, NTH in SRL. fold pv in SRL.
           unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.slot_repA in SRL.
           cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.kind_ofA] in SRL.
           destruct SRL as (_ & _ & (bi & Hbi & Epv & Hni) & _).
           assert (HbiA : In bi (ac_lb F ++ LA ++ LBL))
             by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InSA; exact Hbi).
           intros a Ha. split.
           - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.fp_strmA. intros Pa.
             pose proof (PB1 bi HbiA) as D1. pose proof (PB2 bi HbiA) as D2.
             unfold ab3_addr, ab3_size in *. clear - Pa Ha D1 D2 Epv Hni. lia.
           - intros (b & blk & Hb & E & Pa).
             pose proof (bmapA_InSA _ _ _ _ E) as INL.
             assert (HbA2 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INL).
             pose proof (PB1 blk HbA2) as D1. pose proof (PB2 blk HbA2) as D2. clear - Pa Ha D1 D2. lia. }
      1: exact SLP. 1: exact SLB. }
    intros ms'. unfold dpd_postSA.
    destruct (deflatePending14_m ds) as [[rcv pending] bits] eqn:EPD.
    intros POST. cbv beta iota in POST |- *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.zd_retA in POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FC' & RCV
                      & MU & WM & MI' & RT' & ST' & SZ' & SR' & PND & BTS & CP' & CB').
    assert (USP : bv_unsigned (wz sp) = sp) by (apply MState.unsigned_lit; lia).
    rewrite USP in MU, ST', SZ'.
     
    assert (STK' : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsAS m (ac_lo F) lo (ac_sp F) STK0 ltac:(unfold lo; lia)) as [SB SU].
      destruct (stk_split psegsAS m lo sp (ac_sp F) SU ltac:(unfold lo; lia)) as [_ SU2].
      apply (stk_merge psegsAS m' (ac_lo F) lo (ac_sp F)); [| | unfold lo; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stk_munchA; [exact SB| exact MU| exact WM|].
        cbn [disjoint_from app]. unfold lo in *. refine (conj _ (conj _ (conj _ I))); lia.
      - apply (stk_merge psegsAS m' lo sp (ac_sp F)); [exact ST'| | unfold lo; lia].
        eapply (stk_keepSA _ m m' sp (ac_sp F) pp pb); [exact SU2| exact MU| exact WM| exact CP'| exact CB'|].
        intros x Hx N1 N2. cbn [outside app]. refine (conj N1 (conj N2 (conj _ I))). lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO| exact MU| |];
        apply IMG; [lia| intro X; vm_compute in X; discriminate X| lia| intro X; vm_compute in X; discriminate X]. }
    assert (SZS' : stk_shz0 psegsAS m' (ac_sp F) 131072).
    { unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u32.shz0_munch psegsAS _ m m'); [| | | | exact SZS| exact MU].
      - lia.
      - lia.
      - lia.
      - intros x Hx. cbn [outside app]. unfold lo. unfold SHB, HIGHMEM_LO in *.
        refine (conj _ (conj _ (conj _ I))); lia. }
    assert (BLKD : forall b, In b LA -> disjoint_from ([(pp, pp + 4); (pb, pb + 4)] ++ [(lo, sp)]) (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP HbA) as (_ & B1 & B3).
      pose proof (PB1 b HbA) as D1. pose proof (PB2 b HbA) as D2.
      apply DJ; lia. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD _ m m' d d LA SCR eq_refl MU);
        [apply IMG; [lia| intro X; vm_compute in X; discriminate X] .. | exact BLKD]. }
    assert (V' : VAT psegsAS m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      destruct VLOC as (cf & INF & FS). pose proof (FKA _ INF) as FBK0. cbn in FBK0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in FBK0.
      apply DJ; unfold V_A, SA_V_OFF, SA_V_SIZE, VSIZE in *; lia. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d))).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYS| exact MU|].
      apply IMG; [intro X; vm_compute in X; discriminate X| lia]. }
    assert (SBUF' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|].
      apply IMG; [intro X; vm_compute in X; discriminate X| lia]. }
    assert (MC' : MemInvAc LIB hp AI F RNG d s m' c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.minvc_close_armGA LIB hp AI
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_frameA _ _ LAWS)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_vmA _ _ LAWS) GS_FRAME ACI_FILE ACI_BUF
                loc F FB RNG d d s s m m' _ [] c c LA LBL errv);
        [exact MO| exact AOK| exact FBK| exact MU| exact WM| | | exact MI'| exact STK'| exact SO'
        | reflexivity| exact SZS'| exact SCR'| exact V'| exact REL| exact WF| reflexivity .. | exact SYS'| exact SBUF'| exact GZ].
      - cbn [app]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warmGA.
        constructor; [exact (warm_cellSA loc F FB sp pp ltac:(lia) CPP)|].
        constructor; [exact (warm_cellSA loc F FB sp pb ltac:(lia) CPB)|].
        constructor; [exact (warm_stkSA loc F FB lo sp ltac:(unfold lo; lia) ltac:(lia))| constructor].
      - intros iv []. }
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, fc', m'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact RCV|]. split; [exact PND|]. split; [exact BTS|].
    split; [exact MC'|]. split; [exact CP'|]. split; [exact CB'|].
    split.
    { exact (pres_dpdSA RNG (psa_m s) F LA LBL m m' loc FB pp pb lo sp
               (fun a => pp <= a < pp + 4 \/ pb <= a < pb + 4)
               HP AOK FBK CPP CPB ltac:(unfold lo; lia) ltac:(unfold lo; lia) ltac:(lia)
               (fun a Ha => or_introl Ha) (fun a Ha => or_intror Ha) MU WM). }
    split; [exact WM|].
    intros a Ha NC. apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside app].
    refine (conj (fun X => NC (or_introl X)) (conj (fun X => NC (or_intror X)) (conj _ I))). lia.
  Qed.

  

  Lemma cell_sliceA4 : forall RNG (m : mem) (p : Z), p mod 4 = 0 ->
    shz psegsAS m p 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m p 4 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG p 4 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG p 4 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.slice_okA RNG m p 4.
  Proof.
    intros RNG m p P4 SZ AW RR WS.
    destruct SZ as (r & RL & RB).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
    assert (SP : shadow_of P = shadow_of p)
      by (rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div; clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia).
    assert (N1 : nshz P n = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia).
      rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
    assert (N2 : nshz p 4 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E8 : (p + 4 - 1) / 8 = p / 8) by (clear - P4; Z.div_mod_to_equations; lia).
      rewrite E8. replace (p / 8 - p / 8 + 1) with 1 by lia. reflexivity. }
    split; [| split; [| split]].
    - exists r. split.
      + unfold shz_last_ok in RL |- *. destruct RL as [R0|(R1 & R2)]; [left; exact R0|].
        right. split; [exact R1|]. clear - H1 H2 H3 P4 R2. Z.div_mod_to_equations. lia.
      + unfold shz_bytes in RB |- *. rewrite N1, SP. rewrite N2 in RB. exact RB.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win in AW |- *.
      destruct AW as (AM & NB & RLO & RHI & L1 & L2 & L3 & L4 & SW).
      split; [clear - AM H1 H2 H3; unfold amem_rng, SHB, HIGHMEM_LO in *; lia|].
      split; [clear - NB H1 H2 H3; lia|].
      exists RLO, RHI. split; [exact L1|]. split; [exact L2|]. split; [clear - L3 H1; lia|].
      split; [clear - L4 H2; lia| exact SW].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RR| |]; clear - H1 H2 H3; lia.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng in WS |- *.
      assert (E1 : 64 * (P / 64) = 64 * (p / 64)) by (clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia).
      assert (E2 : 64 * ((P + n + 63) / 64) = 64 * ((p + 4 + 63) / 64))
        by (clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia).
      rewrite E1, E2. exact WS.
  Qed.

   
  Theorem deflatePending_siteSA_proof : deflatePending_siteSA_stmt LIB hp AI.
  Proof.
    intros F RNG sp pp pb d s m c slot z ds hnv jp jb x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MC SPT SP16 SPD SLT NTH CP CB LOC APT RA FC.
    destruct CP as (CPp & P4 & SZp & AWp & RRp & WSp & _).
    destruct CB as (CPb & Q4 & SZb & AWb & RRb & WSb & _).
    pose proof (cell_sliceA4 RNG m pp P4 SZp AWp RRp WSp) as SLP.
    pose proof (cell_sliceA4 RNG m pb Q4 SZb AWb RRb WSb) as SLB.
    destruct LOC as [(FB & INF & F32 & FNE & Wp & Wb)|(S1 & S2 & S3 & S4)].
    - assert (CPP : cposA true F FB sp pp)
        by (destruct Wp as [W|W]; [left; split; [reflexivity| exact W]| right; exact W]).
      assert (CPB : cposA true F FB sp pb)
        by (destruct Wb as [W|W]; [left; split; [reflexivity| exact W]| right; exact W]).
      exact (deflatePending_coreSA F true FB RNG sp pp pb d s m c slot z ds hnv jp jb
               x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
               AOK FP MC SPT SP16 SPD SLT NTH (fun _ => conj INF (conj F32 FNE)) CPP CPB CPp CPb P4 Q4 SLP SLB APT RA FC).
    - assert (CPP : cposA false F 0 sp pp) by (right; split; assumption).
      assert (CPB : cposA false F 0 sp pb) by (right; split; assumption).
      exact (deflatePending_coreSA F false 0 RNG sp pp pb d s m c slot z ds hnv jp jb
               x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
               AOK FP MC SPT SP16 SPD SLT NTH (fun H => ltac:(discriminate H)) CPP CPB CPp CPb P4 Q4 SLP SLB APT RA FC).
  Qed.
End DPendSiteSAProof.
