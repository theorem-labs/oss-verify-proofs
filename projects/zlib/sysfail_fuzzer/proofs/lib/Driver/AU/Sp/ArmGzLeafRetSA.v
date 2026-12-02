(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzqLeaf.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzHandleSAU GzStateAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LblNoDupA GzSlotLeafSA ArmGzLeafRetStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rngF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation gz_mode := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode.
#[local] Abbreviation gz_past := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_past.
#[local] Abbreviation gz_pos := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_pos.
#[local] Abbreviation gz_skip := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_skip.
#[local] Abbreviation gz_err := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_err.
#[local] Abbreviation gzeof_cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzeof_cells.
#[local] Abbreviation gztell_cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gztell_cells.
#[local] Abbreviation gzerror_cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_cells.
#[local] Abbreviation gz_blkA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzHandleSAU.gz_blkA.
#[local] Abbreviation gz_fpA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzHandleSAU.gz_fpA.
#[local] Abbreviation gzrepAx := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gzrepA.
#[local] Abbreviation gz_in_heapAx := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gz_in_heapA.
#[local] Abbreviation bmapAx := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA.
#[local] Abbreviation AHEAPx := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP.
#[local] Abbreviation GDEPTH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetStmtSA.GZLEAF_DEPTH_A.

Tactic Notation "dbgG" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
Lemma stk_subGL : forall m lo hi hi', stk psegsAUS m lo hi -> lo <= hi' <= hi -> stk psegsAUS m lo hi'.
Proof. intros m lo hi hi' (S0 & S1 & S2) H. split; [exact S0|]. split; [lia|]. intros a Ha. apply S2. lia. Qed.

Section ArmGzLeafRetSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.

   
  Lemma gz_blk_topGL : forall Lay RNG st LB m (L : N -> option ablk3) (g : gzst) (LBL : list ablk3) (p : Z),
    AHEAPx AI Lay RNG st LB m ->
    (forall k, In k LBL -> In (to_ablock k) LB) ->
    gzrepAx gz_defrep gz_infrep m L p g -> gz_in_heapAx L g LBL -> p + 248 <= ATOP.
  Proof using Type.
    intros Lay RNG st LB m L g LBL p HP SUB HR IH.
    assert (SELF : exists k, L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_self g) = Some k
                             /\ ab3_addr k = p /\ 248 <= ab3_size k).
    { first [ (destruct HR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                               & Hs & _); exact Hs)
            | dbgG "GL_SELF"; fail 1 ]. }
    destruct SELF as (k & Hk & HA & Hn).
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_in_heapA_blk L g LBL
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_self g) k IH (or_introl eq_refl) Hk) as KIN
          | dbgG "GL_KIN"; fail 1 ].
    pose proof (SUB k KIN) as INH.
    destruct k as [[pk Ak] nk].
    unfold ab3_addr, ab3_size in HA, Hn. cbn in HA, Hn. subst Ak.
    unfold to_ablock in INH. cbn in INH.
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pk p nk HP INH)
              as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & ASH & _)
          | dbgG "GL_BLOCK"; fail 1 ].
    assert (KA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS <= ATOP).
    { pose proof ATOP_range as (R & _).
      first [ (assert (M0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS <= ATOP_MIN)
                 by (vm_compute; discriminate); lia)
            | dbgG "GL_KLS"; fail 1 ]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk in ABK.
    first [ (destruct ABK as [[_ H1]|[_ H1]]; lia) | dbgG "GL_TOP"; fail 1 ].
  Qed.

   
  Definition gz_leaf_callA (F : actxA) (RNG : footprint) (m : mem) (g : gzst) (pv : Z) : Prop :=
    mem_inv psegsAUS m /\ 0 <= ac_s1 F < 2^64
    /\ stk psegsAUS m (ac_lo F) (ac_s1 F) /\ ac_lo F + GDEPTH <= ac_s1 F /\ ATOP <= ac_lo F
    /\ rngF RNG (ac_lo F) (ac_s1 F - ac_lo F)
    /\ rngF RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ gzeof_cells psegsAUS m pv (gz_mode g) (gz_past g)
    /\ gztell_cells psegsAUS m pv (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g)
    /\ (exists msg : Z, gzerror_cells psegsAUS m pv (gz_mode g) (gz_err g) msg)
    /\ shbase_ok psegsAUS m /\ gz_blkA m pv /\ gz_fpA RNG pv
    /\ pv + 248 <= ac_s1 F - GDEPTH /\ GzStateS.gz_ranges g.

  

  Hypothesis LR_GZ : forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) (g : gzst),
    librep m d ps LA LBL -> (i < 16)%N ->
    List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) ->
    List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL) ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrep gz_infrep gz_rhinv
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA psegsAUS) m
      (bmapAx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) (nthN i ps 0) g
    /\ gz_in_heapAx (bmapAx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) g LBL.

  

  Lemma arm_gz_leaf_callSA : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (slot : N) (g : gzst) (pv : Z),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dinv d ->
    (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) -> nthN slot (pws c) 0 = pv -> 0 < pv ->
    gz_leaf_callA F RNG m g pv.
  Proof using LR_GZ.
    intros F FB RNG d s m c slot g pv AOK ESP FPA MC DI SL HPG EPV P0.
    pose proof MC as MC2.
    destruct MC2 as (LA & LBL & errv & V0 & REL0 & WF0 & CH0 & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                     & SPC & MI0 & STK & AUX & RTC & REST).
     
    pose proof AOK as (A32 & ALO & ARS & SPAB & AB47 & FR32 & INB & ATP & _).
    pose proof FPA as (FP1 & FP2 & FP3 & _).
    first [ change (stk psegsAUS m (ac_lo F) (ac_sp F)) in STK | dbgG "GL_STKCH"; fail 1 ].
     
    assert (N1 : ac_lo F + 4112 <= ac_s1 F /\ ac_s1 F + 32 <= ac_sp F).
    { first [ (unfold ARM_STACK_A, SAU_DS_FRAME in *; lia) | dbgG "GL_N1"; fail 1 ]. }
    assert (STK1 : stk psegsAUS m (ac_lo F) (ac_s1 F)).
    { first [ (eapply stk_subGL; [exact STK| lia]) | dbgG "GL_STK"; fail 1 ]. }
    assert (RSTK : rngF RNG (ac_lo F) (ac_s1 F - ac_lo F)).
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia])
            | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP1| lia])
            | dbgG "GL_RSTK"; match type of FP1 with ?T => idtac T end; fail 1 ]. }
    assert (S1R : 0 <= ac_s1 F < 2^64).
    { pose proof ATOP_range as (R & _).
      assert (M1 : 0 <= ATOP_MIN) by (vm_compute; discriminate).
      first [ lia | dbgG "GL_S1R"; fail 1 ]. }
     
    assert (ND1 : List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d))).
    { first [ exact (proj2 (di_ids d DI)) | exact (proj2 (di_ids DI)) | dbgG "GL_ND1"; fail 1 ]. }
    assert (ND2 : List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL)).
    { first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.lbl_ptr_nodupA _ LA LBL _
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP))
            | dbgG "GL_ND2"; fail 1 ]. }
    destruct (LR_GZ m d (pws c) LA LBL slot g LR SL ND1 ND2 HPG) as (HINV & IH).
    rewrite EPV in HINV.
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.gz_handle_invA_parts _ _ _ _ _ _ _ _ HINV)
              as (HR & _)
          | dbgG "GL_PARTS"; fail 1 ].
    assert (SUB : forall k, In k LBL ->
              In (to_ablock k) (map to_ablock (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) ++ ac_fk (arm_ctxA F FB))).
    { intros k IK. apply in_or_app. left. apply in_map. apply in_or_app. right. apply in_or_app. right. exact IK. }
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.gz_slot_leafA gz_defrep gz_infrep AI _ RNG _ _
                          m _ g LBL pv HP SUB RTC HR IH P0) as (GE & GT & GER & SHB & GB & GFP)
          | dbgG "GL_LEAF"; fail 1 ].
    first [ pose proof (gz_blk_topGL _ RNG _ _ m _ g LBL pv HP SUB HR IH) as PVA | dbgG "GL_PVA"; fail 1 ].
    unfold gz_leaf_callA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetStmtSA.GZLEAF_DEPTH_A.
    split; [exact MI0|].
    split; [exact S1R|].
    split; [exact STK1|].
    split; [first [ lia | dbgG "GL_LO16"; fail 1 ]|].
    split; [first [ lia | dbgG "GL_ATOP"; fail 1 ]|].
    split; [exact RSTK|].
    split; [first [ exact FP3 | exact FP2
                  | dbgG "GL_IMG"; match type of FP2 with ?T => idtac T end; match type of FP3 with ?T => idtac T end;
                    fail 1 ]|].
    split; [exact GE|].
    split; [exact GT|].
    split; [exact GER|].
    split; [exact SHB|].
    split; [exact GB|].
    split; [exact GFP|].
    split; [lia|].
    exact (proj2 (proj2 (GzSlotLeafSA.gzrepA_boundsA _ _ _ _ _ _ HR))).
  Qed.

  

  Hypothesis KEEPS : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (lo mid : list byte) (sv : list word) (k : Z),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    length sv = 13%nat -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
    0 <= k -> ac_lo F + 4096 <= ac_s1 F - k ->
    munch [(ac_s1 F - k, ac_s1 F)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    stk psegsAUS m' (ac_lo F) (ac_s1 F) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\ dframeA F FB lo mid sv m' /\ dfkA FB m'
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.

  Theorem arm_gz_leaf_retSA :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetStmtSA.arm_gz_leaf_ret_stmtSA librep hp AI.
  Proof using LR_GZ KEEPS.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetStmtSA.arm_gz_leaf_ret_stmtSA.
    intros F FB RNG d s m c lo mid sv slot g pv AOK ESP BK LSV FPA MC DF DK DI SL HPG EPV P0.
    split.
    { first [ exact (arm_gz_leaf_callSA F FB RNG d s m c slot g pv AOK ESP FPA MC DI SL HPG EPV P0)
            | dbgG "GL_CALLFIT"; fail 1 ]. }
    intros m' MU WM MI' STK'.
    assert (K0 : 0 <= GDEPTH)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetStmtSA.GZLEAF_DEPTH_A; lia).
    assert (KB : ac_lo F + 4096 <= ac_s1 F - GDEPTH).
    { pose proof AOK as (A32 & ALO & ARS & _).
      first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetStmtSA.GZLEAF_DEPTH_A, ARM_STACK_A,
                      SAU_DS_FRAME in *; lia)
            | dbgG "GL_KB"; fail 1 ]. }
    first [ exact (KEEPS F FB RNG d s m m' c lo mid sv GDEPTH AOK ESP BK LSV FPA MC DF DK K0 KB MU WM MI' STK')
          | dbgG "GL_KEEPS"; fail 1 ].
  Qed.
End ArmGzLeafRetSA.
