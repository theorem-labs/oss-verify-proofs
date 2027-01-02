(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_proof ItemFlagFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A45_walk.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmKit25SA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LawsGlueA GzEntA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hget0_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A49_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A49_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation u8DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA.
#[local] Abbreviation prstep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgH" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Lemma hg_next49 : forall d : DS, sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) = snd (u8DA d).
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA.
  first [ (destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT];
           [ replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia); destruct d; reflexivity
           | replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity ])
        | dbgH "HGNEXT49"; fail 1 ].
Qed.
Lemma hg_dh49 : forall (d : DS) p, d_h (sd_pc d p) = d_h d.
Proof. intros [] p; reflexivity. Qed.

Lemma pws_set_fl49 : forall (c : vmc) p, pws (set_pc c p) = pws c.
Proof. intros [] p; reflexivity. Qed.

Lemma mf_sdfl49 : forall (d : DS) p, d_pc d <= p <= d_fe d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 0 d (sd_pc d p).
Proof.
  intros d p B.
  first [ (destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity); try apply N.le_refl)
        | dbgH "MFSDPC49"; fail 1 ].
Qed.
Lemma mf_plus0_49 : forall k (d d1 d2 : DS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d d1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 0 d1 d2 -> 0 <= k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d d2.
Proof.
  intros k d d1 d2 M1 M2 K0. replace k with (k + 0) by lia.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA; [exact M1| exact M2| exact K0| lia].
Qed.

Section HG49cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis HGET0_49 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.hget0_siteSA.hget0_siteSA_stmt librep hp AI.
  Hypothesis LR_KINDS49 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LawsGlueA.LR_KINDS_lawA librep hp.

  Hypothesis KEEPH49 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (lo mid : list byte) (sv : list word),
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    FB mod 64 = 0 ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    munch [(V_A F + 16, V_A F + 24); (ac_s1 F - 16, ac_s1 F)] m m' ->
    wmono psegsAS m m' ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' ->
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.

  Hypothesis FALIGN : forall F FB RNG d s m c, MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> FB mod 64=0.
  Theorem lookup : SA_A45_proof.HG45_stmt RESV librep hp AI.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.HG45_stmt.
    intros F FB RNG d0 d s m sv zw t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 FR fc CTX S RM DHH FRM.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    destruct S as (c & FPA & MC & ((lo & mid & DF) & CELL) & DK & MI & GL).
    assert (FB64:FB mod 64=0) by (eapply FALIGN;exact MC).
    destruct RM as (AR & GZ & MF & DI & CAP).

    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ MF) as PRG
          | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA MF) as PRG
          | dbgH "HG_MFPROG"; fail 1 ].
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_pcA _ _ _ MF) as PC0
          | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_pcA MF) as PC0
          | dbgH "HG_MFPC"; fail 1 ].
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA _ _ _ MF) as FE0
          | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA MF) as FE0
          | dbgH "HG_MFFE"; fail 1 ].
    assert (LE : d_pc d <= d_fe d) by (first [ lia | dbgH "HG_LE"; fail 1 ]).
    assert (LP : 0 < zlength (d_prog d)) by (first [ rewrite PRG; exact (proj2 AR) | dbgH "HG_LP"; fail 1 ]).

    pose proof MC as (LA & LBL & errv & _ & _ & _ & _ & _ & _ & LR & _).
    assert (STKC : SA_DS_FRAME + 4112 <= ARM_STACK_A) by (first [ vm_compute; intro X; discriminate X | dbgH "HG_STKC"; fail 1 ]).
    pose proof (actx_site_pushA F FB AOK BK) as SITE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.mHG45, arm_regsSA.
      first [ eapply (HGET0_49 (arm_ctxA F FB) RNG d s m c K_GZ (ac_s1 F))
            | dbgH "HG_SITE_UNIFY"; fail 1 ].
      - first [ exact SITE | dbgH "HG_SITE_1"; fail 1 ].
      - first [ exact FPA | dbgH "HG_SITE_2"; fail 1 ].
      - first [ exact MC | dbgH "HG_SITE_3"; fail 1 ].
      - first [ exact LP | dbgH "HG_SITE_4"; fail 1 ].
      - first [ (do 4 right; left; reflexivity) | (cbn; tauto) | dbgH "HG_SITE_5"; fail 1 ].
      - first [ (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); lia) | lia
              | (unfold arm_ctxA, push_fkA; cbn [ac_sp]; lia) | dbgH "HG_SITE_6"; fail 1 ].
      - first [ (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); lia) | lia
              | (unfold arm_ctxA, push_fkA; cbn [ac_sp]; lia) | dbgH "HG_SITE_7"; fail 1 ]. }
    intros [w d'] s' RNG' ms' (FK & PO). cbv beta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.hget0_siteSA.hget0_postSA in PO.
    cbn [fst snd] in PO |- *.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & EMS & ES & ED & MC' & A0R & FOUND & MU & WM & PRW).
    subst s' d'.
    assert (RPC : ret_pc (wz SA45_RET_HGET) = wz SA45_RET_HGET).
    { first [ (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [discriminate| reflexivity]| vm_compute; reflexivity])
            | dbgH "HG_RPC"; fail 1 ]. }
    rewrite RPC in EMS.
    set (pc1 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    assert (PRS : prstep d (sd_pc d pc1)).
    { first [ (unfold pc1; rewrite hg_next49; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.u8D_prstep)
            | dbgH "HG_PRS"; fail 1 ]. }
    try change (V_A (arm_ctxA F FB)) with (V_A F) in MU.
    destruct (KEEPH49 F FB RNG d s m m' c lo mid sv AOK ESP BK FB64 MC LSV DF DK MU WM PRW) as (DF' & DK' & PR').

    assert (FPA' : fpA (arm_ctxA F FB) RNG').
    { first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minvc AI librep hp (arm_ctxA F FB) RNG RNG'
                       RNG' _ _ _ _ SITE MC' FK FPA)
            | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minvc librep hp (arm_ctxA F FB) RNG RNG'
                       RNG' _ _ _ _ SITE MC' FK FPA)
            | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minvc; [exact SITE| exact MC'| exact FK| exact FPA])
            | dbgH "HG_FPA"; fail 1 ]. }

    pose proof MC' as (LA' & LBL' & errv' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI0'
                       & _ & _ & _ & _ & _ & _ & GLOB' & _).
    assert (ROOM' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.room45 d0 0 (sd_pc d pc1)).
    { assert (PCB : d_pc d <= pc1 <= d_fe d).
      { first [ (unfold pc1; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia) | dbgH "HG_PCB"; fail 1 ]. }
      first [ exact (conj AR (conj GZ (conj
                (mf_plus0_49 0 d0 d _ MF (mf_sdfl49 d pc1 PCB) ltac:(lia))
                (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d _ PRS LE DI)
                      CAP))))
            | dbgH "HG_ROOM"; fail 1 ]. }
    assert (CELL1:rw_cells psegsAS m' (ac_s1 F+80) [C8 zw]).
    { eapply rw_cells_transport;[exact CELL|exact MU|exact WM|].
      pose proof (ArmReadKitSA.v_belowA F (actx_okA_site F AOK)) as VL.
      change (V_A F+SA_V_SIZE<=ac_lo F) in VL. unfold SA_V_SIZE in VL.
      change (disjoint_from [(V_A F+16,V_A F+24);(ac_s1 F-16,ac_s1 F)] (ac_s1 F+80) 8).
      pose proof AOK as (_ & _ & STK & _). unfold ARM_STACK_A, SA_DS_FRAME in *. cbn [disjoint_from]. repeat split;first [exact I|right;lia]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.hg_post45.
    split; [exact FK|].
    destruct w as [[slot e]|]; cbv beta iota in EMS, A0R, FOUND.
    - 
      destruct FOUND as (SL & EE & HK & HPN & HPV & PV0).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzEntA.gz_entA librep hp LR_KINDS49 m d (pws c) LA LBL slot e
                  LR DI SL EE HK HPN) as ((g & HPG) & HNR).
      exists (nthN slot (pws c) 0), fc, m', (set_pc c pc1).
      split.
      { first [ (rewrite EMS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.ret45, arm_regsSA;
                 do 16 eexists; reflexivity) | dbgH "HG_RET1"; fail 1 ]. }
      split; [exact FRM|].
      split; [first [ exact (conj FPA' (conj MC' (conj (conj (ex_intro _ lo (ex_intro _ mid DF')) CELL1) (conj DK' (conj MI0' GLOB')))))
                    | dbgH "HG_ST1"; fail 1 ]|].
      split; [exact PR'|]. split; [exact ROOM'|]. split;[exact DHH|]. split; [exact A0R|].
      unfold SA_A45_proof.hres45, SA_A45_proof.ent45. cbn [fst snd].
      exact (conj (conj PV0 (proj2 A0R)) (conj SL (conj HK (conj HPN (conj (eq_sym EE) eq_refl))))).
    - 
      exists 0, fc, m', (set_pc c pc1).
      split.
      { first [ (rewrite EMS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.ret45, arm_regsSA;
                 do 16 eexists; reflexivity) | dbgH "HG_RET0"; fail 1 ]. }
      split; [exact FRM|].
      split; [first [ exact (conj FPA' (conj MC' (conj (conj (ex_intro _ lo (ex_intro _ mid DF')) CELL1) (conj DK' (conj MI0' GLOB')))))
                    | dbgH "HG_ST0"; fail 1 ]|].
      split; [exact PR'|]. split; [exact ROOM'|]. split;[exact DHH|]. split; [lia| reflexivity].
  Qed.
End HG49cl.
