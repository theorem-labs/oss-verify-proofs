(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS A_hsiteSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LawsGlueA GzEntA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import PutsDriverWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PutsDriverAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation u8DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA.
#[local] Abbreviation prstep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgH" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Lemma hg_next47 : forall d : DS, sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) = snd (u8DA d).
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA.
  first [ (destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT];
           [ replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia); destruct d; reflexivity
           | replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity ])
        | dbgH "HGNEXT47"; fail 1 ].
Qed.
Lemma hg_dh47 : forall (d : DS) p, d_h (sd_pc d p) = d_h d.
Proof. intros [] p; reflexivity. Qed.

Lemma pws_set_pc47 : forall (c : vmc) p, pws (set_pc c p) = pws c.
Proof. intros [] p; reflexivity. Qed.

Lemma mf_sdpc47 : forall (d : DS) p, d_pc d <= p <= d_fe d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 0 d (sd_pc d p).
Proof.
  intros d p B.
  first [ (destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity); try apply N.le_refl)
        | dbgH "MFSDPC47"; fail 1 ].
Qed.
Lemma mf_plus0_47 : forall k (d d1 d2 : DS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d d1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 0 d1 d2 -> 0 <= k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d d2.
Proof.
  intros k d d1 d2 M1 M2 K0. replace k with (k + 0) by lia.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA; [exact M1| exact M2| exact K0| lia].
Qed.

Section HG47cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis HGET0_47 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hget0_siteSAU.hget0_siteSAU_stmt librep hp AI.
  Hypothesis LR_KINDS47 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LawsGlueA.LR_KINDS_lawA librep hp.

  Hypothesis KEEPH47 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (lo mid : list byte) (sv : list word),
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    munch [(V_A F + 16, V_A F + 24); (ac_s1 F - 64, ac_s1 F)] m m' ->
    wmono psegsAUS m m' ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' ->
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.

  Theorem HG47_cl :
    ltac:(first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.HG47_stmt RESV librep hp AI)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.HG47_stmt rc RESV librep hp AI)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.HG47_stmt RESV librep hp AI) ]).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.HG47_stmt.
    intros F FB RNG d0 d s m sv t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 FR fc CTX S RM FRM.
    pose proof CTX as (AOK & ESP & BK & FB64 & LSV & RSV).
    destruct S as (c & FPA & MC & (lo & mid & DF) & DK & MI & GL).
    destruct RM as (AR & GZ & MF & DI & CAP & NB0).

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
    assert (STKC : SAU_DS_FRAME + 4160 <= ARM_STACK_A) by (first [ vm_compute; intro X; discriminate X | dbgH "HG_STKC"; fail 1 ]).
    pose proof (actx_site_pushA F FB AOK BK) as SITE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.mHG47, arm_regsSAU.
      first [ eapply (HGET0_47 (arm_ctxA F FB) RNG d s m c K_GZ (ac_s1 F))
            | dbgH "HG_SITE_UNIFY"; fail 1 ].
      - first [ exact SITE | dbgH "HG_SITE_1"; fail 1 ].
      - first [ exact FPA | dbgH "HG_SITE_2"; fail 1 ].
      - first [ exact MC | dbgH "HG_SITE_3"; fail 1 ].
      - first [ exact LP | dbgH "HG_SITE_4"; fail 1 ].
      - first [ (do 4 right; left; reflexivity) | (cbn; tauto) | dbgH "HG_SITE_5"; fail 1 ].
      - first [ (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold ARM_STACK_A,SAU_DS_FRAME in *;lia) | lia
              | (unfold arm_ctxA, push_fkA; cbn [ac_sp]; lia) | dbgH "HG_SITE_6"; fail 1 ].
      - first [ (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold ARM_STACK_A,SAU_DS_FRAME in *;lia) | lia
              | (unfold arm_ctxA, push_fkA; cbn [ac_sp]; lia) | dbgH "HG_SITE_7"; fail 1 ]. }
    intros [w d'] s' RNG' ms' (FK & PO). cbv beta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hget0_siteSAU.hget0_postSAU in PO.
    cbn [fst snd] in PO |- *.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & EMS & ES & ED & MC' & A0R & FOUND & MU & WM & PRW).
    subst s' d'.
    assert (RPC : ret_pc (wz SA47_RET_HGET) = wz SA47_RET_HGET).
    { first [ (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [discriminate| reflexivity]| vm_compute; reflexivity])
            | dbgH "HG_RPC"; fail 1 ]. }
    rewrite RPC in EMS.
    set (pc1 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    assert (PRS : prstep d (sd_pc d pc1)).
    { first [ (unfold pc1; rewrite hg_next47; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.u8D_prstep)
            | dbgH "HG_PRS"; fail 1 ]. }
    try change (V_A (arm_ctxA F FB)) with (V_A F) in MU.
    destruct (KEEPH47 F FB RNG d s m m' c lo mid sv AOK ESP BK FB64 MC LSV DF DK MU WM PRW) as (DF' & DK' & PR').

    assert (FPA' : fpA (arm_ctxA F FB) RNG').
    { first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI librep hp (arm_ctxA F FB) RNG RNG'
                       RNG' _ _ _ _ SITE MC' FK FPA)
            | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc librep hp (arm_ctxA F FB) RNG RNG'
                       RNG' _ _ _ _ SITE MC' FK FPA)
            | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact SITE| exact MC'| exact FK| exact FPA])
            | dbgH "HG_FPA"; fail 1 ]. }

    pose proof MC' as (LA' & LBL' & errv' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI0'
                       & _ & _ & _ & _ & _ & _ & GLOB' & _).
    assert (ROOM' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.room47 d0 0 (sd_pc d pc1)).
    { assert (PCB : d_pc d <= pc1 <= d_fe d).
      { first [ (unfold pc1; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia) | dbgH "HG_PCB"; fail 1 ]. }
      first [ exact (conj AR (conj GZ (conj
                (mf_plus0_47 0 d0 d _ MF (mf_sdpc47 d pc1 PCB) ltac:(lia))
                (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d _ PRS LE DI)
                      (conj CAP NB0)))))
            | dbgH "HG_ROOM"; fail 1 ]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.hg_post47.
    split; [exact FK|].
    destruct w as [[slot e]|]; cbv beta iota in EMS, A0R, FOUND.
    -
      destruct FOUND as (SL & EE & HK & HPN & HPV & PV0).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzEntA.gz_entA librep hp LR_KINDS47 m d (pws c) LA LBL slot e
                  LR DI SL EE HK HPN) as ((g & HPG) & HNR).
      exists (nthN slot (pws c) 0), fc, m', (set_pc c pc1).
      split.
      { first [ (rewrite EMS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.ret47, arm_regsSAU;
                 do 16 eexists; reflexivity) | dbgH "HG_RET1"; fail 1 ]. }
      split; [exact FRM|].
      split; [first [ exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) (conj DK' (conj MI0' GLOB')))))
                    | dbgH "HG_ST1"; fail 1 ]|].
      split; [exact PR'|]. split; [exact ROOM'|].
      split; [first [ exact (hg_dh47 d pc1) | dbgH "HG_DH1"; fail 1 ]|]. split; [exact A0R|].
      exists g.
      first [ exact (conj (conj PV0 (proj2 A0R)) (conj SL (conj HNR (conj HK (conj HPG
                 (conj (eq_trans (f_equal (fun l => nthN slot l h_empty) (hg_dh47 d pc1)) (eq_sym EE))
                       (f_equal (fun l => nthN slot l 0) (pws_set_pc47 c pc1))))))))
            | dbgH "HG_SRC"; fail 1 ].
    -
      exists 0, fc, m', (set_pc c pc1).
      split.
      { first [ (rewrite EMS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.ret47, arm_regsSAU;
                 do 16 eexists; reflexivity) | dbgH "HG_RET0"; fail 1 ]. }
      split; [exact FRM|].
      split; [first [ exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) (conj DK' (conj MI0' GLOB')))))
                    | dbgH "HG_ST0"; fail 1 ]|].
      split; [exact PR'|]. split; [exact ROOM'|].
      split; [first [ exact (hg_dh47 d pc1) | dbgH "HG_DH0"; fail 1 ]|]. split; [lia| reflexivity].
  Qed.
End HG47cl.
