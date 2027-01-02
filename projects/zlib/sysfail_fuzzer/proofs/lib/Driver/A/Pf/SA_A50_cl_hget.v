(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Api14.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_lib SA_A50_rdmodel SA_A50_frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A50_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_proof SA_A50_cl_u16.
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
#[local] Abbreviation ctx50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.ctx50.
#[local] Abbreviation st50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.st50.
#[local] Abbreviation room50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.room50.
#[local] Abbreviation mHG50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.mHG50.
#[local] Abbreviation hg_post50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.hg_post50.
#[local] Abbreviation out_mid50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_mid50.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgH" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
Lemma hg_next50 : forall d : DS, sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) = snd (u8DA d).
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA.
  first [ (destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT];
           [ replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia); destruct d; reflexivity
           | replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity ])
        | dbgH "HGNEXT50"; fail 1 ].
Qed.
Lemma hg_dh50 : forall (d : DS) p, d_h (sd_pc d p) = d_h d.
Proof. intros [] p; reflexivity. Qed.

Section HG50cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis HGETN50 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.hgetN_siteSA.hgetN_siteSA_stmt librep hp AI.

   
  Hypothesis KEEPH50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc),
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m ->
    munch [(V_A F + 16, V_A F + 24); (ac_s1 F + 112, ac_s1 F + 112 + 8); (ac_s1 F - 16, ac_s1 F)] m m' ->
    wmono psegsAS m m' ->
    presFA AI (arm_ctxA F FB) (fun a => winVA (arm_ctxA F FB) a \/ ac_s1 F + 112 <= a < ac_s1 F + 112 + 8) m m' ->
    dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.

   
  Hypothesis GZENT50 : forall F FB RNG s m c (d : DS) (slot : N) e,
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dinv d -> (slot < 16)%N -> e = nthN slot (d_h d) h_empty -> h_kind e = K_GZ -> h_p e <> None ->
    (exists g : gzst, h_p e = Some (ZO_gz g)) /\ 0 <= h_n e < 2^64.

   
  Theorem HG50_cl : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx50 RESV F FB sv -> st50 librep hp AI F FB RNG d s m sv (wz 0) -> room50 d0 0 d -> frm0 fc -> d=d0 ->
    implMDA RNG (mHG50 d) s
      (fun r s' RNG' ms' => hg_post50 librep hp AI F FB RNG d0 m sv s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA50_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 5)
             (wz (ac_s1 F + 112)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros CTX S RM FRM EQD.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    destruct S as (c & FPA & MC & ((lo & mid & DF) & CN) & DK & MI & GL).
    destruct RM as (AR & GZ & MF & DI & CAP).
    assert (PRG : d_prog d = d_prog d0) by (first [ destruct MF; assumption | dbgH "HG_PRG"; fail 1 ]).
    assert (LE : d_pc d <= d_fe d) by (first [ destruct MF; lia | dbgH "HG_LE"; fail 1 ]).
    assert (LP : 0 < zlength (d_prog d)) by (rewrite PRG; exact (proj2 AR)).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.s1_num50 RESV F FB sv CTX) as (S0 & SB & S8).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.rng_n50 RESV F FB sv RNG CTX FPA) as RH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_cl_u16.v_below_s1_50 F AOK ESP) as VB.
    pose proof MC as MC2.
    destruct MC2 as (LA & LBL & errv & V0 & REL0 & WF0 & CH0 & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                     & SPC & MI0 & STK & AUX & RTC & SZ0 & REST).
    first [ change (shz0 psegsAS m (ac_sp F - ARM_STACK_A) ARM_STACK_A) in SZ0 | dbgH "HG_SZ0"; fail 1 ].
    pose proof AOK as (A32 & ALO & ARS & SPAB & AB47 & FR32 & INB & ATP & _).
    pose proof FPA as (FP1 & FP2 & _).
    assert (AT0 : 0 <= ATOP).
    { pose proof ATOP_range as (R & _). assert (M0 : 0 <= ATOP_MIN) by (vm_compute; discriminate). lia. }
    unfold ARM_STACK_A, SA_DS_FRAME in *.
     
    assert (SHZC : shz psegsAS m (ac_s1 F + 112) 8).
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_dkitF.shz_sub;
               [eapply shz0_shz; [| | exact SZ0]; lia | lia | lia | lia | lia])
            | dbgH "HG_SHZC"; fail 1 ]. }
    assert (RSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of (ac_s1 F + 112)) 1).
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP2| |];
               unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
            | dbgH "HG_RSH"; fail 1 ]. }
    assert (CELL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.hgetN_siteSA.hgetN_cellSA (arm_ctxA F FB) RNG m (ac_s1 F)
                     (ac_s1 F + 112) (wz 0)).
    { first [ (split; [exact CN|]; split; [clear - S8; Z.div_mod_to_equations; lia|];
               split; [right; change (ac_sp (arm_ctxA F FB)) with (ac_sp F); lia|];
               split; [exact SHZC|]; split; [exact RH| exact RSH])
            | dbgH "HG_CELL"; fail 1 ]. }
    pose proof (actx_site_pushA F FB AOK BK) as SITE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.mHG50, arm_regsSA.
      first [ eapply (HGETN50 (arm_ctxA F FB) RNG d s m c K_GZ (ac_s1 F) (ac_s1 F + 112) (wz 0))
            | dbgH "HG_SITE_UNIFY"; fail 1 ].
      - first [ exact SITE | dbgH "HG_SITE_1"; fail 1 ].
      - first [ exact FPA | dbgH "HG_SITE_2"; fail 1 ].
      - first [ exact MC | dbgH "HG_SITE_3"; fail 1 ].
      - first [ exact LP | dbgH "HG_SITE_4"; fail 1 ].
      - first [ (do 4 right; left; reflexivity) | (cbn; tauto) | dbgH "HG_SITE_5"; fail 1 ].
      - first [ (change (ac_sp (arm_ctxA F FB)) with (ac_sp F);
                 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.hgetN_siteSA.HGETN_DEPTH_SA, ARM_STACK_A, SA_DS_FRAME; lia)
              | dbgH "HG_SITE_6"; fail 1 ].
      - first [ (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold ARM_STACK_A, SA_DS_FRAME; lia)
              | dbgH "HG_SITE_7"; fail 1 ].
      - first [ exact CELL | dbgH "HG_SITE_8"; fail 1 ]. }
    intros [w d'] s' RNG' ms' (FK & PO). cbv beta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.hgetN_siteSA.hgetN_postSA in PO.
    cbn [fst snd] in PO |- *.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & EMS & ES & ED & MC' & A0R & FOUND & MU & WM & PRW).
    subst s' d'.
    assert (RPC : ret_pc (wz SA50_RET_HGET) = wz SA50_RET_HGET).
    { first [ (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [discriminate| reflexivity]| vm_compute; reflexivity])
            | dbgH "HG_RPC"; fail 1 ]. }
    rewrite RPC in EMS.
    set (pc1 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    assert (PRS : prstep d (sd_pc d pc1)).
    { first [ (unfold pc1; rewrite hg_next50; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.u8D_prstep)
            | dbgH "HG_PRS"; fail 1 ]. }
    destruct (KEEPH50 F FB RNG d s m m' c AOK ESP BK MC DK MU WM PRW) as (DK' & PR').
    assert (FPA' : fpA F RNG').
    { first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minvc AI librep hp (arm_ctxA F FB) RNG RNG'
                       RNG' _ _ _ _ SITE MC' FK FPA)
            | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minvc; [exact SITE| exact MC'| exact FK| exact FPA])
            | dbgH "HG_FPA"; fail 1 ]. }
    pose proof MC' as MC3.
    destruct MC3 as (LA' & LBL' & errv' & V0' & REL0' & WF0' & CH0' & SCR' & HP' & LR' & AEF' & SO' & PAY' & CFG' & IB1' & IB2'
                     & IB3' & ERR' & SPC' & MI0' & STK0' & AUX' & RTC' & SZ0' & SW' & SHZV' & GLOB' & REST').
    assert (ROOM' : room50 d0 0 (sd_pc d pc1)).
    { first [ exact (conj AR (conj GZ (conj
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.mf_plus0A 0 d0 d _ MF
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.prstep_mfA d _ PRS LE) ltac:(lia))
                (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d _ PRS LE DI) CAP))))
            | dbgH "HG_ROOM"; fail 1 ]. }
     
    assert (FRAME' : forall w' : word, rw_cells psegsAS m' (ac_s1 F + 112) [C8 w'] ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.frame50 F FB sv w' m').
    { intros w' C'. split; [| exact C']. exists lo, (out_mid50 mid w').
      pose proof MU as MUF. change (V_A (arm_ctxA F FB)) with (V_A F) in MUF.
      pose proof VB as VB'. unfold VSIZE in VB'.
      first [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_frame50 F FB lo mid sv m m' _ w' LSV DF MUF WM)
            | dbgH "HG_FRAME_U"; fail 1 ].
      - first [ (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I)
              | (simpl; repeat (split; [lia|]); exact I)
              | (cbn [disjoint_from fst snd]; dbgH "HG_FRAME_L"; fail 1) ].
      - first [ (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I)
              | (simpl; repeat (split; [lia|]); exact I)
              | (cbn [disjoint_from fst snd]; dbgH "HG_FRAME_R"; fail 1) ].
      - exact C'. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.hg_post50.
    split; [exact FK|].
    destruct w as [[slot e]|]; cbv beta iota in EMS, A0R, FOUND.
    -  
      destruct FOUND as (SL & EE & HK & HPN & HPV & PV0 & CN').
      destruct (GZENT50 F FB RNG s m c d slot e MC DI SL EE HK HPN) as ((g & HPG) & HNR).
      exists (nthN slot (pws c) 0), (wz (h_n e)), fc, m', (set_pc c pc1).
      split.
      { first [ (rewrite EMS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.ret50, arm_regsSA;
                 do 16 eexists; reflexivity) | dbgH "HG_RET1"; fail 1 ]. }
      split; [exact FRM|].
      split; [exact (conj FPA' (conj MC' (conj (FRAME' _ CN') (conj DK' (conj MI0' GLOB')))))|].
      split; [exact PR'|]. split; [exact ROOM'|]. split; [exact A0R|].
      exists g. split;[|subst d0;apply (proj2 GZ slot g SL);rewrite <-EE;exact HPG].
      first [ exact (conj (conj PV0 (proj2 A0R)) (conj eq_refl (conj SL (conj HNR (conj HK (conj HPG
                 (conj (eq_trans (f_equal (fun l => nthN slot l h_empty) (hg_dh50 d pc1)) (eq_sym EE))
                       (f_equal (fun l => nthN slot (map (fun x : Z * Z * Z => snd (fst x)) l) 0)
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_rdmodel.rd_mvh50 c pc1)))))))))
            | dbgH "HG_SRC"; fail 1 ].
    -  
      exists 0, (wz 0), fc, m', (set_pc c pc1).
      split.
      { first [ (rewrite EMS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.ret50, arm_regsSA;
                 do 16 eexists; reflexivity) | dbgH "HG_RET0"; fail 1 ]. }
      split; [exact FRM|].
      split; [exact (conj FPA' (conj MC' (conj (FRAME' _ FOUND) (conj DK' (conj MI0' GLOB')))))|].
      split; [exact PR'|]. split; [exact ROOM'|]. split; [lia| reflexivity].
  Qed.
End HG50cl.
