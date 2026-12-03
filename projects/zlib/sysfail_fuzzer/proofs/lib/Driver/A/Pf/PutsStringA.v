(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AFpZoneSA A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require CurrentStringSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import PutsDriverWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PutsDriverA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation MemInvAo := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgC" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Lemma dframe_size47 : forall (lo mid : list byte) (FB : Z) (sv : list word), length sv = 13%nat ->
  Z.of_nat (cells_size (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv)) = 224.
Proof.
  intros lo mid FB sv LSV.
  do 13 (destruct sv as [|? sv]; [discriminate LSV|]). destruct sv; [reflexivity| discriminate LSV].
Qed.

Section CS47def.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Definition CS47c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (svz : Z) (cs : list Z) : Prop :=
    exists (p : aptrA) (A : Z) (LA LBL : list ablk3) (errv : word),
      svz = A + 16
      /\ MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c ((p, A, 16 + zlength cs) :: LA) LBL errv
      /\ (exists ar, d_arena d = (p, 16 + zlength cs) :: ar)
      /\ rw_cells psegsAS m (A + 16) [CB (length cs) (to_bytes cs)]
      /\ Forall (fun v => 0 <= v < 256) cs /\ In 0 cs /\ 1 <= zlength cs <= Z.of_N 4096%N + 1.
End CS47def.

Section CSTR47cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  Variable PS47 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Z -> list Z -> Prop.
  Variable E47 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
  Variables kC kP kN : Z.

  Hypothesis CSTR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.CurrentStringSiteA.cstr_siteSA_stmt RESV librep hp AI.

  Hypothesis DFKP47 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m -> dfkA FB m'.

  Hypothesis KC47 : 0 <= kC.

  Lemma CSTR47_cl :
    PutsDriverA.CSTR47_stmt RESV librep hp AI (CS47c librep hp AI) kC.
  Proof using CSTR DFKP47 KC47.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.CSTR47_stmt.
    intros F FB RNG d0 d s m c sv pvw t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc CTX S RM FRM.
    first [ pose proof CTX as (AOK & ESP & BK & FB64 & LSV & RSV) | dbgC "C_CTX"; fail 1 ].
    first [ destruct S as (FPA & MC & (lo & mid & DF) & DK & MI & GL) | dbgC "C_ST"; fail 1 ].
    first [ destruct RM as (AR & GZ & MF & DI & CAP & NB0) | dbgC "C_RM"; fail 1 ].
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ MF) as PRG
          | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA MF) as PRG
          | dbgC "C_MFPROG"; fail 1 ].
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_pcA _ _ _ MF) as PC0
          | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_pcA MF) as PC0
          | dbgC "C_MFPC"; fail 1 ].
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA _ _ _ MF) as FE0
          | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA MF) as FE0
          | dbgC "C_MFFE"; fail 1 ].
    assert (LE : d_pc d <= d_fe d) by (first [ lia | dbgC "C_LE"; fail 1 ]).
    assert (LP : 0 < zlength (d_prog d)) by (first [ rewrite PRG; exact (proj2 AR) | dbgC "C_LP"; fail 1 ]).
    pose proof (actx_site_pushA F FB AOK BK) as SITE.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).

    pose proof MC as MCo.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff in MCo | idtac ].
    first [ destruct MCo as (LA & LBL & errv & MO) | dbgC "C_OPEN"; fail 1 ].
    assert (S16 : ac_s1 F mod 16 = 0).
    { first [ (clear - A32 ESP; unfold SA_DS_FRAME in *; Z.div_mod_to_equations; lia) | dbgC "C_S16"; fail 1 ]. }
    assert (CSD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.CurrentStringSiteA.CSTR_STACK_SA <= 8192).
    { first [ (vm_compute; intro X; discriminate X) | dbgC "C_CSD"; fail 1 ]. }
    pose proof (dframe_size47 lo mid FB sv LSV) as FSZ.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.mCS47, arm_regsSA.
      first [ eapply (CSTR (arm_ctxA F FB) RNG 4096%N d s m c LA LBL errv (ac_s1 F)
                        (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv))
            | dbgC "C_SITE_UNIFY"; fail 1 ].
      all: try first [ exact SITE | exact FPA | exact MO | exact DI | exact LP | exact LE | exact RSV | exact DF
                     | exact FRM | exact S16 ].
      all: first [ (split; apply N.leb_le; reflexivity)
                 | (rewrite FSZ; change (ac_sp (arm_ctxA F FB)) with (ac_sp F); rewrite ESP; unfold SA_DS_FRAME; lia)
                 | (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold SA_DS_FRAME, ARM_STACK_A in *; lia)
                 | (unfold SA_DS_FRAME, ARM_STACK_A in *; lia)
                 | (unfold SA47_RET_CSTR; vm_compute; reflexivity)
                 | (dbgC "C_SITE_LEFT"; fail 1) ]. }

    intros [so d'] s' RNG' ms' (FK & PO). cbv beta. cbn [fst snd].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.CurrentStringSiteA.cstrSA_post in PO. cbv beta iota zeta in PO.
    first [ destruct PO as (q0 & q1 & q2 & qa0 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & FR' & fc' & m'
                            & c' & LA' & EMS & FRM' & MO' & FRC & PRES & DI' & AF & EH & ET & EB & EMH & KEEP & RES)
          | dbgC "C_POST"; fail 1 ].
    assert (RPC : ret_pc (wz SA47_RET_CSTR) = wz SA47_RET_CSTR).
    { first [ (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [discriminate| reflexivity]| vm_compute; reflexivity])
            | (apply bv_eq; vm_compute; reflexivity)
            | dbgC "C_RPC"; fail 1 ]. }
    rewrite RPC in EMS.
    assert (MC' : MemInvAc librep hp AI (arm_ctxA F FB) RNG' d' s' m' c').
    { first [ (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff; exists LA', LBL, errv; exact MO')
            | (exists LA', LBL, errv; exact MO')
            | dbgC "C_CLOSE"; fail 1 ]. }
    assert (FPA' : fpA (arm_ctxA F FB) RNG').
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minvc;
               [exact SITE| first [exact MC' | exact MC]| exact FK| exact FPA])
            | dbgC "C_FPA"; fail 1 ]. }

    pose proof MC' as (LA2 & LBL2 & errv2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI0'
                       & _ & _ & _ & _ & _ & _ & GLOB' & _).
    assert (DF' : dframeA F FB lo mid sv m') by (first [ exact FRC | (unfold dframeA; exact FRC) | dbgC "C_DF"; fail 1 ]).
    assert (DK' : dfkA FB m') by (first [ exact (DFKP47 F FB RNG d s m m' c AOK BK MC PRES DK) | dbgC "C_DK"; fail 1 ]).
    assert (PR' : presFA AI (arm_ctxA F FB) (winArmSA F FB) m m').
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA; [| exact PRES];
               intros a H; right; exact H)
            | dbgC "C_PRES"; fail 1 ]. }
    assert (MFk : mfSA kC d0 d').
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_monoA;
               [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA;
                 [exact MF| exact AF| lia| lia]
               | lia ])
            | dbgC "C_MF"; fail 1 ]. }
    assert (ROOM' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.room47 d0 kC d').
    { first [ exact (conj AR (conj GZ (conj MFk (conj DI' (conj CAP NB0))))) | dbgC "C_ROOM"; fail 1 ]. }
    assert (PWS : pws c' = pws c) by (first [ (unfold pws; rewrite EMH; reflexivity) | dbgC "C_PWS"; fail 1 ]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.cs_post47.
    split; [exact FK|].
    destruct so as [cs|].
    -
      destruct RES as (p & A & ELA & EQA & EAR & CELLS & BYTES & IN0 & LEN). subst qa0. subst LA'.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_at_bound psegsAS m' (A + 16) _ (proj1 CELLS)) as CBD.
      cbn [cells_size csize] in CBD.

      assert (ABP : 0 < A).
      { first [ (pose proof MO' as (_ & _ & _ & _ & _ & HPk & _);
                 assert (INHk : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (16 + zlength cs))
                                   (map to_ablock (ac_lb (arm_ctxA F FB) ++ ((p, A, 16 + zlength cs) :: LA) ++ LBL)
                                    ++ ac_fk (arm_ctxA F FB)))
                   by (apply in_or_app; left; apply in_map_iff; exists (p, A, 16 + zlength cs); split; [reflexivity|];
                       apply in_or_app; right; apply in_or_app; left; left; reflexivity);
                 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A
                               (16 + zlength cs) HPk INHk) as (NBk & (ABKk & N0k & ATPk & AL16k) & _);
                 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABKk;
                 destruct ABKk as [[L0k _]|[L0k _]];
                 match type of L0k with ?c0 <= _ => assert (0 < c0) by (apply Z.ltb_lt; vm_compute; reflexivity) end; lia)
              | dbgC "C_ABP"; fail 1 ]. }
      assert (SVR : 0 <= A + 16 < 2^64).
      { first [ (unfold Prelim.zlength in LEN; lia) | (unfold zlength in LEN; lia) | dbgC "C_SVR"; fail 1 ]. }
      exists (A + 16), fc', m', c'.
      split.
      { first [ (rewrite EMS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.ret47, arm_regsSA;
                 do 16 eexists; reflexivity) | dbgC "C_RET1"; fail 1 ]. }
      split; [exact FRM'|].
      split; [first [ exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) (conj DK' (conj MI0' GLOB')))))
                    | dbgC "C_ST1"; fail 1 ]|].
      split; [exact PR'|]. split; [exact ROOM'|].
      split; [exact SVR|]. split; [exact EH|]. split; [exact PWS|].
      split; [lia|].
      first [ (exists p, A, LA, LBL, errv;
               exact (conj eq_refl (conj MO' (conj (ex_intro _ (d_arena d) EAR)
                        (conj CELLS (conj BYTES (conj IN0 LEN)))))))
            | dbgC "C_CS"; fail 1 ].
    -
      destruct RES as (EQA & ELA & EAR). subst qa0.
      exists 0, fc', m', c'.
      split.
      { first [ (rewrite EMS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.ret47, arm_regsSA;
                 do 16 eexists; reflexivity) | dbgC "C_RET0"; fail 1 ]. }
      split; [exact FRM'|].
      split; [first [ exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) (conj DK' (conj MI0' GLOB')))))
                    | dbgC "C_ST0"; fail 1 ]|].
      split; [exact PR'|]. split; [exact ROOM'|].
      split; [lia|]. split; [exact EH|]. split; [exact PWS|]. reflexivity.
  Qed.
End CSTR47cl.
