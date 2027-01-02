(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_aefDenyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).
#[local] Abbreviation MDA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookF.

 
Local Lemma sd_blocks_idA : forall (d : DS), sd_blocks d (d_blocks d) = d.
Proof. intros []; reflexivity. Qed.

Section KitS.
  Context {rc : runConstT}.

  Local Lemma implMDA_ret_then : forall {B} RNG (X : unit -> MDA B) (d : DS) s Q ms,
    implMDA RNG (X tt d) s Q ms -> implMDA RNG (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret tt) X d) s Q ms.
  Proof.
    intros B RNG X d s Q ms H. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.
End KitS.


Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_aefDenyAW.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.

Section HookF.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variable garb : Z -> Z -> Z.

  Theorem zalloc_hookA_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zalloc_hookA AI RESV garb.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zalloc_hookA.
    intros L RNG d s LB m ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo items size HA RV CIH MI ST LOA LOS SP16 STOP U2 U1 RT AEF SCH AN CFG HI HS HN FSTK FIMG.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK in LOS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).

    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    assert (SPI : AddrAUS.img_hi + 4096 <= sp - 4128) by lia.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
    destruct CIH as ((ivf & Hivf & Fv1 & Fv2) & (iva & Hiva & Av1 & Av2) & (ivx & Hivx & Xv1 & Xv2)).
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX in Av1, Av2, Xv1, Xv2.
    assert (IS : 0 <= items * size < 2 ^ 32) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX in HN; nia).
    pose proof (munch_refl [(sp - 32, sp); (AddrAUS.d_fa_n, AddrAUS.d_fa_n + 4)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.

    unfold zliftD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_getDS.
    cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZALLOC.

    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.

    zstep. zstep. zstep.
    match goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => destruct (fa_n_cellA mm) as [fan FAN] end.
    zstep. zstep. zstep. zstep.

    zstep.
    eapply evtF_cut.
    { eapply aef_alloc_deny_specA; [exact AR | exact NC | exact EL | exact EXT | exact SCH | exact AN
                                   | apply sched_ext_okA; exact CFG | exact MI | exact FIMG]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mD & E1 & MUD & WMD & MID & NCD).
    subst ms1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    unfold PAEF_BLOCK in MUD, NCD.

    assert (ST2 : stk psegsAUS mD lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST| exact MUD| exact WMD| cbn; lia]).
    assert (AR2 : rw_cells psegsAUS mD AddrAUS.d_tramp_armed [C1 (Z_to_bv 8 1)])
      by (eapply rw_cells_transport; [exact AR| exact MUD| exact WMD| cbn; lia]).
    match type of EL with rw_cells _ _ ?X ?cs =>
      assert (EL2 : rw_cells psegsAUS mD X cs) by (eapply rw_cells_transport; [exact EL| exact MUD| exact WMD| cbn; lia]) end.
    match type of EXT with rw_cells _ _ ?X ?cs =>
      assert (EXT2 : rw_cells psegsAUS mD X cs) by (eapply rw_cells_transport; [exact EXT| exact MUD| exact WMD| cbn; lia]) end.
    match type of FR with rw_cells _ _ ?X ?cs =>
      assert (FR2 : rw_cells psegsAUS mD X cs) by (eapply rw_cells_transport; [exact FR| exact MUD| exact WMD| cbn; lia]) end.
    clear AR EL EXT FR ST GOT SHV FAN.
    pose proof (munch_app2A _ _ _ _ _ MU MUD) as MUA. pose proof (wmono_trans psegsAUS _ _ _ WM WMD) as WMA.
    clear MU MUD WM WMD.

    assert (HAD : AHEAPa L RNG (psa_m s) LB mD).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m mD _ HA MUA WMA _).
      cbn [app]. constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left; left; lia.
      - left; right; left. exists ivf. split; [exact Hivf| lia].
      - left; right; left. exists iva. split; [exact Hiva| lia]. }
    destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:BIT.
    -
      cbn [Z.b2z].
      zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep. zstep.
      apply evtF_done.
      cbn [rev app zg_log replayD].
      apply implMDA_ret_then. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_modify_retS. apply evtF_done.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zalloc_hook_postA. cbv beta iota.
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl|].
      do 15 eexists. exists (@nil (N * (aptrA * Z))), (@nil ablock).
      split; [reflexivity|].
      split; [cbn [app]; rewrite sd_blocks_idA; reflexivity|].
      split; [split; reflexivity|].
      split; [cbn [app]; exact HAD|].
      split; [reflexivity|].
      split; [intros ? []|].
      split.
      { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
        split; [exact AR2|]. split; [exact NCD|]. split; [exact EL2|]. exists rest. split; [exact RL| exact EXT2]. }
      split; [exact MID|]. split; [exact ST2|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAD RT)|].
      intros a Ha HC HX. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in HX.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.client_lo AI _ _ _ _ _ _ _ HA HC) as [HS'|HS'];
        (split; [apply MUA; rewrite wa_unsigned by lia; cbn [outside app]; repeat split; try exact I; lia| apply WMA]).
    -
      cbn [Z.b2z].
      zstep. brF_t Br. clear Br.
      zstep. zstep. zstep. zstep.
      rewrite !(mulhu32A size items) by lia.
      zstep. zstep.
      apply evtF_done.
      cbn [rev app zg_log replayD].
      set (RQ := req_fa items size) in *.
      assert (HQ : 1 <= RQ <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX)
        by (unfold RQ, req_fa; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A in HN; lia).
      assert (RQ32 : RQ = items * size + 32) by (unfold RQ, req_fa; lia).

      pose (MP := fun (st' : astate) (RNG' : footprint) (ms' : machine_state) (p : aptrA) =>
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
          (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_HOOK_MRA) (Z_to_bv 64 (sp + -32)) gp (Z_to_bv 64 RATP_A)
          (Z_to_bv 64 (size * items)) (Z_to_bv 64 (Z.shiftl items 32)) (Z_to_bv 64 SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11
          F fc (psa_m s) LB RQ lo mD (st', Some p) RNG' ms').
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_bindDS RNG _ _ d s (fun pr s' RNG' ms' => exists p,
        snd pr = sd_blocks d ((Z.to_N (d_alloc_n d), (p, RQ)) :: d_blocks d) /\ psa_so s' = psa_so s
        /\ MP (psa_m s') RNG' ms' p)).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_liftP_bindS RNG (amallocD RESV RQ) _ d s
                 (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                    match r with
                    | Some p => psa_so s' = psa_so s /\ MP (psa_m s') RNG' ms' p
                    | None => False
                    end)).
      { apply implMDA_amalloc.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono.
        - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_malloc AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB RQ lo [] RESV);
            rewrite ?unsigned_lit by lia;
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
          all: first [ exact HAD | exact MID | exact ST2 | exact RV | reflexivity | (f_equal; lia)
                     | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.aunw_low; rewrite ?unsigned_lit by lia; [lia| lia| exact U2| exact U1| exact FSTK])
                     | (eapply rng_sub; [exact FSTK| lia| lia])
                     | (Z.div_mod_to_equations; lia) | lia ].
        - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
      { intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction]. destruct HQ1 as [SOE PO].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_modify_retS. apply evtF_done. exists p. split; [reflexivity|]. split; [exact SOE| exact PO]. } }

      intros u d1 s' RNG' ms' (p & E & SOE & PO). unfold MP in PO. clear MP.
      destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                      & EMS & MI2 & ST3 & HPR & RR).
      subst ms'. cbn [snd] in RR, E. subst d1.
      destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0m.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_modify_retS.
      change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs) with (seg_rom psegsAUS).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in MI2, ST3, BLK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_HOOK_MRA.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      rewrite unsigned_lit in HPR, ST3 by lia.
      pose proof BR as (BK & BN0 & BTOP & BM16).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
        as (_ & _ & _ & _ & ABS & _).

      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -32) x ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS mD m2 x)
        by (intros x Hx HC; destruct (HPR x Hx HC) as [E2 W2]; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; [exact E2| exact W2]).
      lazymatch type of FR2 with rw_cells _ _ _ ?cs =>
        assert (FR3 : rw_cells psegsAUS m2 (sp + -32) cs)
          by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS mD m2 _ cs FR2);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| left; lia]) end.
      assert (AR3 : rw_cells psegsAUS m2 AddrAUS.d_tramp_armed [C1 (Z_to_bv 8 1)])
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS mD m2 _ _ AR2);
            intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]).
      match type of NCD with rw_cells _ _ ?X ?cs =>
        assert (NC3 : rw_cells psegsAUS m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS mD m2 _ _ NCD);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]) end.
      match type of EL2 with rw_cells _ _ ?X ?cs =>
        assert (EL3 : rw_cells psegsAUS m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS mD m2 _ _ EL2);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]) end.
      match type of EXT2 with rw_cells _ _ ?X ?cs =>
        assert (EXT3 : rw_cells psegsAUS m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS mD m2 _ _ EXT2);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists ivx; split; [exact Hivx| lia]]) end.
      clear FR2 AR2 NCD EL2 EXT2 KP.

      assert (SAZ : u8ro psegsAUS m2 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 1)).
      { unfold u8ro, bytes_at.
        split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia.
        pose proof (ABS (Z.of_nat i) ltac:(lia) ltac:(lia)) as E0.
        replace (8 * Z.of_nat i + 8 <=? RQ) with true in E0 by (symmetry; apply Z.leb_le; lia).
        unfold mrd.
        replace (wa (Z.shiftr A 3 + SHB + Z.of_nat i)) with (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A + Z.of_nat i))
          by (f_equal; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
        rewrite E0. reflexivity. }
      assert (RSA : rng RNG' (Z.shiftr A 3 + SHB) 1).
      { eapply rng_sub; [exact RAS| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      assert (SAL : 0 <= Z.shiftr A 3 + SHB /\ Z.shiftr A 3 + SHB + 1 <= lo).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      assert (SAB : Z.shiftr A 3 + SHB + 1 <= A \/ A + RQ <= Z.shiftr A 3 + SHB).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }

      apply rw_cells_split_CBA with (k := 8%nat) in BLK; [| lia].
      destruct BLK as [HDR BODY0].
      apply rw_cells_split_CBA with (k := 24%nat) in BODY0; [| lia].
      destruct BODY0 as [GAP BODY].
      replace (A + Z.of_nat 8 + Z.of_nat 24) with (A + 32) in BODY by lia.
      replace (A + Z.of_nat 8) with (A + 8) in GAP by lia.
      replace (Z.to_nat RQ - 8 - 24)%nat with (Z.to_nat (items * size)) in BODY by lia.
      pose proof (munch_refl [(A, A + 8)] m2) as MU2. pose proof (wmono_refl psegsAUS m2) as WM2.
      assert (A0 : AddrAUS.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
      set (SA := Z.shiftr A 3 + SHB) in *. assert (ESA : id (SA = Z.shiftr A 3 + SHB)) by reflexivity. clearbody SA.
      hide SAB. clear BK.

      zstep. brF_f Br. clear Br.
      zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land15_mod16 A) by lia. brF_f Br. clear Br.
      zstep. zstep. replace (Z.shiftr A 3 + SHB) with SA by (unfold id in ESA; rewrite ESA; reflexivity).
      shz_rd SAZ 0. fix0. zstep. zstep. if_false.

      zstep. unhide SAB. zstep. hide SAB.
      zstep. brF_f Br. clear Br.
      zstep.

      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
      zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      unhide SAB.

      apply evtF_done. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zalloc_hook_postA. cbv beta iota.
      split; [exact LE|].
      do 15 eexists. exists [(Z.to_N (d_alloc_n d), (p, RQ))], [HB p A RQ].
      split; [reflexivity|].
      split; [reflexivity|].
      split; [split; [reflexivity| exists p, A; split; reflexivity]|].
      lazymatch goal with |- AHEAPa _ _ _ _ ?mf /\ _ =>
        assert (HAf : AHEAPa L RNG' (psa_m s') (HB p A RQ :: LB) mf)
          by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m2 mf
                        [(A, A + 8)] HA2 MU2 WM2 _);
              constructor; [right; left; exists (HB p A RQ); split; [left; reflexivity| cbn; lia]| constructor]) end.
      split; [cbn [app]; exact HAf|].
      split; [exact SOE|].
      split.
      { intros blk [<-|[]]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr].
        split; [rewrite Z.mul_comm; exact HDR|]. split; [eexists; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A; exact BODY|].
        split; [exact RA| exact RAS]. }
      split.
      { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks].
        split; [exact AR3|]. split; [exact NC3|]. split; [exact EL3|]. exists rest. split; [exact RL| exact EXT3]. }
      split; [exact MI2|]. split; [exact ST3|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].

      intros a Ha HC HX. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in HX.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.client_lo AI _ _ _ _ _ _ _ HA HC) as HS'.
      assert (HC' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -32) a)
        by (destruct HC as [H|H]; [left; lia| right; exact H]).
      destruct (HPR a Ha HC') as [E2 W2].
      assert (NB : ~ (A <= a < A + RQ))
        by (intros HB'; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.blk_not_client AI _ _ _ _ _ _ _ _ sp a HA2 HB' ltac:(lia) HC)).
      assert (E01 : mD (wa a) = m (wa a))
        by (apply MUA; rewrite wa_unsigned by lia; cbn [outside app]; repeat split; try exact I; lia).

      lazymatch goal with MUf : munch _ m2 ?mf |- ?mf' (wa a) = m (wa a) /\ _ =>
        assert (E2f : mf (wa a) = m2 (wa a))
          by (apply MUf; rewrite wa_unsigned by lia; cbn [outside]; repeat split; try exact I; lia) end.
      split; [rewrite E2f, E2, E01; reflexivity|].
      intros W0. apply WM2. apply W2. apply WMA. exact W0.
  Qed.

  Theorem zfree_hookA_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zfree_hookA AI RESV garb.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zfree_hookA.
    intros L RNG d s LB m ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo A n rq b p tr HA INB LK MI ST LOA LOS SP16 STOP UNW S0N RA4 RAN RT FSTK FIMG.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (SPR : 0 <= sp <= 2 ^ 47)
      by (destruct ST as [? _]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA INB)
      as (BN & BR & _).
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
    assert (A0 : AddrAUS.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).

    unfold zliftD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_getDS.
    cbn [zfree hooksD zg_tick zg_sched32 zg_cfg zg_log rev app replayD].

    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZFREE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A.
    zstep. brF_f Br. clear Br.
    zstep. zstep. brF_f Br. clear Br.
    zstep. zstep. brF_f Br. clear Br.
    zstep. zstep.
    apply evtF_done.

    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_bindDS RNG _ _ d s (fun pr s' RNG' ms' => snd pr = sd_blocks d (blk_remove b (d_blocks d))
      /\ psa_so s' = psa_so s
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.afree_post CI AHEAPa L RNG
           ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (psa_m s) LB p lo m
           (psa_m s') RNG' ms')).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_getDS. cbv beta. rewrite LK.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_liftP_bindS RNG (afreeD p) _ d s
                (fun (u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => psa_so s' = psa_so s
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.afree_post CI AHEAPa L RNG
                        ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (psa_m s) LB p lo m
                        (psa_m s') RNG' ms')).
      - apply implMDA_afree.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono.
        + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_free AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB p A n lo tr);
            rewrite ?unsigned_lit by lia;
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK.
          all: first [ exact HA | exact INB | exact MI | exact ST | exact UNW | exact S0N | exact RA4 | exact RAN
                     | exact FSTK | reflexivity | (f_equal; lia) | lia ].
        + cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO].
      - intros [] s' RNG' ms' [SOE PO]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_modify_retS. apply evtF_done. cbn [fst snd].
        split; [reflexivity|]. split; [exact SOE| exact PO]. }
    intros u d1 s' RNG' ms' (E & SOE & PO). cbn [snd] in E. subst d1.
    destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                    & EMS & MI2 & ST2 & HPR & HA2).
    subst ms'.
    change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs) with (seg_rom psegsAUS) in *.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in MI2, ST2.
    rewrite unsigned_lit in HPR, ST2 by lia.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_modify_retS. apply evtF_done.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zfree_hook_postA. cbv beta iota.
    split; [exact LE|].
    do 16 eexists.
    split; [reflexivity|].
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.sd_alloc_n_selfAS|].
    split; [exact HA2|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA2 RT)|].
    exact HPR.
  Qed.
End HookF.
