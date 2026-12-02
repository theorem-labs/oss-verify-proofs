(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_sitesA A_zallocA A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU SharedCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Lookup.
Context {rc : runConstT}.
Variables (F : actxA) (FB : Z) (R : ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (hn : Z).
Variables (ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation save mem_ w := (A_wantinfWA.wi_frameA ra s0 s1 s2 s3 s4 s5 sp mem_ w).

Lemma cell m1 : actx_okA F -> ac_sp F = sp + SAU_DS_FRAME -> fpA F R -> MemInvAc LR HP AI G R d s m1 c ->
  save m1 (wz 0) -> hgetN_siteSA.hgetN_cellSA G R m1 (sp + -64) (sp + -64) (wz 0).
Proof.
  intros ctx top (RG & RSH & _) (LA & LBL & er & MO) saved.
  pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
  change (shz0 psegsAUS m1 (ac_sp F - ARM_STACK_A) ARM_STACK_A) in SZ.
  pose proof ctx as (align & lo & depth & stack & high & _ & _ & htop & _). pose proof (@ATOP_lo rc).
  unfold ARM_STACK_A, SAU_DS_FRAME, ATOP_MIN in *.
  split;[apply (proj1 (ABytes.rw_cells_app psegsAUS m1 (sp + -64) [C8 (wz 0)] _)) in saved;exact (proj1 saved)|]. split;[Z.div_mod_to_equations;lia|].
  split; [right; change (ac_sp G) with (ac_sp F); lia|]. split.
  - eapply A_dkitF.shz_sub; [eapply shz0_shz; [| |exact SZ];lia|lia|lia|lia|lia].
  - split; eapply ExecF.rng_sub; [exact RG|lia|lia|exact RSH| |]; rewrite !shadow_of_div; Z.div_mod_to_equations;lia.
Qed.

Definition found lo mid sv r s' R' ms' : Prop :=
  exists m1, munch [(sp + -64,sp)] m m1 /\ wmono psegsAUS m m1 /\ save m1 (wz 0) /\
    dframeA F FB lo mid sv m1 /\ dfkA FB m1 /\ presFA AI G (winArmSAU F FB) m m1 /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
    hgetN_siteSA.hgetN_postSA LR HP AI G (sp + -64) DslZlib.K_INF d s c m1 (sp + -64) (wz 0)
      (wz A_wantinfWA.A_WI_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz hn) s1 (wz (V_A F)) s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc r s' R' ms'.

Theorem lookup lo mid sv : actx_okA F -> ac_sp F = sp + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) -> length sv = 13%nat ->
  fpA F R -> MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
  d_pc d <= d_fe d -> 0 < zlength (d_prog d) -> zu64 hn ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (dsl_hget DslZlib.Lz DslZlib.K_INF d) s (found lo mid sv)
    (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz (V_A F)) (wz hn) a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx top fake length fp inv frame fk pc prog hn_ok.
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof inv as (LA & LBL & er & mo).
  pose proof mo as (vat & (_ & _ & vpc & _) & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stk0 & _ & rt & _).
  pose proof ctx as (align & lo0 & depth & height & high & _ & _ & htop & _ & _ & _ & _ & _ & _ & vrng & vimg & _).
  pose proof fp as (stkr & _ & imgr & _).
  pose proof (@ATOP_lo rc) as al. pose proof (@ATOP_hi rc) as ah.
  assert (vt : V_A F + SAU_V_SIZE <= ATOP) by (change (V_A G + SAU_V_SIZE <= ATOP); eapply A_sitesA.zV_top; [exact site|exact heap]).
  unfold ARM_STACK_A, SAU_DS_FRAME in depth,top.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  eapply (A_wantinfWA.wi_enterA R ra (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc sp (V_A F) hn (ac_lo F));
   first [exact hn_ok|exact lo0|solve [lia]|exact imgr|exact mi|exact (proj1 rt)|solve [unfold zu64,SAU_V_SIZE in *;lia]
         |solve [eapply ExecF.rng_sub'; [exact stkr|lia]]
         |solve [eapply (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stk0 ltac:(lia))) ]|idtac].
  intros m1 moved wm mi1 st1 saved shbase. apply ExecF.evtF_done.
  assert (vat1 : VAT psegsAUS m1 (V_A F) c).
  { unfold VAT in vat |- *. eapply ASpPresSAU.rw_cells_munchD; [exact vat|exact moved|]. rewrite vcells_size.
    cbn [disjoint_from]. change VSIZE with SAU_V_SIZE. split;[left;lia|constructor]. }
  assert (same : set_pc c (d_pc d) = c) by (rewrite <- vpc;destruct c; reflexivity).
  assert (samem : sd_pc d (d_pc d) = d) by (destruct d;reflexivity).
  assert (vt1 : VAT psegsAUS m1 (V_A F) (set_pc c (d_pc d))) by now rewrite same.
  assert (wide : munch (LocalCursorA.writes F 64) m m1).
  { intros x outside'. apply moved. cbn [LocalCursorA.writes outside] in *. tauto. }
  pose proof (LocalCursorA.advance LR HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
    ltac:(DriverAstrCallsAU.operation_frame) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell])
    F FB R d s m m1 c sv lo mid (d_pc d) 64 ctx top fake length inv frame fk ltac:(lia) ltac:(lia) vt1 wide wm mi1) as (inv1 & frame1 & fk1 & kept).
  rewrite same, samem in inv1.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (DriverAstrCallsAU.get_handle G R d s m1 c DslZlib.K_INF (sp + -64) (sp + -64) (wz 0));
      first [exact site|exact fp|exact inv1|exact prog|solve [cbn;tauto]|apply (cell m1 ctx top fp inv1 saved)
        |change (ac_sp G) with (ac_sp F);unfold hgetN_siteSA.HGETN_DEPTH_SA,ARM_STACK_A,SAU_DS_FRAME in *;lia].
  - intros r s' R' ms' (fp' & post). exists m1. repeat first [assumption|split;[assumption|]].
Qed.
End Lookup.
