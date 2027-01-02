(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA SASpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA ShadowKitA ZGrantKitSA AFpZoneSA NewStreamStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require NewStreamSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateNewCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section NewStream.
Context {rc : runConstT}.
Variables (resv : list (Z*Z)) (F : actxA) (FB : Z) (R : ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc).
Variables (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
Definition post (r : bool*DS) (s' : PStateA) (R' : ExecF.footprint) (ms' : machine_state) :=
  let '(ok,d') := r in
  exists (y5 y6 y7 a0 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 s1 a0 y11 y12 y13 y14 y15 y16 y17
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) FR (ret_pc ra) fc None m' (seg_rom psegsAS) /\
    AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\ dinv d' /\ mfSA 0 d d' /\
    (forall B cs, rw_cells psegsAS m B cs -> sp<=B -> B+Z.of_nat (cells_size cs)<=2^47 -> rw_cells psegsAS m' B cs) /\
    presFA AI G (winVA G) m m' /\
    if ok then exists p A LA LBL er HA,
      d'=ZGrantKitSA.zgrantSA d p 128 /\ a0=wz (A+16) /\ ABase.ablock_range A 128 /\
      rw_cells psegsAS m' (A+16) A_i2wStmt.fresh_zstreamA /\ LibRepFullA.librepFullAH HA m' d (pws c) LA LBL /\
      MemInvAo (LibRepFullA.librepFullAH HA) HP AI G R' d' s' m' (VmCells.set_arena c A (mv_live c+128)) ((p,A,128)::LA) LBL er
    else d'=d /\ a0=wz 0 /\ MemInvAc LR HP AI G R' d' s' m' c.
Theorem call : actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> ABase.ablk FB (FB+1024) -> fpA F R ->
  MemInvAc LR HP AI G R d s m c -> AMalloc_iface.aresv_ok (ac_L F) resv -> dinv d -> bv_unsigned ra mod 2=0 ->
  ImplA.implMDA R (dsl_zalloc (amallocD resv) DslZlib.Lz (Z.to_N 112) d) s post
    (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAS.f_new_stream) fc None m (seg_rom psegsAS)).
Proof.
  intros ctx top fake fp closed reserved di even. pose proof closed as (LA & LBL & er & inv).
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof inv as (_ & _ & _ & _ & _ & _ & lib & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _ & _ & shadow & _).
  pose proof ctx as (align & low & depth & height & high & _). unfold ARM_STACK_A, SA_DS_FRAME in top,depth.
  eapply ImplAKit.implMDA_mono.
  - eapply (InflateNewCallA.new_stream_call resv G R d s m c LA LBL er sp);
      first [exact site|exact fp|exact inv|exact reserved|exact even|idtac].
    + exact (LibRepA.ll_fa_readyA _ _ LibRepFullA.lib_lawsA_full _ _ _ _ _ lib).
    + apply (proj1 (stk_split psegsAS m (ac_lo F) sp (ac_sp F) stack ltac:(lia))).
    + change (ac_lo F+(16+A_zallocA.ZALLOC_STACK_A)<=sp). unfold A_zallocA.ZALLOC_STACK_A,ABase.AMALLOC_STACK;lia.
    + change (sp<=ac_sp F-32);lia.
    + Z.div_mod_to_equations;lia.
    + change (stk_shz0 psegsAS m sp (16+A_zallocA.ZALLOC_STACK_A)). unfold stk_shz0 in *.
      eapply (ShadowKitA.shz0_sub psegsAS m (ac_sp F-ARM_STACK_A) ARM_STACK_A);[| | | | |exact shadow];
        unfold ARM_STACK_A,A_zallocA.ZALLOC_STACK_A,ABase.AMALLOC_STACK;lia.
  - intros [ok d'] s' R' ms' (le & y5 & y6 & y7 & a0 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & common & hull & branch).
    pose proof (AFpZone.fpk_of_le (ac_L F) _ _ le) as grown.
    assert (fp':fpA F R') by (change (fpA G R');eapply AFpZoneSA.fpA_fpk_minvc;[exact site|exact closed|exact grown|exact fp]).
    pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & above & pres & _).
    pose proof (vw_cur _ (di_wf _ di)) as cur.
    unfold post. exists y5,y6,y7,a0,y11,y12,y13,y14,y15,y16,y17,y28,y29,y30,y31,m'.
    split;[reflexivity|]. split;[exact grown|]. split;[exact fp'|]. destruct ok.
    + destruct branch as (p & A & -> & -> & block & live & vat & rel & wf & chain & scratch & heap & original & fresh & _).
      destruct (NewStreamStateA.granted G d s s' R R' m m' c LA LBL er sp site inv le hull common p A vat rel wf chain scratch heap original) as (HA & origin & opened).
      split;[apply ZGrantKitSA.zgrantSA_dinv;[exact di|lia|exact live]|]. split;[apply FilingModel.granted;lia|].
      split;[exact above|]. split;[exact pres|]. exists p,A,LA,LBL,er,HA.
      repeat first [reflexivity|exact block|exact fresh|exact origin|exact opened|split].
    + destruct branch as (-> & -> & vat & chain & scratch & heap & original).
      pose proof (NewStreamStateA.refused G d s s' R R' m m' c LA LBL er sp site inv le hull common vat chain scratch heap original) as reopened.
      split;[exact di|]. split;[apply mf_reflA;lia|]. split;[exact above|]. split;[exact pres|].
      split;[reflexivity|]. split;[reflexivity|]. apply MemInvAc_iff;now exists LA,LBL,er.
Qed.
End NewStream.
