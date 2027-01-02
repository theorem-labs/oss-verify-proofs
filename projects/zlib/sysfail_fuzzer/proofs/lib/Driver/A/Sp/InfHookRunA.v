(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require InfReturnsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA InfChoiceStateA InfInitRunA A_wantinfWA A_zsiteSA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

#[local] Abbreviation AI := AInstanceFSA.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamHookStateA.
Section Hooks.
Context {rc : runConstT}.
Variables (F : actxA) (FB : Z) (R : footprint) (d before : DS) (s : PStateA) (m : mem) (c : vmc).
Variables (p : aptrA) (A : Z) (LA LBL : list ablk3) (er : word) (HA : Z -> option Z).
Variables (ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR:bvmap 5 word) (fc:bv 32) (hn:Z).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation head := ((p,A,128)::LA).
#[local] Abbreviation fixed := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullAH HA).
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Definition entry := MS (mkR ra (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz hn) s1 (wz q) a1 a2 a3 a4 a5 a6 a7
  (wz V) s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_wantinfWA.A_WI_RET_ZALLOC)) fc None m (seg_rom psegsAS).
Definition ready m' := fixed m' before (pws c) LA LBL /\ MemInvAo fixed hp AI G R d s m' c head LBL er /\
  rw_cells psegsAS m' q OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_i2wStmt.fresh_zstreamA /\ presFA AI G (fun _ => False) m m' /\ munch [(q+64,q+88)] m m' /\ wmono psegsAS m m'.
Theorem run (Q:machine_state->Prop) : actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
  MemInvAo fixed hp AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
  d_arena d=(p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
  rw_cells psegsAS m q [CB 112 (repeat (Z_to_bv 8 0) 112)] -> zu64 hn ->
  (forall m' z10 z11 z12, ready m' -> evtF psegsAS R Q
   (MS (mkR ra (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz hn) (wz q) z10 z11 z12 a3 a4 a5 a6 a7
    (wz V) s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_wantinfWA.A_WI_CHOICE) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS R Q entry.
Proof.
  intros ctx top fake fp inv origin arena dh dt blocks raw nok cont.
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof inv as (vat & _ & _ & _ & _ & heap & lib & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
  pose proof (StreamAreaA.geometry G R s m p A LA LBL heap) as (band & pos & align & _ & _ & _ & qr & sr & shadow).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_fa_readyA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsAH_full HA) _ _ _ _ _ origin) as hooks.
  pose proof (rw_cells_split_CB psegsAS m q [] 112 (repeat (Z_to_bv 8 0) 112) [] [64;8;8;8;24]%nat) as split0.
  cbn [app] in split0. specialize (split0 raw eq_refl).
  pose proof ctx as (_ & floor & depth & height & ceil & _ & _ & stktop & _). unfold ARM_STACK_A in depth. unfold SA_DS_FRAME in top.
  pose proof fp as (stkr & _ & img & _). pose proof (@ATOP_lo rc) as low. pose proof (@ATOP_hi rc) as high.
  assert (vlow : 0<=V) by (destruct ctx as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & base & _);change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi<=V) in base;assert (0<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi) by (vm_compute;discriminate);lia).
  assert (vtop : V+SA_V_SIZE<=ATOP) by (change (V_A G+SA_V_SIZE<=ATOP);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zV_topSA;[exact site|exact heap]).
  unfold entry. replace (ret_pc (wz A_wantinfWA.A_WI_RET_ZALLOC)) with (wz A_wantinfWA.A_WI_RET_ZALLOC) by (apply bv_eq;vm_compute;reflexivity).
  eapply InfReturnsA.wi_hooksA with (q:=q) (lo:=ac_lo F);
    first [assumption|solve [lia]|solve [unfold zu64,SA_V_SIZE;lia]|solve [eapply rng_sub';[exact stkr|lia]]|idtac].
  - exact split0.
  -
  intros m' z10 z11 z12 mu mono mi' fresh.
  destruct (StreamHookStateA.keep G R s d before m m' c p A LA LBL er HA site inv origin arena dh dt blocks mu mono mi') as (origin' & inv' & pres).
  apply cont. unfold ready. repeat first [assumption|split;[assumption|]].
Qed.
End Hooks.
