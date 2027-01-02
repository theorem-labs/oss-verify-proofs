(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step RunConst Arr Cells Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenModeMemoryAU GzipOpenScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module RT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module MM := GzipOpenModeMemoryAU.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
Definition writes F fb j (iv:Z*Z) :=
  fst iv<=snd iv /\ ((V_A F<=fst iv /\ snd iv<=V_A F+SAU_V_SIZE) \/
  (ac_lo F+4096<=fst iv /\ snd iv<=ac_s1 F) \/ (ac_s1 F+104<=fst iv /\ snd iv<=ac_s1 F+120) \/
  (fb+8*j<=fst iv /\ snd iv<=fb+8*j+16) \/ (shadow_of fb+j<=fst iv /\ snd iv<=shadow_of fb+j+2)).
Section ModeFrame.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (F:actxA) (fb j:Z) (W:list (Z*Z)) (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SAU_DS_FRAME)
  (fake:B.ablk fb (fb+1024)) (index:j=96 \/ j=100) (written:Forall (writes F fb j) W).
Lemma classified : Forall (MM.window F fb) W /\ Forall (GzipOpenScopeAU.mode_writes F fb j) W.
Proof.
  pose proof ok as (_ & floor & room & _). split;eapply Forall_impl;[|exact written| |exact written].
  all: intros [l h] (ordered & loc);unfold writes in loc;cbn [fst snd] in *.
  all: unfold MM.window,GzipOpenScopeAU.mode_writes,LK.slot_winA;cbn [fst snd].
  all: unfold ARM_STACK_A,SAU_DS_FRAME,SAU_DS_LOC,SAU_DS_FKN in *;lia.
Qed.
Lemma below : V_A F+SAU_V_SIZE<=ac_lo F /\ fb+1024<=ac_lo F /\ shadow_of fb+108<=ac_lo F.
Proof.
  pose proof ok as (_ & floor & _ & _ & _ & _ & _ & _ & _ & all & (cf & hit & size) & _).
  pose proof (all _ hit) as mapped. cbn [B.ab_addr B.ab_size] in mapped.
  pose proof (B.ablk_lin _ _ mapped) as (_ & _ & top & _). pose proof (LK.slot_bandsA fb fake) as limits.
  unfold V_A in *. lia.
Qed.
Lemma apart a k : ac_s1 F<=a -> (a+k<=ac_s1 F+104 \/ ac_s1 F+120<=a) -> disjoint_from W a k.
Proof.
  intros low mid. pose proof ok as (_ & floor & space & _). pose proof below as (vm & buf & red).
  eapply LK.disj_of_forallLK;[exact written|]. intros [l h] (_ & loc);cbn [fst snd] in *.
  unfold SAU_DS_FRAME,ARM_STACK_A in *;lia.
Qed.
Lemma high m mx : munch W m mx -> wmono psegsAUS m mx -> forall x,ac_sp F<=x<2^47 -> RT.rd_keep psegsAUS m mx x.
Proof.
  intros mu wm x hx. pose proof ok as (_ & floor & room & _). pose proof (@ATOP_lo rc).
  assert (a:0<=x<2^64) by (unfold ATOP_MIN,ARM_STACK_A in *;lia).
  assert (eq:mx (wa x)=m (wa x)) by (apply mu;rewrite wa_unsigned by exact a;eapply disjoint_outside;[apply (apart x 1);unfold SAU_DS_FRAME in *;lia|lia]).
  split;[unfold mrd;rewrite eq;reflexivity|apply wm].
Qed.
#[local] Abbreviation head lo := [CB 96 lo;C8 (wz fb)].
Lemma restore m mx lo mid sv : length sv=13%nat -> dframeA F fb lo mid sv m -> munch W m mx ->
  wmono psegsAUS m mx -> stk psegsAUS mx (ac_lo F) (ac_sp F) -> exists middle,dframeA F fb lo middle sv mx.
Proof.
  intros count orig mu wm memory. pose proof ok as (_ & floor & space & _). unfold dframeA in *.
  change (rw_cells psegsAUS m (ac_s1 F) (head lo++[CB 16 mid]++map C8 sv)) in orig.
  apply Startup_kit.rw_cells_app in orig as [front rest]. change (Z.of_nat (cells_size (head lo))) with 104 in rest.
  apply Startup_kit.rw_cells_app in rest as [_ tail]. change (Z.of_nat (cells_size [CB 16 mid])) with 16 in tail.
  assert (upper:ac_lo F<=ac_s1 F+104<=ac_s1 F+120 /\ ac_s1 F+120<=ac_sp F) by (unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
  destruct (stk_split psegsAUS mx _ (ac_s1 F+120) _ memory ltac:(lia)) as [stk0 _].
  destruct (stk_carve psegsAUS mx _ (ac_s1 F+120) 16 stk0 ltac:(cbn;lia)) as (_ & inner & new).
  replace (ac_s1 F+120-Z.of_nat 16) with (ac_s1 F+104) in new by lia. exists inner.
  change (rw_cells psegsAUS mx (ac_s1 F) (head lo++[CB 16 inner]++map C8 sv)). apply Startup_kit.rw_cells_app. split.
  - eapply rw_cells_transport;[exact front|exact mu|exact wm|]. apply apart;[lia|left;change (Z.of_nat (cells_size (head lo))) with 104;lia].
  - change (Z.of_nat (cells_size (head lo))) with 104. apply Startup_kit.rw_cells_app. split;[exact new|].
    change (Z.of_nat (cells_size [CB 16 inner])) with 16. eapply rw_cells_transport;[exact tail|exact mu|exact wm|].
    apply apart;[lia|right;lia].
Qed.
Lemma capture R d s m mx c la lbl err q lo mid sv buffer : fb mod 64=0 -> length sv=13%nat -> fpA F R ->
  Inv.MemInvAo Full.librepFullA HP AI (arm_ctxA F fb) R d s m c la lbl err -> dframeA F fb lo mid sv m -> dfkA fb m ->
  munch W m mx -> wmono psegsAUS m mx -> d_pc d<=q<=d_fe d -> dinv d -> mem_inv psegsAUS mx ->
  VAT psegsAUS mx (V_A F) (set_pc c q) -> rw_cells psegsAUS mx (fb+8*j) [CB 16 buffer] ->
  rw_cells psegsAUS mx (shadow_of fb+j) [C1 (Z_to_bv 8 0);C1 (Z_to_bv 8 0)] ->
  Inv.MemInvAo Full.librepFullA HP AI (arm_ctxA F fb) R (sd_pc d q) s mx (set_pc c q) la lbl err /\
  LK.arm_slotA Full.librepFullA HP AI F fb R (sd_pc d q) s mx (set_pc c q) sv (8*j) j [CB 16 buffer] [Z_to_bv 8 0;Z_to_bv 8 0] /\
  presFA AI (arm_ctxA F fb) (winArmSAU F fb) m mx /\ dinv (sd_pc d q) /\ mfSA 0 d (sd_pc d q).
Proof.
  intros alg len fp old frame fk mu wm pc di good vm buf shade. destruct classified as [inside located].
  destruct (MM.close F fb R d s m mx c la lbl err ok fake alg old W inside mu wm q pc di good vm) as (inv & pres & di' & model).
  pose proof inv as physical. do 17 (destruct physical as [_ physical]);destruct physical as [stk' _].
  destruct (restore m mx lo mid sv len frame mu wm stk') as [middle frame'].
  assert (app:amem_rng (V_A F) SAU_V_SIZE) by (unfold actx_okA in ok;tauto).
  split;[exact inv|]. split;[|exact (conj pres (conj di' model))].
  eapply (GzipOpenScopeAU.from_writes Full.librepFullA F fb R (sd_pc d q) s m mx (set_pc c q) sv j buffer W);
    first [eassumption|exists la,lbl,err;exact inv|exists lo,middle;exact frame'].
Qed.
End ModeFrame.
