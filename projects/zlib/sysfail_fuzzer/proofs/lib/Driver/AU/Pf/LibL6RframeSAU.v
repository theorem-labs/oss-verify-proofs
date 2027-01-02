(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsA RtCellsHeapA CalleeF6a Callee6a Segs6a CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU TrampSysStmt2SAU F_tramp_sysm_reset PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA RelroLawsAS ASpKitSAU ASpKitFSAU ASpPresSAU ShadowKitA ArmKeepKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SAU_fr_R.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LibL6RpreSAU SAU_tr_regs.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation ablkA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
#[local] Abbreviation EQ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.eqon.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation fresh_vmcSAU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.fresh_vmcSAU.
#[local] Abbreviation rpre_wsSAU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.rpre_wsSAU.

 
 
 
Definition set_repSAU (s : trslotsSAU) (rep : Z) : trslotsSAU :=
  TRSSAU (ta_vp96 s) (ta_nvh s) (ta_vp80 s) (ta_fr s) (ta_fkr s) (ta_shv s) (ta_any_failed s) (ta_fmt_snap s)
         (ta_fmt_allocs s) (ta_cfg s) (ta_ihdr s) (ta_vpc s) (ta_step_max s) (ta_terse s) (ta_repeats s) (ta_pay s)
         (ta_pay_len s) (ta_rng s) (ta_rep_last s) (ta_cfg_len s) (ta_vp104 s) (ta_vp88 s) (ta_line s) (ta_fmt_short s)
         (ta_varena s) (ta_scw s) (ta_scd s) (ta_sco s) (ta_sci s) (ta_str_trunc s) rep (ta_fnvp s) (ta_fnvb s).

Lemma set_repSAU_rep : forall s rep, ta_rep (set_repSAU s rep) = rep.
Proof. intros. reflexivity. Qed.

Lemma set_repSAU_inv : forall F K s rep, slots_invSAU F K s -> slots_invSAU F K (set_repSAU s rep).
Proof. intros F K s rep H. exact H. Qed.

Lemma set_repSAU_flags : forall s rep af, flags_slotsSAU s af -> flags_slotsSAU (set_repSAU s rep) af.
Proof. intros s rep af H. exact H. Qed.

 


 
Lemma eqon_munchL6 : forall {rc : runConstT} W (m m' : mem) x, munch W m m' -> wmono psegsAUS m m' ->
  0 <= x < 2^64 -> outside W x -> EQ m m' x.
Proof. intros rc W m m' x MU WM Hx O. split; [apply MU; rewrite Mem.wa_unsigned by lia; exact O| apply WM]. Qed.

Lemma eqon_shadow_spanL6 : forall {rc : runConstT} (m m' : mem) lo hi, 0 <= lo -> lo mod 8 = 0 ->
  (forall a', lo <= a' < hi -> EQ m m' (shadow_of a')) ->
  forall x, shadow_of lo <= x < shadow_of lo + (hi - lo) / 8 -> EQ m m' x.
Proof.
  intros rc m m' lo hi L0 L8 E x Hx.
  unfold shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  assert (SX : SHB <= x) by (pose proof (Z.div_pos lo 8 L0 ltac:(lia)); lia).
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shadow_of_granule x SX). apply E. Z.div_mod_to_equations. lia.
Qed.

Lemma shadow_span_inL6 : forall lo hi P len, 0 <= lo -> lo mod 8 = 0 -> (hi - lo) mod 8 = 0 -> lo <= P -> 0 < len ->
  P + len <= hi -> forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) ->
  shadow_of lo <= a < shadow_of lo + (hi - lo) / 8.
Proof.
  intros lo hi P len L0 L8 H8 LP LN PH a Ha. unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  change (2 ^ 3) with 8 in *. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma cb_size_4096L6 : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_32769L6 : forall l, Z.of_nat (cells_size [CB 32769 l]) = 32769.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_65536L6 : forall l, Z.of_nat (cells_size [CB 65536 l]) = 65536.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_40001L6 : forall l, Z.of_nat (cells_size [CB 40001 l]) = 40001.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_32768L6 : forall l, Z.of_nat (cells_size [CB 32768 l]) = 32768.
Proof. intros l. reflexivity. Qed.

Local Ltac zsz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.
Local Ltac zszin H := repeat match type of H with
  | context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v in H
  end.

 
Lemma sys_cells_eqonL6 : forall {rc : runConstT} (m m' : mem) s,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m s ->
  (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= x
             < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent -> EQ m m' x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' s.
Proof.
  intros rc m m' s SC OUT.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_cells in *.
  destruct SC as (H1 & H2 & H3 & H4 & (j & H5) & WF).
  pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
  assert (K : forall A cs, rw_cells psegsAUS m A cs ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= A ->
                A + Z.of_nat (cells_size cs) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent ->
                rw_cells psegsAUS m' A cs).
  { intros A cs H LO HI. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact H|].
    intros x Hx. apply OUT. lia. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.FBYTES, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - apply K; [exact H1| lia|]. cbn [cells_size csize]. lia.
  - apply K; [exact H2| lia|]. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app. cbn [cells_size csize].
    rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app,
      ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_mapC4A,
      ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_descA, ?L4, ?L5, ?L6, ?L2.
    unfold SysState.NFD. cbn. lia.
  - apply K; [exact H3| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A.
    match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
      replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
  - apply K; [exact H4| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A.
    match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
      replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
  - exists j. apply K; [exact H5| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A.
    match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
      replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
  - exact WF.
Qed.

 
Lemma seed_ofSAU_eq : forall c1, 0 <= c1 < 256 -> seed_ofSAU c1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslRun.seed_of c1.
Proof.
  intros c1 H.
  assert (EX : SAU_RNG_XOR = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslRun.seed_of 0) by (vm_compute; reflexivity).
  unfold seed_ofSAU. rewrite EX. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslRun.seed_of. cbv zeta.
  match goal with |- context [Z.eqb (Z.lxor ?K c1) 0] => destruct (Z.eqb_spec (Z.lxor K c1) 0) as [E|E] end.
  - apply (proj1 (Z.lxor_eq_0_iff _ _)) in E. rewrite <- E in H. lia.
  - f_equal; try (vm_compute; reflexivity).
Qed.

 
Lemma fresh_vmcSAU_wf : forall s cfgp ab,
  0 <= ta_pay s < 2^64 -> 0 <= ta_pay_len s < 2^64 -> 0 <= cfgp < 2^64 -> 0 <= ta_cfg_len s < 2^64 ->
  0 <= ta_repeats s < 2^32 -> 0 <= ta_terse s < 2^31 -> 0 <= ta_step_max s < 2^64 ->
  0 <= ta_fnvb s < 2^64 -> 0 <= ta_rng s < 2^64 -> 0 <= ab < 2^32 ->
  vmc_wf (fresh_vmcSAU s cfgp ab).
Proof.
  intros s cfgp ab P1 P2 P3 P4 P5 P6 P7 P8 P9 P10.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.fresh_vmcSAU. split; cbn; unfold zu64, zu32, zi31; try lia.
  all: try apply repeat_length.
  all: repeat (constructor; [unfold hzero, h_wf, zi31, zu64; lia|]); try constructor.
Qed.

 
Lemma slots_splitSAU : forall {rc : runConstT} (m : mem) A s,
  rw_cells psegsAUS m A (slotsSAU_cells s) ->
  rw_cells psegsAUS m A (firstn 30 (slotsSAU_cells s)) /\ rw_cells psegsAUS m (A + 240) [C8 (wz (ta_rep s))]
  /\ rw_cells psegsAUS m (A + 248) (skipn 31 (slotsSAU_cells s)).
Proof.
  intros rc m A s H.
  replace (slotsSAU_cells s) with (firstn 30 (slotsSAU_cells s) ++ [C8 (wz (ta_rep s))] ++ skipn 31 (slotsSAU_cells s))
    in H by reflexivity.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in H. destruct H as [H1 H2].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in H2. destruct H2 as [H2 H3].
  assert (Z30 : Z.of_nat (cells_size (firstn 30 (slotsSAU_cells s))) = 240) by reflexivity.
  assert (Z8 : Z.of_nat (cells_size [C8 (wz (ta_rep s))]) = 8) by reflexivity.
  rewrite Z30 in H2, H3. rewrite Z8 in H3. replace (A + 240 + 8) with (A + 248) in H3 by lia.
  split; [exact H1| split; [exact H2| exact H3]].
Qed.

 
Lemma slots_join_repSAU : forall {rc : runConstT} (m : mem) A s rep,
  rw_cells psegsAUS m A (firstn 30 (slotsSAU_cells s)) -> rw_cells psegsAUS m (A + 240) [C8 (wz rep)] ->
  rw_cells psegsAUS m (A + 248) (skipn 31 (slotsSAU_cells s)) ->
  rw_cells psegsAUS m A (slotsSAU_cells (set_repSAU s rep)).
Proof.
  intros rc m A s rep H1 H2 H3.
  replace (slotsSAU_cells (set_repSAU s rep)) with (firstn 30 (slotsSAU_cells s) ++ [C8 (wz rep)] ++ skipn 31 (slotsSAU_cells s))
    by reflexivity.
  assert (Z30 : Z.of_nat (cells_size (firstn 30 (slotsSAU_cells s))) = 240) by reflexivity.
  assert (Z8 : Z.of_nat (cells_size [C8 (wz rep)]) = 8) by reflexivity.
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app _ _ _ _ _)). split; [exact H1|].
  rewrite Z30. apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app _ _ _ _ _)).
  split; [exact H2|]. rewrite Z8. replace (A + 240 + 8) with (A + 248) by lia. exact H3.
Qed.

 
Lemma v_region_splitL6 : forall {rc : runConstT} (m : mem) A cs, rw_cells psegsAUS m A cs -> cells_size cs = 648%nat ->
  exists j0 j1, rw_cells psegsAUS m A [CB 16 j0; CB 632 j1].
Proof.
  intros rc m A cs H S.
  assert (L : length (cells_bytes cs) = 648%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  exists (firstn 16 (cells_bytes cs)), (skipn 16 (cells_bytes cs)).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast;
    [exact H| cbn; rewrite length_firstn, length_skipn; repeat split; lia| | cbn; rewrite S; reflexivity].
  cbn [cells_bytes cbytes app]. rewrite app_nil_r. apply firstn_skipn.
Qed.



Lemma penvA_m_munch_ihL6 : forall {rc : runConstT} (W : list (Z * Z)) (m m' : mem),
  (forall A n, AddrAUS.img_lo <= A -> A + n <= AddrAUS.img_hi -> 0 <= n ->
     (A + n <= AddrAUS.d_ihdr \/ AddrAUS.d_ihdr + 48 <= A) -> disjoint_from W A n) ->
  (forall A n, SHB <= A -> A + n <= SHB + AddrAUS.img_hi / 8 -> 0 <= n -> disjoint_from W A n) ->
  munch W m m' -> wmono psegsAUS m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m'.
Proof.
  intros rc W m m' DI DL MU WM.
  assert (TX : AddrAUS.sec_text_lo <= AddrAUS.d_ihdr) by (apply Z.leb_le; vm_compute; reflexivity).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m.
  intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
  split; [| split; [| split]].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe.
    repeat split; apply DI; try lia;
      first [ left; apply Z.leb_le; vm_compute; reflexivity | right; apply Z.leb_le; vm_compute; reflexivity ].
  - exists can.
    split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
      cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard];
      apply DI; try lia;
      first [ left; apply Z.leb_le; vm_compute; reflexivity | right; apply Z.leb_le; vm_compute; reflexivity ].
  - split; [| exact LT].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
      with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in exact v).
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
      with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in exact v).
    apply DL; unfold SHB; pose proof (div8_bounds AddrAUS.img_hi); lia.
  - eapply Forall_impl; [| exact STRS]. intros [a str] (B & FBz & A1 & A2 & U & AW). cbn [fst snd] in *.
    split; [| split; [exact FBz| split; [exact A1| split; [exact A2| split]]]].
    + eapply bytes_at_transport; [exact B| exact MU|].
      rewrite length_app. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_map.
      cbn [length]. unfold zlength in *. apply DI; lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      apply DL; unfold SHB, zlength in *; Z.div_mod_to_equations; lia.
    + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
      exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
Qed.



Lemma penvA_m_munch_sysL6 : forall {rc : runConstT} (W : list (Z * Z)) (m m' : mem),
  (forall A n, AddrAUS.img_lo <= A -> A + n <= AddrAUS.img_hi -> 0 <= n ->
     (A + n <= AddrAUS.d_fabsent - 1054208 \/ AddrAUS.d_fabsent + 1624 <= A) -> disjoint_from W A n) ->
  (forall A n, SHB <= A -> A + n <= SHB + AddrAUS.img_hi / 8 -> 0 <= n -> disjoint_from W A n) ->
  munch W m m' -> wmono psegsAUS m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m'.
Proof.
  intros rc W m m' DI DL MU WM.
  assert (TX : AddrAUS.sec_text_lo <= AddrAUS.d_fabsent - 1054208) by (apply Z.leb_le; vm_compute; reflexivity).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m.
  intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
  split; [| split; [| split]].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe.
    repeat split; apply DI; try lia;
      first [ left; apply Z.leb_le; vm_compute; reflexivity | right; apply Z.leb_le; vm_compute; reflexivity ].
  - exists can.
    split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
      cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard];
      apply DI; try lia;
      first [ left; apply Z.leb_le; vm_compute; reflexivity | right; apply Z.leb_le; vm_compute; reflexivity ].
  - split; [| exact LT].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
      with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in exact v).
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
      with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in exact v).
    apply DL; unfold SHB; pose proof (div8_bounds AddrAUS.img_hi); lia.
  - eapply Forall_impl; [| exact STRS]. intros [a str] (B & FBz & A1 & A2 & U & AW). cbn [fst snd] in *.
    split; [| split; [exact FBz| split; [exact A1| split; [exact A2| split]]]].
    + eapply bytes_at_transport; [exact B| exact MU|].
      rewrite length_app. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_map.
      cbn [length]. unfold zlength in *. apply DI; lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      apply DL; unfold SHB, zlength in *; Z.div_mod_to_equations; lia.
    + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
      exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
Qed.

 
 
 
Section FrRL6.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m -> (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) -> glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis LR_HP_NONE : hp None 0.

  Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
  Local Ltac uws := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.rpre_wsSAU.
   
  Local Ltac koR KO := apply KO; [lia| uws; cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia].

  

  Lemma vm_rel_freshSAU : forall {St : Type} (tgt : DslRunD.DslTargetD St aptrA zt zobj) F K s out sch ab ac bl t,
    DslRunD.dtD_limits tgt = DslZlib.Lz -> slots_invSAU F K s -> 0 <= nth 1 (k_cfg K) 0 < 256 ->
    vm_rel hp (ac_pay F) (ac_cfg F)
      (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K) out sch ab ac bl t)
      (fresh_vmcSAU s (ac_cfg F) ab).
  Proof.
    intros St tgt F K s out sch ab ac bl t HL SLI HC.
    destruct SLI as (SCX & EPLEN & ECL & EREP & ERL & ETER & ESM & ERNG).
    destruct SCX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EPAY & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EFNVB).
    unfold vm_rel, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.fresh_vmcSAU, DslRunD.fresh_dstate. rewrite HL. cbn.
    rewrite ?EPAY, ?EPLEN, ?ECL, ?EREP, ?ETER, ?ESM, ?ERNG, ?EFNVB.
    repeat split; try reflexivity; try exact LR_HP_NONE; try lia.
    all: apply seed_ofSAU_eq; exact HC.
  Qed.

  

  Lemma base_keepSAU : forall F K SPE RNG RNG' (d : DS) st st' (m m' : mem),
    spctx_okSAU F K SPE -> BaseSAU F RNG d st m ->
    (forall x, ac_ab F <= x < 2^47 -> EQ m m' x) ->
    (forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAUS.d_sc_in <= x < AddrAUS.d_sc_win + 8) ->
                  ~ (AddrAUS.d_ihdr <= x < AddrAUS.d_ihdr + 48) -> EQ m m' x) ->
    (forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> EQ m m' x) ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
    (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i
               < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG' m' ->
    stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> stk_shw psegsAUS m' (ac_sp F) ARM_STACK_A ->
    psa_so st' = psa_so st ->
    BaseSAU F RNG' d st' m'.
  Proof.
    intros F K SPE RNG RNG' d st st' m m' SOK BASE ES EI EBUF KHI MI' ST' RT' RR' PEN' SZ0' SW' SOE.
    assert (EI' : forall iv x, In iv CI -> fst iv <= x < snd iv -> (x < AddrAUS.d_sc_in \/ AddrAUS.d_sc_win + 8 <= x) ->
                    (x < AddrAUS.d_ihdr \/ AddrAUS.d_ihdr + 48 <= x) -> EQ m m' x)
      by (intros iv x IN Hx HS HI; apply (EI iv x IN Hx); lia).
    pose proof ACI_DSLC as (ivd & INd & Ld & Hd).
    assert (KD : forall A n, A_DSLC_LO <= A -> A + n <= A_DSLC_HI ->
                   (A + n <= AddrAUS.d_sc_in \/ AddrAUS.d_sc_win + 8 <= A) ->
                   (A + n <= AddrAUS.d_ihdr \/ AddrAUS.d_ihdr + 48 <= A) -> forall x, A <= x < A + n -> EQ m m' x).
    { intros A n L1 L2 HS HI x Hx. apply (EI' ivd x INd); lia. }
    destruct BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                      & PEN & EV & SYS & SBUF).
    exists errv.
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A1|];
              intros x Hx; cbn in Hx; apply (KD PAEF_BLOCK 24); unfold A_DSLC_LO, A_DSLC_HI in *; try (unfold PAEF_BLOCK in * ); lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A2|];
              intros x Hx; cbn in Hx; apply (KD PAEF_BLOCK 24); unfold A_DSLC_LO, A_DSLC_HI in *; try (unfold PAEF_BLOCK in * ); lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A3|];
              intros x Hx; cbn in Hx; apply (KD PAEF_BLOCK 24); unfold A_DSLC_LO, A_DSLC_HI in *; try (unfold PAEF_BLOCK in * ); lia|].
      exists rest. split; [exact LRr|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A4|].
      rewrite cb_size_4096L6. intros x Hx. apply (KD PAEF_EXT 4096); unfold A_DSLC_LO, A_DSLC_HI in *; try (unfold PAEF_EXT in * ); lia. }
    split.
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5).
      exists flags, mode, tail, bufbytes.
      pose proof ACI_FILE as (ivf & INf & Lf & Hf). pose proof ACI_BUF as (ivb & INb & Lb & Hb).
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact F1|];
              intros x Hx; zszin Hx; apply (EI' ivf x INf); lia|].
      split; [exact F2|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact F3|];
              intros x Hx; zszin Hx; apply (EI' ivb x INb); lia|].
      split; [exact F4| exact F5]. }
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact PAY|]. intros a Ha.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
      apply (proj1 (EBUF a ltac:(lia))). }
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact CFG|]. intros a Ha.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
      apply (proj1 (EBUF a ltac:(lia))). }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split.
    { pose proof ACI_ERRNO as (ive & INe & Le & He).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact ERR|].
      intros x Hx; cbn in Hx; apply (EI' ive x INe); try (unfold RERRNO_A in * ); lia. }
    split; [split; [apply ACI_GOTSTD; exact RR'| apply ACI_STDC; exact RR']|].
    split; [exact MI'|]. split; [exact ST'|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - pose proof ACI_AUXV as (iva & INa & La & Ha).
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact C1|].
        intros x Hx; cbn in Hx; apply (EI' iva x INa); try (unfold RAUXV_CELL in * ); lia.
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact B1|]. intros a Ha.
        rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact B2|]. intros a Ha.
        rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact RT'|]. split; [exact SZ0'|]. split; [exact SW'|].
    split; [exact (GS_FRAME m m' GLOB KHI)|].
    split; [exact PEN'|].
    split; [exact EV|].
    split.
    { eapply sys_cells_eqonL6; [exact SYS|].
      intros x Hx. apply (EI' ivd x INd); clear - Ld Hd Hx;
        unfold A_DSLC_LO, A_DSLC_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *; lia. }
    { destruct SBUF as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      split; [exists io; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S1|];
              rewrite cb_size_32769L6; intros x Hx; apply (KD AddrAUS.d_sc_io 32769); unfold A_DSLC_LO, A_DSLC_HI; lia|].
      split; [exists fb; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S2|];
              rewrite cb_size_65536L6; intros x Hx; apply (KD AddrAUS.d_sc_file 65536); unfold A_DSLC_LO, A_DSLC_HI; lia|].
      split; [exists sa; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S3|];
              rewrite cb_size_40001L6; intros x Hx; apply (KD AddrAUS.d_sc_astr 40001); unfold A_DSLC_LO, A_DSLC_HI; lia|].
      exists sw; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S4|];
        rewrite cb_size_32768L6; intros x Hx; apply (KD AddrAUS.d_ser_win 32768); unfold A_DSLC_LO, A_DSLC_HI; lia. }
  Qed.

   
  Lemma rpre_presSAU : forall F K SPE RNG (d : DS) st m m',
    spctx_okSAU F K SPE -> RepHeadSAU AI F RNG d st m ->
    munch (rpre_wsSAU (V_A F) (ac_sp F)) m m' -> wmono psegsAUS m m' ->
    presFA AI F (winFSAU F SPE) m m'.
  Proof.
    intros F K SPE RNG d st m m' SP RH MU WM.
    pose proof RH as (_ & _ & _ & HP & _ & _).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSAU F K SPE SP) as TRS. unfold TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in TRS.
    assert (S448 : 448 <= SPE) by lia.
    pose proof (sau_tr_s1_cases SPE S448 SPE16) as (TS & _). rewrite <- ES1 in TS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in FKF, FK5.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    set (LB := map to_ablock (ac_lb F) ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) (ac_fr F) 2048) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
     
    assert (BLB : forall b, In b (ac_lb F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
              /\ (ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr b)).
    { intros b Hb. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      assert (NE : to_ablock (q, A0, n0) <>
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) (ac_fr F) 2048) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    IN FK5' NE) as D. cbn in D.
      split; [exact BK0| lia]. }
    assert (SHW : shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) = shadow_of (ac_sp F)).
    { unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < SHB + 2^44)
      by (intros a' Ha'; rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (SHB8 (ac_sp F) ltac:(lia)) as SBS. pose proof (SHB8 (ac_sp F - 4096) ltac:(lia)) as SBW.
    unfold SHB in SBS, SBW, SHB8.
    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia. uws. cbn [outside].
    unfold aclientA, winFSAU, alib_w in HC. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in HC.
    unfold V_A, SAU_V_OFF in *.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - repeat split; try exact I; lia.
    - destruct (BLB b Hb) as (BKb & DF).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKb.
      clear FKF TS.
      repeat split; try exact I.
      all: lia.
    - pose proof (FKA _ Hb) as FKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKb.
      clear FKF TS.
      repeat split; try exact I.
      all: lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *.
      repeat split; try exact I; lia.
    - assert (A47 : 0 <= a' < 2^47 /\ (ac_sp F <= a' \/ a' + 131072 <= ac_sp F)).
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK. lia. }
      pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_sp F) <= shadow_of a' \/ shadow_of a' + 1 <= shadow_of (ac_sp F - 4096))
        by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      repeat split; try exact I.
      all: lia.
  Qed.

   
  Lemma rpre_closeSAU : forall {St : Type} (tgt : DslRunD.DslTargetD St aptrA zt zobj)
      F K SPE RNG (d : DS) st m m' s sv rep
      (y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x24 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32),
    DslRunD.dtD_limits tgt = DslZlib.Lz ->
    spctx_okSAU F K SPE -> fpA F RNG -> RepHeadSAU AI F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
    d_prog d = k_prog K -> d_cfg d = k_cfg K ->
    vm_wf (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
             (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) ->
    frm0 fc ->
    VAT psegsAUS m' (V_A F) (fresh_vmcSAU s (ac_cfg F) (d_alloc_n d)) ->
    rw_cells psegsAUS m' (ac_sp F + 24) (firstn 30 (slotsSAU_cells s)) ->
    rw_cells psegsAUS m' (ac_sp F + 264) [C8 (wz rep)] ->
    rw_cells psegsAUS m' (ac_sp F + 272) (skipn 31 (slotsSAU_cells s)) ->
    rw_cells psegsAUS m' AddrAUS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    munch (rpre_wsSAU (V_A F) (ac_sp F)) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    stk_shz0 psegsAUS m' (ac_sp F) 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (ac_sp F - 4096) 4096 ->
    exists armed, RentSAU hp AI F K SPE (set_repSAU s rep) sv m RNG SAU_TR_RZ1 8192 0 [] 0 0 0 0 armed
      (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
         (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) st RNG
      (MState.MS (rzregsSAU F SPE SAU_TR_RZ1 8192 y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 (wz (ac_cfg F)) x24 y28 y29 y30 y31) FR
          (wz SAU_DSL_ZALLOC) fc None m' (seg_rom psegsAUS)).
  Proof.
    intros St tgt F K SPE RNG d st m m' s sv rep y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x24 y28 y29 y30 y31 FR fc
      HL SP FP RH SPR SLI DP DCF VMWF FRM VZ SLP' SLR' SLS' IHC' MU WM MI' SZW MP.
    pose proof RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    destruct S0 as ((armed & ARB & ARMC) & FAR & IH & SCI & SCO & SCD & SCW).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & KSM & _ & SP0).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSAU F K SPE SP) as TRS. unfold TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in TRS.
    assert (S448 : 448 <= SPE) by lia.
    pose proof (sau_tr_s1_cases SPE S448 SPE16) as (TS & _). rewrite <- ES1 in TS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in FKF, FK5.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN
                        & EV & SYS & SBUF).
    set (LB := map to_ablock (ac_lb F) ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) (ac_fr F) 2048) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
    assert (FR0 : 0 <= ac_fr F) by lia.
    assert (FR8 : ac_fr F mod 8 = 0) by (Z.div_mod_to_equations; lia).
     
    assert (SHW : shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) = shadow_of (ac_sp F)).
    { unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < SHB + 2^44)
      by (intros a' Ha'; rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    assert (SHM : forall a' b', 0 <= a' -> a' + 8 <= b' -> shadow_of a' + 1 <= shadow_of b')
      by (intros a' b' H1 H2; rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (SHB8 (ac_sp F) ltac:(lia)) as SBS. pose proof (SHB8 (ac_sp F - 4096) ltac:(lia)) as SBW.
    assert (SHW2 : 8 * (shadow_of (ac_sp F - 4096) - SHB) <= ac_sp F - 4096 < 8 * (shadow_of (ac_sp F - 4096) - SHB) + 8)
      by (rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    unfold SHB in SBS, SBW, SHB8, SHW2.
     
    assert (KO : forall x, 0 <= x < 2^64 -> outside (rpre_wsSAU (V_A F) (ac_sp F)) x -> EQ m m' x)
      by (intros x Hx O; exact (eqon_munchL6 _ m m' x MU WM Hx O)).
    assert (KS2 : forall x, ac_sp F + 272 <= x < 2^47 -> EQ m m' x) by (intros x Hx; koR KO).
    assert (KAB : forall x, ac_ab F <= x < 2^47 -> EQ m m' x) by (intros x Hx; apply KS2; lia).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAUS.d_sc_in <= x < AddrAUS.d_sc_win + 8) ->
                   ~ (AddrAUS.d_ihdr <= x < AddrAUS.d_ihdr + 48) -> EQ m m' x).
    { intros iv x IN Hx NS NI. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1. koR KO. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F <= x < V_A F + SAU_V_SIZE) -> EQ m m' x).
    { intros x Hx NV. unfold SAU_V_SIZE in NV. koR KO. }
    assert (BLB : forall b, In b (ac_lb F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
              /\ (ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr b)).
    { intros b Hb. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      assert (NE : to_ablock (q, A0, n0) <>
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) (ac_fr F) 2048) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    IN FK5' NE) as D. cbn in D.
      split; [exact BK0| lia]. }
    assert (KB : forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> EQ m m' x).
    { intros x Hx. destruct (BLB (ac_buf F) INB) as (BKb & DF).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKb.
      clear FKF TS. koR KO. }
    assert (KHS : forall a', ac_sp F <= a' < 2^47 -> EQ m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_sp F) <= shadow_of a') by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      koR KO. }
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> EQ m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      pose proof (SHM a' (ac_sp F - 4096) ltac:(lia) ltac:(lia)) as SM. koR KO. }
    assert (KHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
              m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
      pose proof (SHB8 a ltac:(lia)) as SB.
      pose proof (SHM a (ac_sp F - 4096) ltac:(lia) ltac:(lia)) as SM.
      exact (KO (shadow_of a) ltac:(lia) ltac:(uws; cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia)). }
     
    assert (ST' : stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport; [exact STK| exact MU| exact WM|]. intros x Hx.
      destruct (Z_lt_le_dec x (ac_sp F - 4096)) as [LX|LX].
      - left. uws; cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia.
      - right. assert (NN : m' (Mem.wa x) <> None) by (apply MP; rewrite Mem.wa_unsigned by lia; lia).
        destruct (m' (Mem.wa x)) as [b|] eqn:E; [exists b; reflexivity| contradiction]. }
     
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) LB m').
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m m'
                (rpre_wsSAU (V_A F) (ac_sp F)) HP MU WM _).
      destruct ACI_DSLC as (iv & IN & I1 & I2).
      uws.
      constructor; [left; left; cbn [fst snd]; lia|].
      constructor; [left; right; right; exists SAU_TR_FKC, (ac_fr F), 2048; split; [exact FK5'| cbn [fst snd]; unfold V_A, SAU_V_OFF; lia]|].
      constructor; [left; right; left; exists iv; split; [exact IN| cbn [fst snd]; unfold A_DSLC_LO, A_DSLC_HI in *; lia]|].
      constructor; [left; left; cbn [fst snd]; lia|].
      constructor; [| constructor].
      right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
     
    assert (RT' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m')
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP' RTC).
    assert (SZ0' : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, ARM_STACK_A in *.
      replace 131072 with ((131072 - 4096) + 4096) by reflexivity.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia
                                                                             | Z.div_mod_to_equations; lia| lia| |].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (ac_sp F - ((131072 - 4096) + 4096))
                      ((131072 - 4096) + 4096) (ac_sp F - ((131072 - 4096) + 4096)) (131072 - 4096) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ0)
          as S1.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact S1|]. intros a Ha.
        assert (SA0 : shadow_of (ac_sp F - ((131072 - 4096) + 4096)) <= a < shadow_of (ac_sp F - 4096)).
        { unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
        pose proof (SHB8 (ac_sp F - ((131072 - 4096) + 4096)) ltac:(lia)) as SB.
        apply KO; [lia| uws; cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia].
      - replace (ac_sp F - ((131072 - 4096) + 4096) + (131072 - 4096)) with (ac_sp F - 4096) by lia. exact SZW. }
    assert (SW' : stk_shw psegsAUS m' (ac_sp F) ARM_STACK_A)
      by (unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]).
    assert (RR' : forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None).
    { intros i Hi. pose proof Hi as Hi0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI in Hi0.
      rewrite MU; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP i Hi)|].
      rewrite Mem.wa_unsigned by lia. uws; cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia. }
    assert (PEN' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG m').
    { split; [| exact (proj2 PEN)].
      eapply penvA_m_munch_ihL6; [| | exact MU| exact WM| exact (proj1 PEN)].
      - intros A n L1 L2 L3 L4. uws. cbn [disjoint_from]. unfold V_A, SAU_V_OFF in *. clear TS.
        repeat split; try exact I; lia.
      - intros A n L1 L2 L3. uws. cbn [disjoint_from]. unfold V_A, SAU_V_OFF, SHB in *. clear TS.
        pose proof (div8_bounds AddrAUS.img_hi).
        repeat split; try exact I; lia. }
     
    pose proof (base_keepSAU F K SPE RNG RNG d st st m m' SP BASE KAB KI KB KHI MI' ST' RT' RR' PEN' SZ0' SW' eq_refl) as BASEm.
    set (dF := DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                 (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) in *.
    assert (BASE' : BaseSAU F RNG dF st m').
    { assert (EP : d_prog dF = d_prog d) by (subst dF; cbn; symmetry; exact DP).
      assert (EC : d_cfg dF = d_cfg d) by (subst dF; cbn; symmetry; exact DCF).
      assert (ES : d_sched32 dF = d_sched32 d) by (subst dF; reflexivity).
      assert (EA : d_alloc_n dF = d_alloc_n d) by (subst dF; reflexivity).
      assert (ET : d_t dF = d_t d) by (subst dF; reflexivity).
      unfold BaseSAU, aef_cells in BASEm |- *. rewrite EP, EC, ES, EA, ET. exact BASEm. }
     
    assert (SPR' : sprivSAU F SPE (set_repSAU s rep) sv m').
    { destruct SPR as ((j1 & S1) & S2 & (j3 & S3) & S4 & (j5 & S5) & S6 & FK & SZ & STF & SWF).
      pose proof (sv_cellsSAU_size sv) as E6.
      assert (SP0' : 0 <= ac_sp F) by lia.
      assert (EHF' : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + 256 -> EQ m m' x).
      { intros x Hx. apply (eqon_shadow_spanL6 m m' (ac_fr F) (ac_fr F + 2048) FR0 FR8 KHF).
        replace (ac_fr F + 2048 - ac_fr F) with 2048 by lia. exact Hx. }
      assert (T : forall A cs, rw_cells psegsAUS m A cs -> ac_sp F + 272 <= A -> A + Z.of_nat (cells_size cs) <= 2^47 ->
                    rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply KS2. lia. }
      assert (T0 : forall A cs, rw_cells psegsAUS m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 264 ->
                     rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. koR KO. }
      assert (TF : forall A cs, rw_cells psegsAUS m A cs -> ac_fr F <= A -> A + Z.of_nat (cells_size cs) <= ac_fr F + 2048 ->
                     (A + Z.of_nat (cells_size cs) <= V_A F \/ V_A F + SAU_V_SIZE <= A) -> rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2 L3. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply KF; lia. }
      assert (TH : forall A cs, rw_cells psegsAUS m A cs -> shadow_of (ac_fr F) <= A ->
                     A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 256 -> rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply EHF'. lia. }
      unfold sprivSAU, fkprivSAU.
      unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_SLOT_FR2, SAU_S_OFF, SAU_TR_SAVES, SAU_V_OFF, SAU_V_SIZE, SAU_TR_MID, SAU_TR_LINE,
        SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *.
      split; [exists j1; eapply T0; [exact S1| lia| zsz; lia]|].
      split.
      { apply slots_join_repSAU.
        - exact SLP'.
        - replace (ac_sp F + 24 + 240) with (ac_sp F + 264) by lia. exact SLR'.
        - replace (ac_sp F + 24 + 248) with (ac_sp F + 272) by lia. exact SLS'. }
      split; [exists j3; eapply T; [exact S3| lia| zsz; lia]|].
      split; [eapply T; [exact S4| lia| zsz; lia]|].
      split; [exists j5; eapply T; [exact S5| lia| zsz; lia]|].
      split; [eapply T; [exact S6| lia| lia]|].
      split.
      { destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j4 & K4) & K5 & K6 & K7).
        split; [eapply TF; [exact K1| lia| zsz; lia| zsz; unfold V_A, SAU_V_OFF; lia]|].
        split; [exists j2; eapply TF; [exact K2| lia| zsz; lia| zsz; unfold V_A, SAU_V_OFF; lia]|].
        split; [exists ln; eapply TF; [exact K3| lia| zsz; lia| zsz; unfold V_A, SAU_V_OFF; lia]|].
        split; [exists j4; eapply TF; [exact K4| lia| zsz; lia| zsz; unfold V_A, SAU_V_OFF; lia]|].
        split; [eapply TF; [exact K5| lia| zsz; lia| zsz; unfold V_A, SAU_V_OFF; lia]|].
        split; [eapply TH; [exact K6| lia| zsz; lia]|].
        eapply TH; [exact K7| lia| zsz; lia]. }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZ|]. intros a Ha.
        apply (eqon_shadow_spanL6 m m' (ac_sp F) (2^47) SP0' ltac:(Z.div_mod_to_equations; lia) KHS).
        eapply shadow_span_inL6; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. }
      split.
      { eapply stk_transport; [exact STF| exact MU| exact WM|]. intros x Hx.
        destruct (Z_lt_le_dec x (ac_sp F + 264)) as [LX|LX];
          [| destruct (Z_lt_le_dec x (ac_sp F + 272)) as [LY|LY]].
        - left. uws; cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia.
        - right. assert (NN : m' (Mem.wa x) <> None).
          { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.cells_mappedL6 m' (ac_sp F + 264) [C8 (wz rep)] SLR'
                     ltac:(lia)).
            rewrite Mem.wa_unsigned by lia. cbn [cells_size csize]. lia. }
          destruct (m' (Mem.wa x)) as [b|] eqn:E; [exists b; reflexivity| contradiction].
        - left. uws; cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia. }
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shw_eqon; [exact SWF|]. intros a Ha.
        apply (eqon_shadow_spanL6 m m' (ac_sp F) (2^47) SP0' ltac:(Z.div_mod_to_equations; lia) KHS).
        eapply shadow_span_inL6; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. } }
     
    assert (SZV' : shz0 psegsAUS m' (V_A F) SAU_V_SIZE).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZV|]. intros a Ha.
      apply (eqon_shadow_spanL6 m m' (ac_fr F) (ac_fr F + 2048) FR0 FR8 KHF).
      pose proof (shadow_span_inL6 (ac_fr F) (ac_fr F + 2048) (V_A F) SAU_V_SIZE FR0 FR8 ltac:(Z.div_mod_to_equations; lia)
                    ltac:(unfold V_A, SAU_V_OFF; lia) ltac:(unfold SAU_V_SIZE; lia) ltac:(unfold V_A, SAU_V_OFF, SAU_V_SIZE; lia) a Ha) as Xa.
      exact Xa. }
     
    pose proof SLI as (SCX & EPLEN & ECL & EREP & ERL & ETER & ESM & ERNG).
    pose proof SCX as (_ & _ & _ & _ & _ & _ & _ & _ & ECFG & EIH & EVPC & EPAY & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EFNVB).
    pose proof (vw_alloc_n _ VMWF) as WAN. pose proof (vw_rng _ VMWF) as WRN.
    subst dF. cbn [DslRunD.fresh_dstate d_alloc_n d_rng] in WAN, WRN.
    assert (CB1 : 0 <= nth 1 (k_cfg K) 0 < 256).
    { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
      exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
    destruct (BLB (ac_buf F) INB) as (BKb & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKb.
     
    exists armed. unfold RentSAU.
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl|].
    split; [exact FP|].
    split; [reflexivity|].
    exists (fresh_vmcSAU s (ac_cfg F) (d_alloc_n d)),
      y5, y6, y7, y12, y13, y14, y15, y16, y17, x20, (wz (ac_cfg F)), x24, y28, y29, y30, y31, FR, fc, m'.
    split; [reflexivity|].
    split; [exact FRM|].
    split.
    { unfold RstabSAU.
      split; [cbn; reflexivity|].
      split; [constructor|].
      split; [exact ARB|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact ARMC| intros x Hx; cbn in Hx; koR KO]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact FAR| intros x Hx; cbn in Hx; koR KO]|].
      split; [exact IHC'|].
      split; [exact SZV'|].
      split; [exact BASE'|].
      split; [destruct VHU as (VHW & VHR); split; [unfold shw in *; eapply wr_at_transport; [exact VHW| exact WM]| exact VHR]|].
      exact SPR'. }
    split; [intros b []|].
    split; [exact VZ|].
    split.
    { apply fresh_vmcSAU_wf.
      all: rewrite ?EPAY, ?EPLEN, ?ECFG, ?ECL, ?EREP, ?ETER, ?ESM, ?ERNG, ?EFNVB.
      all: try (rewrite (seed_ofSAU_eq _ CB1); exact WRN).
      all: try (lazymatch goal with |- 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_basis < _ =>
                  vm_compute; split; congruence end).
      all: try (clear - BUF1 BUF2 BUF3 BSZ BKb WAN KR KSM AL AH; unfold zlength in *; lia).
      all: try (destruct (k_terse K); cbn; lia).
      all: unfold zlength in *; try lia. }
    split; [eapply vm_rel_freshSAU; [exact HL| exact SLI| exact CB1]|].
    split; [exact VMWF|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact SCI| intros x Hx; cbn in Hx; koR KO]|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact SCO| intros x Hx; cbn in Hx; koR KO]|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact SCD| intros x Hx; cbn in Hx; koR KO]|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact SCW| intros x Hx; cbn in Hx; koR KO]|].
    split; [rewrite app_nil_r; exact HP'|].
    exact (rpre_presSAU F K SPE RNG d st m m' SP RH MU WM).
  Qed.

  

  Lemma r_preSAU : forall {St : Type} (tgt : DslRunD.DslTargetD St aptrA zt zobj)
      F K SPE RNG (d : DS) st m s sv rep
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop),
    DslRunD.dtD_limits tgt = DslZlib.Lz ->
    spctx_okSAU F K SPE -> fpA F RNG -> RepHeadSAU AI F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
    d_prog d = k_prog K -> d_cfg d = k_cfg K ->
    vm_wf (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
             (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) ->
    0 <= rep < k_repeats K -> frm0 fc ->
    (forall armed ms,
       RentSAU hp AI F K SPE (set_repSAU s rep) sv m RNG SAU_TR_RZ1 8192 0 [] 0 0 0 0 armed
         (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
            (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) st RNG ms ->
       Q ms) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q
      (MState.MS (hregsSAU F SPE rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31) FR
          (wz SAU_REPEAT_HEAD) fc None m (seg_rom psegsAUS)).
  Proof.
    intros St tgt F K SPE RNG d st m s sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 FR fc Q
      HL SP FP RH SPR SLI DP DCF VMWF RR FRM KQ.
    pose proof RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    destruct S0 as ((armed & ARB & ARMC) & FAR & IH & SCI & SCO & SCD & SCW).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & KSM & _ & SP0).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSAU F K SPE SP) as TRS. unfold TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in TRS.
    assert (S448 : 448 <= SPE) by lia.
    pose proof (sau_tr_s1_cases SPE S448 SPE16) as (TS & _). rewrite <- ES1 in TS.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SAU_START_OFF. Z.div_mod_to_equations. lia. }
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN
                        & EV & SYS & SBUF).
    pose proof AEF as (AE1 & AE2 & AE3 & _).
    pose proof GLOB as (_ & (_ & _ & SZI0 & _) & SHWD).
    pose proof SPR as (_ & SL0 & _).
    destruct (slots_splitSAU _ _ _ SL0) as (SLP & SLR & SLS).
    unfold SAU_SLOT_OFF in SLP, SLR, SLS.
    replace (ac_sp F + 24 + 240) with (ac_sp F + 264) in SLR by lia.
    replace (ac_sp F + 24 + 248) with (ac_sp F + 272) in SLS by lia.
    pose proof SLI as (SCX & EPLEN & ECL & EREP & ERL & ETER & ESM & ERNG).
    pose proof SCX as (_ & _ & _ & _ & _ & _ & _ & _ & ECFG & EIH & EVPC & EPAY & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EFNVB).
    destruct (v_region_splitL6 _ _ _ VJ VJS) as (j0 & j1 & VC).
    pose proof VHU as (VHW & VHR).
    assert (BLBb : forall b, In b (ac_lb F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)).
    { intros b Hb. assert (IN : In (to_ablock b) (map to_ablock (ac_lb F) ++ ac_fk F))
        by (apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      exact BK0. }
    pose proof (BLBb _ INB) as BKb.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKb.
    pose proof (vw_alloc_n _ VMWF) as WAN. pose proof (vw_rng _ VMWF) as WRN.
    cbn [DslRunD.fresh_dstate d_alloc_n d_rng] in WAN, WRN.
    assert (CB1 : 0 <= nth 1 (k_cfg K) 0 < 256).
    { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
      exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
     
    change (hregsSAU F SPE rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31)
      with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_tr_regs.lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F)
              x1 x5 x6 x7 (wz rep) x11 x12 x13 x14 x15 x16 x17 x20 (wz (ac_cfg F)) x24 x28 x29 x30 x31).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.tr_RpreSAU RNG Q (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F)
             rep (d_alloc_n d) (ac_cfg F) s (wz (ta_rep s)) (wz (d_sched32 d)) j0 j1 (repeat (Z_to_bv 8 0) 48) m FR fc
             x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31).
     
    all: try (lazymatch goal with
         | |- rw_cells _ _ _ _ => first [ exact SLP | exact SLR | exact SLS | exact VC | exact IH | exact AE2 ]
         | |- ta_vpc _ = _ => rewrite EVPC; reflexivity
         | |- ta_ihdr _ = _ => exact EIH
         | |- shz0 _ _ (V_A _) _ => exact SZV
         | |- shz0 _ _ AddrAUS.d_ihdr _ => exact SZI0
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA _ => exact RTC
         | |- mem_inv _ _ => exact MEMI
         end).
    all: try (lazymatch goal with
         | |- 0 <= ta_pay _ < _ => rewrite EPAY; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= ta_pay_len _ < _ => rewrite EPLEN; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= ta_cfg_len _ < _ => rewrite ECL; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= ta_repeats _ < _ => rewrite EREP; lia_nd
         | |- 0 <= ta_terse _ < _ => rewrite ETER; destruct (k_terse K); cbn; lia
         | |- 0 <= ta_step_max _ < _ => rewrite ESM; lia_nd
         | |- 0 <= ta_rng _ < _ => rewrite ERNG, (seed_ofSAU_eq _ CB1); exact WRN
         | |- 0 <= ta_fnvb _ < _ => rewrite EFNVB; vm_compute; split; congruence
         | |- 0 <= ac_cfg _ < _ => unfold zlength in *; first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= d_alloc_n _ < _ => lia_nd
         | |- _ mod 8 = 0 => unfold V_A, SAU_V_OFF; clear - FR32; Z.div_mod_to_equations; lia
         end).
    all: try (lazymatch goal with
         | |- HIGHMEM_LO + _ <= _ => unfold HIGHMEM_LO; lia_nd
         | |- V_A _ + _ <= _ => unfold V_A, SAU_V_OFF; lia_nd
         | |- amem_rng _ _ => unfold amem_rng, V_A, SAU_V_OFF, SHB, HIGHMEM_LO; destruct FKF as [FK|FK]; [left| right]; lia_nd
         | |- _ <= _ < _ => lia_nd
         | |- _ <= _ => lia_nd
         end).
    all: try (lazymatch goal with
         | |- rng _ (V_A _) _ => exact FP6
         | |- rng _ AddrAUS.img_lo _ => exact FP3
         | |- rng _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP1| lia_nd]
         end).
    all: try (lazymatch goal with
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng _ (_ + 16) _ =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact VHR| |];
             unfold vhullA_lo, vhullA_hi, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, VSIZE, V_A, SAU_V_OFF;
             rewrite !Z.shiftr_div_pow2 by (clear - FR32 FKF; Z.div_mod_to_equations; lia); change (2 ^ 3) with 8;
             clear - FR32 FKF; Z.div_mod_to_equations; lia
         end).
    all: try (lazymatch goal with
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng _ _ _ =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP4| |];
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
               shadow_of, SHB;
             rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear; Z.div_mod_to_equations; lia
         end).
    

    all: try (lazymatch goal with
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win _ (V_A _ + 16) _ =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win;
             split; [unfold amem_rng, V_A, SAU_V_OFF, SHB, HIGHMEM_LO; clear - FKF AH AL;
                     destruct FKF as [FK|FK]; [left| right]; lia|];
             split; [lia|];
             exists (vhullA_lo (V_A F)), (vhullA_hi (V_A F));
             split; [unfold vhullA_lo; clear; Z.div_mod_to_equations; lia|];
             split; [unfold vhullA_hi; clear; Z.div_mod_to_equations; lia|];
             split; [unfold vhullA_lo; clear; Z.div_mod_to_equations; lia|];
             split; [unfold vhullA_hi, VSIZE; clear; Z.div_mod_to_equations; lia|];
             change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS; exact VHW
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win _ AddrAUS.d_ihdr _ =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win;
             split; [unfold amem_rng, SHB; clear; left; lia|];
             split; [lia|];
             exists (64 * (AddrAUS.d_ihdr / 64)), (64 * ((AddrAUS.d_ihdr + 48 + 63) / 64));
             split; [clear; Z.div_mod_to_equations; lia|]; split; [clear; Z.div_mod_to_equations; lia|];
             split; [clear; Z.div_mod_to_equations; lia|]; split; [clear; Z.div_mod_to_equations; lia|];
             change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shw_sub; [| | | | | exact SHWD];
             unfold A_DSLC_LO, A_DSLC_HI; clear; Z.div_mod_to_equations; lia
         end).
    all: lazymatch goal with
         | |- forall _, _ => idtac
         | |- stk_shz0 _ _ _ _ =>
             unfold stk_shz0, ARM_STACK_A in *;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia_nd
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ =>
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped; [exact STK| lia_nd| lia_nd| lia_nd]
         | |- _ => idtac
         end.
     
    intros m' y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 VZ SLP' SLR' SLS' IHC' AEF' MU WM MI' SZS' MAP'.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (rpre_closeSAU tgt F K SPE RNG d st m m' s sv rep
                y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x24 y28 y29 y30 y31 FR fc
                HL SP FP RH SPR SLI DP DCF VMWF FRM VZ
                SLP' SLR' SLS' IHC' MU WM MI' SZS' MAP') as (armed' & RT).
    exact (KQ armed' _ RT).
  Qed.

   
  Local Ltac koT KO := apply KO; [lia| cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia].

  

  Lemma base_reset_keepSAU : forall F K SPE RNG RNG' (d d' : DS) st st' (m m' : mem),
    spctx_okSAU F K SPE -> BaseSAU F RNG d st m ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    DslZlibS.zt_errno (d_t d') = DslZlibS.zt_errno (d_t d) ->
    (forall x, ac_ab F <= x < 2^47 -> EQ m m' x) ->
    (forall iv x, In iv CI -> fst iv <= x < snd iv ->
                  ~ (AddrAUS.d_fabsent - 1054208 <= x < AddrAUS.d_fabsent + 1624) -> EQ m m' x) ->
    (forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> EQ m m' x) ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
    (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i
               < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG' m' ->
    stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> stk_shw psegsAUS m' (ac_sp F) ARM_STACK_A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (DslZlibS.zt_sys (d_t d')) ->
    psa_so st' = psa_so st ->
    BaseSAU F RNG' d' st' m'.
  Proof.
    intros F K SPE RNG RNG' d d' st st' m m' SOK BASE EP EC E32 EA EE ES EI EBUF KHI MI' ST' RT' RR' PEN' SZ0' SW' SYSC SOE.
    assert (EI' : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                    (x < AddrAUS.d_fabsent - 1054208 \/ AddrAUS.d_fabsent + 1624 <= x) -> EQ m m' x)
      by (intros iv x IN Hx HS; apply (EI iv x IN Hx); lia).
    pose proof ACI_DSLC as (ivd & INd & Ld & Hd).
    assert (KD : forall A n, A_DSLC_LO <= A -> A + n <= A_DSLC_HI ->
                   (A + n <= AddrAUS.d_fabsent - 1054208 \/ AddrAUS.d_fabsent + 1624 <= A) ->
                   forall x, A <= x < A + n -> EQ m m' x).
    { intros A n L1 L2 HS x Hx. apply (EI' ivd x INd); lia. }
    destruct BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                      & PEN & EV & SYS & SBUF).
    unfold BaseSAU, aef_cells in *. rewrite EP, EC, E32, EA, EE.
    exists errv.
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A1|];
              intros x Hx; cbn in Hx; apply (KD PAEF_BLOCK 24); unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK in *; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A2|];
              intros x Hx; cbn in Hx; apply (KD PAEF_BLOCK 24); unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK in *; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A3|];
              intros x Hx; cbn in Hx; apply (KD PAEF_BLOCK 24); unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK in *; lia|].
      exists rest. split; [exact LRr|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A4|].
      rewrite cb_size_4096L6. intros x Hx. apply (KD PAEF_EXT 4096); unfold A_DSLC_LO, A_DSLC_HI, PAEF_EXT in *; lia. }
    split.
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5).
      exists flags, mode, tail, bufbytes.
      pose proof ACI_FILE as (ivf & INf & Lf & Hf). pose proof ACI_BUF as (ivb & INb & Lb & Hb).
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact F1|];
              intros x Hx; zszin Hx; apply (EI' ivf x INf); lia|].
      split; [exact F2|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact F3|];
              intros x Hx; zszin Hx; apply (EI' ivb x INb); lia|].
      split; [exact F4| exact F5]. }
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact PAY|]. intros a Ha.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
      apply (proj1 (EBUF a ltac:(lia))). }
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact CFG|]. intros a Ha.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
      apply (proj1 (EBUF a ltac:(lia))). }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split.
    { pose proof ACI_ERRNO as (ive & INe & Le & He).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact ERR|].
      intros x Hx; cbn in Hx; apply (EI' ive x INe); unfold RERRNO_A in *; lia. }
    split; [split; [apply ACI_GOTSTD; exact RR'| apply ACI_STDC; exact RR']|].
    split; [exact MI'|]. split; [exact ST'|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - pose proof ACI_AUXV as (iva & INa & La & Ha).
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact C1|].
        intros x Hx; cbn in Hx; apply (EI' iva x INa); unfold RAUXV_CELL in *; lia.
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact B1|]. intros a Ha.
        rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact B2|]. intros a Ha.
        rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact RT'|]. split; [exact SZ0'|]. split; [exact SW'|].
    split; [exact (GS_FRAME m m' GLOB KHI)|].
    split; [exact PEN'|].
    split; [exact EV|].
    split; [exact SYSC|].
    { destruct SBUF as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      split; [exists io; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S1|];
              rewrite cb_size_32769L6; intros x Hx; apply (KD AddrAUS.d_sc_io 32769); unfold A_DSLC_LO, A_DSLC_HI; lia|].
      split; [exists fb; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S2|];
              rewrite cb_size_65536L6; intros x Hx; apply (KD AddrAUS.d_sc_file 65536); unfold A_DSLC_LO, A_DSLC_HI; lia|].
      split; [exists sa; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S3|];
              rewrite cb_size_40001L6; intros x Hx; apply (KD AddrAUS.d_sc_astr 40001); unfold A_DSLC_LO, A_DSLC_HI; lia|].
      exists sw; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S4|];
        rewrite cb_size_32768L6; intros x Hx; apply (KD AddrAUS.d_ser_win 32768); unfold A_DSLC_LO, A_DSLC_HI; lia. }
  Qed.

   
  Lemma rreset_presSAU : forall F K SPE RNG st m m' LA,
    spctx_okSAU F K SPE ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    munch [(ac_sp F - 4112, ac_sp F); (AddrAUS.d_fabsent - 1054208, AddrAUS.d_fabsent + 1624);
           (shadow_of (ac_sp F - 4112), shadow_of (ac_sp F - 4112) + Z.of_nat (nshz (ac_sp F - 4112) 4112))] m m' ->
    wmono psegsAUS m m' ->
    presFA AI F (winFSAU F SPE) m m'.
  Proof.
    intros F K SPE RNG st m m' LA SP HP MU WM.
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSAU F K SPE SP) as TRS. unfold TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in TRS.
    assert (S448 : 448 <= SPE) by lia.
    pose proof (sau_tr_s1_cases SPE S448 SPE16) as (TS & _). rewrite <- ES1 in TS.
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    assert (BLB : forall b, In b (ac_lb F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)).
    { intros b Hb. assert (IN : In (to_ablock b) LB)
        by (subst LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      exact BK0. }
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < SHB + 2^44)
      by (intros a' Ha'; rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (SHB8 (ac_sp F) ltac:(lia)) as SBS. pose proof (SHB8 (ac_sp F - 4112) ltac:(lia)) as SBW.
    assert (SHW : shadow_of (ac_sp F - 4112) + Z.of_nat (nshz (ac_sp F - 4112) 4112) = shadow_of (ac_sp F)).
    { unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    unfold SHB in SBS, SBW, SHB8.
    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside].
    unfold aclientA, winFSAU, alib_w in HC. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in HC.
    unfold V_A, SAU_V_OFF in *.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - repeat split; try exact I; lia.
    - pose proof (BLB b Hb) as BKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKb.
      clear TS.
      repeat split; try exact I.
      all: lia.
    - pose proof (FKA _ Hb) as FKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKb.
      clear TS.
      repeat split; try exact I.
      all: lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *.
      repeat split; try exact I; lia.
    - assert (A47 : 0 <= a' < 2^47 /\ (ac_sp F <= a' \/ a' + 131072 <= ac_sp F)).
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK. lia. }
      pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_sp F) <= shadow_of a' \/ shadow_of a' + 1 <= shadow_of (ac_sp F - 4112))
        by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      repeat split; try exact I.
      all: lia.
  Qed.

   
  Lemma r_resetSAU : forall F K SPE s sv (m0 : mem) RNG (d : DS) st (t' : zt) (c : vmc) (p1 p2 p3 p4 : aptrA)
      (A1 A2 A3 A4 armed : Z) (y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 : word) (FR : bvmap 5 word)
      (fc : bv 32) (m : mem) (Q : machine_state -> Prop),
    spctx_okSAU F K SPE -> fpA F RNG -> frm0 fc ->
    RstabSAU F SPE RNG d st m s sv [(p4, A4, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] A4 armed ->
    d_arena d = [(p4, SAU_ZSZ_C); (p3, SAU_ZSZ_C); (p2, SAU_ZSZ_B); (p1, SAU_ZSZ_A)] ->
    (forall b, In b [(p4, A4, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] ->
       ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
    VAT psegsAUS m (V_A F) c -> mv_arena c = A4 -> vmc_wf c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz (A2 + 16))] ->
    rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz (A4 + 16))] ->
    AHEAPa (ac_L F) RNG (psa_m st)
      (map to_ablock (ac_lb F ++ [(p4, A4, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)]) ++ ac_fk F) m ->
    presFA AI F (winFSAU F SPE) m0 m ->
    DslZlibS.zt_sys t' = SysState.sysm_reset (DslZlibS.zt_sys (d_t d)) ->
    DslZlibS.zt_errno t' = DslZlibS.zt_errno (d_t d) ->
    (forall (m' : mem) (z1 z5 z6 z7 z12 z13 z14 z15 z16 z17 z20 z22 z24 z28 z29 z30 z31 : word),
       BegunSAU hp AI F RNG (sd_t d t') st m' -> sprivSAU F SPE s sv m' -> presFA AI F (winFSAU F SPE) m0 m' ->
       Q (MState.MS (lregsSAU F SPE z1 z5 z6 z7 (wz (mv_prog_len c)) (wz (mv_pc c)) z12 z13 z14 z15 z16 z17 z20 z22 z24
                       z28 z29 z30 z31)
             FR (wz (if mv_pc c <? mv_prog_len c then SAU_LOOP_HEAD else SAU_TD_HEAD)) fc None m' (seg_rom psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q
      (MState.MS (lregsSAU F SPE (wz SAU_TR_RRESET) y5 y6 y7 (wz (A4 + 16)) (wz SAU_SCW_BASE) y12 y13 y14 y15 y16 y17
                    x20 x22 x24 y28 y29 y30 y31)
          FR (wz SAU_SYSM_RESET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros F K SPE s sv m0 RNG d st t' c p1 p2 p3 p4 A1 A2 A3 A4 armed y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31
      FR fc m Q SP FP FRM RS DA BLA V EAR WFC REL WF SC1 SC2 SC3 SC4 HP PR0 ESYS EERR KQ.
    set (LA := [(p4, A4, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)]) in *.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN
                        & EV & SYS & SBUF).
    pose proof GLOB as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZSYS & _) & SHWD).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SP0).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSAU F K SPE SP) as TRS. unfold TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in TRS.
    assert (S448 : 448 <= SPE) by lia.
    pose proof (sau_tr_s1_cases SPE S448 SPE16) as (TS & _). rewrite <- ES1 in TS.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SAU_START_OFF. Z.div_mod_to_equations. lia. }
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    assert (FR0 : 0 <= ac_fr F) by lia.
    assert (FR8 : ac_fr F mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (EPT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent = AddrAUS.d_fabsent - 1054208)
      by (vm_compute; reflexivity).
    assert (ESE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent = AddrAUS.d_fabsent + 1624)
      by (vm_compute; reflexivity).
     
    assert (SAS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA m RNG).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA.
      split; [exact SZSYS|]. rewrite EPT, ESE in *.
      split.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
        split; [unfold amem_rng, SHB; left; lia|]. split; [lia|].
        exists (64 * ((AddrAUS.d_fabsent - 1054208) / 64)), (64 * ((AddrAUS.d_fabsent + 1624 + 63) / 64)).
        split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
        split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shw_sub; [| | | | | exact SHWD];
          unfold A_DSLC_LO, A_DSLC_HI; Z.div_mod_to_equations; lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP4| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
            shadow_of, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RIS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP) as AC.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells in AC.
      destruct AC as (_ & _ & G3 & G4 & _ & _ & G7 & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots.
      split; [exact G3|]. split; [exact G7| exact G4]. }
    change (lregsSAU F SPE (wz SAU_TR_RRESET) y5 y6 y7 (wz (A4 + 16)) (wz SAU_SCW_BASE) y12 y13 y14 y15 y16 y17
              x20 x22 x24 y28 y29 y30 y31)
      with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_tr_regs.lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F)
              (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.SAU_TR_RRESET_L6) y5 y6 y7 (wz (A4 + 16)) (wz SAU_SCW_BASE)
              y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.tr_RresetSAU
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_tramp_sysm_reset.tramp_sysm_resetSAU_spec rc)
             RNG Q (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) (ac_lo F)
             c (DslZlibS.zt_sys (d_t d)) m FR fc y5 y6 y7 (wz (A4 + 16)) (wz SAU_SCW_BASE) y12 y13 y14 y15 y16 y17 x20 x22 x24
             y28 y29 y30 y31).
    all: try (lazymatch goal with
         | |- VAT _ _ _ _ => exact V
         | |- vmc_wf _ => exact WFC
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells _ _ => exact SYS
         | |- stk _ _ _ _ => exact STK
         | |- mem_inv _ _ => exact MEMI
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA _ => exact RTC
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots _ => exact RIS
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA _ _ => exact SAS
         end).
    all: try (lazymatch goal with
         | |- amem_rng _ _ => unfold amem_rng, V_A, SAU_V_OFF, SHB, HIGHMEM_LO; destruct FKF as [FK|FK]; [left| right]; lia_nd
         | |- HIGHMEM_LO + _ <= _ => unfold HIGHMEM_LO; lia_nd
         | |- V_A _ + _ <= _ => unfold V_A, SAU_V_OFF; lia_nd
         | |- _ mod 16 = 0 => Z.div_mod_to_equations; lia_nd
         | |- _ <= _ => lia_nd
         end).
    all: try (lazymatch goal with
         | |- rng _ (V_A _) _ => exact FP6
         | |- rng _ AddrAUS.img_lo _ => exact FP3
         | |- rng _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP1| lia_nd]
         | |- stk_shz0 _ _ _ _ =>
             unfold stk_shz0, ARM_STACK_A in *;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia_nd
         end).
     
    intros m' z5 z6 z7 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 V' MU WM MI' ST' SZW SYS'.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
     
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < SHB + 2^44)
      by (intros a' Ha'; rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    assert (SHM : forall a' b', 0 <= a' -> a' + 8 <= b' -> shadow_of a' + 1 <= shadow_of b')
      by (intros a' b' H1 H2; rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (SHB8 (ac_sp F) ltac:(lia)) as SBS. pose proof (SHB8 (ac_sp F - 4112) ltac:(lia)) as SBW.
    assert (SHW : shadow_of (ac_sp F - 4112) + Z.of_nat (nshz (ac_sp F - 4112) 4112) = shadow_of (ac_sp F)).
    { unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (SHW2 : 8 * (shadow_of (ac_sp F - 4112) - SHB) <= ac_sp F - 4112 < 8 * (shadow_of (ac_sp F - 4112) - SHB) + 8)
      by (rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    unfold SHB in SBS, SBW, SHB8, SHW2.
     
    assert (KO : forall x, 0 <= x < 2^64 ->
                   outside [(ac_sp F - 4112, ac_sp F); (AddrAUS.d_fabsent - 1054208, AddrAUS.d_fabsent + 1624);
                            (shadow_of (ac_sp F - 4112), shadow_of (ac_sp F - 4112) + Z.of_nat (nshz (ac_sp F - 4112) 4112))] x ->
                   EQ m m' x)
      by (intros x Hx O; exact (eqon_munchL6 _ m m' x MU WM Hx O)).
    assert (KS : forall x, ac_sp F <= x < 2^47 -> EQ m m' x) by (intros x Hx; koT KO).
    assert (KAB : forall x, ac_ab F <= x < 2^47 -> EQ m m' x) by (intros x Hx; apply KS; lia).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                   ~ (AddrAUS.d_fabsent - 1054208 <= x < AddrAUS.d_fabsent + 1624) -> EQ m m' x).
    { intros iv x IN Hx NS. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1. koT KO. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> EQ m m' x) by (intros x Hx; koT KO).
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    assert (BLB : forall b, In b (ac_lb F ++ LA) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)).
    { intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [| exact (proj1 (BLA b Hb))].
      assert (IN : In (to_ablock b) LB)
        by (subst LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      exact BK0. }
    assert (KB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> EQ m m' x).
    { intros b x Hb Hx. pose proof (BLB b Hb) as BKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKb.
      clear FKF TS. koT KO. }
    assert (KHS : forall a', ac_sp F <= a' < 2^47 -> EQ m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_sp F) <= shadow_of a') by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      koT KO. }
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> EQ m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      pose proof (SHM a' (ac_sp F - 4112) ltac:(lia) ltac:(lia)) as SM. koT KO. }
    assert (KHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
              m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
      pose proof (SHB8 a ltac:(lia)) as SB.
      pose proof (SHM a (ac_sp F - 4112) ltac:(lia) ltac:(lia)) as SM.
      exact (KO (shadow_of a) ltac:(lia) ltac:(cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia)). }
     
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) LB m').
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m m' _ HP MU WM _).
      destruct ACI_DSLC as (iv & IN & I1 & I2).
      constructor; [left; left; cbn [fst snd]; lia|].
      constructor; [left; right; left; exists iv; split; [exact IN| cbn [fst snd]; unfold A_DSLC_LO, A_DSLC_HI in *; lia]|].
      constructor; [| constructor].
      right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
     
    assert (RT' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m')
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP' RTC).
    assert (SZ0' : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, ARM_STACK_A in *.
      replace 131072 with ((131072 - 4112) + 4112) by reflexivity.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia
                                                                             | Z.div_mod_to_equations; lia| lia| |].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (ac_sp F - ((131072 - 4112) + 4112))
                      ((131072 - 4112) + 4112) (ac_sp F - ((131072 - 4112) + 4112)) (131072 - 4112) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ0)
          as S1.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact S1|]. intros a Ha.
        assert (SA0 : shadow_of (ac_sp F - ((131072 - 4112) + 4112)) <= a < shadow_of (ac_sp F - 4112)).
        { unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
        pose proof (SHB8 (ac_sp F - ((131072 - 4112) + 4112)) ltac:(lia)) as SB.
        apply KO; [lia| cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia].
      - replace (ac_sp F - ((131072 - 4112) + 4112) + (131072 - 4112)) with (ac_sp F - 4112) by lia. exact SZW. }
    assert (SW' : stk_shw psegsAUS m' (ac_sp F) ARM_STACK_A)
      by (unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]).
    assert (RR' : forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None).
    { intros i Hi. pose proof Hi as Hi0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI in Hi0.
      rewrite MU; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP i Hi)|].
      rewrite Mem.wa_unsigned by lia. cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia. }
    assert (PEN' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG m').
    { split; [| exact (proj2 PEN)].
      eapply penvA_m_munch_sysL6; [| | exact MU| exact WM| exact (proj1 PEN)].
      - intros A n L1 L2 L3 L4. cbn [disjoint_from]. unfold V_A, SAU_V_OFF in *. clear TS.
        repeat split; try exact I; lia.
      - intros A n L1 L2 L3. cbn [disjoint_from]. unfold V_A, SAU_V_OFF, SHB in *. clear TS.
        pose proof (div8_bounds AddrAUS.img_hi).
        repeat split; try exact I; lia. }
     
    assert (SYS'' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (DslZlibS.zt_sys (d_t (sd_t d t')))).
    { change (d_t (sd_t d t')) with t'. rewrite ESYS. exact SYS'. }
    assert (BASE' : BaseSAU F RNG (sd_t d t') st m').
    { exact (base_reset_keepSAU F K SPE RNG RNG d (sd_t d t') st st m m' SP BASE eq_refl eq_refl eq_refl eq_refl EERR KAB KI
               (fun x Hx => KB (ac_buf F) x ltac:(apply in_or_app; left; exact INB) Hx) KHI MI' ST' RT' RR' PEN' SZ0' SW'
               SYS'' eq_refl). }
     
    assert (EHF' : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + (ac_fr F + 2048 - ac_fr F) / 8 -> EQ m m' x)
      by exact (eqon_shadow_spanL6 m m' (ac_fr F) (ac_fr F + 2048) FR0 FR8 KHF).
    assert (SZV' : shz0 psegsAUS m' (V_A F) SAU_V_SIZE).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZV|]. intros a Ha. apply EHF'.
      exact (shadow_span_inL6 (ac_fr F) (ac_fr F + 2048) (V_A F) SAU_V_SIZE FR0 FR8 ltac:(Z.div_mod_to_equations; lia)
               ltac:(unfold V_A, SAU_V_OFF; lia) ltac:(unfold SAU_V_SIZE; lia) ltac:(unfold V_A, SAU_V_OFF, SAU_V_SIZE; lia) a Ha). }
     
    #[local] Ltac kimgR6 ACI KI := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [eassumption|];
      let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
      pose proof ACI as (iv & IN & L & H); let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; cbn in Hx;
      apply (KI iv x IN); clear - L H Hx; unfold A_DSLC_LO, A_DSLC_HI in *; lia.
    apply (KQ m' (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.SAU_TR_RRESET_L6) z5 z6 z7 z12 z13 z14 z15 z16 z17
             x20 x22 x24 z28 z29 z30 z31).
    -  
      exists c, LA, armed, p1, p2, p3, p4, A1, A2, A3, A4.
      assert (PZ' : Forall (fun b : aptrA * Z * Z => rw_cells psegsAUS m' (ab3_addr b + 16)
                      [CB (Z.to_nat (ab3_size b - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (ab3_size b - 16)))]) LA).
      { apply Forall_forall. intros b Hb. pose proof (proj1 (Forall_forall _ _) PZ b Hb) as RC. cbv beta in RC.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact RC|]. intros x Hx.
        pose proof (proj2 (BLA b Hb)) as B6.
        cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
        apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
      pose proof (Forall_inv PZ') as Z4. pose proof (Forall_inv (Forall_inv_tail PZ')) as Z3.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail PZ'))) as Z2.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail PZ')))) as Z1.
      cbv beta in Z1, Z2, Z3, Z4. cbn [ab3_addr ab3_size fst snd] in Z1, Z2, Z3, Z4.
      split; [exact V'|]. split; [exact REL|]. split; [destruct WF; constructor; assumption|].
      split.
      { rewrite EAR. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.arena_chain_keepA; [| exact CH].
        intros b A cs Hb H1 H2 RC.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact RC|].
        intros x Hx. apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
      split; [exact DA|]. split; [reflexivity|]. split; [exact HP'|].
      split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
      split; [exact AR|]. split; [kimgR6 ACI_DSLC KI|]. split; [kimgR6 ACI_DSLC KI|]. split; [kimgR6 ACI_DSLC KI|].
      split; [kimgR6 ACI_DSLC KI|]. split; [kimgR6 ACI_DSLC KI|]. split; [kimgR6 ACI_DSLC KI|]. split; [kimgR6 ACI_DSLC KI|].
      split; [exact SZV'|]. split; [exact BASE'|].
      destruct VHU as (VHW & VHR). split; [unfold shw in *; eapply wr_at_transport; [exact VHW| exact WM]| exact VHR].
    -  
      destruct SPR as ((j1 & S1) & S2 & (j3 & S3) & S4 & (j5 & S5) & S6 & FK & SZ & STF & SWF).
      pose proof (sv_cellsSAU_size sv) as E6.
      assert (SP0' : 0 <= ac_sp F) by lia.
      assert (EHF2 : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + 256 -> EQ m m' x).
      { intros x Hx. apply EHF'. replace (ac_fr F + 2048 - ac_fr F) with 2048 by lia. exact Hx. }
      assert (T : forall A cs, rw_cells psegsAUS m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^47 ->
                    rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply KS. lia. }
      assert (TF : forall A cs, rw_cells psegsAUS m A cs -> ac_fr F <= A -> A + Z.of_nat (cells_size cs) <= ac_fr F + 2048 ->
                     rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply KF; lia. }
      assert (TH : forall A cs, rw_cells psegsAUS m A cs -> shadow_of (ac_fr F) <= A ->
                     A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 256 -> rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply EHF2. lia. }
      unfold sprivSAU, fkprivSAU.
      unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_SLOT_FR2, SAU_S_OFF, SAU_TR_SAVES, SAU_V_OFF, SAU_V_SIZE, SAU_TR_MID, SAU_TR_LINE,
        SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *.
      split; [exists j1; eapply T; [exact S1| lia| zsz; lia]|].
      split; [eapply T; [exact S2| lia| zsz; lia]|].
      split; [exists j3; eapply T; [exact S3| lia| zsz; lia]|].
      split; [eapply T; [exact S4| lia| zsz; lia]|].
      split; [exists j5; eapply T; [exact S5| lia| zsz; lia]|].
      split; [eapply T; [exact S6| lia| lia]|].
      split.
      { destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j4 & K4) & K5 & K6 & K7).
        split; [eapply TF; [exact K1| lia| zsz; lia]|].
        split; [exists j2; eapply TF; [exact K2| lia| zsz; lia]|].
        split; [exists ln; eapply TF; [exact K3| lia| zsz; lia]|].
        split; [exists j4; eapply TF; [exact K4| lia| zsz; lia]|].
        split; [eapply TF; [exact K5| lia| zsz; lia]|].
        split; [eapply TH; [exact K6| lia| zsz; lia]|].
        eapply TH; [exact K7| lia| zsz; lia]. }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZ|]. intros a Ha.
        apply (eqon_shadow_spanL6 m m' (ac_sp F) (2^47) SP0' ltac:(Z.div_mod_to_equations; lia) KHS).
        eapply shadow_span_inL6; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.stk_eqon; [exact STF|]. intros a Ha. apply KS. lia. }
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shw_eqon; [exact SWF|]. intros a Ha.
        apply (eqon_shadow_spanL6 m m' (ac_sp F) (2^47) SP0' ltac:(Z.div_mod_to_equations; lia) KHS).
        eapply shadow_span_inL6; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. }
    -  
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans; [exact PR0|].
      exact (rreset_presSAU F K SPE RNG st m m' LA SP HP MU WM).
  Qed.
End FrRL6.
