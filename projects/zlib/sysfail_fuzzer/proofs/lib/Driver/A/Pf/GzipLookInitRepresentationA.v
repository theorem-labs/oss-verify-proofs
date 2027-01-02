(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier InflateIeqApi.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA A_ir2Stmt A_i2Stmt A_irStmt A_iinitStmt A_i2ModelA A_initRepA A_i2wKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcHkStmtA UncompressInitStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2DtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_i2wKitA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 
Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.
 
Local Ltac tr4 X m' MU WM := match type of X with rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_4" in
  assert (Y : rw_cells sg m' a cs)
    by (eapply rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [disjoint_from fst snd cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK;
          rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; Z.div_mod_to_equations; lia]) end.
 
Local Ltac outK := cbn [outside fst snd]; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK;
             rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; Z.div_mod_to_equations; lia.

 
Local Ltac ung H F a :=
  apply unglueA in H; destruct H as [F H]; cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by lia] end.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require Import ZcIInitKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require Import UncompressInitKitA.
Lemma represented : forall (d : DS) (LBL : list ablk3) HA (m2 m3 m4 : mem) (spZ pv S : Z) (p : aptrA) (b : Prog.blk)
    (gr : Z -> Z) (nin : word) (j1 j2 : list byte),
  0 < S -> S mod 16 = 0 -> amem_rng S 7176 -> AddrAS.img_hi <= S -> S + 7176 <= 2 ^ 47 ->
  (S + 7176 <= spZ - 4352 \/ spZ - 112 <= S) ->
  AddrAS.img_hi <= pv -> amem_rng pv 112 -> 0 < pv -> pv mod 8 = 0 -> (pv + 112 <= S \/ S + 7176 <= pv) ->
  pv + 112 <= spZ - 4352 -> 17594333495296 <= spZ - 4352 -> spZ <= 2 ^ 47 ->
  wr_at psegsAS m2 S 7176 -> wr_at psegsAS m2 pv 112 -> wmono psegsAS m2 m3 -> wmono psegsAS m3 m4 ->
  rw_cells psegsAS m3 S (A_i2Stmt.ai2_fresh pv (A_ir2Stmt.ir2_wrap 31) (A_ir2Stmt.ir2_bits 31)) ->
  munch (irW spZ pv S) m3 m4 ->
  rw_cells psegsAS m3 pv [C8 nin] -> rw_cells psegsAS m3 (pv + 8) [C4 (wz 0)] ->
  rw_cells psegsAS m3 (pv + 24) [C8 (wz (bv8 j1 12))] -> rw_cells psegsAS m3 (pv + 32) [C4 (wz (bv4 j1 20))] ->
  rw_cells psegsAS m3 (pv + 104) [C8 (wz (bv8 j2 16))] ->
  A_irStmt.airA_cells1 m4 pv S AddrAS.f_zcalloc AddrAS.f_zcfree 0 (bv8 j2 8) (A_ir2Stmt.ir2_wrap 31)
    (A_ir2Stmt.ir2_bits 31) 0 ->
  ZiRepA.srep_infA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC)
    m4 (LibRepA.bmapA ([(b, (p, 7176))] ++ d_blocks d) ([(p, S, 7176)] ++ LBL)) HA pv
    (zr_strm (zret0 {| zs_total_in := 0; zs_total_out := 0;
                       zs_adler := if A_ir2Stmt.ir2_wrap 31 =? 0 then 0 else Z.land (A_ir2Stmt.ir2_wrap 31) 1;
                       zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK))
    (A_i2ModelA.init_st2A gr b (A_ir2Stmt.ir2_wrap 31) (A_ir2Stmt.ir2_bits 31)).
Proof.
  intros d LBL HA m2 m3 m4 spZ pv S p b gr nin j1 j2 SA0 S16 SAR SAI S47 SAP PVI PVR PV0 PV8 SAV PVL SPL SPH
    WRA WRP WM3 WM4 SCf MU4 Z0 Z8 Z24 Z32 Z104 C1.
  unfold irW in MU4. cbn [zr_rc zr_strm zret0].
  destruct C1 as (TI4 & TO4 & AD4 & SP4 & AS4 & RQ4 & W644 & W884 & SS4).
  assert (OK : A_ir2Stmt.ir2_ok 31) by (apply A_i2ModelA.ir2_okb_iff; vm_compute; reflexivity).
  pose proof (ir2_ok_rangesA 31 OK) as (WRR & WR).
  pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'. pose proof SAR as SAR'.
  unfold amem_rng, HIGHMEM_LO, SHB in SAR'.
  assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                         \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m4 (Mem.wa x) = m3 (Mem.wa x)).
  { intros x Hx. assert (X0 : 0 <= x < 2^64) by lia. apply (munch_keepA _ _ _ _ MU4 X0); outK. }
  destruct (A_initRepA.init_rep2A m3 m4 S pv b gr (A_ir2Stmt.ir2_wrap 31) (A_ir2Stmt.ir2_bits 31)
              ltac:(lia) ltac:(lia) SCf AG ltac:(lia) ltac:(lia) ltac:(lia) AS4 RQ4 W644 W884)
    as (IS1 & IS2 & IS3 & IS4 & IS5).
  unfold ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
  exists (A_i2ModelA.init_st2A gr b (A_ir2Stmt.ir2_wrap 31) (A_ir2Stmt.ir2_bits 31)).
  split; [apply A_i2ModelA.seqr_init2A; lia|].
  exists S, 0, 0. unfold ZiRepA.srep_infA_at_hz.
  unfold ZcHkStmtA.HKA_ZC. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.hka_hdr].
  split.
  { 

    ung TO4 T40 (pv + 56). ung TO4 T56 (pv + 64). ung TO4 T64 (pv + 72). ung TO4 T72 (pv + 80).
    ung TO4 T80 (pv + 88).
    destruct (z16_cellsA m4 (pv + 40) T40) as [T40' T48].
    tr4 Z0 m4 MU4 WM4. tr4 Z8 m4 MU4 WM4. tr4 Z24 m4 MU4 WM4. tr4 Z32 m4 MU4 WM4. tr4 Z104 m4 MU4 WM4.
    assert (LA : 0 <= Z.land (A_ir2Stmt.ir2_wrap 31) 1 <= 1)
      by (pose proof (Z.land_ones (A_ir2Stmt.ir2_wrap 31) 1 ltac:(lia)) as E; change (Z.ones 1) with 1 in E;
          rewrite E; pose proof (Z.mod_pos_bound (A_ir2Stmt.ir2_wrap 31) (2^1) ltac:(lia)); lia).
    unfold ZRepA.zsrepA. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
    split; [at_addr T56|]. split; [at_addr T64|]. split; [at_addr T72|]. split; [at_addr T80|].
    split; [at_addr TI4|]. split; [at_addr T40'|]. split; [at_addr TO4|]. split; [at_addr AD4|].
    split; [exists 0; split; [unfold ZiRepA.zmsg_infA; left; split; reflexivity| at_addr T48]|].
    split; [exists nin, (Z_to_bv 64 0), (Z_to_bv 64 (bv8 j1 12)), (Z_to_bv 64 (bv4 j1 20)), (Z_to_bv 64 (bv8 j2 16));
            split; [at_addr Z0_4| split; [at_addr Z8_4| split; [at_addr Z24_4| split; [at_addr Z32_4| at_addr Z104_4]]]]|].
    destruct (A_ir2Stmt.ir2_wrap 31 =? 0); repeat split; lia. }
  split; [rewrite A_i2ModelA.init_st2A_head; exact eq_refl|].
  split; [exact IS1|]. split; [exact IS2|]. split; [exact IS3|]. split; [exact IS4|].
  split; [intros H0; exfalso; apply H0; reflexivity|].
  split; [exact IS5|].
  split.
  { unfold ZiRepA.isk_blocksA. rewrite A_i2ModelA.init_st2A_self, A_i2ModelA.init_st2A_wblk. split; [| reflexivity].
    unfold ZRepA.grant_atA. exists (p, S, 7176).
    split; [cbn [LibRepA.bmapA app]; rewrite N.eqb_refl; reflexivity|].
    cbn [fst snd]. cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE]. lia. }
  split.
  { unfold ZiRepA.isk_wrA. cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
    split; [| split; [intros H0; exfalso; apply H0; reflexivity|]].
    - eapply wr_at_transport; [eapply wr_at_transport; [exact WRA| exact WM3]| exact WM4].
    - eapply wr_at_transport; [eapply wr_at_transport; [exact WRP| exact WM3]| exact WM4]. }
  split; [unfold ZiRepA.isk_apartA; cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE];
          split; [lia| intros H0; exfalso; apply H0; reflexivity]|].
  split.
  { unfold ZiRepA.isk_invA. rewrite A_i2ModelA.init_st2A_wblk, A_i2ModelA.init_st2A_wsize.
    cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [unfold amem_rng, HIGHMEM_LO, SHB; lia|].
    split; [lia|]. split; [exact PVR|]. split; [split; intros _; reflexivity|].
    split; [intros H0; exfalso; apply H0; reflexivity|]. split; [left; reflexivity|].
    split; intros H0; exfalso; apply H0; reflexivity. }
  unfold ZiRepA.isk_shA. split; [exact SP4| split; [exact SS4| intros H0; exfalso; apply H0; reflexivity]].
Qed.
