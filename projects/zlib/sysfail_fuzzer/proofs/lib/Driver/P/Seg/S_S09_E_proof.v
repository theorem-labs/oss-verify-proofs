(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate S_S09_E_proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_ca_sound/MrP0/S0RdLib.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS SysState.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_memset TrampSysStmt TrampSysStmtS F_tramp_sysm_reset RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep RMallocTree RMalloc_iface RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S09_E.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 

 
Definition memset_postZS (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
    /\ rw_cells psegsS m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

Lemma memset_specZS : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegsS m dst [CB (Z.to_nat len) junk] -> mem_inv psegsS m ->
  evt psegsS (memset_postZS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_memset) fc None m (seg_rom psegsS)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (F_memset.memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold F_memset.memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

 
Lemma statics_cells_sizeS : forall armed far pad1 pad2 a b c e ih, cells_size (statics_cells armed far pad1 pad2 a b c e ih) = 88%nat.
Proof. reflexivity. Qed.

 
Lemma statics_recastS : forall m cs, rw_cells psegsS m PDSL_STATICS cs -> cells_size cs = 88%nat ->
  exists armed far pad1 pad2 a b c e ih,
    0 <= armed < 256 /\ 0 <= far < 256 /\ length pad1 = 3%nat /\ length pad2 = 3%nat /\ length ih = 48%nat /\
    rw_cells psegsS m PDSL_STATICS (statics_cells armed far pad1 pad2 a b c e ih).
Proof.
  intros m cs H S.
  assert (L : length (cells_bytes cs) = 88%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  set (bs := cells_bytes cs) in *.
  exists (bv_unsigned (nth 0 bs (Z_to_bv 8 0))), (bv_unsigned (nth 4 bs (Z_to_bv 8 0))),
         (firstn 3 (skipn 1 bs)), (firstn 3 (skipn 5 bs)),
         (zjunk (firstn 8 (skipn 8 bs))), (zjunk (firstn 8 (skipn 16 bs))), (zjunk (firstn 8 (skipn 24 bs))), (zjunk (firstn 8 (skipn 32 bs))),
         (skipn 40 bs).
  pose proof (bv_unsigned_in_range 8 (nth 0 bs (Z_to_bv 8 0))) as R0. pose proof (bv_unsigned_in_range 8 (nth 4 bs (Z_to_bv 8 0))) as R4.
  unfold bv_modulus in R0, R4. cbn in R0, R4.
  split; [lia|]. split; [lia|]. split; [rewrite length_firstn, length_skipn; lia|]. split; [rewrite length_firstn, length_skipn; lia|].
  split; [rewrite length_skipn; lia|].
  unfold statics_cells. eapply rw_cells_recast; [exact H| | | cbn; rewrite S; reflexivity].
  - cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
  - cbn [cells_bytes cbytes app]. rewrite !definitions.Z_to_bv_bv_unsigned.
    pose proof (junk8_C8 (firstn 8 (skipn 8 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
    pose proof (junk8_C8 (firstn 8 (skipn 16 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E2. cbn [cells_bytes cbytes] in E2. rewrite app_nil_r in E2.
    pose proof (junk8_C8 (firstn 8 (skipn 24 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E3. cbn [cells_bytes cbytes] in E3. rewrite app_nil_r in E3.
    pose proof (junk8_C8 (firstn 8 (skipn 32 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E4. cbn [cells_bytes cbytes] in E4. rewrite app_nil_r in E4.
    rewrite E1, E2, E3, E4, app_nil_r.
    fold bs. clearbody bs. clear -L.
    do 41 (destruct bs as [|? bs]; [discriminate L|]). cbn. reflexivity.
Qed.

 
 
 
Definition S_E0_RESET : Z := (addr! (AddrPS.f_target_run + 0xdb4)).    
Definition S_E0_BODY : Z := (addr! (AddrPS.f_target_run + 0xdc4)).     
Definition S_E0_TAIL : Z := (addr! (AddrPS.f_target_run + 0xdcc)).     
Definition S_RESET : Z := AddrPS.f_tramp_sysm_reset.

Local Ltac unf := unfold slregs, S_E0, S_E0_RESET, S_E0_FREE, S_E0_BODY, S_E0_TAIL, S_S0, S_RESET, S_FREE, S_VH_OFF, S_VH_END in *.
Local Ltac unband H := unfold SCONSTS, const_cellsS, S_BAND_OFF in H; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in H;
                       unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT in H.
Local Ltac reband := unfold SCONSTS, const_cellsS, S_BAND_OFF; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed];
                     unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT.

 
 
 
Lemma tr_E0aS : forall (Q : machine_state -> Prop) (SPF : Z) (k : sconst) (af rep armed far a b c e : Z) (pad1 pad2 ih : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> length ih = 48%nat ->
  SCONSTS m SPF k af rep -> rw_cells psegsS m PDSL_STATICS (statics_cells armed far pad1 pad2 a b c e ih) -> mem_inv psegsS m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     SCONSTS m' SPF k af rep ->
     rw_cells psegsS m' PDSL_STATICS (statics_cells armed far pad1 pad2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)) ->
     munch [(PDSL_STATICS + 8, PDSL_STATICS + 88)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_E0_FREE) x3 x4 y5 y6 y7 x8 (Z_to_bv 64 (PDSL_STATICS + 40)) y11 y12 y13 y14 y15 y16 y17
                          x20 x25 x26 y28 y29 y30 y31)
           F (Z_to_bv 64 S_RESET) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_E0) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB LIH BD STC MI K. unf.
  pose proof (munch_refl [(PDSL_STATICS + 8, PDSL_STATICS + 88)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold PDSL_STATICS in *. unfold S_TR_FRAME in SPB.
  unfold statics_cells in STC. unband BD.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply (proj1 (rw_cells_app psegsS _ _ [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] [CB 48 ih])) in STC.
  destruct STC as [ST1 ST2]. cbn [cells_size csize Nat.add] in ST2.
  call (memset_specZS (AddrPS.d_dsl_alloc_armed + 40) 0 48); [lia| lia| lia| lia| exact ST2| exact MI|].
  change (Z.to_nat 48) with 48%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  try (replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xdb4)))) with (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xdb4))) by (symmetry; apply ret_pc_even; [lia| reflexivity])).
  name_mem m2.
  assert (STC' : rw_cells psegsS m2 AddrPS.d_dsl_alloc_armed
                   ([C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
                    ++ [CB 48 (repeat (Z_to_bv 8 0) 48)])).
  { apply (proj2 (rw_cells_app psegsS m2 _ _ _)). split; [exact ST1| cbn [cells_size csize Nat.add]; exact POST]. }
   
  zstep.
  eapply K; [reband; assumption| unfold statics_cells, PDSL_STATICS; exact STC'| | exact WM| exact MI].
  eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

 
 
 
Lemma tr_E0_headS : forall (Q : machine_state -> Prop) (SPF : Z) (k : sconst) (af rep : Z) (v : vmc) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + S_V_OFF) v -> vmc_wf v -> SCONSTS m SPF k af rep ->
  (mv_arena v = 0 ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (pk_cfg k)) x26
                          x28 x29 x30 x31)
           F (Z_to_bv 64 S_S0) fc None m (seg_rom psegsS))) ->
  (mv_arena v <> 0 ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_arena v)) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (pk_cfg k)) x26
                          x28 x29 x30 x31)
           F (Z_to_bv 64 S_E0_BODY) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_E0_FREE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF BD K0 K1. unf. unfold S_TR_FRAME, S_V_OFF in *.
  pose proof (wf_arena v WF) as R1. unfold zu64 in R1.
  unband BD. vat_open V.
   
  zstep. zstep. zstep. destruct (Z.eq_dec (mv_arena v) 0) as [E0|N0].
  - br_t Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_f Br. clear Br. apply K1. exact N0.
Qed.

 
 
 
Lemma tr_E0_bodyS : forall (Q : machine_state -> Prop) (SPF A next t : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  0 < A -> A + 16 <= 2^64 -> 0 <= next < 2^64 ->
  rw_cells psegsS m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] ->
  evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_E0_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 next) (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17
                       x20 x25 x26 x28 x29 x30 x31)
               F (Z_to_bv 64 S_FREE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_E0_BODY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros A0 AB NR BLK K. unf.
   
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma tr_E0_tailS : forall (Q : machine_state -> Prop) (SPF next : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  0 <= next < 2^64 ->
  (next <> 0 ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 next) (Z_to_bv 64 next) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26
                          x28 x29 x30 x31)
           F (Z_to_bv 64 S_E0_BODY) fc None m (seg_rom psegsS))) ->
  (next = 0 ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26
                          x28 x29 x30 x31)
           F (Z_to_bv 64 S_S0) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 next) x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_E0_TAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR K1 K0. unf.
   
  zstep. zstep. destruct (Z.eq_dec next 0) as [E0|N0].
  - br_f Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_t Br. clear Br. apply K1. exact N0.
Qed.

 
 
 
Section FE0ProofS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LRE : LR_EMPTY_lawS librep.
  Hypothesis LRA : LR_FA_READY_lawS librep.

   
  Lemma byte_cells_agreeS : forall m A x y, rw_cells psegsS m A [C1 (Z_to_bv 8 x)] -> rw_cells psegsS m A [CB 1 [Z_to_bv 8 y]] ->
    0 <= x < 256 -> 0 <= y < 256 -> x = y.
  Proof.
    intros m A x y [[_ (_ & _ & B1)] _] [[_ (_ & _ & B2)] _] HX HY.
    specialize (B1 0%nat ltac:(cbn; lia)). specialize (B2 0%nat ltac:(cbn; lia)). cbn in B1, B2. rewrite B1 in B2.
    assert (E : bv_unsigned (Z_to_bv 8 x : bv 8) = bv_unsigned (Z_to_bv 8 y : bv 8)) by congruence.
    rewrite !Stdio_pure.unsigned_lit8 in E by assumption. exact E.
  Qed.

   
  Lemma sys_cells_staticsS : forall m m' (z : SysState.sysS),
    TrampSysStmtS.sys_cells m z -> munch [(PDSL_STATICS + 8, PDSL_STATICS + 88)] m m' -> wmono psegsS m m' ->
    TrampSysStmtS.sys_cells m' z.
  Proof.
    intros m m' z SC MU WM.
    unfold TrampSysStmtS.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
    pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK, PDSL_STATICS in *.
    split; [| split; [| split; [| split; [| split]]]].
    - eapply rw_cells_transport; [exact S1| exact MU| exact WM| cbn; lia].
    - eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
      rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
    - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. cbn. lia.
    - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). cbn. lia.
    - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. cbn. lia.
    - exact WF.
  Qed.

   
  Lemma sys_cells_imgS : forall m m' (z : SysState.sysS) (P : Z -> Z -> Prop),
    (forall A1 cs, rw_cells psegsS m A1 cs -> P A1 (Z.of_nat (cells_size cs)) -> rw_cells psegsS m' A1 cs) ->
    (forall A1 n, TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= A1 -> A1 + n <= TrampSysStmt.SYS_END AddrPS.d_fabsent -> P A1 n) ->
    TrampSysStmtS.sys_cells m z -> TrampSysStmtS.sys_cells m' z.
  Proof.
    intros m m' z P TR IMG SC.
    unfold TrampSysStmtS.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
    pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - apply (TR _ _ S1). apply IMG; cbn; lia.
    - apply (TR _ _ S2). apply IMG; [cbn; lia|].
      rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
    - apply (TR _ _ S3). apply IMG; [cbn; lia|].
      replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. cbn. lia.
    - apply (TR _ _ S4). apply IMG; [cbn; lia|].
      replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). cbn. lia.
    - exists junk. apply (TR _ _ S5). apply IMG; [cbn; lia|].
      replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. cbn. lia.
    - exact WF.
  Qed.

   
  Ltac dvcbn :=
    cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
         d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
         d_nbits d_sched32 d_alloc_n d_t
         sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
         sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
         sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t fst snd].

   
  Lemma arena_chain_frame_genS : forall st L m m' W head ar LA,
    arena_chain psegsS m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W m m' -> wmono psegsS m m' ->
    Forall (fun iv : Z * Z => ATOP <= fst iv \/ (AddrPS.img_lo <= fst iv /\ snd iv <= AddrPS.img_hi)) W ->
    arena_chain psegsS m' head ar LA.
  Proof.
    intros st L m m' W head ar LA CH HP SUB MU WM WB. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & R5). cbn in R4, R5.
      clear -WB R4 R5 TR E2. induction W as [|[l h] W IHW]; cbn; [exact I|]. inversion WB as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IHW; exact F2].
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma frag_E0a_proofS : S_S09_E.frag_E0a_stmtS librep hp.
  Proof.
    unfold S_S09_E.frag_E0a_stmtS. intros F K d st m s sv x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc
      SP MI SPR SL DC H0 (cs & CSS & STC) FRM.
    destruct MI as (c & LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SBUF
                    & MEMI & ST & AUXR).
     
    lazymatch type of AUXR with _ /\ _ => destruct AUXR as [AUX _] | _ => rename AUXR into AUX end.
    pose proof (LRE m d (pws c) LA LBL LR H0) as [-> DB0]. rewrite app_nil_r in HP.
    destruct (statics_recastS m cs STC CSS) as (armed & far & pad1 & pad2 & a & b & c0 & e & ih & AR & FAR0 & L1 & L2 & LIH & STC').
    assert (FAR : far = 1).
    { pose proof (LRA _ _ _ _ _ LR) as FA1.
      pose proof (proj1 (Startup_kit.rw_cells_app psegsS m PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1] _) STC') as [_ X]. cbn [cells_size csize Nat.add] in X.
      pose proof (proj1 (Startup_kit.rw_cells_app psegsS m _ [C1 (Z_to_bv 8 far)] _) X) as [X1 _].
      replace (PDSL_STATICS + Z.of_nat 4) with (PDSL_STATICS + 4) in X1 by lia.
      exact (byte_cells_agreeS m _ far 1 X1 FA1 FAR0 ltac:(lia)). }
    pose proof SPR as ((scr & SCRT) & BD & (line & LINE) & SAV).
    pose proof SP as ((A16 & ALO & ALO2 & AAB & AB47 & INB & KCF) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    unfold lregsS.
    pose proof ATOP_lo as AL.
    assert (E1 : AddrPS.img_hi <= 2^40) by (vm_compute; discriminate).
    assert (EST : PDSL_STATICS + 88 <= AddrPS.img_hi) by (vm_compute; discriminate).
    assert (E2 : 0 <= ARM_STACK_S) by (vm_compute; discriminate).
    assert (E3 : 0 <= S_DS_FRAME) by (vm_compute; discriminate).
    assert (E5 : 16 <= S_DS_FRAME) by (unfold S_DS_FRAME; lia).
    assert (E0 : 0 <= AddrPS.img_hi) by (vm_compute; discriminate).
    assert (SPLO : AddrPS.img_hi <= ac_sp F) by lia.
    assert (SPB0 : 0 <= ac_sp F /\ ac_sp F + 1232 <= 2^64) by (unfold S_TR_FRAME in *; lia).
    eapply (tr_E0aS _ (ac_sp F) (ac_k F) (ps_af s) (ps_rep s) armed far a b c0 e pad1 pad2 ih m FR fc);
      [exact SPLO| unfold S_TR_FRAME in *; lia| exact LIH| exact BD| exact STC'| exact MEMI|].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 BD' STC2 MU WM MI'.
    pose proof F_tramp_sysm_reset.tramp_sysm_reset_spec as TR.
    unfold TrampSysStmtS.tramp_sysm_reset_stmtS, TrampSysStmt.tramp_sysm_reset_stmt in TR.
    unfold slregs, S_RESET.
    eapply evt_mono; [eapply (TR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m' (DslZlibS.zt_sys (d_t d)) (ac_lo F))|].
    { unfold TrampSysStmt.sys_pre.
      assert (SPB : ac_sp F + S_TR_FRAME <= 2^64) by (unfold S_TR_FRAME in *; lia).
      unfold S_TR_FRAME in SPB.
      rewrite (unsigned_lit (ac_sp F)) by lia.
      split; [exact (sys_cells_staticsS m m' _ SYS MU WM)|].
      split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]|].
      split; [lia|]. split; [exact MI'|].
      split; [left; assert (E4 : TrampSysStmt.SYS_END AddrPS.d_fabsent <= AddrPS.img_hi) by (vm_compute; discriminate); unfold TrampSysStmt.SYS_END in *; lia|].
      vm_compute. discriminate. }
    intros ms' [r PO]. unfold TrampSysStmt.sys_post in PO.
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & SYS2).
    exists t0, t1, t2, (Z_to_bv 64 r), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m2.
    split.
    { replace (ret_pc (Z_to_bv 64 S_E0_FREE)) with (Z_to_bv 64 S_E0_FREE) by (symmetry; apply ret_pc_even; [unfold S_E0_FREE; lia| reflexivity]).
      unfold wz. reflexivity. }
     
    rewrite (unsigned_lit (ac_sp F)) in MU2, ST2 by lia. rewrite app_nil_r in MU2.
    assert (E4 : TrampSysStmt.SYS_END AddrPS.d_fabsent <= AddrPS.img_hi) by (vm_compute; discriminate).
    assert (MUT : munch [(PDSL_STATICS + 8, PDSL_STATICS + 88); (ac_sp F - 16, ac_sp F);
                         (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)] m m2).
    { eapply munch_trans; eapply munch_weaken; [| exact MU| | exact MU2]; unfold sub_fp; cbn [outside]; intros; lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in E4, MUT, MU2.
    assert (WMT : wmono psegsS m m2) by (eapply wmono_trans; [exact WM| exact WM2]).
    split; [exact FRM|].
    assert (LSP : ATOP <= ac_sp F - 16) by lia.
    split; [| split].
    -  
      exists c, LA. split.
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MUT| exact WMT|].
        rewrite vcells_size. unfold VSIZE, S_V_OFF. cbn. lia. }
      split; [exact REL|]. split; [destruct WF; constructor; dvcbn; assumption|].
      split. { eapply (arena_chain_frame_genS st); [exact CH| exact HP| intros b0 Hb0; apply in_or_app; right; exact Hb0| exact MUT| exact WMT|].
               constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd]; unfold PDSL_STATICS in *;
                 [right; lia| left; lia| right; lia]. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUT| exact WMT|].
               unfold rclient_write_ok, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP, PDSL_STATICS in *.
               constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
                 [right; left; lia| left; lia| right; left; lia]. }
      split. { exists armed, far. exists pad1, pad2. split; [exact AR|]. split; [exact FAR|]. split; [exact L1|]. split; [exact L2|].
               eapply rw_cells_transport; [exact STC2| exact MU2| exact WM2|]. unfold PDSL_STATICS in *. cbn. lia. }
       
      unfold BasePS. dvcbn.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
      pose proof DC as (DP & DCF & _).
      split. { unfold aef_cells in *. dvcbn. unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS in *.
               destruct AEF as (AEF1 & AEF2 & AEF3 & rest & LR' & AEF4).
               split; [| split; [| split]].
               - eapply rw_cells_transport; [exact AEF1| exact MUT| exact WMT| cbn; lia].
               - eapply rw_cells_transport; [exact AEF2| exact MUT| exact WMT| cbn; lia].
               - eapply rw_cells_transport; [exact AEF3| exact MUT| exact WMT| cbn; lia].
               - exists rest. split; [exact LR'|]. eapply rw_cells_transport; [exact AEF4| exact MUT| exact WMT|].
                 replace (Z.of_nat (cells_size [CB 4096 rest])) with 4096 by (vm_compute; reflexivity). cbn. lia. }
      split. { unfold PDSL_STATICS in *. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
               exists flags, mode, tail, bufbytes.
               split; [eapply rw_cells_transport; [exact F1| exact MUT| exact WMT| cbn; lia]|]. split; [exact F2|].
               split; [eapply rw_cells_transport; [exact F3| exact MUT| exact WMT| cbn; lia]| auto]. }
      split. { eapply bytes_at_transport; [exact PAY| exact MUT|]. rewrite to_bytes_length. rewrite DP in *. unfold zlength in *.
               unfold PDSL_STATICS in *. cbn. lia. }
      split. { eapply bytes_at_transport; [exact CFG| exact MUT|]. rewrite to_bytes_length. rewrite DCF in *. unfold zlength in *.
               unfold PDSL_STATICS in *. cbn. lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply rw_cells_transport; [exact ERR| exact MUT| exact WMT| unfold RERRNO, PDSL_STATICS in *; cbn; lia]|].
      split. { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST, PDSL_STATICS in *. destruct UP as [U1 U2].
               split; [eapply rw_cells_transport; [exact U1| exact MUT| exact WMT| cbn; lia]| eapply rw_cells_transport; [exact U2| exact MUT| exact WMT| cbn; lia]]. }
      split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI, PDSL_STATICS in *. intros a0 Ha. rewrite <- (UR a0 Ha). apply MUT.
               unfold wz. rewrite unsigned_lit by lia. cbn. lia. }
      split; [exact SYS2|].
      split. { destruct SBUF as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)).
               unfold sbufs_cellsS, S_SC_IO, S_SC_FILE, S_SC_ASTR, S_SER_WIN, PDSL_STATICS in *.
               split; [| split; [| split]].
               - exists io. eapply rw_cells_transport; [exact B1| exact MUT| exact WMT|].
                 replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). cbn. lia.
               - exists fb. eapply rw_cells_transport; [exact B2| exact MUT| exact WMT|].
                 replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). cbn. lia.
               - exists sa. eapply rw_cells_transport; [exact B3| exact MUT| exact WMT|].
                 replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). cbn. lia.
               - exists sw. eapply rw_cells_transport; [exact B4| exact MUT| exact WMT|].
                 replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). cbn. lia. }
      split; [exact BRK|]. split; [exact MI2|]. split; [exact ST2|].
      eapply rauxv_ok_frame; [exact AUX| exact MUT| exact WMT|].
      unfold PDSL_STATICS in *. apply Forall_forall. intros iv Hiv. cbn in Hiv.
      destruct Hiv as [<-|[<-|[<-|[]]]]; cbn [fst snd]; unfold RAUXV_CELL, S_TR_FRAME in *; lia.
    -  
      unfold sprivS. split; [| split; [| split]].
      + exists scr. eapply rw_cells_transport; [exact SCRT| exact MUT| exact WMT| unfold PDSL_STATICS in *; cbn; lia].
      + unfold SCONSTS in *. eapply rw_cells_transport; [exact BD'| exact MU2| exact WM2|].
        rewrite const_cellsS_size. unfold S_BAND_OFF. cbn. lia.
      + exists line. eapply rw_cells_transport; [exact LINE| exact MUT| exact WMT| unfold S_S_OFF, PDSL_STATICS in *; cbn; lia].
      + eapply rw_cells_transport; [exact SAV| exact MUT| exact WMT| unfold S_SAVES_OFF, PDSL_STATICS in *; cbn; lia].
    -  
      eapply (presS_of_munch2 F st LA); [exact HP| lia| lia| exact MUT| exact WMT|].
      unfold PLIB_W_LO, PLIB_W_HI, PDSL_STATICS in *.
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
        [right; lia| left; unfold S_TR_FRAME; lia| right; lia].
  Qed.

   
   
   
  Lemma bptr_eqb_trueS : forall p q : bptr, bptr_eqb p q = true -> p = q.
  Proof.
    intros [c1 z1] [c2 z2] E. unfold bptr_eqb in E. cbn in E. apply andb_prop in E. destruct E as [E1 E2].
    apply KEv.aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
  Qed.

  Lemma lb_remove_notinS : forall p LB, ~ In p (map blk_id LB) -> lb_remove p LB = LB.
  Proof.
    intros p LB. unfold lb_remove. induction LB as [|b LB IH]; intros H; [reflexivity|].
    rewrite filter_cons. cbn [map In] in H. destruct (decide _) as [Y|N].
    - rewrite IH; [reflexivity|]. intros H'. apply H. right. exact H'.
    - exfalso. destruct (bptr_eqb (blk_id b) p) eqn:E.
      + apply H. left. apply bptr_eqb_trueS in E. exact E.
      + apply N. cbn [negb]. exact I.
  Qed.

  Lemma lb_remove_midS : forall L1 b L2, List.NoDup (map blk_id (L1 ++ b :: L2)) -> lb_remove (blk_id b) (L1 ++ b :: L2) = L1 ++ L2.
  Proof.
    intros L1 b L2 ND. pose proof (List.NoDup_remove_2 _ _ _ ltac:(rewrite map_app in ND; cbn [map] in ND; exact ND)) as NI.
    rewrite in_app_iff in NI.
    induction L1 as [|x L1 IH]; cbn [app].
    - unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
      + exfalso. unfold bptr_eqb in Y. rewrite (proj2 (KEv.aptr_eqb_eq _ _) eq_refl), Z.eqb_refl in Y. exact Y.
      + apply lb_remove_notinS. intros H. apply NI. right. exact H.
    - unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
      + f_equal. apply IH. { cbn in ND. inversion ND; assumption. } intros [H|H]; apply NI; [left; right; exact H| right; exact H].
      + exfalso. apply N. destruct (bptr_eqb (blk_id x) (blk_id b)) eqn:E; [| exact I].
        apply bptr_eqb_trueS in E. exfalso. apply NI. left. left. exact E.
  Qed.

  Lemma rheap_pres_rpresS : forall L SP (X : Z -> Prop) m m', rheap_pres L SP m m' -> rpres L SP X m m'.
  Proof. intros L SP X m m' H a Ha HC _. exact (H a Ha HC). Qed.

  Lemma arena_chain_rpresS : forall L SP X m m' head ar LA,
    arena_chain psegsS m head ar LA -> rpres L SP X m m' -> (forall b, In b LA -> In b L) -> (forall a, X a -> SP <= a) ->
    SP >= AddrPS.img_hi -> (forall b, In b L -> blk_addr b + blk_size b <= SP) ->
    arena_chain psegsS m' head ar LA.
  Proof.
    intros L SP X m m' head ar LA CH PR SUB XS SPL BND. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - pose proof (BND _ (SUB _ (or_introl eq_refl))) as BB. cbn in BB.
      eapply rpres_rw_cells; [exact PR| exact CELLS| |].
      + right; right. exists (b', A, sz). split; [apply SUB; left; reflexivity| cbn; lia].
      + cbn. intros a Ha Xa. pose proof (XS a Xa). lia.
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Ltac crngS := unfold rclient_range, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD,
                  RMallocRep.RGOT_SSP, PDSL_STATICS, PAEF_BLOCK, PAEF_EXT, PGOT_STDOUT, PSTDOUT_CONST in *; right; left; cbn; lia.

  Lemma e0_loopS : forall ar LA F K (d : DS) st (m m0 : mem) (c : vmc) head (s : pslotsS) sv
      (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word) FR fc,
    spctx_okS F K -> dconstS K d ->
    arena_chain psegsS m head ar LA -> head <> 0 -> RHEAP st (ac_lb F ++ LA) m ->
    VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> 0 <= mv_arena c < 2^64 ->
    statics0S m -> BasePS F d st m ->
    sprivS F s sv m -> presS F (winSpS F) m0 m -> frm0 fc ->
    implM psegsS (free_blocksD raw_free ar d) st
      (fun r st' ms' => exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                               (fc' : bv 32) (m' : mem),
           ms' = MS (lregsS F y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 x20 x25 x26 y28 y29 y30 y31) FR' (wz S_S0) fc' None m'
                    (seg_rom psegsS)
           /\ frm0 fc' /\ snd r = d /\ FreedPS hp F d st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m0 m')
      (MS (lregsS F x1 x5 x6 x7 x8 (wz head) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) FR (wz S_E0_BODY) fc None m
          (seg_rom psegsS)).
  Proof.
    induction ar as [|[p t] ar IH]; intros LA F K d st m m0 c head s sv x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31
      FR fc SP DC CH HNZ HP V REL WF AR S0 BASE SPR PR0 FRM.
    { destruct (arena_chain_nil_inv _ _ _ _ CH) as [_ E0]. exfalso. exact (HNZ E0). }
    destruct LA as [|[[p' A] sz] LA]; [cbn in CH; contradiction|].
    cbn in CH. destruct CH as (-> & -> & -> & A0 & TR & next & CELLS & CH').
    pose proof SP as ((A16 & CE & ALO2 & AAB & AB47 & INB & KCF) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    pose proof ATOP_lo as AL.
    assert (E1 : AddrPS.img_hi <= 2^40) by (vm_compute; discriminate).
    assert (E0 : 0 <= AddrPS.img_hi) by (vm_compute; discriminate).
    assert (E5 : 16 <= S_DS_FRAME) by (unfold S_DS_FRAME; lia).
    assert (E2 : 0 <= ARM_STACK_S) by (vm_compute; discriminate).
    unfold S_TR_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; left; reflexivity)) as (B1 & B2 & B3 & B4 & B5).
    cbn in B1, B2, B3, B4, B5.
    pose proof (arena_head_range st _ m next ar LA CH' HP ltac:(intros b Hb; apply in_or_app; right; right; exact Hb)) as NR.
    unfold lregsS, wz in *.
    cbn [free_blocksD].
    apply implM_prefix'.
    eapply (tr_E0_bodyS _ (ac_sp F) A next t m FR fc); [lia| lia| exact NR| exact CELLS|].
    apply evt_done.
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SBUF & BRK & MEMI & ST & AUX).
    eapply implMD_bind with (Q1 := fun q st' ms' =>
        RMallocE.rfree_post_e (Z_to_bv 64 S_E0_TAIL) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                   (Z_to_bv 64 next) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + S_VH_END)) (Z_to_bv 64 1) x20 (Z_to_bv 64 16)
                   (Z_to_bv 64 S_FNV_PRIME) (Z_to_bv 64 255) (Z_to_bv 64 S_FNV_BASIS) x25 x26 (Z_to_bv 64 (ac_sp F + S_VH_OFF))
                   FR fc st (ac_lb F ++ (p, A, t) :: LA) p (ac_lo F) (ac_ab F) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) m (fst q) st' ms'
        /\ snd q = d).
    { eapply implMD_liftP.
      - pose proof RF_freeE.rfree_spec_e as FREE. unfold RMallocE.rfree_stmt_e in FREE. unfold S_FREE.
        eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m st (ac_lb F ++ (p, A, t) :: LA) p A t
                     (ac_lo F) (ac_ab F) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))));
          rewrite ?unsigned_lit by lia.
        + exact HP.
        + apply in_or_app. right. left. reflexivity.
        + exact AUX.
        + lia.
        + exact ST.
        + exact CE.
        + assert (EA : RFREE_STACK <= ARM_STACK_S + S_DS_FRAME) by (vm_compute; discriminate). lia.
        + unfold RATP, RERRNO in *. exact ERR.
        + exact MEMI.
        + reflexivity.
        + reflexivity.
      - intros a st' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros [] d2 st2 ms2 [PO EQD]. cbn [fst snd] in PO, EQD. subst d2.
    destruct PO as (PO & BRKM). unfold rfree_post in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR & FA & SOE & HEAP').
    rewrite (unsigned_lit (ac_sp F)) in ST', HPR by lia.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    change p with (blk_id (p, A, t)) in HPR, HEAP'. rewrite (lb_remove_midS _ _ _ ND) in HPR, HEAP'.
    unfold S_E0_TAIL. rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0xdcc))) by lia.
    pose proof (rheap_pres_rpresS _ _ (fun _ => False) _ _ HPR) as PR.
    assert (BND : forall b, In b (ac_lb F ++ LA) -> blk_addr b + blk_size b <= ac_sp F).
    { intros b Hb. assert (Hb' : In b (ac_lb F ++ (p, A, t) :: LA)) by (apply in_or_app; apply in_app_or in Hb; destruct Hb; [left; assumption| right; right; assumption]).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb') as (_ & _ & _ & R4 & _). lia. }
    assert (T : forall A1 cs, rw_cells psegsS m A1 cs -> rclient_range (ac_lb F ++ LA) (ac_sp F) A1 (Z.of_nat (cells_size cs)) -> rw_cells psegsS m' A1 cs).
    { intros A1 cs H R. eapply rpres_rw_cells; [exact PR| exact H| exact R| intros; exact (fun x => x)]. }
    assert (CH2 : arena_chain psegsS m' next ar LA).
    { eapply (arena_chain_rpresS (ac_lb F ++ LA) (ac_sp F) (fun _ => False)); [exact CH'| exact PR| intros b Hb; apply in_or_app; right; exact Hb| intros a Fa; destruct Fa| lia| exact BND]. }
    assert (V2 : VAT psegsS m' (ac_sp F + S_V_OFF) c) by (unfold VAT in *; apply (T _ _ V); left; unfold S_V_OFF; lia).
    assert (S02 : statics0S m').
    { destruct S0 as (armed & far & pad1 & pad2 & AR1 & FAR & L1 & L2 & STC). exists armed, far, pad1, pad2. repeat (split; [assumption|]).
      apply (T _ _ STC). crngS. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof DC as (DP & DCF & _).
    assert (BASE2 : BasePS F d st2 m').
    { split. { destruct AEF as (Q1 & Q2 & Q3 & rest & LR' & Q4). unfold aef_cells.
               split; [apply (T _ _ Q1); crngS|]. split; [apply (T _ _ Q2); crngS|]. split; [apply (T _ _ Q3); crngS|].
               exists rest. split; [exact LR'|]. apply (T _ _ Q4).
               replace (Z.of_nat (cells_size [CB 4096 rest])) with 4096 by (vm_compute; reflexivity). crngS. }
      split. { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
               split; [apply (T _ _ F1); crngS|]. split; [exact F2|]. split; [apply (T _ _ F3); crngS| auto]. }
      split. { eapply rpres_bytes_at; [exact PR| exact PAY| | intros; exact (fun x => x)]. right; right. exists (ac_buf F).
               split; [apply in_or_app; left; exact INB|]. rewrite to_bytes_length. rewrite DP in *. unfold zlength in *. lia. }
      split. { eapply rpres_bytes_at; [exact PR| exact CFG| | intros; exact (fun x => x)]. right; right. exists (ac_buf F).
               split; [apply in_or_app; left; exact INB|]. rewrite to_bytes_length. rewrite DCF in *. unfold zlength in *. lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [unfold RATP, RERRNO in *; exact ERR'|].
      split. { unfold stdout_ptr_cells in *. destruct UP as [U1 U2]. split; [apply (T _ _ U1)| apply (T _ _ U2)]; crngS. }
      split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. eapply rpres_none; [exact PR| lia| | intros X; exact X| apply UR; exact Ha].
               right; left. unfold ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP, RMallocRep.RERRNO. lia. }
      split. { apply (sys_cells_imgS m m' _ _ T); [intros A1 n L1 L2; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in L1, L2; crngS| exact SYS]. }
      split. { destruct SBUF as ((io & SB1) & (fb & SB2) & (sa & SB3) & (sw & SB4)).
               unfold sbufs_cellsS, S_SC_IO, S_SC_FILE, S_SC_ASTR, S_SER_WIN in *.
               split; [| split; [| split]].
               - exists io. apply (T _ _ SB1).
                 replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). crngS.
               - exists fb. apply (T _ _ SB2).
                 replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). crngS.
               - exists sa. apply (T _ _ SB3).
                 replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). crngS.
               - exists sw. apply (T _ _ SB4).
                 replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). crngS. }
      split; [apply BRKM; exact BRK|].
      split; [exact MI'|]. split; [exact ST'|]. exact AUX'. }
    assert (SPR2 : sprivS F s sv m').
    { destruct SPR as ((scr & Q1) & Q2 & (line & Q3) & Q4). unfold SCONSTS in *.
      split; [exists scr; apply (T _ _ Q1); left; lia|].
      split; [apply (T _ _ Q2); left; unfold S_BAND_OFF; lia|].
      split; [exists line; apply (T _ _ Q3); left; unfold S_S_OFF; lia| apply (T _ _ Q4); left; unfold S_SAVES_OFF; lia]. }
    assert (PR2 : presS F (winSpS F) m0 m').
    { eapply presS_trans; [exact PR0|]. eapply (presS_of_rpres F st ((p, A, t) :: LA) (fun _ => False)); [exact HP| | lia| intros a Fa; destruct Fa].
      eapply rpres_weaken; [exact PR| lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Fa; exact Fa]. }
    clear T PR HPR V S0 SPR PR0 BASE.
    apply implM_prefix'.
    eapply (tr_E0_tailS _ (ac_sp F) next m' FR fc); [exact NR| |].
    -  
      intros NZ. apply evt_done.
      eapply (IH LA F K d st2 m' m0 c next s sv); try eassumption.
    -  
      intros ->. apply evt_done.
      destruct ar as [|[b0 tb0] ar']; [| destruct LA as [|[[b' A'] sz'] LA']; cbn in CH2; [contradiction| destruct CH2 as (_ & _ & E0' & A0' & _); lia]].
      destruct (arena_chain_nil_inv _ _ _ _ CH2) as [-> _]. rewrite app_nil_r in HEAP'.
      cbn [free_blocksD]. apply implMD_ret. apply evt_done.
      do 20 eexists. split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR2| exact PR2]].
      exists c. split; [exact V2|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HEAP'|]. split; [exact S02| exact BASE2].
  Qed.

  Lemma frag_E0_proofS : S_S09_E.frag_E0_stmtS hp.
  Proof.
    unfold S_S09_E.frag_E0_stmtS. intros F K d st m s sv x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc
      SP EN SPR SL DC DINV FRM.
    destruct EN as (c & LA & V & REL & WF & CH & HP & S0 & BASE).
    pose proof SP as ((A16 & CE & ALO2 & AAB & AB47 & INB & KCF) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    pose proof SPR as (_ & BD & _).
    pose proof ATOP_lo as AL.
    assert (E1 : AddrPS.img_hi <= 2^40) by (vm_compute; discriminate).
    assert (E0 : 0 <= AddrPS.img_hi) by (vm_compute; discriminate).
    assert (E5 : 16 <= S_DS_FRAME) by (unfold S_DS_FRAME; lia).
    assert (E2 : 0 <= ARM_STACK_S) by (vm_compute; discriminate).
    unfold S_TR_FRAME in *.
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; exact Hb)) as HR.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { pose proof DC as (DP & DCF & _).
      eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (rewrite DP; lia). all: try (rewrite DCF; lia). all: exact (proj1 (VAT_lengths _ _ _ V)). }
    unfold lregsS, KLink.wz in *.
    unfold arena_releaseD. apply implMD_getD.
    apply implM_prefix'.
    eapply (tr_E0_headS _ (ac_sp F) (ac_k F) (ps_af s) (ps_rep s) c m FR fc); [lia| unfold S_TR_FRAME; lia| exact V| exact WFC| exact BD| |].
    -  
      intros EZ. apply evt_done. rewrite KCF. rewrite EZ in CH. destruct (d_arena d) as [|[b t] ar] eqn:EA.
      2:{ destruct LA as [|[[b' A] sz] LA']; cbn in CH; [contradiction| destruct CH as (_ & _ & E00 & A0 & _); lia]. }
      destruct (arena_chain_nil_inv _ _ _ _ CH) as [-> _]. rewrite app_nil_r in HP.
      cbn [free_blocksD]. apply implMD_ret. apply evt_done.
      do 20 eexists. split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR| apply presS_refl]].
      exists c. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact HR|]. split; [exact HP|]. split; [exact S0| exact BASE].
    -  
      intros NZ. apply evt_done. rewrite KCF.
      eapply (e0_loopS (d_arena d) LA F K d st m m c (mv_arena c) s sv); try eassumption. apply presS_refl.
  Qed.
End FE0ProofS.
