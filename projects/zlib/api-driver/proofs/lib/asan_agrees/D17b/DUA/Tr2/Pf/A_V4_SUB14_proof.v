(*                           (                 ; api r2          ASAN, pin                     , lps         ): the PROOF of row
   A_V4_SUB14 = A_V_stmts.V_check_stmtA 2 (the VM check "count", entry A_V_COUNT = target_run+0x2a58) and V_check_stmtA 5
   (the VM check "slot", entry A_V_SLOT = target_run+0x2a04); statement D17b/DUA/Tr2/Seg/A_V_stmts.v of              
   (        , placed;                    the target, no other edition). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_V4_SUB14_proof.
   Shape:              's ASan A_V2_SUB0_proof (Section hypotheses = A_Vfr_lib's list; T_noteA / T_shortA of               's
   A_Vfr_lib v1 33721701) and my AU proof AU_V4_SUB14_proof (        ) for the two arms' logic. Route: the 11-15 ASan        
   D17b/DUA/Sp/A_fr_V1A.v C_countA / C_slotA (replay 0). r2 changes:
   - the walks: my D17b/DUA/Tr2/Pf/A_V4_SUB14_walk (        , footprint form over A_tr_J.lregs0;                    reuse
     it): the ASan arms read their operand bytes INLINE (each after its zero shadow byte), so there is no read site: one
     walk per arm from the entry to the line's dsl_vnote, then the compare site (A_tr_VCMP.A_tr_VCMP3 for count, the
     walk's A_tr_VCMP4 for slot) or the fail tail through A_S06_VOP_wH.A_tr_VUj (the unknown / range lines);
   - the walk's four counter-pointer slot words (s1 + 504 / 384 / 24 / 416) from sprivXA's frame record (ArmStmtA
     aflo_cells words 63 / 48 / 3 / 52; local cnt_slotsA in the style of A_tr_closeA.aframe_tail_slotsA, which it uses);
   - the model's reads pointwise by KM.dsl_u8_eval / KM.dsl_u32_eval and the in-frame read equations (local u8f_inA /
     u32f_inA over KM.u8f_in / KM.u32f_sim and A_Vchk_lib.u32_fun_inV); one close A_Vfr_lib.vpc_closeA after the reads.
   Section hypotheses: A_Vfr_lib's = the 11-15 A_fr_V0A.v l.150-177 list, nothing else. Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit FrameA FrameOccA Callee6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpClose.   (* afrag_openA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS ArmKitM2A A_hsiteA A_zallocA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH A_tr_VCMP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_V4_SUB14_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_Vfr_lib.   (* LAST: the shared VM-frame pieces *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.
Module PF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.
Module PLN := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.
Module KM := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.
Module HA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.
Module CA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_closeA.
Module VW := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_V4_SUB14_walk.
Module AVF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_Vfr_lib.

(* ------------------------------------------------------------------ *)
(** ** image-free helpers *)
(* ------------------------------------------------------------------ *)
(** the four lines call no float conversion, whatever the values *)
Lemma fpc_count_unkA : forall a : Z,
  PL.fp_calls (length PF.FMT_expect_count_unknown) PF.FMT_expect_count_unknown [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
Lemma fpc_countA : forall (a b c : Z) (str : list Z),
  PL.fp_calls (length PF.FMT_expect_count) PF.FMT_expect_count [PL.PA_u a; PL.PA_lu b; PL.PA_lu c; PL.PA_s str] = [].
Proof. intros a b c str. vm_compute. reflexivity. Qed.
Lemma fpc_slot_rangeA : forall a : Z,
  PL.fp_calls (length PF.FMT_expect_slot_range) PF.FMT_expect_slot_range [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
Lemma fpc_slotA : forall (a b c : Z) (str : list Z),
  PL.fp_calls (length PF.FMT_expect_slot) PF.FMT_expect_slot [PL.PA_u a; PL.PA_u b; PL.PA_i c; PL.PA_s str] = [].
Proof. intros a b c str. vm_compute. reflexivity. Qed.

(** "(unsigned)kind": a small kind is its own low word (DslBytes.two32, not ZIface.two32) *)
Lemma m32_smallA : forall x, 0 <= x < 2^32 -> m32 x = x.
Proof. intros x H. rewrite m32_mod. apply Z.mod_small. unfold DslBytes.two32. lia. Qed.

Lemma ZN_natA : forall z : Z, N.to_nat (Z.to_N z) = Z.to_nat z.
Proof. intros [|p|p]; reflexivity. Qed.

(** the model's handle at [slot] against V.h[slot] (VmRepA.hs_rel) *)
Lemma hkind_relA : forall (hp : option DslZlib.zobj -> Z -> Prop) hs cs slot kd p n,
  hs_rel hp hs cs -> 0 <= slot -> (Z.to_nat slot < length hs)%nat ->
  nth_error cs (Z.to_nat slot) = Some (kd, p, n) ->
  h_kind (nthN (Z.to_N slot) hs h_empty) = kd.
Proof.
  intros hp hs cs slot kd p n R S0 LT NTH.
  rewrite nthN_nth, ZN_natA.
  pose proof (hs_rel_nth hp hs cs (Z.to_nat slot) h_empty (0, 0, 0) R LT) as HR.
  assert (EN : nth (Z.to_nat slot) cs (0, 0, 0) = (kd, p, n)) by (apply nth_error_nth; exact NTH).
  rewrite EN in HR. unfold h_rel in HR. cbv beta iota in HR. destruct HR as (EK & _). symmetry. exact EK.
Qed.

(** the model's in-frame reads as the walk's inline byte reads *)
Lemma u8f_inA : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> d_pc d < d_fe d ->
  KM.u8f d = (zbyte_at (to_bytes (d_prog d)) (d_pc d), sd_pc d (d_pc d + 1)).
Proof. intros d FB P0 LT. rewrite (KM.u8f_in d LT), (HA.zbyte_at_to_bytesA (d_prog d) (d_pc d) FB P0). reflexivity. Qed.
Lemma u32f_inA : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> d_pc d + 4 <= d_fe d ->
  KM.u32f d = (zbyte_at (to_bytes (d_prog d)) (d_pc d) + 256 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 1)
               + 65536 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 2) + 16777216 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 3),
               sd_pc d (d_pc d + 4)).
Proof.
  intros d FB P0 LE. rewrite (KM.u32f_sim d FB ltac:(lia)).
  rewrite (u32_fun_inV (d_fe d) (to_bytes (d_prog d)) (d_pc d) P0 LE). reflexivity.
Qed.

(** the count arm's two reads at an in-frame cursor (pc + 5 <= fe): sel, then want, the state at pc + 5 *)
Lemma cnt_readsA : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> d_pc d + 5 <= d_fe d ->
  KM.u8f d = (zbyte_at (to_bytes (d_prog d)) (d_pc d), sd_pc d (d_pc d + 1))
  /\ KM.u32f (sd_pc d (d_pc d + 1))
     = (zbyte_at (to_bytes (d_prog d)) (d_pc d + 1) + 256 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 2)
        + 65536 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 3) + 16777216 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 4),
        sd_pc d (d_pc d + 5)).
Proof.
  intros d FB P0 LE. split; [apply u8f_inA; [exact FB| exact P0| lia]|].
  assert (Eg : d_prog (sd_pc d (d_pc d + 1)) = d_prog d) by reflexivity.
  assert (Ep : d_pc (sd_pc d (d_pc d + 1)) = d_pc d + 1) by reflexivity.
  assert (Ef : d_fe (sd_pc d (d_pc d + 1)) = d_fe d) by reflexivity.
  rewrite (u32f_inA (sd_pc d (d_pc d + 1))); [| rewrite Eg; exact FB| rewrite Ep; lia| rewrite Ep, Ef; lia].
  rewrite Eg, Ep, KM.sd_pc_sd_pc.
  replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. replace (d_pc d + 1 + 2) with (d_pc d + 3) by lia.
  replace (d_pc d + 1 + 3) with (d_pc d + 4) by lia. replace (d_pc d + 1 + 4) with (d_pc d + 5) by lia. reflexivity.
Qed.

(** the slot arm's two reads at an in-frame cursor (pc + 2 <= fe): slot, then kind, the state at pc + 2 *)
Lemma slot_readsA : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> d_pc d + 2 <= d_fe d ->
  KM.u8f d = (zbyte_at (to_bytes (d_prog d)) (d_pc d), sd_pc d (d_pc d + 1))
  /\ KM.u8f (sd_pc d (d_pc d + 1)) = (zbyte_at (to_bytes (d_prog d)) (d_pc d + 1), sd_pc d (d_pc d + 2)).
Proof.
  intros d FB P0 LE. split; [apply u8f_inA; [exact FB| exact P0| lia]|].
  assert (Eg : d_prog (sd_pc d (d_pc d + 1)) = d_prog d) by reflexivity.
  assert (Ep : d_pc (sd_pc d (d_pc d + 1)) = d_pc d + 1) by reflexivity.
  assert (Ef : d_fe (sd_pc d (d_pc d + 1)) = d_fe d) by reflexivity.
  rewrite (u8f_inA (sd_pc d (d_pc d + 1))); [| rewrite Eg; exact FB| rewrite Ep; lia| rewrite Ep, Ef; lia].
  rewrite Eg, Ep, KM.sd_pc_sd_pc. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** ** the count arm's four counter pointers (my walk's SL504 / SL384 / SL24 / SL416) from sprivXA's frame record:
    ArmStmtA.aflo_cells words 63 (FB + 560 = V + 80), 48 (V + 88), 3 (FB + 576 = V + 96), 52 (V + 104) *)
(* ------------------------------------------------------------------ *)
Section CntSlots.
  Context {rc : runConstT}.
  Lemma cnt_slotsA : forall F SPE T sv (m : mem), sprivXA F SPE T sv m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 504)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.C8 (Z_to_bv 64 (V_A F + 80))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 384)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.C8 (Z_to_bv 64 (V_A F + 88))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 24)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.C8 (Z_to_bv 64 (V_A F + 96))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 416)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.C8 (Z_to_bv 64 (V_A F + 104))].
  Proof.
    intros F SPE T sv m SPX.
    destruct SPX as ((X & hv & sn & sw & h2 & SPA) & _). destruct SPA as (fsv & _ & AF & _).
    pose proof (CA.aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AF) as (SL384 & SL416 & _ & _).
    unfold aframeA, aframe_cells in AF. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in AF.
    destruct AF as [H _]. unfold aflo_cells in H.
    split; [| split; [exact SL384| split; [| exact SL416]]].
    - pose proof (CA.rw_cells_takeA _ _ _ 1 (CA.rw_cells_skipA _ _ _ 63 H)) as H1.
      cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1.
      replace (ac_fr F + 560) with (V_A F + 80) in H1 by (unfold V_A, A_V_OFF; lia). exact H1.
    - pose proof (CA.rw_cells_takeA _ _ _ 1 (CA.rw_cells_skipA _ _ _ 3 H)) as H1.
      cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1.
      replace (ac_fr F + 576) with (V_A F + 96) in H1 by (unfold V_A, A_V_OFF; lia). exact H1.
  Qed.
End CntSlots.

Section ProofA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the exit path's cells: a Variable of V_check_stmtA, unused by these arms *)
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  (* the 11-15 A_fr_V0A.v l.150-177 list, word for word in A_Vfr_lib's r2 form (as              's A_V2_SUB0_proof) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegs m (shadow_of AddrA.d_stdout) [Z_to_bv 8 0].
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.

  #[local] Abbreviation VPOST := (vpostA librep hp AI glob_shzA).
  #[local] Abbreviation T_shortV := (AVF.T_shortA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD
                                ACI_STDC ACI_AUXV ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG).
  #[local] Abbreviation T_noteV := (AVF.T_noteA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD
                               ACI_STDC ACI_AUXV ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG).
  #[local] Abbreviation vpc_closeV := (AVF.vpc_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF).
  #[local] Abbreviation vrd_factsV := (AVF.vrd_factsA librep hp AI glob_shzA).

  (* ------------------------------------------------------------------ *)
  (** ** the row, part 1: V_check_stmtA 2 (11-15 C_countA): short | sel, want (inline), sel > 3 -> the unknown line ;
      else got = the counter, the want/got line, the compare at A_TR_VCMP3 (s2 = want, s3 = got) *)
  (* ------------------------------------------------------------------ *)
  Theorem A_V4_SUB14_count : V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 2.
  Proof.
    unfold V_check_stmtA.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK PC1 SUB E11 E13 E14 E15.
    subst x11 x13 x14 x15.
    destruct ROOM as (RM1 & RM2 & RM3).
    change (A_V_ENTRY 2) with A_V_COUNT.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G0 & G1 & G2 & G3 & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_prog _ WF) as FB.
    unfold A_TRF_SIZE in ESP.
    (* the model: vop_checkD's count branch *)
    unfold vop_checkD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_bind_assocV. apply implMDA_pure_bindV.
    cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT. cbn [Z.eqb Pos.eqb]. cbv iota.
    change (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                   x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
              x16 x17 x18 x19 x20 x28 x29 x30 x31).
    replace (wz (ac_pay F)) with (wz (mv_prog c)) by (rewrite E1; reflexivity).
    replace (wz (d_fe d)) with (wz (mv_frame_end c)) by (rewrite E5; reflexivity).
    replace (wz (d_pc d - 1)) with (wz (mv_pc c - 1)) by (rewrite E3; reflexivity).
    replace (wz (d_pc d)) with (wz (mv_pc c)) by (rewrite E3; reflexivity).
    assert (PLP : 0 < zlength (d_prog d) -> True) by (intros; exact I).
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 4) as [LE4|GT4].
    - (* short: the "expect count short FAIL" line *)
      replace ((5 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE4 CUR; lia).
      cbn [negb]. cbv iota.
      assert (PL0 : 0 < zlength (d_prog d) \/ zlength (d_prog d) = 0) by (unfold zlength; lia).
      apply A_zallocA.implMDA_prefix.
      (* the walk's premises need the payload facts; at a short frame only its short exit is taken, but the premises
         are those of the whole arm: read them from the invariant when the program is non-empty, and from the frame's
         emptiness otherwise is not needed (the short exit precedes every read) *)
      destruct (Z_lt_le_dec 0 (zlength (d_prog d))) as [NE|EM].
      + pose proof (vrd_factsV F K SPE RNG d st m c SP FP MC NE)
          as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PLn0 & PLO & RPG & RPS & SZ0P).
        pose proof PRE as (_ & V8 & _ & _ & PLn & LEc & FEL & PP0 & SEP).
        pose proof (cnt_slotsA F SPE T sv m SPR) as (SL504 & SL384 & SL24 & SL416).
        apply (VW.A_tr_VCN RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c (to_bytes (d_prog d)) m FR fc);
          [ exact VIM
          | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
          | exact V8 | exact V | exact WFC | exact MEMI | exact PB | exact PLn | exact LEc | exact FEL
          | clear - PP0; lia
          | clear - PLO ALS AAB AB47 ESP; unfold ARM_STACK_A in *; lia
          | exact SEP | exact SZ0P | exact SZV | exact RVA
          | clear - VF ALS ESP; unfold ARM_STACK_A, VSIZE in *; lia
          | clear - ESP AAB AB47; lia
          | exact SL504 | exact SL384 | exact SL24 | exact SL416
          | exact FP6 | exact FP7 | exact RPG | exact RPS
          | eapply ExecF.rng_sub'; [exact FP1| clear - TOP ALS ESP; unfold ARM_STACK_A in *; lia]
          | exact FP3 | | | ].
        2:{ intros m' y13 y14 y15 y16 GT. exfalso. rewrite E3, E5 in GT. clear - LE4 GT. lia. }
        2:{ intros m' y16 GT. exfalso. rewrite E3, E5 in GT. clear - LE4 GT. lia. }
        intros y10 y12 _. apply ExecF.evtF_done. cbv beta.
        rewrite E3, E5.
        (* T_shortA v1: x20 is vacuous (s4 = wz 1 in its state), x21 = wz 1 (lregs0's s5): every register by name *)
        eapply (T_shortV F K SPE RNG d st m T sv c PF.FMT_expect_count_short _ AddrA.d_dsl____str__9
                  x1 x5 x6 x7 y10 y12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d)) x16 x17 x18 x19 (wz 1) (wz 1)
                  x28 x29 x30 x31 FR fc);
          [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
          | vm_compute; reflexivity
          | apply PLN.line_expect_count_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | clear - RM2; lia
          | clear - RM1; lia ].
      + (* an empty program: frame_end = pc = 0, still the short exit; the walk needs the payload facts, so this case
           is closed through the same walk with the read premises the invariant gives for the empty program *)
        exfalso. clear - PC1 CUR EM. unfold zlength in *. lia.
    - (* sel, want (inline reads), the line, the compare *)
      replace ((5 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT4 CUR; lia).
      cbn [negb]. cbv iota.
      destruct (cnt_readsA d FB ltac:(clear - CUR; lia) ltac:(clear - CUR GT4; lia)) as (EU8 & EU32).
      apply implMDA_bind_assocV.
      eapply (implMDA_bind_evalA RNG _ _ d (zbyte_at (to_bytes (d_prog d)) (d_pc d)) (sd_pc d (d_pc d + 1)) st);
        [ rewrite KM.dsl_u8_eval, EU8; reflexivity | ].
      cbv beta. apply implMDA_bind_assocV.
      eapply (implMDA_bind_evalA RNG _ _ (sd_pc d (d_pc d + 1))
                (zbyte_at (to_bytes (d_prog d)) (d_pc d + 1) + 256 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 2)
                 + 65536 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 3) + 16777216 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 4))
                (sd_pc d (d_pc d + 5)) st);
        [ rewrite KM.dsl_u32_eval, EU32; reflexivity | ].
      cbv beta. apply implMDA_bind_assocV. apply A_zallocA.implMDA_getD. cbv beta zeta.
      change (d_steps (sd_pc d (d_pc d + 5))) with (d_steps d).
      change (d_n_ok (sd_pc d (d_pc d + 5))) with (d_n_ok d).
      change (d_n_liberr (sd_pc d (d_pc d + 5))) with (d_n_liberr d).
      change (d_n_skip (sd_pc d (d_pc d + 5))) with (d_n_skip d).
      assert (NE : 0 < zlength (d_prog d)) by (clear - CUR GT4; unfold zlength in *; lia).
      pose proof (vrd_factsV F K SPE RNG d st m c SP FP MC NE)
        as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PLn0 & PLO & RPG & RPS & SZ0P).
      pose proof PRE as (_ & V8 & _ & _ & PLn & LEc & FEL & PP0 & SEP).
      pose proof (cnt_slotsA F SPE T sv m SPR) as (SL504 & SL384 & SL24 & SL416).
      (* the D-state after the reads, and its numeric room *)
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 5)) + 239 < 2^63) by (cbn [d_out_bytes sd_pc]; clear - RM2; lia).
      assert (NF2 : d_n_fail (sd_pc d (d_pc d + 5)) + 1 < 2^63) by (cbn [d_n_fail sd_pc]; clear - RM1; lia).
      assert (PCR : d_pc d <= d_pc d + 5 <= d_fe d) by (clear - CUR GT4; lia).
      (* the machine: the arm, with its inline reads *)
      apply A_zallocA.implMDA_prefix.
      apply (VW.A_tr_VCN RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c (to_bytes (d_prog d)) m FR fc);
        [ exact VIM
        | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
        | exact V8 | exact V | exact WFC | exact MEMI | exact PB | exact PLn | exact LEc | exact FEL
        | clear - PP0; lia
        | clear - PLO ALS AAB AB47 ESP; unfold ARM_STACK_A in *; lia
        | exact SEP | exact SZ0P | exact SZV | exact RVA
        | clear - VF ALS ESP; unfold ARM_STACK_A, VSIZE in *; lia
        | clear - ESP AAB AB47; lia
        | exact SL504 | exact SL384 | exact SL24 | exact SL416
        | exact FP6 | exact FP7 | exact RPG | exact RPS
        | eapply ExecF.rng_sub'; [exact FP1| clear - TOP ALS ESP; unfold ARM_STACK_A in *; lia]
        | exact FP3 | | | ].
      + (* short: not this branch *)
        intros y10 y12 LE. exfalso. rewrite E3, E5 in LE. clear - LE GT4. lia.
      + (* sel > 3: the unknown line, then the fail tail through + 0x4be0 *)
        intros m' y13 y14 y15 y16 _ GE4 V' MU' WM' MI'.
        rewrite E3 in GE4, V' |- *.
        apply ExecF.evtF_done. cbv beta.
        assert (SR : 0 <= zbyte_at (to_bytes (d_prog d)) (d_pc d) < 256) by apply zbyte_at_range.
        replace (3 <? zbyte_at (to_bytes (d_prog d)) (d_pc d)) with true by (symmetry; apply Z.ltb_lt; clear - GE4; lia).
        cbv iota.
        assert (CL : MINV F RNG (sd_pc d (d_pc d + 5)) st m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m m').
        { eapply (vpc_closeV F K SPE RNG d st m m' T sv c LA LBL errv (d_pc d + 5) SP MO SPR);
            [ exact PCR | exact V' | exact MU' | exact WM' | exact MI' ]. }
        destruct CL as ((c2 & MC2) & SPR2 & PR2).
        destruct (note_s1_premsA F K SPE m' SP) as (NS1 & NS2 & NS3 & NS4).
        unfold lregs0.
        eapply ImplAKit.implMDA_mono.
        { eapply (T_noteV F K SPE RNG (sd_pc d (d_pc d + 5)) st m' T sv c2 PF.FMT_expect_count_unknown _
                    [PL.PA_u (zbyte_at (to_bytes (d_prog d)) (d_pc d))]
                    AddrA.d_dsl____str__10 (ac_s1 F) A_TR_VUJ [] false);
            [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
            | exact NS1 | exact NS2 | exact NS3 | exact NS4
            | vm_compute; reflexivity
            | cbn [NS.args_staticA NS.arg_staticA app];
              split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]| exact I]
            | apply PLN.line_expect_count_unknown; clear - SR; lia
            | apply fpc_count_unkA
            | unfold zlength; rewrite !length_app; pose proof (udecZ_lenU0 (zbyte_at (to_bytes (d_prog d)) (d_pc d))) as UL;
              cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - UL; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | exact OB2 | exact NF2
            | apply ret_pc_even; clear; unfold A_TR_VUJ; lia
            | ].
          intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
          eapply (A_tr_VUj RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m'' FR' fc').
          apply ExecF.evtF_done. apply HQ. }
        intros r s' RNG' ms' PO. eapply (AVF.vpost_earlierA librep hp AI glob_shzA); [exact PR2| exact PO].
      + (* sel < 4: the counter, the want/got line, the compare *)
        intros m' y16 _ LT4 V' MU' WM' MI'. cbv zeta.
        rewrite E3 in LT4, V' |- *.
        apply ExecF.evtF_done. cbv beta.
        assert (SR : 0 <= zbyte_at (to_bytes (d_prog d)) (d_pc d) < 256) by apply zbyte_at_range.
        replace (3 <? zbyte_at (to_bytes (d_prog d)) (d_pc d)) with false by (symmetry; apply Z.ltb_ge; clear - LT4; lia).
        cbv iota.
        remember (zbyte_at (to_bytes (d_prog d)) (d_pc d)) as sel eqn:ESEL.
        remember (zbyte_at (to_bytes (d_prog d)) (d_pc d + 1) + 256 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 2)
                  + 65536 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 3) + 16777216 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 4))
          as want eqn:EWANT.
        assert (WR : 0 <= want < 2^64).
        { subst want. pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d + 1)).
          pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d + 2)).
          pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d + 3)).
          pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d + 4)). lia. }
        remember (if sel =? 0 then d_steps d else if sel =? 1 then d_n_ok d else if sel =? 2 then d_n_liberr d else d_n_skip d)
          as got eqn:EG0.
        assert (EGOT : VW.count_gotA sel c = got)
          by (rewrite EG0; unfold VW.count_gotA; rewrite G0, G1, G2, G3; reflexivity).
        rewrite EGOT.
        assert (GR : 0 <= got < 2^64).
        { pose proof (vw_steps _ WF) as Q0. pose proof (vw_n_ok _ WF) as Q1. pose proof (vw_n_liberr _ WF) as Q2.
          pose proof (vw_n_skip _ WF) as Q3. pose proof (vw_budget _ WF) as QB.
          assert (QM : d_step_max d <= 65536) by (destruct (vw_step_max _ WF) as [X|[X|[X|X]]]; rewrite X; clear; lia).
          subst got. clear - Q0 Q1 Q2 Q3 QB QM.
          destruct (sel =? 0); [lia|]. destruct (sel =? 1); [lia|]. destruct (sel =? 2); lia. }
        assert (CL : MINV F RNG (sd_pc d (d_pc d + 5)) st m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m m').
        { eapply (vpc_closeV F K SPE RNG d st m m' T sv c LA LBL errv (d_pc d + 5) SP MO SPR);
            [ exact PCR | exact V' | exact MU' | exact WM' | exact MI' ]. }
        destruct CL as ((c2 & MC2) & SPR2 & PR2).
        destruct (note_s1_premsA F K SPE m' SP) as (NS1 & NS2 & NS3 & NS4).
        unfold lregs0.
        eapply ImplAKit.implMDA_mono.
        { eapply (T_noteV F K SPE RNG (sd_pc d (d_pc d + 5)) st m' T sv c2 PF.FMT_expect_count _
                    [PL.PA_u sel; PL.PA_lu want; PL.PA_lu got;
                     PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail (want =? got))]
                    AddrA.d_dsl____str__11 (ac_s1 F) A_TR_VCMP3 [] (want =? got));
            [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
            | exact NS1 | exact NS2 | exact NS3 | exact NS4
            | vm_compute; reflexivity
            | cbn [NS.args_staticA NS.arg_staticA app];
              split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]|];
              split; [split; [exact WR| apply unsigned_lit; exact WR]|];
              split; [split; [exact GR| apply unsigned_lit; exact GR]|];
              split; [apply pf_staticV| exact I]
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
              apply PLN.line_expect_count; [clear - SR; lia| exact WR| exact GR]
            | apply fpc_countA
            | unfold zlength; rewrite !length_app;
              pose proof (udecZ_lenU0 sel) as UL1; pose proof (udecZ_lenU0 want) as UL2; pose proof (udecZ_lenU0 got) as UL3;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
              destruct (want =? got); cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - UL1 UL2 UL3; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail; destruct (want =? got);
              repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | exact OB2 | exact NF2
            | apply ret_pc_even; clear; unfold A_TR_VCMP3; lia
            | ].
          intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
          eapply (A_tr_VCMP3 RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) want got m'' FR' fc'); [exact WR| exact GR|].
          apply ExecF.evtF_done. apply HQ. }
        intros r s' RNG' ms' PO. eapply (AVF.vpost_earlierA librep hp AI glob_shzA); [exact PR2| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the row, part 2: V_check_stmtA 5 (11-15 C_slotA): short | slot, kind (inline), slot >= 16 -> the range line ;
      else kd = V.h[slot].kind, the want/got line, the compare at the walk's A_TR_VCMP4 (s2 = kind, s3 = kd) *)
  (* ------------------------------------------------------------------ *)
  Theorem A_V4_SUB14_slot : V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 5.
  Proof.
    unfold V_check_stmtA.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK PC1 SUB E11 E13 E14 E15.
    subst x11 x13 x14 x15.
    destruct ROOM as (RM1 & RM2 & RM3).
    change (A_V_ENTRY 5) with A_V_SLOT.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & HSR & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_prog _ WF) as FB.
    unfold A_TRF_SIZE in ESP.
    (* the model: vop_checkD's slot branch *)
    unfold vop_checkD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_bind_assocV. apply implMDA_pure_bindV.
    cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT. cbn [Z.eqb Pos.eqb]. cbv iota.
    change (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                   x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
              x16 x17 x18 x19 x20 x28 x29 x30 x31).
    replace (wz (ac_pay F)) with (wz (mv_prog c)) by (rewrite E1; reflexivity).
    replace (wz (d_fe d)) with (wz (mv_frame_end c)) by (rewrite E5; reflexivity).
    replace (wz (d_pc d - 1)) with (wz (mv_pc c - 1)) by (rewrite E3; reflexivity).
    replace (wz (d_pc d)) with (wz (mv_pc c)) by (rewrite E3; reflexivity).
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 1) as [LE1|GT1].
    - (* short: the "expect slot short FAIL" line *)
      replace ((2 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE1 CUR; lia).
      cbn [negb]. cbv iota.
      apply A_zallocA.implMDA_prefix.
      destruct (Z_lt_le_dec 0 (zlength (d_prog d))) as [NE|EM].
      + pose proof (vrd_factsV F K SPE RNG d st m c SP FP MC NE)
          as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PLn0 & PLO & RPG & RPS & SZ0P).
        pose proof PRE as (_ & V8 & _ & _ & PLn & LEc & FEL & PP0 & SEP).
        apply (VW.A_tr_VSL RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c (to_bytes (d_prog d)) m FR fc);
          [ exact VIM
          | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
          | exact V8 | exact V | exact WFC | exact MEMI | exact PB | exact PLn | exact LEc | exact FEL
          | clear - PP0; lia
          | clear - PLO ALS AAB AB47 ESP; unfold ARM_STACK_A in *; lia
          | exact SEP | exact SZ0P | exact SZV | exact RVA
          | clear - VF ALS ESP; unfold ARM_STACK_A, VSIZE in *; lia
          | clear - ESP AAB AB47; lia
          | exact FP6 | exact FP7 | exact RPG | exact RPS
          | eapply ExecF.rng_sub'; [exact FP1| clear - TOP ALS ESP; unfold ARM_STACK_A in *; lia]
          | exact FP3 | | | ].
        2:{ intros m' y13 y14 GT. exfalso. rewrite E3, E5 in GT. clear - LE1 GT. lia. }
        2:{ intros m' kd p n GT. exfalso. rewrite E3, E5 in GT. clear - LE1 GT. lia. }
        intros y10 _. apply ExecF.evtF_done. cbv beta.
        rewrite E3, E5.
        (* T_shortA v1: x20 is vacuous (s4 = wz 1 in its state), x21 = wz 1 (lregs0's s5): every register by name *)
        eapply (T_shortV F K SPE RNG d st m T sv c PF.FMT_expect_slot_short _ AddrA.d_dsl____str__18
                  x1 x5 x6 x7 y10 x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d)) x16 x17 x18 x19 (wz 1) (wz 1)
                  x28 x29 x30 x31 FR fc);
          [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
          | vm_compute; reflexivity
          | apply PLN.line_expect_slot_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | clear - RM2; lia
          | clear - RM1; lia ].
      + exfalso. clear - PC1 CUR EM. unfold zlength in *. lia.
    - (* slot, kind (inline reads), the handle, the line, the compare *)
      replace ((2 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT1 CUR; lia).
      cbn [negb]. cbv iota.
      destruct (slot_readsA d FB ltac:(clear - CUR; lia) ltac:(clear - CUR GT1; lia)) as (EU8a & EU8b).
      apply implMDA_bind_assocV.
      eapply (implMDA_bind_evalA RNG _ _ d (zbyte_at (to_bytes (d_prog d)) (d_pc d)) (sd_pc d (d_pc d + 1)) st);
        [ rewrite KM.dsl_u8_eval, EU8a; reflexivity | ].
      cbv beta. apply implMDA_bind_assocV.
      eapply (implMDA_bind_evalA RNG _ _ (sd_pc d (d_pc d + 1)) (zbyte_at (to_bytes (d_prog d)) (d_pc d + 1))
                (sd_pc d (d_pc d + 2)) st);
        [ rewrite KM.dsl_u8_eval, EU8b; reflexivity | ].
      cbv beta.
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16.
      assert (NE : 0 < zlength (d_prog d)) by (clear - CUR GT1; unfold zlength in *; lia).
      pose proof (vrd_factsV F K SPE RNG d st m c SP FP MC NE)
        as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PLn0 & PLO & RPG & RPS & SZ0P).
      pose proof PRE as (_ & V8 & _ & _ & PLn & LEc & FEL & PP0 & SEP).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (cbn [d_out_bytes sd_pc]; clear - RM2; lia).
      assert (NF2 : d_n_fail (sd_pc d (d_pc d + 2)) + 1 < 2^63) by (cbn [d_n_fail sd_pc]; clear - RM1; lia).
      assert (PCR : d_pc d <= d_pc d + 2 <= d_fe d) by (clear - CUR GT1; lia).
      assert (SR : 0 <= zbyte_at (to_bytes (d_prog d)) (d_pc d) < 256) by apply zbyte_at_range.
      assert (KR : 0 <= zbyte_at (to_bytes (d_prog d)) (d_pc d + 1) < 256) by apply zbyte_at_range.
      (* the machine: the arm, with its inline reads *)
      apply A_zallocA.implMDA_prefix.
      apply (VW.A_tr_VSL RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c (to_bytes (d_prog d)) m FR fc);
        [ exact VIM
        | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
        | exact V8 | exact V | exact WFC | exact MEMI | exact PB | exact PLn | exact LEc | exact FEL
        | clear - PP0; lia
        | clear - PLO ALS AAB AB47 ESP; unfold ARM_STACK_A in *; lia
        | exact SEP | exact SZ0P | exact SZV | exact RVA
        | clear - VF ALS ESP; unfold ARM_STACK_A, VSIZE in *; lia
        | clear - ESP AAB AB47; lia
        | exact FP6 | exact FP7 | exact RPG | exact RPS
        | eapply ExecF.rng_sub'; [exact FP1| clear - TOP ALS ESP; unfold ARM_STACK_A in *; lia]
        | exact FP3 | | | ].
      + (* short: not this branch *)
        intros y10 LE. exfalso. rewrite E3, E5 in LE. clear - LE GT1. lia.
      + (* slot >= 16: the range line, then the fail tail through + 0x4be0 *)
        intros m' y13 y14 _ GE16 V' MU' WM' MI'.
        rewrite E3 in GE16, V' |- *.
        apply ExecF.evtF_done. cbv beta.
        replace (16 <=? zbyte_at (to_bytes (d_prog d)) (d_pc d)) with true by (symmetry; apply Z.leb_le; clear - GE16; lia).
        cbv iota.
        assert (CL : MINV F RNG (sd_pc d (d_pc d + 2)) st m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m m').
        { eapply (vpc_closeV F K SPE RNG d st m m' T sv c LA LBL errv (d_pc d + 2) SP MO SPR);
            [ exact PCR | exact V' | exact MU' | exact WM' | exact MI' ]. }
        destruct CL as ((c2 & MC2) & SPR2 & PR2).
        destruct (note_s1_premsA F K SPE m' SP) as (NS1 & NS2 & NS3 & NS4).
        unfold lregs0.
        eapply ImplAKit.implMDA_mono.
        { eapply (T_noteV F K SPE RNG (sd_pc d (d_pc d + 2)) st m' T sv c2 PF.FMT_expect_slot_range _
                    [PL.PA_u (zbyte_at (to_bytes (d_prog d)) (d_pc d))]
                    AddrA.d___str__19 (ac_s1 F) A_TR_VUJ [] false);
            [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
            | exact NS1 | exact NS2 | exact NS3 | exact NS4
            | vm_compute; reflexivity
            | cbn [NS.args_staticA NS.arg_staticA app];
              split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]| exact I]
            | apply PLN.line_expect_slot_range; clear - SR; lia
            | apply fpc_slot_rangeA
            | unfold zlength; rewrite !length_app; pose proof (udecZ_lenU0 (zbyte_at (to_bytes (d_prog d)) (d_pc d))) as UL;
              cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - UL; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | exact OB2 | exact NF2
            | apply ret_pc_even; clear; unfold A_TR_VUJ; lia
            | ].
          intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
          eapply (A_tr_VUj RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m'' FR' fc').
          apply ExecF.evtF_done. apply HQ. }
        intros r s' RNG' ms' PO. eapply (AVF.vpost_earlierA librep hp AI glob_shzA); [exact PR2| exact PO].
      + (* slot < 16: V.h[slot].kind, the want/got line, the compare *)
        intros m' kd p n _ LT16 NTH V' MU' WM' MI'.
        rewrite E3 in LT16, NTH, V' |- *.
        apply ExecF.evtF_done. cbv beta.
        replace (16 <=? zbyte_at (to_bytes (d_prog d)) (d_pc d)) with false by (symmetry; apply Z.leb_gt; clear - LT16; lia).
        cbv iota.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.handle_at.
        apply implMDA_bind_assocV. apply implMDA_pure_bindV. cbv beta. cbn [fst snd].
        change (d_h (sd_pc d (d_pc d + 2))) with (d_h d).
        remember (zbyte_at (to_bytes (d_prog d)) (d_pc d)) as slot eqn:ESLOT.
        remember (zbyte_at (to_bytes (d_prog d)) (d_pc d + 1)) as kind eqn:EKIND.
        assert (EK2 : h_kind (nthN (Z.to_N slot) (d_h d) h_empty) = kd).
        { eapply hkind_relA; [exact HSR | clear - SR; lia | rewrite (vw_h_len _ WF); clear - SR LT16; lia | exact NTH]. }
        assert (KD : 0 <= kd <= 64).
        { assert (IN : In (nthN (Z.to_N slot) (d_h d) h_empty) (d_h d)).
          { rewrite nthN_nth, ZN_natA. apply nth_In. rewrite (vw_h_len _ WF). clear - SR LT16; lia. }
          pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as (KB & _). rewrite EK2 in KB. exact KB. }
        rewrite EK2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.kind_matches_u.
        rewrite (m32_smallA kd) by (clear - KD; lia).
        assert (CL : MINV F RNG (sd_pc d (d_pc d + 2)) st m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m m').
        { eapply (vpc_closeV F K SPE RNG d st m m' T sv c LA LBL errv (d_pc d + 2) SP MO SPR);
            [ exact PCR | exact V' | exact MU' | exact WM' | exact MI' ]. }
        destruct CL as ((c2 & MC2) & SPR2 & PR2).
        destruct (note_s1_premsA F K SPE m' SP) as (NS1 & NS2 & NS3 & NS4).
        unfold lregs0.
        eapply ImplAKit.implMDA_mono.
        { eapply (T_noteV F K SPE RNG (sd_pc d (d_pc d + 2)) st m' T sv c2 PF.FMT_expect_slot _
                    [PL.PA_u slot; PL.PA_u kind; PL.PA_i kd;
                     PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail (kd =? kind))]
                    AddrA.d___str__20 (ac_s1 F) VW.A_TR_VCMP4 [] (kd =? kind));
            [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
            | exact NS1 | exact NS2 | exact NS3 | exact NS4
            | vm_compute; reflexivity
            | cbn [NS.args_staticA NS.arg_staticA app];
              split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]|];
              split; [split; [clear - KR; lia| rewrite unsigned_lit by (clear - KR; lia); apply Z.mod_small; clear - KR; lia]|];
              split; [split; [clear - KD; lia| rewrite unsigned_lit by (clear - KD; lia); reflexivity]|];
              split; [apply pf_staticV| exact I]
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
              apply PLN.line_expect_slot; [clear - SR; lia| clear - KR; lia| clear - KD; lia]
            | apply fpc_slotA
            | unfold zlength; rewrite !length_app;
              pose proof (udecZ_lenU0 slot) as UL1; pose proof (udecZ_lenU0 kind) as UL2; pose proof (sdecZ_lenV kd) as UL3;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
              destruct (kd =? kind); cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - UL1 UL2 UL3; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail; destruct (kd =? kind);
              repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ
                           | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | exact OB2 | exact NF2
            | apply ret_pc_even; clear; unfold VW.A_TR_VCMP4; lia
            | ].
          intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
          eapply (VW.A_tr_VCMP4 RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) kind kd m'' FR' fc');
            [clear - KR; lia| clear - KD; lia|].
          apply ExecF.evtF_done. rewrite (Z.eqb_sym kind kd). apply HQ. }
        intros r s' RNG' ms' PO. eapply (AVF.vpost_earlierA librep hp AI glob_shzA); [exact PR2| exact PO].
  Qed.

  (** the row: both statements of A_V_stmts this row proves *)
  Theorem A_V4_SUB14_proof :
    V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 2
    /\ V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 5.
  Proof. split; [exact A_V4_SUB14_count| exact A_V4_SUB14_slot]. Qed.
End ProofA.
