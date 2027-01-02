(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDSA.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA StackA StdioFilesA TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u32 A_u32F A_vop_libA A_u16f AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LawsGlueA ShzArithA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ASpKitSA ASpCloseSA DsFrameSA EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AMemsetW AsanMemset6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GlobShzTopSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzMemsetLawA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require AstrOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_A48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA A_zallocA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A48_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hget0_siteSA hget0_siteSA_proof CurrentStringSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require MinvcAstrSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RTlsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
 
Definition hg0_pc48A (d : dstate aptrA zt zobj) : Z := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d.
Definition hg0_a048A (c : vmc) (r : option (N * handle zobj)) : Z :=
  match r with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end.

 


 
Lemma sd_pc_sameA : forall (d : dstate aptrA zt zobj), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.

Lemma choice_state48A : forall (dd : dstate aptrA zt zobj) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA dd)
  = sd_pc dd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c').
Proof.
  intros dd c' E3 E5. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe dd) (d_pc dd)); destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); try lia; cbn [snd];
    first [reflexivity | (rewrite sd_pc_sameA; reflexivity)].
Qed.

Lemma choice_pc48A : forall (dd : dstate aptrA zt zobj) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf dd ->
  d_op_off dd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c' <= d_fe dd
  /\ d_pc dd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c'.
Proof.
  intros dd c' E3 E5 WF. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_cur _ WF) as CUR.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc. rewrite E3, E5.
  destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); lia.
Qed.

Lemma vm_rel_sd_pc48A : forall hp' PAY CFG (d : dstate aptrA zt zobj) c x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp' PAY CFG d c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp' PAY CFG (sd_pc d x) (set_pc c x).
Proof.
  intros hp' PAY CFG d c x R. destruct d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel in *. cbn in *. tauto.
Qed.

Lemma vm_wf_sd_pc48A : forall (d : dstate aptrA zt zobj) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d ->
  d_op_off d <= x <= d_fe d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.

 
Lemma u32_funSA_eqA : forall fe payload pc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u32_funSA fe payload pc
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_fun fe payload pc.
Proof.
  intros fe payload pc. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u32.u32_u16.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u32_funSA.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_fun fe payload pc) as [a pc1]. cbn [fst snd].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_fun fe payload pc1) as [b pc2]. reflexivity.
Qed.

 
Lemma dinv_sd_pc48A : forall (d : dstate aptrA zt zobj) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d ->
  d_op_off d <= x <= d_fe d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc48A; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.

 
Lemma cells_size_map_C8_48A : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

 
Lemma rw_cells_C1_headA : forall (m : word -> option byte) (A : Z) (n : nat) (sa : list byte),
  Nat.ltb 0 n = true -> rw_cells psegsAS m A [CB n sa] ->
  exists b0, 0 <= b0 < 256 /\ rw_cells psegsAS m A [C1 (Z_to_bv 8 b0)].
Proof.
  intros m A n sa NP [[WF BA] WR]. apply Nat.ltb_lt in NP.
  cbn [cells_wf cell_wf] in WF. destruct WF as [LEN _].
  destruct sa as [|b sa']; [cbn in LEN; lia|].
  exists (bv_unsigned b). split.
  - pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 8) with 256 in R. lia.
  - assert (EB : Z_to_bv 8 (bv_unsigned b) = b)
      by (apply bv_eq; rewrite Z_to_bv_unsigned; apply bv_wrap_small; apply bv_unsigned_in_range).
    rewrite EB. destruct WR as (W0 & W1 & W2).
    cbn [cells_size csize cells_bytes cbytes] in W1, W2, BA.
    split; [split|].
    + cbn. tauto.
    + cbn [cells_bytes cbytes]. rewrite ?app_nil_r in BA |- *.
      change (b :: sa') with ([b] ++ sa') in BA.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in BA. exact (proj1 BA).
    + cbn [cells_size csize]. split; [lia|]. split; [lia|]. intros i Hi. apply W2. lia.
Qed.



Lemma arm_frame_pcA : forall (d d' : dstate aptrA zt zobj) x y,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 0 (sd_pc d x) d' -> d_pc d <= x ->
  d_pc d' <= y <= d_fe d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_frame d (sd_pc d' y).
Proof.
  intros d d' x y AF H1 H2. destruct d, d'. destruct AF. constructor; cbn in *;
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *;
    first [assumption | lia].
Qed.



Local Ltac img_below :=
  match goal with
  | VIM : AddrAS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

 
 
 
 
Lemma zbyte_at_to_bytes48A : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.zbyte_at (to_bytes prog) i = znth prog i.
Proof.
  intros prog i FB Hi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.zbyte_at, to_bytes, znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.unsigned_lit8A. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

 
Lemma choice_val48A : forall (dd : dstate aptrA zt zobj) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  Forall (fun b => 0 <= b < 256) (d_prog dd) -> 0 <= d_pc dd ->
  fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 9 dd)
  = Z.to_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c' (to_bytes (d_prog dd)) mod 9).
Proof.
  intros dd c' E3 E5 FB P0.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range c' (to_bytes (d_prog dd))) as UR.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val in UR |- *. rewrite E3, E5 in UR |- *.
  destruct (Z.leb_spec (d_fe dd) (d_pc dd)); destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); try lia; cbn [fst N.eqb].
  - reflexivity.
  - rewrite zbyte_at_to_bytes48A in UR |- * by assumption.
    rewrite Z2N.inj_mod by lia. reflexivity.
Qed.

 
Lemma wc48A : forall u, (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.ASTR_MAX <? u
                         then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.ASTR_MAX else u) = Z.min u 40000.
Proof. intros u. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.ASTR_MAX. destruct (Z.ltb_spec 40000 u); lia. Qed.

 
Lemma mf_sd_pc48A : forall k (a b : dstate aptrA zt zobj) y,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k a b -> d_pc b <= y <= d_fe a ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k a (sd_pc b y).
Proof. intros k a b y M H. destruct b. destruct M. constructor; cbn in *; try assumption; lia. Qed.

 
Lemma arm_frame_mf48A : forall k (d d' : dstate aptrA zt zobj) x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k (sd_pc d x) d' -> d_pc d <= x -> 0 <= k <= 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_frame d d'.
Proof.
  intros k d d' x AF H1 K. destruct d, d'. destruct AF. constructor; cbn in *;
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *; first [assumption | lia].
Qed.

 
Lemma nthN_In48A : forall {A : Type} (l : list A) (n : N) (dflt : A), (N.to_nat n < length l)%nat -> In (nthN n l dflt) l.
Proof.
  intros A l. induction l as [|x t IH]; intros n dflt H; cbn [length] in H; [lia|].
  cbn [nthN]. destruct (N.eqb_spec n 0) as [E|E]; [left; reflexivity|].
  right. apply IH. rewrite N2Nat.inj_pred. lia.
Qed.

 
Module Note48Str.
  Import Stdlib.Strings.String.
  Definition s_fmt : string := "gz_printf fmt=".
  Definition s_w : string := " w=".
  Definition s_rc : string := " rc=".
  Definition s_err : string := " err=".
End Note48Str.

 
Definition hst48 (slot : N) (hn : Z) (g : GzStateS.gzst) (d : dstate aptrA zt zobj) : dstate aptrA zt zobj :=
  sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := hn |}).

 
Lemma rw_cells_C1_hd48A : forall (m : word -> option byte) (A : Z) (n : nat) (b : byte) (sa : list byte),
  rw_cells psegsAS m A [CB (S n) (b :: sa)] -> rw_cells psegsAS m A [C1 b].
Proof.
  intros m A n b sa [[WF BA] WR]. destruct WR as (W0 & W1 & W2).
  cbn [cells_size csize cells_bytes cbytes] in W1, W2, BA.
  split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite ?app_nil_r in BA |- *.
    change (b :: sa) with ([b] ++ sa) in BA.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in BA. exact (proj1 BA).
  - cbn [cells_size csize]. split; [lia|]. split; [lia|]. intros i Hi. apply W2. lia.
Qed.

Section ArmA48.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Variable librep : (word -> option byte) -> dstate aptrA zt zobj -> list Z ->
    list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : (word -> option byte) -> Prop.

  Hypothesis Z48SA : zstepS 48%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf
                                     (amallocD RESV) afreeD psa_so set_so_psa.

   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LawsGlueA.LR_KINDS_lawA librep hp.
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.
  Hypothesis GS_FRAME : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= AddrAS.d___stdout_FILE /\ AddrAS.d___stdout_FILE + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= (addr! (AddrAS.d_stdout__buf + 0x8))
                                  /\ (addr! (AddrAS.d_stdout__buf + 0x8)) + 1024 <= snd iv.
   
  Lemma hget0_at48A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.hget0_siteSA.hget0_siteSA_stmt librep hp AI.
  Proof.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.hget0_siteSA_proof.hget0_siteSA_proof; assumption.
  Qed.
   
  Hypothesis CSTR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.CurrentStringSiteA.cstr_siteSA_stmt RESV librep hp AI.
  

  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_win + 32)
          \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_dsl_alloc_armed + 32)
          \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

   
  

   
  Definition ctx48 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
         (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st48 (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d : dstate aptrA zt zobj) (s : PStateA) (m : mem) (c : vmc) (lo mid : list byte) (sv : list word) : Prop :=
    fpA (arm_ctxA F FB) RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ dframeA F FB lo mid sv m /\ dfkA FB m.
   
  Definition pf_ret48 (k : N) : Z :=
    match k with
    | 0%N | 1%N | 2%N | 3%N | 4%N => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_PFA
    | 5%N => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_PFB
    | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_PF
    end.
   
  Definition pf_regs48 (k : N) (n str wc : Z) (a1 a2 a3 a4 : word) : Prop :=
    match k with
    | 0%N => a1 = Z_to_bv 64 AddrAS.d___str__103 /\ a2 = Z_to_bv 64 (bv_swrap 32 n)
    | 1%N => a1 = Z_to_bv 64 AddrAS.d___str__104 /\ a2 = Z_to_bv 64 (bv_swrap 32 n)
    | 2%N => a1 = Z_to_bv 64 AddrAS.d___str__105 /\ a2 = Z_to_bv 64 (bv_swrap 32 n)
    | 3%N => a1 = Z_to_bv 64 AddrAS.d___str__106 /\ a2 = Z_to_bv 64 str
    | 4%N => a1 = Z_to_bv 64 AddrAS.d___str__107 /\ a2 = Z_to_bv 64 (n mod 256)
    | 5%N => a1 = Z_to_bv 64 AddrAS.d___str__108 /\ a2 = Z_to_bv 64 (bv_swrap 32 n)
             /\ a3 = Z_to_bv 64 (Z.shiftr n 8 mod 256) /\ a4 = Z_to_bv 64 (Z.shiftr n 16)
    | 6%N => a1 = Z_to_bv 64 AddrAS.d___str__109 /\ a2 = Z_to_bv 64 wc /\ a3 = Z_to_bv 64 AddrAS.d_sc_astr
    | 7%N => a1 = Z_to_bv 64 AddrAS.d___str__110 /\ a2 = Z_to_bv 64 str /\ a3 = Z_to_bv 64 str
    | _ => a1 = Z_to_bv 64 AddrAS.d___str__111 /\ a2 = Z_to_bv 64 (bv_swrap 32 n) /\ a3 = Z_to_bv 64 (bv_swrap 32 n)
    end.

  

  Definition pf_post48 (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d0 : dstate aptrA zt zobj) (m : mem) (slot : N) (hn pv : Z) (s7 s8 s9 s10 s11 : word) (RET : Z)
      (lo mid : list byte) (sv : list word)
      (r : Z * GzStateS.gzst * dstate aptrA zt zobj) (s' : PStateA)
      (RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (ms' : machine_state) : Prop :=
    let '(rg, d') := r in let '(rc0, g') := rg in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
    /\ -2^31 <= rc0 < 2^31
    /\ exists (lo_ret mid_ret : list byte) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ms' = MS (arm_regsSA F FB (Z_to_bv 64 (FB + 128)) ra (Z_to_bv 64 (ac_gp F))
                     (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A) t0 t1 t2 (Z_to_bv 64 rc0)
                     a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  FR' (Z_to_bv 64 RET) fc' None m' (seg_rom psegsAS)
         /\ frm0 fc'
         /\ st48 F FB RNG' (hst48 slot hn g' d') s' m' c' lo_ret mid_ret sv
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (hst48 slot hn g' d')
         /\ nthN slot (d_h (hst48 slot hn g' d')) h_empty = {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := hn |}
         /\ nthN slot (pws c') 0 = pv
         /\ hp (Some (ZO_gz g')) pv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 16 d0 (hst48 slot hn g' d').

   
  Definition printf_call : Prop := forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d : dstate aptrA zt zobj) (s : PStateA) (m : mem) (c : vmc) (lo mid : list byte) (sv : list word)
      (slot : N) (hn pv : Z) (g : GzStateS.gzst) (k : N) (n : Z) (l : list Z) (str wc RET : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx48 F FB sv -> st48 F FB RNG d s m c lo mid sv
    -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d
    -> gz_roomSA d -> d_alloc_n d + 42 < 2^31 ->
    (exists m0, exit_kitA m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) -> frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := hn |} ->
    hp (Some (ZO_gz g)) pv -> 0 < pv < 2^64 ->
    nthN slot (pws c) 0 = pv ->
    (exists p tail, d_arena d = (p, 16 + zlength l) :: tail) -> mv_arena c + 16 = str ->
    (k < 9)%N -> 0 <= n < 2^32 -> pf_regs48 k n str wc a1 a2 a3 a4 -> RET = pf_ret48 k ->
    rw_cells psegsAS m str [CB (length l) (to_bytes l)] -> Forall (fun v => 0 <= v < 256) l -> In 0 l ->
    1 <= zlength l <= 256 ->
    rw_cells psegsAS m AddrAS.d_sc_astr [C1 (Z_to_bv 8 65)] ->
    0 <= wc <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.ASTR_MAX ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS (amallocD RESV) afreeD
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
         (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.gzprintf_x hk g
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.pf_fmt k)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.pf_args k n
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.cstr_before_nul l) wc)) d) s
      (pf_post48 F FB RNG d m slot hn pv s7 s8 (Z_to_bv 64 n) (Z_to_bv 64 str) s11 RET lo mid sv)
      (MS (arm_regsSA F FB (Z_to_bv 64 (FB + 128)) (Z_to_bv 64 RET) (Z_to_bv 64 (ac_gp F))
             (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A) t0 t1 t2 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s7 s8 (Z_to_bv 64 n) (Z_to_bv 64 str) s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)).

  Hypothesis PF48 : printf_call.

  

  Definition gzerr_post48 (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d : dstate aptrA zt zobj) (s : PStateA) (m : mem) (c : vmc) (lo mid : list byte) (sv : list word)
      (g : GzStateS.gzst) (pv rcz : Z) (s7 s8 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (arm_regsSA F FB (Z_to_bv 64 (FB + 128))
                  (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_NOTE) (Z_to_bv 64 (ac_gp F))
                  (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A) t0 t1 t2 (Z_to_bv 64 (V_A F))
                  (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_NFMT) s7 s8 (Z_to_bv 64 rcz)
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_errS g)) a6 a7
                  (Z_to_bv 64 pv) s7 s8 (Z_to_bv 64 rcz) s10 s11 t3 t4 t5 t6)
               FR' (Z_to_bv 64 AddrAS.f_dsl_note) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc' /\ st48 F FB RNG d s m' c lo mid sv
      /\ -2^31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_errS g < 2^31
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Definition error_call : Prop := forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d : dstate aptrA zt zobj) (s : PStateA) (m : mem) (c : vmc) (lo mid : list byte) (sv : list word)
      (slot : N) (hn pv rcz : Z) (g : GzStateS.gzst)
      (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx48 F FB sv -> st48 F FB RNG d s m c lo mid sv
    -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := hn |} ->
    hp (Some (ZO_gz g)) pv -> nthN slot (pws c) 0 = pv -> 0 < pv < 2^64 -> -2^31 <= rcz < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG
      (fun ms => exists lo' mid', gzerr_post48 F FB RNG d s m c lo' mid' sv g pv rcz s7 s8 s10 s11 ms)
      (MS (arm_regsSA F FB (Z_to_bv 64 (FB + 128)) ra (Z_to_bv 64 (ac_gp F))
             (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A) t0 t1 t2 (Z_to_bv 64 rcz)
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_PF) fc None m (seg_rom psegsAS)).

  Hypothesis GZERR48 : error_call.

  

  Definition note_post48 (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d0 : dstate aptrA zt zobj) (m : mem) (lo mid : list byte) (sv : list word) (rcw s6 s7 s8 s9 s10 s11 : word)
      (r : unit * dstate aptrA zt zobj) (s' : PStateA) (RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
    /\ exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ms' = MS (arm_regsSA F FB rcw ra (Z_to_bv 64 (ac_gp F))
                     (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                     s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  FR' (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_NOTE) fc' None m'
                  (seg_rom psegsAS)
         /\ frm0 fc' /\ st48 F FB RNG' (snd r) s' m' c' lo mid sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 1 d0 (snd r).
  Hypothesis NOTE48 : forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d00 : dstate aptrA zt zobj) (x : Z) (d : dstate aptrA zt zobj) (s : PStateA) (m : mem) (c : vmc)
      (lo mid : list byte) (sv : list word) (kf wv rcz e : Z)
      (t0 t1 t2 a6 a7 s6 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx48 F FB sv -> st48 F FB RNG d s m c lo mid sv
    -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d
    -> arm_roomA d00 -> d_pc d00 <= x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 17 (sd_pc d00 x) d
    -> frm0 fc ->
    0 <= kf < 9 -> 0 <= wv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.ASTR_MAX ->
    -2^31 <= rcz < 2^31 -> -2^31 <= e < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (znote psa_so set_so_psa
         (DslBytes.s Note48Str.s_fmt ++ udecZ kf ++ DslBytes.s Note48Str.s_w ++ udecZ wv
          ++ DslBytes.s Note48Str.s_rc ++ sdecZ rcz ++ DslBytes.s Note48Str.s_err ++ sdecZ e ++ [10]) d) s
      (note_post48 F FB RNG d m lo mid sv (Z_to_bv 64 (FB + 128)) s6 (Z_to_bv 64 kf) (Z_to_bv 64 wv) (Z_to_bv 64 rcz)
         s10 s11)
      (MS (arm_regsSA F FB (Z_to_bv 64 (FB + 128))
             (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_NOTE) (Z_to_bv 64 (ac_gp F))
             (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A) t0 t1 t2 (Z_to_bv 64 (V_A F))
             (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_NFMT) (Z_to_bv 64 kf) (Z_to_bv 64 wv)
             (Z_to_bv 64 rcz) (Z_to_bv 64 e) a6 a7 s6 (Z_to_bv 64 kf) (Z_to_bv 64 wv) (Z_to_bv 64 rcz) s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

   
  Lemma prog_rngA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (mv_prog c) (mv_prog_len c)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).
  Proof.
    intros F RNG d s m c AOK MIc PLP.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG Ab nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG BSRNG)))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in IB2, IB3, E2, PLP.
    split.
    - rewrite E1, E2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia].
    - rewrite E1, E2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma minv_u8_stepA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj)
      s m m' c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    VAT psegsAS m' (V_A F) (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) ->
    MemInvAc librep hp AI F RNG (sd_pc d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) s m'
      (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)).
  Proof.
    intros F RNG d s m m' c AOK MIc PLP MU WM MI' V'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI F RNG d s m c AOK MIc PLP)
      as (WFC & PRE & RO & SHB0 & SZV0 & SZP0 & RV & RP & VIM & PLP').
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & ASTR).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    assert (VLO : V_A F + SA_V_SIZE <= ac_lo F) by (unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia).
    destruct (choice_pc48A d c E3 E5 WF) as (XR & XP).
    set (x := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c) in *.
    assert (ET : d_t (sd_pc d x) = d_t d) by (destruct d; reflexivity).
     
    assert (HW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs F (ac_sp F) [(V_A F + 16, V_A F + 24)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
      apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia| apply Forall_nil]. }
    assert (WA : warmA F [(V_A F + 16, V_A F + 24)] [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact HW| unfold ARM_STACK_A in *; lia]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem [(V_A F + 16, V_A F + 24)]).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs_amem;
        [exact HW| exact RVA| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *; unfold ARM_STACK_A in *; lia
        | unfold ARM_STACK_A in *; lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from [(V_A F + 16, V_A F + 24)] A n).
    { intros A n H1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs;
        [exact HW| left; exact H1| left; unfold SA_V_SIZE in VLO; unfold ARM_STACK_A in *; lia]. }
     
    assert (STK' : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsAS); [exact STK| exact MU| exact WM|].
      cbn [disjoint_from]. split; [right; unfold SA_V_SIZE in VLO; lia| exact I]. }
    assert (SO' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI];
        first [ (unfold V_A, SA_V_OFF; lia) | img_below ]. }
    assert (SZ0' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band; [exact SZ0| exact MU| exact HA| | |];
        unfold ARM_STACK_A in *; lia. }
    assert (SCR' : scratch_okA m' (sd_pc d x) LA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD;
        [exact SCR| exact ET| exact MU| apply DJI; first [ (unfold V_A, SA_V_OFF; lia) | img_below ]..|].
      intros b Hb. assert (HbL2 : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL2) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL2) as (_ & _ & BR).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs; [exact HW| lia| left; unfold ARM_STACK_A in *; lia]. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t (sd_pc d x)))).
    { rewrite ET. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYSC| exact MU|].
      apply DJI. lia. }
    assert (SB' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DJI. lia. }
    refine (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d (sd_pc d x) s s m m'
              [(V_A F + 16, V_A F + 24)] [] c (set_pc c x)
              LA LBL errv MO AOK MU WM WA SI MI' STK' SO' eq_refl SZ0' SCR' V'
              (vm_rel_sd_pc48A hp (ac_pay F) (ac_cfg F) d c x REL) (vm_wf_sd_pc48A d x WF XR)
              _ _ _ _ _ _ _ _ _ _ SYS' SB' _).
    all: first [ reflexivity | (destruct c; reflexivity) | (destruct d; reflexivity)
               | (intros i0 g0 Hi Hg; exact (GZB i0 g0 Hi Hg)) ].
  Qed.

   
  Lemma v_belowA : forall F, actx_siteA F -> V_A F + SA_V_SIZE <= ac_lo F.
  Proof.
    intros F AOK.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia.
  Qed.

   
  Lemma prog_belowA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> mv_prog c + mv_prog_len c <= ac_lo F.
  Proof.
    intros F RNG d s m c AOK MIc.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb /\ Ab + nb <= ATOP).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl ATP)). }
    destruct BUFF as (Ab & nb & EAb & Enb & ATP).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold Prelim.zlength in IB2, IB3, E2.
    assert (LATOP : ATOP <= ac_lo F) by lia.
    rewrite E1, E2. lia.
  Qed.

  

  Lemma minv_callstepA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj)
      s m m' c x sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    d_op_off d <= x <= d_fe d -> 0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch [(V_A F + 16, V_A F + 24); (sp - k, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    stk psegsAS m' (ac_lo F) sp -> VAT psegsAS m' (V_A F) (set_pc c x) ->
    MemInvAc librep hp AI F RNG (sd_pc d x) s m' (set_pc c x).
  Proof.
    intros F RNG d s m m' c x sp k AOK MIc PLP XR K0 LK SPT MU WM MI' STL' V'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI F RNG d s m c AOK MIc PLP)
      as (WFC & PRE & RO & SHB0 & SZV0 & SZP0 & RV & RP & VIM & PLP').
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & ASTR).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (v_belowA F AOK) as VLO.
    assert (ET : d_t (sd_pc d x) = d_t d) by (destruct d; reflexivity).
    destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as (STL & STH).
     
    assert (HW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs F (sp - k)
                   [(V_A F + 16, V_A F + 24); (sp - k, sp)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
      apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia|].
      apply Forall_cons; [right; cbn [fst snd]; lia|]. apply Forall_nil. }
    assert (WA : warmA F [(V_A F + 16, V_A F + 24); (sp - k, sp)] [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact HW| exact LK]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem [(V_A F + 16, V_A F + 24); (sp - k, sp)]).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs_amem;
        [exact HW| exact RVA| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *; unfold ARM_STACK_A in *; lia
        | unfold ARM_STACK_A in *; lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from [(V_A F + 16, V_A F + 24); (sp - k, sp)] A n).
    { intros A n H1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs;
        [exact HW| left; exact H1| left; unfold SA_V_SIZE in VLO; lia]. }
     
    assert (STH' : stk psegsAS m' sp (ac_sp F)).
    { eapply (stk_transport_disjoint psegsAS); [exact STH| exact MU| exact WM|].
      cbn [disjoint_from]. split; [right; unfold SA_V_SIZE in VLO; lia| split; [right; lia| exact I]]. }
    assert (STK' : stk psegsAS m' (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact STL'| exact STH'| lia]).
    assert (SO' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI];
        first [ (unfold V_A, SA_V_OFF; lia) | img_below ]. }
    assert (SZ0' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band; [exact SZ0| exact MU| exact HA| | |];
        unfold ARM_STACK_A in *; lia. }
    assert (SCR' : scratch_okA m' (sd_pc d x) LA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD;
        [exact SCR| exact ET| exact MU| apply DJI; first [ (unfold V_A, SA_V_OFF; lia) | img_below ]..|].
      intros b Hb. assert (HbL2 : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL2) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL2) as (_ & _ & BR).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs; [exact HW| lia| left; unfold ARM_STACK_A in *; lia]. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t (sd_pc d x)))).
    { rewrite ET. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYSC| exact MU|].
      apply DJI. lia. }
    assert (SB' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DJI. lia. }
    refine (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d (sd_pc d x) s s m m'
              [(V_A F + 16, V_A F + 24); (sp - k, sp)] [] c (set_pc c x)
              LA LBL errv MO AOK MU WM WA SI MI' STK' SO' eq_refl SZ0' SCR' V'
              (vm_rel_sd_pc48A hp (ac_pay F) (ac_cfg F) d c x REL) (vm_wf_sd_pc48A d x WF XR)
              _ _ _ _ _ _ _ _ _ _ SYS' SB' _).
    all: first [ reflexivity | (destruct c; reflexivity) | (destruct d; reflexivity)
               | (intros i0 g0 Hi Hg; exact (GZB i0 g0 Hi Hg)) ].
  Qed.

  

  Lemma presF_vsA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m m' c
      W LOW,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs F LOW W -> ac_lo F + 4096 <= LOW ->
    munch W m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c W LOW AOK MIc HW HL MU WM.
    apply MemInvAc_iff in MIc. destruct MIc as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    assert (WA : warmA F W [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact HW| exact HL]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    exact (presF_armA AI F RNG s LA LBL m m' W [] HP AOK MU WM WA SI).
  Qed.

   
  Lemma presF_callA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m m'
      c sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch [(V_A F + 16, V_A F + 24); (sp - k, sp)] m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c sp k AOK MIc K0 LK SPT MU WM.
    eapply (presF_vsA F RNG d s m m' c _ (sp - k) AOK MIc); [| exact LK| exact MU| exact WM].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
    apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia|].
    apply Forall_cons; [right; cbn [fst snd]; lia|]. apply Forall_nil.
  Qed.

   
  Lemma presF_u8A : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m m' c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c AOK MIc MU WM.
    pose proof AOK as (A32 & ALO & ALS & _).
    eapply (presF_vsA F RNG d s m m' c _ (ac_sp F) AOK MIc); [| unfold ARM_STACK_A in *; lia| exact MU| exact WM].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
    apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia| apply Forall_nil].
  Qed.

  

  Lemma dfk_presA : forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) st
      (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (m0 m m' : word -> option byte),
    actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st
                    (LB ++ ac_fk (arm_ctxA F FB)) m0 ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m -> dfkA FB m'.
  Proof.
    intros F FB RNG st LB m0 m m' AOK HA H (HD & (bs & HL) & HS).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DsFrameSA.ds_fk_apartSA AI F FB RNG st LB m0 HA AOK) as (ST & DJ).
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DsFrameSA.ds_fk_fsizeSA as FS.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INc & VS) & _).
    assert (INB : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (unfold arm_ctxA, push_fkA; cbn [ac_fk]; left; reflexivity).
    assert (NV : forall a, FB <= a < FB + 1024 -> ~ winVA (arm_ctxA F FB) a).
    { intros a Ha WV. change (winVA F a) in WV. unfold winVA, V_A, SA_V_OFF in WV. unfold SA_V_OFF in VS.
      destruct (DJ _ INc) as [D|D];
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
          in D; lia. }
    assert (CL : forall a, FB <= a < FB + 1024 -> aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) a).
    { intros a Ha. unfold aclientA. right; right; left. exists (ds_fkblkA FB). split; [exact INB|].
      unfold ds_fkblkA.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size].
      split; [lia| exact (NV a Ha)]. }
    split; [|split].
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_presFA AI); [exact H| exact HD|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 24) by reflexivity; rewrite SZ in Ha; clear SZ end.
      apply CL. lia.
    - exists bs. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_presFA AI); [exact H| exact HL|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 832) by reflexivity; rewrite SZ in Ha; clear SZ end.
      apply CL. unfold SA_DS_LOC in Ha. lia.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_presFA AI); [exact H| exact HS|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 108) by reflexivity; rewrite SZ in Ha; clear SZ end.
      unfold shadow_of in Ha. rewrite Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      assert (RA : FB <= 8 * (a - SHB) + FB mod 8 < FB + 1024) by (Z.div_mod_to_equations; lia).
      unfold aclientA. right; right; right; right. exists (8 * (a - SHB) + FB mod 8). split; [|split].
      + right. exists (ds_fkblkA FB). split; [exact INB|]. unfold ds_fkblkA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]. lia.
      + exact (NV _ RA).
      + unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma presF_astr48A : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s
      (m m' : mem) c (W : Z -> Prop) sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch [(sp - k, sp); (AddrAS.d_sc_astr, AddrAS.d_sc_astr + 40001)] m m' -> wmono psegsAS m m' ->
    presFA AI F W m m'.
  Proof.
    intros F RNG d s m m' c W sp k AOK MIc K0 KLO KSP MU WM.
    apply MemInvAc_iff in MIc. destruct MIc as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (AS1 : AddrAS.d_sc_astr + 40001 <= AddrAS.img_hi) by (intro X; vm_compute in X; discriminate X).
    assert (SHI : AddrAS.img_hi <= SHB) by (unfold SHB; intro X; vm_compute in X; discriminate X).
    assert (DS0 : A_DSLC_LO <= AddrAS.d_sc_astr) by (unfold A_DSLC_LO; intro X; vm_compute in X; discriminate X).
    assert (DS1 : AddrAS.d_sc_astr + 40001 <= A_DSLC_HI) by (unfold A_DSLC_HI; intro X; vm_compute in X; discriminate X).
    assert (FZ : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ)
      by (apply Z.ltb_lt; vm_compute; reflexivity).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.MinvcAstrSA.ablk_above_imgA _ _ FKR) as (FK1 & FK2).
    assert (IMGT : AddrAS.img_hi <= ATOP) by lia.
    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
    cbn [outside].
    unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NV)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - unfold ARM_STACK_A in *. split; [lia|]. split; [lia| exact I].
    - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.MinvcAstrSA.ablk_above_imgA _ _ R1) as (B1 & B2).
      unfold ARM_STACK_A in *. split; [lia|]. split; [lia| exact I].
    - pose proof (FKA _ Hb) as FKb.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.MinvcAstrSA.ablk_above_imgA _ _ FKb) as (B1 & B2).
      unfold ARM_STACK_A in *. split; [lia|]. split; [lia| exact I].
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI1.
      unfold alib_w in NA.
      unfold ARM_STACK_A in *. split; [lia|]. split; [| exact I].
      intros (X1 & X2). apply NA. left. lia.
    - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div in *.
      assert (A'R : 0 <= a' < 2^47).
      { destruct Ha' as [H1|(b & Hb & Hr)]; [lia|].
        pose proof (FKA _ Hb) as FKb.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.MinvcAstrSA.ablk_above_imgA _ _ FKb) as (B1 & B2).
        assert (0 <= AddrAS.img_hi) by (intro X; vm_compute in X; discriminate X). lia. }
      unfold SHB in *. unfold ARM_STACK_A in *.
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia| exact I].
  Qed.

   
  Theorem SA_A48_proof : SA_A48.SA_A48_stmt RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
                           librep hp AI exit_kitA.
  Proof.
    unfold SA_A48.SA_A48_stmt, arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
      AOK SPEQ ABLK FP MI LSV DFR DFK DI AR NB RSV GPE TPE FC FS GZR XK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    replace ((28 <=? 48)%N) with true by reflexivity.
     
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG _
             (fun d0 : dstate aptrA zt zobj => (d_t d0, d0)));
      [intros s0; reflexivity|].
    cbn [fst snd].
     
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia)))).
    rewrite Z48SA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf.
    destruct MI as [c MC].
     
    rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_entry_arm.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    unfold arm_regsSA.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_s0.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK ABLK).
     
    assert (SPR : ac_sp (arm_ctxA F FB) - ARM_STACK_A + 8192 <= ac_s1 F <= ac_sp (arm_ctxA F FB) - SA_DS_FRAME).
    { change (ac_sp (arm_ctxA F FB)) with (ac_sp F). unfold ARM_STACK_A, SA_DS_FRAME in *. lia. }
    unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind.
    { eapply (hget0_at48A (arm_ctxA F FB) RNG d s m c OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ (ac_s1 F)).
      - exact ASITE.
      - exact FP.
      - exact MC.
      - exact (proj2 AR).
      - cbn [In]; first [tauto | repeat (first [(left; reflexivity) | right])].
      - lia.
      - exact (proj2 SPR). }
    intros w s1 RNG1 ms1 (FPK1 & HPO).
     
    destruct HPO as (y1h & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m1 & -> & -> & ED & MC1 & A0R & FOUND & MU1 & WM1 & PR1).
    destruct w as [r1 d1]. cbn [fst snd] in ED, MC1, A0R, FOUND |- *.
    change (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) with (hg0_pc48A d) in ED.
    change (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) with (hg0_pc48A d) in MC1.
    change (match r1 with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) with (hg0_a048A c r1) in A0R.
    change (match r1 with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) with (hg0_a048A c r1).
    assert (FPR1 : fpA (arm_ctxA F FB) RNG1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minvc; [exact ASITE| exact MC| exact FPK1| exact FP]. }
    assert (RPE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc
                    (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_HGET)
                  = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_HGET).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_HGET;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    rewrite RPE.
     
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA _ _ _ _ ?MS0 =>
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind RNG1 _ _ s
                (fun p s' RNG' ms' => p = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 9 d1
                                      /\ s' = s /\ RNG' = RNG1 /\ ms' = MS0));
      [ apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG1 _
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 9) d1);
        [ intros s0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.dsl_choice_runAg
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done; repeat split ]
      | ] end.
    intros p s' RNG' ms' (-> & -> & -> & ->). cbv beta.
     
    set (c1 := set_pc c (hg0_pc48A d)) in *.
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite ED; exact (proj2 AR)).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG1 d1 s m1 c1
                  ASITE MC1 PLP1) as (WFC1 & PRE1 & RO1 & SHB1 & SZV1 & SZP1 & RV1 & RP1 & VIM1 & PLP1').
    pose proof MC1 as MC1o. apply MemInvAc_iff in MC1o. destruct MC1o as (LA1 & LBL1 & errv1 & MO1).
    pose proof MO1 as (V1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI1 & _).
    pose proof FPR1 as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    destruct (prog_rngA (arm_ctxA F FB) RNG1 d1 s m1 c1 ASITE MC1 PLP1) as (RPR1 & RPS1).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_s1 _ RNG1 (V_A F) c1 (to_bytes (d_prog d1)) m1);
      [ exact V1 | exact RO1 | exact MEMI1 | exact PRE1 | exact PLP1' | exact SZV1 | exact SZP1 | exact RV1 | exact RP1
      | exact FP6 | exact FP7 | exact RPR1 | exact RPS1 | ].
    intros m2 z11 z12 z13 V2 RO2 MI2 SZV2 SZP2 MU2 WM2.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
     
    pose proof MO1 as (_ & REL1 & WF1 & _).
    pose proof REL1 as (E1 & E2 & E3 & E4 & E5 & _).
    assert (D2E : snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 9 d1)
                  = sd_pc d1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c1)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA. rewrite <- (choice_state48A d1 c1 E3 E5).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d1) as [b0 d2]. reflexivity. }
    assert (MC2 : MemInvAc librep hp AI (arm_ctxA F FB) RNG1 (sd_pc d1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c1))
                    s m2 (set_pc c1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c1))).
    { eapply (minv_u8_stepA (arm_ctxA F FB) RNG1 d1 s m1 m2 c1 ASITE MC1 PLP1); [exact MU2 | exact WM2 | exact MI2 | exact V2]. }
    rewrite D2E.
     
    set (c2 := set_pc c1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c1)) in *.
    set (d2 := sd_pc d1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c1)) in *.
    assert (PLP2 : 0 < zlength (d_prog d2)) by exact PLP1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG1 d2 s m2 c2
                  ASITE MC2 PLP2) as (WFC2 & PRE2 & RO2b & SHB2 & SZV2b & SZP2b & RV2 & RP2 & VIM2 & PLP2').
    pose proof MC2 as MC2o. apply MemInvAc_iff in MC2o. destruct MC2o as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (_ & REL2 & WF2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & STK2 & _).
    destruct (prog_rngA (arm_ctxA F FB) RNG1 d2 s m2 c2 ASITE MC2 PLP2) as (RPR2 & RPS2).
    pose proof (prog_belowA (arm_ctxA F FB) RNG1 d2 s m2 c2 ASITE MC2) as SEPP2.
    assert (VLO2 : V_A F + SA_V_SIZE <= ac_lo (arm_ctxA F FB)) by exact (v_belowA (arm_ctxA F FB) ASITE).
    assert (FPG : fpA (arm_ctxA F FB) RNG1) by exact FPR1.
    pose proof FPG as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    pose proof ASITE as (SA32 & SALO & SALS & SAAB & SAB47 & SFR32 & SINB & STOPA & SFKR & SFKA & (scf & SINF & SVSZ) & SUZ2
                         & SUZ1 & SRVA & SVIMA & SVAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (L48 : ac_lo (arm_ctxA F FB) + 4096 <= ac_s1 F - 48)
      by (unfold ARM_STACK_A in *; lia).
    assert (SPT2 : ac_s1 F <= ac_sp (arm_ctxA F FB)) by (unfold SA_DS_FRAME in SPR; lia).
    assert (LATOP2 : ATOP <= ac_lo (arm_ctxA F FB)) by lia.
    destruct (stk_split psegsAS m2 (ac_lo (arm_ctxA F FB)) (ac_s1 F) (ac_sp (arm_ctxA F FB)) STK2 ltac:(lia)) as (STL2 & STH2).
    assert (RLO2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG1 (ac_lo (arm_ctxA F FB)) (ac_s1 F - ac_lo (arm_ctxA F FB)))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact G1| unfold SA_DS_FRAME, ARM_STACK_A in *; lia]).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    change (Z_to_bv 64 AddrAS.f_dsl_u32) with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u32F.A_DSL_U32).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u32F.dsl_u32_specA RNG1 (ac_s1 F) (V_A F) c2 (to_bytes (d_prog d1))
                (ac_lo (arm_ctxA F FB)) m2);
        [ exact V2 | exact RO2 | exact MI2 | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pre_next _ _ _ PRE1)
        | exact STL2 | lia | exact LATOP2 | right; unfold VSIZE, SA_V_SIZE in *; lia | exact SEPP2 | exact PLP2'
        | exact SHB2 | exact SZV2 | exact SZP2 | exact RV2 | exact RP2 | exact VIM2 | exact RLO2 | exact G3 | exact G6
        | exact G7 | exact RPR2 | exact RPS2 ]. }
    intros ms3 POST3. cbv beta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u32F.dsl_u32_postA in POST3.
    destruct POST3 as (x1' & x11' & x12' & x13' & x14' & x15' & x16' & x17' & m3 & EMS3 & MU3 & WM3 & MI3 & V3 & RO3 & STL3
                       & SHB3 & SZV3 & SZP3).
    subst ms3.
    assert (RPE2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc
                     (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_U32)
                   = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_U32).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_U32;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    rewrite RPE2.
     
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA _ _ _ _ ?MS0 =>
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind RNG1 _ _ s
                (fun p s' RNG' ms' => p = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u32DSA d2
                                      /\ s' = s /\ RNG' = RNG1 /\ ms' = MS0));
      [ apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG1 _
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u32DSA d2);
        [ intros s0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.dsl_u32_evalSA
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done; repeat split ]
      | ] end.
    intros p s' RNG' ms' (-> & -> & -> & ->). cbv beta.
     
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & _).
    set (x3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc c2 (to_bytes (d_prog d1))) in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_cur _ WF2) as CUR2.
    assert (X3R : d_op_off d2 <= x3 <= d_fe d2).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_bounds (mv_frame_end c2) (to_bytes (d_prog d1)) (mv_pc c2)
                    ltac:(lia)) as (_ & UB).
      unfold x3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc. lia. }
    assert (PC3 : d_pc d <= x3).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_bounds (mv_frame_end c2) (to_bytes (d_prog d1)) (mv_pc c2)
                    ltac:(lia)) as (_ & UB).
      pose proof (choice_pc48A d1 c1 E3 E5 WF1) as (_ & CP1).
      assert (M2 : mv_pc c2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c1) by reflexivity.
      assert (M0 : d_pc d <= d_pc d1).
      { rewrite ED. unfold hg0_pc48A. cbn [d_pc sd_pc].
        destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
      unfold x3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc. lia. }
    assert (D3E : snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u32DSA d2) = sd_pc d2 x3).
    { rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u32DSA_fun d2
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_prog _ WF2) ltac:(lia)).
      cbn [snd]. unfold x3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc.
      rewrite u32_funSA_eqA, F3, F5. reflexivity. }
    assert (MC3 : MemInvAc librep hp AI (arm_ctxA F FB) RNG1 (sd_pc d2 x3) s m3 (set_pc c2 x3)).
    { eapply (minv_callstepA (arm_ctxA F FB) RNG1 d2 s m2 m3 c2 x3 (ac_s1 F) 48 ASITE MC2 PLP2 X3R);
        [ lia | exact L48 | exact SPT2 | exact MU3 | exact WM3 | exact MI3 | exact STL3 | exact V3 ]. }
    rewrite D3E.
     
    pose proof (cells_size_map_C8_48A sv) as CSV. rewrite LSV in CSV.
    assert (MU1' : munch [(V_A F + 16, V_A F + 24); (ac_s1 F - 16, ac_s1 F)] m m1) by exact MU1.
    unfold dframeA in DFR.
    assert (FR3 : rw_cells psegsAS m3 (ac_s1 F)
                    (CB 88 lo :: C8 (Z_to_bv 64 FB) :: C8 (Z_to_bv 64 FB) :: CB 16 mid :: map C8 sv)).
    { eapply (rw_cells_transport psegsAS); [| exact MU3| exact WM3| cbn [disjoint_from]; unfold SA_V_SIZE in *; lia].
      eapply (rw_cells_transport psegsAS); [| exact MU2| exact WM2| cbn [disjoint_from]; unfold SA_V_SIZE in *; lia].
      eapply (rw_cells_transport psegsAS); [exact DFR| exact MU1'| exact WM1| cbn [disjoint_from]; unfold SA_V_SIZE in *; lia]. }
     
    assert (DI1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1).
    { rewrite ED. apply dinv_sd_pc48A; [exact DI|].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_cur _
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ DI)) as CUR0.
      unfold hg0_pc48A.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (DI2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d2)
      by (apply dinv_sd_pc48A; [exact DI1| exact (proj1 (choice_pc48A d1 c1 E3 E5 WF1))]).
    assert (DI3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (sd_pc d2 x3))
      by (apply dinv_sd_pc48A; [exact DI2| exact X3R]).
    pose proof MC3 as MC3o. apply MemInvAc_iff in MC3o. destruct MC3o as (LA3 & LBL3 & errv3 & MO3).
    assert (S16 : ac_s1 F mod 16 = 0).
    { change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in SA32. rewrite SPEQ in SA32. unfold SA_DS_FRAME in SA32.
      Z.div_mod_to_equations. lia. }
    assert (CSD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.CurrentStringSiteA.CSTR_STACK_SA <= 8192) by (vm_compute; discriminate).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_s2.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    subst gp tp.
    change (Z_to_bv 64 AddrAS.f_dsl_cstr) with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.CurrentStringSiteA.A_CSTR_SA).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind.
    { eapply (CSTR (arm_ctxA F FB) RNG1 255%N (sd_pc d2 x3) s m3 (set_pc c2 x3) LA3 LBL3 errv3 (ac_s1 F)
                (CB 88 lo :: C8 (Z_to_bv 64 FB) :: C8 (Z_to_bv 64 FB) :: CB 16 mid :: map C8 sv)).
      all: try first [ exact ASITE | exact FPR1 | exact MO3 | exact DI3 | exact PLP2 | exact (proj2 X3R) | exact RSV | exact FR3
                     | exact FC | exact S16 ].
      all: first [ (split; apply N.leb_le; reflexivity)
                 | (cbn [cells_size csize]; rewrite !Nat2Z.inj_add, CSV; change (ac_sp (arm_ctxA F FB)) with (ac_sp F);
                    rewrite SPEQ; unfold SA_DS_FRAME; lia)
                 | (unfold SA_DS_FRAME, ARM_STACK_A in *; lia)
                 | (unfold SA_DS_FRAME, ARM_STACK_A in *; lia)
                 | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_CSTR; vm_compute; reflexivity)
                 | (match goal with |- ?G => idtac "SA48_CSTR_LEFT" G end; fail 1) ]. }
    intros r4 s4 RNG4 ms4 (FPK4b & POST4).
     
    assert (FPK4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L (arm_ctxA F FB)) RNG RNG4)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans; [exact FPK1| exact FPK4b]).
    destruct r4 as [res d4].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.CurrentStringSiteA.cstrSA_post in POST4. cbv beta iota zeta in POST4.
    destruct POST4 as (q0 & q1 & q2 & qa0 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & FR4 & fc4 & m4 & c4 & LA4
                       & EMS4 & FRM4 & MO4 & FRC4 & PRES4 & DI4 & AF4 & EH4 & ET4 & EB4 & EMH4 & KEEP4 & RES4).
    subst ms4.
    assert (RPE3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc
                     (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_CSTR)
                   = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_CSTR).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_CSTR;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    rewrite RPE3.
    cbn [fst snd].
     
    assert (MC4 : MemInvAc librep hp AI (arm_ctxA F FB) RNG4 d4 s4 m4 c4).
    { apply MemInvAc_iff. exists LA4, LBL3, errv3. exact MO4. }
    assert (PLP4 : 0 < zlength (d_prog d4))
      by (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ AF4); exact PLP2).
    assert (FPA4 : fpA (arm_ctxA F FB) RNG4).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minvc; [exact ASITE| exact MC| exact FPK4| exact FP]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG4 d4 s4 m4 c4
                  ASITE MC4 PLP4) as (WFC4 & PRE4 & RO4 & SHB4 & SZV4 & SZP4 & RV4 & RP4 & VIM4 & PLP4').
    pose proof MO4 as (V4 & REL4 & WF4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI4 & STK4 & _).
    destruct (prog_rngA (arm_ctxA F FB) RNG4 d4 s4 m4 c4 ASITE MC4 PLP4) as (RPR4 & RPS4).
    pose proof (prog_belowA (arm_ctxA F FB) RNG4 d4 s4 m4 c4 ASITE MC4) as SEPP4.
    pose proof FPA4 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
    destruct (stk_split psegsAS m4 (ac_lo (arm_ctxA F FB)) (ac_s1 F) (ac_sp (arm_ctxA F FB)) STK4 ltac:(lia)) as (STL4 & STH4).
    assert (RLO4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG4 (ac_lo (arm_ctxA F FB)) (ac_s1 F - ac_lo (arm_ctxA F FB)))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact H1| unfold SA_DS_FRAME, ARM_STACK_A in *; lia]).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_s3.
    change (Z_to_bv 64 AddrAS.f_dsl_u16) with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u16f.A_DSL_U16F).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u16f.dsl_u16_specA RNG4 (ac_s1 F) (V_A F) c4 (to_bytes (d_prog d4))
                (ac_lo (arm_ctxA F FB)) m4);
        [ exact V4 | exact RO4 | exact MEMI4 | exact PRE4 | exact STL4 | lia | exact LATOP2
        | right; unfold VSIZE, SA_V_SIZE in *; lia | exact SEPP4 | exact PLP4' | exact SHB4 | exact SZV4 | exact SZP4
        | exact RV4 | exact RP4 | exact VIM4 | exact RLO4 | exact H3 | exact H6 | exact H7 | exact RPR4 | exact RPS4 ]. }
    intros ms5 POST5. cbv beta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u16f.dsl_u16_postA in POST5.
    destruct POST5 as (x1'' & x11'' & x12'' & x13'' & x14'' & x15'' & x16'' & x17'' & m5 & EMS5 & MU5 & WM5 & MI5 & V5 & RO5
                       & STL5 & SHB5 & SZV5 & SZP5).
    subst ms5.
    assert (RPE4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc
                     (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_U16)
                   = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_U16).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_U16;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    rewrite RPE4.
     
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA _ _ _ _ ?MS0 =>
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind RNG4 _ _ s4
                (fun p s' RNG' ms' => p = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u16DSA d4
                                      /\ s' = s4 /\ RNG' = RNG4 /\ ms' = MS0));
      [ apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG4 _
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u16DSA d4);
        [ intros s0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.dsl_u16_evalSA
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done; repeat split ]
      | ] end.
    intros p s' RNG' ms' (-> & -> & -> & ->). cbv beta.
     
    pose proof REL4 as (K1 & K2 & K3 & K4 & K5 & _).
    set (x5 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c4 (to_bytes (d_prog d4))) in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_cur _ WF4) as CUR4.
    assert (X5R : d_op_off d4 <= x5 <= d_fe d4).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_bounds (mv_frame_end c4) (to_bytes (d_prog d4)) (mv_pc c4)
                    ltac:(lia)) as (_ & UB).
      unfold x5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc. lia. }
    assert (D5E : snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u16DSA d4) = sd_pc d4 x5).
    { rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u16DSA_fun d4
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_prog _ WF4) ltac:(lia)).
      cbn [snd]. unfold x5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc.
      rewrite K3, K5. reflexivity. }
    assert (MC5 : MemInvAc librep hp AI (arm_ctxA F FB) RNG4 (sd_pc d4 x5) s4 m5 (set_pc c4 x5)).
    { eapply (minv_callstepA (arm_ctxA F FB) RNG4 d4 s4 m4 m5 c4 x5 (ac_s1 F) 16 ASITE MC4 PLP4 X5R);
        [ lia | lia | exact SPT2 | exact MU5 | exact WM5 | exact MI5 | exact STL5 | exact V5 ]. }
    rewrite D5E.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_bounds (mv_frame_end c4) (to_bytes (d_prog d4)) (mv_pc c4)
                  ltac:(lia)) as (U16R & U16P).
    assert (UR5 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c4 (to_bytes (d_prog d4)) < 2^64)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val; lia).
    assert (X5L : d_pc d4 <= x5) by (unfold x5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc; lia).
     
    pose proof AF4 as AF4x. unfold d2 in AF4x. rewrite ED in AF4x.
    pose proof X5R as XR5c.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA _ _ _ AF4x) in XR5c. cbn [d_fe sd_pc] in XR5c.
    assert (AFF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_frame d (sd_pc d4 x5))
      by (apply (arm_frame_pcA d d4 x3 x5 AF4x PC3); lia).
    

    assert (P12 : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m1 m2)
      by exact (presF_u8A (arm_ctxA F FB) RNG1 d1 s m1 m2 c1 ASITE MC1 MU2 WM2).
    assert (P23 : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m2 m3)
      by exact (presF_callA (arm_ctxA F FB) RNG1 d2 s m2 m3 c2 (ac_s1 F) 48 ASITE MC2 ltac:(lia) L48 SPT2 MU3 WM3).
    assert (P45 : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m4 m5)
      by exact (presF_callA (arm_ctxA F FB) RNG4 d4 s4 m4 m5 c4 (ac_s1 F) 16 ASITE MC4 ltac:(lia) ltac:(lia) SPT2 MU5 WM5).
    assert (PALL : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m5).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact PR1|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact P12|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact P23|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact PRES4| exact P45]. }
    assert (PRESARM : presFA AI (arm_ctxA F FB) (winArmSA F FB) m m5).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_weaken; [exact PALL|].
      intros a Ha. right. exact Ha. }
     
    pose proof MC as MC0o. apply MemInvAc_iff in MC0o. destruct MC0o as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & _ & _ & _ & HP0 & _).
    assert (DFK5 : dfkA FB m5) by exact (dfk_presA F FB RNG _ _ m m m5 AOK HP0 PALL DFK).
     
    assert (FR5 : dframeA F FB lo mid sv m5).
    { unfold dframeA. eapply (rw_cells_transport psegsAS); [exact FRC4| exact MU5| exact WM5|].
      cbn [disjoint_from]. unfold SA_V_SIZE in *. lia. }
     
    pose proof MC5 as MC5o. apply MemInvAc_iff in MC5o. destruct MC5o as (LA5 & LBL5 & errv5 & MO5).
    pose proof MO5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & ASTR5).
    destruct ASTR5 as (sa5 & SA5C & _).
    assert (B5 : exists b0, 0 <= b0 < 256 /\ rw_cells psegsAS m5 AddrAS.d_sc_astr [C1 (Z_to_bv 8 b0)])
      by (eapply rw_cells_C1_headA; [| exact SA5C]; reflexivity).
    destruct B5 as (b5 & B5R & B5C).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    match goal with
    | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ ?Q (MS ?RF ?FRx _ ?fcx None ?mx ?romx) =>
        assert (SKIPC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_of r1 = None \/ res = None ->
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG4 Q
                          (MS RF FRx (Z_to_bv 64 SA_DEPI) fcx None mx romx))
    end.
    { intros GR. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
      destruct GR as [GN|RN];
        [ rewrite GN
        | subst res; destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_of r1) as [[[sl0 hn0] g0]|] ];
        cbv beta iota;
        first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_retD
              | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_retD'
              | (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG4 _
                          (fun d0 : dstate aptrA zt zobj => (DSL_SKIP, d0))); [intros s0; reflexivity|]) ];
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done; cbv beta;
        (split; [exact FPK4|]);
        unfold arm_postSA; cbv beta iota zeta;
        do 27 eexists;
        (split; [first [reflexivity | (unfold arm_regsSA; reflexivity)]|]);
        (split; [exact FRM4|]);
        (split; [unfold DSL_SKIP; lia|]);
        (split; [exists (set_pc c4 x5); exact MC5|]);
        (split; [exact FR5|]);
        (split; [exact DFK5|]);
        (split; [exact PRESARM| exact AFF]). }
    destruct res as [l|].
    2: {
       
      destruct RES4 as (EQA & ELA & EAR). subst qa0.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_s4 _ RNG4
                (hg0_a048A c r1) 0
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c4 (to_bytes (d_prog d4))) b5 m5);
        [ exact A0R | lia | exact UR5 | exact B5R | exact MI5 | exact B5C
        | first [exact H1 | exact H2 | exact H3 | exact H4 | exact H5 | exact H6 | exact H7 | exact H8 | exact H9] | | | | ].
      - intros HV0. apply SKIPC. left.
        destruct r1 as [[sl1 e1]|];
          [ exfalso; destruct FOUND as (_ & _ & _ & _ & _ & HPOS);
            change (nthN sl1 (pws c) 0) with (hg0_a048A c (Some (sl1, e1))) in HPOS; lia
          | reflexivity ].
      - intros _ _. apply SKIPC. right. reflexivity.
      - intros _ HC. exfalso. apply HC. reflexivity.
      - intros _ HC. exfalso. apply HC. reflexivity. }
     
    destruct RES4 as (p & Ab & ELA & EQA & EAR & CELLS & BYTES & IN0 & LEN). subst qa0.
    assert (HEAD : mv_arena c4 = Ab).
    { pose proof MO4 as (_ & _ & _ & CH4 & _).
      rewrite EAR, ELA in CH4. exact (proj1 (proj2 (proj2 CH4))). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_at_bound psegsAS m4 (Ab + 16) _ (proj1 CELLS)) as CB5.
     
    assert (ABP : 0 < Ab).
    { pose proof MO4 as (_ & _ & _ & _ & _ & HP4k & _).
      assert (INHk : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) Ab (16 + zlength l))
                        (map to_ablock (ac_lb (arm_ctxA F FB) ++ LA4 ++ LBL3) ++ ac_fk (arm_ctxA F FB))).
      { apply in_or_app. left. apply in_map_iff. exists (p, Ab, 16 + zlength l). split; [reflexivity|].
        apply in_or_app. right. apply in_or_app. left. rewrite ELA. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p Ab (16 + zlength l)
                    HP4k INHk) as (NBk & (ABKk & N0k & ATPk & AL16k) & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI
        in ABKk.
      destruct ABKk as [[L0k _]|[L0k _]];
        match type of L0k with ?c0 <= _ => assert (0 < c0) by (apply Z.ltb_lt; vm_compute; reflexivity) end; lia. }
     
    assert (FBR : 0 <= FB < 2^47).
    { destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DsFrameSA.ds_fk_apartSA AI F FB RNG _ _ m HP0 AOK) as (FSTk & _).
      pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DsFrameSA.ds_fk_fsizeSA as FFSk.
      pose proof ABLK as ABLKc.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI
        in ABLKc.
      change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in SAAB.
      destruct ABLKc as [[L1k _]|[L1k _]];
        match type of L1k with ?c1 <= _ => assert (0 < c1) by (apply Z.ltb_lt; vm_compute; reflexivity) end; lia. }
    cbn [cells_size csize] in CB5. unfold Prelim.zlength in LEN.
     
    assert (CTX : ctx48 F FB sv) by exact (conj AOK (conj SPEQ (conj ABLK (conj LSV RSV)))).
    assert (DI5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (sd_pc d4 x5))
      by exact (dinv_sd_pc48A d4 x5 DI4 X5R).
    assert (EHc : d_h (sd_pc d4 x5) = d_h d).
    { change (d_h (sd_pc d4 x5)) with (d_h d4). rewrite EH4. unfold d2. rewrite ED. reflexivity. }
    assert (ESc : d_steps (sd_pc d4 x5) = d_steps d).
    { change (d_steps (sd_pc d4 x5)) with (d_steps d4).
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_stepsA _ _ _ AF4x). reflexivity. }
    assert (MF0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 0 (sd_pc d x3) (sd_pc d4 x5))
      by (apply mf_sd_pc48A; [exact AF4x| cbn [d_fe sd_pc]; lia]).
    assert (GZR5 : gz_roomSA (sd_pc d4 x5)).
    { destruct GZR as (steps & handles). split; [now rewrite ESc|].
      intros i g0 range handle. rewrite EHc in handle. rewrite ESc. exact (handles i g0 range handle). }
    assert (budget5 : d_alloc_n (sd_pc d4 x5) + 42 < 2^31).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_alloc_nA _ _ _ MF0) as used.
      change (d_alloc_n d <= d_alloc_n (sd_pc d4 x5) <= d_alloc_n d + 0) in used.
      destruct AR as [(_ & room & _) _].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in room.
      clear - room used. lia. }
    assert (CH : fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 9 d1)
                 = Z.to_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c1 (to_bytes (d_prog d1)) mod 9)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_cur _ WF1) as CUR1.
      apply (choice_val48A d1 c1 E3 E5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_prog _ WF1)). lia. }
    assert (U32E : fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u32DSA d2)
                   = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))).
    { rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u32DSA_fun d2
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_prog _ WF2) ltac:(lia)).
      cbn [fst]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val.
      rewrite u32_funSA_eqA, F3, F5. reflexivity. }
    assert (U16E : fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u16DSA d4)
                   = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c4 (to_bytes (d_prog d4))).
    { rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u16DSA_fun d4
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_prog _ WF4) ltac:(lia)).
      cbn [fst]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val. rewrite K3, K5. reflexivity. }
    assert (U32R : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1)) < 2^32).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_bounds. lia. }
    assert (LENs : 1 <= zlength l <= 256) by (unfold Prelim.zlength; first [lia | (cbn [Z.of_N] in LEN; lia)]).
     
     
    pose proof MO4 as (_ & _ & _ & _ & _ & HP4s & _).
    assert (INs : In (p, Ab, 16 + zlength l) (ac_lb (arm_ctxA F FB) ++ LA4 ++ LBL3)).
    { apply in_or_app. right. apply in_or_app. left. rewrite ELA. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HP4s INs) as (RB1 & RB2 & RB3).
    assert (NEs : to_ablock (p, Ab, 16 + zlength l)
                  <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake scf) (ac_fr (arm_ctxA F FB))
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize scf)) by discriminate.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP4s
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_l _ _ _ _ INs)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_fk _ _ _ _ SINF) NEs) as DJs.
    cbn [to_ablock OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size ab3_addr ab3_size fst snd] in DJs, RB1, RB2, RB3.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.MinvcAstrSA.ablk_above_imgA _ _ RB1) as (RB4 & RB5).
    unfold Prelim.zlength in DJs, RB3, RB4, RB5.
    assert (STR5 : rw_cells psegsAS m5 (Ab + 16) [CB (length l) (to_bytes l)]).
    { change (ac_fr (arm_ctxA F FB)) with (ac_fr F) in DJs, SVSZ.
      eapply (rw_cells_transport psegsAS); [exact CELLS| exact MU5| exact WM5|].
      cbn [cells_size csize disjoint_from]. unfold V_A. unfold SA_V_SIZE, SA_V_OFF in SVSZ |- *. lia. }
    

    match goal with
    | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ ?Q _ =>
      assert (SWC : forall (mx : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y27 y28 y29 y30 y31 : word)
                           (FRy : bvmap 5 word) (fcy : bv 32),
                frm0 fcy ->
                MemInvAc librep hp AI (arm_ctxA F FB) RNG4 (sd_pc d4 x5) s4 mx (set_pc c4 x5) ->
                dframeA F FB lo mid sv mx -> dfkA FB mx ->
                presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx ->
                rw_cells psegsAS mx AddrAS.d_sc_astr [C1 (Z_to_bv 8 65)] ->
                rw_cells psegsAS mx (Ab + 16) [CB (length l) (to_bytes l)] ->
                hg0_a048A c r1 <> 0 ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG4 Q
                  (MS (mkR y1 (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (ac_gp (arm_ctxA F FB)))
                           (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A) y5 y6 y7
                           (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                           (Z_to_bv 64 FB) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 (V_A F)) y21
                           (Z_to_bv 64 (hg0_a048A c r1))
                           (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c1 (to_bytes (d_prog d1)) mod 9))
                           (Z_to_bv 64 (Z.min (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c4
                                                 (to_bytes (d_prog d4))) 40000))
                           (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))))
                           (Z_to_bv 64 (Ab + 16)) y27 y28 y29 y30 y31)
                      FRy (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_SW) fcy None mx
                      (seg_rom psegsAS)))
    end.
    { intros mx zz1 zz5 zz6 zz7 zz10 zz11 zz12 zz13 zz14 zz15 zz16 zz17 zz21 zz27 zz28 zz29 zz30 zz31 FRy fcy
             FRMy MCy DFRy DFKy PRy ASTRy STRy HVN.
      pose proof MCy as MCyo. apply MemInvAc_iff in MCyo. destruct MCyo as (LAy & LBLy & errvy & MOy).
      pose proof MOy as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMIy & _).
      assert (STy : st48 F FB RNG4 (sd_pc d4 x5) s4 mx (set_pc c4 x5) lo mid sv)
        by exact (conj FPA4 (conj MCy (conj DFRy DFKy))).
       
      destruct r1 as [[slot e]|]; [| exfalso; apply HVN; reflexivity].
      destruct FOUND as (SLT & EE & EK & EP & EHP & EPOS).
      pose proof MO0 as (_ & _ & WF0 & _ & _ & _ & LR0 & _).
      assert (INE : In e (d_h d)).
      { rewrite EE. apply nthN_In48A. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h_len _ WF0). lia. }
      destruct (LR_KINDS _ _ _ _ _ e LR0 INE) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ EK) as (g & EPg).
      assert (GZOF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_of (Some (slot, e))
                     = Some (slot, h_n e, g))
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_of; rewrite EPg; reflexivity).
      assert (NTHc : nthN slot (d_h (sd_pc d4 x5)) h_empty = {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := h_n e |}).
      { rewrite EHc, <- EE. clear - EK EPg. destruct e as [ek ep en]. cbn in *. subst. reflexivity. }
      set (pv := hg0_a048A c (Some (slot, e))) in *.
       
      change (nthN slot (pws c) 0) with pv in EHP, EPOS.
      assert (PW : nthN slot (pws (set_pc c4 x5)) 0 = pv).
      { change (nthN slot (map (fun w : Z * Z * Z => snd (fst w)) (mv_h c4)) 0 = pv).
        rewrite EMH4. reflexivity. }
      assert (CSTR_HEAD : mv_arena (set_pc c4 x5) + 16 = Ab + 16) by (change (mv_arena c4 + 16 = Ab + 16); now rewrite HEAD).
      assert (CSTR_ARENA : exists p' tail, d_arena (sd_pc d4 x5) = (p', 16 + zlength l) :: tail).
      { change (exists p' tail, d_arena d4 = (p', 16 + zlength l) :: tail). rewrite EAR. eauto. }
      assert (HPV : hp (Some (ZO_gz g)) pv) by (rewrite <- EPg; exact EHP).
      assert (PVR : 0 < pv < 2^64) by lia.
       
      match goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ ?Q _ =>
      assert (FMTK : forall (kN : N) (RET : Z) (w5 w6 w7 a1 a2 a3 a4 a5 a6 a7 w27 w28 w29 w30 w31 : word),
                (kN < 9)%N ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c1 (to_bytes (d_prog d1)) mod 9 = Z.of_N kN ->
                RET = pf_ret48 kN ->
                (RET = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_PFA
                 \/ RET = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_PFB
                 \/ RET = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_PF) ->
                pf_regs48 kN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) (Ab + 16)
                  (Z.min (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c4 (to_bytes (d_prog d4))) 40000)
                  a1 a2 a3 a4 ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG4 Q
                  (MS (mkR (Z_to_bv 64 RET) (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (ac_gp (arm_ctxA F FB)))
                           (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A) w5 w6 w7
                           (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                           (Z_to_bv 64 FB) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (FB + 128))
                           (Z_to_bv 64 pv)
                           (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c1 (to_bytes (d_prog d1)) mod 9))
                           (Z_to_bv 64 (Z.min (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c4
                                                 (to_bytes (d_prog d4))) 40000))
                           (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))))
                           (Z_to_bv 64 (Ab + 16)) w27 w28 w29 w30 w31)
                      FRy (Z_to_bv 64 AddrAS.f_gzprintf) fcy None mx (seg_rom psegsAS)))
      end.
      { intros kN RET w5 w6 w7 fa1 fa2 fa3 fa4 fa5 fa6 fa7 w27 w28 w29 w30 w31 KN9 HKk RETE RETC REGS.
         
        assert (JST : forall (Q' : machine_state -> Prop) (RNGx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
                             (mm : mem) (FRx : bvmap 5 word) (fcx : bv 32)
                             (rr1 rr2 rr3 rr4 rr5 rr6 rr7 rr8 rr9 rr10 rr11 rr12 rr13 rr14 rr15 rr16 rr17 rr18 rr19 rr20 rr21
                              rr22 rr23 rr24 rr25 rr26 rr27 rr28 rr29 rr30 rr31 : word),
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNGx Q'
                    (MS (mkR rr1 rr2 rr3 rr4 rr5 rr6 rr7 rr8 rr9 rr10 rr11 rr12 rr13 rr14 rr15 rr16 rr17 rr18 rr19 rr20 rr21
                             rr22 rr23 rr24 rr25 rr26 rr27 rr28 rr29 rr30 rr31)
                        FRx (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_PF) fcx None mm
                        (seg_rom psegsAS)) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNGx Q'
                    (MS (mkR rr1 rr2 rr3 rr4 rr5 rr6 rr7 rr8 rr9 rr10 rr11 rr12 rr13 rr14 rr15 rr16 rr17 rr18 rr19 rr20 rr21
                             rr22 rr23 rr24 rr25 rr26 rr27 rr28 rr29 rr30 rr31)
                        FRx (Z_to_bv 64 RET) fcx None mm (seg_rom psegsAS))).
        { intros Q' RNGx mm FRx fcx rr1 rr2 rr3 rr4 rr5 rr6 rr7 rr8 rr9 rr10 rr11 rr12 rr13 rr14 rr15 rr16 rr17 rr18 rr19 rr20
                 rr21 rr22 rr23 rr24 rr25 rr26 rr27 rr28 rr29 rr30 rr31 KPF.
          destruct RETC as [E|[E|E]]; rewrite E;
            [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_j1
            | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_j2
            | idtac ]; exact KPF. }
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        rewrite GZOF. cbv beta iota.
        rewrite CH, HKk, N2Z.id, U32E, U16E, wc48A.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind.
        { assert (kit_at_entry : exists m0, exit_kitA m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 mx)
            by (exists m; exact (conj XK PRy)).
          eapply (PF48 F FB RNG4 (sd_pc d4 x5) s4 mx (set_pc c4 x5) lo mid sv slot (h_n e) pv g kN
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) l (Ab + 16)
                    (Z.min (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c4 (to_bytes (d_prog d4))) 40000)
                    RET).
          all: try first [ exact CTX | exact STy | exact DI5 | exact GZR5 | exact budget5 | exact kit_at_entry | exact FRMy | exact SLT
                         | exact NTHc | exact HPV | exact PVR | exact U32R | exact STRy | exact BYTES | exact IN0
                         | exact LENs | exact PW | exact CSTR_HEAD | exact CSTR_ARENA | exact ASTRy | exact KN9 | exact REGS | exact RETE | reflexivity
                         | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.ASTR_MAX; lia) | lia ]. }
        intros [[rc0 g'] d'] s' RNG' ms' PO.
        unfold pf_post48 in PO. cbv beta iota in PO.
        destruct PO as (FK1 & RCR & lo_ret & mid_ret & ra1 & t01 & t11 & t21 & a11 & a21 & a31 & a41 & a51 & a61 & a71 & t31 & t41 & t51 & t61
                        & FR1 & fc1 & m1x & c1x & EMS1 & FRM1 & ST1 & DI1x & NTH1 & PW1 & HPV1 & PR1x & MF1).
        subst ms'. cbn [fst snd].
         
        match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA _ _ _ _ ?MS0 =>
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind RNG' _ _ s'
                    (fun p0 s'' RNG'' ms'' => p0 = (tt, hst48 slot (h_n e) g' d') /\ s'' = s' /\ RNG'' = RNG' /\ ms'' = MS0));
          [ apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG' _
                     (fun d0 : dstate aptrA zt zobj => (tt, hst48 slot (h_n e) g' d0)) d');
            [ intros s0; reflexivity
            | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done; repeat split ]
          | ] end.
        intros p0 s'' RNG'' ms'' (-> & -> & -> & ->). cbv beta. cbn [fst snd].
         
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
        unfold arm_regsSA.
        apply JST.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
        { eapply (GZERR48 F FB RNG' (hst48 slot (h_n e) g' d') s' m1x c1x lo_ret mid_ret sv slot (h_n e) pv rc0 g').
          all: try first [ exact CTX | exact ST1 | exact DI1x | exact FRM1 | exact SLT | exact NTH1 | exact HPV1 | exact PW1 | exact PVR
                         | exact RCR ]. }
        intros ms2 PO2.
        destruct PO2 as (lo' & mid' & t02 & t12 & t22 & a62 & a72 & t32 & t42 & t52 & t62 & FR2 & fc2 & m2x & EMS2 & FRM2 & ST2 & ER2
                         & PR2x).
        subst ms2. cbv beta.
         
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind.
        { eapply (NOTE48 F FB RNG' d x3 (hst48 slot (h_n e) g' d') s' m2x c1x lo' mid' sv (Z.of_N kN)
                    (Z.min (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c4 (to_bytes (d_prog d4))) 40000) rc0
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_errS g')).
          all: try first [ exact CTX | exact ST2 | exact DI1x | exact AR | exact PC3 | exact FRM2 | exact RCR | exact ER2
                         | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_monoA;
                            [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA;
                              [exact MF0| exact MF1| lia| lia]
                            | lia])
                         | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.ASTR_MAX; lia) | lia ]. }
        intros [u3 d3] s3 RNG3 ms3 PO3. destruct u3.
        unfold note_post48 in PO3.
        destruct PO3 as (FK3 & ra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & t33 & t43 & t53 & t63
                         & FRn3 & fc3 & m3x & c3x & EMSn3 & FRM3 & ST3 & PR3x & MF3).
        subst ms3. cbn [fst snd] in *. cbv beta.
         
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG3 _
                 (fun d0 : dstate aptrA zt zobj => (if rc0 <=? 0 then DSL_LIBERR else DSL_OK, d0)) d3);
          [intros s0; reflexivity|].
        unfold arm_regsSA.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_tail _ RNG3 rc0 m3x FRn3 fc3); [exact RCR|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        assert (RCV : (if rc0 <? 1 then 1 else 0) = (if rc0 <=? 0 then DSL_LIBERR else DSL_OK)).
        { unfold DSL_LIBERR, DSL_OK. destruct (Z.ltb_spec rc0 1); destruct (Z.leb_spec rc0 0); first [reflexivity | lia]. }
        rewrite RCV.
        pose proof ST3 as (FPA3 & MC3x & DFR3 & DFK3).
        split.
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans; [exact FPK4|].
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans; [exact FK1| exact FK3]. }
        unfold arm_postSA. cbv beta iota zeta.
        do 27 eexists.
        split; [first [reflexivity | (unfold arm_regsSA; reflexivity)]|].
        split; [exact FRM3|].
        split; [unfold DSL_LIBERR, DSL_OK; destruct (rc0 <=? 0); lia|].
        split; [exists c3x; exact MC3x|].
        split; [exact DFR3|].
        split; [exact DFK3|].
        split.
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact PRy|].
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact PR1x|].
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact PR2x| exact PR3x]. }
        eapply (arm_frame_mf48A 17 d d3 x3); [| exact PC3| lia].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_monoA;
          [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA;
            [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA; [exact MF0| exact MF1| lia| lia]
            | exact MF3| lia| lia]
          | lia]. }
       
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_sw _ RNG4
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c1 (to_bytes (d_prog d1)) mod 9) FB mx);
        [ apply Z.mod_pos_bound; lia | exact FBR | exact MEMIy | exact H3 | | | | | | | | | ].
      - intros HK y10' y11'.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_f0 _ RNG4
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) mx FRy fcy);
          [ exact U32R |].
        eapply (FMTK 0%N).
        all: first [ reflexivity | lia | (left; reflexivity) | (right; left; reflexivity) | (right; right; reflexivity)
                   | (cbn [pf_regs48]; repeat split; reflexivity) ].
      - intros HK y10' y11'.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_f1 _ RNG4
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) mx FRy fcy);
          [ exact U32R |].
        eapply (FMTK 1%N).
        all: first [ reflexivity | lia | (left; reflexivity) | (right; left; reflexivity) | (right; right; reflexivity)
                   | (cbn [pf_regs48]; repeat split; reflexivity) ].
      - intros HK y10' y11'.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_f2 _ RNG4
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) mx FRy fcy);
          [ exact U32R |].
        eapply (FMTK 2%N).
        all: first [ reflexivity | lia | (left; reflexivity) | (right; left; reflexivity) | (right; right; reflexivity)
                   | (cbn [pf_regs48]; repeat split; reflexivity) ].
      - intros HK y10' y11'.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_f3 _ RNG4
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) mx FRy fcy);
          [ exact U32R |].
        eapply (FMTK 3%N).
        all: first [ reflexivity | lia | (left; reflexivity) | (right; left; reflexivity) | (right; right; reflexivity)
                   | (cbn [pf_regs48]; repeat split; reflexivity) ].
      - intros HK y10' y11'.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_f4 _ RNG4
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) mx FRy fcy);
          [ exact U32R |].
        eapply (FMTK 4%N).
        all: first [ reflexivity | lia | (left; reflexivity) | (right; left; reflexivity) | (right; right; reflexivity)
                   | (cbn [pf_regs48]; repeat split; reflexivity) ].
      - intros HK y10' y11'.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_f5 _ RNG4
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) mx FRy fcy);
          [ exact U32R |].
        eapply (FMTK 5%N).
        all: first [ reflexivity | lia | (left; reflexivity) | (right; left; reflexivity) | (right; right; reflexivity)
                   | (cbn [pf_regs48]; repeat split; reflexivity) ].
      - intros HK y10' y11'.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_f6 _ RNG4
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) mx FRy fcy);
          [ exact U32R |].
        eapply (FMTK 6%N).
        all: first [ reflexivity | lia | (left; reflexivity) | (right; left; reflexivity) | (right; right; reflexivity)
                   | (cbn [pf_regs48]; repeat split; reflexivity) ].
      - intros HK y10' y11'.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_f7 _ RNG4
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) mx FRy fcy);
          [ exact U32R |].
        eapply (FMTK 7%N).
        all: first [ reflexivity | lia | (left; reflexivity) | (right; left; reflexivity) | (right; right; reflexivity)
                   | (cbn [pf_regs48]; repeat split; reflexivity) ].
      - intros HK.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_f8 _ RNG4
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c2 (to_bytes (d_prog d1))) mx FRy fcy);
          [ exact U32R |].
        eapply (FMTK 8%N).
        all: first [ reflexivity | lia | (left; reflexivity) | (right; left; reflexivity) | (right; right; reflexivity)
                   | (cbn [pf_regs48]; repeat split; reflexivity) ]. }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_s4 _ RNG4
              (hg0_a048A c r1) (Ab + 16)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c4 (to_bytes (d_prog d4))) b5 m5);
      [ exact A0R | lia | exact UR5 | exact B5R | exact MI5 | exact B5C
      | first [exact H1 | exact H2 | exact H3 | exact H4 | exact H5 | exact H6 | exact H7 | exact H8 | exact H9] | | | | ].
    1: { intros HV0. apply SKIPC. left.
         destruct r1 as [[sl1 e1]|];
          [ exfalso; destruct FOUND as (_ & _ & _ & _ & _ & HPOS);
            change (nthN sl1 (pws c) 0) with (hg0_a048A c (Some (sl1, e1))) in HPOS; lia
          | reflexivity ]. }
     
    1: { intros _ HC0. exfalso. lia. }
     
    1: { intros HVN HCN HB65. subst b5.
         eapply (SWC m5); [ exact FRM4 | exact MC5 | exact FR5 | exact DFK5 | exact PRESARM | exact B5C | exact STR5
                          | exact HVN ]. }
     
    intros HVN HCN HBN.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Tac.rw_cells_split_CB psegsAS m5 AddrAS.d_sc_astr [] 40001 sa5 []
                  [40000%nat; 1%nat] SA5C eq_refl) as SP2.
    cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Tac.mk_CB_cells] in SP2.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.EntryKitA.rw_cells_app psegsAS m5 AddrAS.d_sc_astr [_] _ SP2)
      as [SLOa SHIa].
    change (Z.of_nat (cells_size [CB 40000 (firstn 40000 sa5)])) with 40000 in SHIa.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzMemsetLawA.gzc_rt_memset_lawA m5) as RTM.
    pose proof MO5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RTC5 & _).
    destruct (RTM RTC5) as (GOT5 & SHBR5 & LAY5 & FG15 & FG25 & REAL5).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_ASTR in *.
     
    assert (AS0 : AddrAS.img_lo <= AddrAS.d_sc_astr) by (intro X; vm_compute in X; discriminate X).
    assert (AS1 : 0 <= AddrAS.img_lo) by (intro X; vm_compute in X; discriminate X).
    assert (AS2 : AddrAS.d_sc_astr + 40001 <= AddrAS.img_hi) by (intro X; vm_compute in X; discriminate X).
    assert (AS3 : AddrAS.img_hi <= 2 ^ 47) by (intro X; vm_compute in X; discriminate X).
    try change (V_A (arm_ctxA F FB)) with (V_A F) in SVIMA.
     
    pose proof MO5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GLOB5 & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GlobShzTopSA.gs_tabTopSA m5 GLOB5) as GTAB5.
    assert (INR5 : In (AddrAS.d_sc_astr, 40001) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.ASAN_GLOBALS_A).
    { assert (EBR : existsb (fun g => andb (Z.eqb (fst g) AddrAS.d_sc_astr) (Z.eqb (snd g) 40001))
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.ASAN_GLOBALS_A = true) by (vm_compute; reflexivity).
      apply existsb_exists in EBR. destruct EBR as ([P0 n0] & INP0 & EQP0).
      apply andb_prop in EQP0. destruct EQP0 as [EP1 EP2]. apply Z.eqb_eq in EP1. apply Z.eqb_eq in EP2.
      cbn [fst snd] in EP1, EP2. subst P0 n0. exact INP0. }
    assert (NREL5 : ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA AddrAS.d_sc_astr).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA. intros [RR1 RR2].
      apply Z.leb_le in RR1. apply Z.ltb_lt in RR2. revert RR1 RR2. vm_compute. intros RR1 RR2. discriminate. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_okA m5 _ _ GTAB5 INR5 NREL5)
      as (SHZ5 & AMR5 & NSZ5 & RLO5 & RHI5 & M15 & M25 & L15 & L25 & SWW5).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanMemset6a.am_unpoisoned_of_shz m5 AddrAS.d_sc_astr 40001
                  ltac:(lia) ltac:(lia) ltac:(lia) SHZ5) as UP5.
    assert (WIN5 : exists RLO RHI, RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ RLO <= AddrAS.d_sc_astr
                     /\ AddrAS.d_sc_astr + 40000 <= RHI
                     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw psegsAS m5 RLO (RHI - RLO)).
    { exists RLO5, RHI5. split; [exact M15|]. split; [exact M25|]. split; [exact L15|]. split; [lia| exact SWW5]. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanMemset6a.am_win m5 AddrAS.d_sc_astr 40000 ltac:(lia) ltac:(lia)
                ltac:(lia) WIN5) as (R2W5 & WR2W5).
    assert (E64a : 64 * (AddrAS.d_sc_astr / 64) = AddrAS.d_sc_astr) by (vm_compute; reflexivity).
    assert (E64b : 64 * ((AddrAS.d_sc_astr + 40000 + 63) / 64) = AddrAS.d_sc_astr + 40000) by (vm_compute; reflexivity).
    rewrite E64a, E64b in WR2W5.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AMemsetW.amemset_spec RNG4
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                m5 (ac_lo (arm_ctxA F FB)) (firstn 40000 sa5) AddrAS.d_sc_astr (AddrAS.d_sc_astr + 40000)).
      all: try first [ exact MI5 | exact H3 ].
      all: try rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit (ac_s1 F)) by lia.
      all: try rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit AddrAS.d_sc_astr) by lia.
      all: try rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit 40000) by lia.
      all: try first [ exact STL5 | exact GOT5 | exact SHBR5 | exact LAY5 | exact FG15 | exact FG25 | exact REAL5 | exact SLOa
                     | exact RLO4
                     | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH; lia)
                     | (left; unfold SA_V_SIZE in *; lia)
                     | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact H3| lia])
                     | lia ].
      all: try first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_sub; [exact UP5| lia| lia])
                     | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanMemset6a.am_app_blk;
                        [lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng in *; lia])
                     | exact WR2W5
                     | (split; [lia|]; split; [lia|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|];
                        split; [lia|]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KEND; lia)
                     | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact H4|];
                        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, shadow_of, SHB;
                        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ]. }
    intros ms7 PO7.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AMemsetW.amemset_post in PO7.
    destruct PO7 as (t07 & t17 & t27 & a17 & a27 & a37 & a47 & a57 & a67 & a77 & t37 & t47 & t57 & t67 & m7
                     & EMS7 & MU7 & WM7 & MI7 & ST7 & FILL7).
    subst ms7.
    try rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit (ac_s1 F)) in MU7 by lia.
    try rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit (ac_s1 F)) in ST7 by lia.
    try rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit AddrAS.d_sc_astr) in MU7 by lia.
    try rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit AddrAS.d_sc_astr) in FILL7 by lia.
    try rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit 40000) in MU7 by lia.
    try rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit 40000) in FILL7 by lia.
    try rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit 65) in FILL7 by lia.
    assert (RPEm : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc
                     (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_MEMSET)
                   = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_MEMSET).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_RET_MEMSET;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    rewrite RPEm.
     
    assert (LM : ac_lo (arm_ctxA F FB) + 4096 <= ac_s1 F - 2224).
    { pose proof SALS as SALSc. change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in SALSc. rewrite SPEQ in SALSc.
      unfold ARM_STACK_A, SA_DS_FRAME in SALSc. lia. }
     
    assert (SHI7 : rw_cells psegsAS m7 (AddrAS.d_sc_astr + 40000) [CB 1 (firstn 1 (skipn 40000 sa5))]).
    { eapply (rw_cells_transport psegsAS); [exact SHIa| exact MU7| exact WM7|].
      cbn [cells_size csize disjoint_from]. unfold SA_V_SIZE in *. lia. }
    destruct (rw_cells_C1_headA m7 (AddrAS.d_sc_astr + 40000) 1 (firstn 1 (skipn 40000 sa5)) eq_refl SHI7)
      as (w7 & W7R & C17).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.sa48_s5 _ RNG4 (Z_to_bv 8 w7) m7);
      [ exact MI7 | exact C17 | exact H3 | ].
    intros m8 MU8 WM8 MI8 NUL8.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_ASTR in MU8.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A48_walk.SA48_ASTR in NUL8.
     
    assert (FILL8 : rw_cells psegsAS m8 AddrAS.d_sc_astr
                      [CB (Z.to_nat 40000) (repeat (Z_to_bv 8 (65 mod 256)) (Z.to_nat 40000))]).
    { eapply (rw_cells_transport psegsAS); [exact FILL7| exact MU8| exact WM8|].
      cbn [cells_size csize disjoint_from]. lia. }
    assert (JOIN : forall (mm : word -> option byte) (A : Z) (n : nat) (bs : list byte) (b : byte),
              rw_cells psegsAS mm A [CB n bs] -> rw_cells psegsAS mm (A + Z.of_nat n) [C1 b] ->
              rw_cells psegsAS mm A [CB (S n) (bs ++ [b])]).
    { intros mm A n bs b [[JWF1 JB1] JW1] [[_ JB2] JW2].
      cbn [cells_wf cell_wf] in JWF1. destruct JWF1 as [JL1 _].
      cbn [cells_bytes cbytes cells_size csize] in JB1, JB2, JW1, JW2. rewrite ?app_nil_r in JB1, JB2.
      destruct JW1 as (X0 & X1 & X2). destruct JW2 as (Y0 & Y1 & Y2).
      split; [split|].
      - cbn. split; [rewrite app_length; cbn; lia| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app. split; [exact JB1|]. rewrite JL1. exact JB2.
      - cbn [cells_size csize]. split; [lia|]. split; [lia|]. intros i Hi.
        destruct (Z.lt_ge_cases i (Z.of_nat n)) as [Hl|Hg].
        + apply X2. lia.
        + replace (A + i) with (A + Z.of_nat n + (i - Z.of_nat n)) by lia. apply Y2. lia. }
    assert (CELL8 : rw_cells psegsAS m8 AddrAS.d_sc_astr
                      [CB (S (Z.to_nat 40000)) (repeat (Z_to_bv 8 (65 mod 256)) (Z.to_nat 40000) ++ [Z_to_bv 8 0])]).
    { apply (JOIN m8 AddrAS.d_sc_astr (Z.to_nat 40000) _ _ FILL8).
      change (Z.of_nat (Z.to_nat 40000)) with 40000. exact NUL8. }
     
    assert (MU58 : munch [(ac_s1 F - 2224, ac_s1 F); (AddrAS.d_sc_astr, AddrAS.d_sc_astr + 40001)] m5 m8).
    { eapply munch_trans.
      - eapply munch_weaken; [| exact MU7]. intros x X. cbn in X |- *. destruct X as (X1 & X2 & _).
        split; [exact X1|]. split; [| exact I]. intros [Xa Xb]. apply X2. lia.
      - eapply munch_weaken; [| exact MU8]. intros x X. cbn in X |- *. destruct X as (X1 & X2 & _).
        split; [| exact I]. intros [Xa Xb]. apply X2. lia. }
    assert (WM58 : wmono psegsAS m5 m8) by (eapply wmono_trans; [exact WM7| exact WM8]).
    assert (ST8 : stk psegsAS m8 (ac_lo (arm_ctxA F FB)) (ac_s1 F)).
    { eapply (stk_transport_disjoint psegsAS); [exact ST7| exact MU8| exact WM8|].
      cbn [disjoint_from]. unfold SA_V_SIZE in *. lia. }
     
    assert (MC8 : MemInvAc librep hp AI (arm_ctxA F FB) RNG4 (sd_pc d4 x5) s4 m8 (set_pc c4 x5)).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.MinvcAstrSA.minvc_astr_storeA librep hp AI LR_FRAME_S GS_FRAME ACI_DSLC
                (arm_ctxA F FB) RNG4 (sd_pc d4 x5) s4 m5 m8 (set_pc c4 x5) (ac_s1 F) 2224 _ ASITE MC5);
        [ lia | exact LM | exact SPT2 | exact MU58 | exact WM58 | exact MI8 | exact ST8 | exact CELL8
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.AstrOk.astr_ok_fill ]. }
     
    assert (P58 : forall W, presFA AI (arm_ctxA F FB) W m5 m8)
      by (intros W; exact (presF_astr48A (arm_ctxA F FB) RNG4 (sd_pc d4 x5) s4 m5 m8 (set_pc c4 x5) W (ac_s1 F) 2224
                             ASITE MC5 ltac:(lia) LM SPT2 MU58 WM58)).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.MinvcAstrSA.ablk_above_imgA _ _ ABLK) as (FBI1 & FBI2).
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DsFrameSA.ds_fk_fsizeSA as FFS8.
    assert (FR8 : dframeA F FB lo mid sv m8).
    { unfold dframeA. eapply (rw_cells_transport psegsAS); [exact FR5| exact MU58| exact WM58|].
      cbn [disjoint_from]. unfold SA_V_SIZE in *. lia. }
    assert (PALL8 : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m8)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact PALL| exact (P58 _)]).
    assert (DFK8 : dfkA FB m8) by exact (dfk_presA F FB RNG _ _ m m m8 AOK HP0 PALL8 DFK).
    assert (PRES8 : presFA AI (arm_ctxA F FB) (winArmSA F FB) m m8)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact PRESARM| exact (P58 _)]).
    assert (ASTR8 : rw_cells psegsAS m8 AddrAS.d_sc_astr [C1 (Z_to_bv 8 65)]).
    { assert (E40 : Z.to_nat 40000 = S (Z.to_nat 39999)) by (rewrite <- Z2Nat.inj_succ by lia; reflexivity).
      pose proof FILL8 as F8. rewrite E40 in F8. cbn [repeat] in F8. change (65 mod 256) with 65 in F8.
      exact (rw_cells_C1_hd48A _ _ _ _ _ F8). }
    assert (STR8 : rw_cells psegsAS m8 (Ab + 16) [CB (length l) (to_bytes l)]).
    { eapply (rw_cells_transport psegsAS); [exact STR5| exact MU58| exact WM58|].
      cbn [cells_size csize disjoint_from]. lia. }
    eapply (SWC m8); [ exact FRM4 | exact MC8 | exact FR8 | exact DFK8 | exact PRES8 | exact ASTR8 | exact STR8
                     | exact HVN ].
  Qed.
End ArmA48.
