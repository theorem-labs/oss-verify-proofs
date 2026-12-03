(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU DispatchSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DictionaryWalk17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.   Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation rc_okZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ.
Local Notation wz z := (Z_to_bv 64 z).

Lemma mf_arm_frame7 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

Lemma rc_okZ_rng7 : forall r, 0 <= rc_okZ r <= 2.
Proof.
  intros r. unfold rc_okZ.
  destruct (r =? Z_OK); first [unfold DSL_OK; lia | unfold DSL_LIBERR; lia | lia].
Qed.

Lemma img0_7 : 0 <= AddrAUS.img_hi.
Proof. first [lia | (intro X; vm_compute in X; discriminate X)]. Qed.
Lemma scd_in_img7 : AddrAUS.img_lo <= SA7_SC_DICT /\ SA7_SC_DICT + 8 <= AddrAUS.img_hi.
Proof.
  unfold SA7_SC_DICT.
  split; first [lia | (intro X; vm_compute in X; discriminate X)].
Qed.

Lemma disj1_7 : forall lo hi A n, A + n <= lo \/ hi <= A -> disjoint_from [(lo, hi)] A n.
Proof.
  intros lo hi A n H. cbn.
  first [split; [exact H| exact I] | split; [lia| exact I] | lia].
Qed.

Local Ltac csz7 := lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
  let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.

Lemma fb_num7 {rc : runConstT} : forall FB,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
    (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
  AddrAUS.img_hi <= FB /\ 0 <= FB /\ FB + 1024 + 8 <= 2^47.
Proof.
  intros FB BK. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ BK) as (A1 & A2 & _ & A4).
  replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in A4
    by (vm_compute; reflexivity).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in A1. lia.
Qed.

Section Arm7SA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  Definition E7 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (sb : bv 8) (w : word) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA librep hp AI F FB RNG d s m c sv 528 66 [C4 w] [sb].
  Variable DB7 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> Z -> list Z -> Prop.

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

  Definition mWD7 : MDA (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf dmA dfA psa_so set_so_psa.
  Definition mNT7 (rcv n : Z) : MDA unit :=
    znote psa_so set_so_psa (DslBytes.s "inf_getdict rc="%string ++ sdecZ rcv ++ DslBytes.s " n="%string ++ udecZ n
                             ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl).
  Definition mRP7 (dd : list Z) : MDA unit :=
    zreport psa_so set_so_psa (DslBytes.s "  dict"%string) 0 dd.
  Definition mKP7 (dd : list Z) : MDA unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD dmA dfA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW dd.

  Definition ctx7 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SAU_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
         (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
    /\ FB mod 64 = 0 /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st7Oc (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Definition st7O (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st7Oc F FB RNG d s m c sv.
  Definition st7Ic (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (v sdict : Z) : Prop :=
    E7 F FB RNG d s m c sv (Z_to_bv 8 4) (wz v) /\ 0 < sdict < 2^64 /\ rw_cells psegsAUS m SA7_SC_DICT [C8 (wz sdict)].
  Definition st7I (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (v sdict : Z) : Prop :=
    exists c : vmc, st7Ic F FB RNG d s m c sv v sdict.
  Definition room7 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSAU d0 /\ mfSA k d0 d /\ dinv d.
  Definition ret7 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAUS).
  Definition src7 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ds : inflate_state) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N
    /\ nthN slot (d_h d) h_empty
       = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z ds); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.

  Definition wd_post7 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s7 s8 s9 s10 s11 : word)
      (w : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) (d' : DS) (s' : PStateA)
      (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret7 F FB (wz 2) SA7_RET_WD (wz pv) (wz (FB + 528)) s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st7Oc F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room7 d 21 d'
         /\ match w with
            | None => pv = 0
            | Some (slot, hnv, z, ds) => src7 d' c' slot hnv z ds pv
            end.
  Definition dgd_post7 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (sdict : Z) (ds : inflate_state) (s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    let '(rcv, dd) := InflateApi2.inflateGetDictionary_m ds in
    exists (fc' : bv 32) (m' : mem),
      ret7 F FB (wz 2) SA7_RET_DGD (wz rcv) (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31 /\ zlength dd <= 32768
      /\ st7I F FB RNG d s m' sv (zlength dd) sdict /\ DB7 F FB RNG d s m' sdict dd
      /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Definition nt_post7 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (sdict : Z)
      (dd : list Z) (rcv : Z) (s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret7 F FB (wz rcv) SA7_RET_NOTE a0 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st7I F FB RNG' d' s' m' sv (zlength dd) sdict /\ DB7 F FB RNG' d' s' m' sdict dd
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room7 d0 22 d'.
  Definition rp_post7 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (sdict : Z)
      (dd : list Z) (s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret7 F FB (wz 0) SA7_RET_REPORT a0 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st7I F FB RNG' d' s' m' sv (zlength dd) sdict /\ DB7 F FB RNG' d' s' m' sdict dd
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room7 d0 23 d'.
  Definition kp_post7 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (sdict : Z)
      (dd : list Z) (s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret7 F FB (wz 0) SA7_RC a0 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ (exists c, E7 F FB RNG' d' s' m' c sv (Z_to_bv 8 4) (wz (zlength dd)))
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room7 d0 38 d'.

  Hypothesis Z7S : zstepS 17%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_getdict dmA dfA psa_so set_so_psa.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
        \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
        \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                        \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b))
                       /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Local Ltac slot7 := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_okA, SAU_DS_LOC, SAU_DS_FKN; cbn; lia.
  Lemma FOPEN7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word),
    ctx7 F FB sv -> st7Oc F FB RNG d s m c sv -> exists (sb : bv 8) (w : word), E7 F FB RNG d s m c sv sb w.
  Proof.
    intros F FB RNG d s m c sv _ (FP & MC & DF & DK). unfold E7.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_open4A librep hp AI F FB RNG d s m c sv 528 66
             ltac:(slot7) FP MC DF DK).
  Qed.
  Lemma FCELL7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (sb : bv 8) (w : word),
    ctx7 F FB sv -> E7 F FB RNG d s m c sv sb w ->
    fpA F RNG /\ mem_inv psegsAUS m /\ glob_shzSAU m
    /\ rw_cells psegsAUS m (shadow_of FB + 66) [C1 sb] /\ rw_cells psegsAUS m (FB + 528) [C4 w]
    /\ rng RNG (shadow_of FB + 66) 1 /\ rng RNG (FB + 528) 4
    /\ AddrAUS.img_hi <= shadow_of FB /\ shadow_of FB + 128 <= 2^64.
  Proof.
    intros F FB RNG d s m c sv sb w (AOK & ESP & BK & F64 & LSV & RSV) EE. unfold E7 in EE.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ EE)
      as (FP & MC & MI & GS & RL & RS).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_rngA librep hp AI F FB RNG d s m c 528 4 66 1
                ltac:(slot7) FP MC) as (R1 & R2).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_numA FB BK) as (N1 & N2 & N3 & N4).
    exact (conj FP (conj MI (conj GS (conj RS (conj RL (conj R2 (conj R1 (conj N3 N4)))))))).
  Qed.
  Lemma FSH7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (sb : bv 8) (w : word) (m1 : mem) (sb' : bv 8),
    ctx7 F FB sv -> E7 F FB RNG d s m c sv sb w ->
    munch [(shadow_of FB + 66, shadow_of FB + 67)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    rw_cells psegsAUS m1 (shadow_of FB + 66) [C1 sb'] ->
    E7 F FB RNG d s m1 c sv sb' w /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
  Proof.
    intros F FB RNG d s m c sv sb w m1 sb' (AOK & ESP & BK & F64 & LSV & RSV) EE MU WM MI1 C1'. unfold E7 in *.
    replace (shadow_of FB + 67) with (shadow_of FB + 66 + Z.of_nat (length [sb])) in MU by (cbn; lia).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE
             ACI_BUF F FB RNG d s m m1 c sv 528 66 [C4 w] [sb] [sb'] AOK ESP BK F64 LSV ltac:(slot7) EE MU WM MI1 C1' eq_refl).
  Qed.
  Lemma FER7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (sb : bv 8) (w : word) (m1 : mem) (w' : word),
    ctx7 F FB sv -> E7 F FB RNG d s m c sv sb w ->
    munch [(FB + 528, FB + 532)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    rw_cells psegsAUS m1 (FB + 528) [C4 w'] ->
    E7 F FB RNG d s m1 c sv sb w' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
  Proof.
    intros F FB RNG d s m c sv sb w m1 w' (AOK & ESP & BK & F64 & LSV & RSV) EE MU WM MI1 C4'. unfold E7 in *.
    replace (FB + 532) with (FB + 528 + Z.of_nat (cells_size [C4 w])) in MU by (cbn; lia).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_locA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE
             ACI_BUF F FB RNG d s m m1 c sv 528 66 [C4 w] [C4 w'] [sb] AOK ESP BK F64 LSV ltac:(slot7) EE MU WM MI1 C4' eq_refl).
  Qed.
  Lemma FCLOSE7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (w : word),
    ctx7 F FB sv -> E7 F FB RNG d s m c sv (Z_to_bv 8 (-8)) w -> st7Oc F FB RNG d s m c sv.
  Proof.
    intros F FB RNG d s m c sv w _ EE. unfold E7 in EE.
    assert (E8 : nth (Z.to_nat 66) SAU_DS_SHPAT 0 = -8) by reflexivity.
    rewrite <- E8 in EE.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_close1A librep hp AI F FB RNG d s m c sv 528 66
                [C4 w] ltac:(slot7) EE) as (FP & MC & DF & DK).
    exact (conj FP (conj MC (conj DF DK))).
  Qed.
  Lemma SCD7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word),
    ctx7 F FB sv -> st7Oc F FB RNG d s m c sv ->
    exists sdict : Z, 0 < sdict < 2^64 /\ rw_cells psegsAUS m SA7_SC_DICT [C8 (wz sdict)] /\ zt_dict_ok (d_t d) = true.
  Proof.
    intros F FB RNG d s m c sv _ (FP & MC & DF & DK).
    pose proof MC as (LA & LBL & errv & V & REL & WF & CH & SCR & HP & _).
    destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                     & C1' & C2' & C3' & C4' & K1 & K2 & K3).
    exists (A3 + 16). split; [| split; [exact C3'| exact T3]].
    lazymatch type of ELA with _ = _ ++ [_; (_, _, ?s3); _; _] =>
      assert (IN3 : In (p3, A3, s3) (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; auto 10)
    end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HP IN3) as (BB & B1 & B2).
    unfold ab3_addr, ab3_size in BB, B1, B2. cbn [fst snd] in BB, B1, B2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ BB) as (L1 & L2 & L3 & L4).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in L1. pose proof img0_7. lia.
  Qed.

  Hypothesis WD7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx7 F FB sv -> st7O F FB RNG d s m sv -> room7 d 0 d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mWD7 d) s
      (fun r s' RNG' ms' => wd_post7 F FB RNG d m sv s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA7_RET_WD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0)
             a2 a3 a4 a5 a6 a7 (wz (FB + 528)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS)).

  Hypothesis DGD7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (sdict : Z) (slot : N) (hnv : Z) (z : zstrm) (ds : inflate_state) (pv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx7 F FB sv -> st7Ic F FB RNG d s m c sv 0 sdict -> room7 d0 21 d -> src7 d c slot hnv z ds pv -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (dgd_post7 F FB RNG d s m sv sdict ds s8 s9 s10 s11)
      (MS (arm_regsSAU F FB (wz 2) (wz SA7_RET_DGD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz sdict) (wz (FB + 528))
             a3 a4 a5 a6 a7 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_inflateGetDictionary) fc None m (seg_rom psegsAUS)).

  Hypothesis NOTE7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (sdict : Z) (dd : list Z) (rcv : Z)
      (t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx7 F FB sv -> st7I F FB RNG d s m sv (zlength dd) sdict -> DB7 F FB RNG d s m sdict dd -> room7 d0 21 d ->
    -2^31 <= rcv < 2^31 -> zlength dd <= 32768 -> frm0 fc ->
    implMDA RNG (mNT7 rcv (zlength dd) d) s
      (fun r s' RNG' ms' => nt_post7 F FB RNG d0 m sv sdict dd rcv s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz rcv) (wz SA7_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA7_FMT)
             (wz rcv) (wz (zlength dd)) a4 a5 a6 a7 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).

  Hypothesis REPORT7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (sdict : Z) (dd : list Z)
      (t0 t1 t2 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx7 F FB sv -> st7I F FB RNG d s m sv (zlength dd) sdict -> DB7 F FB RNG d s m sdict dd -> room7 d0 22 d ->
    zlength dd <= 32768 -> frm0 fc ->
    implMDA RNG (mRP7 dd d) s
      (fun r s' RNG' ms' => rp_post7 F FB RNG d0 m sv sdict dd s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 0) (wz SA7_RET_REPORT) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA7_STR_DICT)
             (wz 0) (wz sdict) (wz (zlength dd)) a5 a6 a7 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_report) fc None m (seg_rom psegsAUS)).

  Hypothesis KEEP7 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (sdict : Z) (dd : list Z)
      (t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx7 F FB sv -> st7I F FB RNG d s m sv (zlength dd) sdict -> DB7 F FB RNG d s m sdict dd -> room7 d0 23 d ->
    zlength dd <= 32768 -> exit_kitA m -> frm0 fc ->
    implMDA RNG (mKP7 dd d) s
      (fun r s' RNG' ms' => kp_post7 F FB RNG d0 m sv sdict dd s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 0) (wz SA7_RC) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 1)
             (wz sdict) (wz (zlength dd)) a4 a5 a6 a7 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_keep) fc None m (seg_rom psegsAUS)).

  Hypothesis XKKEEP7 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DispatchSAU.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC7 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.LOCALE_OK_SAU m.

  Lemma implMDA_bindD7 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run7 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix7 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
  Lemma implMDA_tget7 : forall {A} RNG (k : zt -> MDA A) (d : DS) s Q ms,
    implMDA RNG (k (d_t d) d) s Q ms -> implMDA RNG (bindD (@DslPrimD.tget PStateA aptrA zt zobj) k d) s Q ms.
  Proof.
    intros A RNG k d s Q ms H.
    eapply (implMDA_bindD7 RNG (@DslPrimD.tget PStateA aptrA zt zobj) k d s
              (fun r s' RNG' ms' => r = (d_t d, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run7 RNG _ (fun d0 : DS => (d_t d0, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. first [auto | cbv beta; repeat split].
    - intros a d' s' RNG' ms' (E & -> & -> & ->). inversion E; subst. exact H.
  Qed.
  Lemma implMDA_retbind7 : forall {A B} RNG (a : A) (k : A -> MDA B) (d : DS) s Q ms,
    implMDA RNG (k a d) s Q ms -> implMDA RNG (bindD (retD a) k d) s Q ms.
  Proof.
    intros A B RNG a k d s Q ms H.
    eapply (implMDA_bindD7 RNG (retD a) k d s (fun r s' RNG' ms' => r = (a, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run7 RNG _ (fun d0 : DS => (a, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. first [auto | cbv beta; repeat split].
    - intros a' d' s' RNG' ms' (E & -> & -> & ->). inversion E; subst. exact H.
  Qed.

  Lemma presFA_trans7 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma rng_scd7 : forall F RNG, fpA F RNG -> rng RNG SA7_SC_DICT 8.
  Proof.
    intros F RNG (_ & _ & FI & _). pose proof scd_in_img7 as (L1 & L2).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FI| lia| lia].
  Qed.

  Lemma post7 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st7O F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> room7 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSAU librep hp AI F FB 17%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSAU F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SAU_DEPI) fcx None mx (seg_rom psegsAUS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSAU.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame7 k d dx MFx K).
  Qed.

  Theorem SAU_A07_core : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA)
         (lo mid : list byte) (sv : list word)
         (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    FB mod 64 = 0 ->
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    dinv d -> arm_roomA d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    gp = wz (ac_gp F) -> tp = wz RATP_A -> frm0 fc ->
    gz_roomSAU d ->
    exit_kitA m ->
    implMDA RNG
      (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                   zser_def zser_inf zser_gz zser_fd) 17%N d) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG RNG' /\ arm_postSAU librep hp AI F FB 17%N d m sv gp tp r s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
          FR (wz (SAU_ARM_ENTRY 17)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
           FB64 AOK ESP BK FPA MI LSV DF DK DI ROOM RSV -> -> FRM GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 17%N d) with (zstepS 17%N d).
    rewrite Z7S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_getdict.
    rewrite <- sa7_entry_arm.
    assert (CTX : ctx7 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj FB64 (conj LSV RSV))))).
    pose proof (fb_num7 FB BK) as (FBI & FB0 & FBH).
    pose proof img0_7 as IMG0.
    pose proof scd_in_img7 as (SCL & SCH).
    destruct MI as (c0 & MC0).
    assert (S0 : st7Oc F FB RNG d s m c0 sv)
      by exact (conj FPA (conj MC0 (conj (ex_intro _ lo (ex_intro _ mid DF)) DK))).
    assert (RM0 : room7 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
    pose proof XK as LOC0.
    apply implMDA_prefix7. unfold arm_regsSAU.
    eapply (sa7_s0 _ RNG FB (V_A F) m FR fc); [lia|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD7.
    { eapply (WD7 F FB RNG d s m sv); [exact CTX| exists c0; exact S0| exact RM0| exact LOC0| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wd_post7 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    pose proof S2 as (FP2 & _ & _ & _).
    apply implMDA_tget7. cbv beta.
    destruct (SCD7 F FB RNG2 d2 s2 m2 c2 sv CTX S2) as (sdict & SDR & SD2 & DOK).
    rewrite DOK.
    destruct (FOPEN7 F FB RNG2 d2 s2 m2 c2 sv CTX S2) as (sb0 & w0 & E2).
    destruct (FCELL7 F FB RNG2 d2 s2 m2 c2 sv sb0 w0 CTX E2) as (_ & MI2 & _ & SB2 & _ & RSB & RWC & SHI & SHH).
    apply implMDA_prefix7. unfold arm_regsSAU.
    eapply (sa7_s1a _ RNG2 (shadow_of FB) sb0 m2 FR2 fc2); [lia| lia| exact MI2| exact SB2| exact RSB|].
    intros m2a MUa WMa MIa Ca.
    destruct (FSH7 F FB RNG2 d2 s2 m2 c2 sv sb0 w0 m2a (Z_to_bv 8 4) CTX E2 MUa WMa MIa Ca) as (E2a & PR2a).
    destruct (FCELL7 F FB RNG2 d2 s2 m2a c2 sv (Z_to_bv 8 4) w0 CTX E2a) as (_ & _ & _ & _ & WC2a & _ & _ & _ & _).
    assert (SD2a : rw_cells psegsAUS m2a SA7_SC_DICT [C8 (wz sdict)]).
    { eapply rw_cells_transport; [exact SD2| exact MUa| exact WMa|]. apply disj1_7. csz7. left; lia. }
    eapply (sa7_s1b _ RNG2 FB pv sdict w0 m2a FR2 fc2);
      [lia| exact PVR| exact SDR| exact MIa| exact WC2a| exact RWC| exact SD2a| exact (rng_scd7 F RNG2 FP2)| |].
    - intros m3 PV0 C3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      destruct (FER7 F FB RNG2 d2 s2 m2a c2 sv (Z_to_bv 8 4) w0 m3 (wz 0) CTX E2a MU3 WM3 MI3 C3) as (E3 & PR3).
      destruct (FCELL7 F FB RNG2 d2 s2 m3 c2 sv (Z_to_bv 8 4) (wz 0) CTX E3) as (_ & _ & _ & SB3 & _ & _ & _ & _ & _).
      eapply (sa7_s6 _ RNG2 (shadow_of FB) (Z_to_bv 8 4) m3 FR2 fc2); [lia| lia| exact MI3| exact SB3| exact RSB|].
      intros m4 y10 MU4 WM4 MI4 C4.
      destruct (FSH7 F FB RNG2 d2 s2 m3 c2 sv (Z_to_bv 8 4) (wz 0) m4 (Z_to_bv 8 (-8)) CTX E3 MU4 WM4 MI4 C4) as (E4 & PR4).
      pose proof (FCLOSE7 F FB RNG2 d2 s2 m4 c2 sv (wz 0) CTX E4) as S4.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run7 RNG2 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post7 F FB RNG RNG2 d d2 s2 m m4 sv _ _ DSL_SKIP 21);
        [exact FK2| exists c2; exact S4| exact FRM2| unfold DSL_SKIP; lia| | exact RM2| lia].
      eapply presFA_trans7; [exact PR2|]. eapply presFA_trans7; [exact PR2a|].
      eapply presFA_trans7; [exact PR3| exact PR4].
    - intros m3 PNZ C3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct (FER7 F FB RNG2 d2 s2 m2a c2 sv (Z_to_bv 8 4) w0 m3 (wz 0) CTX E2a MU3 WM3 MI3 C3) as (E3 & PR3).
      assert (SD3 : rw_cells psegsAUS m3 SA7_SC_DICT [C8 (wz sdict)]).
      { eapply rw_cells_transport; [exact SD2a| exact MU3| exact WM3|]. apply disj1_7. csz7. left; lia. }
      assert (S3 : st7Ic F FB RNG2 d2 s2 m3 c2 sv 0 sdict) by exact (conj E3 (conj SDR SD3)).
      cbv beta iota zeta delta [negb].
      destruct (InflateApi2.inflateGetDictionary_m ds) as [rcv dd] eqn:EGD.
      cbv beta iota zeta.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
      { eapply (DGD7 F FB RNG2 d d2 s2 m3 c2 sv sdict slot hnv z ds pv); [exact CTX| exact S3| exact RM2| exact WRES| exact FRM2]. }
      intros ms4 PO4. unfold dgd_post7 in PO4. rewrite EGD in PO4. cbv beta iota zeta in PO4.
      destruct PO4 as (fc4 & m4 & RT4 & FRM4 & RCR & DLR & S4 & DB4 & PR4).
      destruct RT4 as (ra4 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR4 & ->).
      cbv beta.
      pose proof S4 as (c4 & E4 & _ & SD4).
      destruct (FCELL7 F FB RNG2 d2 s2 m4 c4 sv (Z_to_bv 8 4) (wz (zlength dd)) CTX E4) as (_ & MI4 & _ & _ & WC4 & _ & _ & _ & _).
      assert (DL0 : 0 <= zlength dd) by (first [unfold zlength; lia | lia]).
      apply implMDA_prefix7. unfold arm_regsSAU.
      eapply (sa7_s2 _ RNG2 FB (V_A F) rcv (zlength dd) m4 FR4 fc4); [lia| exact RCR| lia| exact MI4| exact WC4| exact RWC|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD7.
      { eapply (NOTE7 F FB RNG2 d d2 s2 m4 sv sdict dd rcv);
          [exact CTX| exact S4| exact DB4| exact RM2| exact RCR| exact DLR| exact FRM4]. }
      cbv beta. intros [] d5 s5' RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold nt_post7 in PO5.
      destruct PO5 as (FK5 & y5 & fc5 & m5 & RT5 & FRM5 & S5 & DB5 & PR5 & RM5).
      destruct RT5 as (ra5 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR5 & ->).
      pose proof S5 as (c5 & E5 & _ & SD5).
      destruct (FCELL7 F FB RNG5 d5 s5' m5 c5 sv (Z_to_bv 8 4) (wz (zlength dd)) CTX E5)
        as (FP5 & MI5 & _ & SB5 & WC5 & RSB5 & RWC5 & _ & _).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK5) as FK05.
      assert (PR05 : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m5).
      { eapply presFA_trans7; [exact PR2|]. eapply presFA_trans7; [exact PR2a|]. eapply presFA_trans7; [exact PR3|].
        eapply presFA_trans7; [exact PR4| exact PR5]. }
      apply implMDA_prefix7. unfold arm_regsSAU.
      eapply (sa7_s3 _ RNG5 FB (V_A F) rcv (zlength dd) sdict m5 FR5 fc5);
        [lia| exact RCR| lia| exact SDR| exact MI5| exact WC5| exact RWC5| exact SD5| exact (rng_scd7 F RNG5 FP5)| |].
      + intros NB.
        lazymatch goal with |- context [andb (rcv =? ?zok) (zlength dd <=? ?cap)] =>
          replace (andb (rcv =? zok) (zlength dd <=? cap)) with false;
          [| symmetry; destruct (Z.eqb_spec rcv zok) as [EQ|NE];
             [exfalso; apply NB; split; [rewrite EQ; reflexivity| exact DLR]| reflexivity]]
        end.
        cbv beta iota.
        eapply (sa7_s5 _ RNG5 rcv m5 FR5 fc5); [exact RCR|].
        eapply (sa7_s6 _ RNG5 (shadow_of FB) (Z_to_bv 8 4) m5 FR5 fc5); [lia| lia| exact MI5| exact SB5| exact RSB5|].
        intros m6 y10 MU6 WM6 MI6 C6.
        destruct (FSH7 F FB RNG5 d5 s5' m5 c5 sv (Z_to_bv 8 4) (wz (zlength dd)) m6 (Z_to_bv 8 (-8)) CTX E5 MU6 WM6 MI6 C6)
          as (E6 & PR6).
        pose proof (FCLOSE7 F FB RNG5 d5 s5' m6 c5 sv (wz (zlength dd)) CTX E6) as S6.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        apply implMDA_retbind7.
        apply (implMDA_run7 RNG5 _ (fun d0 : DS => (rc_okZ rcv, d0))); [intros s0; reflexivity|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by reflexivity.
        eapply (post7 F FB RNG RNG5 d d5 s5' m m6 sv _ _ (rc_okZ rcv) 22);
          [exact FK05| exists c5; exact S6| exact FRM5| apply rc_okZ_rng7| | exact RM5| lia].
        eapply presFA_trans7; [exact PR05| exact PR6].
      + intros R0 L0. subst rcv.
        lazymatch goal with |- context [andb (0 =? ?zok) (zlength dd <=? ?cap)] =>
          replace (andb (0 =? zok) (zlength dd <=? cap)) with true;
          [| symmetry; apply andb_true_iff; split; [reflexivity| apply Z.leb_le; change cap with 32768; lia]]
        end.
        cbv beta iota.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        eapply (implMDA_bindD7 RNG5 _ _ d5 s5'
                  (fun r s' RNG' ms' => kp_post7 F FB RNG d m sv sdict dd s8 s9 (wz SHB) (wz (V_A F)) (snd r) s' RNG' ms')).
        * eapply implMDA_bindD7.
          { eapply (REPORT7 F FB RNG5 d d5 s5' m5 sv sdict dd); [exact CTX| exact S5| exact DB5| exact RM5| exact DLR| exact FRM5]. }
          cbv beta. intros [] d6 s6' RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold rp_post7 in PO6.
          destruct PO6 as (FK6 & y6 & fc6 & m6 & RT6 & FRM6 & S6 & DB6 & PR6 & RM6).
          destruct RT6 as (ra6 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR6 & ->).
          pose proof S6 as (c6 & E6 & _ & SD6).
          destruct (FCELL7 F FB RNG6 d6 s6' m6 c6 sv (Z_to_bv 8 4) (wz (zlength dd)) CTX E6)
            as (FP6 & MI6 & GS6 & _ & WC6 & _ & RWC6 & _ & _).
          pose proof (presFA_trans7 _ _ _ _ _ PR05 PR6) as PR06.
          pose proof (XKKEEP7 (arm_ctxA F FB) (winArmSAU F FB) m m6 XK PR06 GS6) as LOC6.
          apply implMDA_prefix7. unfold arm_regsSAU.
          eapply (sa7_s4 _ RNG6 FB (V_A F) (zlength dd) sdict m6 FR6 fc6);
            [lia| lia| exact SDR| exact MI6| exact WC6| exact RWC6| exact SD6| exact (rng_scd7 F RNG6 FP6)|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
          { eapply (KEEP7 F FB RNG6 d d6 s6' m6 sv sdict dd);
              [exact CTX| exact S6| exact DB6| exact RM6| exact DLR| exact LOC6| exact FRM6]. }
          intros [u7 d7] s7' RNG7 ms7 PO7. cbn [fst snd] in PO7 |- *. unfold kp_post7 in PO7 |- *.
          destruct PO7 as (FK7 & y7 & fc7 & m7 & RT7 & FRM7 & S7 & PR7 & RM7).
          split.
          { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK05
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK6 FK7)). }
          exists y7, fc7, m7. split; [exact RT7|]. split; [exact FRM7|]. split; [exact S7|].
          split; [exact (presFA_trans7 _ _ _ _ _ PR06 PR7)| exact RM7].
        * cbv beta. intros [] d8 s8' RNG8 ms8 PO8. cbn [fst snd] in PO8. unfold kp_post7 in PO8.
          destruct PO8 as (FK8 & y8 & fc8 & m8 & RT8 & FRM8 & S8 & PR8 & RM8).
          destruct RT8 as (ra8 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR8 & ->).
          pose proof S8 as (c8 & E8).
          destruct (FCELL7 F FB RNG8 d8 s8' m8 c8 sv (Z_to_bv 8 4) (wz (zlength dd)) CTX E8)
            as (_ & MI8 & _ & SB8 & _ & RSB8 & _ & _ & _).
          apply implMDA_prefix7. unfold arm_regsSAU.
          eapply (sa7_s5 _ RNG8 0 m8 FR8 fc8); [lia|].
          eapply (sa7_s6 _ RNG8 (shadow_of FB) (Z_to_bv 8 4) m8 FR8 fc8); [lia| lia| exact MI8| exact SB8| exact RSB8|].
          intros m9 y10 MU9 WM9 MI9 C9.
          destruct (FSH7 F FB RNG8 d8 s8' m8 c8 sv (Z_to_bv 8 4) (wz (zlength dd)) m9 (Z_to_bv 8 (-8)) CTX E8 MU9 WM9 MI9 C9)
            as (E9 & PR9).
          pose proof (FCLOSE7 F FB RNG8 d8 s8' m9 c8 sv (wz (zlength dd)) CTX E9) as S9.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          apply (implMDA_run7 RNG8 _ (fun d0 : DS => (rc_okZ 0, d0))); [intros s0; reflexivity|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          replace (if 0 =? 0 then 0 else 1) with (rc_okZ 0) by reflexivity.
          eapply (post7 F FB RNG RNG8 d d8 s8' m m9 sv _ _ (rc_okZ 0) 38);
            [exact FK8| exists c8; exact S9| exact FRM8| apply rc_okZ_rng7| | exact RM8| lia].
          eapply presFA_trans7; [exact PR8| exact PR9].
  Qed.
End Arm7SA.
