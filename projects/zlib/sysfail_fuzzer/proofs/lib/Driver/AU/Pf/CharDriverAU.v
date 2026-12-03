(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk ZHooksS GzPut_m DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU DispatchSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CharDriverWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation gz_errS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_errS.
#[local] Abbreviation gz_of := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_of.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
#[local] Abbreviation dblk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgP" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Lemma mf_arm_frame46 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

Section Arm46SA.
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

  Variable PS46 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
  Variable E46 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.

  Variables kP kN : Z.

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

  Definition mHG46 : MDA _ := DslPrimD.dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz K_GZ.
  Definition mU16_46 : MDA Z := DslPrimD.dsl_u16.
  Definition mPC46 (g : gzst) (cv : Z) : MDA (Z * gzst) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS dmA dfA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPut_m.gzputc_m hk g
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.GZ_ADDR_ANY cv).
  Definition mHS46 (slot : N) (g' : gzst) (hn : Z) : MDA unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_hstore slot K_GZ (ZO_gz g') hn.
  Definition mNT46 (cv r en : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "gz_putc c="%string ++ sdecZ cv ++ DslBytes.s " rc="%string ++ sdecZ r
       ++ DslBytes.s " err="%string ++ sdecZ en ++ [10]).
  Local Open Scope dmd_scope.
  Definition tailM46 (slot : N) (hn : Z) (g : gzst) (cv : Z) : MDA Z :=
    res <- mPC46 g cv ;;
    let '(r, g') := res in
    mHS46 slot g' hn ;;;
    mNT46 cv r (gz_errS g') ;;;
    ret (if r <? 0 then DSL_LIBERR else DSL_OK).
  Local Close Scope dmd_scope.

  Definition ctx46 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SAU_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
    /\ FB mod 64 = 0
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st46c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m
    /\ mem_inv psegsAUS m /\ glob_shzSAU m.
  Definition st46 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st46c F FB RNG d s m c sv.

  Definition cap46 (d : DS) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX.

  Definition room46 (d0 : DS) (k : Z) (d : DS) : Prop :=
    arm_roomA d0 /\ gz_roomSAU d0 /\ mfSA k d0 d /\ dinv d /\ cap46 d0 /\ d_nbits d0 = 0.

  Definition ret46 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAUS).

  Definition src46 (d : DS) (c : vmc) (slot : N) e (g : gzst) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= h_n e < 2^64
    /\ h_kind e = K_GZ /\ h_p e = Some (ZO_gz g)
    /\ nthN slot (d_h d) h_empty = e /\ nthN slot (pws c) 0 = pv /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d-1) g.

  Definition hg_post46 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 : word)
      (w : option (N * _)) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret46 F FB (wz 2) SA46_RET_HGET (wz pv) s6 s7 s8 s9 s10 (wz (V_A F)) fc' m' ms'
         /\ frm0 fc' /\ st46c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room46 d0 0 d'
         /\ 0 <= pv < 2^64
         /\ match w with
            | None => pv = 0
            | Some (slot, e) => exists g : gzst, src46 d' c' slot e g pv
            end.
  Definition u16_post46 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (m : mem) (c : vmc) (sv : list word)
      (pvw s6 s8 s9 s10 : word)
      (mg : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret46 F FB (wz 2) SA46_RET_U16 (wz mg) s6 pvw s8 s9 s10 (wz (V_A F)) fc' m' ms'
         /\ frm0 fc' /\ st46c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room46 d0 0 d'
         /\ 0 <= mg < 65536 /\ d_h d' = d_h d /\ pws c' = pws c.
  Definition pc_post46 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (slot : N) (hn pv cv : Z) (s8 s9 s10 : word)
      (r : Z) (g' : gzst) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem),
         ret46 F FB (wz (FB + 160)) SA46_RET_GZPC (wz r) (wz cv) (wz pv) s8 s9 s10 (wz (V_A F)) fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= r < 2^31
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room46 d0 kP d'
         /\ PS46 F FB RNG' d' s' m' sv slot hn g' pv.
  Definition gzerr_post46 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (g' : gzst) (pv : Z) (s6 s8 s9 s10 : word) (ms' : machine_state) : Prop :=
    exists (a0 : word) (fc' : bv 32) (m' : mem) (sb' : bv 8),
      ret46 F FB (wz (FB + 160)) SA46_RET_ERR a0 s6 (wz pv) s8 s9 s10 (wz (V_A F)) fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= gz_errS g' < 2^31
      /\ mem_inv psegsAUS m'
      /\ rw_cells psegsAUS m' (FB + 160) [C4 (wz (gz_errS g'))]
      /\ rw_cells psegsAUS m' (shadow_of FB + 20) [C1 sb']
      /\ rng RNG (FB + 160) 4 /\ rng RNG (shadow_of FB + 20) 1
      /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
      /\ forall m4 : mem, munch [(shadow_of FB + 20, shadow_of FB + 21)] m' m4 -> wmono psegsAUS m' m4 ->
           mem_inv psegsAUS m4 -> rw_cells psegsAUS m4 (shadow_of FB + 20) [C1 (Z_to_bv 8 (-8))] ->
           st46 F FB RNG d s m4 sv
           /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m' m4.
  Definition nt_post46 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (pv cv r : Z) (s9 s10 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret46 F FB (wz (FB + 160)) SA46_RET_NOTE a0 (wz cv) (wz pv) (wz r) s9 s10 (wz (V_A F)) fc' m' ms'
         /\ frm0 fc' /\ st46 F FB RNG' d' s' m' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room46 d0 (kP + kN) d'.

  Definition Z46S_stmt : Prop :=
    zstepS 46%N
    = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.op_gz_putc PStateA aptrA dmA dfA psa_so set_so_psa.
  Definition KROOM46_stmt : Prop := 0 <= kP /\ 0 <= kN /\ kP + kN <= 64.

  Definition FB46_stmt : Prop := forall (F : actxA) (FB : Z) (sv : list word), ctx46 F FB sv ->
    0 <= FB < 2^47 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 32 <= 2^64.

  Definition HG46_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx46 F FB sv -> st46 F FB RNG d s m sv -> room46 d0 0 d -> gz_roomSAU d -> frm0 fc ->
    implMDA RNG (mHG46 d) s
      (fun r s' RNG' ms' => hg_post46 F FB RNG d0 m sv s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA46_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 5) (wz 0)
             a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)).

  Definition U16_46_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (c : vmc) (sv : list word)
      (pvw t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx46 F FB sv -> st46c F FB RNG d s m c sv -> room46 d0 0 d -> frm0 fc ->
    implMDA RNG (mU16_46 d) s
      (fun r s' RNG' ms' => u16_post46 F FB RNG d0 d m c sv pvw s6 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA46_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             s6 pvw s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_u16) fc None m (seg_rom psegsAUS)).

  Definition GZPUTC46_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (c : vmc) (sv : list word) (slot : N) e (g : gzst) (pv cv : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx46 F FB sv -> st46c F FB RNG d s m c sv -> room46 d0 0 d -> src46 d c slot e g pv ->
    0 <= cv < 65536 ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mPC46 g cv d) s
      (fun r s' RNG' ms' => pc_post46 F FB RNG d0 m sv slot (h_n e) pv cv s8 s9 s10 (fst (fst r)) (snd (fst r)) (snd r)
                              s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 160)) (wz SA46_RET_GZPC) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz cv) a2
             a3 a4 a5 a6 a7 (wz cv) (wz pv) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_gzputc) fc None m (seg_rom psegsAUS)).

  Definition RF46_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (slot : N) (hn : Z) (g' : gzst) (pv : Z),
    ctx46 F FB sv -> PS46 F FB RNG d s m sv slot hn g' pv -> room46 d0 kP d ->
    exists d2 : DS,
      (forall s0 : PStateA, mHS46 slot g' hn d s0 = mret (tt, d2) s0)
      /\ room46 d0 kP d2
      /\ mem_inv psegsAUS m
      /\ rng RNG (shadow_of FB + 20) 1 /\ rng RNG (FB + 160) 4
      /\ exists sb : bv 8,
           rw_cells psegsAUS m (shadow_of FB + 20) [C1 sb]
           /\ forall m1 : mem, munch [(shadow_of FB + 20, shadow_of FB + 21)] m m1 -> wmono psegsAUS m m1 ->
                mem_inv psegsAUS m1 -> rw_cells psegsAUS m1 (shadow_of FB + 20) [C1 (Z_to_bv 8 4)] ->
                exists w : word,
                  rw_cells psegsAUS m1 (FB + 160) [C4 w]
                  /\ forall m2 : mem, munch [(FB + 160, FB + 164)] m1 m2 -> wmono psegsAUS m1 m2 -> mem_inv psegsAUS m2 ->
                       rw_cells psegsAUS m2 (FB + 160) [C4 (wz 0)] ->
                       E46 F FB RNG d2 s m2 sv slot hn g' pv
                       /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m2.

  Definition GZERR46_stmt : Prop := forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS)
      (s : PStateA) (m : mem) (sv : list word) (slot : N) (hn : Z) (g' : gzst) (pv : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx46 F FB sv -> E46 F FB RNG d s m sv slot hn g' pv -> room46 d0 kP d -> frm0 fc ->
    (forall ms' : machine_state, gzerr_post46 F FB RNG d s m sv g' pv s6 s8 s9 s10 ms' -> evtFA psegsAUS RNG Q ms') ->
    evtFA psegsAUS RNG Q
      (MS (arm_regsSAU F FB (wz (FB + 160)) (wz SA46_RET_ERR) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 160))
             a2 a3 a4 a5 a6 a7 s6 (wz pv) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_gzerror) fc None m (seg_rom psegsAUS)).

  Definition NOTE46_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (pv cv r en : Z)
      (t0 t1 t2 a5 a6 a7 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx46 F FB sv -> st46 F FB RNG d s m sv -> room46 d0 kP d ->
    0 <= cv < 65536 -> -2^31 <= r < 2^31 -> -2^31 <= en < 2^31 -> frm0 fc ->
    implMDA RNG (mNT46 cv r en d) s
      (fun r' s' RNG' ms' => nt_post46 F FB RNG d0 m sv pv cv r s9 s10 (snd r') s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 160)) (wz SA46_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F))
             (wz SA46_NFMT) (wz cv) (wz r) (wz en) a5 a6 a7 (wz cv) (wz pv) (wz r) s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).

  Hypothesis FALIGN : forall F FB RNG d s m c, MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> FB mod 64 = 0.
  Hypothesis Z46S : Z46S_stmt.
  Hypothesis KROOM46 : KROOM46_stmt.
  Hypothesis FB46 : FB46_stmt.
  Hypothesis HG46 : HG46_stmt.
  Hypothesis U16_46 : U16_46_stmt.
  Hypothesis GZPUTC46 : GZPUTC46_stmt.
  Hypothesis RF46 : RF46_stmt.
  Hypothesis GZERR46 : GZERR46_stmt.
  Hypothesis NOTE46 : NOTE46_stmt.
  Hypothesis XKKEEP46 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DispatchSAU.EXIT_KIT_KEEP_lawA AI exit_kitA.

  Lemma implMDA_bindD46 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run46 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAUS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix46 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
  Lemma implMDA_ext46 : forall {A} RNG (c c' : Monad.M PStateA A) s Q ms,
    (forall s0, c s0 = c' s0) -> implMDA RNG c' s Q ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c c' s Q ms E H. unfold implMDA in *. rewrite E. exact H.
  Qed.

  Lemma implMDA_run_bind46 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) (r : A * DS) s Q ms,
    (forall s0, ma d s0 = mret r s0) ->
    implMDA RNG (f (fst r) (snd r)) s Q ms -> implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d r s Q ms RUN H.
    eapply (implMDA_bindD46 RNG ma f d s (fun r' s' RNG' ms' => r' = r /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run46 RNG ma (fun _ : DS => r) d s); [exact RUN|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. repeat split.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. exact H.
  Qed.

  Lemma step46_eq : forall (d : DS) (s0 : PStateA),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX ->
    dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                zkill_gz zser_def zser_inf zser_gz zser_fd) 46%N d s0
    = zstepS 46%N d s0.
  Proof.
    intros d s0 Cap.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA.
    cbn [dtD_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    first [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS | dbgP "STEP46EQ_A"; fail 1 ].
    change ((46 =? 27)%N) with false. change ((28 <=? 46)%N) with true.
    cbv beta iota zeta delta [bindD DslPrimD.tget pureD Monad.mret Monad.mbind ITree.ebind ITree.bind fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) Cap); reflexivity | dbgP "STEP46EQ_B"; fail 1 ].
  Qed.

  Lemma presFA_trans46 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma memory_facts : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAUS m /\ glob_shzSAU m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                          & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST).
    exact (conj MI GLOB).
  Qed.

  Lemma st46c_glob : forall F FB RNG d s m c sv, st46c F FB RNG d s m c sv -> glob_shzSAU m.
  Proof. intros F FB RNG d s m c sv (_ & _ & _ & _ & _ & X). exact X. Qed.

  Lemma post46 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st46 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> room46 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSAU librep hp AI F FB 46%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSAU F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SAU_DEPI) fcx None mx (seg_rom psegsAUS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx & _ & _) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSAU.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame46 k d dx MFx K).
  Qed.

  Lemma tail46 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d : DS) (s : PStateA) (m0 m : mem) (c : vmc)
      (sv : list word) (slot : N) e (g : gzst) (pv cv : Z)
      (r5 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx46 F FB sv -> exit_kitA m0 -> fpk (ac_L F) RNG0 RNG ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
    st46c F FB RNG d s m c sv -> room46 d0 0 d -> frm0 fc ->
    src46 d c slot e g pv -> 0 <= cv < 65536 ->
    evtFA psegsAUS RNG
      (fun ms' => implMDA RNG (tailM46 slot (h_n e) g cv d) s
         (fun r s' RNG' ms'' => fpk (ac_L F) RNG0 RNG'
                                /\ arm_postSAU librep hp AI F FB 46%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms'') ms')
      (MS (arm_regsSAU F FB r5 ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz cv) a1 a2 a3 a4 a5 a6 a7
             s6 (wz pv) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz SA46_CALL) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fc. intros CTX XK FK0 PR0 S RM FRM SRC CVR.
    pose proof (FB46 F FB sv CTX) as (FBR & FB8 & SF0 & SF1).
    pose proof KROOM46 as (KP0 & KN0 & KPN).

    unfold arm_regsSAU.
    first [ eapply (sa46_s3 _ RNG FB m FR fc) | dbgP "T46_S3"; fail 1 ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    unfold tailM46.
    eapply implMDA_bindD46.
    { first [ eapply (GZPUTC46 F FB RNG d0 d s m c sv slot e g pv cv);
                [exact CTX| exact S| exact RM| exact SRC| exact CVR| apply (XKKEEP46 (arm_ctxA F FB) (winArmSAU F FB) m0 m XK PR0 (st46c_glob _ _ _ _ _ _ _ _ S))| exact FRM]
            | dbgP "T46_GZPUTC"; fail 1 ]. }
    cbv beta. intros [r g'] d6 s6' RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold pc_post46 in PO6.
    destruct PO6 as (FK6 & fc6 & m6 & RT6 & FRM6 & RR & PR6 & RM6 & PS6).
    destruct RT6 as (ra6 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR6 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK6) as FK06.
    pose proof (presFA_trans46 _ _ _ _ _ PR0 PR6) as PR06.
    cbv beta iota zeta.

    destruct (RF46 F FB RNG6 d0 d6 s6' m6 sv slot (h_n e) g' pv CTX PS6 RM6)
      as (d7 & RUN7 & RM7 & MI6 & RSB & RE & sb & CSB & KE1).
    first [ eapply (implMDA_run_bind46 RNG6 _ _ d6 (tt, d7)); [exact RUN7|] | dbgP "T46_RF"; fail 1 ].
    cbv beta. cbn [fst snd].

    apply implMDA_prefix46. unfold arm_regsSAU.
    first [ eapply (sa46_err1 _ RNG6 (shadow_of FB) sb m6 FR6 fc6); [exact SF0| exact SF1| exact MI6| exact CSB| exact RSB|]
          | dbgP "T46_ERR1"; fail 1 ].
    intros m7 MU7 WM7 MI7 CS7.
    destruct (KE1 m7 MU7 WM7 MI7 CS7) as (w7 & CE7 & KE2).

    first [ eapply (sa46_err2 _ RNG6 FB w7 m7 FR6 fc6); [lia| lia| exact FB8| exact MI7| exact CE7| exact RE|]
          | dbgP "T46_ERR2"; fail 1 ].
    intros m8 MU8 WM8 MI8 CE8.
    destruct (KE2 m8 MU8 WM8 MI8 CE8) as (E8 & PR68).
    first [ eapply (GZERR46 _ F FB RNG6 d0 d7 s6' m8 sv slot (h_n e) g' pv); [exact CTX| exact E8| exact RM7| exact FRM6|]
          | dbgP "T46_GZERR"; fail 1 ].
    intros ms9 PO9. unfold gzerr_post46 in PO9.
    destruct PO9 as (y9 & fc9 & m9 & sb9 & RT9 & FRM9 & ENR & MI9 & CE9 & CS9 & RE9 & RS9 & PR89 & KN9).
    destruct RT9 as (ra9 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR9 & ->).

    unfold arm_regsSAU.
    first [ eapply (sa46_note _ RNG6 (V_A F) FB (shadow_of FB) (gz_errS g') sb9 m9 FR9 fc9);
              [exact ENR| lia| lia| exact FB8| exact SF0| exact SF1| exact MI9| exact CE9| exact CS9| exact RE9| exact RS9|]
          | dbgP "T46_NOTEW"; fail 1 ].
    intros m10 MU10 WM10 MI10 CS10.
    destruct (KN9 m10 MU10 WM10 MI10 CS10) as (S10 & PR910).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    pose proof (presFA_trans46 _ _ _ _ _ (presFA_trans46 _ _ _ _ _ (presFA_trans46 _ _ _ _ _ PR06 PR68) PR89) PR910) as PR010.
    eapply implMDA_bindD46.
    { first [ eapply (NOTE46 F FB RNG6 d0 d7 s6' m10 sv pv cv r (gz_errS g'));
                [exact CTX| exact S10| exact RM7| exact CVR| exact RR| exact ENR| exact FRM9]
            | dbgP "T46_NOTE"; fail 1 ]. }
    cbv beta. intros [] d11 s11' RNG11 ms11 PO11. cbn [fst snd] in PO11. unfold nt_post46 in PO11.
    destruct PO11 as (FK11 & y11 & fc11 & m11 & RT11 & FRM11 & S11 & PR11 & RM11).
    destruct RT11 as (ra11 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR11 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK11) as FK011.
    pose proof (presFA_trans46 _ _ _ _ _ PR010 PR11) as PR011.

    first [ apply (implMDA_run46 RNG11 _ (fun d1 : DS => (if r <? 0 then DSL_LIBERR else DSL_OK, d1))); [intros s0; reflexivity|]
          | dbgP "T46_RET"; fail 1 ].
    unfold arm_regsSAU.
    first [ eapply (sa46_s9 _ RNG11 r m11 FR11 fc11); [exact RR|] | dbgP "T46_S9"; fail 1 ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    first [ eapply (post46 F FB RNG0 RNG11 d0 d11 s11' m0 m11 sv _ _ (if r <? 0 then DSL_LIBERR else DSL_OK) (kP + kN));
              [exact FK011| exact S11| exact FRM11| destruct (r <? 0); unfold DSL_LIBERR, DSL_OK; lia| exact PR011| exact RM11| lia]
          | dbgP "T46_POST"; fail 1 ].
  Qed.

  Theorem sa46_core :
    arm_stmtSAUx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 46%N.
  Proof using All.
    unfold arm_stmtSAUx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM CAP GZR XK.
    assert (C28 : (28 <= 46)%N) by lia.
    pose proof (CAP C28) as CAP46. pose proof CAP46 as CAPF.
    eapply (implMDA_ext46 RNG _ (zstepS 46%N d)); [intros s0; exact (step46_eq d s0 CAPF)|].
    pose proof Z46S as Z46E. unfold Z46S_stmt in Z46E.
    first [ rewrite Z46E | dbgP "C46_Z46"; fail 1 ]. clear Z46E.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.op_gz_putc.
    rewrite <- sa46_entry_arm.
    assert (FB64: FB mod 64 = 0) by (destruct MI as [cc mm]; exact (FALIGN _ _ _ _ _ _ _ mm)).
    assert (CTX : ctx46 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj FB64 (conj LSV RSV))))).
    destruct MI as (c0 & MC0).

    pose proof (memory_facts _ _ _ _ _ _ MC0) as (MEMI & GLOB).
    assert (S0 : st46 F FB RNG d s m sv).
    { exists c0. exact (conj FPA (conj MC0 (conj (ex_intro _ lo (ex_intro _ mid DF)) (conj DK (conj MEMI GLOB))))). }
    assert (RM0 : room46 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE)
                                       (conj DI (conj CAP46 NB0))))). }

    apply implMDA_prefix46. unfold arm_regsSAU.
    first [ eapply (sa46_s0 _ RNG m FR fc) | dbgP "C46_S0"; fail 1 ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD46.
    { first [ eapply (HG46 F FB RNG d d s m sv); [exact CTX| exact S0| exact RM0| exact GZR| exact FRM] | dbgP "C46_HG"; fail 1 ]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold hg_post46 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & PVR & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).

    apply implMDA_prefix46. unfold arm_regsSAU.
    first [ eapply (sa46_s1 _ RNG2 m2 FR2 fc2) | dbgP "C46_S1"; fail 1 ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD46.
    { first [ eapply (U16_46 F FB RNG2 d d2 s2 m2 c2 sv (wz pv)); [exact CTX| exact S2| exact RM2| exact FRM2]
            | dbgP "C46_U16"; fail 1 ]. }
    cbv beta. intros mg d5 s5 RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold u16_post46 in PO5.
    destruct PO5 as (FK5 & fc5 & m5 & c5 & RT5 & FRM5 & S5 & PR5 & RM5 & MGR & DH5 & PW5).
    destruct RT5 as (ra5 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR5 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK5) as FK05.
    pose proof (presFA_trans46 _ _ _ _ _ PR2 PR5) as PR05.

    apply implMDA_prefix46. unfold arm_regsSAU.
    first [ eapply (sa46_s2 _ RNG5 pv m5 FR5 fc5); [exact PVR| |] | dbgP "C46_S2"; fail 1 ].
    - 
      intros PV0. destruct w as [[slot e]|]; [destruct WRES as (g & (X & _)); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_of]. cbv beta iota zeta.
      first [ apply (implMDA_run46 RNG5 _ (fun d1 : DS => (DSL_SKIP, d1))); [intros s0; reflexivity|]
            | dbgP "C46_SKIPRUN"; fail 1 ].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      first [ eapply (post46 F FB RNG RNG5 d d5 s5 m m5 sv _ _ DSL_SKIP 0);
                [exact FK05| exists c5; exact S5| exact FRM5| unfold DSL_SKIP; lia| exact PR05| exact RM5| lia]
            | dbgP "C46_SKIPPOST"; fail 1 ].
    - 
      intros PNZ. destruct w as [[slot e]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (g & SRC).
      pose proof SRC as (PVP & SL16 & HNR & HK & HPE & NTH & PWS & GB).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_of]. rewrite HPE. cbv beta iota zeta.
      assert (SRC5 : src46 d5 c5 slot e g pv).
      { repeat (split; [assumption|]). split.
        - first [ rewrite DH5; exact NTH | dbgP "SRC5DH"; fail 1 ].
        - split;[now rewrite PW5|]. pose proof RM2 as (_ & _ & MS2 & _). pose proof RM5 as (_ & _ & MS5 & _). now rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_stepsA _ _ _ MS5), <-(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_stepsA _ _ _ MS2). }
      first [ eapply (tail46 F FB RNG RNG5 d d5 s5 m m5 c5 sv slot e g pv mg);
                [exact CTX| exact XK| exact FK05| exact PR05| exact S5| exact RM5| exact FRM5| exact SRC5| exact MGR]
            | dbgP "C46_TAIL"; fail 1 ].
  Qed.
End Arm46SA.
