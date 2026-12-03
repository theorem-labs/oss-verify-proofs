(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk ZHooksS GzPut_m DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LawsGlueA GzEntA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A45_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.   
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
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation choiceDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation gz_err := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_err.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgP" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Lemma mf_arm_frame45 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

Lemma choice_val45 : forall b (n : N), 0 <= b -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n B. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

Lemma res45_model : forall (r : Z) (ov : bool) (size ni : Z),
  res45 r (if ov then 1 else 0) (if size =? 0 then 1 else 0) ni
  = (if (r =? 0) && (ov || (negb (size =? 0) && negb (ni =? 0))) then DSL_LIBERR else DSL_OK).
Proof.
  intros r ov size ni. unfold res45, DSL_LIBERR, DSL_OK.
  destruct ov; destruct (size =? 0); destruct (r =? 0); destruct (ni =? 0); reflexivity.
Qed.

Section Arm45SA.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.

  Variable IO45 : actxA -> footprint -> mem -> list Z -> Prop.

  Variable PS45 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> word -> list Z -> N -> Z -> gzst -> Z -> Prop.
  Variable E45 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> word -> list Z -> N -> Z -> gzst -> Z -> Prop.

  Variables kW kN : Z.

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

  Definition mHG45 : MDA _ := DslPrimD.dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz K_GZ.
  Definition mSTG45 : MDA (list Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.SC_IO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW.
  Definition mFLG45 : MDA bool := DslPrimD.dsl_flag.
  Definition mFW45 (g : gzst) (bs : list Z) (size ni : Z) (ov : bool) : MDA (Z * gzst) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS dmA dfA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPut_m.gzfwrite_m hk g AddrAS.d_sc_io bs
                   (if ov then 4294967297 else size) (if ov then 4294967296 else ni)).
  Definition mHS45 (slot : N) (g' : gzst) (hn : Z) : MDA unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_hstore slot K_GZ (ZO_gz g') hn.
  Definition mNT45 (size ni : Z) (ov : bool) (r en : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "gz_fwrite size="%string ++ udecZ size ++ DslBytes.s " n="%string ++ udecZ ni
       ++ DslBytes.s " ov="%string ++ sdecZ (if ov then 1 else 0) ++ DslBytes.s " rc="%string ++ udecZ r
       ++ DslBytes.s " err="%string ++ sdecZ en ++ [10]).
  Local Open Scope dmd_scope.

  Definition tailM45 (w : option (N * handle zobj)) (bs : list Z) (size ni : Z) (ov : bool) : MDA Z :=
    match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_of w with
    | None => ret DSL_SKIP
    | Some (slot, hn, g) =>
        res <- mFW45 g bs size ni ov ;;
        let '(r, g') := res in
        mHS45 slot g' hn ;;;
        mNT45 size ni ov r (gz_err g') ;;;
        ret (if (r =? 0) && (ov || (negb (size =? 0) && negb (ni =? 0))) then DSL_LIBERR else DSL_OK)
    end.
  Local Close Scope dmd_scope.

  Hypothesis FALIGN : forall F FB RNG d s m c, MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> FB mod 64 = 0.
  Definition ctx45 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.

  Definition frame45 (F : actxA) (FB : Z) (sv : list word) (zw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ rw_cells psegsAS m (ac_s1 F + 80) [C8 zw].
  Definition st45c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (zw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame45 F FB sv zw m /\ dfkA FB m
    /\ mem_inv psegsAS m /\ glob_shzSA m.
  Definition st45 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (zw : word) : Prop :=
    exists c : vmc, st45c F FB RNG d s m c sv zw.

  Definition cap45 (d : DS) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).

  Definition room45 (d0 : DS) (k : Z) (d : DS) : Prop :=
    arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d /\ cap45 d0.

  Definition ret45 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).

  Definition ent45 (d : DS) (c : vmc) (slot : N) (e : handle zobj) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N /\ h_kind e = K_GZ /\ h_p e <> None
    /\ nthN slot (d_h d) h_empty = e /\ nthN slot (pws c) 0 = pv.
  Definition hres45 (d : DS) (c : vmc) (w : option (N * handle zobj)) (pv : Z) : Prop :=
    match w with
    | None => pv = 0
    | Some (slot, e) => ent45 d c slot e pv
    end.

  Definition src45 (d : DS) (c : vmc) (slot : N) (e : handle zobj) (g : gzst) (pv : Z) : Prop :=
    ent45 d c slot e pv /\ h_p e = Some (ZO_gz g) /\ 0 <= h_n e < 2^64.

  Definition rd_ok45 (F : actxA) (RNG : footprint) (m : mem) (c : vmc) (P : list byte) : Prop :=
    VAT psegsAS m (V_A F) c /\ u8ro psegsAS m (mv_prog c) P /\ mem_inv psegsAS m /\ u8_pre (V_A F) c P
    /\ 0 < mv_prog_len c
    /\ shz0 psegsAS m (V_A F) VSIZE /\ shz psegsAS m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c)
    /\ rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
    /\ rng RNG (mv_prog c) (mv_prog_len c)
    /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).

  Definition hg_post45 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (zw : word)
      (s6 s7 s8 s9 s10 : word)
      (w : option (N * handle zobj)) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret45 F FB (wz 2) SA45_RET_HGET (wz pv) s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ st45c F FB RNG' d' s' m' c' sv zw
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room45 d0 0 d'
         /\ d_h d'=d_h d0 /\ 0 <= pv < 2^64
         /\ hres45 d' c' w pv.
  Definition stg_post45 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (m : mem) (c : vmc) (sv : list word) (zw : word)
      (s6 s7 s8 s9 s10 : word)
      (bs : list Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret45 F FB (wz 2) SA45_RET_STAGE (wz (Z.of_nat (length bs))) s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ st45c F FB RNG' d' s' m' c' sv zw /\ IO45 F RNG' m' bs
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room45 d0 0 d'
         /\ Z.of_nat (length bs) <= 32768 /\ d_h d' = d_h d /\ pws c' = pws c.
  Definition flg_post45 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (m : mem) (c : vmc) (sv : list word) (zw : word)
      (bs : list Z) (RET : Z) (s6 s7 s8 s9 s10 : word)
      (ov : bool) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret45 F FB (wz 2) RET (wz (if ov then 1 else 0)) s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ st45c F FB RNG' d' s' m' c' sv zw /\ IO45 F RNG' m' bs
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room45 d0 0 d'
         /\ d_h d' = d_h d /\ pws c' = pws c.
  Definition fw_post45 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (zw : word)
      (bs : list Z) (slot : N) (hn pv : Z) (s6 s8 s9 s10 : word)
      (r : Z) (g' : gzst) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem),
         ret45 F FB (wz (FB + 176)) SA45_RET_GZFW (wz r) s6 (wz pv) s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ 0 <= r < 2^64
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room45 d0 kW d'
         /\ PS45 F FB RNG' d' s' m' sv zw bs slot hn g' pv.
  Definition gzerr_post45 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (zw : word) (g' : gzst) (pv : Z) (s6 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (a0 : word) (fc' : bv 32) (m' : mem) (sb' : bv 8),
      ret45 F FB (wz (FB + 176)) SA45_RET_GZERR a0 s6 (wz pv) s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= gz_err g' < 2^31
      /\ mem_inv psegsAS m'
      /\ rw_cells psegsAS m' (FB + 176) [C4 (wz (gz_err g'))]
      /\ rw_cells psegsAS m' (shadow_of FB + 22) [C1 sb']
      /\ rng RNG (FB + 176) 4 /\ rng RNG (shadow_of FB + 22) 1
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ forall m4 : mem, munch [(shadow_of FB + 22, shadow_of FB + 23)] m' m4 -> wmono psegsAS m' m4 ->
           mem_inv psegsAS m4 -> rw_cells psegsAS m4 (shadow_of FB + 22) [C1 (Z_to_bv 8 (-8))] ->
           st45 F FB RNG d s m4 sv zw
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m' m4.
  Definition nt_post45 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (zw : word)
      (s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret45 F FB (wz (FB + 176)) SA45_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st45 F FB RNG' d' s' m' sv zw
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room45 d0 (kW + kN) d'.

  Hypothesis Z45S : zstepS 45%N
    = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.op_gz_fwrite PStateA aptrA dmA dfA psa_so set_so_psa
        (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD PStateA aptrA) AddrAS.d_sc_io.
  Hypothesis KROOM45 : 0 <= kW /\ 0 <= kN /\ kW + kN <= 64.

  Hypothesis OUT45 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx45 F FB sv -> FB mod 64 = 0 -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m ->
    dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word, st45 F FB RNG d s m sv w0.

  Hypothesis ZF45 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc)
      (sv : list word) (zw zw' : word) (bs : list Z),
    ctx45 F FB sv -> st45c F FB RNG d s m c sv zw -> IO45 F RNG m bs ->
    munch [(ac_s1 F + 80, ac_s1 F + 88)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    rw_cells psegsAS m1 (ac_s1 F + 80) [C8 zw'] ->
    st45c F FB RNG d s m1 c sv zw' /\ IO45 F RNG m1 bs /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

  Hypothesis FB45 : forall (F : actxA) (FB : Z) (sv : list word), ctx45 F FB sv -> FB mod 64 = 0 ->
    0 <= FB < 2^47 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 32 <= 2^64.

  Hypothesis LR_KINDS45 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LawsGlueA.LR_KINDS_lawA librep hp.

  Definition HG45_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (zw : word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx45 F FB sv -> st45 F FB RNG d s m sv zw -> room45 d0 0 d -> d_h d = d_h d0 -> frm0 fc ->
    implMDA RNG (mHG45 d) s
      (fun r s' RNG' ms' => hg_post45 F FB RNG d0 m sv zw s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA45_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 5) (wz 0)
             a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)).
  Hypothesis HG45 : HG45_stmt.

  Definition STG45_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (zw : word)
      (t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx45 F FB sv -> st45c F FB RNG d s m c sv zw -> room45 d0 0 d -> frm0 fc ->
    implMDA RNG (mSTG45 d) s
      (fun r s' RNG' ms' => stg_post45 F FB RNG d0 d m c sv zw s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA45_RET_STAGE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA45_SCIO)
             (wz 32768) (wz 1) a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_stage_bytes) fc None m (seg_rom psegsAS)).
  Hypothesis STG45 : STG45_stmt.

  Definition RD45_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (zw : word) (bs : list Z),
    ctx45 F FB sv -> st45c F FB RNG d s m c sv zw -> IO45 F RNG m bs -> room45 d0 0 d ->
    exists P : list byte,
      rd_ok45 F RNG m c P
      /\ 0 <= u8_val c P < 256
      /\ fst (choiceDA 17%N d) = (Z.to_N (u8_val c P) mod 17)%N
      /\ d_h (snd (choiceDA 17%N d)) = d_h d
      /\ pws (set_pc c (u8_pc c)) = pws c
      /\ forall m' : mem,
           VAT psegsAS m' (V_A F) (set_pc c (u8_pc c)) -> u8ro psegsAS m' (mv_prog c) P -> mem_inv psegsAS m' ->
           shz0 psegsAS m' (V_A F) VSIZE -> shz psegsAS m' (mv_prog c) (mv_prog_len c) ->
           munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
           st45c F FB RNG (snd (choiceDA 17%N d)) s m' (set_pc c (u8_pc c)) sv zw
           /\ IO45 F RNG m' bs
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
           /\ room45 d0 0 (snd (choiceDA 17%N d)).
  Hypothesis RD45 : RD45_stmt.

  Definition FLG45_stmt : Prop := forall (RET : Z) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (zw : word) (bs : list Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    RET = SA45_RET_FLAGA \/ RET = SA45_RET_FLAGB ->
    ctx45 F FB sv -> st45c F FB RNG d s m c sv zw -> IO45 F RNG m bs -> room45 d0 0 d -> frm0 fc ->
    implMDA RNG (mFLG45 d) s
      (fun r s' RNG' ms' => flg_post45 F FB RNG d0 d m c sv zw bs RET s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz RET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_flag) fc None m (seg_rom psegsAS)).
  Hypothesis FLG45 : FLG45_stmt.

  Definition GZFW45_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (zw : word) (bs : list Z) (slot : N) (e : handle zobj) (g : gzst) (pv size ni sza nia : Z) (ov : bool)
      (t0 t1 t2 a4 a5 a6 a7 s6 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx45 F FB sv -> st45c F FB RNG d s m c sv zw -> IO45 F RNG m bs -> room45 d0 0 d ->
    src45 d c slot e g pv -> GzBoundS.gz_runU (d_steps d-1) g -> 0 <= size < 17 ->
    ni = (if size =? 0 then Z.of_nat (length bs) else Z.of_nat (length bs) / size) ->
    sza = (if ov then 4294967297 else size) -> nia = (if ov then 4294967296 else ni) ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mFW45 g bs size ni ov d) s
      (fun r s' RNG' ms' => fw_post45 F FB RNG d0 m sv zw bs slot (h_n e) pv s6 s8 s9 s10 (fst (fst r)) (snd (fst r)) (snd r)
                              s' RNG' ms')
      (MS (arm_regsSA F FB (wz (FB + 176)) (wz SA45_RET_GZFW) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz SA45_SCIO) (wz sza)
             (wz nia) (wz pv) a4 a5 a6 a7 s6 (wz pv) s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_gzfwrite) fc None m (seg_rom psegsAS)).
  Hypothesis GZFW45 : GZFW45_stmt.

  Definition RF45_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (zw : word) (bs : list Z) (slot : N) (hn : Z) (g' : gzst) (pv : Z),
    ctx45 F FB sv -> PS45 F FB RNG d s m sv zw bs slot hn g' pv -> room45 d0 kW d ->
    exists d7 : DS,
      (forall s0 : PStateA, mHS45 slot g' hn d s0 = mret (tt, d7) s0)
      /\ room45 d0 kW d7
      /\ mem_inv psegsAS m
      /\ rng RNG (shadow_of FB + 22) 1 /\ rng RNG (FB + 176) 4
      /\ exists sb : bv 8,
           rw_cells psegsAS m (shadow_of FB + 22) [C1 sb]
           /\ forall m1 : mem, munch [(shadow_of FB + 22, shadow_of FB + 23)] m m1 -> wmono psegsAS m m1 ->
                mem_inv psegsAS m1 -> rw_cells psegsAS m1 (shadow_of FB + 22) [C1 (Z_to_bv 8 4)] ->
                exists w : word,
                  rw_cells psegsAS m1 (FB + 176) [C4 w]
                  /\ forall m2 : mem, munch [(FB + 176, FB + 180)] m1 m2 -> wmono psegsAS m1 m2 ->
                       mem_inv psegsAS m2 -> rw_cells psegsAS m2 (FB + 176) [C4 (wz 0)] ->
                       E45 F FB RNG d7 s m2 sv zw bs slot hn g' pv
                       /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m2.
  Hypothesis RF45 : RF45_stmt.

  Definition GZERR45_stmt : Prop := forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA)
      (m : mem) (sv : list word) (zw : word) (bs : list Z) (slot : N) (hn : Z) (g' : gzst) (pv : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx45 F FB sv -> E45 F FB RNG d s m sv zw bs slot hn g' pv -> room45 d0 kW d -> frm0 fc ->
    (forall ms' : machine_state, gzerr_post45 F FB RNG d s m sv zw g' pv s6 s8 s9 s10 s11 ms' -> evtFA psegsAS RNG Q ms') ->
    evtFA psegsAS RNG Q
      (MS (arm_regsSA F FB (wz (FB + 176)) (wz SA45_RET_GZERR) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 176))
             a2 a3 a4 a5 a6 a7 s6 (wz pv) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_gzerror) fc None m (seg_rom psegsAS)).
  Hypothesis GZERR45 : GZERR45_stmt.

  Definition NOTE45_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (zw : word) (size ni r en : Z) (ov : bool)
      (t0 t1 t2 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx45 F FB sv -> st45 F FB RNG d s m sv zw -> room45 d0 kW d ->
    0 <= size < 17 -> 0 <= ni <= 32768 -> 0 <= r < 2^64 -> -2^31 <= en < 2^31 -> frm0 fc ->
    implMDA RNG (mNT45 size ni ov r en d) s
      (fun x s' RNG' ms' => nt_post45 F FB RNG d0 m sv zw s6 s7 s8 s9 s10 s11 (snd x) s' RNG' ms')
      (MS (arm_regsSA F FB (wz (FB + 176)) (wz SA45_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA45_FMT)
             (wz size) (wz ni) (wz (if ov then 1 else 0)) (wz r) (wz en) a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).
  Hypothesis NOTE45 : NOTE45_stmt.

  Hypothesis XKKEEP45 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC45 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m.

  Lemma implMDA_bindD45 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof using Type.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run45 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof using Type.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix45 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof using Type.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
  Lemma implMDA_ext45 : forall {A} RNG (c c' : Monad.M PStateA A) s Q ms,
    (forall s0, c s0 = c' s0) -> implMDA RNG c' s Q ms -> implMDA RNG c s Q ms.
  Proof using Type.
    intros A RNG c c' s Q ms E H. unfold implMDA in *. rewrite E. exact H.
  Qed.

  Lemma implMDA_run_bind45 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) (r : A * DS) s Q ms,
    (forall s0, ma d s0 = mret r s0) ->
    implMDA RNG (f (fst r) (snd r)) s Q ms -> implMDA RNG (bindD ma f d) s Q ms.
  Proof using Type.
    intros A B RNG ma f d r s Q ms RUN H.
    eapply (implMDA_bindD45 RNG ma f d s (fun r' s' RNG' ms' => r' = r /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run45 RNG ma (fun _ : DS => r) d s); [exact RUN|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. repeat split.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. exact H.
  Qed.

  Lemma step45_eq : forall (d : DS) (s0 : PStateA),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX ->
    dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                zkill_gz zser_def zser_inf zser_gz zser_fd) 45%N d s0
    = zstepS 45%N d s0.
  Proof using Type.
    intros d s0 Cap.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA.
    cbn [dtD_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    first [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS | dbgP "STEP45EQ_A"; fail 1 ].
    change ((45 =? 27)%N) with false. change ((28 <=? 45)%N) with true.
    cbv beta iota zeta delta [bindD DslPrimD.tget pureD Monad.mret Monad.mbind ITree.ebind ITree.bind fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) Cap); reflexivity | dbgP "STEP45EQ_B"; fail 1 ].
  Qed.

  Lemma presFA_trans45 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof using Type.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.

  Lemma s1_num45 : forall F FB sv, ctx45 F FB sv -> 0 <= ac_s1 F /\ ac_s1 F + 224 <= 2^64 /\ ac_s1 F mod 8 = 0.
  Proof using Type.
    intros F FB sv (AOK & ESP & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & _).
    assert (AT : 0 <= ATOP).
    { pose proof ATOP_range as (R & _). assert (M0 : 0 <= ATOP_MIN) by (vm_compute; discriminate). lia. }
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    first [ split; [lia|]; split; [lia|]; clear - A32 ESP; Z.div_mod_to_equations; lia | dbgP "S1NUM45"; fail 1 ].
  Qed.
  Lemma rng_z45 : forall F FB sv RNG, ctx45 F FB sv -> fpA F RNG -> rng RNG (ac_s1 F + 80) 8.
  Proof using Type.
    intros F FB sv RNG (AOK & ESP & _) (FP1 & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & A6 & A7 & ATP & _).
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    first [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia] | dbgP "RNGZ45"; fail 1 ].
  Qed.
  Lemma st45c_fp : forall F FB RNG d s m c sv zw, st45c F FB RNG d s m c sv zw -> fpA F RNG.
  Proof using Type. intros F FB RNG d s m c sv zw (X & _). exact X. Qed.
  Lemma st45c_mi : forall F FB RNG d s m c sv zw, st45c F FB RNG d s m c sv zw -> mem_inv psegsAS m.
  Proof using Type. intros F FB RNG d s m c sv zw (_ & _ & _ & _ & X & _). exact X. Qed.
  Lemma st45c_glob : forall F FB RNG d s m c sv zw, st45c F FB RNG d s m c sv zw -> glob_shzSA m.
  Proof using Type. intros F FB RNG d s m c sv zw (_ & _ & _ & _ & _ & X). exact X. Qed.
  Lemma st45c_z : forall F FB RNG d s m c sv zw, st45c F FB RNG d s m c sv zw -> rw_cells psegsAS m (ac_s1 F + 80) [C8 zw].
  Proof using Type. intros F FB RNG d s m c sv zw (_ & _ & (_ & X) & _). exact X. Qed.

  Lemma gzent45 : forall F FB RNG (d : DS) s m c sv zw (slot : N) (e : handle zobj),
    st45c F FB RNG d s m c sv zw -> dinv d -> (slot < 16)%N -> e = nthN slot (d_h d) h_empty -> h_kind e = K_GZ ->
    h_p e <> None -> (exists g : gzst, h_p e = Some (ZO_gz g)) /\ 0 <= h_n e < 2^64.
  Proof using LR_KINDS45.
    intros F FB RNG d s m c sv zw slot e (_ & MC & _) DI SL E HK HPN.
    destruct MC as (LA & LBL & errv & VT & REL & WF & CH & SCR & HP & LR & REST).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzEntA.gz_entA librep hp LR_KINDS45 m d (pws c) LA LBL slot e
             LR DI SL E HK HPN).
  Qed.

  Lemma post45 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (zw gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st45 F FB RNGx dx sx mx sv zw -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room45 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 45%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof using Type.
    intros until fcx. intros FK (c & FPx & MCx & ((lo & mid & DFx) & _) & DKx & _ & _) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame45 k d dx MFx K).
  Qed.

  Lemma tail45 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d : DS) (s : PStateA) (m0 m : mem) (c : vmc)
      (sv : list word) (bs : list Z) (w : option (N * handle zobj)) (pv size ni : Z) (ov : bool)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx45 F FB sv -> FB mod 64 = 0 -> exit_kitA m0 -> fpk (ac_L F) RNG0 RNG ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m ->
    st45c F FB RNG d s m c sv (wz (if size =? 0 then 1 else 0)) -> IO45 F RNG m bs -> room45 d0 0 d -> frm0 fc ->
    d_h d = d_h d0 -> 0 <= pv < 2^64 -> hres45 d c w pv -> 0 <= size < 17 -> Z.of_nat (length bs) <= 32768 ->
    ni = (if size =? 0 then Z.of_nat (length bs) else Z.of_nat (length bs) / size) ->
    evtFA psegsAS RNG
      (fun ms' => implMDA RNG (tailM45 w bs size ni ov d) s
         (fun r s' RNG' ms'' => fpk (ac_L F) RNG0 RNG'
                                /\ arm_postSA librep hp AI F FB 45%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms'') ms')
      (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
             (wz ni) (wz pv) (wz size) (wz (if ov then 1 else 0)) s10 (wz SHB) t3 t4 t5 t6)
          FR (wz SA45_MID) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros CTX FB64 XK FK0 PR0 S IO RM FRM DHH PVR HRES SZR NBR NIE.
    pose proof (FB45 F FB sv CTX FB64) as (FBR & FB8 & SF0 & SF1).
    pose proof KROOM45 as (KW0 & KN0 & KWN).
    pose proof (s1_num45 F FB sv CTX) as (S10 & S1B & S18).
    assert (F01 : 0 <= (if ov then 1 else 0) <= 1) by (destruct ov; lia).
    assert (NIR : 0 <= ni <= 32768).
    { subst ni. destruct (Z.eqb_spec size 0) as [E|NE]; [lia|].
      split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; [lia|]. nia. }

    unfold arm_regsSA.
    eapply (sa45_s4 _ RNG pv FB size ni (if ov then 1 else 0) m FR fc); [exact PVR| exact F01| |].
    - 
      intros PV0. destruct w as [[slot e]|]; [destruct HRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. unfold tailM45. cbv beta iota zeta.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_of].
      apply (implMDA_run45 RNG _ (fun d1 : DS => (DSL_SKIP, d1))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post45 F FB RNG0 RNG d0 d s m0 m sv _ _ _ DSL_SKIP 0);
        [exact FK0| exists c; exact S| exact FRM| unfold DSL_SKIP; lia| exact PR0| exact RM| lia].
    - 
      intros PNZ. destruct w as [[slot e]|]; [| exfalso; exact (PNZ HRES)].
      pose proof HRES as (PVP & SL16 & HK & HPN & NTH & PWS).
      pose proof RM as (_ & _ & _ & DI & _).
      destruct (gzent45 F FB RNG d s m c sv _ slot e S DI SL16 (eq_sym NTH) HK HPN) as ((g & HPE) & HNR).
      assert (SRC : src45 d c slot e g pv) by exact (conj HRES (conj HPE HNR)).
      pose proof (XKKEEP45 (arm_ctxA F FB) (winArmSA F FB) m0 m XK PR0 (st45c_glob _ _ _ _ _ _ _ _ _ S)) as LOC.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      unfold tailM45. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_of].
      rewrite HPE. cbv beta iota zeta.
      eapply implMDA_bindD45.
      { eapply (GZFW45 F FB RNG d0 d s m c sv _ bs slot e g pv size ni
                       (if (if ov then 1 else 0) =? 0 then size else 2 ^ 32 + 1)
                       (if (if ov then 1 else 0) =? 0 then ni else 2 ^ 32) ov);
          [exact CTX| exact S| exact IO| exact RM| exact SRC| rewrite (ArmKitPA.mf_stepsA _ _ _ (proj1 (proj2 (proj2 RM)))); eapply (proj2 (proj1 (proj2 RM)) slot g); [exact SL16|rewrite <-DHH,NTH;exact HPE]| exact SZR| exact NIE
          | destruct ov; reflexivity| destruct ov; reflexivity| exact LOC| exact FRM]. }
      cbv beta. intros [r g'] d6 s6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold fw_post45 in PO6.
      destruct PO6 as (FK6 & fc6 & m6 & RT6 & FRM6 & RR & PR6 & RM6 & PS6).
      destruct RT6 as (ra6 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR6 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK6) as FK06.
      pose proof (presFA_trans45 _ _ _ _ _ PR0 PR6) as PR06.
      cbv beta iota zeta.

      destruct (RF45 F FB RNG6 d0 d6 s6 m6 sv _ bs slot (h_n e) g' pv CTX PS6 RM6)
        as (d7 & RUN7 & RM7 & MI6 & RSB & RE & sb & CSB & KE1).
      eapply (implMDA_run_bind45 RNG6 _ _ d6 (tt, d7)); [exact RUN7|].
      cbv beta. cbn [fst snd].

      apply implMDA_prefix45. unfold arm_regsSA.
      eapply (sa45_s5a _ RNG6 (shadow_of FB) (if ov then 1 else 0) sb m6 FR6 fc6);
        [exact F01| exact SF0| exact SF1| exact MI6| exact CSB| exact RSB|].
      intros m7 MU7 WM7 MI7 CS7.
      destruct (KE1 m7 MU7 WM7 MI7 CS7) as (w7 & CE7 & KE2).

      eapply (sa45_s5b _ RNG6 FB w7 m7 FR6 fc6); [lia| lia| exact FB8| exact MI7| exact CE7| exact RE|].
      intros m8 MU8 WM8 MI8 CE8.
      destruct (KE2 m8 MU8 WM8 MI8 CE8) as (E8 & PR68).
      eapply (GZERR45 _ F FB RNG6 d0 d7 s6 m8 sv _ bs slot (h_n e) g' pv); [exact CTX| exact E8| exact RM7| exact FRM6|].
      intros ms9 PO9. unfold gzerr_post45 in PO9.
      destruct PO9 as (y9 & fc9 & m9 & sb9 & RT9 & FRM9 & ENR & MI9 & CE9 & CS9 & RE9 & RS9 & PR89 & KN9).
      destruct RT9 as (ra9 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR9 & ->).

      unfold arm_regsSA.
      eapply (sa45_s6 _ RNG6 (V_A F) FB (shadow_of FB) (gz_err g') sb9 m9 FR9 fc9);
        [exact ENR| lia| lia| exact FB8| exact SF0| exact SF1| exact MI9| exact CE9| exact CS9| exact RE9| exact RS9|].
      intros m10 MU10 WM10 MI10 CS10.
      destruct (KN9 m10 MU10 WM10 MI10 CS10) as (S10' & PR910).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      pose proof (presFA_trans45 _ _ _ _ _ (presFA_trans45 _ _ _ _ _ (presFA_trans45 _ _ _ _ _ PR06 PR68) PR89) PR910) as PR010.
      eapply implMDA_bindD45.
      { eapply (NOTE45 F FB RNG6 d0 d7 s6 m10 sv _ size ni r (gz_err g') ov);
          [exact CTX| exact S10'| exact RM7| exact SZR| exact NIR| exact RR| exact ENR| exact FRM9]. }
      cbv beta. intros [] d11 s11' RNG11 ms11 PO11. cbn [fst snd] in PO11. unfold nt_post45 in PO11.
      destruct PO11 as (FK11 & y11 & fc11 & m11 & RT11 & FRM11 & S11 & PR11 & RM11).
      destruct RT11 as (ra11 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR11 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK11) as FK011.
      pose proof (presFA_trans45 _ _ _ _ _ PR010 PR11) as PR011.

      apply (implMDA_run45 RNG11 _
               (fun d1 : DS => (if (r =? 0) && (ov || (negb (size =? 0) && negb (ni =? 0))) then DSL_LIBERR else DSL_OK, d1)));
        [intros s0; reflexivity|].
      destruct S11 as (c11 & S11).
      pose proof (st45c_mi _ _ _ _ _ _ _ _ _ S11) as MI11.
      pose proof (st45c_z _ _ _ _ _ _ _ _ _ S11) as Z11.
      pose proof (rng_z45 F FB sv RNG11 CTX (st45c_fp _ _ _ _ _ _ _ _ _ S11)) as RZ11.
      unfold arm_regsSA.
      eapply (sa45_s7 _ RNG11 (ac_s1 F) (if ov then 1 else 0) r (if size =? 0 then 1 else 0) ni m11 FR11 fc11);
        [exact F01| exact RR| destruct (size =? 0); lia| lia| exact S10| lia| exact S18| exact MI11| exact Z11| exact RZ11|].
      intros y10 y11'.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      rewrite (res45_model r ov size ni).
      eapply (post45 F FB RNG0 RNG11 d0 d11 s11' m0 m11 sv _ _ _
                     (if (r =? 0) && (ov || (negb (size =? 0) && negb (ni =? 0))) then DSL_LIBERR else DSL_OK) (kW + kN));
        [exact FK011| exists c11; exact S11| exact FRM11
        | destruct ((r =? 0) && (ov || (negb (size =? 0) && negb (ni =? 0)))); unfold DSL_LIBERR, DSL_OK; lia
        | exact PR011| exact RM11| lia].
  Qed.

  Lemma flag_on45 : forall (RET : Z) (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d : DS) (s : PStateA) (m0 m : mem)
      (c : vmc) (sv : list word) (zw : word) (bs : list Z) (w : option (N * handle zobj)) (pv size : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8w s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (RET = SA45_RET_FLAGA /\ s8w = wz size) \/ (RET = SA45_RET_FLAGB /\ size = 0) ->
    ctx45 F FB sv -> FB mod 64 = 0 -> exit_kitA m0 -> fpk (ac_L F) RNG0 RNG ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m ->
    st45c F FB RNG d s m c sv zw -> IO45 F RNG m bs -> room45 d0 0 d -> frm0 fc ->
    d_h d = d_h d0 -> 0 <= pv < 2^64 -> hres45 d c w pv -> 0 <= size < 17 -> Z.of_nat (length bs) <= 32768 ->
    implMDA RNG
      (bindD mFLG45 (fun ov => tailM45 w bs size
                                 (if size =? 0 then Z.of_nat (length bs) else Z.of_nat (length bs) / size) ov) d) s
      (fun r s' RNG' ms'' => fpk (ac_L F) RNG0 RNG'
                             /\ arm_postSA librep hp AI F FB 45%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms'')
      (MS (arm_regsSA F FB (wz 2) (wz RET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             (wz (Z.of_nat (length bs))) (wz pv) s8w s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_flag) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros RETC CTX FB64 XK FK0 PR0 S IO RM FRM DHH PVR HRES SZR NBR.
    pose proof (s1_num45 F FB sv CTX) as (S10 & S1B & S18).
    assert (RETO : RET = SA45_RET_FLAGA \/ RET = SA45_RET_FLAGB) by (destruct RETC as [(X & _)|(X & _)]; [left|right]; exact X).
    eapply implMDA_bindD45.
    { eapply (FLG45 RET F FB RNG d0 d s m c sv zw bs); [exact RETO| exact CTX| exact S| exact IO| exact RM| exact FRM]. }
    cbv beta. intros ov d5 s5 RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold flg_post45 in PO5.
    destruct PO5 as (FK5 & fc5 & m5 & c5 & RT5 & FRM5 & S5 & IO5 & PR5 & RM5 & DH5 & PW5).
    destruct RT5 as (ra5 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR5 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK5) as FK05.
    pose proof (presFA_trans45 _ _ _ _ _ PR0 PR5) as PR05.
    assert (HRES5 : hres45 d5 c5 w pv).
    { destruct w as [[slot e]|]; [| exact HRES]. destruct HRES as (A1 & A2 & A3 & A4 & A5 & A6).
      repeat (split; [assumption|]). split; [rewrite DH5; exact A5| rewrite PW5; exact A6]. }
    pose proof (st45c_mi _ _ _ _ _ _ _ _ _ S5) as MI5.
    pose proof (st45c_z _ _ _ _ _ _ _ _ _ S5) as Z5.
    pose proof (rng_z45 F FB sv RNG5 CTX (st45c_fp _ _ _ _ _ _ _ _ _ S5)) as RZ5.
    assert (NB0 : 0 <= Z.of_nat (length bs) < 2^64) by lia.
    apply implMDA_prefix45. unfold arm_regsSA.
    destruct RETC as [(-> & ->)|(-> & SZ0)].
    - 
      eapply (sa45_s3a _ RNG5 (ac_s1 F) (Z.of_nat (length bs)) size zw m5 FR5 fc5);
        [exact NB0| exact SZR| exact S10| lia| exact S18| exact MI5| exact Z5| exact RZ5|].
      intros m6 y10 MU6 WM6 MI6 CZ6.
      destruct (ZF45 F FB RNG5 d5 s5 m5 m6 c5 sv zw _ bs CTX S5 IO5 MU6 WM6 MI6 CZ6) as (S6 & IO6 & PR56).
      eapply (tail45 F FB RNG0 RNG5 d0 d5 s5 m0 m6 c5 sv bs w pv size _ ov);
        [exact CTX| exact FB64| exact XK| exact FK05| exact (presFA_trans45 _ _ _ _ _ PR05 PR56)| exact S6| exact IO6
        | exact RM5| exact FRM5| now rewrite DH5| exact PVR| exact HRES5| exact SZR| exact NBR| reflexivity].
    - 
      subst size.
      eapply (sa45_s3b _ RNG5 (ac_s1 F) zw m5 FR5 fc5); [exact S10| lia| exact S18| exact MI5| exact Z5| exact RZ5|].
      intros m6 y10 MU6 WM6 MI6 CZ6.
      destruct (ZF45 F FB RNG5 d5 s5 m5 m6 c5 sv zw _ bs CTX S5 IO5 MU6 WM6 MI6 CZ6) as (S6 & IO6 & PR56).
      eapply (tail45 F FB RNG0 RNG5 d0 d5 s5 m0 m6 c5 sv bs w pv 0 _ ov);
        [exact CTX| exact FB64| exact XK| exact FK05| exact (presFA_trans45 _ _ _ _ _ PR05 PR56)| exact S6| exact IO6
        | exact RM5| exact FRM5| now rewrite DH5| exact PVR| exact HRES5| lia| exact NBR| reflexivity].
  Qed.

  Theorem SA_A45_proof :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 45%N.
  Proof.
    unfold arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM CAP GZR XK.
    assert (FB64:FB mod 64=0) by (destruct MI as [cc mm];exact (FALIGN _ _ _ _ _ _ _ mm)).
    assert (C28 : (28 <= 45)%N) by lia.
    pose proof (CAP C28) as CAP45. pose proof CAP45 as (CAPF & _).
    eapply (implMDA_ext45 RNG _ (zstepS 45%N d)); [intros s0; exact (step45_eq d s0 CAPF)|].
    rewrite Z45S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.op_gz_fwrite.
    rewrite sa45_entry_arm.
    assert (CTX : ctx45 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    destruct (OUT45 F FB RNG d s m lo mid sv CTX FB64 FPA MI DF DK) as (w0 & S0).
    assert (RM0 : room45 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE)
                                       (conj DI CAP45)))). }

    apply implMDA_prefix45. unfold arm_regsSA.
    eapply (sa45_s0 _ RNG (V_A F) m FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD45.
    { eapply (HG45 F FB RNG d d s m sv w0); [exact CTX| exact S0| exact RM0| reflexivity| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold hg_post45 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & DH2 & PVR & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).

    apply implMDA_prefix45. unfold arm_regsSA.
    eapply (sa45_s1 _ RNG2 (V_A F) (wz pv) m2 FR2 fc2).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD45.
    { eapply (STG45 F FB RNG2 d d2 s2 m2 c2 sv w0); [exact CTX| exact S2| exact RM2| exact FRM2]. }
    cbv beta. intros bs d3 s3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold stg_post45 in PO3.
    destruct PO3 as (FK3 & fc3 & m3 & c3 & RT3 & FRM3 & S3 & IO3 & PR3 & RM3 & NBR & DH3 & PW3).
    destruct RT3 as (ra3 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR3 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK3) as FK03.
    pose proof (presFA_trans45 _ _ _ _ _ PR2 PR3) as PR03.

    destruct (RD45 F FB RNG3 d d3 s3 m3 c3 sv w0 bs CTX S3 IO3 RM3) as (P & RDO & BR & CH & DH4 & PW4 & K4).
    destruct RDO as (V1 & PB1 & MI1 & PRE1 & PLP1 & SZV1 & SZP1 & RV1 & RP1 & FV1 & FVS1 & FP1 & FPS1).
    pose proof (st45c_fp _ _ _ _ _ _ _ _ _ S3) as FPA3. pose proof FPA3 as (_ & _ & RIMG3 & _).
    assert (SZR : 0 <= u8_val c3 P mod 17 < 17) by (apply Z.mod_pos_bound; lia).
    assert (HRES4 : hres45 (snd (choiceDA 17%N d3)) (set_pc c3 (u8_pc c3)) w pv).
    { destruct w as [[slot e]|]; [| exact WRES]. destruct WRES as (A1 & A2 & A3 & A4 & A5 & A6).
      repeat (split; [assumption|]). split; [rewrite DH4, DH3; exact A5| rewrite PW4, PW3; exact A6]. }
    eapply (implMDA_run_bind45 RNG3 _ _ d3 (choiceDA 17%N d3));
      [intros s0; apply ArmKitM1SA.dsl_choice_runAg|].
    cbv beta. rewrite CH. rewrite (choice_val45 (u8_val c3 P) 17%N ltac:(lia)). change (Z.of_N 17) with 17.
    cbv zeta.
    apply implMDA_prefix45. unfold arm_regsSA.
    eapply (sa45_s2 _ RNG3 (V_A F) c3 P m3 FR3 fc3);
      [exact V1| exact PB1| exact MI1| exact PRE1| exact PLP1| exact SZV1| exact SZP1| exact RV1| exact RP1| exact FV1
      | exact FVS1| exact FP1| exact FPS1| exact RIMG3| exact k17_cell45A| |].
    - 
      intros LT m4 y11 y12 y13 V4 PB4 MI4 SZV4 SZP4 MU4 WM4. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct (K4 m4 V4 PB4 MI4 SZV4 SZP4 MU4 WM4) as (S4 & IO4 & PR4 & RM4).
      eapply (flag_on45 SA45_RET_FLAGA F FB RNG RNG3 d (snd (choiceDA 17%N d3)) s3 m m4 (set_pc c3 (u8_pc c3)) sv w0 bs w pv
                (u8_val c3 P mod 17));
        [left; split; reflexivity| exact CTX| exact FB64| exact XK| exact FK03
        | exact (presFA_trans45 _ _ _ _ _ PR03 PR4)| exact S4| exact IO4| exact RM4| exact FRM3| now rewrite DH4,DH3| exact PVR| exact HRES4
        | exact SZR| exact NBR].
    - 
      intros GE m4 y11 y12 y13 V4 PB4 MI4 SZV4 SZP4 MU4 WM4. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct (K4 m4 V4 PB4 MI4 SZV4 SZP4 MU4 WM4) as (S4 & IO4 & PR4 & RM4).
      assert (U0 : u8_val c3 P = 0)
        by (unfold u8_val; replace (mv_pc c3 <? mv_frame_end c3) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      rewrite U0. change (0 mod 17) with 0.
      eapply (flag_on45 SA45_RET_FLAGB F FB RNG RNG3 d (snd (choiceDA 17%N d3)) s3 m m4 (set_pc c3 (u8_pc c3)) sv w0 bs w pv 0);
        [right; split; reflexivity| exact CTX| exact FB64| exact XK| exact FK03
        | exact (presFA_trans45 _ _ _ _ _ PR03 PR4)| exact S4| exact IO4| exact RM4| exact FRM3| now rewrite DH4,DH3| exact PVR| exact HRES4
        | lia| exact NBR].
  Qed.
End Arm45SA.
