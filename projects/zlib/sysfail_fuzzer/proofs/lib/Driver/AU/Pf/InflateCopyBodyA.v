(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Api14.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A23_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU DispatchSAU.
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
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Lemma mf_arm_frame23 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.
Section Arm23SAU.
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
  Variable G23 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> zstrm -> inflate_state -> Z -> Z -> Prop.
  Variable P23 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> Z -> zstrm -> inflate_state -> Z -> Prop.
  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.
  Definition mWI23 : MDA (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf dmA dfA psa_so set_so_psa.
  Definition mNS23 : MDA bool :=
    DslPrimD.dsl_zalloc dmA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SIZEOF_z_stream.
  Definition mIC23 (ist : inflate_state) : MDA (option inflate_state * Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (T:=zt) (H:=zobj) dmA dfA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.inflateCopy14_m hk ist).
  Definition mNT23 (rcv : Z) : MDA unit :=
    znote psa_so set_so_psa (DslBytes.s "inf_copy rc="%string ++ sdecZ rcv ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl).
  Definition mHP23 (z : zstrm) (dd : inflate_state) (hnv : Z) : MDA N :=
    DslPrimD.dsl_hput OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS PStateA aptrA
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def dmA dfA)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf dmA dfA)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz dmA dfA))
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF (Some (ZO_inf z dd)) hnv.
  Definition ctx23 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SAU_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition frame23 (F : actxA) (FB : Z) (sv : list word) (hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ rw_cells psegsAUS m (ac_s1 F + 112) [C8 hw].
  Definition st23c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame23 F FB sv hw m /\ dfkA FB m.
  Definition st23 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists c : vmc, st23c F FB RNG d s m c sv hw.
  Definition room23 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSAU d0 /\ mfSA k d0 d /\ dinv d.
  Definition ret23 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAUS).
  Definition src23 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv : Z) (hw : word) : Prop :=
    0 < pv < 2^64 /\ hw = wz hnv /\ (slot < 16)%N /\ 0 <= hnv < 2^64
    /\ nthN slot (d_h d) h_empty = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.
  Definition wi_post23 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (hw : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret23 F FB (wz 2) SAU23_RET_WI (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st23c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room23 d 21 d'
         /\ match w with
            | None => pv = 0
            | Some (slot, hnv, z, ist) => src23 d' c' slot hnv z ist pv hw
            end.
  Definition za_post23 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (hw : word)
      (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv : Z) (s6 s8 s9 s10 s11 : word)
      (ok : bool) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (q : Z) (fc' : bv 32) (m' : mem),
         ret23 F FB (wz 2) SAU23_RET_ZA (wz q) s6 (wz pv) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc'
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room23 d0 21 d'
         /\ if ok then 0 < q < 2^64 /\ G23 F FB RNG' d' s' m' sv slot hnv z ist pv q
            else q = 0 /\ st23 F FB RNG' d' s' m' sv hw.
  Definition ic_post23 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (hnv : Z) (z : zstrm) (q pv : Z) (s8 s9 s10 s11 : word)
      (od : option inflate_state) (rcv : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem),
         ret23 F FB (wz 2) SAU23_RET_IC (wz rcv) (wz q) (wz pv) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= rcv < 2^31
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room23 d0 23 d'
         /\ match od with
            | Some dd => rcv = Z_OK /\ P23 F FB RNG' d' s' m' sv hnv z dd q
            | None => rcv <> Z_OK /\ exists hw : word, st23 F FB RNG' d' s' m' sv hw
            end.
  Definition nt_post23 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (hw' : word),
         ret23 F FB rcw SAU23_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st23 F FB RNG' d' s' m' sv hw'
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room23 d0 24 d'.
  Definition ntp_post23 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (hnv : Z) (z : zstrm) (dd : inflate_state) (q : Z)
      (rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret23 F FB rcw SAU23_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ P23 F FB RNG' d' s' m' sv hnv z dd q
         /\ fpA F RNG' /\ mem_inv psegsAUS m' /\ glob_shzSAU m' /\ rw_cells psegsAUS m' (ac_s1 F + 112) [C8 (wz hnv)]
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room23 d0 24 d'.
  Definition hp_post23 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (hw' : word),
         ret23 F FB (wz 0) SAU23_RET_HPUT a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st23 F FB RNG' d' s' m' sv hw'
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room23 d0 39 d'.
  Hypothesis Z23S : zstepS 23%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_copy dmA dfA psa_so set_so_psa.
  Definition STORE23_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx23 F FB sv -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      rw_cells psegsAUS m (ac_s1 F + 112) [C8 w0]
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
           rw_cells psegsAUS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st23 F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
  Hypothesis STORE23 : STORE23_stmt.
  Definition WI23_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx23 F FB sv -> st23 F FB RNG d s m sv (wz 0) -> room23 d 0 d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mWI23 d) s
      (fun r s' RNG' ms' => wi_post23 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SAU23_RET_WI) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (ac_s1 F + 112))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS)).
  Hypothesis WI23 : WI23_stmt.
  Definition ZA23_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx23 F FB sv -> st23c F FB RNG d s m c sv hw -> room23 d0 21 d -> frm0 fc ->
    src23 d c slot hnv z ist pv hw ->
    implMDA RNG (mNS23 d) s
      (fun r s' RNG' ms' => za_post23 F FB RNG d0 m sv hw slot hnv z ist pv s6 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SAU23_RET_ZA) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 112)
             a2 a3 a4 a5 a6 a7 s6 (wz pv) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_zalloc) fc None m (seg_rom psegsAUS)).
  Hypothesis ZA23 : ZA23_stmt.
  Definition IC23_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv q : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx23 F FB sv -> G23 F FB RNG d s m sv slot hnv z ist pv q -> room23 d0 21 d -> 0 < q < 2^64 -> frm0 fc ->
    implMDA RNG (mIC23 ist d) s
      (fun r s' RNG' ms' => ic_post23 F FB RNG d0 m sv hnv z q pv s8 s9 s10 s11 (fst (fst r)) (snd (fst r)) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SAU23_RET_IC) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz q) (wz pv)
             a2 a3 a4 a5 a6 a7 (wz q) (wz pv) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_inflateCopy) fc None m (seg_rom psegsAUS)).
  Hypothesis IC23 : IC23_stmt.
  Definition NOTE23_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (hw : word) (rcv q pv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx23 F FB sv -> st23 F FB RNG d s m sv hw -> room23 d0 23 d -> -2^31 <= rcv < 2^31 -> frm0 fc ->
    implMDA RNG (mNT23 rcv d) s
      (fun r s' RNG' ms' => nt_post23 F FB RNG d0 m sv (wz rcv) (wz q) (wz pv) s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz rcv) (wz SAU23_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SAU23_FMT)
             (wz rcv) a3 a4 a5 a6 a7 (wz q) (wz pv) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
  Hypothesis NOTE23 : NOTE23_stmt.
  Definition NOTEP23_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (hnv : Z) (z : zstrm) (dd : inflate_state) (rcv q pv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx23 F FB sv -> P23 F FB RNG d s m sv hnv z dd q -> room23 d0 23 d -> -2^31 <= rcv < 2^31 -> frm0 fc ->
    implMDA RNG (mNT23 rcv d) s
      (fun r s' RNG' ms' => ntp_post23 F FB RNG d0 m sv hnv z dd q (wz rcv) (wz q) (wz pv) s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz rcv) (wz SAU23_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SAU23_FMT)
             (wz rcv) a3 a4 a5 a6 a7 (wz q) (wz pv) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
  Hypothesis NOTEP23 : NOTEP23_stmt.
  Definition HP23_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (hnv : Z) (z : zstrm) (dd : inflate_state) (q pv : Z)
      (t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx23 F FB sv -> P23 F FB RNG d s m sv hnv z dd q -> room23 d0 24 d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mHP23 z dd hnv d) s
      (fun r s' RNG' ms' => hp_post23 F FB RNG d0 m sv (wz q) (wz pv) s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 0) (wz SAU23_RET_HPUT) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 4) (wz q) (wz hnv)
             a4 a5 a6 a7 (wz q) (wz pv) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_hput) fc None m (seg_rom psegsAUS)).
  Hypothesis HP23 : HP23_stmt.
  Hypothesis XKKEEP23 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DispatchSAU.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC23 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.LOCALE_OK_SAU m.
  Lemma implMDA_bindD23 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run23 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix23 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
  Lemma presFA_trans23 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma minvc_meminv23 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAUS m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    exact MEMI.
  Qed.
  Lemma minvc_glob23 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> glob_shzSAU m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                          & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST).
    exact GLOB.
  Qed.
  Lemma hn_num23 : forall F FB sv, ctx23 F FB sv -> 0 <= ac_s1 F /\ ac_s1 F + 224 <= 2^64 /\ ac_s1 F mod 8 = 0.
  Proof.
    intros F FB sv (AOK & ESP & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & _).
    assert (AT : 0 <= ATOP).
    { pose proof ATOP_range as (R & _). assert (M0 : 0 <= ATOP_MIN) by (vm_compute; discriminate). lia. }
    unfold ARM_STACK_A, SAU_DS_FRAME in *.
    split; [lia|]. split; [lia|]. clear - A32 ESP. Z.div_mod_to_equations. lia.
  Qed.
  Lemma rng_hn23 : forall F FB sv RNG, ctx23 F FB sv -> fpA F RNG -> rng RNG (ac_s1 F + 112) 8.
  Proof.
    intros F FB sv RNG (AOK & ESP & _) (FP1 & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & A6 & A7 & ATP & _).
    unfold ARM_STACK_A, SAU_DS_FRAME in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia].
  Qed.
  Lemma post23 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (hw gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st23 F FB RNGx dx sx mx sv hw -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> room23 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSAU librep hp AI F FB 23%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSAU F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SAU_DEPI) fcx None mx (seg_rom psegsAUS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & ((lo & mid & DFx) & _) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSAU.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame23 k d dx MFx K).
  Qed.
  Theorem SAU_A23_proof :
    arm_stmtSAUx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 23%N.
  Proof.
    unfold arm_stmtSAUx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 23%N d) with (zstepS 23%N d).
    rewrite Z23S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_copy.
    rewrite <- sau23_entry_arm.
    assert (CTX : ctx23 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    pose proof (hn_num23 F FB sv CTX) as (S0 & SB & S8).
    pose proof (rng_hn23 F FB sv RNG CTX FPA) as RH.
    assert (MEMI : mem_inv psegsAUS m) by (destruct MI as (c0 & MC0); exact (minvc_meminv23 _ _ _ _ _ _ MC0)).
    destruct (STORE23 F FB RNG d s m lo mid sv CTX FPA MI DF DK) as (w0 & N0 & ST1).
    assert (RM0 : room23 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
    apply implMDA_prefix23. unfold arm_regsSAU.
    eapply (sau23_s0 _ RNG (ac_s1 F) w0 m FR fc); [exact S0| exact SB| exact S8| exact MEMI| exact N0| exact RH|].
    intros m1 MU1 WM1 MI1 N1. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (ST1 m1 MU1 WM1 MI1 N1) as [S1 PR01].
    pose proof S1 as (c1 & _ & MC1 & _).
    pose proof (XKKEEP23 (arm_ctxA F FB) (winArmSAU F FB) m m1 XK PR01 (minvc_glob23 _ _ _ _ _ _ MC1)) as LOC1.
    eapply implMDA_bindD23.
    { eapply (WI23 F FB RNG d s m1 sv); [exact CTX| exact S1| exact RM0| exact LOC1| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wi_post23 in PO2.
    destruct PO2 as (FK2 & pv & hw2 & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    pose proof (presFA_trans23 _ _ _ _ _ PR01 PR2) as PR02.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    apply implMDA_prefix23. unfold arm_regsSAU.
    eapply (sau23_s1 _ RNG2 pv m2 FR2 fc2); [exact PVR| |].
    -
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run23 RNG2 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post23 F FB RNG RNG2 d d2 s2 m m2 sv hw2 _ _ DSL_SKIP 21);
        [exact FK2| exists c2; exact S2| exact FRM2| unfold DSL_SKIP; lia| exact PR02| exact RM2| lia].
    -
      intros PNZ. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      eapply implMDA_bindD23.
      { eapply (ZA23 F FB RNG2 d d2 s2 m2 c2 sv hw2 slot hnv z ist pv); [exact CTX| exact S2| exact RM2| exact FRM2| exact WRES]. }
      cbv beta. intros ok d3 s3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold za_post23 in PO3.
      destruct PO3 as (FK3 & q & fc3 & m3 & RT3 & FRM3 & PR3 & RM3 & RES3).
      destruct RT3 as (ra3 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR3 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK3) as FK03.
      pose proof (presFA_trans23 _ _ _ _ _ PR02 PR3) as PR03.
      destruct ok; cbn [negb]; cbv beta iota.
      +
        destruct RES3 as (QR & G3).
        apply implMDA_prefix23. unfold arm_regsSAU.
        eapply (sau23_s2 _ RNG3 pv q m3 FR3 fc3); [lia| intros X; exfalso; lia|].
        intros QNZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        eapply implMDA_bindD23.
        { eapply (IC23 F FB RNG3 d d3 s3 m3 sv slot hnv z ist pv q); [exact CTX| exact G3| exact RM3| exact QR| exact FRM3]. }
        cbv beta. intros [od rcv] d4 s4 RNG4 ms4 PO4. cbn [fst snd] in PO4. unfold ic_post23 in PO4.
        destruct PO4 as (FK4 & fc4 & m4 & RT4 & FRM4 & RCR & PR4 & RM4 & ODC).
        destruct RT4 as (ra4 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR4 & ->).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK03 FK4) as FK04.
        pose proof (presFA_trans23 _ _ _ _ _ PR03 PR4) as PR04.
        cbv beta iota zeta.
        apply implMDA_prefix23. unfold arm_regsSAU.
        eapply (sau23_s3 _ RNG4 (wz rcv) m4 FR4 fc4).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        destruct od as [dd|].
        *
          destruct ODC as (RC0 & P4).
          eapply implMDA_bindD23.
          { eapply (NOTEP23 F FB RNG4 d d4 s4 m4 sv hnv z dd rcv q pv); [exact CTX| exact P4| exact RM4| exact RCR| exact FRM4]. }
          cbv beta. intros [] d6 s6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold ntp_post23 in PO6.
          destruct PO6 as (FK6 & y0 & fc6 & m6 & RT6 & FRM6 & P6 & FPA6 & MEMI6 & GS6 & N6 & PR6 & RM6).
          destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FK6) as FK06.
          pose proof (presFA_trans23 _ _ _ _ _ PR04 PR6) as PR06.
          pose proof (XKKEEP23 (arm_ctxA F FB) (winArmSAU F FB) m m6 XK PR06 GS6) as LOC6.
          rewrite (proj2 (Z.eqb_eq rcv Z_OK) RC0). cbv beta iota.
          apply implMDA_prefix23. unfold arm_regsSAU.
          eapply (sau23_s4 _ RNG6 (ac_s1 F) rcv q (wz hnv) m6 FR6 fc6);
            [exact RCR| exact S0| exact SB| exact S8| exact MEMI6| exact N6| exact (rng_hn23 F FB sv RNG6 CTX FPA6)
            | intros X; exfalso; apply X; exact RC0 |].
          intros RZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. rewrite RZ.
          eapply implMDA_bindD23.
          { eapply (HP23 F FB RNG6 d d6 s6 m6 sv hnv z dd q pv); [exact CTX| exact P6| exact RM6| exact LOC6| exact FRM6]. }
          cbv beta. intros slot7 d7 s7' RNG7 ms7 PO7. cbn [fst snd] in PO7. unfold hp_post23 in PO7.
          destruct PO7 as (FK7 & y7 & fc7 & m7 & hw7 & RT7 & FRM7 & S7 & PR7 & RM7).
          destruct RT7 as (ra7 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR7 & ->).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK7) as FK07.
          pose proof (presFA_trans23 _ _ _ _ _ PR06 PR7) as PR07.
          apply (implMDA_run23 RNG7 _ (fun d0 : DS => (DSL_OK, d0))); [intros s0; reflexivity|].
          unfold arm_regsSAU.
          eapply (sau23_s5 _ RNG7 m7 FR7 fc7).
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          eapply (post23 F FB RNG RNG7 d d7 s7' m m7 sv hw7 _ _ DSL_OK 39);
            [exact FK07| exact S7| exact FRM7| unfold DSL_OK; lia| exact PR07| exact RM7| lia].
        *
          destruct ODC as (RCN & hw4 & S4).
          eapply implMDA_bindD23.
          { eapply (NOTE23 F FB RNG4 d d4 s4 m4 sv hw4 rcv q pv); [exact CTX| exact S4| exact RM4| exact RCR| exact FRM4]. }
          cbv beta. intros [] d6 s6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold nt_post23 in PO6.
          destruct PO6 as (FK6 & y0 & fc6 & m6 & hw6 & RT6 & FRM6 & S6 & PR6 & RM6).
          destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FK6) as FK06.
          pose proof (presFA_trans23 _ _ _ _ _ PR04 PR6) as PR06.
          pose proof S6 as (c6 & FPA6 & MC6 & (_ & N6) & _).
          cbv beta iota.
          apply (implMDA_run23 RNG6 _ (fun d0 : DS => (DSL_LIBERR, d0))); [intros s0; reflexivity|].
          unfold arm_regsSAU.
          eapply (sau23_s4 _ RNG6 (ac_s1 F) rcv q hw6 m6 FR6 fc6);
            [exact RCR| exact S0| exact SB| exact S8| exact (minvc_meminv23 _ _ _ _ _ _ MC6)| exact N6
            | exact (rng_hn23 F FB sv RNG6 CTX FPA6) | | intros RZ; exfalso; apply RCN; exact RZ].
          intros _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          eapply (post23 F FB RNG RNG6 d d6 s6 m m6 sv hw6 _ _ DSL_LIBERR 24);
            [exact FK06| exact S6| exact FRM6| unfold DSL_LIBERR; lia| exact PR06| exact RM6| lia].
      +
        destruct RES3 as (-> & S3).
        apply implMDA_prefix23. unfold arm_regsSAU.
        eapply (sau23_s2 _ RNG3 pv 0 m3 FR3 fc3); [lia| | intros X; exfalso; lia].
        intros _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        apply (implMDA_run23 RNG3 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        eapply (post23 F FB RNG RNG3 d d3 s3 m m3 sv hw2 _ _ DSL_SKIP 21);
          [exact FK03| exact S3| exact FRM3| unfold DSL_SKIP; lia| exact PR03| exact RM3| lia].
  Qed.
End Arm23SAU.
