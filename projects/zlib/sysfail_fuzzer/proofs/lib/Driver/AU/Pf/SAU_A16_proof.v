(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A16_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_A16.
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
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma mf_arm_frame16 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.
 
Lemma mf_hstore16 : forall k (d0 d : DS) hs, mfSA k d0 d -> mfSA k d0 (sd_h d hs).
Proof. intros k d0 d hs M. destruct M. destruct d. constructor; cbn in *; assumption. Qed.
Lemma mf_mono16 : forall k k' (d0 d : DS), mfSA k d0 d -> k <= k' -> mfSA k' d0 d.
Proof. intros k k' d0 d M K. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_monoA k k' d0 d M K). Qed.

Section Arm16SA.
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

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

   
  Definition mWI16 : MDA (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf dmA dfA psa_so set_so_psa.
  Definition mST16 : MDA (list Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD (St:=PStateA) (ptr:=aptrA) SC_DICT K_RAW.
  Definition mISD16 (ist : inflate_state) (z : zstrm) (dc : list Z) : MDA (inflate_state * ZRet) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (T:=zt) (H:=zobj) dmA dfA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc).
  Definition mNT16 (n rcv : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "inf_setdict n="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ rcv
         ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl).
  Definition mMSG16 (z : zstrm) : MDA unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa z.
   
  Definition hst16 (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (d : DS) : DS :=
    sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}).

   
  Definition ctx16 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SAU_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st16c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Definition st16 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st16c F FB RNG d s m c sv.
   
  Definition room16 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSAU d0 /\ mfSA k d0 d.
   
  Definition ret16 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAUS).
   
  Definition src16 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N
    /\ nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.

   
  Definition wi_post16 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret16 F FB (wz 2) SAU16_RET_WI (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st16c F FB RNG' d' s' m' c' sv /\ dinv d'
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room16 d 21 d'
         /\ match w with
            | None => pv = 0
            | Some (slot, hnv, z, ist) => src16 d' c' slot hnv z ist pv
            end.
  Definition st_post16 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (slot : N) (hnv : Z)
      (z : zstrm) (ist : inflate_state) (pv sdict : Z) (s8 s9 s10 s11 : word)
      (inb : list Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret16 F FB (wz 2) SAU16_RET_STAGE (wz (zlength inb)) (wz pv) (wz SAU16_SDBASE) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st16c F FB RNG' d' s' m' c' sv /\ dinv d'
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room16 d0 21 d'
         /\ src16 d' c' slot hnv z ist pv
         /\ zlength inb <= 32768 /\ Forall (fun b => 0 <= b < 256) inb
         /\ rw_cells psegsAUS m' AddrAUS.d_sc_dict [C8 (wz sdict)] /\ bytes_at psegsAUS m' sdict (to_bytes inb).
  Definition isd_post16 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (slot : N) (hnv : Z)
      (pv n : Z) (s8 s9 s10 s11 : word)
      (r : (inflate_state * ZRet) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ist', zr) := res in
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret16 F FB (wz n) SAU16_RET_ISD (wz (zr_rc zr)) (wz pv) (wz SAU16_SDBASE) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
         /\ st16c F FB RNG' (hst16 slot hnv (zr_strm zr) ist' d') s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room16 d0 23 d'
         /\ src16 (hst16 slot hnv (zr_strm zr) ist' d') c' slot hnv (zr_strm zr) ist' pv.
  Definition nt_post16 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (slot : N) (hnv : Z)
      (z : zstrm) (ist : inflate_state) (pv n rcv : Z) (s8 s9 s10 s11 : word)
      (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret16 F FB (wz n) SAU16_RET_NOTE a0 (wz pv) (wz rcv) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st16c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room16 d0 24 d'
         /\ src16 d' c' slot hnv z ist pv.
  Definition msg_post16 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (pv n rcv : Z)
      (s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret16 F FB (wz n) SAU16_RET_MSG a0 (wz pv) (wz rcv) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st16 F FB RNG' d' s' m' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room16 d0 25 d'.

   
  Hypothesis Z16SA : zstepS 16%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_setdict dmA dfA psa_so set_so_psa.

   
  Definition WI16_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx16 F FB sv -> st16 F FB RNG d s m sv -> dinv d -> room16 d 0 d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mWI16 d) s
      (fun r s' RNG' ms' => wi_post16 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SAU16_RET_WI) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0)
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS)).
  Hypothesis WI16 : WI16_stmt.

   
  Definition STAGE16_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv sdict : Z)
      (t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx16 F FB sv -> st16c F FB RNG d s m c sv -> dinv d -> room16 d0 21 d -> frm0 fc ->
    src16 d c slot hnv z ist pv -> rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz sdict)] -> 0 < sdict < 2^64 ->
    AddrAUS.img_hi <= sdict -> sdict + 32768 <= ac_lo F ->
    implMDA RNG (mST16 d) s
      (fun r s' RNG' ms' => st_post16 F FB RNG d0 m sv slot hnv z ist pv sdict s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SAU16_RET_STAGE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz sdict)
             (wz 32768) (wz 1) a4 a5 a6 a7 (wz pv) (wz SAU16_SDBASE) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_stage_bytes) fc None m (seg_rom psegsAUS)).
  Hypothesis STAGE16 : STAGE16_stmt.

   
  Definition ISD16_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv sdict : Z) (inb : list Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx16 F FB sv -> st16c F FB RNG d s m c sv -> dinv d -> room16 d0 21 d -> frm0 fc ->
    src16 d c slot hnv z ist pv -> rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz sdict)] -> 0 < sdict < 2^64 ->
    AddrAUS.img_hi <= sdict -> sdict + 32768 <= ac_lo F ->
    zlength inb <= 32768 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegsAUS m sdict (to_bytes inb) ->
    implMDA RNG (mISD16 ist z inb d) s
      (fun r s' RNG' ms' => isd_post16 F FB RNG d0 m sv slot hnv pv (zlength inb) s8 s9 s10 s11 r s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (zlength inb)) (wz SAU16_RET_ISD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz sdict)
             (wz (zlength inb)) a3 a4 a5 a6 a7 (wz pv) (wz SAU16_SDBASE) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_inflateSetDictionary) fc None m (seg_rom psegsAUS)).
  Hypothesis ISD16 : ISD16_stmt.

   
  Definition NOTE16_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv n rcv : Z)
      (t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx16 F FB sv -> st16c F FB RNG d s m c sv -> room16 d0 23 d -> frm0 fc ->
    src16 d c slot hnv z ist pv -> 0 <= n <= 32768 -> -2^31 <= rcv < 2^31 ->
    implMDA RNG (mNT16 n rcv d) s
      (fun r s' RNG' ms' => nt_post16 F FB RNG d0 m sv slot hnv z ist pv n rcv s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz n) (wz SAU16_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SAU16_FMT)
             (wz n) (wz rcv) a4 a5 a6 a7 (wz pv) (wz rcv) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
  Hypothesis NOTE16 : NOTE16_stmt.

   
  Definition MSG16_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv n rcv : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx16 F FB sv -> st16c F FB RNG d s m c sv -> room16 d0 24 d -> frm0 fc ->
    src16 d c slot hnv z ist pv ->
    implMDA RNG (mMSG16 z d) s
      (fun r s' RNG' ms' => msg_post16 F FB RNG d0 m sv pv n rcv s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz n) (wz SAU16_RET_MSG) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz pv)
             a2 a3 a4 a5 a6 a7 (wz pv) (wz rcv) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_note_msg) fc None m (seg_rom psegsAUS)).
  Hypothesis MSG16 : MSG16_stmt.

   
  Hypothesis XKLOC16 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.LOCALE_OK_SAU m.

   
  Lemma implMDA_bindD16 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run16 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix16 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.

   
  Lemma presFA_trans16 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma minvc_meminv16 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAUS m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    exact MEMI.
  Qed.
   
  Lemma sdict16 : forall F RNG d s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    zt_dict_ok (d_t d) = true
    /\ exists sdict, rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz sdict)] /\ 0 < sdict < 2^64
       /\ AddrAUS.img_hi <= sdict /\ sdict + 32768 <= ac_lo F.
  Proof.
    intros F RNG d s m c ASITE MI. apply MemInvAc_iff in MI. destruct MI as (LA & LBL & errv & MO).
    pose proof ASITE as (_ & ALO & _).
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _).
    destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                     & C1 & C2 & C3 & C4 & B1 & B2 & B3).
    split; [exact T3|]. exists (A3 + 16). split; [exact C3|].
    assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    eapply blkA_range in IN3; [| exact HP].
    destruct IN3 as (ABK & SZ & TOP).
    cbn [ab3_addr ab3_size fst snd] in ABK, SZ, TOP.
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
      in ABK.
    destruct ABK as [[L0 _]|[L0 _]];
      match type of L0 with ?c0 <= _ =>
        assert (0 < c0) by (apply Z.ltb_lt; vm_compute; reflexivity);
        assert (AddrAUS.img_hi <= c0) by (apply Z.leb_le; vm_compute; reflexivity) end;
      first [ (split; [lia| split; [lia| lia]]) ].
  Qed.

   
  Lemma post16 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st16 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> room16 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSAU librep hp AI F FB 16%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSAU F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SAU_DEPI) fcx None mx (seg_rom psegsAUS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx) FRMx RC PRx (_ & _ & MFx) K.
    split; [exact FK|]. unfold arm_postSAU.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame16 k d dx MFx K).
  Qed.

   
  Theorem SAU_A16_proof :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg.SAU_A16.SAU_A16_stmt
      RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg.SAU_A16.SAU_A16_stmt, arm_stmtSAUx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 s7 s8 s9 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 16%N d) with (zstepS 16%N d).
    rewrite Z16SA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_setdict.
    rewrite <- sa16_entry_arm.
    assert (CTX : ctx16 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    assert (RM0 : room16 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE))). }
    assert (S0 : st16 F FB RNG d s m sv).
    { destruct MI as (c0 & MC0). exists c0. split; [exact FPA|]. split; [exact MC0|].
      split; [exists lo, mid; exact DF| exact DK]. }
     
    apply implMDA_prefix16. unfold arm_regsSAU.
    eapply (sa16_s0 _ RNG (V_A F) m FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD16.
    { eapply (WI16 F FB RNG d s m sv); [exact CTX| exact S0| exact DI| exact RM0| exact XK| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wi_post16 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & DI2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    pose proof S2 as (FPA2 & MC2 & _ & _).
    destruct (sdict16 _ _ _ _ _ _ (actx_site_pushA F FB AOK BK) MC2) as (TD2 & sdict & SDC2 & SDR2 & SDI2 & SDL2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    pose proof FPA2 as (_ & _ & RIMG2 & _).
     
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind RNG2 _ (fun d0 : DS => (d_t d0, d0)));
      [intros s0; reflexivity|].
    cbn [fst snd].
     
    apply implMDA_prefix16. unfold arm_regsSAU.
    eapply (sa16_s1 _ RNG2 (V_A F) pv sdict m2 FR2 fc2);
      [ exact PVR | lia | exact (minvc_meminv16 _ _ _ _ _ _ MC2) | exact SDC2 | exact RIMG2 | | | ].
    -  
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run16 RNG2 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post16 F FB RNG RNG2 d d2 s2 m m2 sv _ _ DSL_SKIP 21);
        [exact FK2| exists c2; exact S2| exact FRM2| unfold DSL_SKIP; lia| exact PR2| exact RM2| lia].
    -  
      intros _ SZ. exfalso. lia.
    -  
      intros PNZ _. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      rewrite TD2. cbn [negb].
      eapply implMDA_bindD16.
      { eapply (STAGE16 F FB RNG2 d d2 s2 m2 c2 sv slot hnv z ist pv sdict);
          [exact CTX| exact S2| exact DI2| exact RM2| exact FRM2| exact WRES| exact SDC2| exact SDR2| exact SDI2| exact SDL2]. }
      cbv beta. intros inb d3 s3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold st_post16 in PO3.
      destruct PO3 as (FK3 & fc3 & m3 & c3 & RT3 & FRM3 & S3 & DI3 & PR3 & RM3 & SRC3 & ILEN & IBY & SDC3 & DICTB3).
      destruct RT3 as (ra3 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR3 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK3) as FK03.
      pose proof (presFA_trans16 _ _ _ _ _ PR2 PR3) as PR03.
      pose proof S3 as (FPA3 & MC3 & _ & _).
      pose proof FPA3 as (_ & _ & RIMG3 & _).
      assert (NR : 0 <= zlength inb <= 32768) by (split; [unfold zlength; lia| exact ILEN]).
       
      apply implMDA_prefix16. unfold arm_regsSAU.
      eapply (sa16_s2 _ RNG3 (V_A F) pv sdict (zlength inb) m3 FR3 fc3);
        [ exact PVR | lia | exact NR | exact (minvc_meminv16 _ _ _ _ _ _ MC3) | exact SDC3 | exact RIMG3 | ].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD16.
      { eapply (ISD16 F FB RNG3 d d3 s3 m3 c3 sv slot hnv z ist pv sdict inb);
          [exact CTX| exact S3| exact DI3| exact RM3| exact FRM3| exact SRC3| exact SDC3| exact SDR2| exact SDI2| exact SDL2
          | exact ILEN| exact IBY| exact DICTB3]. }
      cbv beta. intros [ist' zr] d4 s4 RNG4 ms4 PO4. unfold isd_post16 in PO4. cbv beta iota zeta in PO4.
      destruct PO4 as (FK4 & fc4 & m4 & c4 & RT4 & FRM4 & RCR & S4 & PR4 & RM4 & SRC5).
      destruct RT4 as (ra4 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR4 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK03 FK4) as FK04.
      pose proof (presFA_trans16 _ _ _ _ _ PR03 PR4) as PR04.
      cbv beta iota zeta.
       
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind RNG4 _
               (fun d0 : DS => (tt, hst16 slot hnv (zr_strm zr) ist' d0)));
        [intros s0; reflexivity|].
      cbn [fst snd].
      assert (RM5 : room16 d 23 (hst16 slot hnv (zr_strm zr) ist' d4))
        by (destruct RM4 as (X1 & X2 & X3); exact (conj X1 (conj X2 (mf_hstore16 _ _ _ _ X3)))).
       
      apply implMDA_prefix16. unfold arm_regsSAU.
      eapply (sa16_s3 _ RNG4 (V_A F) (wz (zlength inb)) (wz (zr_rc zr)) m4 FR4 fc4).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD16.
      { eapply (NOTE16 F FB RNG4 d (hst16 slot hnv (zr_strm zr) ist' d4) s4 m4 c4 sv slot hnv (zr_strm zr) ist' pv
                  (zlength inb) (zr_rc zr));
          [exact CTX| exact S4| exact RM5| exact FRM4| exact SRC5| exact NR| exact RCR]. }
      cbv beta. intros [] d6 s6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold nt_post16 in PO6.
      destruct PO6 as (FK6 & y0 & fc6 & m6 & c6 & RT6 & FRM6 & S6 & PR6 & RM6 & SRC6).
      destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FK6) as FK06.
      pose proof (presFA_trans16 _ _ _ _ _ PR04 PR6) as PR06.
       
      apply implMDA_prefix16. unfold arm_regsSAU.
      eapply (sa16_s4 _ RNG6 (V_A F) (wz pv) m6 FR6 fc6).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD16.
      { eapply (MSG16 F FB RNG6 d d6 s6 m6 c6 sv slot hnv (zr_strm zr) ist' pv (zlength inb) (zr_rc zr));
          [exact CTX| exact S6| exact RM6| exact FRM6| exact SRC6]. }
      cbv beta. intros [] d7 s7' RNG7 ms7 PO7. cbn [fst snd] in PO7. unfold msg_post16 in PO7.
      destruct PO7 as (FK7 & y7 & fc7 & m7 & RT7 & FRM7 & S7 & PR7 & RM7).
      destruct RT7 as (ra7 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR7 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK7) as FK07.
      pose proof (presFA_trans16 _ _ _ _ _ PR06 PR7) as PR07.
       
      apply (implMDA_run16 RNG7 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ (zr_rc zr), d0)));
        [intros s0; reflexivity|].
      unfold arm_regsSAU.
      eapply (sa16_s5 _ RNG7 (zr_rc zr) m7 FR7 fc7); [exact RCR|].
      replace (if zr_rc zr =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ (zr_rc zr))
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ; reflexivity).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post16 F FB RNG RNG7 d d7 s7' m m7 sv _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ (zr_rc zr)) 25);
        [ exact FK07| exact S7| exact FRM7
        | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ;
          match goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbv [DSL_OK DSL_LIBERR]; lia
        | exact PR07| exact RM7| lia].
  Unshelve. all:exact (wz 0).
  Qed.
End Arm16SA.
