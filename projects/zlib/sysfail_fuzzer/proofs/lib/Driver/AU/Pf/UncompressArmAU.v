(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS ZHooksS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import UncompressWalkAU.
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

 
Lemma mf_arm_frame02 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

 
Lemma rc_exit02 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.b2z (0 <? rcv mod 2^64) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv.
Proof.
  intros rcv R. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR.
  destruct (Z.eqb_spec rcv 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcv mod 2^64).
  { pose proof (Z.mod_pos_bound rcv (2^64) ltac:(lia)) as B. pose proof (Z.div_mod rcv (2^64) ltac:(lia)) as D.
    set (q := rcv / 2^64) in *. set (r := rcv mod 2^64) in *. clearbody q r. lia. }
  apply Z.ltb_lt in P. rewrite P. reflexivity.
Qed.
Lemma mod64_zero02 : forall r, -2^31 <= r < 2^31 -> r mod 2^64 = 0 -> r = 0.
Proof.
  intros r R E. pose proof (Z.div_mod r (2^64) ltac:(lia)) as D. rewrite E in D.
  set (q := r / 2^64) in *. clearbody q. lia.
Qed.
Lemma rc_range02 : forall rcv, 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv <= 2.
Proof. intros rcv. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. destruct (rcv =? 0); lia. Qed.

 
Local Ltac norm_cond02 :=
  lazymatch goal with |- context [((?r =? ?z) && (?l <=? ?c))%bool] =>
    let Z0 := fresh "Z0" in let C0 := fresh "C0" in
    assert (Z0 : z = 0) by (vm_compute; reflexivity);
    assert (C0 : c = 16384) by (vm_compute; reflexivity);
    try rewrite Z0; try rewrite C0; clear Z0 C0
  end.

Section Arm02SA.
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
   
  Variable LIVE02 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> Prop.
  Variable IN02 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> list Z -> Prop.
  Variable OUT02 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> Z -> list Z -> Z -> Prop.

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

   
  Definition mST02 : MDA (list Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD (St:=PStateA) (ptr:=aptrA) SC_IN
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF.
  Definition mBD02 : MDA N := DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz SC_OUT.
  Definition mFL02 : MDA bool := DslPrimD.dsl_flag.
  Definition mZC02 (dlen : Z) (inb : list Z) : MDA (Z * list Z * Z * Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC dmA dfA ZHooksD.req_zc ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)).
  Definition unc_line02 (two : bool) (n used rcv : Z) : list Z :=
    DslBytes.s "uncompress two="%string ++ sdecZ (if two then 1 else 0) ++ DslBytes.s " in="%string ++ udecZ n
      ++ DslBytes.s " used="%string ++ udecZ used ++ DslBytes.s " rc="%string ++ sdecZ rcv
      ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl.
  Definition mNT02 (two : bool) (n used rcv : Z) : MDA unit := znote psa_so set_so_psa (unc_line02 two n used rcv).
  Definition mRP02 (rcv : Z) (out : list Z) : MDA unit := zreport psa_so set_so_psa (DslBytes.s "  out"%string) rcv out.
  Definition mKP02 (out : list Z) : MDA unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD dmA dfA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW out.

   
  Definition ctx02 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SAU_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
   
  Definition st02 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvA librep hp AI (arm_ctxA F FB) RNG d s m /\ (exists lo mid : list byte, dframeA F FB lo mid sv m)
    /\ dfkA FB m.
   
  Definition room02 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSAU d0 /\ mfSA k d0 d /\ dinv d.
  

  Definition cells02 (F : actxA) (FB : Z) (RNG : footprint) (m : mem) (ai ao : Z) (wdl wsl : word) (b44 b48 : bv 8) : Prop :=
    mem_inv psegsAUS m /\ 0 < ai < 2^64 /\ 0 < ao < 2^64
    /\ rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz ai)] /\ rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz ao)]
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ 0 <= FB < 2^47 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2^64
    /\ rw_cells psegsAUS m (FB + 352) [C8 wdl] /\ rw_cells psegsAUS m (FB + 384) [C8 wsl]
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (FB + 352) 8
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (FB + 384) 8
    /\ rw_cells psegsAUS m (shadow_of FB + 44) [C1 b44] /\ rw_cells psegsAUS m (shadow_of FB + 48) [C1 b48]
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of FB + 44) 1
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of FB + 48) 1.
   
  Definition ret02 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAUS).
  

  Definition live_post02 (F : actxA) (FB : Z) (d0 : DS) (RNG : footprint) (m : mem) (k : Z) (RET : Z)
      (rcw s6 s7 s8 s9 s10 s11 : word) (ai ao : Z)
      (L : footprint -> DS -> PStateA -> mem -> Prop) (P : Z -> word -> word -> Prop)
      (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : Z) (fc' : bv 32) (m' : mem) (wdl wsl : word),
         ret02 F FB rcw RET (wz a0) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ 0 <= a0 < 2^64 /\ L RNG' d' s' m'
         /\ cells02 F FB RNG' m' ai ao wdl wsl (Z_to_bv 8 0) (Z_to_bv 8 0)
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room02 d0 k d'
         /\ P a0 wdl wsl.
  

  Definition unc_post02 (F : actxA) (FB : Z) (d0 : DS) (RNG : footprint) (m : mem) (sv : list word) (RET : Z)
      (s7 s8 s9 s10 s11 : word) (ai ao : Z) (two : bool) (n : Z)
      (r : Z * list Z * Z * Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(rcv, out, dl', sl') := r in
    live_post02 F FB d0 RNG m 32 RET (wz (FB + 352)) (wz (FB + 384)) s7 s8 s9 s10 s11 ai ao
      (fun RNG1 d1 s1 m1 => OUT02 F FB RNG1 d1 s1 m1 sv rcv out dl')
      (fun a0 wdl wsl => -2^31 <= rcv < 2^31 /\ a0 = rcv mod 2^64 /\ 0 <= dl' < 2^64 /\ wdl = wz dl'
                         /\ 0 <= (if two then sl' else n) < 2^64 /\ wsl = wz (if two then sl' else n))
      d' s' RNG' ms'.

   
  Hypothesis Z2S : zstepS 2%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress dmA dfA psa_so set_so_psa.

  

  Hypothesis SH0_02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word),
    ctx02 F FB sv -> st02 F FB RNG d s m sv ->
    zt_in_ok (d_t d) = true /\ zt_out_ok (d_t d) = true /\
    exists (ai ao : Z) (wdl wsl : word) (b44 b48 : bv 8),
      cells02 F FB RNG m ai ao wdl wsl b44 b48
      /\ forall m1 : mem, munch [(shadow_of FB + 44, shadow_of FB + 45); (shadow_of FB + 48, shadow_of FB + 49)] m m1 ->
           wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
           rw_cells psegsAUS m1 (shadow_of FB + 44) [C1 (Z_to_bv 8 0)] -> rw_cells psegsAUS m1 (shadow_of FB + 48) [C1 (Z_to_bv 8 0)] ->
           LIVE02 F FB RNG d s m1 sv /\ cells02 F FB RNG m1 ai ao wdl wsl (Z_to_bv 8 0) (Z_to_bv 8 0)
           /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.

   
  Hypothesis STAGE02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (ai ao : Z) (wdl wsl : word) (t0 t1 t2 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx02 F FB sv -> LIVE02 F FB RNG d s m sv -> cells02 F FB RNG m ai ao wdl wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    room02 d0 0 d -> frm0 fc ->
    implMDA RNG (mST02 d) s
      (fun r s' RNG' ms' => live_post02 F FB d0 RNG m 8 SA2_RET_STAGE (wz (FB + 352)) (wz (FB + 384)) s7 s8 s9 s10 s11 ai ao
                              (fun RNG1 d1 s1 m1 => IN02 F FB RNG1 d1 s1 m1 sv (fst r)) (fun a0 _ _ => a0 = zlength (fst r))
                              (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 352)) (wz SA2_RET_STAGE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz ai)
             (wz 8192) (wz 2) a4 a5 a6 a7 (wz (FB + 384)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_stage_bytes) fc None m (seg_rom psegsAUS)).

   
  Hypothesis BOUNDED02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (inb : list Z) (ai ao : Z) (wdl wsl : word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx02 F FB sv -> IN02 F FB RNG d s m sv inb -> cells02 F FB RNG m ai ao wdl wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    room02 d0 8 d -> frm0 fc ->
    implMDA RNG (mBD02 d) s
      (fun r s' RNG' ms' => live_post02 F FB d0 RNG m 8 SA2_RET_BOUNDED (wz (FB + 352)) (wz (FB + 384)) s7 s8 s9 s10 s11 ai ao
                              (fun RNG1 d1 s1 m1 => IN02 F FB RNG1 d1 s1 m1 sv inb)
                              (fun a0 _ _ => a0 <= 16384 /\ Z.of_N (fst r) = a0)
                              (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 352)) (wz SA2_RET_BOUNDED) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 16384) a2 a3 a4 a5 a6 a7
             (wz (FB + 384)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)).

   
  Hypothesis STORE02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (inb : list Z) (ai ao : Z) (wdl wsl : word) (m' : mem) (x y : word),
    IN02 F FB RNG d s m sv inb -> cells02 F FB RNG m ai ao wdl wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    munch [(FB + 352, FB + 360); (FB + 384, FB + 392)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    rw_cells psegsAUS m' (FB + 352) [C8 x] -> rw_cells psegsAUS m' (FB + 384) [C8 y] ->
    IN02 F FB RNG d s m' sv inb /\ cells02 F FB RNG m' ai ao x y (Z_to_bv 8 0) (Z_to_bv 8 0)
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.

   
  Hypothesis FLAG02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (inb : list Z) (ai ao : Z) (wdl wsl : word)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx02 F FB sv -> IN02 F FB RNG d s m sv inb -> cells02 F FB RNG m ai ao wdl wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    room02 d0 8 d -> frm0 fc ->
    implMDA RNG (mFL02 d) s
      (fun r s' RNG' ms' => live_post02 F FB d0 RNG m 8 SA2_RET_FLAG (wz (FB + 352)) (wz (FB + 384)) s7 s8 s9 s10 s11 ai ao
                              (fun RNG1 d1 s1 m1 => IN02 F FB RNG1 d1 s1 m1 sv inb)
                              (fun a0 wdl' wsl' => a0 = Z.b2z (fst r) /\ wdl' = wdl /\ wsl' = wsl)
                              (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 352)) (wz SA2_RET_FLAG) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             (wz (FB + 384)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_flag) fc None m (seg_rom psegsAUS)).

   
  Hypothesis UNC2_02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (inb : list Z) (ai ao dl : Z) (two : bool)
      (t0 t1 t2 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    two = true -> ctx02 F FB sv -> IN02 F FB RNG d s m sv inb ->
    cells02 F FB RNG m ai ao (wz dl) (wz (zlength inb)) (Z_to_bv 8 0) (Z_to_bv 8 0) -> 0 <= dl <= 16384 ->
    room02 d0 8 d -> frm0 fc ->
    implMDA RNG (mZC02 dl inb d) s
      (fun r s' RNG' ms' => unc_post02 F FB d0 RNG m sv SA2_RET_UNC2 s7 s8 s9 s10 s11 ai ao two (zlength inb) (fst r) (snd r)
                              s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 352)) (wz SA2_RET_UNC2) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ao) (wz (FB + 352))
             (wz ai) (wz (FB + 384)) a4 a5 a6 a7 (wz (FB + 384)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_uncompress2) fc None m (seg_rom psegsAUS)).

   
  Hypothesis UNC_02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (inb : list Z) (ai ao dl : Z) (two : bool)
      (t0 t1 t2 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    two = false -> ctx02 F FB sv -> IN02 F FB RNG d s m sv inb ->
    cells02 F FB RNG m ai ao (wz dl) (wz (zlength inb)) (Z_to_bv 8 0) (Z_to_bv 8 0) -> 0 <= dl <= 16384 ->
    room02 d0 8 d -> frm0 fc ->
    implMDA RNG (mZC02 dl inb d) s
      (fun r s' RNG' ms' => unc_post02 F FB d0 RNG m sv SA2_J s7 s8 s9 s10 s11 ai ao two (zlength inb) (fst r) (snd r)
                              s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 352)) (wz SA2_J) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ao) (wz (FB + 352))
             (wz ai) (wz (zlength inb)) a4 a5 a6 a7 (wz (FB + 384)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_uncompress) fc None m (seg_rom psegsAUS)).

   
  Hypothesis NOTE02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (rcv : Z) (out : list Z) (dl' : Z) (ai ao : Z) (wsl : word) (two : bool) (n used rcz : Z)
      (t0 t1 t2 a6 a7 s7 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx02 F FB sv -> OUT02 F FB RNG d s m sv rcv out dl' ->
    cells02 F FB RNG m ai ao (wz dl') wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    room02 d0 32 d -> -2^31 <= rcv < 2^31 -> rcz = rcv mod 2^64 -> 0 <= n < 2^64 -> 0 <= used < 2^64 -> frm0 fc ->
    implMDA RNG (mNT02 two n used rcv d) s
      (fun r s' RNG' ms' => live_post02 F FB d0 RNG m 33 SA2_RET_NOTE (wz (FB + 352)) (wz (FB + 384)) s7 (wz rcz) s9 s10 s11
                              ai ao (fun RNG1 d1 s1 m1 => OUT02 F FB RNG1 d1 s1 m1 sv rcv out dl')
                              (fun _ wdl' _ => wdl' = wz dl') (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 352)) (wz SA2_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA2_FMT)
             (wz (Z.b2z two)) (wz n) (wz used) (wz rcz) a6 a7 (wz (FB + 384)) s7 (wz rcz) s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).

   
  Hypothesis REPORT02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (rcv : Z) (out : list Z) (dl' : Z) (ai ao : Z) (wsl : word)
      (t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx02 F FB sv -> OUT02 F FB RNG d s m sv rcv out dl' ->
    cells02 F FB RNG m ai ao (wz dl') wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    room02 d0 33 d -> rcv = 0 -> 0 <= dl' <= 16384 -> frm0 fc ->
    implMDA RNG (mRP02 rcv out d) s
      (fun r s' RNG' ms' => live_post02 F FB d0 RNG m 34 SA2_RET_REP (wz (FB + 352)) s6 s7 s8 s9 s10 s11 ai ao
                              (fun RNG1 d1 s1 m1 => OUT02 F FB RNG1 d1 s1 m1 sv rcv out dl')
                              (fun _ wdl' _ => wdl' = wz dl') (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 352)) (wz SA2_RET_REP) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA2_RFMT)
             (wz 0) (wz ao) (wz dl') a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_report) fc None m (seg_rom psegsAUS)).

   
  Hypothesis KEEP02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (rcv : Z) (out : list Z) (dl' : Z) (ai ao : Z) (wsl : word)
      (t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx02 F FB sv -> OUT02 F FB RNG d s m sv rcv out dl' ->
    cells02 F FB RNG m ai ao (wz dl') wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    room02 d0 34 d -> rcv = 0 -> 0 <= dl' <= 16384 -> frm0 fc ->
    implMDA RNG (mKP02 out d) s
      (fun r s' RNG' ms' => live_post02 F FB d0 RNG m 64 SA2_TAIL (wz (FB + 352)) s6 s7 s8 s9 s10 s11 ai ao
                              (fun RNG1 d1 s1 m1 => OUT02 F FB RNG1 d1 s1 m1 sv rcv out dl')
                              (fun _ _ _ => True) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 352)) (wz SA2_TAIL) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 1)
             (wz ao) (wz dl') a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_keep) fc None m (seg_rom psegsAUS)).

   
  Hypothesis SH13_02 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (rcv : Z) (out : list Z) (dl' : Z) (ai ao : Z) (wdl wsl : word) (m' : mem),
    ctx02 F FB sv -> OUT02 F FB RNG d s m sv rcv out dl' ->
    cells02 F FB RNG m ai ao wdl wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    munch [(shadow_of FB + 44, shadow_of FB + 45); (shadow_of FB + 48, shadow_of FB + 49)] m m' -> wmono psegsAUS m m' ->
    mem_inv psegsAUS m' ->
    rw_cells psegsAUS m' (shadow_of FB + 44) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegsAUS m' (shadow_of FB + 48) [C1 (Z_to_bv 8 (-8))] ->
    st02 F FB RNG d s m' sv /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.

   
  Lemma implMDA_bindD02 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run02 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix02 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
   
  Lemma implMDA_pure_bindD02 : forall {A B} RNG (ma : MDA A) (k : A -> MDA B) (a : A) (d : DS) s Q ms,
    (forall s0, ma d s0 = mret (a, d) s0) -> implMDA RNG (k a d) s Q ms -> implMDA RNG (bindD ma k d) s Q ms.
  Proof.
    intros A B RNG ma k a d s Q ms RUN H.
    eapply implMDA_bindD02 with (Q1 := fun p s' RNG' ms' => p = (a, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms).
    - apply (implMDA_run02 RNG ma (fun _ : DS => (a, d)) d s); [exact RUN|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. repeat split.
    - intros a' d' s' RNG' ms' (E & -> & -> & ->). inversion E; subst. exact H.
  Qed.
  Lemma presFA_trans02 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.

   
  Lemma tail02 : forall (F : actxA) (FB : Z) (RNG RNGt : footprint) (d dt : DS) (st : PStateA) (m mt : mem) (sv : list word)
      (rcv : Z) (out : list Z) (dl' : Z) (ai ao : Z) (wdl wsl : word) (rcz k : Z)
      (rcw ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (FRt : bvmap 5 word) (fct : bv 32),
    ctx02 F FB sv -> fpk (ac_L F) RNG RNGt -> OUT02 F FB RNGt dt st mt sv rcv out dl' ->
    cells02 F FB RNGt mt ai ao wdl wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mt -> room02 d k dt -> 0 <= k <= 64 -> frm0 fct ->
    0 <= rcz < 2^64 -> Z.b2z (0 <? rcz) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNGt
      (fun ms' => fpk (ac_L F) RNG RNGt
                  /\ arm_postSAU librep hp AI F FB 2%N d m sv (wz (ac_gp F)) (wz RATP_A)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, dt) st RNGt ms')
      (MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 (wz rcz) s9 s10 s11
             t3 t4 t5 t6)
          FRt (wz SA2_TAIL) fct None mt (seg_rom psegsAUS)).
  Proof.
    intros until fct. intros CTX FK OUT C PR RM K FRM RCZ RCE.
    pose proof C as (MEM & _ & _ & _ & _ & _ & FB47 & FB8 & SF0 & SF64 & _ & _ & _ & _ & C44 & C48 & R44 & R48).
    unfold arm_regsSAU.
    eapply (sa2_s12 _ RNGt rcz mt FRt fct); [exact RCZ|].
    eapply (sa2_s13 _ RNGt (shadow_of FB) (Z_to_bv 8 0) (Z_to_bv 8 0) mt FRt fct);
      [exact SF0| exact SF64| exact MEM| exact C44| exact C48| exact R44| exact R48|].
    intros mx MUx WMx MIx D44 D48 y10. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (SH13_02 F FB RNGt dt st mt sv rcv out dl' ai ao wdl wsl mx CTX OUT C MUx WMx MIx D44 D48) as (STx & PRx).
    destruct STx as (FPx & MCx & (lo' & mid' & DFx) & DKx).
    cbv beta. rewrite RCE.
    split; [exact FK|]. unfold arm_postSAU.
    exists ra, t0, t1, t2, y10, a1, a2, a3, a4, a5, a6, a7, s6, s7, (wz rcz), s9, s10, s11, t3, t4, t5, t6, FRt, fct, mx, lo', mid'.
    split; [reflexivity|]. split; [exact FRM|]. split; [apply rc_range02|].
    split; [exact MCx|]. split; [exact DFx|]. split; [exact DKx|]. split; [exact (presFA_trans02 _ _ _ _ _ PR PRx)|].
    destruct RM as (_ & _ & MF & _). exact (mf_arm_frame02 k d dt MF K).
  Qed.

   
  Theorem SAU_A02_arm :
    arm_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 2%N.
  Proof.
    unfold arm_stmtSAU.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 e7 e8 e9 e10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 2%N d) with (zstepS 2%N d).
    rewrite Z2S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress.
    cbv beta zeta.
    rewrite <- sa2_entry_arm.
    assert (CTX : ctx02 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    assert (ST0 : st02 F FB RNG d s m sv) by exact (conj FPA (conj MI (conj (ex_intro _ lo (ex_intro _ mid DF)) DK))).
    destruct (SH0_02 F FB RNG d s m sv CTX ST0) as (ZTI & ZTO & ai & ao & wdl & wsl & b44 & b48 & C0 & K0).
    assert (RM0 : room02 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
    pose proof C0 as (MEM0 & AIR & AOR & CSI0 & CSO0 & RIMG0 & FB47 & FB8 & SF0 & SF64 & C352_0 & C384_0 & R352_0 & R384_0
                      & C44_0 & C48_0 & R44_0 & R48_0).
     
    apply implMDA_prefix02. unfold arm_regsSAU.
    eapply (sa2_sh0 _ RNG (shadow_of FB) b44 b48 m FR fc);
      [exact SF0| exact SF64| exact MEM0| exact C44_0| exact C48_0| exact R44_0| exact R48_0|].
    intros m1 MU1 WM1 MI1 Z44 Z48. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (K0 m1 MU1 WM1 MI1 Z44 Z48) as (L1 & C1 & PR1).
    pose proof C1 as (MEM1 & _ & _ & CSI1 & CSO1 & RIMG1 & _).
     
    apply (implMDA_pure_bindD02 RNG _ _ (d_t d)); [intros s0; reflexivity|].
    cbv beta. rewrite ZTI, ZTO. cbn [andb negb].
     
    apply implMDA_prefix02.
    eapply (sa2_s0 _ RNG ai m1 FR fc); [lia| exact MEM1| exact CSI1| exact RIMG1| intros X; exfalso; lia|].
    intros _. eapply (sa2_s1 _ RNG ao m1 FR fc); [lia| exact MEM1| exact CSO1| exact RIMG1| intros X; exfalso; lia|].
    intros _. eapply (sa2_s2 _ RNG FB (V_A F) m1 FR fc); [lia|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD02.
    { eapply (STAGE02 F FB RNG d d s m1 sv ai ao wdl wsl); [exact CTX| exact L1| exact C1| exact RM0| exact FRM]. }
    cbv beta. intros inb d2 st2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold live_post02 in PO2.
    destruct PO2 as (FK2 & n & fc2 & m2 & wdl2 & wsl2 & RT2 & FRM2 & NR & IN2 & C2 & PR2 & RM2 & PN). subst n.
    destruct RT2 as (ra2 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR2 & ->).
    pose proof (presFA_trans02 _ _ _ _ _ PR1 PR2) as PR02.
     
    apply implMDA_prefix02. unfold arm_regsSAU.
    eapply (sa2_s3 _ RNG2 m2 FR2 fc2).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD02.
    { eapply (BOUNDED02 F FB RNG2 d d2 st2 m2 sv inb ai ao wdl2 wsl2); [exact CTX| exact IN2| exact C2| exact RM2| exact FRM2]. }
    cbv beta. intros dl d3 st3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold live_post02 in PO3.
    destruct PO3 as (FK3 & u & fc3 & m3 & wdl3 & wsl3 & RT3 & FRM3 & UR & IN3 & C3 & PR3 & RM3 & U65 & DLE).
    destruct RT3 as (ra3 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & FR3 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK3) as FK03.
    pose proof (presFA_trans02 _ _ _ _ _ PR02 PR3) as PR03.
    pose proof C3 as (MEM3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & C352_3 & C384_3 & R352_3 & R384_3 & _).
     
    apply implMDA_prefix02. unfold arm_regsSAU.
    eapply (sa2_s4 _ RNG3 FB (V_A F) u (zlength inb) wdl3 wsl3 m3 FR3 fc3);
      [lia| exact FB8| lia| lia| exact MEM3| exact C352_3| exact C384_3| exact R352_3| exact R384_3|].
    intros m4 MU4 WM4 MI4 D352 D384 y11 y12. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (STORE02 F FB RNG3 d3 st3 m3 sv inb ai ao wdl3 wsl3 m4 _ _ IN3 C3 MU4 WM4 MI4 D352 D384) as (IN4 & C4 & PR4).
    pose proof (presFA_trans02 _ _ _ _ _ PR03 PR4) as PR04.
    eapply implMDA_bindD02.
    { eapply (FLAG02 F FB RNG3 d d3 st3 m4 sv inb ai ao); [exact CTX| exact IN4| exact C4| exact RM3| exact FRM3]. }
    cbv beta. intros two d5 st5 RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold live_post02 in PO5.
    destruct PO5 as (FK5 & fv & fc5 & m5 & wdl5 & wsl5 & RT5 & FRM5 & FVR & IN5 & C5 & PR5 & RM5 & FVE & W5a & W5b).
    subst fv wdl5 wsl5.
    destruct RT5 as (ra5 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & FR5 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK03 FK5) as FK05.
    pose proof (presFA_trans02 _ _ _ _ _ PR04 PR5) as PR05.
    pose proof C5 as (MEM5 & _ & _ & CSI5 & CSO5 & RIMG5 & _).
    assert (DLR : 0 <= Z.of_N dl <= 16384) by (rewrite DLE; lia).
    rewrite <- DLE in C5.
     
    apply implMDA_prefix02. unfold arm_regsSAU.
    eapply (sa2_s5 _ RNG5 ai ao (Z.b2z two) m5 FR5 fc5);
      [lia| lia| exact FVR| exact MEM5| exact CSI5| exact CSO5| exact RIMG5| |].
    -  
      intros F0. assert (E2 : two = false) by (destruct two; [cbn in F0; discriminate F0| reflexivity]).
      eapply (sa2_s8 _ RNG5 m5 FR5 fc5).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD02.
      { eapply (UNC_02 F FB RNG5 d d5 st5 m5 sv inb ai ao (Z.of_N dl) two);
          [exact E2| exact CTX| exact IN5| exact C5| exact DLR| exact RM5| exact FRM5]. }
      cbv beta. intros r6 d6 st6 RNG6 ms6 PO6. destruct r6 as [[[rcv out] dl'] sl']. cbn [fst snd] in PO6.
      unfold unc_post02 in PO6. cbv beta iota in PO6. unfold live_post02 in PO6.
      destruct PO6 as (FK6 & a06 & fc6 & m6 & wdl6 & wsl6 & RT6 & FRM6 & A0R6 & OUTJ & CJ & PR6 & RMJ
                       & RCR & A0E & DLR' & WDL & USR & WSL).
      subst a06 wdl6 wsl6.
      destruct RT6 as (ra6 & x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & FR6 & ->).
      cbv beta iota.
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK05 FK6) as FKJ.
      pose proof (presFA_trans02 _ _ _ _ _ PR05 PR6) as PRJ.
      pose proof CJ as (MEMJ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C384J & _ & R384J & _).
       
      apply implMDA_prefix02. try unfold arm_regsSAU.
      eapply (sa2_s9 _ RNG6 FB (wz (if two then sl' else zlength inb)) m6 FR6 fc6);
        [lia| exact FB8| exact MEMJ| exact C384J| exact R384J|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD02.
      { eapply (NOTE02 F FB RNG6 d d6 st6 m6 sv rcv out dl' ai ao (wz (if two then sl' else zlength inb)) two (zlength inb)
                  (if two then sl' else zlength inb) (rcv mod 2^64));
          [exact CTX| exact OUTJ| exact CJ| exact RMJ| exact RCR| reflexivity| lia| exact USR| exact FRM6]. }
      cbv beta. intros nr d7 st7 RNG7 ms7 PO7. cbn [fst snd] in PO7. unfold live_post02 in PO7.
      destruct PO7 as (FK7 & a07 & fc7 & m7 & wdl7 & wsl7 & RT7 & FRM7 & A0R7 & OUT7 & C7 & PR7 & RM7 & WDL7).
      subst wdl7.
      destruct RT7 as (ra7 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & FR7 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FKJ FK7) as FK07.
      pose proof (presFA_trans02 _ _ _ _ _ PRJ PR7) as PR07.
      pose proof C7 as (MEM7 & _ & _ & _ & CSO7 & RIMG7 & _ & _ & _ & _ & C352_7 & _ & R352_7 & _).
       
      apply implMDA_prefix02. try unfold arm_regsSAU.
      eapply (sa2_s10 _ RNG7 FB (rcv mod 2^64) dl' ao m7 FR7 fc7);
        [lia| exact FB8| apply Z.mod_pos_bound; lia| lia| lia| exact MEM7| exact C352_7| exact CSO7| exact R352_7| exact RIMG7
        | | |].
      +  
        intros NZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        assert (RNZ : rcv <> 0) by (intros ->; apply NZ; reflexivity).
        norm_cond02. rewrite (proj2 (Z.eqb_neq rcv 0) RNZ). cbn [andb].
        apply (implMDA_pure_bindD02 RNG7 _ _ tt); [intros s0; reflexivity|]. cbv beta.
        apply (implMDA_run02 RNG7 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
          [intros s0; reflexivity|].
        cbv beta.
        eapply (tail02 F FB RNG RNG7 d d7 st7 m m7 sv rcv out dl' ai ao (wz dl') wsl7 (rcv mod 2^64) 33);
          [exact CTX| exact FK07| exact OUT7| exact C7| exact PR07| exact RM7| lia| exact FRM7| apply Z.mod_pos_bound; lia
          | exact (rc_exit02 rcv RCR)].
      +  
        intros RZ GT. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        pose proof (mod64_zero02 rcv RCR RZ) as RC0.
        norm_cond02. rewrite (proj2 (Z.eqb_eq rcv 0) RC0), (proj2 (Z.leb_gt dl' 16384) GT). cbn [andb].
        apply (implMDA_pure_bindD02 RNG7 _ _ tt); [intros s0; reflexivity|]. cbv beta.
        apply (implMDA_run02 RNG7 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
          [intros s0; reflexivity|].
        cbv beta.
        eapply (tail02 F FB RNG RNG7 d d7 st7 m m7 sv rcv out dl' ai ao (wz dl') wsl7 (rcv mod 2^64) 33);
          [exact CTX| exact FK07| exact OUT7| exact C7| exact PR07| exact RM7| lia| exact FRM7| apply Z.mod_pos_bound; lia
          | exact (rc_exit02 rcv RCR)].
      +  
        intros RZ LE. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        pose proof (mod64_zero02 rcv RCR RZ) as RC0.
        norm_cond02. rewrite (proj2 (Z.eqb_eq rcv 0) RC0), (proj2 (Z.leb_le dl' 16384) LE). cbn [andb].
        eapply implMDA_bindD02 with (Q1 := fun r s' RNG' ms' =>
          live_post02 F FB d RNG7 m7 64 SA2_TAIL (wz (FB + 352)) (wz (FB + 384)) (wz (zlength inb)) (wz (rcv mod 2^64))
            (wz (Z.b2z two)) (wz SA2_AUI10) (wz (V_A F)) ai ao
            (fun RNG1 d1 s1 m1 => OUT02 F FB RNG1 d1 s1 m1 sv rcv out dl') (fun _ _ _ => True) (snd r) s' RNG' ms').
        { eapply implMDA_bindD02.
          { eapply (REPORT02 F FB RNG7 d d7 st7 m7 sv rcv out dl' ai ao wsl7);
              [exact CTX| exact OUT7| exact C7| exact RM7| exact RC0| lia| exact FRM7]. }
          cbv beta. intros rr d8 st8 RNG8 ms8 PO8. cbn [fst snd] in PO8. unfold live_post02 in PO8.
          destruct PO8 as (FK8 & a08 & fc8 & m8 & wdl8 & wsl8 & RT8 & FRM8 & A0R8 & OUT8 & C8 & PR8 & RM8 & WDL8).
          subst wdl8.
          destruct RT8 as (ra8 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & FR8 & ->).
          pose proof C8 as (MEM8 & _ & _ & _ & CSO8 & RIMG8 & _ & _ & _ & _ & C352_8 & _ & R352_8 & _).
           
          apply implMDA_prefix02. unfold arm_regsSAU.
          eapply (sa2_s11 _ RNG8 FB dl' ao m8 FR8 fc8);
            [lia| exact FB8| lia| lia| exact MEM8| exact C352_8| exact CSO8| exact R352_8| exact RIMG8|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
          { eapply (KEEP02 F FB RNG8 d d8 st8 m8 sv rcv out dl' ai ao wsl8);
              [exact CTX| exact OUT8| exact C8| exact RM8| exact RC0| lia| exact FRM8]. }
          intros r9 s9' RNG9 ms9 PO9. cbv beta in PO9 |- *. unfold live_post02 in PO9 |- *.
          destruct PO9 as (FK9 & a09 & fc9 & m9 & wdl9 & wsl9 & RT9 & FRM9 & A0R9 & OUT9 & C9 & PR9 & RM9 & T9).
          split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK8 FK9)|].
          exists a09, fc9, m9, wdl9, wsl9.
          exact (conj RT9 (conj FRM9 (conj A0R9 (conj OUT9 (conj C9 (conj (presFA_trans02 _ _ _ _ _ PR8 PR9) (conj RM9 T9))))))). }
        cbv beta. intros kr d9 st9 RNG9 ms9 PO9. cbn [fst snd] in PO9. unfold live_post02 in PO9.
        destruct PO9 as (FK9 & a09 & fc9 & m9 & wdl9 & wsl9 & RT9 & FRM9 & A0R9 & OUT9 & C9 & PR9 & RM9 & _).
        destruct RT9 as (ra9 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & FR9 & ->).
        apply (implMDA_run02 RNG9 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
          [intros s0; reflexivity|].
        cbv beta.
        eapply (tail02 F FB RNG RNG9 d d9 st9 m m9 sv rcv out dl' ai ao wdl9 wsl9 (rcv mod 2^64) 64);
          [exact CTX| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK07 FK9)| exact OUT9
          | exact C9| exact (presFA_trans02 _ _ _ _ _ PR07 PR9)| exact RM9| lia| exact FRM9| apply Z.mod_pos_bound; lia
          | exact (rc_exit02 rcv RCR)].
    -  
      intros F1. assert (E2 : two = true) by (destruct two; [reflexivity| cbn in F1; exfalso; apply F1; reflexivity]).
      eapply (sa2_s6 _ RNG5 m5 FR5 fc5).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD02.
      { eapply (UNC2_02 F FB RNG5 d d5 st5 m5 sv inb ai ao (Z.of_N dl) two);
          [exact E2| exact CTX| exact IN5| exact C5| exact DLR| exact RM5| exact FRM5]. }
      cbv beta. intros r6 d6 st6 RNG6 ms6 PO6. destruct r6 as [[[rcv out] dl'] sl']. cbn [fst snd] in PO6.
      unfold unc_post02 in PO6. cbv beta iota in PO6. unfold live_post02 in PO6.
      destruct PO6 as (FK6 & a06 & fc6 & m6 & wdl6 & wsl6 & RT6 & FRM6 & A0R6 & OUTJ & CJ & PR6 & RMJ
                       & RCR & A0E & DLR' & WDL & USR & WSL).
      subst a06 wdl6 wsl6.
      destruct RT6 as (ra6 & x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & FR6 & ->).
       
      apply implMDA_prefix02. unfold arm_regsSAU.
      eapply (sa2_s7 _ RNG6 m6 FR6 fc6).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      cbv beta iota.
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK05 FK6) as FKJ.
      pose proof (presFA_trans02 _ _ _ _ _ PR05 PR6) as PRJ.
      pose proof CJ as (MEMJ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C384J & _ & R384J & _).
       
      apply implMDA_prefix02. try unfold arm_regsSAU.
      eapply (sa2_s9 _ RNG6 FB (wz (if two then sl' else zlength inb)) m6 FR6 fc6);
        [lia| exact FB8| exact MEMJ| exact C384J| exact R384J|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD02.
      { eapply (NOTE02 F FB RNG6 d d6 st6 m6 sv rcv out dl' ai ao (wz (if two then sl' else zlength inb)) two (zlength inb)
                  (if two then sl' else zlength inb) (rcv mod 2^64));
          [exact CTX| exact OUTJ| exact CJ| exact RMJ| exact RCR| reflexivity| lia| exact USR| exact FRM6]. }
      cbv beta. intros nr d7 st7 RNG7 ms7 PO7. cbn [fst snd] in PO7. unfold live_post02 in PO7.
      destruct PO7 as (FK7 & a07 & fc7 & m7 & wdl7 & wsl7 & RT7 & FRM7 & A0R7 & OUT7 & C7 & PR7 & RM7 & WDL7).
      subst wdl7.
      destruct RT7 as (ra7 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & FR7 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FKJ FK7) as FK07.
      pose proof (presFA_trans02 _ _ _ _ _ PRJ PR7) as PR07.
      pose proof C7 as (MEM7 & _ & _ & _ & CSO7 & RIMG7 & _ & _ & _ & _ & C352_7 & _ & R352_7 & _).
       
      apply implMDA_prefix02. try unfold arm_regsSAU.
      eapply (sa2_s10 _ RNG7 FB (rcv mod 2^64) dl' ao m7 FR7 fc7);
        [lia| exact FB8| apply Z.mod_pos_bound; lia| lia| lia| exact MEM7| exact C352_7| exact CSO7| exact R352_7| exact RIMG7
        | | |].
      +  
        intros NZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        assert (RNZ : rcv <> 0) by (intros ->; apply NZ; reflexivity).
        norm_cond02. rewrite (proj2 (Z.eqb_neq rcv 0) RNZ). cbn [andb].
        apply (implMDA_pure_bindD02 RNG7 _ _ tt); [intros s0; reflexivity|]. cbv beta.
        apply (implMDA_run02 RNG7 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
          [intros s0; reflexivity|].
        cbv beta.
        eapply (tail02 F FB RNG RNG7 d d7 st7 m m7 sv rcv out dl' ai ao (wz dl') wsl7 (rcv mod 2^64) 33);
          [exact CTX| exact FK07| exact OUT7| exact C7| exact PR07| exact RM7| lia| exact FRM7| apply Z.mod_pos_bound; lia
          | exact (rc_exit02 rcv RCR)].
      +  
        intros RZ GT. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        pose proof (mod64_zero02 rcv RCR RZ) as RC0.
        norm_cond02. rewrite (proj2 (Z.eqb_eq rcv 0) RC0), (proj2 (Z.leb_gt dl' 16384) GT). cbn [andb].
        apply (implMDA_pure_bindD02 RNG7 _ _ tt); [intros s0; reflexivity|]. cbv beta.
        apply (implMDA_run02 RNG7 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
          [intros s0; reflexivity|].
        cbv beta.
        eapply (tail02 F FB RNG RNG7 d d7 st7 m m7 sv rcv out dl' ai ao (wz dl') wsl7 (rcv mod 2^64) 33);
          [exact CTX| exact FK07| exact OUT7| exact C7| exact PR07| exact RM7| lia| exact FRM7| apply Z.mod_pos_bound; lia
          | exact (rc_exit02 rcv RCR)].
      +  
        intros RZ LE. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        pose proof (mod64_zero02 rcv RCR RZ) as RC0.
        norm_cond02. rewrite (proj2 (Z.eqb_eq rcv 0) RC0), (proj2 (Z.leb_le dl' 16384) LE). cbn [andb].
        eapply implMDA_bindD02 with (Q1 := fun r s' RNG' ms' =>
          live_post02 F FB d RNG7 m7 64 SA2_TAIL (wz (FB + 352)) (wz (FB + 384)) (wz (zlength inb)) (wz (rcv mod 2^64))
            (wz (Z.b2z two)) (wz SA2_AUI10) (wz (V_A F)) ai ao
            (fun RNG1 d1 s1 m1 => OUT02 F FB RNG1 d1 s1 m1 sv rcv out dl') (fun _ _ _ => True) (snd r) s' RNG' ms').
        { eapply implMDA_bindD02.
          { eapply (REPORT02 F FB RNG7 d d7 st7 m7 sv rcv out dl' ai ao wsl7);
              [exact CTX| exact OUT7| exact C7| exact RM7| exact RC0| lia| exact FRM7]. }
          cbv beta. intros rr d8 st8 RNG8 ms8 PO8. cbn [fst snd] in PO8. unfold live_post02 in PO8.
          destruct PO8 as (FK8 & a08 & fc8 & m8 & wdl8 & wsl8 & RT8 & FRM8 & A0R8 & OUT8 & C8 & PR8 & RM8 & WDL8).
          subst wdl8.
          destruct RT8 as (ra8 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & FR8 & ->).
          pose proof C8 as (MEM8 & _ & _ & _ & CSO8 & RIMG8 & _ & _ & _ & _ & C352_8 & _ & R352_8 & _).
           
          apply implMDA_prefix02. unfold arm_regsSAU.
          eapply (sa2_s11 _ RNG8 FB dl' ao m8 FR8 fc8);
            [lia| exact FB8| lia| lia| exact MEM8| exact C352_8| exact CSO8| exact R352_8| exact RIMG8|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
          { eapply (KEEP02 F FB RNG8 d d8 st8 m8 sv rcv out dl' ai ao wsl8);
              [exact CTX| exact OUT8| exact C8| exact RM8| exact RC0| lia| exact FRM8]. }
          intros r9 s9' RNG9 ms9 PO9. cbv beta in PO9 |- *. unfold live_post02 in PO9 |- *.
          destruct PO9 as (FK9 & a09 & fc9 & m9 & wdl9 & wsl9 & RT9 & FRM9 & A0R9 & OUT9 & C9 & PR9 & RM9 & T9).
          split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK8 FK9)|].
          exists a09, fc9, m9, wdl9, wsl9.
          exact (conj RT9 (conj FRM9 (conj A0R9 (conj OUT9 (conj C9 (conj (presFA_trans02 _ _ _ _ _ PR8 PR9) (conj RM9 T9))))))). }
        cbv beta. intros kr d9 st9 RNG9 ms9 PO9. cbn [fst snd] in PO9. unfold live_post02 in PO9.
        destruct PO9 as (FK9 & a09 & fc9 & m9 & wdl9 & wsl9 & RT9 & FRM9 & A0R9 & OUT9 & C9 & PR9 & RM9 & _).
        destruct RT9 as (ra9 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & FR9 & ->).
        apply (implMDA_run02 RNG9 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
          [intros s0; reflexivity|].
        cbv beta.
        eapply (tail02 F FB RNG RNG9 d d9 st9 m m9 sv rcv out dl' ai ao wdl9 wsl9 (rcv mod 2^64) 64);
          [exact CTX| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK07 FK9)| exact OUT9
          | exact C9| exact (presFA_trans02 _ _ _ _ _ PR07 PR9)| exact RM9| lia| exact FRM9| apply Z.mod_pos_bound; lia
          | exact (rc_exit02 rcv RCR)].
  Qed.

   
  Theorem SAU_A02_proof :
    arm_stmtSAUx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 2%N.
  Proof. apply arm_stmtSAUx_of. exact SAU_A02_arm. Qed.
End Arm02SA.
