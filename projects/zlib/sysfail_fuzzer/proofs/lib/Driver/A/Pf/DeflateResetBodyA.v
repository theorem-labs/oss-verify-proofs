(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A13_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_A13.                  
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
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation evtFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation hset_findA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hset_findA.
#[local] Abbreviation vset_h := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h.
#[local] Abbreviation kset_nth := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth.
#[local] Abbreviation rc_okZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma mf_arm_frame13 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

 
Lemma land_m257_range13 : forall a, 0 <= a < 2^64 -> 0 <= Z.land a (-257) < 2^64.
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc, (Z.land_comm (Z.ones 64) (-257)), Z.land_assoc, Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

 
Definition hn13 (rcv hnv : Z) : Z :=
  if rcv =? Z_OK then Z.land hnv (Z.lnot OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED) else hnv.
Lemma hn13_nz : forall rcv hnv, rcv <> 0 -> hn13 rcv hnv = hnv.
Proof. intros rcv hnv NZ. unfold hn13. change Z_OK with 0. rewrite (proj2 (Z.eqb_neq rcv 0) NZ). reflexivity. Qed.
Lemma hn13_z : forall rcv hnv, rcv = 0 -> hn13 rcv hnv = Z.land hnv (-257).
Proof. intros rcv hnv ->. reflexivity. Qed.
Lemma rc_okZ_range13 : forall r, 0 <= rc_okZ r <= 2.
Proof.
  intros r. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ.
  destruct (r =? Z_OK); [unfold DSL_OK| unfold DSL_LIBERR]; lia.
Qed.

Section Arm13SA.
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

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

   
  Definition mWD13 : MDA (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def dmA dfA psa_so set_so_psa.
   
  Definition hs13 (d : DS) (slot : N) (z : zstrm) (ds : deflate_state) (n : Z) : DS :=
    sd_h d (set_nthN slot (d_h d)
              {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := n |}).
  Definition line13 (rcv ad : Z) : list Z :=
    DslBytes.s "def_reset rc="%string ++ sdecZ rcv ++ DslBytes.s " adler="%string
      ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hex8 ad ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl.
  Definition mNT13 (rcv ad : Z) : MDA unit := znote psa_so set_so_psa (line13 rcv ad).

   
  Definition ctx13 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
   
  Definition frame13 (F : actxA) (FB : Z) (sv : list word) (hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 hw].
  Definition st13c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame13 F FB sv hw m /\ dfkA FB m.
  Definition st13 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists c : vmc, st13c F FB RNG d s m c sv hw.
   
  Definition room13 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d.
   
  Definition ret13 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
   
  Definition src13 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z) (hw : word) : Prop :=
    0 < pv < 2^64 /\ hw = wz hnv /\ (slot < 16)%N /\ 0 <= hnv < 2^64
    /\ nthN slot (d_h d) h_empty = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.
   
  Definition adl13 (RNG : footprint) (m : mem) (pv ad : Z) : Prop :=
    0 < pv /\ pv + 112 <= 2^47 /\ 0 <= ad < 2^64
    /\ rw_cells psegsAS m (pv + 96) [C8 (wz ad)]
    /\ u8ro psegsAS m (Z.shiftr (pv + 96) 3 + SHB) [Z_to_bv 8 0]
    /\ rng RNG (pv + 96) 8 /\ rng RNG (Z.shiftr (pv + 96) 3 + SHB) 1.

   
  Definition wd_post13 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (hw : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret13 F FB (wz 2) SA13_RET_WD (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st13c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room13 d 21 d'
         /\ match w with
            | None => pv = 0
            | Some (slot, hnv, z, ds) => src13 d' c' slot hnv z ds pv hw
            end.
  

  Definition rs_post13 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word)
      (slot : N) (hnv : Z) (ds' : deflate_state) (zr : ZRet) (pv : Z) (s6 s7 s8 s9 s10 s11 : word)
      (ms' : machine_state) : Prop :=
    exists (fc' : bv 32) (m' : mem) (c' : vmc),
      ret13 F FB (wz pv) SA13_RET_RESET (wz (zr_rc zr)) s6 s7 s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ st13c F FB RNG (hs13 d slot (zr_strm zr) ds' hnv) s m' c' sv hw
      /\ src13 (hs13 d slot (zr_strm zr) ds' hnv) c' slot hnv (zr_strm zr) ds' pv hw
      /\ room13 d0 21 (hs13 d slot (zr_strm zr) ds' hnv)
      /\ adl13 RNG m' pv (zs_adler (zr_strm zr))
      /\ (zr_rc zr = 0 -> ds_status ds' = INIT_STATE \/ ds_status ds' = GZIP_STATE).
  Definition nt_post13 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (hw' : word),
         ret13 F FB rcw SA13_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st13 F FB RNG' d' s' m' sv hw'
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room13 d0 22 d'.

   
  Hypothesis Z13S : zstepS 13%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_reset_r2 dmA dfA psa_so set_so_psa.

   
  Hypothesis STORE13 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx13 F FB sv -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      rw_cells psegsAS m (ac_s1 F + 112) [C8 w0]
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st13 F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

   
  Hypothesis WD13 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx13 F FB sv -> st13 F FB RNG d s m sv (wz 0) -> room13 d 0 d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m /\ exit_kitA m -> frm0 fc ->
    implMDA RNG (mWD13 d) s
      (fun r s' RNG' ms' => wd_post13 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA13_RET_WD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (ac_s1 F + 112))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_want_def) fc None m (seg_rom psegsAS)).

  

  Hypothesis RESET13 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (ds ds' : deflate_state) (zr : ZRet) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx13 F FB sv -> st13c F FB RNG d s m c sv hw -> room13 d0 21 d ->
    frm0 fc ->
    src13 d c slot hnv z ds pv hw ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z) = (ds', zr) ->
    evtFA psegsAS RNG (rs_post13 F FB RNG d0 d s m sv hw slot hnv ds' zr pv s6 s7 s8 s9 s10 s11)
      (MS (arm_regsSA F FB (wz pv) (wz SA13_RET_RESET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) a1
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_deflateReset) fc None m (seg_rom psegsAS)).

  

  Hypothesis HSET13 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z),
    ctx13 F FB sv -> st13c F FB RNG (hs13 d slot z ds hnv) s m c sv hw ->
    src13 (hs13 d slot z ds hnv) c slot hnv z ds pv hw -> room13 d0 21 (hs13 d slot z ds hnv) ->
    exists islot : Z,
      VAT psegsAS m (V_A F) c /\ vmc_wf c /\ shz0 psegsAS m (V_A F) VSIZE /\ mem_inv psegsAS m
      /\ 0 <= V_A F /\ V_A F + 648 <= 2^47
      /\ hset_findA (mv_h c) 0 16 pv = Some islot
      /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
          forall (n0 : Z) (m1 : mem),
           nth_error (mv_h c) (Z.to_nat islot) = Some (3, pv, n0) ->
           munch [(V_A F + 24 * islot + 208, V_A F + 24 * islot + 216)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           VAT psegsAS m1 (V_A F) (vset_h c (kset_nth (Z.to_nat islot) (mv_h c) (3, pv, Z.land hnv (-257)))) ->
           st13 F FB RNG (hs13 d slot z ds (Z.land hnv (-257))) s m1 sv hw
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1
           /\ room13 d0 21 (hs13 d slot z ds (Z.land hnv (-257)))
           /\ (forall ad : Z, adl13 RNG m pv ad -> adl13 RNG m1 pv ad)).

   
  Hypothesis NOTE13 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (hw : word) (rcv ad : Z)
      (t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx13 F FB sv -> st13 F FB RNG d s m sv hw -> room13 d0 21 d -> -2^31 <= rcv < 2^31 -> 0 <= ad < 2^64 -> frm0 fc ->
    implMDA RNG (mNT13 rcv ad d) s
      (fun r s' RNG' ms' =>
         nt_post13 F FB RNG d0 m sv (wz (if rcv =? 0 then 0 else 1)) s6 s7 s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz (if rcv =? 0 then 0 else 1)) (wz SA13_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
             (wz (V_A F)) (wz SA13_FMT) (wz rcv) (wz ad) a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

  

  Hypothesis XKKEEP13 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC13 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m.

   
  Lemma implMDA_bindD13 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run13 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
   
  Lemma implMDA_seq13 : forall {A} RNG (c : Monad.M PStateA A) s Q (P : machine_state -> Prop) ms,
    evtFA psegsAS RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q P ms H K. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'. exact (K ms' H').
  Qed.
  Lemma implMDA_prefix13 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. eapply implMDA_seq13; [exact H|]. intros ms' H'. exact H'.
  Qed.
   
  Lemma implMDA_pure13 : forall {A B} RNG (f : MDA A) (g : DS -> A * DS) (k : A -> MDA B) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    implMDA RNG (k (fst (g d)) (snd (g d))) s Q ms ->
    implMDA RNG (bindD f k d) s Q ms.
  Proof.
    intros A B RNG f g k d s Q ms RUN H.
    eapply (implMDA_bindD13 RNG f k d s (fun r s' RNG' ms' => r = g d /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run13 RNG f g d s _ ms RUN).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. repeat split.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. cbn [fst snd] in H. exact H.
  Qed.

   
  Lemma presFA_trans13 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma minvc_meminv13 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAS m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    exact MEMI.
  Qed.
  Lemma minvc_glob13 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> glob_shzSA m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                          & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST).
    exact GLOB.
  Qed.
   
  Lemma hn_num13 : forall F FB sv, ctx13 F FB sv -> 0 <= ac_s1 F /\ ac_s1 F + 120 <= 2^64 /\ ac_s1 F mod 8 = 0.
  Proof.
    intros F FB sv (AOK & ESP & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & _).
    assert (AT : 0 <= ATOP).
    { pose proof ATOP_range as (R & _). assert (M0 : 0 <= ATOP_MIN) by (vm_compute; discriminate). lia. }
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    split; [lia|]. split; [lia|]. clear - A32 ESP. Z.div_mod_to_equations. lia.
  Qed.
  Lemma rng_hn13 : forall F FB sv RNG, ctx13 F FB sv -> fpA F RNG -> rng RNG (ac_s1 F + 112) 8.
  Proof.
    intros F FB sv RNG (AOK & ESP & _) (FP1 & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & A6 & A7 & ATP & _).
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia].
  Qed.
   
  Lemma rng_v13 : forall F RNG, fpA F RNG ->
    rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE)).
  Proof. intros F RNG (_ & _ & _ & _ & _ & FV & FS & _). split; [exact FV| exact FS]. Qed.

   
  Lemma post13 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (hw gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st13 F FB RNGx dx sx mx sv hw -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room13 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 13%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & ((lo & mid & DFx) & _) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame13 k d dx MFx K).
  Qed.

  

  Lemma tail13 : forall (F : actxA) (FB : Z) (RNG RNGj : footprint) (d dj : DS) (sj : PStateA) (m mj : mem) (sv : list word)
      (hw gp tp : word) (rcv ad pv : Z)
      (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 s6 s7 s8 s9 s10 y28 y29 y30 y31 : word) (FRj : bvmap 5 word) (fcj : bv 32),
    ctx13 F FB sv -> gp = wz (ac_gp F) -> tp = wz RATP_A ->
    fpk (ac_L F) RNG RNGj -> st13 F FB RNGj dj sj mj sv hw -> frm0 fcj -> -2^31 <= rcv < 2^31 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mj -> room13 d 21 dj -> adl13 RNGj mj pv ad ->
    implMDA RNGj (bindD (mNT13 rcv ad) (fun _ : unit => retD (rc_okZ rcv)) dj) sj
      (fun r s' RNG' ms' => fpk (ac_L F) RNG RNG' /\ arm_postSA librep hp AI F FB 13%N d m sv gp tp r s' RNG' ms')
      (MS (arm_regsSA F FB (wz pv) y1 gp tp y5 y6 y7 y10 y11 (wz rcv) y13 y14 y15 y16 y17
             s6 s7 s8 s9 s10 (wz SHB) y28 y29 y30 y31)
          FRj (wz SA13_JOIN) fcj None mj (seg_rom psegsAS)).
  Proof.
    intros until fcj. intros CTX -> -> FKj Sj FRMj RCR PRj RMj (PV0 & PVH & ADR & CAD & SH1 & R1 & RS1).
     
    apply implMDA_prefix13. unfold arm_regsSA.
    eapply (sa13_note FRj fcj (V_A F) _ RNGj mj pv rcv ad); [exact PV0| exact PVH| exact RCR| exact CAD| exact SH1| exact R1| exact RS1|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD13.
    { eapply (NOTE13 F FB RNGj d dj sj mj sv hw rcv ad); [exact CTX| exact Sj| exact RMj| exact RCR| exact ADR| exact FRMj]. }
    cbv beta. intros [] d6 s6' RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold nt_post13 in PO6.
    destruct PO6 as (FK6 & y0 & fc6 & m6 & hw6 & RT6 & FRM6 & S6 & PR6 & RM6).
    destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FKj FK6) as FK06.
    pose proof (presFA_trans13 _ _ _ _ _ PRj PR6) as PR06.
     
    apply (implMDA_run13 RNG6 _ (fun d0 : DS => (rc_okZ rcv, d0))); [intros s0; reflexivity|].
    unfold arm_regsSA.
    eapply (sa13_s5 FR6 fc6 _ RNG6 m6).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply (post13 F FB RNG RNG6 d d6 s6' m m6 sv hw6 _ _ (rc_okZ rcv) 22);
      [exact FK06| exact S6| exact FRM6| exact (rc_okZ_range13 rcv)| exact PR06| exact RM6| lia].
  Qed.

   
  Theorem sa13_core :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 13%N.
  Proof.
    unfold arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 13%N d) with (zstepS 13%N d).
    rewrite Z13S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_reset_r2.
    rewrite <- sa13_entry_arm.
    assert (CTX : ctx13 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    pose proof (hn_num13 F FB sv CTX) as (S0 & SB & S8).
    pose proof (rng_hn13 F FB sv RNG CTX FPA) as RH.
    assert (MEMI : mem_inv psegsAS m) by (destruct MI as (c0 & MC0); exact (minvc_meminv13 _ _ _ _ _ _ MC0)).
    destruct (STORE13 F FB RNG d s m lo mid sv CTX FPA MI DF DK) as (w0 & N0 & ST1).
    assert (RM0 : room13 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
     
    apply implMDA_prefix13. unfold arm_regsSA.
    eapply (sa13_s0 FR fc (ac_s1 F) _ RNG w0 m); [exact S0| exact SB| exact S8| exact MEMI| exact N0| exact RH|].
    intros m1 MU1 WM1 MI1 N1. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (ST1 m1 MU1 WM1 MI1 N1) as [S1 PR01].
     
    pose proof S1 as (c1 & _ & MC1 & _).
    pose proof (XKLOC13 m1 (XKKEEP13 (arm_ctxA F FB) (winArmSA F FB) m m1 XK PR01 (minvc_glob13 _ _ _ _ _ _ MC1))) as LOC1.
    eapply implMDA_bindD13.
    { eapply (WD13 F FB RNG d s m1 sv); [exact CTX| exact S1| exact RM0| exact (conj LOC1 (XKKEEP13 (arm_ctxA F FB) (winArmSA F FB) m m1
                   XK PR01 (minvc_glob13 _ _ _ _ _ _ MC1)))| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wd_post13 in PO2.
    destruct PO2 as (FK2 & pv & hw2 & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    pose proof (presFA_trans13 _ _ _ _ _ PR01 PR2) as PR02.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    apply implMDA_prefix13. unfold arm_regsSA.
    eapply (sa13_s1 FR2 fc2 _ RNG2 pv m2); [exact PVR| |].
    -  
      intros PV0. destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run13 RNG2 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post13 F FB RNG RNG2 d d2 s2 m m2 sv hw2 _ _ DSL_SKIP 21);
        [exact FK2| exists c2; exact S2| exact FRM2| unfold DSL_SKIP; lia| exact PR02| exact RM2| lia].
    -  
      intros PNZ. destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER.
      cbv beta iota zeta.
      eapply implMDA_seq13.
      { eapply (RESET13 F FB RNG2 d d2 s2 m2 c2 sv hw2 slot hnv z ds ds' zr pv);
          [exact CTX| exact S2| exact RM2| exact FRM2| exact WRES| exact ER]. }
      intros ms3 PO3. unfold rs_post13 in PO3.
      destruct PO3 as (fc3 & m3 & c3 & RT3 & FRM3 & RCR & PR3 & S3 & SRC3 & RM3 & AD3 & STAT).
      destruct RT3 as (ra3 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR3 & ->).
      pose proof (presFA_trans13 _ _ _ _ _ PR02 PR3) as PR03.
       
      eapply (implMDA_pure13 RNG2 _ (fun d0 : DS => (tt, hs13 d0 slot (zr_strm zr) ds' (hn13 (zr_rc zr) hnv))));
        [intros s0; reflexivity|].
      cbn [fst snd]. cbv beta.
       
      destruct (HSET13 F FB RNG2 d d2 s2 m3 c3 sv hw2 slot hnv (zr_strm zr) ds' pv CTX S3 SRC3 RM3)
        as (islot & VATc & WFc & SHZc & MEMI3 & V0 & VH & FIND & STO).
      pose proof S3 as (FPA3 & _ & (_ & HNC) & _).
      pose proof (rng_v13 F RNG2 FPA3) as (FV & FS).
      destruct SRC3 as (PVP & HWE & _ & HNR & _).
      rewrite HWE in HNC.
       
      apply implMDA_prefix13. unfold arm_regsSA.
      eapply (sa13_s2 FR3 fc3 (ac_s1 F) _ RNG2 (zr_rc zr) hnv m3);
        [exact S0| exact SB| exact S8| exact RCR| exact HNR| exact MEMI3| exact HNC| exact (rng_hn13 F FB sv RNG2 CTX FPA3)| |].
      +  
        intros RNZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        rewrite (hn13_nz (zr_rc zr) hnv RNZ).
        eapply (tail13 F FB RNG RNG2 d _ s2 m m3 sv hw2 _ _ (zr_rc zr) (zs_adler (zr_strm zr)) pv);
          [exact CTX| reflexivity| reflexivity| exact FK2| exists c3; exact S3| exact FRM3| exact RCR| exact PR03| exact RM3| exact AD3].
      +  
        intros RZ y10.
        eapply (sa13_loop FR3 fc3 (V_A F) 16%nat _ RNG2 0 pv (Z.land hnv (-257)) c3 m3);
          [exact VATc| exact WFc| exact V0| exact VH| exact SHZc| exact FV| exact FS| lia| reflexivity| lia| lia| |].
        * intros HN. exfalso. rewrite FIND in HN. discriminate HN.
        * intros slot' z10 z13 z17 HS. rewrite FIND in HS. injection HS as <-.
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hset_findA_some _ _ _ _ _ FIND) as (L0 & L1 & n0 & NTH).
          eapply (sa13_found FR3 fc3 (V_A F) _ RNG2 m3 islot pv n0 (Z.land hnv (-257)) c3);
            [exact VATc| exact WFc| exact V0| exact VH| exact MEMI3| exact SHZc| exact FV| exact FS| lia| exact NTH
            | exact (land_m257_range13 hnv HNR)|].
          intros mj MUj WMj MIj VATj w10 w13. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          destruct (STO (STAT RZ) n0 mj NTH MUj WMj MIj VATj) as (SJ & PR3j & RMJ & ADK).
          rewrite (hn13_z (zr_rc zr) hnv RZ).
          eapply (tail13 F FB RNG RNG2 d _ s2 m mj sv hw2 _ _ (zr_rc zr) (zs_adler (zr_strm zr)) pv);
            [exact CTX| reflexivity| reflexivity| exact FK2| exact SJ| exact FRM3| exact RCR
            | exact (presFA_trans13 _ _ _ _ _ PR03 PR3j)| exact RMJ| exact (ADK _ AD3)].
  Qed.

   
  Theorem SA_A13_proof :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg.SA_A13.SA_A13_stmt RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf
      zser_gz zser_fd librep hp AI exit_kitA.
  Proof. exact sa13_core. Qed.
End Arm13SA.
