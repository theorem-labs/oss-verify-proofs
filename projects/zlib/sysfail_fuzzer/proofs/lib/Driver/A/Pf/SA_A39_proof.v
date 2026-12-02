(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState SysAbsentOk GzqS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA ArmKitSimSA LawsGlueA ArmGzKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A39_row SA_A39_steps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A39_walk SA_A39_reads SA_A39_model SA_A39_pre SA_A39_null
     SA_A39_found1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation MDA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation bindD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation gz_errnum := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gz_errnum.
#[local] Abbreviation gzeof_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gzeof_m.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma mf_arm_frame39 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

 
Definition hs39 (slot : N) (n : Z) (g1 : gzst) (d : DS) : DS :=
  sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |}).

 
Definition io39 (m : mem) (r : Z) (bs : list Z) : Prop :=
  0 < r -> zlength bs = r /\ Forall (fun b => 0 <= b < 256) bs /\ r <= Z.of_N SC_IO
           /\ bytes_at psegsAS m SA39_SCIO (to_bytes bs).

Section Arm39SA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS : N -> MDA Z.
  Variable zkill_def : zstrm -> deflate_state -> MDA unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDA unit.
  Variable zkill_gz : GzStateS.gzst -> MDA unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  

  Variable E39 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> vmc -> list word -> bv 8 -> word -> Prop.

   
  Definition ctx39 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st39c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Definition st39 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st39c F FB RNG d s m c sv.
   
  Definition room39 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d.
   
  Definition fcap39 (d : DS) : Prop :=
    SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).
  

  Definition ret39 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
   
  Definition gzh39 (d : DS) (c : vmc) (slot : N) (n : Z) (g : gzst) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N
    /\ nthN slot (d_h d) h_empty = {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := n |}
    /\ nthN slot (pws c) 0 = pv.
   
  Definition gzf39 (d0 : DS) (c0 : vmc) (slot : N) (e : handle zobj) (g : gzst) (pv : Z) : Prop :=
    rd39_w d0 = Some (slot, e) /\ e = nthN slot (d_h d0) h_empty /\ (slot < 16)%N
    /\ h_p e = Some (ZO_gz g) /\ hp (Some (ZO_gz g)) pv /\ 0 < pv < 2^64
    /\ pv = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.pword slot (mv_h c0).
   
  Definition iok39 (m m' : mem) : Prop := forall r bs, io39 m r bs -> io39 m' r bs.

   
  

  Definition rd_post39 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m0 : mem) (sv : list word)
      (slot : N) (n pv : Z) (s6 s8 s10 s11 : word)
      (x : Z * list Z * gzst) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret39 F FB (wz 2) SA39_RET_READ (wz (fst (fst x))) s6 (wz pv) s8 (wz (FB + 272)) s10 s11 fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= fst (fst x) < 2^31
         /\ st39c F FB RNG' (hs39 slot n (snd x) d') s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m'
         /\ room39 d0 9 (hs39 slot n (snd x) d')
         /\ gzh39 (hs39 slot n (snd x) d') c' slot n (snd x) pv
         /\ io39 m' (fst (fst x)) (snd (fst x)).
   
  Definition ge_post39 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (g1 : gzst) (pv : Z) (rcw s6 s8 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (a0 : word) (fc' : bv 32) (m' : mem),
      ret39 F FB rcw SA39_RET_ERR a0 s6 (wz pv) s8 (wz (FB + 272)) s10 s11 fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= gz_errnum g1 < 2^31
      /\ E39 F FB RNG d s m' c sv (Z_to_bv 8 4) (wz (gz_errnum g1))
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ iok39 m m'.
   
  Definition eof_post39 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (g1 : gzst) (pv : Z) (rcw s6 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (fc' : bv 32) (m' : mem),
      ret39 F FB rcw SA39_RET_EOF (wz (gzeof_m g1)) s6 (wz pv) s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= gzeof_m g1 < 2^31
      /\ st39c F FB RNG d s m' c sv
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ iok39 m m'.
  

  Definition cl_post39 (RET k : Z) (F : actxA) (FB : Z) (RNG0 : footprint) (d0 : DS) (m0 : mem) (P : mem -> Prop) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG0 RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret39 F FB rcw RET a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st39 F FB RNG' d' s' m' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m'
         /\ room39 d0 k d'
         /\ P m'.

   
   
  Hypothesis LR_KINDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LawsGlueA.LR_KINDS_lawA librep hp.

  

  Hypothesis GZRD39 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (s : PStateA) (m0 m : mem) (c0 : vmc)
      (sv : list word) (slot : N) (e : handle zobj) (g : gzst) (pv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx39 F FB sv -> dinv d0 -> arm_roomA d0 -> gz_roomSA d0 -> fcap39 d0 -> d_nbits d0 = 0 ->
    st39c F FB RNG (rd39_d4 d0) s m (rd39_c3 c0 (to_bytes (d_prog d0))) sv ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m ->
    gzf39 d0 c0 slot e g pv ->
    exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m -> frm0 fc ->
    implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_steps.rd39_mRD RESV (Z.of_N (rd39_b d0)) g (rd39_d4 d0)) s
      (fun x s' RNG' ms' => rd_post39 F FB RNG d0 m0 sv slot (h_n e) pv s6 (wz (Z.of_N (rd39_b d0))) s10 s11
                              (fst x) (snd x) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA39_RET_READ) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz SA39_SCIO)
             (wz (Z.of_N (rd39_b d0))) a3 a4 a5 a6 a7 s6 (wz pv) (wz (Z.of_N (rd39_b d0))) (wz (FB + 272)) s10 s11
             t3 t4 t5 t6)
          FR (wz AddrAS.f_gzread) fc None m (seg_rom psegsAS)).

  Definition read39_at (d : DS) : Prop.
  Proof.
    let T := type of GZRD39 in
    lazymatch T with
    | forall F FB RNG d0, @?rest F FB RNG d0 => exact (forall F FB RNG, rest F FB RNG d)
    end.
  Defined.

   
  Hypothesis GZE39 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (n : Z) (g1 : gzst) (pv : Z)
      (rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx39 F FB sv -> E39 F FB RNG d s m c sv (Z_to_bv 8 4) (wz 0) -> gzh39 d c slot n g1 pv -> dinv d -> frm0 fc ->
    evtF psegsAS RNG
      (ge_post39 F FB RNG d s m c sv g1 pv rcw s6 s8 s10 s11)
      (MS (arm_regsSA F FB rcw (wz SA39_RET_ERR) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 272))
             a2 a3 a4 a5 a6 a7 s6 (wz pv) s8 (wz (FB + 272)) s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_gzerror) fc None m (seg_rom psegsAS)).

   
  Hypothesis GZEOF39 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (n : Z) (g1 : gzst) (pv : Z)
      (rcw t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx39 F FB sv -> st39c F FB RNG d s m c sv -> gzh39 d c slot n g1 pv -> dinv d -> frm0 fc ->
    evtF psegsAS RNG
      (eof_post39 F FB RNG d s m c sv g1 pv rcw s6 s8 s9 s10 s11)
      (MS (arm_regsSA F FB rcw (wz SA39_RET_EOF) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv)
             a1 a2 a3 a4 a5 a6 a7 s6 (wz pv) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_gzeof) fc None m (seg_rom psegsAS)).

   
  Hypothesis NOTE39 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d : DS) (s : PStateA) (m0 m : mem)
      (sv : list word) (len r : Z) (g1 : gzst)
      (t0 t1 t2 a6 a7 s6 s7 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx39 F FB sv -> fpk (ac_L F) RNG0 RNG -> st39 F FB RNG d s m sv ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m -> room39 d0 9 d ->
    0 <= len <= Z.of_N SC_IO -> -2^31 <= r < 2^31 -> -2^31 <= gz_errnum g1 < 2^31 -> -2^31 <= gzeof_m g1 < 2^31 ->
    frm0 fc ->
    implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_steps.rd39_mNT len r g1 d) s
      (fun x s' RNG' ms' => cl_post39 SA39_RET_NOTE 10 F FB RNG0 d0 m0 (iok39 m) sv (wz r) s6 s7 (wz len) (wz (gz_errnum g1)) s10 s11
                              (snd x) s' RNG' ms')
      (MS (arm_regsSA F FB (wz r) (wz SA39_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA39_NFMT)
             (wz len) (wz r) (wz (gz_errnum g1)) (wz (gzeof_m g1)) a6 a7 s6 s7 (wz len) (wz (gz_errnum g1)) s10 s11
             t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

   
  Hypothesis REPORT39 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d : DS) (s : PStateA) (m0 m : mem)
      (sv : list word) (r : Z) (bytes : list Z)
      (t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx39 F FB sv -> fpk (ac_L F) RNG0 RNG -> st39 F FB RNG d s m sv ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m -> room39 d0 10 d ->
    0 < r -> -2^31 <= r < 2^31 -> io39 m r bytes -> frm0 fc ->
    implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_steps.rd39_mRP bytes d) s
      (fun x s' RNG' ms' => cl_post39 SA39_RET_REP 11 F FB RNG0 d0 m0 (fun mx => io39 mx r bytes) sv (wz r) s6 s7 s8 s9 s10 s11 (snd x) s' RNG' ms')
      (MS (arm_regsSA F FB (wz r) (wz SA39_RET_REP) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA39_DATA)
             (wz 0) (wz SA39_SCIO) (wz r) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_report) fc None m (seg_rom psegsAS)).

  

  Hypothesis KEEP39 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d : DS) (s : PStateA) (m0 m : mem)
      (sv : list word) (r : Z) (bytes : list Z)
      (t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx39 F FB sv -> fpk (ac_L F) RNG0 RNG -> st39 F FB RNG d s m sv ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m -> room39 d0 11 d ->
    0 < r -> -2^31 <= r < 2^31 -> io39 m r bytes ->
    exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m -> frm0 fc ->
    implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_steps.rd39_mKP RESV bytes d) s
      (fun x s' RNG' ms' => cl_post39 SA39_RET_KEEP 26 F FB RNG0 d0 m0 (fun _ : mem => True) sv (wz r) s6 s7 s8 s9 s10 s11 (snd x) s' RNG' ms')
      (MS (arm_regsSA F FB (wz r) (wz SA39_RET_KEEP) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 1)
             (wz SA39_SCIO) (wz r) a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_keep) fc None m (seg_rom psegsAS)).

   
  Hypothesis FOPEN39 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word),
    ctx39 F FB sv -> st39c F FB RNG d s m c sv -> exists (sb : bv 8) (w : word), E39 F FB RNG d s m c sv sb w.
   
  Hypothesis FCELL39 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (sb : bv 8) (w : word),
    ctx39 F FB sv -> E39 F FB RNG d s m c sv sb w ->
    mem_inv psegsAS m /\ glob_shzSA m
    /\ rw_cells psegsAS m (shadow_of FB + 34) [C1 sb] /\ rw_cells psegsAS m (FB + 272) [C4 w]
    /\ rng RNG (shadow_of FB + 34) 1 /\ rng RNG (FB + 272) 4
    /\ 0 <= FB /\ FB + 288 <= 2^64 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 40 <= 2^64.
   
  Hypothesis FSH39 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc) (sv : list word)
      (sb sb' : bv 8) (w : word),
    ctx39 F FB sv -> E39 F FB RNG d s m c sv sb w ->
    munch [(shadow_of FB + 34, shadow_of FB + 35)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    rw_cells psegsAS m1 (shadow_of FB + 34) [C1 sb'] ->
    E39 F FB RNG d s m1 c sv sb' w /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
   
  Hypothesis FER39 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc) (sv : list word)
      (sb : bv 8) (w w' : word),
    ctx39 F FB sv -> E39 F FB RNG d s m c sv sb w ->
    munch [(FB + 272, FB + 276)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    rw_cells psegsAS m1 (FB + 272) [C4 w'] ->
    E39 F FB RNG d s m1 c sv sb w' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
   
  Hypothesis FCLOSE39 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (w : word),
    ctx39 F FB sv -> E39 F FB RNG d s m c sv (Z_to_bv 8 (-8)) w -> st39c F FB RNG d s m c sv.
   
  Hypothesis IOSLOT39 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc)
      (sv : list word) (sb : bv 8) (w : word) (lo hi : Z),
    ctx39 F FB sv -> E39 F FB RNG d s m c sv sb w -> munch [(lo, hi)] m m1 ->
    (lo = shadow_of FB + 34 /\ hi = shadow_of FB + 35) \/ (lo = FB + 272 /\ hi = FB + 276) ->
    iok39 m m1.

  

  Hypothesis XKKEEP39 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC39 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m.

  

  Hypothesis Z39SA : zstepS 39%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_row.rd39_rowA RESV.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.

   
  Lemma implMDA_bindD39 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof using Type.
    intros A B RNG ma f d s Q1 Q ms H K. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run39 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtF psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof using Type.
    intros A RNG f g d s Q ms RUN H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.

   
  Lemma presFA_trans39 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof using Type.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma minvc_glob39 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> glob_shzSA m.
  Proof using Type.
    intros F RNG d s m c (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                          & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST).
    exact GLOB.
  Qed.

   
  Lemma post39 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st39 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room39 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 39%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof using Type.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame39 k d dx MFx K).
  Qed.

   
  Lemma rc_res39 : forall r : Z, 0 <= (if r <? 0 then DSL_LIBERR else DSL_OK) <= 2.
  Proof using Type. intros r. destruct (r <? 0); unfold DSL_LIBERR, DSL_OK; lia. Qed.

  

  Lemma sa39_found_at :
    forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS), read39_at d -> forall (s : PStateA) (lo mid : list byte) (sv : list word)
           (gp tp t1 t2 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : vmc),
      actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
      fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
      length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
      dinv d -> arm_roomA d -> d_nbits d = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> frm0 fc ->
      ((28 <= 39)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
      gz_roomSA d ->
      exit_kitA m ->
      forall (link t0' b3 b4 b5 b6 b7 : word) (m4 : mem),
        MemInvAc librep hp AI (arm_ctxA F FB) RNG (rd39_d4 d) s m4 (rd39_c3 c (to_bytes (d_prog d))) ->
        dframeA F FB lo mid sv m4 -> dfkA FB m4 ->
        presFA AI (arm_ctxA F FB) (winArmSA F FB) m m4 ->
        0 <= u16_val (rd39_c1 c) (to_bytes (d_prog d)) < 2^16 ->
        hget_p (hget_res c (to_bytes (d_prog d)) 5) <> 0 ->
        evtF psegsAS RNG
          (fun ms' => implMDA RNG
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_row.rd39_tail RESV (rd39_w d) (rd39_b d) (rd39_k d)
                           (rd39_d4 d)) s
                        (fun r s' RNG' ms'' => fpk (ac_L F) RNG RNG'
                                               /\ arm_postSA librep hp AI F FB 39%N d m sv gp tp r s' RNG' ms'') ms')
          (MS (mkR (wz SA39_RET_READ) (wz (ac_s1 F)) gp tp t0' t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
                   (wz (hget_p (hget_res c (to_bytes (d_prog d)) 5))) (wz SA39_SCIO)
                   (wz (u16_val (rd39_c1 c) (to_bytes (d_prog d)) mod SA39_LENMOD)) b3 b4 b5 b6 b7
                   (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2)
                   (wz (flag_val (rd39_c2 c (to_bytes (d_prog d))) (to_bytes (d_prog d))))
                   (wz (hget_p (hget_res c (to_bytes (d_prog d)) 5)))
                   (wz (u16_val (rd39_c1 c) (to_bytes (d_prog d)) mod SA39_LENMOD)) (wz (FB + 272)) s10 (wz SHB)
                   t3 t4 t5 t6)
              FR (wz AddrAS.f_gzread) fc None m4 (seg_rom psegsAS)).
  Proof using LR_KINDS GZE39 GZEOF39 NOTE39 REPORT39 KEEP39 FOPEN39 FCELL39 FSH39 FER39 FCLOSE39 IOSLOT39
              XKKEEP39 XKLOC39.
    intros F FB RNG d read s lo mid sv gp tp t1 t2 s10 t3 t4 t5 t6 FR fc m c
      AOK SPEQ ABLK FP MC LSV DFR DFK DI AR NB RSV GPE TPE FC FS GZR XK
      link t0' b3 b4 b5 b6 b7 m4 MC4 DFR4 DFK4 PARM BND HNZ.
    subst gp tp.
    assert (CTX : ctx39 F FB sv) by exact (conj AOK (conj SPEQ (conj ABLK (conj LSV RSV)))).
    assert (FC0 : fcap39 d) by (apply FS; lia).
     
    destruct (sa39_found_gz librep hp AI LR_KINDS (arm_ctxA F FB) RNG d s m c MC HNZ)
      as (slot & e & g & pv & WE & EE & SL & HPG & PE & HPP & PVR & PW).
     
    pose proof MC as MC'. apply MemInvAc_iff in MC'. destruct MC' as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _).
    destruct (rd39_sim hp _ _ d c REL WF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & BV & KV & _).
    assert (LEN : u16_val (rd39_c1 c) (to_bytes (d_prog d)) mod SA39_LENMOD = Z.of_N (rd39_b d))
      by first [ (rewrite BV; reflexivity) | dbg39 "LEN39" ].
    assert (LENR : 0 <= Z.of_N (rd39_b d) <= Z.of_N SC_IO).
    { rewrite <- LEN. unfold SA39_LENMOD.
      first [ (change (Z.of_N SC_IO) with 32768; pose proof (Z.mod_pos_bound (u16_val (rd39_c1 c) (to_bytes (d_prog d))) (2 ^ 15 + 1) ltac:(lia)); lia)
            | dbg39 "LENR39" ]. }
    first [ rewrite PE, LEN, <- KV, WE | dbg39 "RW39" ].
    first [ rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_steps.rd39_tail_gz RESV slot e (rd39_b d) (rd39_k d) g HPG)
          | dbg39 "TAILGZ39" ].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_steps.rd39_gz_tail.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
     
    pose proof (XKKEEP39 (arm_ctxA F FB) (winArmSA F FB) m m4 XK PARM (minvc_glob39 _ _ _ _ _ _ MC4)) as KIT4.
    assert (S4 : st39c F FB RNG (rd39_d4 d) s m4 (rd39_c3 c (to_bytes (d_prog d))) sv).
    { split; [exact FP|]. split; [exact MC4|]. split; [exists lo, mid; exact DFR4| exact DFK4]. }
     
    first [ eapply implMDA_bindD39 | dbg39 "BIND_RD39" ].
    { first [ eapply (read F FB RNG s m m4 c sv slot e g pv);
                [exact CTX| exact DI| exact AR| exact GZR| exact FC0| exact NB| exact S4| exact PARM
                | exact (conj WE (conj EE (conj SL (conj HPG (conj HPP (conj PVR PW))))))| exact KIT4| exact (XKLOC39 _ KIT4)| exact FC]
            | dbg39 "GZRD39" ]. }
    cbv beta. intros [[r bytes] g1] d5 s5 RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold rd_post39 in PO5.
    cbn [fst snd] in PO5.
    destruct PO5 as (FK5 & fc5 & m5 & c5 & RT5 & FRM5 & RR & S5 & PR5 & RM5 & H5 & IO5).
    destruct RT5 as (ra5 & u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR5 & ->).
    cbv beta iota zeta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
    first [ apply ArmGzKitSA.implMDA_modify_bindS | dbg39 "HSTORE39" ]. cbv beta.
     
    destruct (FOPEN39 F FB RNG5 (hs39 slot (h_n e) g1 d5) s5 m5 c5 sv CTX S5) as (sb5 & w5 & E5).
    pose proof (FCELL39 _ _ _ _ _ _ _ _ _ _ CTX E5)
      as (MI5 & _ & CSB5 & CER5 & RS5 & RE5 & F0 & F1 & F8 & SH0 & SH1).
     
    apply ArmGzKitSA.implMDA_prefixS. unfold arm_regsSA.
    first [ eapply (sa39_err1 _ RNG5 (shadow_of FB) sb5 m5 FR5 fc5); [exact SH0| exact SH1| exact MI5| exact CSB5| exact RS5|]
          | dbg39 "ERR1_39" ].
    intros m6 MU6 WM6 MI6 CS6.
    destruct (FSH39 _ _ _ _ _ _ _ _ _ _ _ _ CTX E5 MU6 WM6 MI6 CS6) as (E6 & PR56).
    pose proof (IOSLOT39 _ _ _ _ _ _ _ _ _ _ _ _ _ CTX E5 MU6 (or_introl (conj eq_refl eq_refl)) r bytes IO5) as IO6.
    pose proof (FCELL39 _ _ _ _ _ _ _ _ _ _ CTX E6) as (_ & _ & _ & CER6 & _).
     
    first [ eapply (sa39_err2 _ RNG5 FB w5 m6 FR5 fc5); [exact F0| exact F1| exact F8| exact MI6| exact CER6| exact RE5|]
          | dbg39 "ERR2_39" ].
    intros m7 MU7 WM7 MI7 CS7.
    destruct (FER39 _ _ _ _ _ _ _ _ _ _ _ _ CTX E6 MU7 WM7 MI7 CS7) as (E7 & PR67).
    pose proof (IOSLOT39 _ _ _ _ _ _ _ _ _ _ _ _ _ CTX E6 MU7 (or_intror (conj eq_refl eq_refl)) r bytes IO6) as IO7.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { first [ eapply (GZE39 F FB RNG5 (hs39 slot (h_n e) g1 d5) s5 m7 c5 sv slot (h_n e) g1 pv);
                [exact CTX| exact E7| exact H5| exact (proj2 (proj2 (proj2 RM5)))| exact FRM5]
            | dbg39 "GZE39" ]. }
    cbv beta. intros ms8 PO8. unfold ge_post39 in PO8.
    destruct PO8 as (y8 & fc8 & m8 & RT8 & FRM8 & ER8 & E8 & PR78 & IOK8).
    destruct RT8 as (ra8 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR8 & ->).
    pose proof (IOK8 r bytes IO7) as IO8.
    pose proof (FCELL39 _ _ _ _ _ _ _ _ _ _ CTX E8) as (MI8 & _ & CSB8 & CER8 & _).
     
    apply ArmGzKitSA.implMDA_prefixS. unfold arm_regsSA.
    first [ eapply (sa39_s5 _ RNG5 FB (shadow_of FB) (gz_errnum g1) (Z_to_bv 8 4) m8 FR8 fc8);
              [exact ER8| exact F0| exact F1| exact F8| exact SH0| exact SH1| exact MI8| exact CER8| exact CSB8
              | exact RE5| exact RS5|]
          | dbg39 "S5_39" ].
    intros m9 MU9 WM9 MI9 CS9.
    destruct (FSH39 _ _ _ _ _ _ _ _ _ _ _ _ CTX E8 MU9 WM9 MI9 CS9) as (E9 & PR89).
    pose proof (IOSLOT39 _ _ _ _ _ _ _ _ _ _ _ _ _ CTX E8 MU9 (or_introl (conj eq_refl eq_refl)) r bytes IO8) as IO9.
    pose proof (FCLOSE39 _ _ _ _ _ _ _ _ _ CTX E9) as S9.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { first [ eapply (GZEOF39 F FB RNG5 (hs39 slot (h_n e) g1 d5) s5 m9 c5 sv slot (h_n e) g1 pv);
                [exact CTX| exact S9| exact H5| exact (proj2 (proj2 (proj2 RM5)))| exact FRM8]
            | dbg39 "GZEOF39" ]. }
    cbv beta. intros ms10 PO10. unfold eof_post39 in PO10.
    destruct PO10 as (fc10 & m10 & RT10 & FRM10 & EOFR & S10 & PR910 & IOK10).
    destruct RT10 as (ra10 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR10 & ->).
    pose proof (IOK10 r bytes IO9) as IO10.
    pose proof (presFA_trans39 _ _ _ _ _ PR5 (presFA_trans39 _ _ _ _ _ PR56 (presFA_trans39 _ _ _ _ _ PR67
                  (presFA_trans39 _ _ _ _ _ PR78 (presFA_trans39 _ _ _ _ _ PR89 PR910))))) as PR010.
     
    apply ArmGzKitSA.implMDA_prefixS. unfold arm_regsSA.
    first [ eapply (sa39_s6 _ RNG5 (wz (gzeof_m g1)) m10 FR10 fc10) | dbg39 "S6_39" ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    first [ eapply implMDA_bindD39 | dbg39 "BIND_NT39" ].
    { first [ eapply (NOTE39 F FB RNG RNG5 d (hs39 slot (h_n e) g1 d5) s5 m m10 sv (Z.of_N (rd39_b d)) r g1);
                [exact CTX| exact FK5| exists c5; exact S10| exact PR010| exact RM5| exact LENR| exact RR| exact ER8
                | exact EOFR| exact FRM10]
            | dbg39 "NOTE39" ]. }
    cbv beta. intros [] d11 s11' RNG11 ms11 PO11. cbn [fst snd] in PO11. unfold cl_post39 in PO11.
    destruct PO11 as (FK11 & y11 & fc11 & m11 & RT11 & FRM11 & S11 & PR11 & RM11 & IOK11).
    destruct RT11 as (ra11 & n0 & n1 & n2 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR11 & ->).
    pose proof (IOK11 r bytes IO10) as IO11.
     
    apply ArmGzKitSA.implMDA_prefixS. unfold arm_regsSA.
    first [ eapply (sa39_s7 _ RNG11 r m11 FR11 fc11); [exact RR| intros RLE| intros RPOS] | dbg39 "S7_39" ].
    -  
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      replace (0 <? r) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
      first [ apply (implMDA_run39 RNG11 _ (fun d0 : DS => ((if r <? 0 then DSL_LIBERR else DSL_OK), d0))); [intros s0; reflexivity|]
            | dbg39 "RUN_LE39" ].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      first [ eapply (post39 F FB RNG RNG11 d d11 s11' m m11 sv _ _ (if r <? 0 then DSL_LIBERR else DSL_OK) 10);
                [exact FK11| exact S11| exact FRM11| apply rc_res39| exact PR11| exact RM11| lia]
            | dbg39 "POST_LE39" ].
    -  
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      replace (0 <? r) with true by (symmetry; apply Z.ltb_lt; lia).
      destruct (rd39_k d) eqn:KD; cbv iota.
      +  
        first [ eapply (implMDA_bindD39 RNG11 _ _ d11 s11'
                          (fun x s' RNG' ms' => cl_post39 SA39_RET_KEEP 26 F FB RNG d m (fun _ : mem => True) sv (wz r) (wz (Z.b2z true)) (wz pv)
                                                  (wz (Z.of_N (rd39_b d))) (wz (gz_errnum g1)) s10 (wz SHB)
                                                  (snd x) s' RNG' ms'))
              | dbg39 "BIND_K39" ].
        * first [ eapply implMDA_bindD39 | dbg39 "BIND_RP39" ].
          { first [ eapply (REPORT39 F FB RNG RNG11 d d11 s11' m m11 sv r bytes);
                      [exact CTX| exact FK11| exact S11| exact PR11| exact RM11| exact RPOS| exact RR| exact IO11| exact FRM11]
                  | dbg39 "REPORT39" ]. }
          cbv beta. intros [] d12 s12 RNG12 ms12 PO12. cbn [fst snd] in PO12. unfold cl_post39 in PO12.
          destruct PO12 as (FK12 & y12 & fc12 & m12 & RT12 & FRM12 & S12 & PR12 & RM12 & IO12).
          destruct RT12 as (ra12 & v0 & v1 & v2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & v3 & v4 & v5 & v6 & FR12 & ->).
           
          apply ArmGzKitSA.implMDA_prefixS. unfold arm_regsSA.
          first [ eapply (sa39_s8 _ RNG12 r (Z.b2z true) m12 FR12 fc12);
                    [exact RR| unfold Z.b2z; lia| intros KZ; exfalso; unfold Z.b2z in KZ; lia| intros _]
                | dbg39 "S8_39" ].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
           
          pose proof S12 as (c12 & _ & MC12 & _).
          pose proof (XKKEEP39 (arm_ctxA F FB) (winArmSA F FB) m m12 XK PR12 (minvc_glob39 _ _ _ _ _ _ MC12)) as KIT12.
          first [ eapply (KEEP39 F FB RNG RNG12 d d12 s12 m m12 sv r bytes);
                    [exact CTX| exact FK12| exact S12| exact PR12| exact RM12| exact RPOS| exact RR| exact IO12| exact KIT12| exact (XKLOC39 _ KIT12)
                    | exact FRM12]
                | dbg39 "KEEP39" ].
        *  
          cbv beta. intros [] d13 s13 RNG13 ms13 PO13. cbn [fst snd] in PO13. unfold cl_post39 in PO13.
          destruct PO13 as (FK13 & y13 & fc13 & m13 & RT13 & FRM13 & S13 & PR13 & RM13 & _).
          destruct RT13 as (ra13 & h0 & h1 & h2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & h3 & h4 & h5 & h6 & FR13 & ->).
          first [ apply (implMDA_run39 RNG13 _ (fun d0 : DS => ((if r <? 0 then DSL_LIBERR else DSL_OK), d0))); [intros s0; reflexivity|]
                | dbg39 "RUN_K39" ].
          unfold arm_regsSA.
          first [ eapply (sa39_s9 _ RNG13 r m13 FR13 fc13); [exact RR|] | dbg39 "S9_39" ].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          first [ eapply (post39 F FB RNG RNG13 d d13 s13 m m13 sv _ _ (if r <? 0 then DSL_LIBERR else DSL_OK) 26);
                    [exact FK13| exact S13| exact FRM13| apply rc_res39| exact PR13| exact RM13| lia]
                | dbg39 "POST_K39" ].
      +  
        first [ eapply (implMDA_bindD39 RNG11 _ _ d11 s11'
                          (fun x s' RNG' ms' => cl_post39 SA39_RET_REP 11 F FB RNG d m (fun mx => io39 mx r bytes) sv (wz r) (wz (Z.b2z false)) (wz pv)
                                                  (wz (Z.of_N (rd39_b d))) (wz (gz_errnum g1)) s10 (wz SHB)
                                                  (snd x) s' RNG' ms'))
              | dbg39 "BIND_N39" ].
        * first [ eapply implMDA_bindD39 | dbg39 "BIND_RPN39" ].
          { first [ eapply (REPORT39 F FB RNG RNG11 d d11 s11' m m11 sv r bytes);
                      [exact CTX| exact FK11| exact S11| exact PR11| exact RM11| exact RPOS| exact RR| exact IO11| exact FRM11]
                  | dbg39 "REPORTN39" ]. }
          cbv beta. intros [] d12 s12 RNG12 ms12 PO12. cbn [fst snd] in PO12.
          first [ apply (implMDA_run39 RNG12 _ (fun d0 : DS => (tt, d0))); [intros s0; reflexivity|] | dbg39 "RUN_N39" ].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          first [ exact PO12 | dbg39 "PO12_39" ].
        * cbv beta. intros [] d13 s13 RNG13 ms13 PO13. cbn [fst snd] in PO13. unfold cl_post39 in PO13.
          destruct PO13 as (FK13 & y13 & fc13 & m13 & RT13 & FRM13 & S13 & PR13 & RM13 & _).
          destruct RT13 as (ra13 & h0 & h1 & h2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & h3 & h4 & h5 & h6 & FR13 & ->).
          first [ apply (implMDA_run39 RNG13 _ (fun d0 : DS => ((if r <? 0 then DSL_LIBERR else DSL_OK), d0))); [intros s0; reflexivity|]
                | dbg39 "RUN_NN39" ].
          unfold arm_regsSA.
          first [ eapply (sa39_s8 _ RNG13 r (Z.b2z false) m13 FR13 fc13);
                    [exact RR| unfold Z.b2z; lia| intros _| intros KNZ; exfalso; apply KNZ; reflexivity]
                | dbg39 "S8N_39" ].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          first [ eapply (post39 F FB RNG RNG13 d d13 s13 m m13 sv _ _ (if r <? 0 then DSL_LIBERR else DSL_OK) 11);
                    [exact FK13| exact S13| exact FRM13| apply rc_res39| exact PR13| exact RM13| lia]
                | dbg39 "POST_N39" ].
  Qed.

  Lemma sa39_found (F : actxA) (FB : Z) (RNG : footprint) (d : DS) :
    ltac:(let T := type of (sa39_found_at F FB RNG d) in lazymatch T with _ -> ?P => exact P end).
  Proof.
    exact (sa39_found_at F FB RNG d (fun f fb r => GZRD39 f fb r d)).
  Qed.

  Definition arm39_at (d : DS) : Prop.
  Proof.
    let T := eval hnf in (arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 39%N) in
    lazymatch T with
    | forall F FB RNG d0, @?rest F FB RNG d0 => exact (forall F FB RNG, rest F FB RNG d)
    end.
  Defined.

  

  Theorem arm_from_read_at d : read39_at d -> arm39_at d.
  Proof using Z39SA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF LR_HP_NZ
              LR_KINDS GZE39 GZEOF39 NOTE39 REPORT39 KEEP39 FOPEN39 FCELL39 FSH39 FER39 FCLOSE39 IOSLOT39
              XKKEEP39 XKLOC39.
    intros read F FB RNG s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
      AOK SPEQ ABLK FP MI LSV DFR DFK DI AR NB RSV GPE TPE FC FS GZR XK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    try (replace ((28 <=? 39)%N) with true by reflexivity).
     
    first [ (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG _
                      (fun d0 : DS => (d_t d0, d0))); [intros s0; reflexivity|])
          | dbg39 "TGET39" ].
    cbn [fst snd].
     
    first [ rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia))))
          | dbg39 "FCAP39" ].
    first [ rewrite Z39SA | dbg39 "Z39" ].
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_row.rd39_row RESV).
    destruct MI as [c MC].
    first [ eapply (sa39_entry_gen librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF LR_HP_NZ
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_row.rd39_tail RESV)
                      F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m c)
          | dbg39 "ENTRY39" ].
    - intros b k. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_row.rd39_tail_none.
    - intros slot e b k H. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_row.rd39_tail_nop. exact H.
    - exact AOK.
    - exact SPEQ.
    - exact ABLK.
    - exact FP.
    - exact MC.
    - exact LSV.
    - exact DFR.
    - exact DFK.
    - exact (proj2 AR).
    - exact FC.
    - intros link t0' b3 b4 b5 b6 b7 m4 MC4 DFR4 DFK4 PARM BND HNZ.
      first [ exact (sa39_found_at F FB RNG d read s lo mid sv gp tp t1 t2 s10 t3 t4 t5 t6 FR fc m c AOK SPEQ ABLK FP MC LSV DFR DFK
                       DI AR NB RSV GPE TPE FC FS GZR XK link t0' b3 b4 b5 b6 b7 m4 MC4 DFR4 DFK4 PARM BND HNZ)
            | dbg39 "KF39" ].
  Qed.
  Theorem SA_A39_proof :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 39%N.
  Proof.
    intros F FB RNG d. exact (arm_from_read_at d (fun f fb r => GZRD39 f fb r d) F FB RNG).
  Qed.
End Arm39SA.
