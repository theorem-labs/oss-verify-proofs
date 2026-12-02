(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateSync.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A22_walk.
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
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma mf_arm_frame22 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

 
Lemma rng_scin22 : forall F RNG, fpA F RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAS.d_sc_in 8.
Proof.
  intros F RNG (_ & _ & FI & _).
  assert (B1 : AddrAS.img_lo <= AddrAS.d_sc_in) by (vm_compute; congruence).
  assert (B2 : AddrAS.d_sc_in + 8 <= AddrAS.img_hi) by (vm_compute; congruence).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FI| lia| lia].
Qed.

Section Arm22SA.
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

   
  Definition mWI22 : MDA (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf dmA dfA psa_so set_so_psa.
  Definition mST22 : MDA (list Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD (St:=PStateA) (ptr:=aptrA)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_IN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF.
  Definition mSY22 (ist : inflate_state) (inb : list Z) (z : zstrm) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (T:=zt) (H:=zobj) dmA dfA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)).
  Definition sync_line22 (n rcv left tin : Z) : list Z :=
    DslBytes.s "inf_sync in="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ rcv
    ++ DslBytes.s " left="%string ++ udecZ left ++ DslBytes.s " tin="%string ++ udecZ tin
    ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl.
  Definition mNT22 (n rcv left tin : Z) : MDA unit := znote psa_so set_so_psa (sync_line22 n rcv left tin).
  Definition mNM22 (z : zstrm) : MDA unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa z.

   
  Definition ctx22 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st22c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Definition st22 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st22c F FB RNG d s m c sv.
   
  Definition room22 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d.
   
  Definition ret22 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
   
  Definition src22 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N
    /\ nthN slot (d_h d) h_empty = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.
   
  Definition refile22 (d : DS) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) : DS :=
    sd_h d (set_nthN slot (d_h d) {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}).

   
  Definition wi_post22 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret22 F FB (wz 2) SA22_RET_WI (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st22c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room22 d 60 d'
         /\ match w with
            | None => pv = 0
            | Some (slot, hnv, z, ist) => src22 d' c' slot hnv z ist pv
            end.
  Definition st_post22 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (m : mem) (c : vmc) (sv : list word)
      (scin pv : Z) (s8 s9 s10 s11 : word) (inb : list Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state)
      : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret22 F FB (wz 2) SA22_RET_STAGE (wz (zlength inb)) (wz pv) (wz SA22_STATICS) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st22c F FB RNG' d' s' m' c' sv /\ pws c' = pws c /\ d_h d' = d_h d
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room22 d0 60 d'
         /\ rw_cells psegsAS m' AddrAS.d_sc_in [C8 (wz scin)]
         /\ bytes_at psegsAS m' scin (to_bytes inb) /\ Forall (fun b => 0 <= b < 256) inb /\ zlength inb <= 8192.
  Definition sy_post22 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (c : vmc) (sv : list word)
      (slot : N) (hnv pv : Z) (inb : list Z) (s7 s8 s9 s10 s11 : word)
      (r : inflate_state * ZRet) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(ist', zr) := r in
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem),
         ret22 F FB (wz (pv + 8)) SA22_RET_SYNC (wz (zr_rc zr)) (wz pv) s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31 /\ 0 <= zr_consumed zr <= zlength inb
         /\ st22c F FB RNG' (refile22 d' slot hnv (zr_strm zr) ist') s' m' c sv
         /\ src22 (refile22 d' slot hnv (zr_strm zr) ist') c slot hnv (zr_strm zr) ist' pv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room22 d0 62 (refile22 d' slot hnv (zr_strm zr) ist')
         /\ rw_cells psegsAS m' (pv + 8) [C4 (wz (zlength inb - zr_consumed zr))]
         /\ ro_cells psegsAS m' (pv + 16) [C8 (wz (zs_total_in (zr_strm zr)))]
         /\ 0 <= zs_total_in (zr_strm zr) < 2^64.
   
  Definition cp_post22 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv RET k : Z) (rcw s6 s7 s8 s9 s10 s11 : word)
      (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret22 F FB rcw RET a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st22c F FB RNG' d' s' m' c' sv /\ src22 d' c' slot hnv z ist pv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room22 d0 k d'.


  Hypothesis Z22S : zstepS 22%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_sync_r2 dmA dfA psa_so set_so_psa.

   
  Definition WI22_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx22 F FB sv -> st22 F FB RNG d s m sv -> room22 d 0 d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mWI22 d) s
      (fun r s' RNG' ms' => wi_post22 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA22_RET_WI) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0)
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_want_inf) fc None m (seg_rom psegsAS)).
  Hypothesis WI22 : WI22_stmt.

   
  Definition ST22_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (scin pv : Z)
      (t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx22 F FB sv -> st22c F FB RNG d s m c sv -> room22 d0 60 d -> frm0 fc ->
    0 < scin < 2^64 -> rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz scin)] -> 0 < pv < 2^64 ->
    implMDA RNG (mST22 d) s
      (fun r s' RNG' ms' => st_post22 F FB RNG d0 d m c sv scin pv s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA22_RET_STAGE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz scin) (wz 8192) (wz 2)
             a4 a5 a6 a7 (wz pv) (wz SA22_STATICS) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_stage_bytes) fc None m (seg_rom psegsAS)).
  Hypothesis ST22 : ST22_stmt.

   
  Definition CUR22_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv : Z),
    ctx22 F FB sv -> st22c F FB RNG d s m c sv -> src22 d c slot hnv z ist pv -> dinv d ->
    amem_rng pv 112
    /\ (exists w0 w8 : word, rw_cells psegsAS m pv [C8 w0; C4 w8])
    /\ u8ro psegsAS m (shadow_of pv) [Z_to_bv 8 0] /\ u8ro psegsAS m (shadow_of (pv + 8)) [Z_to_bv 8 0]
    /\ u8ro psegsAS m (shadow_of (pv + 16)) [Z_to_bv 8 0]
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pv 24
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of pv) 14
    /\ (forall m' : mem, munch [(pv, pv + 12)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
          (exists w0' w8' : word, rw_cells psegsAS m' pv [C8 w0'; C4 w8']) ->
          st22c F FB RNG d s m' c sv /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m').
  Hypothesis CUR22 : CUR22_stmt.

   
  Definition ready (F:actxA) (FB:Z) (sv:list word) (entry:mem) : Prop :=
    forall m, presFA AI (arm_ctxA F FB) (winArmSA F FB) entry m ->
      (exists lo mid,dframeA F FB lo mid sv m) ->
      exists tail, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC (ac_s1 F) (ac_sp F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.UDEPTH-1) tail /\
        In ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_inflateSync+0x5dc; SA22_RET_SYNC]++tail) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U (ac_L F)).
  Definition SY22_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv scin : Z) (inb : list Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx22 F FB sv -> st22c F FB RNG d s m c sv -> src22 d c slot hnv z ist pv -> room22 d0 60 d -> frm0 fc -> 0<=scin<2^64 ->
    rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz scin)] ->
    bytes_at psegsAS m scin (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    munch [(pv, pv + 12)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    rw_cells psegsAS m' pv [C8 (wz scin); C4 (wz (zlength inb))] ->
    (exists tail, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uchain m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC (ac_s1 F) (ac_sp F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.UDEPTH-1) tail /\
       In ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC;AddrAS.f_inflateSync+0x5dc;SA22_RET_SYNC]++tail) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U (ac_L F))) ->
    implMDA RNG (mSY22 ist inb z d) s
      (fun r s' RNG' ms' => sy_post22 F FB RNG d0 m c sv slot hnv pv inb s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz (pv + 8)) (wz SA22_RET_SYNC) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) a1 a2 a3 a4 a5 a6 a7
             (wz pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_inflateSync) fc None m' (seg_rom psegsAS)).
  Hypothesis SY22 : SY22_stmt.

   
  Definition NT22_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv n rcv left tin : Z)
      (t0 t1 t2 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx22 F FB sv -> st22c F FB RNG d s m c sv -> src22 d c slot hnv z ist pv -> room22 d0 62 d ->
    0 <= n <= 8192 -> -2^31 <= rcv < 2^31 -> 0 <= left <= n -> 0 <= tin < 2^64 -> frm0 fc ->
    implMDA RNG (mNT22 n rcv left tin d) s
      (fun r s' RNG' ms' => cp_post22 F FB RNG d0 m sv slot hnv z ist pv SA22_RET_NOTE 63
                              (wz (pv + 8)) (wz pv) (wz rcv) (wz n) s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz (pv + 8)) (wz SA22_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA22_FMT)
             (wz n) (wz rcv) (wz left) (wz tin) a6 a7 (wz pv) (wz rcv) (wz n) s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).
  Hypothesis NT22 : NT22_stmt.

   
  Definition NM22_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx22 F FB sv -> st22c F FB RNG d s m c sv -> src22 d c slot hnv z ist pv -> room22 d0 63 d -> frm0 fc ->
    implMDA RNG (mNM22 z d) s
      (fun r s' RNG' ms' => cp_post22 F FB RNG d0 m sv slot hnv z ist pv SA22_RET_NM 64
                              (wz (pv + 8)) (wz pv) s7 s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz (pv + 8)) (wz SA22_RET_NM) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz pv)
             a2 a3 a4 a5 a6 a7 (wz pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_note_msg) fc None m (seg_rom psegsAS)).
  Hypothesis NM22 : NM22_stmt.

   
  Hypothesis XKLOC22 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m.

   
  Lemma implMDA_bindD22 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run22 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix22 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
   
  Lemma implMDA_pure22 : forall {A B} RNG (ma : MDA A) (g : DS -> A * DS) (k : A -> MDA B) (d : DS) s Q ms,
    (forall s0, ma d s0 = mret (g d) s0) ->
    implMDA RNG (k (fst (g d)) (snd (g d))) s Q ms -> implMDA RNG (bindD ma k d) s Q ms.
  Proof.
    intros A B RNG ma g k d s Q ms RUN H.
    apply (implMDA_bindD22 RNG ma k d s (fun r s' RNG' ms' => r = g d /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run22 RNG ma g d s _ ms RUN). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. exact H.
  Qed.

   
  Lemma presFA_trans22 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma minvc_meminv22 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAS m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    exact MEMI.
  Qed.
   
  Lemma scin22 : forall F FB RNG d s m c sv, st22c F FB RNG d s m c sv ->
    exists A1 : Z, rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz (A1 + 16))] /\ 0 <= A1 /\ A1 + 16 < 2^64
                   /\ zt_in_ok (d_t d) = true.
  Proof.
    intros F FB RNG d s m c sv (_ & MC & _ & _).
    destruct MC as (LA & LBL & errv & V & REL & WF & CH & SCR & HP & _).
    destruct SCR as (T1 & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCI & _).
    assert (IN1 : In (p1, A1, 8208) (ac_lb (arm_ctxA F FB) ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right.
      right; right; right; left; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL _ _ HP IN1)
      as (BK1 & _ & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ BK1) as (_ & L0 & _ & L47).
    cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size
         fst snd] in L0, L47.
    exists A1. split; [exact SCI|]. split; [lia|]. split; [lia| exact T1].
  Qed.

   
  Lemma post22 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st22 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room22 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 22%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame22 k d dx MFx K).
  Qed.

   
  Definition operation (k : N) : Prop :=
    forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA)
           (lo mid : list byte) (sv : list word)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
      fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m ->
      length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
      dinv d -> arm_roomA d -> d_nbits d = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> frm0 fc ->
      ((28 <= k)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
      gz_roomSA d ->
      exit_kitA m -> ready F FB sv m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
        (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                     zser_def zser_inf zser_gz zser_fd) k d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                              /\ arm_postSA librep hp AI F FB k d m sv gp tp r s' RNG' ms')
        (MS (arm_regsSA F FB (wz 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
            FR (wz (SA_ARM_ENTRY k)) fc None m (seg_rom psegsAS)).
  Theorem SA_A22_proof : operation 22%N.
  Proof.
    unfold operation.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK TRACE.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 22%N d) with (zstepS 22%N d).
    rewrite Z22S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_sync_r2. cbv beta zeta.
    rewrite <- sa22_entry_arm.
    assert (CTX : ctx22 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    assert (S0 : st22 F FB RNG d s m sv).
    { destruct MI as (c0 & MC0). exists c0. split; [exact FPA|]. split; [exact MC0|]. split; [exists lo, mid; exact DF| exact DK]. }
    assert (RM0 : room22 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
    pose proof XK as LOC0.
     
    apply implMDA_prefix22. unfold arm_regsSA.
    eapply (sa22_s0 _ RNG (V_A F) m FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD22.
    { eapply (WI22 F FB RNG d s m sv); [exact CTX| exact S0| exact RM0| exact LOC0| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wi_post22 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    apply (implMDA_pure22 RNG2 _ (fun d0 : DS => (d_t d0, d0))); [intros s0; reflexivity|]. cbn [fst snd].
     
    destruct (scin22 F FB RNG2 d2 s2 m2 c2 sv S2) as (A1 & SC2 & A1L & A1H & ZIN).
    pose proof S2 as (FPA2 & MC2 & _ & _).
    pose proof (rng_scin22 F RNG2 FPA2) as RSC2.
     
    apply implMDA_prefix22. unfold arm_regsSA.
    eapply (sa22_s1 _ RNG2 (V_A F) pv (A1 + 16) m2 FR2 fc2);
      [exact PVR| lia| exact (minvc_meminv22 _ _ _ _ _ _ MC2)| exact SC2| exact RSC2| | |].
    -  
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run22 RNG2 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post22 F FB RNG RNG2 d d2 s2 m m2 sv _ _ DSL_SKIP 60);
        [exact FK2| exists c2; exact S2| exact FRM2| unfold DSL_SKIP; lia| exact PR2| exact RM2| lia].
    -  
      intros _ SZ. exfalso. lia.
    -  
      intros PNZ SNZ. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      rewrite ZIN. cbn [negb].
       
      eapply implMDA_bindD22.
      { eapply (ST22 F FB RNG2 d d2 s2 m2 c2 sv (A1 + 16) pv); [exact CTX| exact S2| exact RM2| exact FRM2| lia| exact SC2|].
        destruct WRES as (X & _); exact X. }
      cbv beta. intros inb d3 s3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold st_post22 in PO3.
      destruct PO3 as (FK3 & fc3 & m3 & c3 & RT3 & FRM3 & S3 & PWS3 & DH3 & PR3 & RM3 & SC3 & IB3 & IBF & ILEN).
      destruct RT3 as (ra3 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR3 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK3) as FK03.
      pose proof (presFA_trans22 _ _ _ _ _ PR2 PR3) as PR03.
      assert (SRC3 : src22 d3 c3 slot hnv z ist pv) by (unfold src22 in *; rewrite DH3, PWS3; exact WRES).
      destruct (CUR22 F FB RNG3 d3 s3 m3 c3 sv slot hnv z ist pv CTX S3 SRC3 (proj2 (proj2 (proj2 RM3))))
        as (ZR & (w0 & w8 & C03) & SH03 & SH83 & _ & R243 & RS03 & CLOSE3).
      pose proof S3 as (FPA3 & MC3 & _ & _).
       
      apply implMDA_prefix22. unfold arm_regsSA.
      eapply (sa22_s2 _ RNG3 (V_A F) pv (A1 + 16) (wz (zlength inb)) w0 w8 m3 FR3 fc3);
        [exact ZR| lia| exact (minvc_meminv22 _ _ _ _ _ _ MC3)| exact SC3| exact C03| exact SH03| exact SH83
        | exact (rng_scin22 F RNG3 FPA3)
        | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact R243| lia| lia]
        | exact RS03 |].
      intros m4 MU4 WM4 MI4 C44 y11. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
       
      eapply implMDA_bindD22.
      { eapply (SY22 F FB RNG3 d d3 s3 m3 m4 c3 sv slot hnv z ist pv (A1 + 16) inb);
          [exact CTX| exact S3| exact SRC3| exact RM3| exact FRM3| lia| exact SC3| exact IB3| exact IBF| exact ILEN
          | exact MU4| exact WM4| exact MI4| exact C44|].
        destruct (CLOSE3 m4 MU4 WM4 MI4 ltac:(eexists;eexists;exact C44)) as (frame4 & pres4).
        apply TRACE;[eapply presFA_trans22;[exact PR03|exact pres4]|exact (proj1 (proj2 (proj2 frame4)))]. }
      cbv beta. intros [ist' zr] d5 s5 RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold sy_post22 in PO5. cbv beta iota in PO5.
      destruct PO5 as (FK5 & fc5 & m5 & RT5 & FRM5 & RCR & CONS & S5 & SRC5 & PR5 & RM5 & AI5 & TI5 & TIR).
      destruct RT5 as (ra5 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR5 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK03 FK5) as FK05.
      pose proof (presFA_trans22 _ _ _ _ _ PR03 PR5) as PR05.
      cbv beta iota zeta.
       
      apply (implMDA_pure22 RNG5 _ (fun d0 : DS => (tt, refile22 d0 slot hnv (zr_strm zr) ist'))); [intros s0; reflexivity|].
      cbn [fst snd].
      destruct (CUR22 F FB RNG5 (refile22 d5 slot hnv (zr_strm zr) ist') s5 m5 c3 sv slot hnv (zr_strm zr) ist' pv CTX S5 SRC5 (proj2 (proj2 (proj2 RM5))))
        as (_ & _ & _ & SH85 & SH165 & R245 & RS05 & _).
       
      apply implMDA_prefix22. unfold arm_regsSA.
      eapply (sa22_s3 _ RNG5 (V_A F) pv (zlength inb - zr_consumed zr) (wz (zlength inb)) (wz (zr_rc zr))
                (wz (zs_total_in (zr_strm zr))) m5 FR5 fc5);
        [exact ZR| lia| exact AI5| exact TI5| exact SH85| exact SH165| exact R245| exact RS05|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
       
      eapply implMDA_bindD22.
      { eapply (NT22 F FB RNG5 d (refile22 d5 slot hnv (zr_strm zr) ist') s5 m5 c3 sv slot hnv (zr_strm zr) ist' pv
                  (zlength inb) (zr_rc zr) (zlength inb - zr_consumed zr) (zs_total_in (zr_strm zr)));
          [exact CTX| exact S5| exact SRC5| exact RM5| lia| exact RCR| lia| exact TIR| exact FRM5]. }
      cbv beta. intros [] d6 s6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold cp_post22 in PO6.
      destruct PO6 as (FK6 & y6 & fc6 & m6 & c6 & RT6 & FRM6 & S6 & SRC6 & PR6 & RM6).
      destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK05 FK6) as FK06.
      pose proof (presFA_trans22 _ _ _ _ _ PR05 PR6) as PR06.
       
      apply implMDA_prefix22. unfold arm_regsSA.
      eapply (sa22_s4 _ RNG6 (V_A F) pv m6 FR6 fc6).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD22.
      { eapply (NM22 F FB RNG6 d d6 s6 m6 c6 sv slot hnv (zr_strm zr) ist' pv);
          [exact CTX| exact S6| exact SRC6| exact RM6| exact FRM6]. }
      cbv beta. intros [] d7 s7' RNG7 ms7 PO7. cbn [fst snd] in PO7. unfold cp_post22 in PO7.
      destruct PO7 as (FK7 & y7 & fc7 & m7 & c7 & RT7 & FRM7 & S7 & SRC7 & PR7 & RM7).
      destruct RT7 as (ra7 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR7 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK7) as FK07.
      pose proof (presFA_trans22 _ _ _ _ _ PR06 PR7) as PR07.
       
      apply (implMDA_run22 RNG7 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ (zr_rc zr), d0)));
        [intros s0; reflexivity|].
      destruct (CUR22 F FB RNG7 d7 s7' m7 c7 sv slot hnv (zr_strm zr) ist' pv CTX S7 SRC7 (proj2 (proj2 (proj2 RM7))))
        as (_ & (w07 & w87 & C07) & SH07 & SH87 & _ & R247 & RS07 & ST7).
      pose proof S7 as (_ & MC7 & _ & _).
       
      unfold arm_regsSA.
      eapply (sa22_s5 _ RNG7 (V_A F) pv (zr_rc zr) w07 w87 m7 FR7 fc7);
        [exact ZR| exact RCR| exact (minvc_meminv22 _ _ _ _ _ _ MC7)| exact C07| exact SH07| exact SH87
        | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact R247| lia| lia]
        | exact RS07 |].
      intros m8 MU8 WM8 MI8 C88 y10.
      destruct (ST7 m8 MU8 WM8 MI8 (ex_intro _ (wz 0) (ex_intro _ (wz 0) C88))) as [S8 PR78].
      pose proof (presFA_trans22 _ _ _ _ _ PR07 PR78) as PR08.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      replace (if zr_rc zr =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ (zr_rc zr))
        by reflexivity.
      eapply (post22 F FB RNG RNG7 d d7 s7' m m8 sv _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ (zr_rc zr)) 64);
        [exact FK07| exists c7; exact S8| exact FRM7| | exact PR08| exact RM7| lia].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, DSL_OK, DSL_LIBERR.
      destruct (zr_rc zr =? Z_OK); lia.
  Qed.
End Arm22SA.
