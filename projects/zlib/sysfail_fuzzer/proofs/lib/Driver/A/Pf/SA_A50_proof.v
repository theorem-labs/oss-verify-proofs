(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.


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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk ZHooksS GzqS GzSeekM DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_lib SA_A50_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A50_walk.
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
#[local] Abbreviation gztell_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gztell_m.
#[local] Abbreviation gz_errnum := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gz_errnum.
#[local] Abbreviation gz_seek_off := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGz4951S.gz_seek_off.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgP" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
Lemma mf_arm_frame50 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

 
Lemma off50_cases : forall (hn whz b mg tell : Z), 0 <= b < 256 ->
  (sa50_os (b mod 6) (if hn =? 2 then 1 else 0) = 0 -> gz_seek_off hn whz (Z.to_N b mod 6)%N mg tell = mg)
  /\ (sa50_os (b mod 6) (if hn =? 2 then 1 else 0) = 1 -> gz_seek_off hn whz (Z.to_N b mod 6)%N mg tell = - mg)
  /\ (sa50_os (b mod 6) (if hn =? 2 then 1 else 0) = 2 -> gz_seek_off hn whz (Z.to_N b mod 6)%N mg tell = - 2^63)
  /\ (sa50_os (b mod 6) (if hn =? 2 then 1 else 0) = 3 ->
        gz_seek_off hn whz (Z.to_N b mod 6)%N mg tell = (if (whz =? 1) && (0 <? tell) then 2^63 - 1 else mg))
  /\ (sa50_os (b mod 6) (if hn =? 2 then 1 else 0) = 4 -> gz_seek_off hn whz (Z.to_N b mod 6)%N mg tell = 16 * mg)
  /\ (sa50_os (b mod 6) (if hn =? 2 then 1 else 0) = 5 -> gz_seek_off hn whz (Z.to_N b mod 6)%N mg tell = - (16 * mg)).
Proof.
  intros hn whz b mg tell B.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGz4951S.gz_seek_off. cbv zeta.
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_model.os50A b hn B).
  generalize (sa50_os (b mod 6) (if hn =? 2 then 1 else 0)). intros o.
  first [ repeat split; intros E; rewrite E; reflexivity | dbgP "OFF50CASES"; fail 1 ].
Qed.

Section Arm50SA.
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
  

  Variable PS50 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
  Variable E50 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
   
  Variables kS kN : Z.

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

   
  Definition mHG50 : MDA _ := DslPrimD.dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz K_GZ.
  Definition mU16_50 : MDA Z := DslPrimD.dsl_u16.
  Definition mSK50 (g : gzst) (off wh : Z) : MDA (Z * gzst) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS dmA dfA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSeekM.gzseek_m hk g off wh).
  Definition mHS50 (slot : N) (g' : gzst) (hn : Z) : MDA unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore slot K_GZ (ZO_gz g') hn.
  Definition mNT50 (wh off r en : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "gz_seek whence="%string ++ sdecZ wh ++ DslBytes.s " off="%string ++ sdecZ off
       ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslBytes.s " err="%string ++ sdecZ en ++ [10]).
  Local Open Scope dmd_scope.
  Definition tailM50 (slot : N) (hn : Z) (g : gzst) (wh off : Z) : MDA Z :=
    res <- mSK50 g off wh ;;
    let '(r, g') := res in
    mHS50 slot g' hn ;;;
    mNT50 wh off r (gz_errnum g') ;;;
    ret (if r <? 0 then DSL_LIBERR else DSL_OK).
  Local Close Scope dmd_scope.

   
  Definition ctx50 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
   
  Definition frame50 (F : actxA) (FB : Z) (sv : list word) (hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 hw].
  Definition st50c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame50 F FB sv hw m /\ dfkA FB m
    /\ mem_inv psegsAS m /\ glob_shzSA m.
  Definition st50 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists c : vmc, st50c F FB RNG d s m c sv hw.
   
  Definition cap50 (d : DS) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).
   
  Definition room50 (d0 : DS) (k : Z) (d : DS) : Prop :=
    arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d /\ cap50 d0.
   
  Definition ret50 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
  

  Definition src50 (d : DS) (c : vmc) (slot : N) e (g : gzst) (pv : Z) (hw : word) : Prop :=
    0 < pv < 2^64 /\ hw = wz (h_n e) /\ (slot < 16)%N /\ 0 <= h_n e < 2^64
    /\ h_kind e = K_GZ /\ h_p e = Some (ZO_gz g)
    /\ nthN slot (d_h d) h_empty = e /\ nthN slot (pws c) 0 = pv.
   
  Definition rd_ok50 (F : actxA) (RNG : footprint) (m : mem) (c : vmc) (P : list byte) : Prop :=
    VAT psegsAS m (V_A F) c /\ u8ro psegsAS m (mv_prog c) P /\ mem_inv psegsAS m /\ u8_pre (V_A F) c P
    /\ 0 < mv_prog_len c
    /\ shz0 psegsAS m (V_A F) VSIZE /\ shz psegsAS m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c)
    /\ rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
    /\ rng RNG (mv_prog c) (mv_prog_len c)
    /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).

   
  Definition hg_post50 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 : word)
      (w : option (N * _)) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (hw : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret50 F FB (wz 2) SA50_RET_HGET (wz pv) s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ st50c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room50 d0 0 d'
         /\ 0 <= pv < 2^64
         /\ match w with
            | None => pv = 0
            | Some (slot, e) => exists g : gzst, src50 d' c' slot e g pv hw /\ GzBoundS.gz_runU (d_steps d0-1) g
            end.
  Definition u16_post50 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (m : mem) (c : vmc) (sv : list word) (hw : word)
      (pvw s6 s7 s8 s9 s10 : word)
      (mg : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret50 F FB pvw SA50_RET_U16 (wz mg) s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ st50c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room50 d0 0 d'
         /\ 0 <= mg < 65536 /\ d_h d' = d_h d /\ pws c' = pws c.
  Definition tell_post50 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw : word) (g : gzst) (pv : Z) (s6 s7 s8 s9 s10 : word) (ms' : machine_state) : Prop :=
    exists (fc' : bv 32) (m' : mem),
      ret50 F FB (wz pv) SA50_RET_TELL (wz (gztell_m g)) s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
      /\ frm0 fc' /\ -2^63 <= gztell_m g < 2^63
      /\ st50c F FB RNG d s m' c sv hw
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Definition sk_post50 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (slot : N) (hn pv wh off : Z) (s8 s9 s10 : word)
      (r : Z) (g' : gzst) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem),
         ret50 F FB (wz pv) SA50_RET_SEEK (wz r) (wz wh) (wz off) s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ -2^63 <= r < 2^63
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room50 d0 kS d'
         /\ PS50 F FB RNG' d' s' m' sv slot hn g' pv.
  Definition gzerr_post50 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (g' : gzst) (pv : Z) (s6 s7 s9 s10 : word) (ms' : machine_state) : Prop :=
    exists (a0 : word) (fc' : bv 32) (m' : mem) (sb' : bv 8),
      ret50 F FB (wz pv) SA50_RET_ERR a0 s6 s7 (wz (FB + 96)) s9 s10 (wz SHB) fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= gz_errnum g' < 2^31
      /\ mem_inv psegsAS m'
      /\ rw_cells psegsAS m' (FB + 96) [C4 (wz (gz_errnum g'))]
      /\ rw_cells psegsAS m' (shadow_of FB + 12) [C1 sb']
      /\ rng RNG (FB + 96) 4 /\ rng RNG (shadow_of FB + 12) 1
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ forall m4 : mem, munch [(shadow_of FB + 12, shadow_of FB + 13)] m' m4 -> wmono psegsAS m' m4 ->
           mem_inv psegsAS m4 -> rw_cells psegsAS m4 (shadow_of FB + 12) [C1 (Z_to_bv 8 (-8))] ->
           (exists hw' : word, st50 F FB RNG d s m4 sv hw')
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m' m4.
  Definition nt_post50 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (pv : Z) (s6 s7 s8 s9 s10 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (hw' : word),
         ret50 F FB (wz pv) SA50_RET_NOTE a0 s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ st50 F FB RNG' d' s' m' sv hw'
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room50 d0 (kS + kN) d'.

   
  Hypothesis Z50S : zstepS 50%N
    = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGz4951S.op_gz_seek PStateA aptrA dmA dfA psa_so set_so_psa.
  Hypothesis KROOM50 : 0 <= kS /\ 0 <= kN /\ kS + kN <= 64.

   
  Hypothesis OUT50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx50 F FB sv -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      mem_inv psegsAS m /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 w0]
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st50 F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

   
  Hypothesis FB50 : forall (F : actxA) (FB : Z) (sv : list word) RNG d s m, ctx50 F FB sv ->
    MemInvA librep hp AI (arm_ctxA F FB) RNG d s m ->
    0 <= FB < 2^47 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 32 <= 2^64.

   
  Hypothesis HG50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx50 F FB sv -> st50 F FB RNG d s m sv (wz 0) -> room50 d0 0 d -> frm0 fc -> d=d0 ->
    implMDA RNG (mHG50 d) s
      (fun r s' RNG' ms' => hg_post50 F FB RNG d0 m sv s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA50_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 5)
             (wz (ac_s1 F + 112)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)).

  

  Hypothesis RD50 : forall (n : N) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word),
    (n = 4 \/ n = 6)%N ->
    ctx50 F FB sv -> st50c F FB RNG d s m c sv hw -> room50 d0 0 d ->
    exists P : list byte,
      rd_ok50 F RNG m c P
      /\ 0 <= u8_val c P < 256
      /\ fst (choiceDA n d) = (Z.to_N (u8_val c P) mod n)%N
      /\ d_h (snd (choiceDA n d)) = d_h d
      /\ pws (set_pc c (u8_pc c)) = pws c
      /\ mv_frame_end (set_pc c (u8_pc c)) = mv_frame_end c
      /\ forall m' : mem,
           VAT psegsAS m' (V_A F) (set_pc c (u8_pc c)) -> u8ro psegsAS m' (mv_prog c) P -> mem_inv psegsAS m' ->
           shz0 psegsAS m' (V_A F) VSIZE -> shz psegsAS m' (mv_prog c) (mv_prog_len c) ->
           munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
           st50c F FB RNG (snd (choiceDA n d)) s m' (set_pc c (u8_pc c)) sv hw
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
           /\ room50 d0 0 (snd (choiceDA n d)).

   
  Hypothesis U16_50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word)
      (pvw t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx50 F FB sv -> st50c F FB RNG d s m c sv hw -> room50 d0 0 d -> frm0 fc ->
    implMDA RNG (mU16_50 d) s
      (fun r s' RNG' ms' => u16_post50 F FB RNG d0 d m c sv hw pvw s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB pvw (wz SA50_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).

   
  Hypothesis TELL50 : forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA)
      (m : mem) (c : vmc) (sv : list word) (hw : word) (slot : N) e (g : gzst) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx50 F FB sv -> st50c F FB RNG d s m c sv hw -> room50 d0 0 d -> src50 d c slot e g pv hw -> frm0 fc ->
    (forall ms' : machine_state, tell_post50 F FB RNG d s m c sv hw g pv s6 s7 s8 s9 s10 ms' -> evtFA psegsAS RNG Q ms') ->
    evtFA psegsAS RNG Q
      (MS (arm_regsSA F FB (wz pv) (wz SA50_RET_TELL) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) a1 a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_gztell) fc None m (seg_rom psegsAS)).

   
  Hypothesis SEEK50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) e (g : gzst) (pv wh off : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx50 F FB sv -> st50c F FB RNG d s m c sv hw -> room50 d0 0 d -> src50 d c slot e g pv hw ->
    GzBoundS.gz_runU (d_steps d0-1) g -> exit_kitA m -> 0 <= wh < 4 -> -2^63 <= off < 2^63 ->
    (off <= 2^20 \/ (off = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSeekM.GZ_OFF_MAX
                     /\ wh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.SEEK_CUR /\ 0 < gztell_m g)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m -> frm0 fc ->
    implMDA RNG (mSK50 g off wh d) s
      (fun r s' RNG' ms' => sk_post50 F FB RNG d0 m sv slot (h_n e) pv wh off s8 s9 s10 (fst (fst r)) (snd (fst r)) (snd r)
                              s' RNG' ms')
      (MS (arm_regsSA F FB (wz pv) (wz SA50_RET_SEEK) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz off) (wz wh)
             a3 a4 a5 a6 a7 (wz wh) (wz off) s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_gzseek) fc None m (seg_rom psegsAS)).

   
  Hypothesis RF50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (hn : Z) (g' : gzst) (pv : Z),
    ctx50 F FB sv -> PS50 F FB RNG d s m sv slot hn g' pv -> room50 d0 kS d ->
    exists d2 : DS,
      (forall s0 : PStateA, mHS50 slot g' hn d s0 = mret (tt, d2) s0)
      /\ room50 d0 kS d2
      /\ mem_inv psegsAS m
      /\ rng RNG (shadow_of FB + 12) 1 /\ rng RNG (FB + 96) 4
      /\ exists sb : bv 8,
           rw_cells psegsAS m (shadow_of FB + 12) [C1 sb]
           /\ forall m1 : mem, munch [(shadow_of FB + 12, shadow_of FB + 13)] m m1 -> wmono psegsAS m m1 ->
                mem_inv psegsAS m1 -> rw_cells psegsAS m1 (shadow_of FB + 12) [C1 (Z_to_bv 8 4)] ->
                exists w : word,
                  rw_cells psegsAS m1 (FB + 96) [C4 w]
                  /\ forall m2 : mem, munch [(FB + 96, FB + 100)] m1 m2 -> wmono psegsAS m1 m2 -> mem_inv psegsAS m2 ->
                       rw_cells psegsAS m2 (FB + 96) [C4 (wz 0)] ->
                       E50 F FB RNG d2 s m2 sv slot hn g' pv
                       /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m2.

  

  Hypothesis GZERR50 : forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA)
      (m : mem) (sv : list word) (slot : N) (hn : Z) (g' : gzst) (pv : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx50 F FB sv -> E50 F FB RNG d s m sv slot hn g' pv -> room50 d0 kS d -> frm0 fc ->
    (forall ms' : machine_state, gzerr_post50 F FB RNG d s m sv g' pv s6 s7 s9 s10 ms' -> evtFA psegsAS RNG Q ms') ->
    evtFA psegsAS RNG Q
      (MS (arm_regsSA F FB (wz pv) (wz SA50_RET_ERR) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 96))
             a2 a3 a4 a5 a6 a7 s6 s7 (wz (FB + 96)) s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_gzerror) fc None m (seg_rom psegsAS)).

   
  Hypothesis NOTE50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (hw : word) (pv wh off r en : Z)
      (t0 t1 t2 a6 a7 s8 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx50 F FB sv -> st50 F FB RNG d s m sv hw -> room50 d0 kS d ->
    0 <= wh < 4 -> -2^63 <= off < 2^63 -> -2^63 <= r < 2^63 -> -2^31 <= en < 2^31 -> frm0 fc ->
    implMDA RNG (mNT50 wh off r en d) s
      (fun r' s' RNG' ms' => nt_post50 F FB RNG d0 m sv pv (wz wh) (wz off) s8 (wz r) s10 (snd r') s' RNG' ms')
      (MS (arm_regsSA F FB (wz pv) (wz SA50_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA50_NFMT)
             (wz wh) (wz off) (wz r) (wz en) a6 a7 (wz wh) (wz off) s8 (wz r) s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

  

  Hypothesis XKKEEP50 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC50 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m.

   
  Lemma implMDA_bindD50 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run50 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix50 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
  Lemma implMDA_ext50 : forall {A} RNG (c c' : Monad.M PStateA A) s Q ms,
    (forall s0, c s0 = c' s0) -> implMDA RNG c' s Q ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c c' s Q ms E H. unfold implMDA in *. rewrite E. exact H.
  Qed.
   
  Lemma implMDA_run_bind50 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) (r : A * DS) s Q ms,
    (forall s0, ma d s0 = mret r s0) ->
    implMDA RNG (f (fst r) (snd r)) s Q ms -> implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d r s Q ms RUN H.
    eapply (implMDA_bindD50 RNG ma f d s (fun r' s' RNG' ms' => r' = r /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run50 RNG ma (fun _ : DS => r) d s); [exact RUN|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. repeat split.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. exact H.
  Qed.

   
  Lemma step50_eq : forall (d : DS) (s0 : PStateA),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX ->
    dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                zkill_gz zser_def zser_inf zser_gz zser_fd) 50%N d s0
    = zstepS 50%N d s0.
  Proof.
    intros d s0 Cap.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA.
    cbn [dtD_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    first [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS | dbgP "STEP50EQ_A"; fail 1 ].
    change ((50 =? 27)%N) with false. change ((28 <=? 50)%N) with true.
    cbv beta iota zeta delta [bindD DslPrimD.tget pureD Monad.mret Monad.mbind ITree.ebind ITree.bind fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) Cap); reflexivity | dbgP "STEP50EQ_B"; fail 1 ].
  Qed.

   
  Lemma presFA_trans50 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
   
  Lemma s1_num50 : forall F FB sv, ctx50 F FB sv -> 0 <= ac_s1 F /\ ac_s1 F + 224 <= 2^64 /\ ac_s1 F mod 8 = 0.
  Proof.
    intros F FB sv (AOK & ESP & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & _).
    assert (AT : 0 <= ATOP).
    { pose proof ATOP_range as (R & _). assert (M0 : 0 <= ATOP_MIN) by (vm_compute; discriminate). lia. }
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    first [ split; [lia|]; split; [lia|]; clear - A32 ESP; Z.div_mod_to_equations; lia | dbgP "S1NUM50"; fail 1 ].
  Qed.
  Lemma rng_n50 : forall F FB sv RNG, ctx50 F FB sv -> fpA F RNG -> rng RNG (ac_s1 F + 112) 8.
  Proof.
    intros F FB sv RNG (AOK & ESP & _) (FP1 & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & A6 & A7 & ATP & _).
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    first [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia] | dbgP "RNGN50"; fail 1 ].
  Qed.
  Lemma st50c_fp : forall F FB RNG d s m c sv hw, st50c F FB RNG d s m c sv hw -> fpA F RNG.
  Proof. intros F FB RNG d s m c sv hw (X & _). exact X. Qed.
  Lemma st50c_mi : forall F FB RNG d s m c sv hw, st50c F FB RNG d s m c sv hw -> mem_inv psegsAS m.
  Proof. intros F FB RNG d s m c sv hw (_ & _ & _ & _ & X & _). exact X. Qed.
  Lemma st50c_glob : forall F FB RNG d s m c sv hw, st50c F FB RNG d s m c sv hw -> glob_shzSA m.
  Proof. intros F FB RNG d s m c sv hw (_ & _ & _ & _ & _ & X). exact X. Qed.
  Lemma st50c_n : forall F FB RNG d s m c sv hw, st50c F FB RNG d s m c sv hw -> rw_cells psegsAS m (ac_s1 F + 112) [C8 hw].
  Proof. intros F FB RNG d s m c sv hw (_ & _ & (_ & X) & _). exact X. Qed.

   
  Lemma post50 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (hw gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st50 F FB RNGx dx sx mx sv hw -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room50 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 50%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & ((lo & mid & DFx) & _) & DKx & _ & _) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame50 k d dx MFx K).
  Qed.

   
  Lemma tail50 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d : DS) (s : PStateA) (m0 m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) e (g : gzst) (pv wh off : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx50 F FB sv -> exit_kitA m0 -> fpk (ac_L F) RNG0 RNG ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m ->
    st50c F FB RNG d s m c sv hw -> room50 d0 0 d -> frm0 fc ->
    src50 d c slot e g pv hw -> GzBoundS.gz_runU (d_steps d0-1) g -> 0 <= wh < 4 -> -2^63 <= off < 2^63 ->
    (off <= 2^20 \/ (off = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSeekM.GZ_OFF_MAX
                     /\ wh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.SEEK_CUR /\ 0 < gztell_m g)) ->
    evtFA psegsAS RNG
      (fun ms' => implMDA RNG (tailM50 slot (h_n e) g wh off d) s
         (fun r s' RNG' ms'' => fpk (ac_L F) RNG0 RNG'
                                /\ arm_postSA librep hp AI F FB 50%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms'') ms')
      (MS (arm_regsSA F FB (wz pv) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
             (wz wh) (wz off) (wz (FB + 96)) s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz SA50_CALL) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros CTX XK FK0 PR0 S RM FRM SRC BND WHR OFFR OFFC.
    pose proof (FB50 F FB sv RNG d s m CTX (ex_intro _ c (proj1 (proj2 S)))) as (FBR & FB8 & SF0 & SF1).
    pose proof KROOM50 as (KS0 & KN0 & KSN).
    pose proof (XKLOC50 m (XKKEEP50 (arm_ctxA F FB) (winArmSA F FB) m0 m XK PR0 (st50c_glob _ _ _ _ _ _ _ _ _ S))) as LOC.
     
    unfold arm_regsSA.
    eapply (sa50_s6 _ RNG m FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    unfold tailM50.
    eapply implMDA_bindD50.
    { eapply (SEEK50 F FB RNG d0 d s m c sv hw slot e g pv wh off);
        [exact CTX| exact S| exact RM| exact SRC|exact BND|exact (XKKEEP50 _ _ _ _ XK PR0 (st50c_glob _ _ _ _ _ _ _ _ _ S))| exact WHR| exact OFFR| exact OFFC| exact LOC| exact FRM]. }
    cbv beta. intros [r g'] d6 s6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold sk_post50 in PO6.
    destruct PO6 as (FK6 & fc6 & m6 & RT6 & FRM6 & RR & PR6 & RM6 & PS6).
    destruct RT6 as (ra6 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR6 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK6) as FK06.
    pose proof (presFA_trans50 _ _ _ _ _ PR0 PR6) as PR06.
    cbv beta iota zeta.
     
    destruct (RF50 F FB RNG6 d0 d6 s6 m6 sv slot (h_n e) g' pv CTX PS6 RM6)
      as (d7 & RUN7 & RM7 & MI6 & RSB & RE & sb & CSB & KE1).
    eapply (implMDA_run_bind50 RNG6 _ _ d6 (tt, d7)); [exact RUN7|].
    cbv beta. cbn [fst snd].
     
    apply implMDA_prefix50. unfold arm_regsSA.
    eapply (sa50_err1 _ RNG6 (shadow_of FB) sb m6 FR6 fc6); [exact SF0| exact SF1| exact MI6| exact CSB| exact RSB|].
    intros m7 MU7 WM7 MI7 CS7.
    destruct (KE1 m7 MU7 WM7 MI7 CS7) as (w7 & CE7 & KE2).
     
    eapply (sa50_err2 _ RNG6 FB w7 m7 FR6 fc6); [lia| lia| exact FB8| exact MI7| exact CE7| exact RE|].
    intros m8 MU8 WM8 MI8 CE8.
    destruct (KE2 m8 MU8 WM8 MI8 CE8) as (E8 & PR68).
    eapply (GZERR50 _ F FB RNG6 d0 d7 s6 m8 sv slot (h_n e) g' pv); [exact CTX| exact E8| exact RM7| exact FRM6|].
    intros ms9 PO9. unfold gzerr_post50 in PO9.
    destruct PO9 as (y9 & fc9 & m9 & sb9 & RT9 & FRM9 & ENR & MI9 & CE9 & CS9 & RE9 & RS9 & PR89 & KN9).
    destruct RT9 as (ra9 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR9 & ->).
     
    unfold arm_regsSA.
    eapply (sa50_note _ RNG6 (V_A F) FB (shadow_of FB) (gz_errnum g') sb9 m9 FR9 fc9);
      [exact ENR| lia| lia| exact FB8| exact SF0| exact SF1| exact MI9| exact CE9| exact CS9| exact RE9| exact RS9|].
    intros m10 MU10 WM10 MI10 CS10.
    destruct (KN9 m10 MU10 WM10 MI10 CS10) as ((hw10 & S10) & PR910).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    pose proof (presFA_trans50 _ _ _ _ _ (presFA_trans50 _ _ _ _ _ (presFA_trans50 _ _ _ _ _ PR06 PR68) PR89) PR910) as PR010.
    eapply implMDA_bindD50.
    { eapply (NOTE50 F FB RNG6 d0 d7 s6 m10 sv hw10 pv wh off r (gz_errnum g'));
        [exact CTX| exact S10| exact RM7| exact WHR| exact OFFR| exact RR| exact ENR| exact FRM9]. }
    cbv beta. intros [] d11 s11' RNG11 ms11 PO11. cbn [fst snd] in PO11. unfold nt_post50 in PO11.
    destruct PO11 as (FK11 & y11 & fc11 & m11 & hw11 & RT11 & FRM11 & S11 & PR11 & RM11).
    destruct RT11 as (ra11 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR11 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK11) as FK011.
    pose proof (presFA_trans50 _ _ _ _ _ PR010 PR11) as PR011.
     
    apply (implMDA_run50 RNG11 _ (fun d1 : DS => (if r <? 0 then DSL_LIBERR else DSL_OK, d1))); [intros s0; reflexivity|].
    unfold arm_regsSA.
    eapply (sa50_s9 _ RNG11 r m11 FR11 fc11); [exact RR|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply (post50 F FB RNG0 RNG11 d0 d11 s11' m0 m11 sv hw11 _ _ (if r <? 0 then DSL_LIBERR else DSL_OK) (kS + kN));
      [exact FK011| exact S11| exact FRM11| destruct (r <? 0); unfold DSL_LIBERR, DSL_OK; lia| exact PR011| exact RM11| lia].
  Qed.

   
  Theorem SA_A50_proof :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 50%N.
  Proof.
    unfold arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM CAP GZR XK.
    assert (C28 : (28 <= 50)%N) by lia.
    pose proof (CAP C28) as CAP50. pose proof CAP50 as (CAPF & _).
    eapply (implMDA_ext50 RNG _ (zstepS 50%N d)); [intros s0; exact (step50_eq d s0 CAPF)|].
    rewrite Z50S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGz4951S.op_gz_seek.
    rewrite <- sa50_entry_arm.
    assert (CTX : ctx50 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    pose proof (s1_num50 F FB sv CTX) as (S0 & SB & S8).
    pose proof (rng_n50 F FB sv RNG CTX FPA) as RH.
    pose proof (FB50 F FB sv RNG d s m CTX MI) as (FBR & FB8 & SF0 & SF1).
    destruct (OUT50 F FB RNG d s m lo mid sv CTX FPA MI DF DK) as (w0 & MEMI & N0 & ST1).
    assert (RM0 : room50 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE)
                                       (conj DI CAP50)))). }
     
    apply implMDA_prefix50. unfold arm_regsSA.
    eapply (sa50_s0 _ RNG (ac_s1 F) (V_A F) w0 m FR fc); [exact S0| exact SB| exact S8| exact MEMI| exact N0| exact RH|].
    intros m1 MU1 WM1 MI1 N1. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (ST1 m1 MU1 WM1 MI1 N1) as [S1 PR01].
    eapply implMDA_bindD50.
    { eapply (HG50 F FB RNG d d s m1 sv); [exact CTX| exact S1| exact RM0| exact FRM|reflexivity]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold hg_post50 in PO2.
    destruct PO2 as (FK2 & pv & hw2 & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & PVR & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    pose proof (presFA_trans50 _ _ _ _ _ PR01 PR2) as PR02.
     
    destruct (RD50 4%N F FB RNG2 d d2 s2 m2 c2 sv hw2 (or_introl eq_refl) CTX S2 RM2)
      as (P1 & RDO1 & B1R & CH1 & DH1 & PW1 & FE1 & K1).
    destruct RDO1 as (V1 & PB1 & MI1' & PRE1 & PLP1 & SZV1 & SZP1 & RV1 & RP1 & FV1 & FVS1 & FP1 & FPS1).
    apply implMDA_prefix50. unfold arm_regsSA.
    eapply (sa50_s1 _ RNG2 (V_A F) c2 P1 m2 FR2 fc2);
      [exact V1| exact PB1| exact MI1'| exact PRE1| exact PLP1| exact SZV1| exact SZP1| exact RV1| exact RP1| exact FV1
      | exact FVS1| exact FP1| exact FPS1|].
    intros m3 y10 y14 y15 V3 PB3 MI3 SZV3 SZP3 MU3 WM3. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (K1 m3 V3 PB3 MI3 SZV3 SZP3 MU3 WM3) as (S3 & PR3 & RM3).
    pose proof (presFA_trans50 _ _ _ _ _ PR02 PR3) as PR03.
    eapply (implMDA_run_bind50 RNG2 _ _ d2 (choiceDA 4%N d2));
      [intros s0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.dsl_choice_runA|].
    cbv beta.
     
    destruct (RD50 6%N F FB RNG2 d (snd (choiceDA 4%N d2)) s2 m3 (set_pc c2 (u8_pc c2)) sv hw2 (or_intror eq_refl) CTX S3 RM3)
      as (P2 & RDO2 & B2R & CH2 & DH2 & PW2 & FE2 & K2).
    destruct RDO2 as (V2' & PB2 & MI2' & PRE2 & PLP2 & SZV2 & SZP2 & RV2 & RP2 & FV2 & FVS2 & FP2 & FPS2).
    apply implMDA_prefix50.
    rewrite <- FE1.
    eapply (sa50_s2 _ RNG2 (V_A F) (set_pc c2 (u8_pc c2)) P2 m3 FR2 fc2);
      [exact V2'| exact PB2| exact MI2'| exact PRE2| exact PLP2| exact SZV2| exact SZP2| exact RV2| exact RP2| exact FV2
      | exact FVS2| exact FP2| exact FPS2|].
    intros m4 y11 y12 y13 V4 PB4 MI4 SZV4 SZP4 MU4 WM4. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (K2 m4 V4 PB4 MI4 SZV4 SZP4 MU4 WM4) as (S4 & PR4 & RM4).
    pose proof (presFA_trans50 _ _ _ _ _ PR03 PR4) as PR04.
    eapply (implMDA_run_bind50 RNG2 _ _ (snd (choiceDA 4%N d2)) (choiceDA 6%N (snd (choiceDA 4%N d2))));
      [intros s0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.dsl_choice_runA|].
    cbv beta.
    rewrite CH1, CH2. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_model.wh50A _ B1R).
    set (bw := u8_val c2 P1) in *. set (bo := u8_val (set_pc c2 (u8_pc c2)) P2) in *.
    set (d3 := snd (choiceDA 4%N d2)) in *. set (d4 := snd (choiceDA 6%N d3)) in *.
    set (c4 := set_pc (set_pc c2 (u8_pc c2)) (u8_pc (set_pc c2 (u8_pc c2)))) in *.
    eapply implMDA_bindD50.
    { eapply (U16_50 F FB RNG2 d d4 s2 m4 c4 sv hw2); [exact CTX| exact S4| exact RM4| exact FRM2]. }
    cbv beta. intros mg d5 s5 RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold u16_post50 in PO5.
    destruct PO5 as (FK5 & fc5 & m5 & c5 & RT5 & FRM5 & S5 & PR5 & RM5 & MGR & DH5 & PW5).
    destruct RT5 as (ra5 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR5 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK5) as FK05.
    pose proof (presFA_trans50 _ _ _ _ _ PR04 PR5) as PR05.
    assert (WHR : 0 <= bw mod 4 < 4) by (apply Z.mod_pos_bound; lia).
    assert (C6R : 0 <= bo mod 6 < 6) by (apply Z.mod_pos_bound; lia).
     
    apply implMDA_prefix50. unfold arm_regsSA.
    eapply (sa50_s4 _ RNG5 pv m5 FR5 fc5); [exact PVR| |].
    -  
      intros PV0. destruct w as [[slot e]|]; [destruct WRES as (g & (X & _) & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run50 RNG5 _ (fun d1 : DS => (DSL_SKIP, d1))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post50 F FB RNG RNG5 d d5 s5 m m5 sv hw2 _ _ DSL_SKIP 0);
        [exact FK05| exists c5; exact S5| exact FRM5| unfold DSL_SKIP; lia| exact PR05| exact RM5| lia].
    -  
      intros PNZ. destruct w as [[slot e]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (g & SRC & BND).
      pose proof SRC as (PVP & HW2 & SL16 & HNR & HK & HPE & NTH & PWS).
      cbv beta iota zeta. rewrite HPE. cbv beta iota zeta.
      assert (SRC5 : src50 d5 c5 slot e g pv hw2).
      { repeat (split; [assumption|]). split.
        - first [ rewrite DH5, DH2, DH1; exact NTH | dbgP "SRC5DH"; fail 1 ].
        - first [ rewrite PW5, PW2, PW1; exact PWS | dbgP "SRC5PW"; fail 1 ]. }
      pose proof (st50c_mi _ _ _ _ _ _ _ _ _ S5) as MI5.
      pose proof (st50c_n _ _ _ _ _ _ _ _ _ S5) as N5. rewrite HW2 in N5.
      pose proof (st50c_fp _ _ _ _ _ _ _ _ _ S5) as FPA5.
      pose proof (rng_n50 F FB sv RNG5 CTX FPA5) as RH5.
      pose proof FPA5 as (_ & _ & RIMG5 & _).
      pose proof (off50_cases (h_n e) (bw mod 4) bo mg (gztell_m g) B2R) as (O0 & O1 & O2 & O3 & O4 & O5).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_model.off_cases50 (h_n e) (bw mod 4) (Z.to_N bo mod 6)%N mg
                    (gztell_m g) MGR) as (OFFR & OFFC).
      remember (gz_seek_off (h_n e) (bw mod 4) (Z.to_N bo mod 6)%N mg (gztell_m g)) as OFF eqn:EOFF in *.
      clear EOFF.
      eapply (sa50_s5 _ RNG5 (ac_s1 F) FB (bo mod 6) mg (h_n e) pv m5 FR5 fc5);
        [exact C6R| exact MGR| exact HNR| exact S0| exact SB| exact S8| exact FBR| exact MI5| exact N5| exact RH5
        | exact RIMG5|].
      intros pc z10 z11 CASE.
      destruct CASE as [[E PC]|[[E PC]|[[E PC]|[[E PC]|[[E PC]|[E PC]]]]]]; subst pc.
      +  
        pose proof (O0 E) as EK. subst OFF.
        eapply (tail50 F FB RNG RNG5 d d5 s5 m m5 c5 sv hw2 slot e g pv (bw mod 4) mg);
          [exact CTX| exact XK| exact FK05| exact PR05| exact S5| exact RM5| exact FRM5| exact SRC5|exact BND| exact WHR| exact OFFR
          | exact OFFC].
      +  
        pose proof (O1 E) as EK. subst OFF.
        eapply (sa50_o1 _ RNG5 mg m5 FR5 fc5).
        eapply (tail50 F FB RNG RNG5 d d5 s5 m m5 c5 sv hw2 slot e g pv (bw mod 4) (- mg));
          [exact CTX| exact XK| exact FK05| exact PR05| exact S5| exact RM5| exact FRM5| exact SRC5|exact BND| exact WHR| exact OFFR
          | exact OFFC].
      +  
        pose proof (O2 E) as EK. subst OFF.
        eapply (sa50_o2 _ RNG5 m5 FR5 fc5).
        eapply (tail50 F FB RNG RNG5 d d5 s5 m m5 c5 sv hw2 slot e g pv (bw mod 4) (- 2^63));
          [exact CTX| exact XK| exact FK05| exact PR05| exact S5| exact RM5| exact FRM5| exact SRC5|exact BND| exact WHR| exact OFFR
          | exact OFFC].
      +  
        pose proof (O3 E) as EK.
        eapply (sa50_o3 _ RNG5 (bw mod 4) m5 FR5 fc5); [exact WHR| |].
        * intros WN z10'.
          replace ((bw mod 4 =? 1) && (0 <? gztell_m g)) with false in EK
            by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; exact WN).
          cbv iota in EK. subst OFF.
          eapply (tail50 F FB RNG RNG5 d d5 s5 m m5 c5 sv hw2 slot e g pv (bw mod 4) mg);
            [exact CTX| exact XK| exact FK05| exact PR05| exact S5| exact RM5| exact FRM5| exact SRC5|exact BND| exact WHR| exact OFFR
            | exact OFFC].
        * intros W1.
          eapply (TELL50 _ F FB RNG5 d d5 s5 m5 c5 sv hw2 slot e g pv);
            [exact CTX| exact S5| exact RM5| exact SRC5| exact FRM5|].
          intros ms6 PO6. unfold tell_post50 in PO6.
          destruct PO6 as (fc6 & m6 & RT6 & FRM6 & TR & S6 & PR6).
          destruct RT6 as (ra6 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR6 & ->).
          pose proof (presFA_trans50 _ _ _ _ _ PR05 PR6) as PR06.
          unfold arm_regsSA.
          eapply (sa50_o3b _ RNG5 (gztell_m g) m6 FR6 fc6); [exact TR| |].
          -- intros TLE.
             replace ((bw mod 4 =? 1) && (0 <? gztell_m g)) with false in EK
               by (symmetry; apply andb_false_iff; right; apply Z.ltb_ge; exact TLE).
             cbv iota in EK. subst OFF.
             eapply (tail50 F FB RNG RNG5 d d5 s5 m m6 c5 sv hw2 slot e g pv (bw mod 4) mg);
               [exact CTX| exact XK| exact FK05| exact PR06| exact S6| exact RM5| exact FRM6| exact SRC5|exact BND| exact WHR
               | exact OFFR| exact OFFC].
          -- intros TGT z10'.
             replace ((bw mod 4 =? 1) && (0 <? gztell_m g)) with true in EK
               by (symmetry; apply andb_true_iff; split; [apply Z.eqb_eq; exact W1| apply Z.ltb_lt; exact TGT]).
             cbv iota in EK. subst OFF.
             eapply (tail50 F FB RNG RNG5 d d5 s5 m m6 c5 sv hw2 slot e g pv (bw mod 4) (2^63 - 1));
               [exact CTX| exact XK| exact FK05| exact PR06| exact S6| exact RM5| exact FRM6| exact SRC5|exact BND| exact WHR
               | exact OFFR| exact OFFC].
      +  
        pose proof (O4 E) as EK. subst OFF.
        eapply (sa50_o4 _ RNG5 mg m5 FR5 fc5); [exact MGR|].
        eapply (tail50 F FB RNG RNG5 d d5 s5 m m5 c5 sv hw2 slot e g pv (bw mod 4) (16 * mg));
          [exact CTX| exact XK| exact FK05| exact PR05| exact S5| exact RM5| exact FRM5| exact SRC5|exact BND| exact WHR| exact OFFR
          | exact OFFC].
      +  
        pose proof (O5 E) as EK. subst OFF.
        eapply (sa50_o5 _ RNG5 mg m5 FR5 fc5); [exact MGR|].
        eapply (tail50 F FB RNG RNG5 d d5 s5 m m5 c5 sv hw2 slot e g pv (bw mod 4) (- (16 * mg)));
          [exact CTX| exact XK| exact FK05| exact PR05| exact S5| exact RM5| exact FRM5| exact SRC5|exact BND| exact WHR| exact OFFR
          | exact OFFC].
  Qed.
End Arm50SA.
