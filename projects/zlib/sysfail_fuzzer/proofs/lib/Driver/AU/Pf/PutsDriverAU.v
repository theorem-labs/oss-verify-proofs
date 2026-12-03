(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU DispatchSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import PutsDriverWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharDriverAU.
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
#[local] Abbreviation cstr_bn := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.cstr_before_nul.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
#[local] Abbreviation dblk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgP" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Lemma mf_arm_frame47 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

Section Arm47SA.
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

  Variable LOCPS : Z.

  Variable CS47 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> vmc -> list word -> Z -> list Z -> Prop.

  Variable PS47 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Z -> list Z -> Prop.
  Variable E47 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.

  Variables kC kP kN : Z.

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.
  #[local] Abbreviation op47 :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.op_gz_puts PStateA aptrA dmA dfA psa_so set_so_psa).

  Definition mHG47 : MDA _ := DslPrimD.dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz K_GZ.

  Definition mCS47 : MDA (option (list Z)) :=
    ltac:(let t := eval cbv delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.op_gz_puts] in op47 in
          let t := eval cbv beta in t in
          lazymatch t with
          | bindD _ (fun w => bindD ?c _) => exact c
          | _ => idtac "MCS47 BODY:" t; fail 1 "mCS47: op_gz_puts is not hget ;; cstr ;; ..."
          end).
  Definition mPS47 (g : gzst) (str : list Z) : MDA (Z * gzst) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS dmA dfA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPut_m.gzputs_m hk g
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.GZ_ADDR_ANY str).
  Definition mHS47 (slot : N) (g' : gzst) (hn : Z) : MDA unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_hstore slot K_GZ (ZO_gz g') hn.
  Definition mNT47 (n r en : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "gz_puts n="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ r
       ++ DslBytes.s " err="%string ++ sdecZ en ++ [10]).

  Definition n47 (cs : list Z) : Z := Z.of_nat (List.length (cstr_bn cs)).
  Local Open Scope dmd_scope.
  Definition tailM47 (slot : N) (hn : Z) (g : gzst) (cs : list Z) : MDA Z :=
    res <- mPS47 g (cstr_bn cs) ;;
    let '(r, g') := res in
    mHS47 slot g' hn ;;;
    mNT47 (n47 cs) r (gz_errS g') ;;;
    ret (if r <? 0 then DSL_LIBERR else DSL_OK).
  Local Close Scope dmd_scope.

  Definition ctx47 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SAU_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
    /\ FB mod 64 = 0
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st47c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m
    /\ mem_inv psegsAUS m /\ glob_shzSAU m.
  Definition st47 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st47c F FB RNG d s m c sv.

  Definition cap47 (d : DS) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX.

  Definition room47 (d0 : DS) (k : Z) (d : DS) : Prop :=
    arm_roomA d0 /\ gz_roomSAU d0 /\ mfSA k d0 d /\ dinv d /\ cap47 d0 /\ d_nbits d0 = 0.

  Definition ret47 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAUS).

  Definition src47 (d : DS) (c : vmc) (slot : N) e (g : gzst) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= h_n e < 2^64
    /\ h_kind e = K_GZ /\ h_p e = Some (ZO_gz g)
    /\ nthN slot (d_h d) h_empty = e /\ nthN slot (pws c) 0 = pv.

  Definition hg_post47 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 : word)
      (w : option (N * _)) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret47 F FB (wz 2) SA47_RET_HGET (wz pv) s6 s7 s8 s9 s10 (wz (V_A F)) fc' m' ms'
         /\ frm0 fc' /\ st47c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room47 d0 0 d' /\ d_h d' = d_h d
         /\ 0 <= pv < 2^64
         /\ match w with
            | None => pv = 0
            | Some (slot, e) => exists g : gzst, src47 d' c' slot e g pv
            end.
  Definition cs_post47 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (m : mem) (c : vmc) (sv : list word)
      (pvw s7 s8 s9 s10 : word)
      (so : option (list Z)) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (svz : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret47 F FB (wz 2) SA47_RET_CSTR (wz svz) pvw s7 s8 s9 s10 (wz (V_A F)) fc' m' ms'
         /\ frm0 fc' /\ st47c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room47 d0 kC d'
         /\ 0 <= svz < 2^64 /\ d_h d' = d_h d /\ pws c' = pws c
         /\ match so with
            | None => svz = 0
            | Some cs => svz <> 0 /\ CS47 F FB RNG' d' s' m' c' sv svz cs
            end.
  Definition scan_ready F RNG m a cs :=
    0 <= n47 cs < 2^64 /\ exists slack,
      A_strlenA.strlen_okA RNG m (ac_s1 F) a (map (Z_to_bv 8) (cstr_bn cs)) slack.

  Definition ps_post47 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (slot : N) (hn pv svz : Z) (cs : list Z) (s8 s9 s10 : word)
      (r : Z) (g' : gzst) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem),
         ret47 F FB (wz (FB + 144)) SA47_RET_GZPS (wz r) (wz pv) (wz svz) s8 s9 s10 (wz (V_A F)) fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= r < 2^31
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room47 d0 (kC + kP) d'
         /\ scan_ready F RNG' m' svz cs /\ PS47 F FB RNG' d' s' m' sv slot hn g' pv svz cs.
  Definition strlen_post47 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (hn : Z) (g' : gzst) (pv svz : Z) (cs : list Z) (r : Z) (s9 s10 : word) (ms' : machine_state) : Prop :=
    exists (fc' : bv 32) (m' : mem),
      ret47 F FB (wz (FB + 144)) SA47_RET_STRLEN (wz (n47 cs)) (wz pv) (wz svz) (wz r) s9 s10 (wz (V_A F)) fc' m' ms'
      /\ frm0 fc' /\ 0 <= n47 cs < 2^64
      /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
      /\ PS47 F FB RNG d s m' sv slot hn g' pv svz cs.
  Definition gzerr_post47 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (g' : gzst) (pv : Z) (s7 s8 s9 s10 : word) (ms' : machine_state) : Prop :=
    exists (a0 : word) (fc' : bv 32) (m' : mem) (sb' : bv 8),
      ret47 F FB (wz (FB + 144)) SA47_RET_ERR a0 (wz pv) s7 s8 s9 s10 (wz (V_A F)) fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= gz_errS g' < 2^31
      /\ mem_inv psegsAUS m'
      /\ rw_cells psegsAUS m' (FB + 144) [C4 (wz (gz_errS g'))]
      /\ rw_cells psegsAUS m' (shadow_of FB + 18) [C1 sb']
      /\ rng RNG (FB + 144) 4 /\ rng RNG (shadow_of FB + 18) 1
      /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
      /\ forall m4 : mem, munch [(shadow_of FB + 18, shadow_of FB + 19)] m' m4 -> wmono psegsAUS m' m4 ->
           mem_inv psegsAUS m4 -> rw_cells psegsAUS m4 (shadow_of FB + 18) [C1 (Z_to_bv 8 (-8))] ->
           st47 F FB RNG d s m4 sv
           /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m' m4.
  Definition nt_post47 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (pv n r : Z) (s9 s10 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret47 F FB (wz (FB + 144)) SA47_RET_NOTE a0 (wz pv) (wz n) (wz r) s9 s10 (wz (V_A F)) fc' m' ms'
         /\ frm0 fc' /\ st47 F FB RNG' d' s' m' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room47 d0 (kC + kP + kN) d'.

  Definition Z47S_stmt : Prop := zstepS 47%N = op47.
  Definition KROOM47_stmt : Prop := 0 <= kC /\ 0 <= kP /\ 0 <= kN /\ kC + kP + kN <= 64.

  Definition FB47_stmt : Prop := forall (F : actxA) (FB : Z) (sv : list word), ctx47 F FB sv ->
    0 <= FB < 2^47 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 32 <= 2^64.

  Definition HG47_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx47 F FB sv -> st47 F FB RNG d s m sv -> room47 d0 0 d -> frm0 fc ->
    implMDA RNG (mHG47 d) s
      (fun r s' RNG' ms' => hg_post47 F FB RNG d0 d m sv s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA47_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 5) (wz 0)
             a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)).

  Definition CSTR47_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (c : vmc) (sv : list word)
      (pvw t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx47 F FB sv -> st47c F FB RNG d s m c sv -> room47 d0 0 d -> frm0 fc ->
    implMDA RNG (mCS47 d) s
      (fun r s' RNG' ms' => cs_post47 F FB RNG d0 d m c sv pvw s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA47_RET_CSTR) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 4096) a2 a3 a4 a5
             a6 a7 pvw s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_cstr) fc None m (seg_rom psegsAUS)).

  Definition GZPUTS47_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (c : vmc) (sv : list word) (slot : N) e (g : gzst) (pv svz : Z) (cs : list Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx47 F FB sv -> st47c F FB RNG d s m c sv -> room47 d0 kC d -> d_h d = d_h d0 -> src47 d c slot e g pv ->
    0 < svz < 2^64 -> CS47 F FB RNG d s m c sv svz cs ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mPS47 g (cstr_bn cs) d) s
      (fun r s' RNG' ms' => ps_post47 F FB RNG d0 m sv slot (h_n e) pv svz cs s8 s9 s10 (fst (fst r)) (snd (fst r)) (snd r)
                              s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 144)) (wz SA47_RET_GZPS) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz svz) a2
             a3 a4 a5 a6 a7 (wz pv) (wz svz) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_gzputs) fc None m (seg_rom psegsAUS)).

  Definition STRLEN47_stmt : Prop := forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS)
      (s : PStateA) (m : mem) (sv : list word) (slot : N) (hn : Z) (g' : gzst) (pv svz : Z) (cs : list Z) (r : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx47 F FB sv -> scan_ready F RNG m svz cs -> PS47 F FB RNG d s m sv slot hn g' pv svz cs -> room47 d0 (kC + kP) d -> frm0 fc ->
    (forall ms' : machine_state, strlen_post47 F FB RNG d s m sv slot hn g' pv svz cs r s9 s10 ms' ->
       evtFA psegsAUS RNG Q ms') ->
    evtFA psegsAUS RNG Q
      (MS (arm_regsSAU F FB (wz (FB + 144)) (wz SA47_RET_STRLEN) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz svz) a1
             a2 a3 a4 a5 a6 a7 (wz pv) (wz svz) (wz r) s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz SA47_STRLEN) fc None m (seg_rom psegsAUS)).

  Definition RF47_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (slot : N) (hn : Z) (g' : gzst) (pv svz : Z) (cs : list Z),
    ctx47 F FB sv -> PS47 F FB RNG d s m sv slot hn g' pv svz cs -> room47 d0 (kC + kP) d ->
    exists d2 : DS,
      (forall s0 : PStateA, mHS47 slot g' hn d s0 = mret (tt, d2) s0)
      /\ room47 d0 (kC + kP) d2
      /\ mem_inv psegsAUS m
      /\ rng RNG (shadow_of FB + 18) 1 /\ rng RNG (FB + 144) 4
      /\ exists sb : bv 8,
           rw_cells psegsAUS m (shadow_of FB + 18) [C1 sb]
           /\ forall m1 : mem, munch [(shadow_of FB + 18, shadow_of FB + 19)] m m1 -> wmono psegsAUS m m1 ->
                mem_inv psegsAUS m1 -> rw_cells psegsAUS m1 (shadow_of FB + 18) [C1 (Z_to_bv 8 4)] ->
                exists w : word,
                  rw_cells psegsAUS m1 (FB + 144) [C4 w]
                  /\ forall m2 : mem, munch [(FB + 144, FB + 148)] m1 m2 -> wmono psegsAUS m1 m2 -> mem_inv psegsAUS m2 ->
                       rw_cells psegsAUS m2 (FB + 144) [C4 (wz 0)] ->
                       E47 F FB RNG d2 s m2 sv slot hn g' pv
                       /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m2.

  Definition GZERR47_stmt : Prop := forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS)
      (s : PStateA) (m : mem) (sv : list word) (slot : N) (hn : Z) (g' : gzst) (pv : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx47 F FB sv -> E47 F FB RNG d s m sv slot hn g' pv -> room47 d0 (kC + kP) d -> frm0 fc ->
    (forall ms' : machine_state, gzerr_post47 F FB RNG d s m sv g' pv s7 s8 s9 s10 ms' -> evtFA psegsAUS RNG Q ms') ->
    evtFA psegsAUS RNG Q
      (MS (arm_regsSAU F FB (wz (FB + 144)) (wz SA47_RET_ERR) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 144))
             a2 a3 a4 a5 a6 a7 (wz pv) s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_gzerror) fc None m (seg_rom psegsAUS)).

  Definition NOTE47_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (pv n r en : Z)
      (t0 t1 t2 a5 a6 a7 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx47 F FB sv -> st47 F FB RNG d s m sv -> room47 d0 (kC + kP) d ->
    0 <= n < 2^64 -> -2^31 <= r < 2^31 -> -2^31 <= en < 2^31 -> frm0 fc ->
    implMDA RNG (mNT47 n r en d) s
      (fun r' s' RNG' ms' => nt_post47 F FB RNG d0 m sv pv n r s9 s10 (snd r') s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 144)) (wz SA47_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F))
             (wz SA47_NFMT) (wz n) (wz r) (wz en) a5 a6 a7 (wz pv) (wz n) (wz r) s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).

  Hypothesis Z47S : Z47S_stmt.
  Hypothesis KROOM47 : KROOM47_stmt.
  Hypothesis FB47 : FB47_stmt.
  Hypothesis HG47 : HG47_stmt.
  Hypothesis CSTR47 : CSTR47_stmt.
  Hypothesis GZPUTS47 : GZPUTS47_stmt.
  Hypothesis STRLEN47 : STRLEN47_stmt.
  Hypothesis RF47 : RF47_stmt.
  Hypothesis GZERR47 : GZERR47_stmt.
  Hypothesis NOTE47 : NOTE47_stmt.

  Hypothesis XKKEEP47 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DispatchSAU.EXIT_KIT_KEEP_lawA AI exit_kitA.

  Hypothesis FALIGN : forall F FB RNG d s m c, MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> FB mod 64 = 0.

  Lemma implMDA_bindD47 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run47 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAUS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix47 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
  Lemma implMDA_ext47 : forall {A} RNG (c c' : Monad.M PStateA A) s Q ms,
    (forall s0, c s0 = c' s0) -> implMDA RNG c' s Q ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c c' s Q ms E H. unfold implMDA in *. rewrite E. exact H.
  Qed.

  Lemma implMDA_run_bind47 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) (r : A * DS) s Q ms,
    (forall s0, ma d s0 = mret r s0) ->
    implMDA RNG (f (fst r) (snd r)) s Q ms -> implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d r s Q ms RUN H.
    eapply (implMDA_bindD47 RNG ma f d s (fun r' s' RNG' ms' => r' = r /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run47 RNG ma (fun _ : DS => r) d s); [exact RUN|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. repeat split.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. exact H.
  Qed.

  Lemma step47_eq : forall (d : DS) (s0 : PStateA),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX ->
    dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                zkill_gz zser_def zser_inf zser_gz zser_fd) 47%N d s0
    = zstepS 47%N d s0.
  Proof.
    intros d s0 Cap.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA.
    cbn [dtD_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    first [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS | dbgP "STEP47EQ_A"; fail 1 ].
    change ((47 =? 27)%N) with false. change ((28 <=? 47)%N) with true.
    cbv beta iota zeta delta [bindD DslPrimD.tget pureD Monad.mret Monad.mbind ITree.ebind ITree.bind fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) Cap); reflexivity | dbgP "STEP47EQ_B"; fail 1 ].
  Qed.

  Local Open Scope dmd_scope.
  Lemma op47_eq : forall d : DS,
    op47 d
    = bindD mHG47 (fun w => bindD mCS47 (fun so =>
        match gz_of w, so with
        | Some (slot, hn, g), Some cs => tailM47 slot hn g cs
        | _, _ => ret DSL_SKIP
        end)) d.
  Proof. intros d. reflexivity. Qed.
  Local Close Scope dmd_scope.

  Lemma presFA_trans47 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma st47c_glob : forall F FB RNG d s m c sv, st47c F FB RNG d s m c sv -> glob_shzSAU m.
  Proof. intros F FB RNG d s m c sv (_ & _ & _ & _ & _ & X). exact X. Qed.

  Lemma post47 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st47 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> room47 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSAU librep hp AI F FB 47%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSAU F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SAU_DEPI) fcx None mx (seg_rom psegsAUS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx & _ & _) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSAU.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame47 k d dx MFx K).
  Qed.

  Lemma tail47 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d : DS) (s : PStateA) (m0 m : mem) (c : vmc)
      (sv : list word) (slot : N) e (g : gzst) (pv svz : Z) (cs : list Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx47 F FB sv -> exit_kitA m0 -> fpk (ac_L F) RNG0 RNG ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
    st47c F FB RNG d s m c sv -> room47 d0 kC d -> d_h d = d_h d0 -> frm0 fc ->
    src47 d c slot e g pv -> 0 < svz < 2^64 -> CS47 F FB RNG d s m c sv svz cs ->
    implMDA RNG (tailM47 slot (h_n e) g cs d) s
      (fun r s' RNG' ms'' => fpk (ac_L F) RNG0 RNG'
                             /\ arm_postSAU librep hp AI F FB 47%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms'')
      (MS (arm_regsSAU F FB (wz (FB + 144)) (wz SA47_RET_GZPS) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz svz) a2
             a3 a4 a5 a6 a7 (wz pv) (wz svz) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_gzputs) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fc. intros CTX XK FK0 PR0 S RM DH0 FRM SRC SVR CSF.
    pose proof (FB47 F FB sv CTX) as (FBR & FB8 & SF0 & SF1).
    pose proof KROOM47 as (KC0 & KP0 & KN0 & KPN).
    pose proof (XKKEEP47 (arm_ctxA F FB) (winArmSAU F FB) m0 m XK PR0 (st47c_glob _ _ _ _ _ _ _ _ S)) as LOC.

    unfold tailM47.
    eapply implMDA_bindD47.
    { first [ eapply (GZPUTS47 F FB RNG d0 d s m c sv slot e g pv svz cs);
                [exact CTX| exact S| exact RM| exact DH0| exact SRC| exact SVR| exact CSF| exact LOC| exact FRM]
            | dbgP "T47_GZPUTS"; fail 1 ]. }
    cbv beta. intros [r g'] d6 s6' RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold ps_post47 in PO6.
    destruct PO6 as (FK6 & fc6 & m6 & RT6 & FRM6 & RR & PR6 & RM6 & SC6 & PS6).
    destruct RT6 as (ra6 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR6 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK6) as FK06.
    pose proof (presFA_trans47 _ _ _ _ _ PR0 PR6) as PR06.
    cbv beta iota zeta.

    apply implMDA_prefix47. unfold arm_regsSAU.
    first [ eapply (sa47_s3 _ RNG6 m6 FR6 fc6) | dbgP "T47_S3"; fail 1 ].
    first [ eapply (STRLEN47 _ F FB RNG6 d0 d6 s6' m6 sv slot (h_n e) g' pv svz cs r);
              [exact CTX| exact SC6| exact PS6| exact RM6| exact FRM6|]
          | dbgP "T47_STRLEN"; fail 1 ].
    intros ms7 PO7. unfold strlen_post47 in PO7.
    destruct PO7 as (fc7 & m7 & RT7 & FRM7 & NR & PR67 & PS7).
    destruct RT7 as (ra7 & w0 & w1 & w2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & w3 & w4 & w5 & w6 & FR7 & ->).
    pose proof (presFA_trans47 _ _ _ _ _ PR06 PR67) as PR07.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.

    destruct (RF47 F FB RNG6 d0 d6 s6' m7 sv slot (h_n e) g' pv svz cs CTX PS7 RM6)
      as (d7 & RUN7 & RM7 & MI7 & RSB & RE & sb & CSB & KE1).
    first [ eapply (implMDA_run_bind47 RNG6 _ _ d6 (tt, d7)); [exact RUN7|] | dbgP "T47_RF"; fail 1 ].
    cbv beta. cbn [fst snd].

    apply implMDA_prefix47. unfold arm_regsSAU.
    first [ eapply (sa47_err1 _ RNG6 (shadow_of FB) sb m7 FR7 fc7); [exact SF0| exact SF1| exact MI7| exact CSB| exact RSB|]
          | dbgP "T47_ERR1"; fail 1 ].
    intros m8 MU8 WM8 MI8 CS8.
    destruct (KE1 m8 MU8 WM8 MI8 CS8) as (w8 & CE8 & KE2).

    first [ eapply (sa47_err2 _ RNG6 FB w8 m8 FR7 fc7); [lia| lia| exact FB8| exact MI8| exact CE8| exact RE|]
          | dbgP "T47_ERR2"; fail 1 ].
    intros m9 MU9 WM9 MI9 CE9.
    destruct (KE2 m9 MU9 WM9 MI9 CE9) as (E9 & PR79).
    first [ eapply (GZERR47 _ F FB RNG6 d0 d7 s6' m9 sv slot (h_n e) g' pv); [exact CTX| exact E9| exact RM7| exact FRM7|]
          | dbgP "T47_GZERR"; fail 1 ].
    intros ms10 PO10. unfold gzerr_post47 in PO10.
    destruct PO10 as (y10 & fc10 & m10 & sb10 & RT10 & FRM10 & ENR & MI10 & CE10 & CS10 & RE10 & RS10 & PR910 & KN10).
    destruct RT10 as (ra10 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR10 & ->).

    unfold arm_regsSAU.
    first [ eapply (sa47_note _ RNG6 (V_A F) FB (shadow_of FB) (gz_errS g') sb10 m10 FR10 fc10);
              [exact ENR| lia| lia| exact FB8| exact SF0| exact SF1| exact MI10| exact CE10| exact CS10| exact RE10| exact RS10|]
          | dbgP "T47_NOTEW"; fail 1 ].
    intros m11 MU11 WM11 MI11 CS11.
    destruct (KN10 m11 MU11 WM11 MI11 CS11) as (S11 & PR1011).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    pose proof (presFA_trans47 _ _ _ _ _ (presFA_trans47 _ _ _ _ _ (presFA_trans47 _ _ _ _ _ PR07 PR79) PR910) PR1011) as PR011.
    eapply implMDA_bindD47.
    { first [ eapply (NOTE47 F FB RNG6 d0 d7 s6' m11 sv pv (n47 cs) r (gz_errS g'));
                [exact CTX| exact S11| exact RM7| exact NR| exact RR| exact ENR| exact FRM10]
            | dbgP "T47_NOTE"; fail 1 ]. }
    cbv beta. intros [] d12 s12' RNG12 ms12 PO12. cbn [fst snd] in PO12. unfold nt_post47 in PO12.
    destruct PO12 as (FK12 & y12 & fc12 & m12 & RT12 & FRM12 & S12 & PR12 & RM12).
    destruct RT12 as (ra12 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR12 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK12) as FK012.
    pose proof (presFA_trans47 _ _ _ _ _ PR011 PR12) as PR012.

    first [ apply (implMDA_run47 RNG12 _ (fun d1 : DS => (if r <? 0 then DSL_LIBERR else DSL_OK, d1))); [intros s0; reflexivity|]
          | dbgP "T47_RET"; fail 1 ].
    unfold arm_regsSAU.
    first [ eapply (sa47_s9 _ RNG12 r m12 FR12 fc12); [exact RR|] | dbgP "T47_S9"; fail 1 ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    first [ eapply (post47 F FB RNG0 RNG12 d0 d12 s12' m0 m12 sv _ _ (if r <? 0 then DSL_LIBERR else DSL_OK) (kC + kP + kN));
              [exact FK012| exact S12| exact FRM12| destruct (r <? 0); unfold DSL_LIBERR, DSL_OK; lia| exact PR012| exact RM12| lia]
          | dbgP "T47_POST"; fail 1 ].
  Qed.

  Theorem sa47_core :
    arm_stmtSAUx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 47%N.
  Proof using All.
    unfold arm_stmtSAUx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM CAP GZR XK.
    assert (C28 : (28 <= 47)%N) by lia.
    pose proof (CAP C28) as CAP47. pose proof CAP47 as CAPF.
    pose proof KROOM47 as (KC0 & KP0 & KN0 & KPN).
    eapply (implMDA_ext47 RNG _ (zstepS 47%N d)); [intros s0; exact (step47_eq d s0 CAPF)|].
    pose proof Z47S as Z47E. unfold Z47S_stmt in Z47E.
    first [ rewrite Z47E | dbgP "C47_Z47"; fail 1 ]. clear Z47E.
    first [ rewrite op47_eq | dbgP "C47_OPEQ"; fail 1 ].
    rewrite <- sa47_entry_arm.
    assert (FB64: FB mod 64 = 0) by (destruct MI as [cc mm]; exact (FALIGN _ _ _ _ _ _ _ mm)).
    assert (CTX : ctx47 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj FB64 (conj LSV RSV))))).
    destruct MI as (c0 & MC0).

    destruct (CharDriverAU.memory_facts librep hp AI _ _ _ _ _ _ MC0) as [MEMI GLOB].
    assert (S0 : st47 F FB RNG d s m sv).
    { exists c0. exact (conj FPA (conj MC0 (conj (ex_intro _ lo (ex_intro _ mid DF)) (conj DK (conj MEMI GLOB))))). }
    assert (RM0 : room47 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE)
                                       (conj DI (conj CAP47 NB0))))). }

    apply implMDA_prefix47. unfold arm_regsSAU.
    first [ eapply (sa47_s0 _ RNG m FR fc) | dbgP "C47_S0"; fail 1 ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD47.
    { first [ eapply (HG47 F FB RNG d d s m sv); [exact CTX| exact S0| exact RM0| exact FRM] | dbgP "C47_HG"; fail 1 ]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold hg_post47 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & DH2 & PVR & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).

    apply implMDA_prefix47. unfold arm_regsSAU.
    first [ eapply (sa47_s1 _ RNG2 m2 FR2 fc2) | dbgP "C47_S1"; fail 1 ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD47.
    { first [ eapply (CSTR47 F FB RNG2 d d2 s2 m2 c2 sv (wz pv)); [exact CTX| exact S2| exact RM2| exact FRM2]
            | dbgP "C47_CSTR"; fail 1 ]. }
    cbv beta. intros so d5 s5 RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold cs_post47 in PO5.
    destruct PO5 as (FK5 & svz & fc5 & m5 & c5 & RT5 & FRM5 & S5 & PR5 & RM5 & SVR & DH5 & PW5 & SORES).
    destruct RT5 as (ra5 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR5 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK5) as FK05.
    pose proof (presFA_trans47 _ _ _ _ _ PR2 PR5) as PR05.

    apply implMDA_prefix47. unfold arm_regsSAU.
    first [ eapply (sa47_s2 _ RNG5 FB pv svz m5 FR5 fc5); [exact PVR| exact SVR| | |] | dbgP "C47_S2"; fail 1 ].
    -
      intros PV0. destruct w as [[slot e]|]; [destruct WRES as (g & (X & _)); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      first [ apply (implMDA_run47 RNG5 _ (fun d1 : DS => (DSL_SKIP, d1))); [intros s0; destruct so; reflexivity|]
            | dbgP "C47_SKIPRUN0"; fail 1 ].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      first [ eapply (post47 F FB RNG RNG5 d d5 s5 m m5 sv _ _ DSL_SKIP kC);
                [exact FK05| exists c5; exact S5| exact FRM5| unfold DSL_SKIP; lia| exact PR05| exact RM5| lia]
            | dbgP "C47_SKIPPOST0"; fail 1 ].
    -
      intros PNZ SVZ. destruct w as [[slot e]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (g & SRC).
      pose proof SRC as (PVP & SL16 & HNR & HK & HPE & NTH & PWS).
      destruct so as [cs|]; [destruct SORES as (X & _); exfalso; exact (X SVZ)|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      first [ apply (implMDA_run47 RNG5 _ (fun d1 : DS => (DSL_SKIP, d1)));
                [intros s0; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_of]; rewrite HPE; reflexivity|]
            | dbgP "C47_SKIPRUN1"; fail 1 ].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      first [ eapply (post47 F FB RNG RNG5 d d5 s5 m m5 sv _ _ DSL_SKIP kC);
                [exact FK05| exists c5; exact S5| exact FRM5| unfold DSL_SKIP; lia| exact PR05| exact RM5| lia]
            | dbgP "C47_SKIPPOST1"; fail 1 ].
    -
      intros PNZ SNZ. destruct w as [[slot e]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (g & SRC).
      pose proof SRC as (PVP & SL16 & HNR & HK & HPE & NTH & PWS).
      destruct so as [cs|]; [| exfalso; exact (SNZ SORES)].
      destruct SORES as (_ & CSF).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_of]. rewrite HPE. cbv beta iota zeta.
      assert (SRC5 : src47 d5 c5 slot e g pv).
      { repeat (split; [assumption|]). split.
        - first [ rewrite DH5; exact NTH | dbgP "SRC5DH"; fail 1 ].
        - first [ rewrite PW5; exact PWS | dbgP "SRC5PW"; fail 1 ]. }
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      first [ eapply (tail47 F FB RNG RNG5 d d5 s5 m m5 c5 sv slot e g pv svz cs);
                [exact CTX| exact XK| exact FK05| exact PR05| exact S5| exact RM5| exact (eq_trans DH5 DH2)| exact FRM5
                | exact SRC5| lia| exact CSF]
            | dbgP "C47_TAIL"; fail 1 ].
  Qed.
End Arm47SA.
