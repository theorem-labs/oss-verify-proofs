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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk ZHooksS GzqS GzFlushM DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_A49.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A49_walk.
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
#[local] Abbreviation gz_errnum := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gz_errnum.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgP" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
Lemma mf_arm_frame49 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

 
Lemma mod64_s32_49A : forall r, -2^31 <= r < 2^31 -> (r mod 2^64 =? 0) = (r =? 0).
Proof.
  intros r R. destruct (Z.le_gt_cases 0 r) as [P|P].
  - rewrite Z.mod_small by lia. reflexivity.
  - replace (r mod 2^64) with (r + 2^64)
      by (rewrite <- (Z.mod_add r 1 (2^64)) by lia; rewrite Z.mod_small by lia; lia).
    destruct (Z.eqb_spec (r + 2^64) 0); destruct (Z.eqb_spec r 0); first [reflexivity | (exfalso; lia)].
Qed.

 
Lemma z64_mod49A : forall r, Z_to_bv 64 r = Z_to_bv 64 (r mod 2^64).
Proof.
  intros r.
  first [ (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
           change (2 ^ Z.of_N 64) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity)
        | (rewrite <- unsigned_lit_wrap; symmetry; apply Z_to_bv_bv_unsigned)
        | (dbgP "Z64MOD49"; fail 1) ].
Qed.

Section Arm49SA.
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
  

  Variable PS49 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
  Variable E49 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
   
  Variables kF kN : Z.

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

   
  Definition mHG49 : MDA _ := DslPrimD.dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz K_GZ.
  Definition mFL49 (g : gzst) (fl : Z) : MDA (Z * gzst) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS dmA dfA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzFlushM.gzflush_m hk g fl).
  Definition mHS49 (slot : N) (g' : gzst) (hn : Z) : MDA unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore slot K_GZ (ZO_gz g') hn.
  Definition mNT49 (fl r en : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "gz_flush fl="%string ++ sdecZ fl ++ DslBytes.s " rc="%string ++ sdecZ r
       ++ DslBytes.s " err="%string ++ sdecZ en ++ [10]).
  Local Open Scope dmd_scope.
  Definition tailM49 (slot : N) (hn : Z) (g : gzst) (fl : Z) : MDA Z :=
    res <- mFL49 g fl ;;
    let '(r, g') := res in
    mHS49 slot g' hn ;;;
    mNT49 fl r (gz_errnum g') ;;;
    ret (if r =? 0 then DSL_OK else DSL_LIBERR).
  Local Close Scope dmd_scope.

   
  Hypothesis FALIGN : forall F FB RNG d s m c, MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> FB mod 64 = 0.
  Definition ctx49 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ FB mod 64 = 0 /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st49c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m
    /\ mem_inv psegsAS m /\ glob_shzSA m.
  Definition st49 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st49c F FB RNG d s m c sv.
   
  Definition cap49 (d : DS) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).
   
  Definition room49 (d0 : DS) (k : Z) (d : DS) : Prop :=
    arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d /\ cap49 d0.
   
  Definition ret49 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
   
  Definition src49 (d : DS) (c : vmc) (slot : N) e (g : gzst) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= h_n e < 2^64
    /\ h_kind e = K_GZ /\ h_p e = Some (ZO_gz g)
    /\ nthN slot (d_h d) h_empty = e /\ nthN slot (pws c) 0 = pv /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d-1) g.
   
  Definition rd_ok49 (F : actxA) (RNG : footprint) (m : mem) (c : vmc) (P : list byte) : Prop :=
    VAT psegsAS m (V_A F) c /\ u8ro psegsAS m (mv_prog c) P /\ mem_inv psegsAS m /\ u8_pre (V_A F) c P
    /\ 0 < mv_prog_len c
    /\ shz0 psegsAS m (V_A F) VSIZE /\ shz psegsAS m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c)
    /\ rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
    /\ rng RNG (mv_prog c) (mv_prog_len c)
    /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).

   
  Definition hg_post49 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 : word)
      (w : option (N * _)) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret49 F FB (wz 2) SA49_RET_HGET (wz pv) s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ st49c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room49 d0 0 d'
         /\ 0 <= pv < 2^64
         /\ match w with
            | None => pv = 0
            | Some (slot, e) => exists g : gzst, src49 d' c' slot e g pv
            end.
  Definition fl_post49 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (slot : N) (hn pv fl : Z) (s8 s9 s10 : word)
      (r : Z) (g' : gzst) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem),
         ret49 F FB (wz (FB + 112)) SA49_RET_GZFL (wz r) (wz pv) (wz fl) s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= r < 2^31
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room49 d0 kF d'
         /\ PS49 F FB RNG' d' s' m' sv slot hn g' pv.
  Definition gzerr_post49 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (g' : gzst) (pv : Z) (s7 s8 s9 s10 : word) (ms' : machine_state) : Prop :=
    exists (a0 : word) (fc' : bv 32) (m' : mem) (sb' : bv 8),
      ret49 F FB (wz (FB + 112)) SA49_RET_GZERR a0 (wz pv) s7 s8 s9 s10 (wz SHB) fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= gz_errnum g' < 2^31
      /\ mem_inv psegsAS m'
      /\ rw_cells psegsAS m' (FB + 112) [C4 (wz (gz_errnum g'))]
      /\ rw_cells psegsAS m' (shadow_of FB + 14) [C1 sb']
      /\ rng RNG (FB + 112) 4 /\ rng RNG (shadow_of FB + 14) 1
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ forall m4 : mem, munch [(shadow_of FB + 14, shadow_of FB + 15)] m' m4 -> wmono psegsAS m' m4 ->
           mem_inv psegsAS m4 -> rw_cells psegsAS m4 (shadow_of FB + 14) [C1 (Z_to_bv 8 (-8))] ->
           st49 F FB RNG d s m4 sv
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m' m4.
  Definition nt_post49 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (pv : Z) (s7 s8 s9 s10 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret49 F FB (wz (FB + 112)) SA49_RET_NOTE a0 (wz pv) s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ st49 F FB RNG' d' s' m' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room49 d0 (kF + kN) d'.

   
  Hypothesis Z49S : zstepS 49%N
    = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGz4951S.op_gz_flush PStateA aptrA dmA dfA psa_so set_so_psa.
  Hypothesis KROOM49 : 0 <= kF /\ 0 <= kN /\ kF + kN <= 64.

   
  Definition FB49_stmt : Prop := forall (F : actxA) (FB : Z) (sv : list word), ctx49 F FB sv ->
    0 <= FB < 2^47 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 32 <= 2^64.
  Hypothesis FB49 : FB49_stmt.

   
  Definition HG49_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx49 F FB sv -> st49 F FB RNG d s m sv -> room49 d0 0 d -> gz_roomSA d -> frm0 fc ->
    implMDA RNG (mHG49 d) s
      (fun r s' RNG' ms' => hg_post49 F FB RNG d0 m sv s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA49_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 5)
             (wz 0) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)).
  Hypothesis HG49 : HG49_stmt.

  

  Definition RD49_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word),
    ctx49 F FB sv -> st49c F FB RNG d s m c sv -> room49 d0 0 d ->
    exists P : list byte,
      rd_ok49 F RNG m c P
      /\ 0 <= u8_val c P < 256
      /\ (forall s0 : PStateA, (DslPrimD.dsl_choice 9%N : MDA N) d s0 = mret (choiceDA 9%N d) s0)
      /\ Z.of_N (fst (choiceDA 9%N d)) = u8_val c P mod 9
      /\ d_h (snd (choiceDA 9%N d)) = d_h d
      /\ pws (set_pc c (u8_pc c)) = pws c
      /\ forall m' : mem,
           VAT psegsAS m' (V_A F) (set_pc c (u8_pc c)) -> u8ro psegsAS m' (mv_prog c) P -> mem_inv psegsAS m' ->
           shz0 psegsAS m' (V_A F) VSIZE -> shz psegsAS m' (mv_prog c) (mv_prog_len c) ->
           munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
           st49c F FB RNG (snd (choiceDA 9%N d)) s m' (set_pc c (u8_pc c)) sv
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
           /\ room49 d0 0 (snd (choiceDA 9%N d)).
  Hypothesis RD49 : RD49_stmt.

   
  Definition FLUSH49_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) e (g : gzst) (pv fl : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx49 F FB sv -> st49c F FB RNG d s m c sv -> room49 d0 0 d -> src49 d c slot e g pv ->
    -1 <= fl < 8 ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mFL49 g fl d) s
      (fun r s' RNG' ms' => fl_post49 F FB RNG d0 m sv slot (h_n e) pv fl s8 s9 s10 (fst (fst r)) (snd (fst r)) (snd r)
                              s' RNG' ms')
      (MS (arm_regsSA F FB (wz (FB + 112)) (wz SA49_RET_GZFL) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz fl)
             a2 a3 a4 a5 a6 a7 (wz pv) (wz fl) s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_gzflush) fc None m (seg_rom psegsAS)).
  Hypothesis FLUSH49 : FLUSH49_stmt.

   
  Definition RF49_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (hn : Z) (g' : gzst) (pv : Z),
    ctx49 F FB sv -> PS49 F FB RNG d s m sv slot hn g' pv -> room49 d0 kF d ->
    exists d2 : DS,
      (forall s0 : PStateA, mHS49 slot g' hn d s0 = mret (tt, d2) s0)
      /\ room49 d0 kF d2
      /\ mem_inv psegsAS m
      /\ rng RNG (shadow_of FB + 14) 1 /\ rng RNG (FB + 112) 4
      /\ exists sb : bv 8,
           rw_cells psegsAS m (shadow_of FB + 14) [C1 sb]
           /\ forall m1 : mem, munch [(shadow_of FB + 14, shadow_of FB + 15)] m m1 -> wmono psegsAS m m1 ->
                mem_inv psegsAS m1 -> rw_cells psegsAS m1 (shadow_of FB + 14) [C1 (Z_to_bv 8 4)] ->
                exists w : word,
                  rw_cells psegsAS m1 (FB + 112) [C4 w]
                  /\ forall m2 : mem, munch [(FB + 112, FB + 116)] m1 m2 -> wmono psegsAS m1 m2 -> mem_inv psegsAS m2 ->
                       rw_cells psegsAS m2 (FB + 112) [C4 (wz 0)] ->
                       E49 F FB RNG d2 s m2 sv slot hn g' pv
                       /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m2.
  Hypothesis RF49 : RF49_stmt.

  

  Definition GZERR49_stmt : Prop := forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA)
      (m : mem) (sv : list word) (slot : N) (hn : Z) (g' : gzst) (pv : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx49 F FB sv -> E49 F FB RNG d s m sv slot hn g' pv -> room49 d0 kF d -> frm0 fc ->
    (forall ms' : machine_state, gzerr_post49 F FB RNG d s m sv g' pv s7 s8 s9 s10 ms' -> evtFA psegsAS RNG Q ms') ->
    evtFA psegsAS RNG Q
      (MS (arm_regsSA F FB (wz (FB + 112)) (wz SA49_RET_GZERR) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 112))
             a2 a3 a4 a5 a6 a7 (wz pv) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_gzerror) fc None m (seg_rom psegsAS)).
  Hypothesis GZERR49 : GZERR49_stmt.

   
  Definition NOTE49_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (pv fl r en : Z)
      (t0 t1 t2 a5 a6 a7 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx49 F FB sv -> st49 F FB RNG d s m sv -> room49 d0 kF d ->
    -1 <= fl < 8 -> -2^31 <= r < 2^31 -> -2^31 <= en < 2^31 -> frm0 fc ->
    implMDA RNG (mNT49 fl r en d) s
      (fun r' s' RNG' ms' => nt_post49 F FB RNG d0 m sv pv (wz fl) (wz r) s9 s10 (snd r') s' RNG' ms')
      (MS (arm_regsSA F FB (wz (FB + 112)) (wz SA49_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA49_FMT)
             (wz fl) (wz r) (wz en) a5 a6 a7 (wz pv) (wz fl) (wz r) s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).
  Hypothesis NOTE49 : NOTE49_stmt.

  

  Hypothesis XKKEEP49 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.


   
  Lemma implMDA_bindD49 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run49 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix49 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
  Lemma implMDA_ext49 : forall {A} RNG (c c' : Monad.M PStateA A) s Q ms,
    (forall s0, c s0 = c' s0) -> implMDA RNG c' s Q ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c c' s Q ms E H. unfold implMDA in *. rewrite E. exact H.
  Qed.
   
  Lemma implMDA_run_bind49 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) (r : A * DS) s Q ms,
    (forall s0, ma d s0 = mret r s0) ->
    implMDA RNG (f (fst r) (snd r)) s Q ms -> implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d r s Q ms RUN H.
    eapply (implMDA_bindD49 RNG ma f d s (fun r' s' RNG' ms' => r' = r /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run49 RNG ma (fun _ : DS => r) d s); [exact RUN|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. repeat split.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. exact H.
  Qed.

   
  Lemma step49_eq : forall (d : DS) (s0 : PStateA),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX ->
    dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                zkill_gz zser_def zser_inf zser_gz zser_fd) 49%N d s0
    = zstepS 49%N d s0.
  Proof.
    intros d s0 Cap.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA.
    cbn [dtD_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    first [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS | dbgP "STEP49EQ_A"; fail 1 ].
    change ((49 =? 27)%N) with false. change ((28 <=? 49)%N) with true.
    cbv beta iota zeta delta [bindD DslPrimD.tget pureD Monad.mret Monad.mbind ITree.ebind ITree.bind fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) Cap); reflexivity | dbgP "STEP49EQ_B"; fail 1 ].
  Qed.

   
  Lemma presFA_trans49 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
   
  Lemma minvc_mi_glob49 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAS m /\ glob_shzSA m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                          & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST).
    exact (conj MI GLOB).
  Qed.
  Lemma st49c_glob : forall F FB RNG d s m c sv, st49c F FB RNG d s m c sv -> glob_shzSA m.
  Proof. intros F FB RNG d s m c sv (_ & _ & _ & _ & _ & X). exact X. Qed.

   
  Lemma post49 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st49 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room49 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 49%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx & _ & _) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame49 k d dx MFx K).
  Qed.

   
  Lemma tail49 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d : DS) (s : PStateA) (m0 m : mem) (c : vmc)
      (sv : list word) (slot : N) e (g : gzst) (pv fl : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx49 F FB sv -> exit_kitA m0 -> fpk (ac_L F) RNG0 RNG ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m ->
    st49c F FB RNG d s m c sv -> room49 d0 0 d -> frm0 fc ->
    src49 d c slot e g pv -> -1 <= fl < 8 ->
    evtFA psegsAS RNG
      (fun ms' => implMDA RNG (tailM49 slot (h_n e) g fl d) s
         (fun r s' RNG' ms'' => fpk (ac_L F) RNG0 RNG'
                                /\ arm_postSA librep hp AI F FB 49%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms'') ms')
      (MS (arm_regsSA F FB (wz (FB + 112)) (wz SA49_RET_GZFL) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz fl)
             a2 a3 a4 a5 a6 a7 (wz pv) (wz fl) s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_gzflush) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros CTX XK FK0 PR0 S RM FRM SRC FLR.
    pose proof (FB49 F FB sv CTX) as (FBR & FB8 & SF0 & SF1).
    pose proof KROOM49 as (KF0 & KN0 & KFN).
    pose proof (XKKEEP49 (arm_ctxA F FB) (winArmSA F FB) m0 m XK PR0 (st49c_glob _ _ _ _ _ _ _ _ S)) as LOC.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    unfold tailM49.
    eapply implMDA_bindD49.
    { eapply (FLUSH49 F FB RNG d0 d s m c sv slot e g pv fl);
        [exact CTX| exact S| exact RM| exact SRC| exact FLR| exact LOC| exact FRM]. }
    cbv beta. intros [r g'] d6 s6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold fl_post49 in PO6.
    destruct PO6 as (FK6 & fc6 & m6 & RT6 & FRM6 & RR & PR6 & RM6 & PS6).
    destruct RT6 as (ra6 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR6 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK6) as FK06.
    pose proof (presFA_trans49 _ _ _ _ _ PR0 PR6) as PR06.
    cbv beta iota zeta.
     
    destruct (RF49 F FB RNG6 d0 d6 s6 m6 sv slot (h_n e) g' pv CTX PS6 RM6)
      as (d7 & RUN7 & RM7 & MI6 & RSB & RE & sb & CSB & KE1).
    eapply (implMDA_run_bind49 RNG6 _ _ d6 (tt, d7)); [exact RUN7|].
    cbv beta. cbn [fst snd].
     
    apply implMDA_prefix49. unfold arm_regsSA.
    eapply (sa49_err1 _ RNG6 (shadow_of FB) sb m6 FR6 fc6); [exact SF0| exact SF1| exact MI6| exact CSB| exact RSB|].
    intros m7 MU7 WM7 MI7 CS7.
    destruct (KE1 m7 MU7 WM7 MI7 CS7) as (w7 & CE7 & KE2).
     
    eapply (sa49_err2 _ RNG6 FB w7 m7 FR6 fc6); [lia| lia| exact FB8| exact MI7| exact CE7| exact RE|].
    intros m8 MU8 WM8 MI8 CE8.
    destruct (KE2 m8 MU8 WM8 MI8 CE8) as (E8 & PR68).
    eapply (GZERR49 _ F FB RNG6 d0 d7 s6 m8 sv slot (h_n e) g' pv); [exact CTX| exact E8| exact RM7| exact FRM6|].
    intros ms9 PO9. unfold gzerr_post49 in PO9.
    destruct PO9 as (y9 & fc9 & m9 & sb9 & RT9 & FRM9 & ENR & MI9 & CE9 & CS9 & RE9 & RS9 & PR89 & KN9).
    destruct RT9 as (ra9 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR9 & ->).
     
    unfold arm_regsSA.
    eapply (sa49_note _ RNG6 (V_A F) FB (shadow_of FB) (gz_errnum g') sb9 m9 FR9 fc9);
      [exact ENR| lia| lia| exact FB8| exact SF0| exact SF1| exact MI9| exact CE9| exact CS9| exact RE9| exact RS9|].
    intros m10 MU10 WM10 MI10 CS10.
    destruct (KN9 m10 MU10 WM10 MI10 CS10) as (S10 & PR910).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    pose proof (presFA_trans49 _ _ _ _ _ (presFA_trans49 _ _ _ _ _ (presFA_trans49 _ _ _ _ _ PR06 PR68) PR89) PR910) as PR010.
    eapply implMDA_bindD49.
    { eapply (NOTE49 F FB RNG6 d0 d7 s6 m10 sv pv fl r (gz_errnum g'));
        [exact CTX| exact S10| exact RM7| exact FLR| exact RR| exact ENR| exact FRM9]. }
    cbv beta. intros [] d11 s11' RNG11 ms11 PO11. cbn [fst snd] in PO11. unfold nt_post49 in PO11.
    destruct PO11 as (FK11 & y11 & fc11 & m11 & RT11 & FRM11 & S11 & PR11 & RM11).
    destruct RT11 as (ra11 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR11 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK11) as FK011.
    pose proof (presFA_trans49 _ _ _ _ _ PR010 PR11) as PR011.
     
    apply (implMDA_run49 RNG11 _ (fun d1 : DS => (if r =? 0 then DSL_OK else DSL_LIBERR, d1))); [intros s0; reflexivity|].
    unfold arm_regsSA.
    first [ rewrite (z64_mod49A r) | dbgP "TAIL49_Z64"; fail 1 ].
    eapply (sa49_tail _ RNG11 (r mod 2^64) m11 FR11 fc11); [apply Z.mod_pos_bound; lia|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
     
    assert (EQRC : (if r mod 2^64 =? 0 then 0 else 1) = (if r =? 0 then DSL_OK else DSL_LIBERR)).
    { rewrite (mod64_s32_49A r RR). destruct (r =? 0); reflexivity. }
    first [ rewrite EQRC | dbgP "TAIL49_EQRC"; fail 1 ].
    eapply (post49 F FB RNG0 RNG11 d0 d11 s11' m0 m11 sv _ _ (if r =? 0 then DSL_OK else DSL_LIBERR) (kF + kN));
      [exact FK011| exact S11| exact FRM11| destruct (r =? 0); unfold DSL_LIBERR, DSL_OK; lia| exact PR011| exact RM11| lia].
  Qed.

   
  Theorem sa49_core :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 49%N.
  Proof.
    unfold arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM CAP GZR XK.
    assert (C28 : (28 <= 49)%N) by lia.
    pose proof (CAP C28) as CAP49. pose proof CAP49 as (CAPF & _).
    eapply (implMDA_ext49 RNG _ (zstepS 49%N d)); [intros s0; exact (step49_eq d s0 CAPF)|].
    rewrite Z49S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGz4951S.op_gz_flush.
    rewrite sa49_entry_arm.
    assert (F64 : FB mod 64=0) by (destruct MI as [cc mm];exact (FALIGN _ _ _ _ _ _ _ mm)).
    assert (CTX : ctx49 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj F64 (conj LSV RSV))))).
    destruct MI as (c0 & MC0).
    pose proof (minvc_mi_glob49 _ _ _ _ _ _ MC0) as (MEMI & GLOB0).
    assert (S0 : st49 F FB RNG d s m sv).
    { exists c0. split; [exact FPA|]. split; [exact MC0|]. split; [exists lo, mid; exact DF|].
      split; [exact DK|]. split; [exact MEMI| exact GLOB0]. }
    assert (RM0 : room49 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE)
                                       (conj DI CAP49)))). }
     
    apply implMDA_prefix49. unfold arm_regsSA.
    eapply (sa49_s0 _ RNG (V_A F) m FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD49.
    { eapply (HG49 F FB RNG d d s m sv); [exact CTX| exact S0| exact RM0|exact GZR| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold hg_post49 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & PVR & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
     
    destruct (RD49 F FB RNG2 d d2 s2 m2 c2 sv CTX S2 RM2)
      as (P1 & RDO1 & B1R & RUN9 & CHZ & DH1 & PW1 & K1).
    destruct RDO1 as (V1 & PB1 & MI1' & PRE1 & PLP1 & SZV1 & SZP1 & RV1 & RP1 & FV1 & FVS1 & FP1 & FPS1).
    apply implMDA_prefix49. unfold arm_regsSA.
    eapply (sa49_s1 _ RNG2 (V_A F) c2 P1 m2 FR2 fc2);
      [exact V1| exact PB1| exact MI1'| exact PRE1| exact PLP1| exact SZV1| exact SZP1| exact RV1| exact RP1| exact FV1
      | exact FVS1| exact FP1| exact FPS1|].
    intros m3 y10 y11 y12 y13 flw EFL V3 PB3 MI3 SZV3 SZP3 MU3 WM3.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (K1 m3 V3 PB3 MI3 SZV3 SZP3 MU3 WM3) as (S3 & PR3 & RM3).
    pose proof (presFA_trans49 _ _ _ _ _ PR2 PR3) as PR03.
    eapply (implMDA_run_bind49 RNG2 _ _ d2 (choiceDA 9%N d2));
      [first [ exact RUN9 | (intros s0; apply RUN9) | (dbgP "CORE49_RUN9"; fail 1) ]|].
    cbv beta.
     
    first [ rewrite <- CHZ in EFL | dbgP "CORE49_CHZ"; fail 1 ].
    subst flw.
    assert (FLR : -1 <= Z.of_N (fst (choiceDA 9%N d2)) - 1 < 8).
    { rewrite CHZ. pose proof (Z.mod_pos_bound (u8_val c2 P1) 9 ltac:(lia)) as MB. lia. }
     
    apply implMDA_prefix49.
    eapply (sa49_s2 _ RNG2 pv FB m3 FR2 fc2); [exact PVR| |].
    -  
      intros PV0. destruct w as [[slot e]|]; [destruct WRES as (g & (X & _)); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run49 RNG2 _ (fun d1 : DS => (DSL_SKIP, d1))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post49 F FB RNG RNG2 d (snd (choiceDA 9%N d2)) s2 m m3 sv _ _ DSL_SKIP 0);
        [exact FK2| exists (set_pc c2 (u8_pc c2)); exact S3| exact FRM2| unfold DSL_SKIP; lia| exact PR03| exact RM3| lia].
    -  
      intros PNZ. destruct w as [[slot e]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (g & SRC).
      pose proof SRC as (PVP & SL16 & HNR & HK & HPE & NTH & PWS & BND).
      cbv beta iota zeta. rewrite HPE. cbv beta iota zeta.
      assert (SRC3 : src49 (snd (choiceDA 9%N d2)) (set_pc c2 (u8_pc c2)) slot e g pv).
      { repeat (split; [assumption|]). split.
        - first [ rewrite DH1; exact NTH | dbgP "SRC3DH"; fail 1 ].
        - split;[now rewrite PW1|].
          pose proof RM2 as (_ & _ & MF2 & _). pose proof RM3 as (_ & _ & MF3 & _). now rewrite (ArmKitPA.mf_stepsA _ _ _ MF3), <-(ArmKitPA.mf_stepsA _ _ _ MF2). }
      eapply (tail49 F FB RNG RNG2 d (snd (choiceDA 9%N d2)) s2 m m3 (set_pc c2 (u8_pc c2)) sv slot e g pv
                (Z.of_N (fst (choiceDA 9%N d2)) - 1));
        [exact CTX| exact XK| exact FK2| exact PR03| exact S3| exact RM3| exact FRM2| exact SRC3| exact FLR].
  Qed.

   
End Arm49SA.
