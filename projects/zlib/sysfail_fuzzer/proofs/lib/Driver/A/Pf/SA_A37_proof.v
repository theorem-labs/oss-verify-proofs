(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzBufferS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk ZHooksS DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A37_wdefs SA_A37_walk SA_A37_walk_rd SA_A37_walk_tab.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A37_tab_cell SA_A37_tab_addr SA_A37_tab_sh.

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
#[local] Abbreviation gzbuffer_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_m.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
 
#[local] Abbreviation sz37 sel :=
  (nthN (Z.to_N sel) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.GZ_BUFFER_SIZES 0).
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgP" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
Lemma mf_arm_frame37 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

 
Definition hs37 (slot : N) (n : Z) (g1 : gzst) (d : DS) : DS :=
  sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |}).

Section Arm37SA.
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
  

  Variable E37 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> vmc -> list word -> bv 8 -> word -> Prop.

   
  Definition mHG37 : MDA _ := DslPrimD.dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz K_GZ.
  Definition mNT37 (sz r en : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "gz_buffer size="%string ++ udecZ sz ++ DslBytes.s " rc="%string ++ sdecZ r
       ++ DslBytes.s " err="%string ++ sdecZ en ++ [10]).

   
  Definition ctx37 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ FB mod 64 = 0
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st37c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Definition st37 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st37c F FB RNG d s m c sv.
   
  Definition cap37 (d : DS) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).
   
  Definition room37 (d0 : DS) (k : Z) (d : DS) : Prop :=
    arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d /\ cap37 d0.
  

  Definition ret37 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
   
  Definition src37 (d : DS) (c : vmc) (slot : N) e (g : gzst) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= h_n e < 2^64
    /\ h_kind e = K_GZ /\ h_p e = Some (ZO_gz g)
    /\ nthN slot (d_h d) h_empty = e /\ nthN slot (pws c) 0 = pv.
   
  Definition rd_ok37 (F : actxA) (RNG : footprint) (m : mem) (c : vmc) (P : list byte) : Prop :=
    VAT psegsAS m (V_A F) c /\ u8ro psegsAS m (mv_prog c) P /\ mem_inv psegsAS m /\ u8_pre (V_A F) c P
    /\ 0 < mv_prog_len c
    /\ shz0 psegsAS m (V_A F) VSIZE /\ shz psegsAS m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c)
    /\ rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
    /\ rng RNG (mv_prog c) (mv_prog_len c)
    /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).

   
  Definition hg_post37 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 : word)
      (w : option (N * _)) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret37 F FB (wz 2) SA37_RET_HGET (wz pv) s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ st37c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room37 d0 0 d'
         /\ 0 <= pv < 2^64
         /\ match w with
            | None => pv = 0
            | Some (slot, e) => exists g : gzst, src37 d' c' slot e g pv
            end.
   
  Definition gb_post37 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (slot : N) (n : Z) (g : gzst) (pv sel : Z) (s8 s9 s10 : word) (ms' : machine_state) : Prop :=
    exists (fc' : bv 32) (m' : mem),
      ret37 F FB (sx32 (wz (sz37 sel))) SA37_RET_GZB (wz (fst (gzbuffer_m g (sz37 sel)))) (wz pv) (wz (FB + 304))
            s8 s9 s10 (wz SHB) fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= fst (gzbuffer_m g (sz37 sel)) < 2^31
      /\ st37c F FB RNG (hs37 slot n (snd (gzbuffer_m g (sz37 sel))) d) s m' c sv
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ room37 d0 0 (hs37 slot n (snd (gzbuffer_m g (sz37 sel))) d)
      /\ src37 (hs37 slot n (snd (gzbuffer_m g (sz37 sel))) d) c slot
               {| h_kind := K_GZ; h_p := Some (ZO_gz (snd (gzbuffer_m g (sz37 sel)))); h_n := n |}
               (snd (gzbuffer_m g (sz37 sel))) pv.
   
  Definition ge_post37 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (g1 : gzst) (pv : Z) (rcw s8 s9 s10 : word) (ms' : machine_state) : Prop :=
    exists (a0 : word) (fc' : bv 32) (m' : mem),
      ret37 F FB rcw SA37_RET_GZERR a0 (wz pv) (wz (FB + 304)) s8 s9 s10 (wz SHB) fc' m' ms'
      /\ frm0 fc'
      /\ -2^31 <= gz_err g1 < 2^31
      /\ E37 F FB RNG d s m' c sv (Z_to_bv 8 4) (wz (gz_err g1))
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Definition nt_post37 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret37 F FB rcw SA37_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st37 F FB RNG' d' s' m' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room37 d0 1 d'.

   
  Hypothesis FRAME_ALIGN : forall F FB RNG d s m c, MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> FB mod 64 = 0.
  Hypothesis Z37S : zstepS 37%N
    = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_buffer PStateA aptrA psa_so set_so_psa.

   
  Hypothesis HG37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx37 F FB sv -> st37 F FB RNG d s m sv -> room37 d0 0 d -> frm0 fc ->
    implMDA RNG (mHG37 d) s
      (fun r s' RNG' ms' => hg_post37 F FB RNG d0 m sv s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA37_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 5)
             (wz 0) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)).

  

  Hypothesis RD37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word),
    ctx37 F FB sv -> st37c F FB RNG d s m c sv -> room37 d0 0 d ->
    exists P : list byte,
      rd_ok37 F RNG m c P
      /\ 0 <= u8_val c P < 256
      /\ fst (choiceDA 21%N d) = (Z.to_N (u8_val c P) mod 21)%N
      /\ d_h (snd (choiceDA 21%N d)) = d_h d
      /\ pws (set_pc c (u8_pc c)) = pws c
      /\ forall m' : mem,
           VAT psegsAS m' (V_A F) (set_pc c (u8_pc c)) -> u8ro psegsAS m' (mv_prog c) P -> mem_inv psegsAS m' ->
           shz0 psegsAS m' (V_A F) VSIZE -> shz psegsAS m' (mv_prog c) (mv_prog_len c) ->
           munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
           st37c F FB RNG (snd (choiceDA 21%N d)) s m' (set_pc c (u8_pc c)) sv
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
           /\ room37 d0 0 (snd (choiceDA 21%N d)).

  

  Hypothesis TAB37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (sel : Z),
    ctx37 F FB sv -> st37c F FB RNG d s m c sv -> 0 <= sel < 21 ->
    mem_inv psegsAS m /\ shz psegsAS m SA37_TAB 84
    /\ rng RNG (SA37_TAB + 4 * sel) 4 /\ rng RNG (shadow_of (SA37_TAB + 4 * sel)) 1.

  

  Hypothesis GZB37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) e (g : gzst) (pv sel : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx37 F FB sv -> st37c F FB RNG d s m c sv -> room37 d0 0 d -> src37 d c slot e g pv -> 0 <= sel < 21 -> frm0 fc ->
    evtFA psegsAS RNG
      (gb_post37 F FB RNG d0 d s m c sv slot (h_n e) g pv sel s8 s9 s10)
      (MS (arm_regsSA F FB (sx32 (wz (sz37 sel))) (wz SA37_RET_GZB) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv)
             (sx32 (wz (sz37 sel))) a2 a3 a4 a5 a6 a7 (wz pv) (wz (FB + 304)) s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_gzbuffer) fc None m (seg_rom psegsAS)).

   
  Hypothesis GZE37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) e (g1 : gzst) (pv : Z)
      (rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    dinv d -> ctx37 F FB sv -> E37 F FB RNG d s m c sv (Z_to_bv 8 4) (wz 0) -> src37 d c slot e g1 pv -> frm0 fc ->
    evtFA psegsAS RNG
      (ge_post37 F FB RNG d s m c sv g1 pv rcw s8 s9 s10)
      (MS (arm_regsSA F FB rcw (wz SA37_RET_GZERR) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 304))
             a2 a3 a4 a5 a6 a7 (wz pv) (wz (FB + 304)) s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_gzerror) fc None m (seg_rom psegsAS)).

   
  Hypothesis NOTE37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (sel r : Z) (g1 : gzst)
      (rcw t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx37 F FB sv -> st37 F FB RNG d s m sv -> room37 d0 0 d -> 0 <= sel < 21 -> -2^31 <= r < 2^31 ->
    -2^31 <= gz_err g1 < 2^31 -> frm0 fc ->
    implMDA RNG (mNT37 (sz37 sel) r (gz_err g1) d) s
      (fun x s' RNG' ms' => nt_post37 F FB RNG d0 m sv rcw s6 s7 s8 s9 s10 s11 (snd x) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA37_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA37_FMT)
             (sx32 (wz (sz37 sel))) (wz r) (wz (gz_err g1)) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

   
  Hypothesis FOPEN37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word),
    ctx37 F FB sv -> st37c F FB RNG d s m c sv -> exists (sb : bv 8) (w : word), E37 F FB RNG d s m c sv sb w.
   
  Hypothesis FCELL37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (sb : bv 8) (w : word),
    ctx37 F FB sv -> E37 F FB RNG d s m c sv sb w ->
    mem_inv psegsAS m /\ glob_shzSA m
    /\ rw_cells psegsAS m (shadow_of FB + 38) [C1 sb] /\ rw_cells psegsAS m (FB + 304) [C4 w]
    /\ rng RNG (shadow_of FB + 38) 1 /\ rng RNG (FB + 304) 4
    /\ 0 <= FB /\ FB + 512 <= 2^64 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2^64.
   
  Hypothesis FSH37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc) (sv : list word)
      (sb sb' : bv 8) (w : word),
    ctx37 F FB sv -> E37 F FB RNG d s m c sv sb w ->
    munch [(shadow_of FB + 38, shadow_of FB + 39)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    rw_cells psegsAS m1 (shadow_of FB + 38) [C1 sb'] ->
    E37 F FB RNG d s m1 c sv sb' w /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
   
  Hypothesis FER37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc) (sv : list word)
      (sb : bv 8) (w w' : word),
    ctx37 F FB sv -> E37 F FB RNG d s m c sv sb w ->
    munch [(FB + 304, FB + 308)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    rw_cells psegsAS m1 (FB + 304) [C4 w'] ->
    E37 F FB RNG d s m1 c sv sb w' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
   
  Hypothesis FCLOSE37 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (w : word),
    ctx37 F FB sv -> E37 F FB RNG d s m c sv (Z_to_bv 8 (-8)) w -> st37c F FB RNG d s m c sv.

   
  Lemma implMDA_bindD37 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run37 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix37 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
  Lemma implMDA_ext37 : forall {A} RNG (c c' : Monad.M PStateA A) s Q ms,
    (forall s0, c s0 = c' s0) -> implMDA RNG c' s Q ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c c' s Q ms E H. unfold implMDA in *. rewrite E. exact H.
  Qed.
   
  Lemma implMDA_run_bind37 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) (r : A * DS) s Q ms,
    (forall s0, ma d s0 = mret r s0) ->
    implMDA RNG (f (fst r) (snd r)) s Q ms -> implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d r s Q ms RUN H.
    eapply (implMDA_bindD37 RNG ma f d s (fun r' s' RNG' ms' => r' = r /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run37 RNG ma (fun _ : DS => r) d s); [exact RUN|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. repeat split.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. exact H.
  Qed.

   
  Lemma step37_eq : forall (d : DS) (s0 : PStateA),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size (zt_sys (d_t d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX ->
    dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                zkill_gz zser_def zser_inf zser_gz zser_fd) 37%N d s0
    = zstepS 37%N d s0.
  Proof.
    intros d s0 Cap.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA.
    cbn [dtD_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    first [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS | dbgP "STEP37EQ_A"; fail 1 ].
    change ((37 =? 27)%N) with false. change ((28 <=? 37)%N) with true.
    cbv beta iota zeta delta [bindD DslPrimD.tget pureD Monad.mret Monad.mbind ITree.ebind ITree.bind fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) Cap); reflexivity | dbgP "STEP37EQ_B"; fail 1 ].
  Qed.

   
  Lemma presFA_trans37 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.

   
  Lemma post37 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st37 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room37 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 37%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame37 k d dx MFx K).
  Qed.

   
  Theorem sa37_core :
    arm_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 37%N.
  Proof.
    unfold arm_stmtSA.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM CAP GZR.
    assert (C28 : (28 <= 37)%N) by lia.
    pose proof (CAP C28) as CAP37. pose proof CAP37 as (CAPF & _).
    eapply (implMDA_ext37 RNG _ (zstepS 37%N d)); [intros s0; exact (step37_eq d s0 CAPF)|].
    rewrite Z37S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_buffer.
    rewrite sa37_entry_arm.
    destruct MI as (c0 & MC0). pose proof (FRAME_ALIGN F FB RNG d s m c0 MC0) as FB64.
    assert (CTX : ctx37 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj FB64 (conj LSV RSV))))).
    assert (S0 : st37 F FB RNG d s m sv).
    { exists c0. split; [exact FPA|]. split; [exact MC0|]. split; [exists lo, mid; exact DF| exact DK]. }
    assert (RM0 : room37 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE)
                                       (conj DI CAP37)))). }
     
    apply implMDA_prefix37. unfold arm_regsSA.
    eapply (sa37_s0 _ RNG (V_A F) m FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD37.
    { eapply (HG37 F FB RNG d d s m sv); [exact CTX| exact S0| exact RM0| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold hg_post37 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & PVR & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
     
    destruct (RD37 F FB RNG2 d d2 s2 m2 c2 sv CTX S2 RM2) as (P1 & RDO1 & B1R & CH1 & DH1 & PW1 & K1).
    destruct RDO1 as (V1 & PB1 & MI1 & PRE1 & PLP1 & SZV1 & SZP1 & RV1 & RP1 & FV1 & FVS1 & FP1 & FPS1).
    apply implMDA_prefix37. unfold arm_regsSA.
    eapply (sa37_s1 _ RNG2 (V_A F) c2 P1 m2 FR2 fc2);
      [exact V1| exact PB1| exact MI1| exact PRE1| exact PLP1| exact SZV1| exact SZP1| exact RV1| exact RP1| exact FV1
      | exact FVS1| exact FP1| exact FPS1|].
    intros m3 y11 y12 y13 V3 PB3 MI3 SZV3 SZP3 MU3 WM3. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (K1 m3 V3 PB3 MI3 SZV3 SZP3 MU3 WM3) as (S3 & PR3 & RM3).
    pose proof (presFA_trans37 _ _ _ _ _ PR2 PR3) as PR03.
    eapply (implMDA_run_bind37 RNG2 _ _ d2 (choiceDA 21%N d2));
      [intros s0; first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.dsl_choice_runA
                        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.dsl_choice_runA 21%N d2 s0) ]|].
    cbv beta.
    rewrite CH1.
    set (bz := u8_val c2 P1) in *. set (d3 := snd (choiceDA 21%N d2)) in *. set (c3 := set_pc c2 (u8_pc c2)) in *.
    set (sel := bz mod 21) in *.
    assert (SELR : 0 <= sel < 21) by (unfold sel; apply Z.mod_pos_bound; lia).
    assert (ESEL : (Z.to_N bz mod 21)%N = Z.to_N sel) by (unfold sel; rewrite Z2N.inj_mod by lia; reflexivity).
    first [ rewrite ESEL | dbgP "SA37_ESEL"; fail 1 ].
     
    destruct (FOPEN37 F FB RNG2 d3 s2 m3 c3 sv CTX S3) as (sb3 & w3 & E3).
    pose proof (FCELL37 _ _ _ _ _ _ _ _ _ _ CTX E3) as (_ & _ & _ & _ & _ & _ & F0 & F1 & F8 & SH0 & SH1).
    pose proof (TAB37 F FB RNG2 d3 s2 m3 c3 sv sel CTX S3 SELR) as (MIT & SZT & RT & RSH).
    destruct (sa37_tab_shadow m3 sel SZT SELR) as (ks & RDS & AOKT).
    pose proof sa37_tab_lo as TL. pose proof sa37_tab_hi as TH.
     
    apply implMDA_prefix37. unfold arm_regsSA.
    eapply (sa37_s2 _ RNG2 pv sel FB (sz37 sel) ks m3 FR2 fc2);
      [exact PVR| exact SELR| exact F0| exact F1| exact MIT| lia| lia| exact (tbl37_cellA m3 sel MIT SELR)| exact RT
      | exact RDS| exact AOKT| exact RSH| |].
    -  
      intros PV0. destruct w as [[slot e]|]; [destruct WRES as (g & (X & _)); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run37 RNG2 _ (fun d1 : DS => (DSL_SKIP, d1))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post37 F FB RNG RNG2 d d3 s2 m m3 sv _ _ DSL_SKIP 0);
        [exact FK2| exists c3; exact S3| exact FRM2| unfold DSL_SKIP; lia| exact PR03| exact RM3| lia].
    -  
      intros PNZ q12. destruct w as [[slot e]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (g & SRC).
      pose proof SRC as (PVP & SL16 & HNR & HK & HPE & NTH & PWS).
      assert (SRC3 : src37 d3 c3 slot e g pv).
      { repeat (split; [assumption|]). split.
        - first [ rewrite DH1; exact NTH | dbgP "SA37_SRC3DH"; fail 1 ].
        - first [ rewrite PW1; exact PWS | dbgP "SA37_SRC3PW"; fail 1 ]. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
      { eapply (GZB37 F FB RNG2 d d3 s2 m3 c3 sv slot e g pv sel);
          [exact CTX| exact S3| exact RM3| exact SRC3| exact SELR| exact FRM2]. }
      cbv beta. intros ms4 PO4. unfold gb_post37 in PO4.
      destruct PO4 as (fc4 & m4 & RT4 & FRM4 & RR & S4 & PR34 & RM4 & SRC4).
      destruct RT4 as (ra4 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR4 & ->).
       
      cbv beta iota zeta. rewrite HPE. cbv beta iota zeta.
      remember (gzbuffer_m g (sz37 sel)) as rg eqn:EG. destruct rg as [r g1].
      cbn [fst snd] in RR, S4, RM4, SRC4.
      cbv beta iota zeta.
      first [ eapply (implMDA_run_bind37 RNG2 _ _ d3 (tt, hs37 slot (h_n e) g1 d3)); [intros s0; reflexivity|]
            | dbgP "SA37_MODIFY"; fail 1 ].
      cbv beta. cbn [fst snd].
       
      destruct (FOPEN37 F FB RNG2 (hs37 slot (h_n e) g1 d3) s2 m4 c3 sv CTX S4) as (sb4 & w4 & E4).
      pose proof (FCELL37 _ _ _ _ _ _ _ _ _ _ CTX E4)
        as (MI4 & _ & CSB4 & CER4 & RS4 & RE4 & _).
       
      apply implMDA_prefix37. unfold arm_regsSA.
      eapply (sa37_err1 _ RNG2 (shadow_of FB) sb4 m4 FR4 fc4); [exact SH0| exact SH1| exact MI4| exact CSB4| exact RS4|].
      intros m5 MU5 WM5 MI5 CS5.
      destruct (FSH37 _ _ _ _ _ _ _ _ _ _ _ _ CTX E4 MU5 WM5 MI5 CS5) as (E5 & PR45).
      pose proof (FCELL37 _ _ _ _ _ _ _ _ _ _ CTX E5) as (_ & _ & _ & CER5 & _).
       
      eapply (sa37_err2 _ RNG2 FB w4 m5 FR4 fc4); [exact F0| exact F1| exact F8| exact MI5| exact CER5| exact RE4|].
      intros m6 MU6 WM6 MI6 CS6.
      destruct (FER37 _ _ _ _ _ _ _ _ _ _ _ _ CTX E5 MU6 WM6 MI6 CS6) as (E6 & PR56).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
      { eapply (GZE37 F FB RNG2 (hs37 slot (h_n e) g1 d3) s2 m6 c3 sv slot _ g1 pv);
          [exact (proj1 (proj2 (proj2 (proj2 RM4))))| exact CTX| exact E6| exact SRC4| exact FRM4]. }
      cbv beta. intros ms7 PO7. unfold ge_post37 in PO7.
      destruct PO7 as (y7 & fc7 & m7 & RT7 & FRM7 & ER7 & E7 & PR67).
      destruct RT7 as (ra7 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR7 & ->).
      pose proof (FCELL37 _ _ _ _ _ _ _ _ _ _ CTX E7) as (MI7 & _ & CSB7 & CER7 & _).
       
      apply implMDA_prefix37. unfold arm_regsSA.
      eapply (sa37_note _ RNG2 (V_A F) FB (shadow_of FB) (gz_err g1) (Z_to_bv 8 4) m7 FR7 fc7);
        [exact ER7| exact F0| exact F1| exact F8| exact SH0| exact SH1| exact MI7| exact CER7| exact CSB7
        | exact RE4| exact RS4|].
      intros m8 MU8 WM8 MI8 CS8.
      destruct (FSH37 _ _ _ _ _ _ _ _ _ _ _ _ CTX E7 MU8 WM8 MI8 CS8) as (E8 & PR78).
      pose proof (FCLOSE37 _ _ _ _ _ _ _ _ _ CTX E8) as S8.
      pose proof (presFA_trans37 _ _ _ _ _ PR03 (presFA_trans37 _ _ _ _ _ PR34 (presFA_trans37 _ _ _ _ _ PR45
                    (presFA_trans37 _ _ _ _ _ PR56 (presFA_trans37 _ _ _ _ _ PR67 PR78))))) as PR08.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD37.
      { eapply (NOTE37 F FB RNG2 d (hs37 slot (h_n e) g1 d3) s2 m8 sv sel r g1);
          [exact CTX| exists c3; exact S8| exact RM4| exact SELR| exact RR| exact ER7| exact FRM7]. }
      cbv beta. intros [] d9 s9' RNG9 ms9 PO9. cbn [fst snd] in PO9. unfold nt_post37 in PO9.
      destruct PO9 as (FK9 & y9 & fc9 & m9 & RT9 & FRM9 & S9 & PR9 & RM9).
      destruct RT9 as (ra9 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR9 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK9) as FK09.
      pose proof (presFA_trans37 _ _ _ _ _ PR08 PR9) as PR09.
       
      apply (implMDA_run37 RNG9 _ (fun d1 : DS => ((if r =? 0 then DSL_OK else DSL_LIBERR), d1))); [intros s0; reflexivity|].
      unfold arm_regsSA.
      eapply (sa37_tail _ RNG9 r m9 FR9 fc9); [exact RR|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post37 F FB RNG RNG9 d d9 s9' m m9 sv _ _ (if r =? 0 then DSL_OK else DSL_LIBERR) 1);
        [exact FK09| exact S9| exact FRM9| destruct (r =? 0); cbv [DSL_OK DSL_LIBERR]; lia| exact PR09| exact RM9| lia].
  Qed.

   
  Variable exit_kitA : mem -> Prop.
  Theorem SA_A37_proof :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz
      zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 37%N.
  Proof.
    apply arm_stmtSAx_of. exact sa37_core.
  Qed.
End Arm37SA.
