(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A16_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateDictionaryWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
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
Lemma mf_arm_frame6 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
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
  Definition want6 : MDA (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def dmA dfA psa_so set_so_psa.
  Definition stage6 : MDA (list Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD (St:=PStateA) (ptr:=aptrA) SC_DICT K_RAW.
  Definition note6 (n rcv ad : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "def_setdict n="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ rcv
         ++ DslBytes.s " adler="%string ++ hex8 ad ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl).
  Definition hst6 (slot : N) (hnv : Z) (z : zstrm) (ist : deflate_state) (d : DS) : DS :=
    sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z ist); h_n := hnv |}).
  Definition ctx6 := SAU_A16_proof.ctx16 RESV.
  Definition st6c := SAU_A16_proof.st16c librep hp AI.
  Definition st6 := SAU_A16_proof.st16 librep hp AI.
  Definition room6 := SAU_A16_proof.room16.
  Definition ret6 := SAU_A16_proof.ret16.
  Definition src6 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : deflate_state) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N
    /\ nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ist); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.
  Definition want_post6 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret6 F FB (wz 2) SA6_RET_WD (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st6c F FB RNG' d' s' m' c' sv /\ dinv d'
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room6 d 21 d'
         /\ match w with
            | None => pv = 0
            | Some (slot, hnv, z, ist) => src6 d' c' slot hnv z ist pv
            end.
  Definition stage_post6 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (slot : N) (hnv : Z)
      (z : zstrm) (ist : deflate_state) (pv sdict : Z) (s8 s9 s10 s11 : word)
      (inb : list Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret6 F FB (wz 2) SA6_RET_STAGE (wz (zlength inb)) (wz pv) (wz SA6_SDBASE) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st6c F FB RNG' d' s' m' c' sv /\ dinv d'
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room6 d0 21 d'
         /\ src6 d' c' slot hnv z ist pv
         /\ zlength inb <= 32768 /\ Forall (fun b => 0 <= b < 256) inb
         /\ rw_cells psegsAUS m' AddrAUS.d_sc_dict [C8 (wz sdict)] /\ bytes_at psegsAUS m' sdict (to_bytes inb).
  Definition dsd_post6 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (slot : N) (hnv : Z)
      (pv n : Z) (s8 s9 s10 s11 : word)
      (r : (deflate_state * ZRet) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ist', zr) := res in
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret6 F FB (wz n) SA6_RET_DSD (wz (zr_rc zr)) (wz pv) (wz SA6_SDBASE) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
         /\ st6c F FB RNG' (hst6 slot hnv (zr_strm zr) ist' d') s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room6 d0 23 d'
         /\ src6 (hst6 slot hnv (zr_strm zr) ist' d') c' slot hnv (zr_strm zr) ist' pv
         /\ 0 < pv /\ pv+112<=2^47 /\ pv mod 8=0
         /\ u8ro psegsAUS m' (shadow_of (pv+96)) [Z_to_bv 8 0]
         /\ rng RNG' (shadow_of (pv+96)) 1 /\ rw_cells psegsAUS m' (pv+96) [C8 (wz (zs_adler (zr_strm zr)))]
         /\ rng RNG' (pv+96) 8 /\ 0<=zs_adler (zr_strm zr)<2^64.
  Definition note_post6 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (slot : N) (hnv : Z)
      (z : zstrm) (ist : deflate_state) (pv n rcv : Z) (s8 s9 s10 s11 : word)
      (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret6 F FB (wz n) SA6_RET_NOTE a0 (wz pv) (wz rcv) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st6c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room6 d0 24 d'
         /\ src6 d' c' slot hnv z ist pv.
  Hypothesis Z6SA : zstepS 6%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_setdict dmA dfA psa_so set_so_psa.
  Definition WANT6_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx6 F FB sv -> st6 F FB RNG d s m sv -> dinv d -> room6 d 0 d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (want6 d) s
      (fun r s' RNG' ms' => want_post6 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA6_RET_WD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0)
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_want_def) fc None m (seg_rom psegsAUS)).
  Hypothesis WANT6 : WANT6_stmt.
  Definition STAGE6_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : deflate_state) (pv sdict : Z)
      (t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx6 F FB sv -> st6c F FB RNG d s m c sv -> dinv d -> room6 d0 21 d -> frm0 fc ->
    src6 d c slot hnv z ist pv -> rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz sdict)] -> 0 < sdict < 2^64 ->
    AddrAUS.img_hi <= sdict -> sdict + 32768 <= ac_lo F ->
    implMDA RNG (stage6 d) s
      (fun r s' RNG' ms' => stage_post6 F FB RNG d0 m sv slot hnv z ist pv sdict s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA6_RET_STAGE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz sdict)
             (wz 32768) (wz 1) a4 a5 a6 a7 (wz pv) (wz SA6_SDBASE) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_stage_bytes) fc None m (seg_rom psegsAUS)).
  Hypothesis STAGE6 : STAGE6_stmt.
  Definition DSD6_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : deflate_state) (pv sdict : Z) (inb : list Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx6 F FB sv -> st6c F FB RNG d s m c sv -> dinv d -> room6 d0 21 d -> frm0 fc ->
    src6 d c slot hnv z ist pv -> rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz sdict)] -> 0 < sdict < 2^64 ->
    AddrAUS.img_hi <= sdict -> sdict + 32768 <= ac_lo F ->
    zlength inb <= 32768 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegsAUS m sdict (to_bytes inb) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG
      (fun ms' => dsd_post6 F FB RNG d0 m sv slot hnv pv (zlength inb) s8 s9 s10 s11 (Api14.deflateSetDictionary14_m ist (mkZCall [] 0 z) inb,d) s RNG ms')
      (MS (arm_regsSAU F FB (wz (zlength inb)) (wz SA6_RET_DSD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz sdict)
             (wz (zlength inb)) a3 a4 a5 a6 a7 (wz pv) (wz SA6_SDBASE) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_deflateSetDictionary) fc None m (seg_rom psegsAUS)).
  Hypothesis DSD6 : DSD6_stmt.
  Definition NOTE6_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : deflate_state) (pv n rcv : Z)
      (t0 t1 t2 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx6 F FB sv -> st6c F FB RNG d s m c sv -> room6 d0 23 d -> frm0 fc ->
    src6 d c slot hnv z ist pv -> 0 <= n <= 32768 -> -2^31 <= rcv < 2^31 -> 0<=zs_adler z<2^64 ->
    implMDA RNG (note6 n rcv (zs_adler z) d) s
      (fun r s' RNG' ms' => note_post6 F FB RNG d0 m sv slot hnv z ist pv n rcv s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz n) (wz SA6_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA6_FMT)
             (wz n) (wz rcv) (wz (zs_adler z)) a5 a6 a7 (wz pv) (wz rcv) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
  Hypothesis NOTE6 : NOTE6_stmt.
  #[local] Notation implMDA_bindD6 := (SAU_A16_proof.implMDA_bindD16).
  #[local] Notation implMDA_run6 := (SAU_A16_proof.implMDA_run16).
  #[local] Notation implMDA_prefix6 := (SAU_A16_proof.implMDA_prefix16).
  #[local] Notation presFA_trans6 := (SAU_A16_proof.presFA_trans16 AI).
  #[local] Notation minvc_meminv6 := (SAU_A16_proof.minvc_meminv16 librep hp AI).
  #[local] Notation sdict6 := (SAU_A16_proof.sdict16 librep hp AI).
  Lemma post6 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st6 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> room6 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSAU librep hp AI F FB 6%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSAU F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SAU_DEPI) fcx None mx (seg_rom psegsAUS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx) FRMx RC PRx (_ & _ & MFx) K.
    split; [exact FK|]. unfold arm_postSAU.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame6 k d dx MFx K).
  Qed.
  Theorem SAU_A06_proof :
    arm_stmtSAUx
      RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 6%N.
  Proof.
    unfold arm_stmtSAUx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 s7 s8 s9 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 6%N d) with (zstepS 6%N d).
    rewrite Z6SA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_setdict.
    change (SAU_ARM_ENTRY 6) with SA6_ENTRY.
    assert (CTX : ctx6 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    assert (RM0 : room6 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE))). }
    assert (S0 : st6 F FB RNG d s m sv).
    { destruct MI as (c0 & MC0). exists c0. split; [exact FPA|]. split; [exact MC0|].
      split; [exists lo, mid; exact DF| exact DK]. }
    apply implMDA_prefix6. unfold arm_regsSAU.
    eapply (sa6_s0 _ RNG m FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD6.
    { eapply (WANT6 F FB RNG d s m sv); [exact CTX| exact S0| exact DI| exact RM0| exact XK| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold want_post6 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & DI2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    pose proof S2 as (FPA2 & MC2 & _ & _).
    destruct (sdict6 _ _ _ _ _ _ (actx_site_pushA F FB AOK BK) MC2) as (TD2 & sdict & SDC2 & SDR2 & SDI2 & SDL2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    pose proof FPA2 as (_ & _ & RIMG2 & _).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind RNG2 _ (fun d0 : DS => (d_t d0, d0)));
      [intros s0; reflexivity|].
    cbn [fst snd].
    apply implMDA_prefix6. unfold arm_regsSAU.
    eapply (sa6_s1 _ RNG2 m2 FR2 fc2 pv sdict);
      [ exact PVR | lia | exact (minvc_meminv6 _ _ _ _ _ _ MC2) | exact SDC2 | exact RIMG2 | | | ].
    -
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run6 RNG2 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post6 F FB RNG RNG2 d d2 s2 m m2 sv _ _ DSL_SKIP 21);
        [exact FK2| exists c2; exact S2| exact FRM2| unfold DSL_SKIP; lia| exact PR2| exact RM2| lia].
    -
      intros _ SZ. exfalso. lia.
    -
      intros PNZ _. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      rewrite TD2. cbn [negb].
      eapply implMDA_bindD6.
      { eapply (STAGE6 F FB RNG2 d d2 s2 m2 c2 sv slot hnv z ist pv sdict);
          [exact CTX| exact S2| exact DI2| exact RM2| exact FRM2| exact WRES| exact SDC2| exact SDR2| exact SDI2| exact SDL2]. }
      cbv beta. intros inb d3 s3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold stage_post6 in PO3.
      destruct PO3 as (FK3 & fc3 & m3 & c3 & RT3 & FRM3 & S3 & DI3 & PR3 & RM3 & SRC3 & ILEN & IBY & SDC3 & DICTB3).
      destruct RT3 as (ra3 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR3 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK3) as FK03.
      pose proof (presFA_trans6 _ _ _ _ _ PR2 PR3) as PR03.
      pose proof S3 as (FPA3 & MC3 & _ & _).
      pose proof FPA3 as (_ & _ & RIMG3 & _).
      assert (NR : 0 <= zlength inb <= 32768) by (split; [unfold zlength; lia| exact ILEN]).
      apply implMDA_prefix6. unfold arm_regsSAU.
      eapply (sa6_s2 _ RNG3 m3 FR3 fc3 pv sdict (zlength inb));
        [ exact PVR | lia | exact NR | exact (minvc_meminv6 _ _ _ _ _ _ MC3) | exact SDC3 | exact RIMG3 | ].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      apply implMDA_prefix6. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
      { eapply (DSD6 F FB RNG3 d d3 s3 m3 c3 sv slot hnv z ist pv sdict inb);
          [exact CTX| exact S3| exact DI3| exact RM3| exact FRM3| exact SRC3| exact SDC3| exact SDR2| exact SDI2| exact SDL2
          | exact ILEN| exact IBY| exact DICTB3]. }
      intros ms4 PO4. cbn beta in PO4.
      destruct (Api14.deflateSetDictionary14_m ist (mkZCall [] 0 z) inb) as [ist' zr] eqn:result.
      unfold dsd_post6 in PO4. cbv beta iota zeta in PO4.
      destruct PO4 as (FK4 & fc4 & m4 & c4 & RT4 & FRM4 & RCR & S4 & PR4 & RM4 & SRC5 & pvpos & pvhi & pval & sh & shfp & cell & cfp & adbound).
      destruct RT4 as (ra4 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR4 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK03 FK4) as FK04.
      pose proof (presFA_trans6 _ _ _ _ _ PR03 PR4) as PR04.
      cbv beta iota zeta.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind RNG3 _
               (fun d0 : DS => (tt, hst6 slot hnv (zr_strm zr) ist' d0)));
        [intros s0; reflexivity|].
      cbn [fst snd].
      assert (RM5 : room6 d 23 (hst6 slot hnv (zr_strm zr) ist' d3))
        by (destruct RM4 as (X1 & X2 & X3); exact (conj X1 (conj X2 (mf_hstore16 _ _ _ _ X3)))).
      apply implMDA_prefix6. unfold arm_regsSAU.
      eapply (sa6_s3 _ RNG3 m4 FR4 fc4 pv (zs_adler (zr_strm zr)) (wz (zr_rc zr)));
        [exact pvpos|exact pvhi|exact pval|exact (minvc_meminv6 _ _ _ _ _ _ (proj1 (proj2 S4)))|exact sh|exact shfp|exact cell|exact cfp|exact adbound|exact (proj1 (proj2 (proj2 (proj1 S4))))|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD6.
      { eapply (NOTE6 F FB RNG3 d (hst6 slot hnv (zr_strm zr) ist' d3) s3 m4 c4 sv slot hnv (zr_strm zr) ist' pv
                  (zlength inb) (zr_rc zr));
          [exact CTX| exact S4| exact RM5| exact FRM4| exact SRC5| exact NR| exact RCR| exact adbound]. }
      cbv beta. intros [] d6 s6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold note_post6 in PO6.
      destruct PO6 as (FK6 & y0 & fc6 & m6 & c6 & RT6 & FRM6 & S6 & PR6 & RM6 & SRC6).
      destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FK6) as FK06.
      pose proof (presFA_trans6 _ _ _ _ _ PR04 PR6) as PR06.
      apply (implMDA_run6 RNG6 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ (zr_rc zr), d0)));
        [intros s0; reflexivity|].
      unfold arm_regsSAU.
      eapply (sa6_s4 _ RNG6 m6 FR6 fc6 (zr_rc zr)); [exact RCR|].
      replace (if zr_rc zr =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ (zr_rc zr))
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ; reflexivity).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post6 F FB RNG RNG6 d d6 s6 m m6 sv _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ (zr_rc zr)) 24);
        [ exact FK06| exists c6;exact S6| exact FRM6
        | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ;
          match goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbv [DSL_OK DSL_LIBERR]; lia
        | exact PR06| exact RM6| lia].
  Unshelve. all:exact (wz 0).
  Qed.
End Arm16SA.
