(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A19_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA.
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
#[local] Abbreviation choiceDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Lemma mf_arm_frame19 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

Lemma dsl_choice_run19 : forall (n : N) (d : DS) (st : PStateA),
  (DslPrimD.dsl_choice n : MDA N) d st = mret (choiceDA n d) st.
Proof.
  intros. unfold DslPrimD.dsl_choice, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA, DslPrimD.dsl_u8.
  change (pureD _) with (pureD (T:=zt) (H:=zobj) (St:=PStateA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA).
  unfold bindD, pureD, retD, mbind, mret; cbn [ITree.ebind ITree.bind fst snd].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d) as [b d1]. reflexivity.
Qed.

Lemma snez_rc_okZ19 : forall rcv : Z, (if rcv =? 0 then 0 else 1) = ZArmsD.rc_okZ rcv.
Proof.
  intros rcv. unfold ZArmsD.rc_okZ.
  first [reflexivity | destruct (Z.eqb_spec rcv 0) as [->|NE]; [reflexivity|];
         destruct (Z.eqb_spec rcv Z_OK) as [E|NE2]; [exfalso; apply NE; exact E| reflexivity]].
Qed.
Lemma rc_okZ_range19 : forall rcv : Z, 0 <= ZArmsD.rc_okZ rcv <= 2.
Proof. intros rcv. rewrite <- snez_rc_okZ19. destruct (rcv =? 0); lia. Qed.

Section Arm19SA.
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

  Definition mWI19 : MDA (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf dmA dfA psa_so set_so_psa.
  Definition mU16_19 : MDA Z := DslPrimD.dsl_u16.

  Definition mST19 (slot : N) (z : zstrm) (ist' : inflate_state) (hnv : Z) : MDA unit :=
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PStateA aptrA slot
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF (ZO_inf z ist') hnv.
  Definition mNT19 (bits value rcv : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "inf_prime bits="%string ++ sdecZ bits ++ DslBytes.s " val="%string ++ sdecZ value
       ++ DslBytes.s " rc="%string ++ sdecZ rcv ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl).

  Definition ctx19 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st19c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Definition st19 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st19c F FB RNG d s m c sv.

  Definition room19 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d.

  Definition ret19 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).

  Definition src19 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= hnv < 2^64
    /\ nthN slot (d_h d) h_empty = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.

  Definition src_keep19 (d : DS) (c : vmc) (d' : DS) (c' : vmc) : Prop :=
    forall (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv : Z),
      src19 d c slot hnv z ist pv -> src19 d' c' slot hnv z ist pv.

  Definition wi_post19 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret19 F FB (wz 2) SA19_RET_WI (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st19c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room19 d 21 d'
         /\ match w with
            | None => pv = 0
            | Some (slot, hnv, z, ist) => src19 d' c' slot hnv z ist pv
            end.
  Definition u16_post19 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (c : vmc) (m : mem) (sv : list word)
      (s6 s7 s8 s9 s10 s11 : word)
      (value : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret19 F FB (wz 2) SA19_RET_U16 (wz value) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ 0 <= value < 2^16 /\ st19c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room19 d0 21 d'
         /\ src_keep19 d c d' c'.
  Definition ip_post19 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcv : Z) (s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem),
         ret19 F FB (wz 2) SA19_RET_IP (wz rcv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= rcv < 2^31
         /\ st19 F FB RNG' d' s' m' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room19 d0 21 d'.
  Definition nt_post19 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret19 F FB rcw SA19_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st19 F FB RNG' d' s' m' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room19 d0 22 d'.

  Hypothesis Z19S : zstepS 19%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_prime dmA dfA psa_so set_so_psa.

  Hypothesis WI19 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx19 F FB sv -> st19c F FB RNG d s m c sv -> room19 d 0 d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mWI19 d) s
      (fun r s' RNG' ms' => wi_post19 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA19_RET_WI) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0)
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_want_inf) fc None m (seg_rom psegsAS)).

  Hypothesis RD19 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (k : Z),
    ctx19 F FB sv -> st19c F FB RNG d s m c sv -> room19 d0 k d ->
    exists P : list byte,
      rd19_pre RNG (V_A F) c P m
      /\ rd19_val c P = -1 + Z.of_N (fst (choiceDA 19%N d))
      /\ forall m' : mem, rd19_post (V_A F) c P m m' ->
           st19c F FB RNG (snd (choiceDA 19%N d)) s m' (rd19_c c) sv
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
           /\ room19 d0 k (snd (choiceDA 19%N d))
           /\ src_keep19 d c (snd (choiceDA 19%N d)) (rd19_c c).

  Hypothesis U16_19 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx19 F FB sv -> st19c F FB RNG d s m c sv -> room19 d0 21 d -> frm0 fc ->
    implMDA RNG (mU16_19 d) s
      (fun r s' RNG' ms' => u16_post19 F FB RNG d0 d c m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA19_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).

  Hypothesis PRIME19 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv bits value : Z)
      (ist' : inflate_state) (rcv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx19 F FB sv -> st19c F FB RNG d s m c sv -> room19 d0 21 d -> src19 d c slot hnv z ist pv ->
    -2^31 <= bits < 2^31 -> 0 <= value < 2^16 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflatePrime_m ist bits value = (ist', rcv) -> frm0 fc ->
    implMDA RNG (mST19 slot z ist' hnv d) s
      (fun r s' RNG' ms' => ip_post19 F FB RNG d0 m sv rcv (wz pv) (wz bits) (wz value) s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA19_RET_IP) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz bits) (wz value)
             a3 a4 a5 a6 a7 (wz pv) (wz bits) (wz value) s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_inflatePrime) fc None m (seg_rom psegsAS)).

  Hypothesis NOTE19 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (bits value rcv : Z)
      (t0 t1 t2 a5 a6 a7 s6 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx19 F FB sv -> st19 F FB RNG d s m sv -> room19 d0 21 d ->
    -2^31 <= bits < 2^31 -> 0 <= value < 2^16 -> -2^31 <= rcv < 2^31 -> frm0 fc ->
    implMDA RNG (mNT19 bits value rcv d) s
      (fun r s' RNG' ms' => nt_post19 F FB RNG d0 m sv (wz rcv) s6 (wz bits) (wz value) s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz rcv) (wz SA19_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA19_NFMT)
             (wz bits) (wz value) (wz rcv) a5 a6 a7 s6 (wz bits) (wz value) s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

  Lemma implMDA_bindD19 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run19 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix19 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.

  Lemma presFA_trans19 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.

  Lemma post19 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st19 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room19 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 19%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame19 k d dx MFx K).
  Qed.

  Theorem iprime_SA :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 19%N.
  Proof.
    unfold arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 19%N d) with (zstepS 19%N d).
    rewrite Z19S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_prime.
    rewrite <- sa19_entry_arm.
    assert (CTX : ctx19 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    destruct MI as (c0 & MC0).
    assert (S0 : st19c F FB RNG d s m c0 sv).
    { split; [exact FPA|]. split; [exact MC0|]. split; [exists lo, mid; exact DF| exact DK]. }
    assert (RM0 : room19 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }

    apply implMDA_prefix19. unfold arm_regsSA.
    eapply (sa19_s0 _ RNG (V_A F) m FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD19.
    { eapply (WI19 F FB RNG d s m c0 sv); [exact CTX| exact S0| exact RM0| exact XK| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wi_post19 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }

    destruct (RD19 F FB RNG2 d d2 s2 m2 c2 sv 21 CTX S2 RM2) as (P & RPRE & EVB & RDK).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 19) (choiceDA 19%N));
      [intros s0; apply dsl_choice_run19|].
    cbv beta.
    pose proof (rd19_val_range c2 P) as RVR. rewrite EVB in RVR.
    set (bits := -1 + Z.of_N (fst (choiceDA 19%N d2))) in *.
    set (d3 := snd (choiceDA 19%N d2)) in *.
    assert (BTR : -2^31 <= bits < 2^31) by (clearbody bits; lia).

    apply implMDA_prefix19. unfold arm_regsSA.
    eapply (sa19_s1r _ RNG2 (V_A F) c2 P m2 FR2 fc2); [exact RPRE|].
    intros m3 y11 y12 y13 RPOST. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (RDK m3 RPOST) as (S3 & PR3 & RM3 & SK3).
    rewrite EVB.
    pose proof (presFA_trans19 _ _ _ _ _ PR2 PR3) as PR03.
    eapply implMDA_bindD19.
    { eapply (U16_19 F FB RNG2 d d3 s2 m3 (rd19_c c2) sv); [exact CTX| exact S3| exact RM3| exact FRM2]. }
    cbv beta. intros value d4 s4 RNG4 ms4 PO4. cbn [fst snd] in PO4. unfold u16_post19 in PO4.
    destruct PO4 as (FK4 & fc4 & m4 & c4 & RT4 & FRM4 & VR & S4 & PR4 & RM4 & SK4).
    destruct RT4 as (ra4 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR4 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK4) as FK04.
    pose proof (presFA_trans19 _ _ _ _ _ PR03 PR4) as PR04.

    apply implMDA_prefix19. unfold arm_regsSA.
    eapply (sa19_s3 _ RNG4 pv m4 FR4 fc4); [exact PVR| |].
    -
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run19 RNG4 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post19 F FB RNG RNG4 d d4 s4 m m4 sv _ _ DSL_SKIP 21);
        [exact FK04| exists c4; exact S4| exact FRM4| unfold DSL_SKIP; lia| exact PR04| exact RM4| lia].
    -
      intros PNZ. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      pose proof (SK4 slot hnv z ist pv (SK3 slot hnv z ist pv WRES)) as SRC.
      fold bits.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflatePrime_m ist bits value) as [ist' rcv] eqn:EPR.
      cbv beta iota.
      eapply implMDA_bindD19.
      { eapply (PRIME19 F FB RNG4 d d4 s4 m4 c4 sv slot hnv z ist pv bits value ist' rcv);
          [exact CTX| exact S4| exact RM4| exact SRC| exact BTR| exact VR| exact EPR| exact FRM4]. }
      cbv beta. intros [] d5 s5' RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold ip_post19 in PO5.
      destruct PO5 as (FK5 & fc5 & m5 & RT5 & FRM5 & RCR & S5 & PR5 & RM5).
      destruct RT5 as (ra5 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR5 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FK5) as FK05.
      pose proof (presFA_trans19 _ _ _ _ _ PR04 PR5) as PR05.

      apply implMDA_prefix19. unfold arm_regsSA.
      eapply (sa19_s4 _ RNG5 m5 FR5 fc5).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD19.
      { eapply (NOTE19 F FB RNG5 d d5 s5' m5 sv bits value rcv); [exact CTX| exact S5| exact RM5| exact BTR| exact VR| exact RCR| exact FRM5]. }
      cbv beta. intros [] d6 s6' RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold nt_post19 in PO6.
      destruct PO6 as (FK6 & y0 & fc6 & m6 & RT6 & FRM6 & S6 & PR6 & RM6).
      destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK05 FK6) as FK06.
      pose proof (presFA_trans19 _ _ _ _ _ PR05 PR6) as PR06.

      apply (implMDA_run19 RNG6 _ (fun d0 : DS => (ZArmsD.rc_okZ rcv, d0))); [intros s0; reflexivity|].
      unfold arm_regsSA.
      eapply (sa19_tail _ RNG6 rcv m6 FR6 fc6); [exact RCR|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      rewrite (snez_rc_okZ19 rcv).
      eapply (post19 F FB RNG RNG6 d d6 s6' m m6 sv _ _ (ZArmsD.rc_okZ rcv) 22);
        [exact FK06| exact S6| exact FRM6| exact (rc_okZ_range19 rcv)| exact PR06| exact RM6| lia].
  Qed.

End Arm19SA.
