(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2 InflateSync.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A15_walk SA_A15_hwalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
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

Lemma mf_arm_frame15 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

Lemma sd_pc_same15A : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma choice_state15A : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA dd)
  = sd_pc dd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c').
Proof.
  intros dd c' E3 E5. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe dd) (d_pc dd)); destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); try lia; cbn [snd];
    first [reflexivity | (rewrite sd_pc_same15A; reflexivity)].
Qed.
Lemma choice_pc15A : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd -> vm_wf dd ->
  d_op_off dd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c' <= d_fe dd
  /\ d_pc dd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c'.
Proof.
  intros dd c' E3 E5 WF. pose proof (vw_cur _ WF) as CUR.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc. rewrite E3, E5.
  destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); lia.
Qed.
Lemma vm_wf_sd_pc15A : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc15A : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc15A; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
Lemma mf_sd_pc15 : forall k (d0 d : DS) x, mfSA k d0 d -> d_pc d <= x <= d_fe d -> mfSA k d0 (sd_pc d x).
Proof.
  intros k d0 d x M R. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_pcA _ _ _ M).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA _ _ _ M).
  destruct M; destruct d; constructor; cbn in *; try assumption; lia.
Qed.
Lemma dsl_choice_run15 : forall n (d : DS) (st : PStateA),
  (DslPrimD.dsl_choice n : MDA N) d st = mret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA n d) st.
Proof.
  intros. unfold DslPrimD.dsl_choice, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA, DslPrimD.dsl_u8.
  change (pureD _) with (pureD (T:=zt) (H:=zobj) (St:=PStateA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA).
  unfold bindD, pureD, retD, mbind, mret; cbn [ITree.ebind ITree.bind fst snd].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d) as [b d1]. reflexivity.
Qed.

#[local] Abbreviation u8pc15 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc.
#[local] Abbreviation u8val15 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val.
Lemma set_nthN_twice15 {A} : forall (l : list A) (n : N) (a b : A), set_nthN n (set_nthN n l a) b = set_nthN n l b.
Proof.
  induction l as [|x t IH]; intros n a b; [reflexivity|].
  destruct (N.eq_dec n 0) as [E|E].
  - subst n. reflexivity.
  - cbn [set_nthN]. rewrite (proj2 (N.eqb_neq n 0) E). cbn [set_nthN]. rewrite (proj2 (N.eqb_neq n 0) E).
    rewrite IH. reflexivity.
Qed.

Lemma iwb5_nwb15 : forall b0 b1,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.iwb5S (b0 mod 8) (b1 mod 5) = SA_A15_lib.nwbSA b0 b1.
Proof.
  intros b0 b1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.iwb5S, SA_A15_lib.nwbSA.
  pose proof (Z.mod_pos_bound b1 5 ltac:(lia)) as R.
  assert (C : b1 mod 5 = 0 \/ b1 mod 5 = 1 \/ b1 mod 5 = 2 \/ b1 mod 5 = 3 \/ b1 mod 5 = 4) by lia.
  destruct C as [E|[E|[E|[E|E]]]]; rewrite E; cbn -[Z.modulo]; lia.
Qed.

Section Arm15SA.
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

  Definition mWI15 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf dmA dfA psa_so set_so_psa.
  Definition mIR15 (z : zstrm) (st : inflate_state) : MDA (inflate_state * zstrm * Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (T:=zt) (H:=zobj) dmA dfA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateSync.inflateResetH_m hk st z).
  Definition mIR2_15 (z : zstrm) (st : inflate_state) (nwb : Z) : MDA (inflate_state * zstrm * Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (T:=zt) (H:=zobj) dmA dfA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflateReset2_m hk st z nwb).
  Definition mNT15 (ln : list Z) : MDA unit := znote psa_so set_so_psa ln.

  Definition ctx15 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition frame15 (F : actxA) (FB : Z) (sv : list word) (hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 hw].
  Definition st15c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame15 F FB sv hw m /\ dfkA FB m.
  Definition st15 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists c : vmc, st15c F FB RNG d s m c sv hw.
  Definition room15 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d.
  Definition ret15 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).

  Definition src15 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (st : inflate_state) (pv : Z) (hw : word) : Prop :=
    0 < pv < 2^64 /\ hw = wz hnv /\ (slot < 16)%N /\ 0 <= hnv < 2^64
    /\ nthN slot (d_h d) h_empty = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z st); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.

  Definition wi_post15 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option (N * Z * zstrm * inflate_state)) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (hw : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret15 F FB (wz 2) SA15_RET_WI (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st15c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room15 d 21 d'
         /\ match w with
            | None => pv = 0
            | Some (slot, hnv, z, st) => src15 d' c' slot hnv z st pv hw
            end.

  Definition hrefile15 (d : DS) (slot : N) (hnv : Z) (z : zstrm) (st : inflate_state) : DS :=
    sd_h d (set_nthN slot (d_h d)
      {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z st); h_n := hnv |}).
  Definition ir_post15 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (slot : N) (hnv pv : Z)
      (s6 s7 s8 s9 s10 s11 : word) (r : inflate_state * zstrm * Z) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret15 F FB (wz pv) SA15_RET_R0 (wz (snd r)) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= snd r < 2^31
         /\ st15c F FB RNG' (hrefile15 d' slot hnv (snd (fst r)) (fst (fst r))) s' m' c' sv (wz hnv)
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room15 d0 23 (hrefile15 d' slot hnv (snd (fst r)) (fst (fst r))).
  Definition ir2_post15 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (slot : N) (hnv pv : Z)
      (s6 s7 s8 s9 s10 s11 : word) (r : inflate_state * zstrm * Z) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret15 F FB (wz pv) SA15_RET_R2 (wz (snd r)) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= snd r < 2^31
         /\ st15c F FB RNG' (hrefile15 d' slot hnv (snd (fst r)) (fst (fst r))) s' m' c' sv (wz hnv)
         /\ nthN slot (pws c') 0 = pv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room15 d0 23 (hrefile15 d' slot hnv (snd (fst r)) (fst (fst r))).
  Definition nt_post15 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (rcw : word)
      (s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (hw' : word),
         ret15 F FB rcw SA15_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st15 F FB RNG' d' s' m' sv hw'
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room15 d0 24 d'.

  Lemma mf_refile15 : forall k (d0 d : DS) (slot : N) (n1 n2 : Z) (z : zstrm) (st : inflate_state),
    mfSA k d0 (hrefile15 d slot n1 z st) -> mfSA k d0 (hrefile15 d slot n2 z st).
  Proof. intros k d0 d slot n1 n2 z st M. destruct M; constructor; assumption. Qed.
  Lemma dinv_refile15 : forall (d : DS) (slot : N) (n1 n2 : Z) (z : zstrm) (st : inflate_state),
    dinv (hrefile15 d slot n1 z st) -> 0 <= n2 < 2^64 -> dinv (hrefile15 d slot n2 z st).
  Proof.
    intros d slot n1 n2 z st D N2.
    pose proof (SA_A15_lib.hstore_dinvSA (hrefile15 d slot n1 z st) slot OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF
                  (ZO_inf z st) n2 D eq_refl ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; lia) N2) as D'.
    assert (EQ : sd_h (hrefile15 d slot n1 z st)
                   (set_nthN slot (d_h (hrefile15 d slot n1 z st))
                      {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z st); h_n := n2 |})
                 = hrefile15 d slot n2 z st).
    { unfold hrefile15.
      rewrite <- (set_nthN_twice15 (d_h d) slot
                    {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z st); h_n := n1 |}
                    {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z st); h_n := n2 |}).
      reflexivity. }
    rewrite <- EQ. exact D'.
  Qed.

  Hypothesis Z15S : zstepS 15%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_reset_r2 dmA dfA psa_so set_so_psa.

  Hypothesis STORE15 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx15 F FB sv -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      rw_cells psegsAS m (ac_s1 F + 112) [C8 w0]
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st15 F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

  Hypothesis WI15 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx15 F FB sv -> st15 F FB RNG d s m sv (wz 0) -> room15 d 0 d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mWI15 d) s
      (fun r s' RNG' ms' => wi_post15 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA15_RET_WI) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (ac_s1 F + 112))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_want_inf) fc None m (seg_rom psegsAS)).

  Hypothesis IR15 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (st : inflate_state) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx15 F FB sv -> st15c F FB RNG d s m c sv hw -> room15 d0 21 d -> frm0 fc ->
    src15 d c slot hnv z st pv hw ->
    implMDA RNG (mIR15 z st d) s
      (fun r s' RNG' ms' => ir_post15 F FB RNG d0 m sv slot hnv pv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz pv) (wz SA15_RET_R0) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv)
             a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_inflateReset) fc None m (seg_rom psegsAS)).

  Hypothesis IR2_15 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (st : inflate_state) (pv nwb : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx15 F FB sv -> st15c F FB RNG d s m c sv hw -> room15 d0 21 d -> frm0 fc ->
    src15 d c slot hnv z st pv hw -> -15 <= nwb <= 47 ->
    implMDA RNG (mIR2_15 z st nwb d) s
      (fun r s' RNG' ms' => ir2_post15 F FB RNG d0 m sv slot hnv pv s6 s7 (wz nwb) s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz pv) (wz SA15_RET_R2) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz nwb)
             a2 a3 a4 a5 a6 a7 s6 s7 (wz nwb) s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_inflateReset2) fc None m (seg_rom psegsAS)).

  Hypothesis NT15 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (ln : list Z) (which : N) (wbv rcv : Z) (rcw : word)
      (t0 t1 t2 a5 a6 a7 s8 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx15 F FB sv -> st15c F FB RNG d s m c sv hw -> room15 d0 23 d -> frm0 fc ->
    (which < 2)%N -> -2^31 <= wbv < 2^31 -> -2^31 <= rcv < 2^31 ->
    ln = DslBytes.s "inf_reset which="%string ++ udecN which ++ DslBytes.s " wb="%string ++ sdecZ wbv
         ++ DslBytes.s " rc="%string ++ sdecZ rcv ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl ->
    implMDA RNG (mNT15 ln d) s
      (fun r s' RNG' ms' => nt_post15 F FB RNG d0 m sv rcw (wz (Z.of_N which)) (wz wbv) s8 (wz rcv) s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA15_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA15_FMT)
             (wz (Z.of_N which)) (wz wbv) (wz rcv) a5 a6 a7 (wz (Z.of_N which)) (wz wbv) s8 (wz rcv) s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

  Hypothesis RF15 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (st : inflate_state) (pv n' : Z),
    ctx15 F FB sv -> st15c F FB RNG (hrefile15 d slot hnv z st) s m c sv hw -> (slot < 16)%N -> 0 < pv < 2^64 ->
    0 <= hnv < 2^64 -> nthN slot (pws c) 0 = pv -> 0 <= n' < 2^64 ->
    0 < V_A F /\ V_A F + 648 <= 2^47
    /\ rw_cells psegsAS m (V_A F + 192) (hcells (mv_h c)) /\ length (mv_h c) = 16%nat /\ Forall h_wf (mv_h c)
    /\ u8ro psegsAS m (Z.shiftr (V_A F) 3 + SHB) (repeat (Z_to_bv 8 0) 81) /\ 0 <= Z.shiftr (V_A F) 3 + SHB
    /\ rng RNG (V_A F) 648 /\ rng RNG (Z.shiftr (V_A F) 3 + SHB) 81
    /\ hfind4 (mv_h c) pv = Some (N.to_nat slot)
    /\ rw_cells psegsAS m (V_A F + 24 * Z.of_N slot + 208) [C8 (wz hnv)]
    /\ (forall m' : mem, munch [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)] m m' ->
          wmono psegsAS m m' -> mem_inv psegsAS m' ->
          rw_cells psegsAS m' (V_A F + 24 * Z.of_N slot + 208) [C8 (wz n')] ->
          st15 F FB RNG (hrefile15 d slot n' z st) s m' sv hw /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m').

  Hypothesis CH15 : forall F (RNG : footprint) (d : DS) s m m' c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    VAT psegsAS m' (V_A F) (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) ->
    MemInvAc librep hp AI F RNG (sd_pc d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) s m'
      (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)).

  Hypothesis PRESF15 : forall F (RNG : footprint) (d : DS) s m m' c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Hypothesis DFKP15 : forall (F : actxA) (FB : Z) (RNG : footprint) st
      (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (m0 m m' : word -> option byte),
    actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st
                    (LB ++ ac_fk (arm_ctxA F FB)) m0 ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m -> dfkA FB m'.

  Hypothesis XKKEEP15 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC15 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m.

  Lemma implMDA_bindD15 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_prefix15 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.

  Lemma presFA_trans15 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma minvc_meminv15 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAS m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    exact MEMI.
  Qed.
  Lemma minvc_glob15 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> glob_shzSA m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                          & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST).
    exact GLOB.
  Qed.
  Lemma hn_num15 : forall F FB sv, ctx15 F FB sv -> 0 <= ac_s1 F /\ ac_s1 F + 128 <= 2^64 /\ ac_s1 F mod 8 = 0.
  Proof.
    intros F FB sv (AOK & ESP & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & _).
    assert (AT : 0 <= ATOP).
    { pose proof ATOP_range as (R & _). assert (M0 : 0 <= ATOP_MIN) by (vm_compute; discriminate). lia. }
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    split; [lia|]. split; [lia|]. clear - A32 ESP. Z.div_mod_to_equations. lia.
  Qed.
  Lemma rng_hn15 : forall F FB sv RNG, ctx15 F FB sv -> fpA F RNG -> rng RNG (ac_s1 F + 112) 8.
  Proof.
    intros F FB sv RNG (AOK & ESP & _) (FP1 & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & A6 & A7 & ATP & _).
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia].
  Qed.

  Lemma v_below15A : forall F, actx_siteA F -> V_A F + SA_V_SIZE <= ac_lo F.
  Proof.
    intros F AOK.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia.
  Qed.

  Lemma choice_close15 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (sv : list word) (hw : word),
    ctx15 F FB sv -> st15c F FB RNG d s m c sv hw -> 0 < Z.of_nat (length (d_prog d)) ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    VAT psegsAS m' (V_A F) (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) ->
    st15c F FB RNG (sd_pc d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) s m'
      (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) sv hw
    /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Proof.
    intros F FB RNG d s m m' c sv hw CTX (FP & MC & ((lo & mid & DF) & N) & DK) PL MU WM MI' V'.
    pose proof CTX as (AOK & ESP & BK & LSV & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (ASITE & _).
    pose proof (v_below15A _ ASITE) as VB.
    change (V_A (arm_ctxA F FB)) with (V_A F) in VB. change (ac_lo (arm_ctxA F FB)) with (ac_lo F) in VB.
    pose proof (hn_num15 F FB sv CTX) as (S0 & SB & S8).
    assert (VS : V_A F + SA_V_SIZE <= ac_s1 F).
    { destruct AOK as (A32 & ALO & ARS & ASP & AAB & _). unfold ARM_STACK_A, SA_DS_FRAME in *. lia. }
    unfold SA_V_SIZE in VS.
    pose proof (PRESF15 (arm_ctxA F FB) RNG d s m m' c ASITE MC MU WM) as PV.
    pose proof MC as MC0. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff in MC0. destruct MC0 as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HA' & _).
    split.
    - split; [exact FP|]. split.
      + exact (CH15 (arm_ctxA F FB) RNG d s m m' c ASITE MC PL MU WM MI' V').
      + split; [split|].
        * exists lo, mid. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.dframeA_keepSA;
            [exact LSV| exact DF| exact MU| exact WM|].
          cbn [disjoint_from]. split; [lia| exact I].
        * eapply rw_cells_transport; [exact N| exact MU| exact WM|].
          cbn [disjoint_from cells_size csize]. split; [lia| exact I].
        * eapply (DFKP15 F FB RNG _ _ _ m m' AOK HA' PV DK).
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA; [| exact PV].
      intros a X. unfold winArmSA. right. exact X.
  Qed.

  Lemma choice_eq15 : forall (n : N) (d : DS) (c : vmc) PAY CFG, vm_rel hp PAY CFG d c -> vm_wf d -> n <> 0%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA n d
    = ((Z.to_N (u8val15 c (to_bytes (d_prog d))) mod n)%N, sd_pc d (u8pc15 c)).
  Proof.
    intros n d c PAY CFG REL WF NZ.
    assert (UV : fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d) = u8val15 c (to_bytes (d_prog d)))
      by exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.u8_simA hp PAY CFG d c REL WF)).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA. rewrite <- UV, <- (choice_state15A d c E3 E5).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d) as [b0 d3].
    destruct n as [|p]; [exfalso; apply NZ; reflexivity| reflexivity].
  Qed.

  Theorem SA_A15_proof :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 15%N.
  Proof.
    unfold arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 15%N d) with (zstepS 15%N d).
    rewrite Z15S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_reset_r2.
    rewrite <- sa15_entry_arm.
    assert (CTX : ctx15 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    pose proof (hn_num15 F FB sv CTX) as (S0 & SB & S8).
    pose proof (rng_hn15 F FB sv RNG CTX FPA) as RH.
    assert (MEMI : mem_inv psegsAS m) by (destruct MI as (c0 & MC0); exact (minvc_meminv15 _ _ _ _ _ _ MC0)).
    destruct (STORE15 F FB RNG d s m lo mid sv CTX FPA MI DF DK) as (w0 & N0 & ST1).
    assert (RM0 : room15 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }

    apply implMDA_prefix15. unfold arm_regsSA.
    eapply (sa15_s0 _ RNG (V_A F) (ac_s1 F) w0 m FR fc); [exact S0| exact SB| exact S8| exact MEMI| exact N0| exact RH|].
    intros m1 MU1 WM1 MI1 N1. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (ST1 m1 MU1 WM1 MI1 N1) as [S1 PR01].
    pose proof S1 as (c1 & _ & MC1 & _).
    pose proof (XKKEEP15 (arm_ctxA F FB) (winArmSA F FB) m m1 XK PR01 (minvc_glob15 _ _ _ _ _ _ MC1)) as LOC1.
    eapply implMDA_bindD15.
    { eapply (WI15 F FB RNG d s m1 sv); [exact CTX| exact S1| exact RM0| exact LOC1| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wi_post15 in PO2.
    destruct PO2 as (FK2 & pv & hw2 & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    pose proof (presFA_trans15 _ _ _ _ _ PR01 PR2) as PR02.

    pose proof S2 as (FPA2 & MC2 & ((lo2 & mid2 & DF2) & N2) & DK2).
    assert (PLP2 : 0 < Z.of_nat (length (d_prog d2))).
    { destruct RM2 as ((_ & PL) & _ & MF2 & _).
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ MF2). exact PL. }
    destruct (SA_A15_lib.arm_vop_ctx_ofSA librep hp AI F FB RNG2 d2 s2 m2 c2 AOK BK FPA2 MC2 PLP2) as (VC2 & REL2 & WF2).
    destruct VC2 as (IH2 & VTOP2 & V82 & VAT2 & WFC2 & MEMI2 & RV2 & RO2 & LEN2 & PCFE2 & FEL2 & SZP2 & AMP2 & RP2 & RPS2
                     & SEP2 & SZV2 & RVS2 & AMV2 & SHB2 & P02 & PLO2 & PRE2).
    pose proof REL2 as (E1 & E2 & E3 & E4 & E5 & _).
    assert (UV : fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d2)
                 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c2 (to_bytes (d_prog d2)))
      by exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.u8_simA hp (ac_pay F) (ac_cfg F) d2 c2 REL2
                         WF2)).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG2 _
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 2));
      [intros s0; apply dsl_choice_run15|].
    assert (CHE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 2 d2
                  = ((Z.to_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c2 (to_bytes (d_prog d2))) mod 2)%N,
                     sd_pc d2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c2))).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA. rewrite <- UV, <- (choice_state15A d2 c2 E3 E5).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d2) as [b0 d3]. reflexivity. }
    rewrite CHE. cbn [fst snd]. cbv beta.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] st]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (ASITE & _).
    apply implMDA_prefix15. unfold arm_regsSA.
    eapply (sa15_s1 _ RNG2 (V_A F) (ac_s1 F) pv (bv_unsigned hw2) c2 (to_bytes (d_prog d2)) m2 FR2 fc2);
      [ exact S0 | exact SB | exact S8 | exact PVR | rewrite Z_to_bv_bv_unsigned; exact N2
      | exact (rng_hn15 F FB sv RNG2 CTX FPA2)
      | exact VAT2 | exact RO2 | exact MEMI2 | exact PRE2
      | rewrite <- LEN2; unfold to_bytes; rewrite length_map; exact PLP2
      | exact SZV2 | exact SZP2 | exact AMV2 | exact AMP2
      | exact RV2 | exact RVS2 | exact RP2 | exact RPS2 | right | | | | ].
    { pose proof (v_below15A _ ASITE) as VB.
      change (V_A (arm_ctxA F FB)) with (V_A F) in VB. change (ac_lo (arm_ctxA F FB)) with (ac_lo F) in VB.
      destruct AOK as (A32 & ALO & ARS & ASP & AAB & _). unfold ARM_STACK_A, SA_DS_FRAME, SA_V_SIZE in *. lia. }
    -
      intros z10 z11 z12 z13 FEND.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      pose proof RM2 as (AR & GZ & MF2 & DI2).
      assert (PCE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c2 = d_pc d2).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc. rewrite E3, E5 in *.
        destruct (Z.ltb_spec (d_pc d2) (d_fe d2)); lia. }
      assert (VE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c2 (to_bytes (d_prog d2)) = 0).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val.
        replace (mv_pc c2 <? mv_frame_end c2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
      rewrite VE, PCE, sd_pc_same15A. change ((Z.to_N 0 mod 2)%N) with 0%N.
      apply implMDA_prefix15.
      eapply (sa15_endw _ RNG2 (ac_s1 F) pv (bv_unsigned hw2) m2 FR2 fc2);
        [ exact S0 | exact SB | exact S8 | exact PVR | exact MEMI2 | rewrite Z_to_bv_bv_unsigned; exact N2
        | exact (rng_hn15 F FB sv RNG2 CTX FPA2) | | ].
      +
        intros PV0. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        destruct w as [[[[slot hnv] z] st]|]; [destruct WRES as (X & _); exfalso; lia|]. cbv iota.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG2 _ (fun d0 : DS => (DSL_SKIP, d0)));
          [intros s0; reflexivity|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        split; [exact FK2|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_exitSA;
          [ exact FRM2 | unfold DSL_SKIP; lia | exists c2; exact MC2 | exact DF2 | exact DK2 | exact PR02 | ].
        eapply (mf_arm_frame15 21); [exact MF2| lia].
      +
        intros z10' PVN.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        destruct w as [[[[slot hnv0] z] st]|]; [| exfalso; apply PVN; exact WRES].
        pose proof WRES as (PVR' & HW2 & SL & HNR & HSLOT & PWS).
        assert (HU : bv_unsigned hw2 = hnv0).
        { rewrite HW2, Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with 18446744073709551616.
          apply Z.mod_small. lia. }
        rewrite HU.
        apply implMDA_prefix15.
        eapply (sa15_w0 _ RNG2 m2 FR2 fc2).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        cbv beta iota zeta. cbn [N.eqb].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_bindD_cps.
        eapply implMDA_bindD15.
        { eapply (IR15 F FB RNG2 d _ s2 m2 _ sv hw2 slot hnv0 z st pv); [exact CTX| exact S2| exact RM2| exact FRM2| exact WRES]. }
        cbv beta. intros [[st' z'] rcv] d4 s4 RNG4 ms4 PO4. cbn [fst snd] in PO4. unfold ir_post15 in PO4. cbn [fst snd] in PO4.
        destruct PO4 as (FK4 & fc4 & m4 & c4 & RT4 & FRM4 & RCR & S4 & PR4 & RM4).
        destruct RT4 as (ra4 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR4 & ->).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK4) as FK04.
        pose proof (presFA_trans15 _ _ _ _ _ PR02 PR4) as PR04.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG4 _ (fun d0 : DS => ((st', z', rcv, _, hnv0), d0)));
          [intros s0; reflexivity|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta. cbn [fst snd].

        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG4 _
                  (fun d0 : DS => (tt, hrefile15 d0 slot hnv0 z' st'))); [intros s0; reflexivity|].
        cbn [fst snd]. cbv beta.

        apply implMDA_prefix15. unfold arm_regsSA.
        eapply (sa15_r0 _ RNG4 m4 FR4 fc4). eapply (sa15_note _ RNG4 (V_A F) m4 FR4 fc4).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        assert (WBR : -2^31 <= wbSA hnv0 < 2^31).
        { unfold wbSA. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
          pose proof (Z.mod_pos_bound hnv0 (2^8) ltac:(lia)). lia. }
        eapply implMDA_bindD15.
        { eapply (NT15 F FB RNG4 d _ s4 m4 c4 sv (wz hnv0) _ 0%N (wbSA hnv0) rcv (wz pv));
            [exact CTX| exact S4| exact RM4| exact FRM4| lia| exact WBR| exact RCR| reflexivity]. }
        cbv beta. intros [] d6 s6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold nt_post15 in PO6.
        destruct PO6 as (FK6 & y0 & fc6 & m6 & hw6 & RT6 & FRM6 & S6 & PR6 & RM6).
        destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FK6) as FK06.
        pose proof (presFA_trans15 _ _ _ _ _ PR04 PR6) as PR06.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG6 _
                 (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
          [intros s0; reflexivity|].
        unfold arm_regsSA.
        eapply (sa15_post _ RNG6 rcv m6 FR6 fc6); [exact RCR|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        pose proof S6 as (c6 & FPA6 & MC6 & ((lo6 & mid6 & DF6) & _) & DK6).
        split; [exact FK06|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_exitSA;
          [ exact FRM6
          | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, DSL_OK, DSL_LIBERR; destruct (_ =? _); lia
          | exists c6; exact MC6 | exact DF6 | exact DK6 | exact PR06 | ].
        eapply (mf_arm_frame15 24); [| lia]. destruct RM6 as (_ & _ & MF6 & _). exact MF6.
    -
      intros m3 z10 z11 z12 z13 z14 z15 z16 PCL PV0 VAT3 RO3 MI3 SZV3 SZP3 MU3 WM3.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct w as [[[[slot hnv] z] st]|]; [destruct WRES as (X & _); exfalso; lia|]. cbv iota.
      destruct (choice_close15 F FB RNG2 d2 s2 m2 m3 c2 sv hw2 CTX S2 PLP2 MU3 WM3 MI3 VAT3) as (S3 & PR23).
      pose proof (choice_pc15A d2 c2 E3 E5 WF2) as (CPA & CPB).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG2 _ (fun d0 : DS => (DSL_SKIP, d0)));
        [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
      pose proof S3 as (FPA3 & MC3 & ((lo3 & mid3 & DF3) & _) & DK3).
      pose proof RM2 as (_ & _ & MF2 & _).
      split; [exact FK2|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_exitSA;
        [ exact FRM2 | unfold DSL_SKIP; lia | exists (set_pc c2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c2)); exact MC3
        | exact DF3 | exact DK3 | exact (presFA_trans15 _ _ _ _ _ PR02 PR23) | ].
      eapply (mf_arm_frame15 21); [| lia]. eapply mf_sd_pc15; [exact MF2| lia].
    -
      intros m3 z10 z11 z12 z13 z14 z15 z16 PCL PVN U0 VAT3 RO3 MI3 SZV3 SZP3 MU3 WM3.
      destruct w as [[[[slot hnv0] z] st]|]; [| exfalso; apply PVN; exact WRES].
      pose proof WRES as (PVR' & HW2 & SL & HNR & HSLOT & PWS).
      destruct (choice_close15 F FB RNG2 d2 s2 m2 m3 c2 sv hw2 CTX S2 PLP2 MU3 WM3 MI3 VAT3) as (S3 & PR23).
      pose proof (choice_pc15A d2 c2 E3 E5 WF2) as (CPA & CPB).
      pose proof RM2 as (AR & GZ & MF2 & DI2).
      assert (RM3 : room15 d 21 (sd_pc d2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c2))).
      { split; [exact AR|]. split; [exact GZ|]. split; [eapply mf_sd_pc15; [exact MF2| lia]|].
        apply dinv_sd_pc15A; [exact DI2| lia]. }
      assert (HU : bv_unsigned hw2 = hnv0).
      { rewrite HW2, Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with 18446744073709551616.
        apply Z.mod_small. lia. }
      rewrite HU.
      assert (WH : (Z.to_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c2 (to_bytes (d_prog d2))) mod 2)%N = 0%N).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range c2 (to_bytes (d_prog d2))) as UR.
        apply N2Z.inj. rewrite N2Z.inj_mod, Z2N.id by lia. exact U0. }
      eapply (sa15_w0 _ RNG2 m3 FR2 fc2).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      cbv beta iota zeta. rewrite WH. cbn [N.eqb].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_bindD_cps.
      eapply implMDA_bindD15.
      { eapply (IR15 F FB RNG2 d _ s2 m3 _ sv hw2 slot hnv0 z st pv); [exact CTX| exact S3| exact RM3| exact FRM2| exact WRES]. }
      cbv beta. intros [[st' z'] rcv] d4 s4 RNG4 ms4 PO4. cbn [fst snd] in PO4. unfold ir_post15 in PO4. cbn [fst snd] in PO4.
      destruct PO4 as (FK4 & fc4 & m4 & c4 & RT4 & FRM4 & RCR & S4 & PR4 & RM4).
      destruct RT4 as (ra4 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR4 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK4) as FK04.
      pose proof (presFA_trans15 _ _ _ _ _ (presFA_trans15 _ _ _ _ _ PR02 PR23) PR4) as PR04.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG4 _ (fun d0 : DS => ((st', z', rcv, _, hnv0), d0)));
        [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta. cbn [fst snd].

      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG4 _
                (fun d0 : DS => (tt, hrefile15 d0 slot hnv0 z' st'))); [intros s0; reflexivity|].
      cbn [fst snd]. cbv beta.

      apply implMDA_prefix15. unfold arm_regsSA.
      eapply (sa15_r0 _ RNG4 m4 FR4 fc4). eapply (sa15_note _ RNG4 (V_A F) m4 FR4 fc4).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      assert (WBR : -2^31 <= wbSA hnv0 < 2^31).
      { unfold wbSA. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
        pose proof (Z.mod_pos_bound hnv0 (2^8) ltac:(lia)). lia. }
      eapply implMDA_bindD15.
      { eapply (NT15 F FB RNG4 d _ s4 m4 c4 sv (wz hnv0) _ 0%N (wbSA hnv0) rcv (wz pv));
          [exact CTX| exact S4| exact RM4| exact FRM4| lia| exact WBR| exact RCR| reflexivity]. }
      cbv beta. intros [] d6 s6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold nt_post15 in PO6.
      destruct PO6 as (FK6 & y0 & fc6 & m6 & hw6 & RT6 & FRM6 & S6 & PR6 & RM6).
      destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FK6) as FK06.
      pose proof (presFA_trans15 _ _ _ _ _ PR04 PR6) as PR06.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG6 _
               (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
        [intros s0; reflexivity|].
      unfold arm_regsSA.
      eapply (sa15_post _ RNG6 rcv m6 FR6 fc6); [exact RCR|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
      pose proof S6 as (c6 & FPA6 & MC6 & ((lo6 & mid6 & DF6) & _) & DK6).
      split; [exact FK06|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_exitSA;
        [ exact FRM6
        | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, DSL_OK, DSL_LIBERR; destruct (_ =? _); lia
        | exists c6; exact MC6 | exact DF6 | exact DK6 | exact PR06 | ].
      eapply (mf_arm_frame15 24); [| lia]. destruct RM6 as (_ & _ & MF6 & _). exact MF6.
    -
      intros m3 z10 z15 z16 PCL PVN U1 VAT3 RO3 MI3 SZV3 SZP3 MU3 WM3.
      destruct w as [[[[slot hnv0] z] st]|]; [| exfalso; apply PVN; exact WRES].
      pose proof WRES as (PVR' & HW2 & SL & HNR & HSLOT & PWS).
      destruct (choice_close15 F FB RNG2 d2 s2 m2 m3 c2 sv hw2 CTX S2 PLP2 MU3 WM3 MI3 VAT3) as (S3 & PR23).
      pose proof (choice_pc15A d2 c2 E3 E5 WF2) as (CPA & CPB).
      pose proof RM2 as (AR & GZ & MF2 & DI2).
      assert (RM3 : room15 d 21 (sd_pc d2 (u8pc15 c2))).
      { split; [exact AR|]. split; [exact GZ|]. split; [eapply mf_sd_pc15; [exact MF2| lia]|].
        apply dinv_sd_pc15A; [exact DI2| lia]. }
      assert (HU : bv_unsigned hw2 = hnv0).
      { rewrite HW2, Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with 18446744073709551616.
        apply Z.mod_small. lia. }
      rewrite HU.
      assert (WH1 : (Z.to_N (u8val15 c2 (to_bytes (d_prog d2))) mod 2)%N = 1%N).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range c2 (to_bytes (d_prog d2))) as UR.
        apply N2Z.inj. rewrite N2Z.inj_mod, Z2N.id by lia. exact U1. }

      pose proof S3 as (FPA3 & MC3 & ((lo3 & mid3 & DF3) & N3) & DK3).
      destruct (SA_A15_lib.arm_vop_ctx_ofSA librep hp AI F FB RNG2 _ s2 m3 _ AOK BK FPA3 MC3 PLP2) as (VC3 & REL3 & WF3).
      destruct VC3 as (IH3 & VTOP3 & V83 & VAT3' & WFC3 & MEMI3 & RV3 & RO3' & LEN3 & PCFE3 & FEL3 & SZP3' & AMP3 & RP3 & RPS3
                       & SEP3 & SZV3' & RVS3 & AMV3 & SHB3 & P03 & PLO3 & PRE3).
      pose proof REL3 as (_ & _ & E33 & _ & E35 & _).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) as UR3.

      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      cbv beta iota zeta. rewrite WH1. cbn [N.eqb].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_bindD_cps.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG2 _
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 8));
        [intros s0; apply dsl_choice_run15|].
      rewrite (choice_eq15 8%N _ _ _ _ REL3 WF3 ltac:(discriminate)). cbn [fst snd]. cbv beta.

      apply implMDA_prefix15.
      change (mv_frame_end c2) with (mv_frame_end (set_pc c2 (u8pc15 c2))).
      eapply (sa15_w1 _ RNG2 (V_A F) (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2)))) m3 FR2 fc2);
        [ exact VAT3' | exact RO3' | exact MEMI3 | exact PRE3
        | rewrite <- LEN3; unfold to_bytes; rewrite length_map; exact PLP2
        | exact SZV3' | exact SZP3' | exact AMV3 | exact AMP3
        | exact RV3 | exact RVS3 | exact RP3 | exact RPS3 | ].
      intros m4 b10 b15 b16 B15E VAT4 RO4 MI4 SZV4 SZP4 MU4 WM4. subst b15.
      destruct (choice_close15 F FB RNG2 _ s2 m3 m4 _ sv hw2 CTX S3 PLP2 MU4 WM4 MI4 VAT4) as (S4 & PR34).
      pose proof (choice_pc15A _ _ E33 E35 WF3) as (CPA3 & CPB3).
      pose proof RM3 as (_ & _ & MF3 & DI3).
      assert (RM4 : room15 d 21 (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))).
      { split; [exact AR|]. split; [exact GZ|]. split; [eapply mf_sd_pc15; [exact MF3| lia]|].
        apply dinv_sd_pc15A; [exact DI3| lia]. }
      pose proof S4 as (FPA4 & MC4 & ((lo4 & mid4 & DF4) & N4) & DK4).
      destruct (SA_A15_lib.arm_vop_ctx_ofSA librep hp AI F FB RNG2 _ s2 m4 _ AOK BK FPA4 MC4 PLP2) as (VC4 & REL4 & WF4).
      destruct VC4 as (IH4 & VTOP4 & V84 & VAT4' & WFC4 & MEMI4 & RV4 & RO4' & LEN4 & PCFE4 & FEL4 & SZP4' & AMP4 & RP4 & RPS4
                       & SEP4 & SZV4' & RVS4 & AMV4 & SHB4 & P04 & PLO4 & PRE4).
      pose proof REL4 as (_ & _ & E43 & _ & E45 & _).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) as UR4.

      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG2 _
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 5));
        [intros s0; apply dsl_choice_run15|].
      rewrite (choice_eq15 5%N _ _ _ _ REL4 WF4 ltac:(discriminate)). cbn [fst snd]. cbv beta.

      apply implMDA_prefix15.
      change (mv_frame_end (set_pc c2 (u8pc15 c2))) with (mv_frame_end (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))).
      eapply (sa15_mode _ RNG2 (V_A F) ((u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8) (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))))) m4 FR2 fc2);
        [ apply Z.mod_pos_bound; lia
        | exact VAT4' | exact RO4' | exact MEMI4 | exact PRE4
        | rewrite <- LEN4; unfold to_bytes; rewrite length_map; exact PLP2
        | exact SZV4' | exact SZP4' | exact AMV4 | exact AMP4
        | exact RV4 | exact RVS4 | exact RP4 | exact RPS4 | ].
      intros m5 e10 e11 e12 e13 e14 e16 e24 E24E VAT5 RO5 MI5 SZV5 SZP5 MU5 WM5. subst e24.
      destruct (choice_close15 F FB RNG2 _ s2 m4 m5 _ sv hw2 CTX S4 PLP2 MU5 WM5 MI5 VAT5) as (S5 & PR45).
      pose proof (choice_pc15A _ _ E43 E45 WF4) as (CPA4 & CPB4).
      pose proof RM4 as (_ & _ & MF4 & DI4).
      assert (RM5 : room15 d 21 (sd_pc (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (u8pc15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))).
      { split; [exact AR|]. split; [exact GZ|]. split; [eapply mf_sd_pc15; [exact MF4| lia]|].
        apply dinv_sd_pc15A; [exact DI4| lia]. }
      assert (NWBE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.iwb5S ((u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8) ((u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N)).
      { rewrite iwb5_nwb15. apply SA_A15_lib.nwbSA_of; lia. }
      assert (NWBR : -15 <= (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N) <= 47).
      { rewrite <- NWBE, iwb5_nwb15. apply SA_A15_lib.nwbSA_range. lia. }
      rewrite NWBE.

      eapply (sa15_r2call _ RNG2 m5 FR2 fc2).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD15.
      { eapply (IR2_15 F FB RNG2 d _ s2 m5 _ sv hw2 slot hnv0 z st pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N));
          [exact CTX| exact S5| exact RM5| exact FRM2| exact WRES| exact NWBR]. }
      cbv beta. intros [[st' z'] rcv] d6 ps6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold ir2_post15 in PO6. cbn [fst snd] in PO6.
      destruct PO6 as (FK6 & fc6 & m6 & c6 & RT6 & FRM6 & RCR & S6 & PWS6 & PR6 & RM6).
      destruct RT6 as (ra6 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR6 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK6) as FK06.
      pose proof (presFA_trans15 _ _ _ _ _ (presFA_trans15 _ _ _ _ _ (presFA_trans15 _ _ _ _ _
                    (presFA_trans15 _ _ _ _ _ PR02 PR23) PR34) PR45) PR6) as PR06.

      apply implMDA_prefix15. unfold arm_regsSA.
      eapply (sa15_r2back _ RNG6 rcv m6 FR6 fc6); [exact RCR| |].
      +
        intros RN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        cbv beta iota zeta.
        match goal with |- context [Z.eqb rcv ?K] =>
          replace (Z.eqb rcv K) with false by (symmetry; apply Z.eqb_neq; exact RN) end.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG6 _ (fun d0 : DS => ((st', z', rcv, _, hnv0), d0)));
          [intros s0; reflexivity|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta. cbn [fst snd].
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG6 _
                  (fun d0 : DS => (tt, hrefile15 d0 slot hnv0 z' st'))); [intros s0; reflexivity|].
        cbn [fst snd]. cbv beta.
        apply implMDA_prefix15.
        eapply (sa15_note _ RNG6 (V_A F) m6 FR6 fc6).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        assert (WBR : -2^31 <= wbSA hnv0 < 2^31).
        { unfold wbSA. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
          pose proof (Z.mod_pos_bound hnv0 (2^8) ltac:(lia)). lia. }
        eapply implMDA_bindD15.
        { eapply (NT15 F FB RNG6 d _ ps6 m6 c6 sv (wz hnv0) _ 1%N (wbSA hnv0) rcv (wz pv));
            [exact CTX| exact S6| exact RM6| exact FRM6| lia| exact WBR| exact RCR| reflexivity]. }
        cbv beta. intros [] d8 ps8 RNG8 ms8 PO8. cbn [fst snd] in PO8. unfold nt_post15 in PO8.
        destruct PO8 as (FK8 & y0 & fc8 & m8 & hw8 & RT8 & FRM8 & S8n & PR8 & RM8).
        destruct RT8 as (ra8 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR8 & ->).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK8) as FK08.
        pose proof (presFA_trans15 _ _ _ _ _ PR06 PR8) as PR08.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG8 _
                 (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
          [intros s0; reflexivity|].
        unfold arm_regsSA.
        eapply (sa15_post _ RNG8 rcv m8 FR8 fc8); [exact RCR|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        pose proof S8n as (c8 & FPA8 & MC8 & ((lo8 & mid8 & DF8) & _) & DK8).
        split; [exact FK08|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_exitSA;
          [ exact FRM8
          | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, DSL_OK, DSL_LIBERR; destruct (_ =? _); lia
          | exists c8; exact MC8 | exact DF8 | exact DK8 | exact PR08 | ].
        eapply (mf_arm_frame15 24); [| lia]. destruct RM8 as (_ & _ & MF8 & _). exact MF8.
      +
        intros R0. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. subst rcv.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG6 _ (fun d0 : DS => ((st', z', 0, _, _), d0)));
          [intros s0; reflexivity|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta. cbn [fst snd].
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG6 _
                  (fun d0 : DS => (tt, hrefile15 d0 slot ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_BIAS) z' st'))); [intros s0; reflexivity|].
        cbn [fst snd]. cbv beta.
        pose proof S6 as (FPA6 & MC6 & _ & _).
        pose proof (minvc_meminv15 _ _ _ _ _ _ MC6) as MEMI6.
        destruct (RF15 F FB RNG6 d6 ps6 m6 c6 sv (wz hnv0) slot hnv0 z' st' pv ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_BIAS) CTX S6 SL PVR' HNR PWS6
                    ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_BIAS; lia))
          as (V0 & V47 & HC6 & HL6 & HW6 & SZ6 & SB6 & RV6 & RS6 & RFIND & NC6 & CLOSE).
        apply implMDA_prefix15.
        change (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A15_walk.SA15_HSET)
          with (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A15_hwalk.SA15_HSET).
        eapply (sa15_hset0 _ RNG6 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N) m6 FR6 fc6).
        eapply (sa15_hloop (mv_h c6) _ RNG6 (V_A F) pv ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N) + 64) 0 m6 FR6 fc6);
          [ rewrite HL6; lia | lia | rewrite HL6; reflexivity | exact V82 | lia | exact V47 | lia | exact HW6 | exact MEMI6
          | replace (V_A F + 24 * 0 + 192) with (V_A F + 192) by lia; exact HC6
          | exact SZ6 | exact SB6 | exact RV6 | exact RS6 | | ].
        *
          intros i k10 k12 k13 k16 HF E12 E13.
          rewrite RFIND in HF. injection HF as HI. subst i.
          assert (SN : Z.of_nat (N.to_nat slot) = Z.of_N slot) by lia.
          rewrite Z.add_0_l, SN in E13. subst k13 k12.
          eapply (sa15_hfound _ RNG6 (V_A F) (Z.of_N slot) ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N) + 64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N) (wz hnv0) m6 FR6 fc6);
            [ exact V82 | lia | exact V47 | lia | exact MEMI6 | exact NC6 | exact SZ6 | exact SB6 | exact RV6 | exact RS6 | ].
          intros m7 q10 q12 MU7 WM7 MI7 C7.
          destruct (CLOSE m7 MU7 WM7 MI7 C7) as (S7 & PR67).
          pose proof S7 as (c7 & S7c).
          assert (RM7 : room15 d 23 (hrefile15 d6 slot ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_BIAS) z' st')).
          { destruct RM6 as (AR6 & GZ6 & MF6 & DI6). split; [exact AR6|]. split; [exact GZ6|]. split.
            - exact (mf_refile15 _ _ _ _ _ _ _ _ MF6).
            - apply (dinv_refile15 _ _ _ _ _ _ DI6). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_BIAS. lia. }
          change (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A15_hwalk.SA15_NOTE_H) with (wz SA15_NOTE).
          eapply (sa15_note _ RNG6 (V_A F) m7 FR6 fc6).
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
          eapply implMDA_bindD15.
          { eapply (NT15 F FB RNG6 d _ ps6 m7 c7 sv (wz hnv0) _ 1%N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (u8val15 (set_pc c2 (u8pc15 c2)) (to_bytes (d_prog (sd_pc d2 (u8pc15 c2))))) mod 8)) (Z.to_N (u8val15 (set_pc (set_pc c2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2)))) (to_bytes (d_prog (sd_pc (sd_pc d2 (u8pc15 c2)) (u8pc15 (set_pc c2 (u8pc15 c2))))))) mod 5)%N) 0 (wz pv));
              [exact CTX| exact S7c| exact RM7| exact FRM6| lia| lia| lia| reflexivity]. }
          cbv beta. intros [] d8 ps8 RNG8 ms8 PO8. cbn [fst snd] in PO8. unfold nt_post15 in PO8.
          destruct PO8 as (FK8 & y0 & fc8 & m8 & hw8 & RT8 & FRM8 & S8n & PR8 & RM8).
          destruct RT8 as (ra8 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR8 & ->).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK8) as FK08.
          pose proof (presFA_trans15 _ _ _ _ _ (presFA_trans15 _ _ _ _ _ PR06 PR67) PR8) as PR08.
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run RNG8 _
                   (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ 0, d0)));
            [intros s0; reflexivity|].
          unfold arm_regsSA.
          eapply (sa15_post _ RNG8 0 m8 FR8 fc8); [lia|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
          pose proof S8n as (c8 & FPA8 & MC8 & ((lo8 & mid8 & DF8) & _) & DK8).
          split; [exact FK08|].
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_exitSA;
            [ exact FRM8
            | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, DSL_OK, DSL_LIBERR; destruct (_ =? _); lia
            | exists c8; exact MC8 | exact DF8 | exact DK8 | exact PR08 | ].
          eapply (mf_arm_frame15 24); [| lia]. destruct RM8 as (_ & _ & MF8 & _). exact MF8.
        *
          intros k10 k12 k13 k16 HF. rewrite RFIND in HF. discriminate HF.
  Qed.
End Arm15SA.
