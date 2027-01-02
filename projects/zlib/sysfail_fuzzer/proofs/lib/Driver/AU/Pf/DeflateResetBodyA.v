(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU DispatchSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetWalkAU.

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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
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
    actx_okA F /\ ac_sp F = ac_s1 F + SAU_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
   
  Definition frame13 (F : actxA) (FB : Z) (sv : list word) (hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ rw_cells psegsAUS m (ac_s1 F + 112) [C8 hw].
  Definition st13c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame13 F FB sv hw m /\ dfkA FB m.
  Definition st13 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists c : vmc, st13c F FB RNG d s m c sv hw.
   
  Definition room13 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSAU d0 /\ mfSA k d0 d /\ dinv d.
   
  Definition ret13 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAUS).
   
  Definition src13 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z) (hw : word) : Prop :=
    0 < pv < 2^64 /\ hw = wz hnv /\ (slot < 16)%N /\ 0 <= hnv < 2^64
    /\ nthN slot (d_h d) h_empty = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.
   
  Definition adl13 (RNG : footprint) (m : mem) (pv ad : Z) : Prop :=
    0 < pv /\ pv + 112 <= 2^47 /\ 0 <= ad < 2^64
    /\ rw_cells psegsAUS m (pv + 96) [C8 (wz ad)]
    /\ u8ro psegsAUS m (Z.shiftr (pv + 96) 3 + SHB) [Z_to_bv 8 0]
    /\ rng RNG (pv + 96) 8 /\ rng RNG (Z.shiftr (pv + 96) 3 + SHB) 1 /\ pv mod 8 = 0.

   
  Definition wd_post13 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (hw : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret13 F FB (wz 2) SA13_RET_WD (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st13c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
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
      /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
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
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room13 d0 22 d'.

   
  Lemma implMDA_bindD13 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run13 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAUS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
   
  Lemma implMDA_seq13 : forall {A} RNG (c : Monad.M PStateA A) s Q (P : machine_state -> Prop) ms,
    evtFA psegsAUS RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q P ms H K. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'. exact (K ms' H').
  Qed.
  Lemma implMDA_prefix13 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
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
  Lemma minvc_meminv13 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAUS m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    exact MEMI.
  Qed.
  Lemma minvc_glob13 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> glob_shzSAU m.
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
    unfold ARM_STACK_A, SAU_DS_FRAME in *.
    split; [lia|]. split; [lia|]. clear - A32 ESP. Z.div_mod_to_equations. lia.
  Qed.
  Lemma rng_hn13 : forall F FB sv RNG, ctx13 F FB sv -> fpA F RNG -> rng RNG (ac_s1 F + 112) 8.
  Proof.
    intros F FB sv RNG (AOK & ESP & _) (FP1 & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & A6 & A7 & ATP & _).
    unfold ARM_STACK_A, SAU_DS_FRAME in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia].
  Qed.
   
  Lemma rng_v13 : forall F RNG, fpA F RNG ->
    rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE)).
  Proof. intros F RNG (_ & _ & _ & _ & _ & FV & FS & _). split; [exact FV| exact FS]. Qed.

   
  Lemma post13 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (hw gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st13 F FB RNGx dx sx mx sv hw -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> room13 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSAU librep hp AI F FB 13%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSAU F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SAU_DEPI) fcx None mx (seg_rom psegsAUS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & ((lo & mid & DFx) & _) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSAU.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame13 k d dx MFx K).
  Qed.

End Arm13SA.
