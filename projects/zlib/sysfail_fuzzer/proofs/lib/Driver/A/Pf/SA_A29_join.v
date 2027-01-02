(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A29_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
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

 
Lemma mf_arm_frame29 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.
 
Lemma mf_tset29 : forall k (d0 d : DS) t, mfSA k d0 d -> mfSA k d0 (sd_t d t).
Proof. intros k d0 d t M. destruct M. destruct d. constructor; cbn in *; assumption. Qed.
Lemma fnv1a_range29 : forall bs h, 0 <= h < 2^64 -> 0 <= SysState.fnv1a h bs < 2^64.
Proof.
  induction bs as [|b r IH]; intros h H; cbn [SysState.fnv1a]; [exact H|].
  apply IH. unfold SysState.m64. apply Z.mod_pos_bound. lia.
Qed.
Lemma digest_range29 : forall s, 0 <= SysState.sysm_file_digest s < 2^64.
Proof. intros s. unfold SysState.sysm_file_digest. apply fnv1a_range29. unfold SysState.FNV_OFFSET. lia. Qed.
 
Lemma file_set_rc0_29 : forall sy p n r s', n <= SysState.FILE_MAX ->
  SysState.sysm_file_set sy p n false = (r, s') -> r = 0.
Proof.
  intros sy p n r s' LE FS. unfold SysState.sysm_file_set in FS. rewrite Z.gtb_ltb in FS.
  rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX n) LE) in FS. cbn [orb andb] in FS.
  injection FS as E1 E2. lia.
Qed.

Section Arm29Join.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Local Open Scope dmd_scope.
  Definition fset_tail29 (src : N) (po : option (list Z)) : MDA Z :=
    match po with
    | None => ret DSL_SKIP
    | Some p =>
        t <- tget ;;
        let '(r, s') := SysState.sysm_file_set (zt_sys t) p (Z.of_nat (List.length p)) false in
        tput (zt_set_sys t s') ;;;
        if negb (r =? 0) then ret DSL_SKIP
        else (znote psa_so set_so_psa
                (DslBytes.s "file_set src="%string ++ DslBytes.udecN src ++ DslBytes.s " size="%string
                 ++ DslBytes.udecZ (Z.of_nat (List.length p)) ++ DslBytes.s " h="%string
                 ++ DslBytes.hex16 (SysState.sysm_file_digest s') ++ [10]) ;;;
              ret DSL_OK)
    end.
   
  Definition mNT29 (src : N) (n h : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "file_set src="%string ++ DslBytes.udecN src ++ DslBytes.s " size="%string ++ DslBytes.udecZ n
       ++ DslBytes.s " h="%string ++ DslBytes.hex16 h ++ [10]).
  Local Close Scope dmd_scope.

   
  Definition ctx29 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat.
  Definition st29c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Definition st29 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st29c F FB RNG d s m c sv.
   
  Definition room29 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d.
   
  Definition ret29 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
   
  Definition cnt29 (F : actxA) (m : mem) (n : Z) : Prop := rw_cells psegsAS m (ac_s1 F + 112) [C8 (wz n)].
   
  Definition src_win29 (F : actxA) (RNG : footprint) (m : mem) (P n : Z) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.buf_asanA m RNG P n
    /\ TrampSysStmt.buf_apart AddrAS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.FSET_DEPTH_A P n
         (wz (ac_s1 F)) (wz RATP_A).

   
  Definition fset_post29 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (n : Z)
      (rcw s6 s7 s8 s9 s10 s11 : word) (r : Z) (s' : SysState.sysS) (ms' : machine_state) : Prop :=
    exists (fc' : bv 32) (m' : mem) (c' : vmc),
      ret29 F FB rcw SA29_RET_SET (wz r) s6 s7 s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ st29c F FB RNG (sd_t d (zt_set_sys (d_t d) s')) s m' c' sv /\ cnt29 F m' n
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Definition dig_post29 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (fc' : bv 32) (m' : mem) (c' : vmc),
      ret29 F FB rcw SA29_RET_DIG (wz (SysState.sysm_file_digest (zt_sys (d_t d)))) s6 s7 s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ st29c F FB RNG d s m' c' sv
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Definition nt_post29 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret29 F FB rcw SA29_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st29c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room29 d0 1 d'.

   
   
  Definition FSET29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (src : N) (p : list Z) (P : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c F FB RNG d s m c sv -> frm0 fc ->
    Forall (fun b => 0 <= b < 256) p -> Z.of_nat (List.length p) <= SysState.FILE_MAX -> 0 < P < 2^64 ->
    cnt29 F m (Z.of_nat (List.length p)) -> bytes_at psegsAS m P (to_bytes p) ->
    src_win29 F RNG m P (Z.of_nat (List.length p)) ->
    let '(r, s') := SysState.sysm_file_set (zt_sys (d_t d)) p (Z.of_nat (List.length p)) false in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG
      (fset_post29 F FB RNG d s m sv (Z.of_nat (List.length p)) (wz (Z.of_N src)) s6 s7 s8 s9 s10 s11 r s')
      (MS (arm_regsSA F FB (wz (Z.of_N src)) (wz SA29_RET_SET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz P)
             (wz (Z.of_nat (List.length p))) a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_tramp_sysm_file_set) fc None m (seg_rom psegsAS)).
  Hypothesis FSET29 : FSET29_stmt.

   
  Definition DIG29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (rcw : word) (n : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c F FB RNG d s m c sv -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG
      (dig_post29 F FB RNG d s m sv rcw (wz n) s7 s8 s9 s10 s11)
      (MS (arm_regsSA F FB rcw (wz SA29_RET_DIG) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz n) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_tramp_sysm_file_digest) fc None m (seg_rom psegsAS)).
  Hypothesis DIG29 : DIG29_stmt.

   
  Definition NOTE29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (src : N) (n h : Z)
      (t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c F FB RNG d s m c sv -> room29 d0 0 d -> frm0 fc ->
    (src < 4)%N -> 0 <= n <= SysState.FILE_MAX -> 0 <= h < 2^64 ->
    implMDA RNG (mNT29 src n h d) s
      (fun r s' RNG' ms' => nt_post29 F FB RNG d0 m sv (wz (Z.of_N src)) (wz n) s7 s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz (Z.of_N src)) (wz SA29_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F))
             (wz SA29_FMT) (wz (Z.of_N src)) (wz n) (wz h) a5 a6 a7 (wz n) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).
  Hypothesis NOTE29 : NOTE29_stmt.

   
  Lemma implMDA_bindD29 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run29 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix29j : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.

   
  Lemma presFA_trans29 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma minvc_meminv29 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAS m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    exact MEMI.
  Qed.
   
  Lemma cnt_rng29 : forall F RNG, actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_s1 F + 112) 8.
  Proof.
    intros F RNG AOK ESP FPA. pose proof FPA as (FP1 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP1|].
    unfold SA_DS_FRAME in ESP. unfold ARM_STACK_A in ALS. split; lia.
  Qed.

   
  Lemma post29 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st29 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room29 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 29%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx) FRMx RC PRx (_ & _ & MFx) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame29 k d dx MFx K).
  Qed.

  

  Lemma join29 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 dJ : DS) (s : PStateA) (m0 mJ : mem) (cJ : vmc)
      (sv : list word) (src : N) (p : list Z) (P : Z)
      (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c F FB RNG dJ s mJ cJ sv -> fpk (ac_L F) RNG0 RNG -> room29 d0 0 dJ -> frm0 fc ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 mJ ->
    (src < 4)%N -> Forall (fun b => 0 <= b < 256) p -> Z.of_nat (List.length p) <= SysState.FILE_MAX -> 0 < P < 2^64 ->
    cnt29 F mJ (Z.of_nat (List.length p)) -> bytes_at psegsAS mJ P (to_bytes p) ->
    src_win29 F RNG mJ P (Z.of_nat (List.length p)) ->
    implMDA RNG (fset_tail29 src (Some p) dJ) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                            /\ arm_postSA librep hp AI F FB 29%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms')
      (MS (arm_regsSA F FB (wz (Z.of_N src)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz P) a1 a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz SA29_JOIN) fc None mJ (seg_rom psegsAS)).
  Proof.
    intros F FB RNG0 RNG d0 dJ s m0 mJ cJ sv src p P ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           FR fc CTX SJ FK0 RMJ FRM PR0 SRC BYP LENP PRNG CNT BAT WIN.
    pose proof CTX as (AOK & ESP & BK & LSV).
    pose proof SJ as (FPA & MCJ & _ & _).
    pose proof (cnt_rng29 F RNG AOK ESP FPA) as R112.
    unfold fset_tail29. cbv beta iota zeta.
     
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG _ (fun d1 : DS => (d_t d1, d1)));
      [intros s0; reflexivity|].
    cbn [fst snd].
    destruct (SysState.sysm_file_set (zt_sys (d_t dJ)) p (Z.of_nat (List.length p)) false) as [r s'] eqn:FS.
    pose proof (file_set_rc0_29 _ _ _ _ _ LENP FS) as R0. subst r.
    cbv beta iota zeta.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG _
             (fun d1 : DS => (tt, sd_t d1 (zt_set_sys (d_t dJ) s'))));
      [intros s0; reflexivity|].
    cbn [fst snd].
    match goal with |- context [if negb (0 =? 0) then ?A else ?B] => change (if negb (0 =? 0) then A else B) with B end.
    set (d3 := sd_t dJ (zt_set_sys (d_t dJ) s')).
    set (n := Z.of_nat (List.length p)) in *.
    assert (NR : 0 <= n <= SysState.FILE_MAX) by (unfold n; lia).
     
    apply implMDA_prefix29j. unfold arm_regsSA.
    eapply (sa29_join _ RNG (ac_s1 F) (wz n) mJ FR fc);
      [exact (minvc_meminv29 _ _ _ _ _ _ MCJ)| exact CNT| exact R112|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
    { pose proof (FSET29 F FB RNG dJ s mJ cJ sv src p P t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                    CTX SJ FRM BYP LENP PRNG CNT BAT WIN) as G.
      fold n in G. rewrite FS in G. cbv beta iota zeta in G. unfold arm_regsSA in G. exact G. }
    cbv beta. intros ms1 (fc1 & m1 & c1 & RT1 & FRM1 & S1 & CNT1 & PR1).
    destruct RT1 as (ra1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR1 & ->).
    pose proof S1 as (FPA1 & MC1 & _ & _).
     
    unfold arm_regsSA.
    eapply (sa29_set_z _ RNG (ac_s1 F) (wz n) m1 FR1 fc1);
      [exact (minvc_meminv29 _ _ _ _ _ _ MC1)| exact CNT1| exact R112|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
    { pose proof (DIG29 F FB RNG d3 s m1 c1 sv (wz (Z.of_N src)) n u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s7 s8 s9 s10 s11
                    u3 u4 u5 u6 FR1 fc1 CTX S1 FRM1) as G.
      unfold arm_regsSA in G. exact G. }
    cbv beta. intros ms2 (fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2).
    destruct RT2 as (ra2 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR2 & ->).
    assert (EH : zt_sys (d_t d3) = s')
      by (unfold d3; cbn [d_t sd_t]; first [reflexivity | (destruct (d_t dJ); reflexivity)]).
    rewrite EH.
    set (h := SysState.sysm_file_digest s').
    pose proof (digest_range29 s') as HR. fold h in HR.
     
    unfold arm_regsSA.
    eapply (sa29_note _ RNG m2 FR2 fc2).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    assert (RM3 : room29 d0 0 d3) by (destruct RMJ as (X1 & X2 & X3); exact (conj X1 (conj X2 (mf_tset29 _ _ _ _ X3)))).
    eapply implMDA_bindD29.
    { eapply (NOTE29 F FB RNG d0 d3 s m2 c2 sv src n h v0 v1 v2 e5 e6 e7 s7 s8 s9 s10 s11 v3 v4 v5 v6 FR2 fc2);
        [exact CTX| exact S2| exact RM3| exact FRM2| exact SRC| exact NR| exact HR]. }
    cbv beta. intros [] d6 s6' RNG6 ms6 PO6. cbn [snd] in PO6. unfold nt_post29 in PO6.
    destruct PO6 as (FK6 & y0 & fc6 & m6 & c6 & RT6 & FRM6 & S6 & PR6 & RM6).
    destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK6) as FK06.
    pose proof (presFA_trans29 _ _ _ _ _ PR0 (presFA_trans29 _ _ _ _ _ PR1 (presFA_trans29 _ _ _ _ _ PR2 PR6))) as PR06.
     
    apply (implMDA_run29 RNG6 _ (fun dd : DS => (DSL_OK, dd))); [intros s0; reflexivity|].
    unfold arm_regsSA.
    eapply (sa29_done _ RNG6 m6 FR6 fc6).
    change (Z_to_bv 64 0) with (Z_to_bv 64 DSL_OK).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply (post29 F FB RNG0 RNG6 d0 d6 s6' m0 m6 sv _ _ DSL_OK 1);
      [exact FK06| exists c6; exact S6| exact FRM6| cbv [DSL_OK]; lia| exact PR06| exact RM6| lia].
  Qed.

   
   
  Definition tk_post29 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (e : list Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (P : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret29 F FB rcw SA29_RET_TAKE (wz P) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st29c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room29 d0 0 d'
         /\ cnt29 F m' (Z.of_nat (List.length e))
         /\ Forall (fun b => 0 <= b < 256) e /\ Z.of_nat (List.length e) <= SysState.FILE_MAX /\ 0 < P < 2^64
         /\ bytes_at psegsAS m' P (to_bytes e) /\ src_win29 F RNG' m' P (Z.of_nat (List.length e)).

   
  Definition TAKE29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (rcw : word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c F FB RNG d s m c sv -> room29 d0 0 d -> frm0 fc ->
    implMDA RNG (dsl_take OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz SC_FILE d) s
      (fun r s' RNG' ms' => tk_post29 F FB RNG d0 m sv rcw s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA29_RET_TAKE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 65536)
             (wz (ac_s1 F + 112)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_take) fc None m (seg_rom psegsAS)).
  Hypothesis TAKE29 : TAKE29_stmt.

   
  Lemma take29 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d1 : DS) (s : PStateA) (m0 m1 : mem) (c1 : vmc)
      (sv : list word) (rcw ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c F FB RNG d1 s m1 c1 sv -> fpk (ac_L F) RNG0 RNG -> room29 d0 0 d1 -> frm0 fc ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m1 ->
    implMDA RNG (bindD (bindD (dsl_take OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz SC_FILE) (fun e => ret (Some e)))
                       (fun po => fset_tail29 0%N po) d1) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                            /\ arm_postSA librep hp AI F FB 29%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms')
      (MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz SA29_TAKE) fc None m1 (seg_rom psegsAS)).
  Proof.
    intros F FB RNG0 RNG d0 d1 s m0 m1 c1 sv rcw ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           CTX S1 FK0 RM1 FRM PR0.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_bindD_cps.
     
    apply implMDA_prefix29j. unfold arm_regsSA.
    eapply (sa29_take0 _ RNG (ac_s1 F) (V_A F) m1 FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD29.
    { eapply (TAKE29 F FB RNG d0 d1 s m1 c1 sv rcw t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc);
        [exact CTX| exact S1| exact RM1| exact FRM]. }
    cbv beta. intros e d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold tk_post29 in PO2.
    destruct PO2 as (FK2 & P & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & CNT2 & BYE & LENE & PRNG & BAT & WIN).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
     
    apply (implMDA_run29 RNG2 _ (fun dd : DS => (Some e, dd))); [intros s0; reflexivity|].
    unfold arm_regsSA.
    eapply (sa29_take1 _ RNG2 m2 FR2 fc2).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    cbv beta. cbn [fst snd].
    eapply (join29 F FB RNG0 RNG2 d0 d2 s2 m0 m2 c2 sv 0%N e P ra2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s6 s7 s8 s9 s10 s11
              u3 u4 u5 u6 FR2 fc2);
      [ exact CTX | exact S2 | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK2)
      | exact RM2 | exact FRM2 | exact (presFA_trans29 _ _ _ _ _ PR0 PR2) | lia | exact BYE | exact LENE | exact PRNG
      | exact CNT2 | exact BAT | exact WIN ].
  Qed.
End Arm29Join.
