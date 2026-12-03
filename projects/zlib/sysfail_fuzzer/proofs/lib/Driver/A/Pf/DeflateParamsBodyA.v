(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader DeflateGz DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A04_H.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A04_walk SA_A04_walk2 SA_A04_walk3.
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
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation dblk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk.
#[local] Abbreviation defh := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh.
Local Notation wz z := (Z_to_bv 64 z).

 
Definition u8D04 (d : DS) : Z * DS :=
  if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
Definition ch04 (n : N) (d : DS) : N * DS :=
  ((if (n =? 0)%N then 0%N else (Z.to_N (fst (u8D04 d)) mod n)%N), snd (u8D04 d)).

 
Lemma mf_arm_frame04 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

Section Arm04SA.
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
   
  Variable IN04 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> vmc -> list word -> word -> word -> word -> Prop.

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

  Definition mWD04 : MDA (option defh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def dmA dfA psa_so set_so_psa.

   
  Definition ctx04 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition frame04 (F : actxA) (FB : Z) (sv : list word) (hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 hw].
  Definition st04c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame04 F FB sv hw m /\ dfkA FB m.
  Definition st04 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists c : vmc, st04c F FB RNG d s m c sv hw.
  Definition room04 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d.
  Definition ret04 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
   
  Definition src04 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z) (hw : word) : Prop :=
    0 < pv < 2^64 /\ hw = wz hnv /\ (slot < 16)%N /\ 0 <= hnv < 2^64
    /\ nthN slot (d_h d) h_empty = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.
  Definition wres04 (w : option defh) (d : DS) (c : vmc) (pv : Z) (hw : word) : Prop :=
    match w with
    | None => pv = 0
    | Some (slot, hnv, z, ds) => src04 d c slot hnv z ds pv hw
    end.

  Definition wd_post04 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option defh) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (hw : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret04 F FB (wz 2) SA4_RET_WD (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st04c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room04 d 21 d' /\ dblk d' /\ 0 <= pv < 2^64
         /\ wres04 w d' c' pv hw.

   
   
  Hypothesis STORE04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx04 F FB sv -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      0 <= ac_s1 F /\ ac_s1 F + 224 <= 2 ^ 47 /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 w0] /\ rng RNG (ac_s1 F + 112) 8
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st04 F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1 /\ glob_shzSA m1.

   
  Hypothesis WD04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> st04 F FB RNG d s m sv (wz 0) -> room04 d 0 d -> dblk d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mWD04 d) s
      (fun r s' RNG' ms' => wd_post04 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA4_RET_WD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (ac_s1 F + 112))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_want_def) fc None m (seg_rom psegsAS)).

   
  Lemma room_program04 d0 k d : room04 d0 k d -> 0 < zlength (d_prog d).
  Proof.
    intros ([_ live] & _ & frame & _).
    rewrite (ArmKitPA.mf_progA _ _ _ frame). exact live.
  Qed.
  Hypothesis RD04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word),
    ctx04 F FB sv -> st04c F FB RNG d s m c sv hw -> 0 < zlength (d_prog d) ->
    exists P : list byte,
      VAT psegsAS m (V_A F) c /\ u8ro psegsAS m (mv_prog c) P /\ mem_inv psegsAS m /\ u8_pre (V_A F) c P
      /\ 0 < mv_prog_len c /\ shz0 psegsAS m (V_A F) VSIZE /\ shz psegsAS m (mv_prog c) (mv_prog_len c)
      /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c)
      /\ rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
      /\ rng RNG (mv_prog c) (mv_prog_len c)
      /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))
      /\ fst (u8D04 d) = u8_val c P /\ 0 <= u8_val c P < 256
      /\ (forall (d0 : DS) (k : Z), room04 d0 k d -> room04 d0 k (snd (u8D04 d)))
      /\ (dblk d -> dblk (snd (u8D04 d)))
      /\ (forall w pv, wres04 w d c pv hw -> wres04 w (snd (u8D04 d)) (set_pc c (u8_pc c)) pv hw)
      /\ forall m' : mem,
           VAT psegsAS m' (V_A F) (set_pc c (u8_pc c)) -> u8ro psegsAS m' (mv_prog c) P -> mem_inv psegsAS m' ->
           shz0 psegsAS m' (V_A F) VSIZE -> shz psegsAS m' (mv_prog c) (mv_prog_len c) ->
           munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
           st04c F FB RNG (snd (u8D04 d)) s m' (set_pc c (u8_pc c)) sv hw
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.

   
  Hypothesis UNSCOPE04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word),
    ctx04 F FB sv -> IN04 F FB RNG d s m c sv hw p q ->
    exists b52 b54 : bv 8,
      0 <= shadow_of FB /\ shadow_of FB + 108 <= 2 ^ 47 /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m (shadow_of FB + 52) [C1 b52] /\ rw_cells psegsAS m (shadow_of FB + 54) [C1 b54]
      /\ rng RNG (shadow_of FB + 52) 1 /\ rng RNG (shadow_of FB + 54) 1
      /\ forall m1 : mem,
           munch [(shadow_of FB + 52, shadow_of FB + 53); (shadow_of FB + 54, shadow_of FB + 55)] m m1 ->
           wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (shadow_of FB + 52) [C1 (Z_to_bv 8 (-8))] ->
           rw_cells psegsAS m1 (shadow_of FB + 54) [C1 (Z_to_bv 8 (-8))] ->
           st04c F FB RNG d s m1 c sv hw /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

  

  Hypothesis XKKEEP04 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC04 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m.

   
  Lemma implMDA_bindD04 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run04 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtF psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix04 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtF psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
   
  Lemma implMDA_run_bind04 : forall {A B} RNG (f : MDA A) (g : DS -> A * DS) (k : A -> MDA B) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    implMDA RNG (k (fst (g d)) (snd (g d))) s Q ms -> implMDA RNG (bindD f k d) s Q ms.
  Proof.
    intros A B RNG f g k d s Q ms RUN H0.
    eapply (implMDA_bindD04 RNG f k d s (fun p s' RNG' ms' => p = g d /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run04 RNG f g d s); [exact RUN|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta. repeat split; reflexivity.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H0. cbn [fst snd] in H0. exact H0.
  Qed.
  Lemma ch04_run : forall (n : N) (d : DS) (s0 : PStateA), @dsl_choice PStateA aptrA zt zobj n d s0 = mret (ch04 n d) s0.
  Proof.
    intros n d s0. reflexivity.
  Qed.

   
  Lemma presFA_trans04 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.

   
  Lemma post04 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (hw gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st04 F FB RNGx dx sx mx sv hw -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room04 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 4%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & ((lo & mid & DFx) & _) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame04 k d dx MFx K).
  Qed.

   
  Lemma exit_p04 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mm mx : mem) (c : vmc)
      (sv : list word) (hw p q gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    ctx04 F FB sv -> fpk (ac_L F) RNG RNGx -> IN04 F FB RNGx dx sx mx c sv hw p q -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room04 d k dx -> 0 <= k <= 64 ->
    evtF psegsAS RNGx
      (fun ms' => fpk (ac_L F) RNG RNGx /\ arm_postSA librep hp AI F FB 4%N d m sv gp tp (rc0, dx) sx RNGx ms')
      (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FRx (wz SA4_P) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros CTX FK INx FRMx RC PRx RMx K.
    destruct (UNSCOPE04 F FB RNGx dx sx mx c sv hw p q CTX INx) as (b52 & b54 & S0 & S1 & MIx & C52 & C54 & R52 & R54 & KU).
    unfold arm_regsSA.
    eapply (sa4_p _ RNGx (shadow_of FB) b52 b54 mx FRx fcx); [exact S0| exact S1| exact MIx| exact C52| exact C54| exact R52| exact R54|].
    intros m1 y10 MU1 WM1 MI1 E52 E54.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (KU m1 MU1 WM1 MI1 E52 E54) as [S1' PR1].
    eapply (post04 F FB RNG RNGx d dx sx m m1 sv hw gp tp rc0 k);
      [exact FK| exists c; exact S1'| exact FRMx| exact RC| exact (presFA_trans04 _ _ _ _ _ PRx PR1)| exact RMx| exact K].
  Qed.

  

  Lemma head04 : forall (KM : option defh -> N -> N -> zt -> MDA Z)
      (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (lo mid : list byte) (sv : list word)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem)
      (Q : Z * DS -> PStateA -> footprint -> machine_state -> Prop),
    ctx04 F FB sv -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    dinv d -> dblk d -> arm_roomA d -> gz_roomSA d -> frm0 fc -> exit_kitA m ->
    (forall (w : option defh) (d4 : DS) (s2 : PStateA) (RNG2 : footprint) (m4 : mem) (c4 : vmc) (pv : Z) (hw : word)
            (P P' : list byte) (c2 c3 : vmc) (d2 : DS)
            (ra' u0 u1 y10 y11 y12 y13 x14 x15 b6 b7 u3 u4 u5 u6 : word) (FR2 : bvmap 5 word) (fc2 : bv 32),
       fpk (ac_L F) RNG RNG2 -> frm0 fc2 -> st04c F FB RNG2 d4 s2 m4 c4 sv hw ->
       presFA AI (arm_ctxA F FB) (winArmSA F FB) m m4 -> room04 d 21 d4 -> dblk d4 -> 0 <= pv < 2^64 ->
       wres04 w d4 c4 pv hw ->
       d4 = snd (u8D04 (snd (u8D04 d2))) ->
       0 <= u8_val c2 P < 256 -> fst (u8D04 d2) = u8_val c2 P ->
       0 <= u8_val c3 P' < 256 -> fst (u8D04 (snd (u8D04 d2))) = u8_val c3 P' ->
       implMDA RNG2 (KM w (fst (ch04 11 d2)) (fst (ch04 5 (snd (u8D04 d2)))) (d_t d4) d4) s2 Q
         (MS (mkR ra' (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 (wz (u8_val c3 P' mod 5)) (wz (ac_sp F)) (wz (ac_s1 F))
                  y10 y11 y12 y13 x14 x15 b6 b7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz pv)
                  (wz (u8_val c2 P mod 11 - 1)) s8 s9 s10 (wz SHB) u3 u4 u5 u6)
             FR2 (wz SA4_L) fc2 None m4 (seg_rom psegsAS))) ->
    implMDA RNG
      (bindD mWD04 (fun w => bindD (dsl_choice 11) (fun lv => bindD (dsl_choice 5) (fun stc =>
         bindD tget (fun t => KM w lv stc t)))) d) s Q
      (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz FB) s7 s8 s9 s10 (wz SHB)
             t3 t4 t5 t6)
          FR (wz SA4_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until Q. intros CTX FPA MI DF DK DI BLK ROOM GZR FRM XK KONT.
    destruct (STORE04 F FB RNG d s m lo mid sv CTX FPA MI DF DK) as (w0 & S0 & SB & MEMI & N0 & RH & ST1).
    assert (RM0 : room04 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
     
    apply implMDA_prefix04. unfold arm_regsSA.
    eapply (sa4_s0 _ RNG (ac_s1 F) (V_A F) w0 m FR fc); [exact S0| exact SB| exact MEMI| exact N0| exact RH|].
    intros m1 MU1 WM1 MI1 N1. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (ST1 m1 MU1 WM1 MI1 N1) as (S1 & PR01 & GS1).
    pose proof (XKKEEP04 (arm_ctxA F FB) (winArmSA F FB) m m1 XK PR01 GS1) as KIT1.
    eapply implMDA_bindD04.
    { eapply (WD04 F FB RNG d s m1 sv); [exact CTX| exact S1| exact RM0| exact BLK| exact KIT1| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wd_post04 in PO2.
    destruct PO2 as (FK2 & pv & hw2 & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & BLK2 & PVR & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    pose proof (presFA_trans04 _ _ _ _ _ PR01 PR2) as PR02.
     
    destruct (RD04 F FB RNG2 d2 s2 m2 c2 sv hw2 CTX S2 (room_program04 _ _ _ RM2))
      as (P & V2 & PB2 & MI2 & PRE2 & PLP2 & SZV2 & SZP2 & RV2 & RP2 & FV2 & FVS2 & FP2 & FPS2 & EB2 & BR2 & RMK2 & BLKK2
          & WRK2 & K2).
    eapply (implMDA_run_bind04 RNG2 (dsl_choice 11) (ch04 11)); [intros s0; apply ch04_run|].
    cbv beta.
    apply implMDA_prefix04. unfold arm_regsSA.
    eapply (sa4_s1 _ RNG2 (V_A F) c2 P m2 FR2 fc2);
      [exact V2| exact PB2| exact MI2| exact PRE2| exact PLP2| exact SZV2| exact SZP2| exact RV2| exact RP2| exact FV2
      | exact FVS2| exact FP2| exact FPS2|].
    intros m3 y10 y14 y15 V3 PB3 MI3 SZV3 SZP3 MU3 WM3. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (K2 m3 V3 PB3 MI3 SZV3 SZP3 MU3 WM3) as [S3 PR23].
    pose proof (presFA_trans04 _ _ _ _ _ PR02 PR23) as PR03.
     
    cbn [ch04 fst snd].
    set (d3 := snd (u8D04 d2)) in *. set (c3 := set_pc c2 (u8_pc c2)) in *.
    destruct (RD04 F FB RNG2 d3 s2 m3 c3 sv hw2 CTX S3 (room_program04 _ _ _ (RMK2 d 21 RM2)))
      as (P3 & V3' & PB3' & MI3' & PRE3 & PLP3 & SZV3' & SZP3' & RV3 & RP3 & FV3 & FVS3 & FP3 & FPS3 & EB3 & BR3 & RMK3
          & BLKK3 & WRK3 & K3).
    eapply (implMDA_run_bind04 RNG2 (dsl_choice 5) (ch04 5)); [intros s0; apply ch04_run|].
    cbv beta.
    apply implMDA_prefix04.
    eapply (sa4_s2 _ RNG2 (V_A F) c3 P3 m3 FR2 fc2);
      [exact V3'| exact PB3'| exact MI3'| exact PRE3| exact PLP3| exact SZV3'| exact SZP3'| exact RV3| exact RP3| exact FV3
      | exact FVS3| exact FP3| exact FPS3|].
    intros m4 z10 z11 z12 z13 V4 PB4 MI4 SZV4 SZP4 MU4 WM4. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (K3 m4 V4 PB4 MI4 SZV4 SZP4 MU4 WM4) as [S4 PR34].
    pose proof (presFA_trans04 _ _ _ _ _ PR03 PR34) as PR04.
     
    cbn [ch04 fst snd].
    eapply (implMDA_run_bind04 RNG2 tget (fun d0 : DS => (d_t d0, d0))); [intros s0; reflexivity|].
    cbn [fst snd].
    first [ eapply (KONT w (snd (u8D04 d3)) s2 RNG2 m4 (set_pc c3 (u8_pc c3)) pv hw2 P P3 c2 c3 d2);
            [exact FK2| exact FRM2| exact S4| exact PR04| exact (RMK3 d 21 (RMK2 d 21 RM2))| exact (BLKK3 (BLKK2 BLK2))
            | exact PVR| exact (WRK3 w pv (WRK2 w pv WRES))| reflexivity| exact BR2| exact EB2| exact BR3| exact EB3]
          | idtac "HEADKONT"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

   
   
  Hypothesis SCOPE04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word),
    ctx04 F FB sv -> st04c F FB RNG d s m c sv hw ->
    exists (b52 b54 : bv 8) (j416 j432 : word),
      0 <= FB /\ FB + 864 <= 2 ^ 47 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 108 <= 2 ^ 47
      /\ (shadow_of FB + 108 <= FB \/ FB + 864 <= shadow_of FB) /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m (shadow_of FB + 52) [C1 b52] /\ rw_cells psegsAS m (shadow_of FB + 54) [C1 b54]
      /\ rw_cells psegsAS m (FB + 416) [C4 j416] /\ rw_cells psegsAS m (FB + 432) [C4 j432]
      /\ rng RNG (shadow_of FB + 52) 1 /\ rng RNG (shadow_of FB + 54) 1 /\ rng RNG (FB + 416) 4 /\ rng RNG (FB + 432) 4
      /\ forall m1 : mem,
           munch [(shadow_of FB + 52, shadow_of FB + 53); (FB + 416, FB + 420); (shadow_of FB + 54, shadow_of FB + 55);
                  (FB + 432, FB + 436)] m m1 ->
           wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (shadow_of FB + 52) [C1 (Z_to_bv 8 4)] ->
           rw_cells psegsAS m1 (shadow_of FB + 54) [C1 (Z_to_bv 8 4)] ->
           rw_cells psegsAS m1 (FB + 416) [C4 (wz 0)] -> rw_cells psegsAS m1 (FB + 432) [C4 (wz 0)] ->
           IN04 F FB RNG d s m1 c sv hw (wz 0) (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

   
  Hypothesis SO04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word),
    ctx04 F FB sv -> IN04 F FB RNG d s m c sv hw p q ->
    exists so : Z, 0 <= so < 2 ^ 64 /\ mem_inv psegsAS m /\ rw_cells psegsAS m SA4_SCOUT [C8 (wz so)]
      /\ rng RNG SA4_SCOUT 8 /\ (so = 0 <-> zt_out_ok (d_t d) = false).

   
  Definition Q04 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word)
      (r : Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG' /\ arm_postSA librep hp AI F FB 4%N d m sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms'.

  

  Lemma mid04 : forall (M KS KG : MDA Z) (F : actxA) (FB : Z) (RNG RNG2 : footprint) (d d4 : DS) (s2 : PStateA) (m m4 : mem)
      (c4 : vmc) (sv : list word) (pv : Z) (hw lvw stw : word)
      (ra' u0 u1 y10 y11 y12 y13 x14 x15 b6 b7 s8 s9 s10 u3 u4 u5 u6 : word) (FR2 : bvmap 5 word) (fc2 : bv 32),
    ctx04 F FB sv -> fpk (ac_L F) RNG RNG2 -> frm0 fc2 -> st04c F FB RNG2 d4 s2 m4 c4 sv hw ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m m4 -> room04 d 21 d4 -> 0 <= pv < 2^64 ->
    (forall s0, KS d4 s0 = mret (DSL_SKIP, d4) s0) ->
    (pv = 0 -> M = KS) ->
    (pv <> 0 -> M = if negb (zt_out_ok (d_t d4)) then KS else KG) ->
    (forall (so : Z) (m5 : mem),
       IN04 F FB RNG2 d4 s2 m5 c4 sv hw (wz 0) (wz 0) -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m m5 ->
       pv <> 0 -> 0 < so < 2^64 -> zt_out_ok (d_t d4) = true -> rw_cells psegsAS m5 SA4_SCOUT [C8 (wz so)] ->
       implMDA RNG2 (KG d4) s2 (Q04 F FB RNG d m sv)
         (MS (mkR ra' (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) u0 (wz (SA4_SCOUT + 124)) stw (wz (ac_sp F)) (wz (ac_s1 F))
                  (wz 4) (wz so) y12 y13 x14 x15 b6 b7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz pv) lvw
                  (wz (FB + 432)) s9 (wz (FB + 416)) (wz SHB) u3 u4 u5 u6)
             FR2 (wz SA4_HS) fc2 None m5 (seg_rom psegsAS))) ->
    implMDA RNG2 (M d4) s2 (Q04 F FB RNG d m sv)
      (MS (mkR ra' (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 stw (wz (ac_sp F)) (wz (ac_s1 F))
               y10 y11 y12 y13 x14 x15 b6 b7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz pv) lvw
               s8 s9 s10 (wz SHB) u3 u4 u5 u6)
          FR2 (wz SA4_L) fc2 None m4 (seg_rom psegsAS)).
  Proof.
    intros until fc2. intros CTX FK2 FRM2 S4 PR04 RM4 PVR KSR MN MSM KGO.
    destruct (SCOPE04 F FB RNG2 d4 s2 m4 c4 sv hw CTX S4)
      as (b52 & b54 & j416 & j432 & F0 & F1 & F8 & H0 & H1 & SEP & MI4 & C52 & C54 & C416 & C432 & R52 & R54 & R416 & R432
          & KS5).
    apply implMDA_prefix04.
    eapply (sa4_s3 _ RNG2 FB (shadow_of FB) pv b52 b54 j416 j432 m4 FR2 fc2);
      [exact F0| exact F1| exact F8| exact H0| exact H1| exact SEP| exact PVR| exact MI4| exact C52| exact C54| exact C416
      | exact C432| exact R52| exact R54| exact R416| exact R432| |].
    -  
      intros m5 MU5 WM5 MI5 D52 D54 D416 D432 PV0.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct (KS5 m5 MU5 WM5 MI5 D52 D54 D416 D432) as [IN5 PR45].
      rewrite (MN PV0).
      apply (implMDA_run04 RNG2 KS (fun d0 : DS => (DSL_SKIP, d0)) d4 s2); [exact KSR|].
      unfold Q04. cbv beta.
      first [ eapply (exit_p04 F FB RNG RNG2 d d4 s2 m m m5 c4 sv hw (wz 0) (wz 0) (wz (ac_gp F)) (wz RATP_A) DSL_SKIP 21);
              [exact CTX| exact FK2| exact IN5| exact FRM2| unfold DSL_SKIP; lia| exact (presFA_trans04 _ _ _ _ _ PR04 PR45)
              | exact RM4| lia]
            | idtac "MIDNULL"; match goal with |- ?G => idtac G end; fail 1 ].
    -  
      intros m5 MU5 WM5 MI5 D52 D54 D416 D432 PNZ.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct (KS5 m5 MU5 WM5 MI5 D52 D54 D416 D432) as [IN5 PR45].
      pose proof (presFA_trans04 _ _ _ _ _ PR04 PR45) as PR05.
      rewrite (MSM PNZ).
      destruct (SO04 F FB RNG2 d4 s2 m5 c4 sv hw (wz 0) (wz 0) CTX IN5) as (so & SOR & MI5' & CSO & RSO & SOZ).
      apply implMDA_prefix04.
      eapply (sa4_s4 _ RNG2 so m5 FR2 fc2); [exact MI5'| exact SOR| exact CSO| exact RSO| |].
      +  
        intros SZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        rewrite (proj1 SOZ SZ). cbn [negb]. cbv beta iota.
        apply (implMDA_run04 RNG2 KS (fun d0 : DS => (DSL_SKIP, d0)) d4 s2); [exact KSR|].
        unfold Q04. cbv beta.
        first [ eapply (exit_p04 F FB RNG RNG2 d d4 s2 m m m5 c4 sv hw (wz 0) (wz 0) (wz (ac_gp F)) (wz RATP_A) DSL_SKIP 21);
                [exact CTX| exact FK2| exact IN5| exact FRM2| unfold DSL_SKIP; lia| exact PR05| exact RM4| lia]
              | idtac "MIDSO0"; match goal with |- ?G => idtac G end; fail 1 ].
      +  
        intros SNZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        assert (OK : zt_out_ok (d_t d4) = true).
        { destruct (zt_out_ok (d_t d4)) eqn:E; [reflexivity|]. exfalso. apply SNZ. apply (proj2 SOZ). reflexivity. }
        rewrite OK. cbn [negb]. cbv beta iota.
        first [ eapply (KGO so m5); [exact IN5| exact PR05| exact PNZ| lia| exact OK| exact CSO]
              | idtac "MIDGO"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

   
   
  Definition hsd04 (slot : N) (z : zstrm) (ds : deflate_state) (n : Z) (d : DS) : DS :=
    sd_h d (set_nthN slot (d_h d)
              {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := n |}).
   
  Definition hsc04 (slot : N) (pv n : Z) (c : vmc) : vmc :=
    set_h c (set_nth (Z.to_nat (Z.of_N slot)) (mv_h c) (3, pv, n)).
   
  Definition held04 (d : DS) (slot : N) (z : zstrm) (ds : deflate_state) (n : Z) : Prop :=
    (slot < 16)%N
    /\ nthN slot (d_h d) h_empty
       = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := n |}.

  

  Hypothesis HS04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z),
    ctx04 F FB sv -> IN04 F FB RNG d s m c sv hw p q -> src04 d c slot hnv z ds pv hw ->
    0 <= ac_s1 F /\ ac_s1 F + 224 <= 2 ^ 47 /\ mem_inv psegsAS m
    /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 (wz hnv)] /\ rng RNG (ac_s1 F + 112) 8
    /\ 0 <= Z.lor hnv 256 < 2 ^ 64
    /\ VAT psegsAS m (V_A F) c /\ vmc_wf c /\ V_A F mod 8 = 0 /\ amem_rng (V_A F) VSIZE /\ shz0 psegsAS m (V_A F) VSIZE
    /\ rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
    /\ hset_findA (mv_h c) 0 16 pv = Some (Z.of_N slot)
    /\ (exists n0 : Z, nth_error (mv_h c) (Z.to_nat (Z.of_N slot)) = Some (3, pv, n0))
    /\ held04 (hsd04 slot z ds (Z.lor hnv 256) d) slot z ds (Z.lor hnv 256)
    /\ nthN slot (pws (hsc04 slot pv (Z.lor hnv 256) c)) 0 = pv
    /\ (forall (d0 : DS) (k : Z), room04 d0 k d -> room04 d0 k (hsd04 slot z ds (Z.lor hnv 256) d))
    /\ (dblk d -> dblk (hsd04 slot z ds (Z.lor hnv 256) d))
    /\ forall m1 : mem,
         munch [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)] m m1 -> wmono psegsAS m m1 ->
         mem_inv psegsAS m1 ->
         VAT psegsAS m1 (V_A F) (hsc04 slot pv (Z.lor hnv 256) c) ->
         IN04 F FB RNG (hsd04 slot z ds (Z.lor hnv 256) d) s m1 (hsc04 slot pv (Z.lor hnv 256) c) sv hw p q
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1
         /\ (forall so : Z, rw_cells psegsAS m SA4_SCOUT [C8 (wz so)] -> rw_cells psegsAS m1 SA4_SCOUT [C8 (wz so)]).

  

  Lemma hset04 : forall (HST : MDA unit) (KH : MDA Z) (F : actxA) (FB : Z) (RNG RNG2 : footprint) (d d4 : DS) (s2 : PStateA)
      (m m5 : mem) (c4 : vmc) (sv : list word) (pv so : Z) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state)
      (Q : Z * DS -> PStateA -> footprint -> machine_state -> Prop)
      (ra' u0 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x25 x26 u3 u4 u5 u6 : word) (FR2 : bvmap 5 word)
      (fc2 : bv 32),
    ctx04 F FB sv -> IN04 F FB RNG2 d4 s2 m5 c4 sv hw (wz 0) (wz 0) -> src04 d4 c4 slot hnv z ds pv hw ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m m5 -> room04 d 21 d4 -> dblk d4 ->
    rw_cells psegsAS m5 SA4_SCOUT [C8 (wz so)] ->
    (forall s0, HST d4 s0 = mret (tt, hsd04 slot z ds (Z.lor hnv 256) d4) s0) ->
    (forall (m6 : mem) (y10 y13 y16 y17 : word),
       IN04 F FB RNG2 (hsd04 slot z ds (Z.lor hnv 256) d4) s2 m6 (hsc04 slot pv (Z.lor hnv 256) c4) sv hw (wz 0) (wz 0) ->
       presFA AI (arm_ctxA F FB) (winArmSA F FB) m m6 ->
       held04 (hsd04 slot z ds (Z.lor hnv 256) d4) slot z ds (Z.lor hnv 256) ->
       nthN slot (pws (hsc04 slot pv (Z.lor hnv 256) c4)) 0 = pv ->
       room04 d 21 (hsd04 slot z ds (Z.lor hnv 256) d4) -> dblk (hsd04 slot z ds (Z.lor hnv 256) d4) ->
       rw_cells psegsAS m6 SA4_SCOUT [C8 (wz so)] ->
       implMDA RNG2 (KH (hsd04 slot z ds (Z.lor hnv 256) d4)) s2 Q
         (MS (mkR ra' (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) u0 x6 x7 (wz (ac_sp F)) (wz (ac_s1 F))
                  y10 x11 (wz (Z.lor hnv 256)) y13 (wz 3) (wz 384) y16 y17 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) x21
                  (wz pv) x23 x24 x25 x26 (wz SHB) u3 u4 u5 u6)
             FR2 (wz SA4_NF) fc2 None m6 (seg_rom psegsAS))) ->
    implMDA RNG2 (bindD HST (fun _ : unit => KH) d4) s2 Q
      (MS (mkR ra' (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) u0 x6 x7 (wz (ac_sp F)) (wz (ac_s1 F))
               x10 x11 x12 x13 x14 x15 x16 x17 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) x21
               (wz pv) x23 x24 x25 x26 (wz SHB) u3 u4 u5 u6)
          FR2 (wz SA4_HS) fc2 None m5 (seg_rom psegsAS)).
  Proof.
    intros until fc2. intros CTX IN5 SRC PR05 RM4 BLK4 CSO HRUN KONT.
    destruct (HS04 F FB RNG2 d4 s2 m5 c4 sv hw (wz 0) (wz 0) slot hnv z ds pv CTX IN5 SRC)
      as (S0 & SB & MI5 & HNC & RH & NVR & V5 & WF5 & AL & RV & SZV & FV & FVS & FIND & (n0 & NTH) & HELD & PWS & RMK
          & BLKK & KC).
    pose proof SRC as (PVP & _ & SLT & HNR & _).
    eapply (implMDA_run_bind04 RNG2 HST (fun d0 : DS => (tt, hsd04 slot z ds (Z.lor hnv 256) d0)) (fun _ : unit => KH) d4);
      [exact HRUN|].
    cbn [fst snd]. cbv beta.
    apply implMDA_prefix04.
     
    eapply (sa4_s5 _ RNG2 (ac_s1 F) hnv m5 FR2 fc2); [exact S0| exact SB| exact MI5| exact HNR| exact HNC| exact RH|].
     
    first [ eapply (sa4_loop 16 _ RNG2 (V_A F) 0 pv (Z.lor hnv 256) c4 m5 FR2 fc2);
            [exact V5| exact WF5| exact AL| exact RV| exact SZV| exact FV| exact FVS| lia| reflexivity| lia| lia| |]
          | idtac "HSETLOOP"; fail 1 ].
    - intros HN. rewrite FIND in HN. discriminate.
    - intros slot' y10 y17 HS. rewrite FIND in HS. injection HS as <-.
      first [ eapply (sa4_found _ RNG2 (V_A F) (Z.of_N slot) pv n0 (Z.lor hnv 256) c4 m5 FR2 fc2);
              [exact V5| exact WF5| exact AL| exact RV| exact SZV| exact MI5| exact FV| exact FVS| lia| exact NTH| exact NVR|]
            | idtac "HSETFOUND"; fail 1 ].
      intros m6 z10 z13 MU6 WM6 MI6 V6.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct (KC m6 MU6 WM6 MI6 V6) as (IN6 & PR56 & CSOK).
      first [ eapply (KONT m6);
              [exact IN6| exact (presFA_trans04 _ _ _ _ _ PR05 PR56)| exact HELD| exact PWS| exact (RMK d 21 RM4)
              | exact (BLKK BLK4)| exact (CSOK so CSO)]
            | idtac "HSETKONT"; fail 1 ].
  Qed.

   
   
  Definition CAPN04 : N :=
    if (DSL_BUF_MAX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz <? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_OUT)%N
    then DSL_BUF_MAX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_OUT.
  Definition bndv04 (u : Z) : N := (Z.to_N u mod (CAPN04 + 1))%N.

  

  Variable OPA04 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> word -> N -> Z -> Z
                   -> word -> word -> word -> word -> Prop.
  

  Variable OPB04 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> word -> N -> Z -> Z -> N -> list Z
                   -> word -> word -> word -> word -> Prop.

  

  Hypothesis CUR04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (z : zstrm) (ds : deflate_state) (n pv so : Z),
    ctx04 F FB sv -> dinv d -> IN04 F FB RNG d s m c sv hw (wz 0) (wz 0) -> held04 d slot z ds n -> nthN slot (pws c) 0 = pv ->
    0 < pv < 2 ^ 64 -> 0 < so < 2 ^ 64 -> rw_cells psegsAS m SA4_SCOUT [C8 (wz so)] ->
    exists (w0 w8 w24 w40 w48 w56 w64 w72 w80 : word),
      zsblk4 (ac_s1 F) pv /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m pv [C8 w0; C4 w8] /\ rw_cells psegsAS m (pv + 24) [C8 w24]
      /\ rw_cells psegsAS m (ac_s1 F + 40) [C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80]
      /\ u8ro psegsAS m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0]
      /\ u8ro psegsAS m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0]
      /\ u8ro psegsAS m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0]
      /\ rng RNG pv 40 /\ rng RNG (Z.shiftr pv 3 + SHB) 14 /\ rng RNG (ac_s1 F + 40) 48
      /\ forall (m1 : mem) (t1w t2w : word),
           munch [(pv, pv + 12); (pv + 24, pv + 32); (ac_s1 F + 40, ac_s1 F + 88)] m m1 -> wmono psegsAS m m1 ->
           mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegsAS m1 (pv + 24) [C8 (wz so)] ->
           rw_cells psegsAS m1 (ac_s1 F + 40)
             [C8 t1w; C8 w48; C8 t2w; C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (pv + 24)); C8 w80] ->
           OPA04 F FB RNG d s m1 sv hw slot pv so t1w w48 t2w w80
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

   
  Definition u16_post04 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (m : mem) (sv : list word) (hw : word)
      (slot : N) (pv so : Z) (w40 w48 w56 w80 rcw s6 s7 s8 s9 s10 s11 : word) (k : Z)
      (u : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem),
         ret04 F FB rcw SA4_RET_U16 (wz u) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ 0 <= u < 2 ^ 16
         /\ OPA04 F FB RNG' d' s' m' sv hw slot pv so w40 w48 w56 w80
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room04 d0 k d' /\ dblk d' /\ d_h d' = d_h d /\ d_t d' = d_t d.
  Hypothesis U16_04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (w40 w48 w56 w80 rcw : word) (k : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPA04 F FB RNG d s m sv hw slot pv so w40 w48 w56 w80 -> room04 d0 k d -> dblk d -> frm0 fc ->
    implMDA RNG (dsl_u16 d) s
      (fun r s' RNG' ms' => u16_post04 F FB RNG d0 d m sv hw slot pv so w40 w48 w56 w80 rcw s6 s7 s8 s9 s10 s11 k
                              (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA4_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).

   
  Hypothesis BND04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (w40 w48 w56 w80 : word),
    ctx04 F FB sv -> dinv d -> OPA04 F FB RNG d s m sv hw slot pv so w40 w48 w56 w80 ->
    exists j32 : word,
      zsblk4 (ac_s1 F) pv /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m (pv + 32) [C4 j32]
      /\ rw_cells psegsAS m (ac_s1 F + 40)
           [C8 w40; C8 w48; C8 w56; C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (pv + 24)); C8 w80]
      /\ u8ro psegsAS m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]
      /\ rng RNG pv 40 /\ rng RNG (Z.shiftr pv 3 + SHB) 14 /\ rng RNG (ac_s1 F + 40) 48
      /\ forall (m1 : mem) (ocv : Z) (oc : N),
           ocv = Z.of_N oc -> (oc <= CAPN04)%N ->
           munch [(ac_s1 F + 40, ac_s1 F + 88); (pv + 32, pv + 36)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (pv + 32) [C4 (wz ocv)] ->
           rw_cells psegsAS m1 (ac_s1 F + 40)
             [C8 w40; C8 (wz ocv); C8 w56; C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (pv + 24)); C8 (wz (pv + 32))] ->
           OPB04 F FB RNG d s m1 sv hw slot pv so oc [] w40 w56 (wz 0) (wz 0)
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

  

  Definition dpar_post04 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (w40 w56 rcw s7 s8 s9 s10 s11 : word) (k hn : Z)
      (ds' : deflate_state) zr (ms' : machine_state) : Prop :=
    exists (fc' : bv 32) (m' : mem),
      ret04 F FB rcw SA4_RET_PAR (wz (zr_rc zr)) (wz pv) s7 s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ - 2 ^ 31 <= zr_rc zr < 2 ^ 31
      /\ OPB04 F FB RNG (hsd04 slot (zr_strm zr) ds' hn d) s m' sv hw slot pv so oc (zr_output zr) w40 w56 (wz 0) (wz 0)
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ room04 d0 k (hsd04 slot (zr_strm zr) ds' hn d) /\ dblk (hsd04 slot (zr_strm zr) ds' hn d)
      /\ held04 (hsd04 slot (zr_strm zr) ds' hn d) slot (zr_strm zr) ds' hn.
  Hypothesis DPAR04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (w40 w56 rcw : word) (k hnv lvl stg : Z) (z : zstrm)
      (ds ds' : deflate_state) zr
      (t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc [] w40 w56 (wz 0) (wz 0) -> room04 d0 k d -> dblk d ->
    held04 d slot z ds (Z.lor hnv 256) -> (oc <= CAPN04)%N -> -1 <= lvl <= 9 -> 0 <= stg <= 4 -> frm0 fc ->
    DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] (Z.of_N oc) z) lvl stg
      = (ds', zr) ->
    evtF psegsAS RNG
      (dpar_post04 F FB RNG d0 d s m sv hw slot pv so oc w40 w56 rcw (wz lvl) s8 s9 s10 (wz stg) k (Z.lor hnv 256) ds' zr)
      (MS (arm_regsSA F FB rcw (wz SA4_RET_PAR) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz lvl) (wz stg) a3 a4 a5 a6 a7
             (wz pv) (wz lvl) s8 s9 s10 (wz stg) t3 t4 t5 t6)
          FR (wz AddrAS.f_deflateParams) fc None m (seg_rom psegsAS)).

  

  Hypothesis DPEND04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w40 w56 rcw : word) (k hn rcp pend bits : Z)
      (z : zstrm) (ds : deflate_state)
      (t0 t1 t2 a3 a4 a5 a6 a7 s7 s9 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc outl w40 w56 (wz 0) (wz 0) -> room04 d0 k d ->
    held04 d slot z ds hn -> DeflateApi2.deflatePending14_m ds = (rcp, pend, bits) -> frm0 fc ->
    evtF psegsAS RNG
      (fun ms' => exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret04 F FB rcw SA4_RET_PEND a0 (wz pv) s7 (wz (FB + 432)) s9 (wz (FB + 416)) s11 fc' m' ms'
         /\ frm0 fc' /\ 0 <= pend < 2 ^ 32 /\ - 2 ^ 31 <= bits < 2 ^ 31
         /\ OPB04 F FB RNG d s m' sv hw slot pv so oc outl w40 w56 (wz pend) (wz bits)
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ 0 <= FB /\ FB + 864 <= 2 ^ 47 /\ FB mod 8 = 0 /\ mem_inv psegsAS m'
         /\ rw_cells psegsAS m' (FB + 416) [C4 (wz pend)] /\ rw_cells psegsAS m' (FB + 432) [C4 (wz bits)]
         /\ rng RNG (FB + 416) 4 /\ rng RNG (FB + 432) 4)
      (MS (arm_regsSA F FB rcw (wz SA4_RET_PEND) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 416))
             (wz (FB + 432)) a3 a4 a5 a6 a7 (wz pv) s7 (wz (FB + 432)) s9 (wz (FB + 416)) s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_deflatePending) fc None m (seg_rom psegsAS)).

  

  Definition nt_post04 (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (m : mem) (sv : list word) (hw : word)
      (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w40 w56 p q rcw s7 s8 s9 s10 s11 : word) (RET k : Z)
      (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret04 F FB rcw RET a0 (wz pv) s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc'
         /\ OPB04 F FB RNG' d' s' m' sv hw slot pv so oc outl w40 w56 p q
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room04 d0 (k + 1) d' /\ d_h d' = d_h d.

  

  Hypothesis NOTE04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w40 w56 rcw : word) (k lvl stg rcv pend bits : Z)
      (t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc outl w40 w56 (wz pend) (wz bits) -> room04 d0 k d ->
    0 <= k <= 61 -> -1 <= lvl <= 9 -> 0 <= stg <= 4 -> - 2 ^ 31 <= rcv < 2 ^ 31 -> 0 <= pend < 2 ^ 32 ->
    - 2 ^ 31 <= bits < 2 ^ 31 -> frm0 fc ->
    implMDA RNG (znote psa_so set_so_psa (SU_A04_H.dparams_line4U lvl stg rcv pend bits) d) s
      (fun r s' RNG' ms' => nt_post04 F FB RNG d0 d m sv hw slot pv so oc outl w40 w56 (wz pend) (wz bits) rcw s7 s8 s9
                              s10 s11 SA4_RET_NOTE k (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA4_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA4_FMT) (wz lvl)
             (wz stg) (wz rcv) (sx32 (wz pend)) (wz bits) a7 (wz pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

  

  Hypothesis RCELL04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w56 p q : word),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc outl (wz (SA4_SCOUT + 124)) w56 p q ->
    exists sor : Z,
      zsblk4 (ac_s1 F) pv /\ 0 <= sor < 2 ^ 64 /\ mem_inv psegsAS m
      /\ 0 <= Z.of_N oc - zlength outl <= Z.of_N oc
      /\ (zlength outl <= 0 -> outl = []) /\ (outl = [] -> zlength outl <= 0)
      /\ rw_cells psegsAS m (pv + 32) [C4 (wz (Z.of_N oc - zlength outl))]
      /\ rw_cells psegsAS m (ac_s1 F + 40)
           [C8 (wz (SA4_SCOUT + 124)); C8 (wz (Z.of_N oc)); C8 w56; C8 (wz (Z.shiftr (pv + 24) 3 + SHB));
            C8 (wz (pv + 24)); C8 (wz (pv + 32))]
      /\ rw_cells psegsAS m SA4_SCOUT [C8 (wz sor)]
      /\ u8ro psegsAS m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]
      /\ rng RNG pv 40 /\ rng RNG (Z.shiftr pv 3 + SHB) 14 /\ rng RNG (ac_s1 F + 40) 48 /\ rng RNG SA4_SCOUT 8.

  

  Hypothesis REP04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (o : Z) (os : list Z) (w40 w56 p q rcw : word) (k rcv sor : Z)
      (t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc (o :: os) w40 w56 p q -> room04 d0 k d -> 0 <= k <= 61 ->
    - 2 ^ 31 <= rcv < 2 ^ 31 -> zlength (o :: os) <= Z.of_N oc -> rw_cells psegsAS m SA4_SCOUT [C8 (wz sor)] ->
    frm0 fc ->
    implMDA RNG (zreport psa_so set_so_psa (DslBytes.s "  out"%string) rcv (o :: os) d) s
      (fun r s' RNG' ms' => nt_post04 F FB RNG d0 d m sv hw slot pv so oc (o :: os) w40 w56 p q rcw s7 s8 s9 s10 s11
                              SA4_MSG k (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA4_MSG) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA4_RFMT) (wz rcv)
             (wz sor) (wz (zlength (o :: os))) a5 a6 a7 (wz pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_report) fc None m (seg_rom psegsAS)).

   
  Hypothesis NMSG04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w40 w56 p q rcw : word) (k hn : Z) (z : zstrm)
      (ds : deflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc outl w40 w56 p q -> room04 d0 k d -> 0 <= k <= 61 ->
    held04 d slot z ds hn -> frm0 fc ->
    implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg psa_so set_so_psa z d) s
      (fun r s' RNG' ms' => nt_post04 F FB RNG d0 d m sv hw slot pv so oc outl w40 w56 p q rcw s7 s8 s9 s10 s11
                              SA4_RET_MSG k (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA4_RET_MSG) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz pv) a2 a3 a4 a5 a6 a7
             (wz pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_note_msg) fc None m (seg_rom psegsAS)).

  

  Hypothesis FIN04 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w40 w56 p q : word),
    ctx04 F FB sv -> dinv d -> OPB04 F FB RNG d s m sv hw slot pv so oc outl w40 w56 p q ->
    exists j24 j32 : word,
      zsblk4 (ac_s1 F) pv /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m (pv + 24) [C8 j24] /\ rw_cells psegsAS m (pv + 32) [C4 j32]
      /\ rw_cells psegsAS m (ac_s1 F + 40)
           [C8 w40; C8 (wz (Z.of_N oc)); C8 w56; C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (pv + 24));
            C8 (wz (pv + 32))]
      /\ u8ro psegsAS m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0]
      /\ u8ro psegsAS m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]
      /\ rng RNG pv 40 /\ rng RNG (Z.shiftr pv 3 + SHB) 14 /\ rng RNG (ac_s1 F + 40) 48
      /\ forall m1 : mem,
           munch [(pv + 24, pv + 32); (pv + 32, pv + 36)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (pv + 24) [C8 (wz 0)] -> rw_cells psegsAS m1 (pv + 32) [C4 (wz 0)] ->
           exists c : vmc, IN04 F FB RNG d s m1 c sv hw p q /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

   
  Hypothesis Z04S : zstepS 4%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_params_r2 dmA dfA psa_so set_so_psa.

   
  Lemma lvl11_04 : forall b, 0 <= b < 256 -> -1 + Z.of_N (Z.to_N b mod 11) = b mod 11 - 1.
  Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 11) with 11. lia. Qed.
  Lemma strat5_04 : forall b, 0 <= b < 256 -> Z.of_N (Z.to_N b mod 5) = b mod 5.
  Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

   
  Lemma bnd_bind04 : forall {B} RNG (d : DS) s (KB : N -> MDA B)
      (Q1 : Z * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (dsl_u16 d) s Q1 ms ->
    (forall u d' s' RNG' ms', Q1 (u, d') s' RNG' ms' -> implMDA RNG' (KB (bndv04 u) d') s' Q ms') ->
    implMDA RNG (bindD (dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_OUT) KB d) s Q ms.
  Proof.
    intros B RNG d s KB Q1 Q ms H K.
    eapply (implMDA_bindD04 RNG _ KB d s
              (fun p s' RNG' ms' => exists u : Z, fst p = bndv04 u /\ Q1 (u, snd p) s' RNG' ms')).
    - unfold dsl_bounded.
      eapply implMDA_bindD04; [exact H|].
      intros a d' s' RNG' ms' HQ. cbv beta zeta.
      first [ eapply (implMDA_run04 RNG' _ (fun d0 : DS => (bndv04 a, d0))); [intros s0; reflexivity|]
            | idtac "BNDRUN"; match goal with |- ?G => idtac G end; fail 1 ].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta. exists a. split; [reflexivity| exact HQ].
    - intros oc d' s' RNG' ms' (u & E & HQ). cbn [fst snd] in E, HQ. subst oc. exact (K u d' s' RNG' ms' HQ).
  Qed.

  

  Lemma msg04 : forall (RK : MDA Z) (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem)
      (sv : list word) (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w40 w56 p q : word) (k rcv hn : Z)
      (z : zstrm) (ds : deflate_state)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x26 x27 x28 x29 x30 x31 : word) (FRx : bvmap 5 word)
      (fcx : bv 32),
    ctx04 F FB sv -> fpk (ac_L F) RNG RNGx -> OPB04 F FB RNGx dx sx mx sv hw slot pv so oc outl w40 w56 p q -> frm0 fcx ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room04 d k dx -> 0 <= k <= 61 -> held04 dx slot z ds hn ->
    - 2 ^ 31 <= rcv < 2 ^ 31 ->
    (forall (d0 : DS) s0, RK d0 s0 = mret ((if rcv =? 0 then 0 else 1), d0) s0) ->
    implMDA RNGx
      (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg psa_so set_so_psa z)
             (fun _ : unit => RK) dx) sx (Q04 F FB RNG d m sv)
      (MS (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz (ac_sp F)) (wz (ac_s1 F))
               x10 x11 x12 x13 x14 x15 x16 x17 (wz FB) (wz (shadow_of FB)) (wz (V_A F))
               (wz (Z.shiftr (pv + 32) 3 + SHB)) (wz pv) (wz (pv + 32)) x24 (wz rcv) x26 x27 x28 x29 x30 x31)
          FRx (wz SA4_MSG) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros CTX FK OB FRM PR RM K HELD RCR RKR.
    apply implMDA_prefix04.
    eapply (sa4_s11 _ RNGx mx FRx fcx).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD04.
    { first [ eapply (NMSG04 F FB RNGx d dx sx mx sv hw slot pv so oc outl w40 w56 p q _ k hn z ds);
              [exact CTX| exact OB| exact RM| exact K| exact HELD| exact FRM]
            | idtac "MSGCALL"; match goal with |- ?G => idtac G end; fail 1 ]. }
    cbv beta. intros [] d1 s1 RNG1 ms1 PO1. cbn [fst snd] in PO1. unfold nt_post04 in PO1.
    destruct PO1 as (FK1 & y0 & fc1 & m1 & RT1 & FRM1 & OB1 & PR1 & RM1 & _).
    destruct RT1 as (ra1 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR1 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK FK1) as FK01.
    pose proof (presFA_trans04 _ _ _ _ _ PR PR1) as PR01.
    destruct (FIN04 F FB RNG1 d1 s1 m1 sv hw slot pv so oc outl w40 w56 p q CTX (proj2 (proj2 (proj2 RM1))) OB1)
      as (j24 & j32 & ZB & MI1 & C24 & C32 & C40 & SH24 & SH32 & R0 & RS0 & R40 & KF).
    apply (implMDA_run04 RNG1 RK (fun d0 : DS => ((if rcv =? 0 then 0 else 1), d0)) d1 s1); [intros s0; apply RKR|].
    unfold Q04. cbv beta. unfold arm_regsSA.
    first [ eapply (sa4_s12 _ RNG1 (ac_s1 F) pv rcv j24 j32 _ _ _ _ m1 FR1 fc1);
            [exact ZB| exact RCR| exact MI1| exact C24| exact C32| exact C40| exact SH24| exact SH32| exact R0| exact RS0
            | exact R40|]
          | idtac "MSGS12"; match goal with |- ?G => idtac G end; fail 1 ].
    intros m2 y10 MU2 WM2 MI2 E24 E32.
    destruct (KF m2 MU2 WM2 MI2 E24 E32) as (c2 & IN2 & PR12).
    first [ eapply (exit_p04 F FB RNG RNG1 d d1 s1 m m m2 c2 sv hw p q (wz (ac_gp F)) (wz RATP_A)
                      (if rcv =? 0 then 0 else 1) (k + 1));
            [exact CTX| exact FK01| exact IN2| exact FRM1| destruct (rcv =? 0); lia
            | exact (presFA_trans04 _ _ _ _ _ PR01 PR12)| exact RM1| lia]
          | idtac "MSGEXIT"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

  

  Theorem SA_A04_core :
    forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA)
           (lo mid : list byte) (sv : list word)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
        (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
      fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m ->
      length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
      dinv d -> dblk d -> arm_roomA d -> d_nbits d = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> frm0 fc ->
      gz_roomSA d ->
      exit_kitA m ->
      implMDA RNG
        (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                     zser_def zser_inf zser_gz zser_fd) 4%N d) s
        (fun r s' RNG' ms' => fpk (ac_L F) RNG RNG' /\ arm_postSA librep hp AI F FB 4%N d m sv gp tp r s' RNG' ms')
        (MS (arm_regsSA F FB (wz 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
            FR (wz (SA_ARM_ENTRY 4)) fc None m (seg_rom psegsAS)).
  Proof.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI BLK ROOM NB0 RSV -> -> FRM GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 4%N d) with (zstepS 4%N d).
    rewrite Z04S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_params_r2.
    rewrite <- sa4_entry_arm.
    assert (CTX : ctx04 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
     
    first [ eapply (head04 _ F FB RNG d s lo mid sv);
            [exact CTX| exact FPA| exact MI| exact DF| exact DK| exact DI| exact BLK| exact ROOM| exact GZR| exact FRM
            | exact XK|]
          | idtac "THHEAD"; match goal with |- ?G => idtac G end; fail 1 ].
    intros w d4 s2 RNG2 m4 c4 pv hw P P' c2 c3 d2 ra' u0 u1 y10 y11 y12 y13 x14 x15 b6 b7 u3 u4 u5 u6 FR2 fc2
           FK2 FRM2 S4 PR04 RM4 BLK4 PVR WRES ED4 BR2 EB2 BR3 EB3.
    assert (ELV : -1 + Z.of_N (fst (ch04 11 d2)) = u8_val c2 P mod 11 - 1).
    { change (fst (ch04 11 d2)) with (Z.to_N (fst (u8D04 d2)) mod 11)%N. rewrite EB2. apply lvl11_04. exact BR2. }
    assert (EST : Z.of_N (fst (ch04 5 (snd (u8D04 d2)))) = u8_val c3 P' mod 5).
    { change (fst (ch04 5 (snd (u8D04 d2)))) with (Z.to_N (fst (u8D04 (snd (u8D04 d2)))) mod 5)%N. rewrite EB3.
      apply strat5_04. exact BR3. }
    assert (LVR : -1 <= u8_val c2 P mod 11 - 1 <= 9)
      by (pose proof (Z.mod_pos_bound (u8_val c2 P) 11 ltac:(lia)); lia).
    assert (STR : 0 <= u8_val c3 P' mod 5 <= 4)
      by (pose proof (Z.mod_pos_bound (u8_val c3 P') 5 ltac:(lia)); lia).
    set (lvl := u8_val c2 P mod 11 - 1) in *. set (stg := u8_val c3 P' mod 5) in *.
    cbv beta zeta.
    first [ rewrite ELV | idtac "THELV"; match goal with |- ?G => idtac G end; fail 1 ].
    first [ rewrite EST | idtac "THEST"; match goal with |- ?G => idtac G end; fail 1 ].
    destruct w as [[[[slot hnv] z] ds]|]; cbv beta iota.
    2:{  
        first [ eapply (mid04 (fun d0 : DS => mret (DSL_SKIP, d0)) (fun d0 : DS => mret (DSL_SKIP, d0))
                          (fun d0 : DS => mret (DSL_SKIP, d0)) F FB RNG RNG2 d d4 s2 m m4 c4 sv pv hw);
                [exact CTX| exact FK2| exact FRM2| exact S4| exact PR04| exact RM4| exact PVR| intros s0; reflexivity
                | intros _; reflexivity| intros PNZ; exfalso; apply PNZ; exact WRES
                | intros so m5 _ _ PNZ; exfalso; apply PNZ; exact WRES]
              | idtac "THNONE"; match goal with |- ?G => idtac G end; fail 1 ]. }
    pose proof (WRES : src04 d4 c4 slot hnv z ds pv hw) as SRC.
    pose proof SRC as (PVP & _ & SLT & HNR & _).
     
    first [ match goal with |- implMDA _ ((if negb (zt_out_ok (d_t d4)) then ?KS0 else ?KG0) d4) _ _ _ =>
              eapply (mid04 (if negb (zt_out_ok (d_t d4)) then KS0 else KG0) KS0 KG0 F FB RNG RNG2 d d4 s2 m m4 c4 sv pv hw)
            end;
            [exact CTX| exact FK2| exact FRM2| exact S4| exact PR04| exact RM4| exact PVR| intros s0; reflexivity
            | intros PV0; exfalso; lia| intros _; reflexivity|]
          | idtac "THMID"; match goal with |- ?G => idtac G end; fail 1 ].
    intros so m5 IN5 PR05 PNZ SOR OK CSO.
    cbv beta zeta.
     
    first [ eapply (hset04 _ _ F FB RNG RNG2 d d4 s2 m m5 c4 sv pv so hw slot hnv z ds);
            [exact CTX| exact IN5| exact SRC| exact PR05| exact RM4| exact BLK4| exact CSO| intros s0; reflexivity|]
          | idtac "THHSET"; match goal with |- ?G => idtac G end; fail 1 ].
    intros m6 q10 q13 q16 q17 IN6 PR06 HELD6 PWS6 RM6 BLK6 CSO6.
    set (d5 := hsd04 slot z ds (Z.lor hnv 256) d4) in *.
     
    destruct (CUR04 F FB RNG2 d5 s2 m6 _ sv hw slot z ds (Z.lor hnv 256) pv so CTX (proj2 (proj2 (proj2 RM6))) IN6 HELD6 PWS6 PVP SOR CSO6)
      as (w0 & w8 & w24 & w40 & w48 & w56 & w64 & w72 & w80 & ZB6 & MI6 & C0 & C24 & C40 & SH0 & SH8 & SH24 & R0 & RS0
          & R40 & KCU).
    apply implMDA_prefix04.
    first [ eapply (sa4_s6 _ RNG2 (ac_s1 F) (V_A F) pv so w0 w8 w24 w40 w48 w56 w64 w72 w80 m6 FR2 fc2);
            [exact ZB6| lia| exact MI6| exact C0| exact C24| exact C40| exact SH0| exact SH8| exact SH24| exact R0
            | exact RS0| exact R40|]
          | idtac "THS6"; match goal with |- ?G => idtac G end; fail 1 ].
    intros m7 MU7 WM7 MI7 D0 D24 D40 q12 q13b.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (KCU m7 (wz (SA4_SCOUT + 124)) (wz stg) MU7 WM7 MI7 D0 D24 D40) as [OA7 PR67].
    pose proof (presFA_trans04 _ _ _ _ _ PR06 PR67) as PR07.
    eapply bnd_bind04.
    { first [ eapply (U16_04 F FB RNG2 d d5 s2 m7 sv hw slot pv so (wz (SA4_SCOUT + 124)) w48 (wz stg) w80 (wz 2) 21);
              [exact CTX| exact OA7| exact RM6| exact BLK6| exact FRM2]
            | idtac "THU16"; match goal with |- ?G => idtac G end; fail 1 ]. }
    cbv beta. intros u d6 s6 RNG6 ms6 PO6. cbv beta in PO6. cbn [fst snd] in PO6. unfold u16_post04 in PO6.
    destruct PO6 as (FK6 & fc6 & m8 & RT6 & FRM6 & UR & OA8 & PR78 & RM8 & BLK8 & EH8 & ET8).
    destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK6) as FK06.
    pose proof (presFA_trans04 _ _ _ _ _ PR07 PR78) as PR08.
    assert (HELD8 : held04 d6 slot z ds (Z.lor hnv 256))
      by (destruct HELD6 as [HA HB]; split; [exact HA| rewrite EH8; exact HB]).
     
    destruct (BND04 F FB RNG6 d6 s6 m8 sv hw slot pv so (wz (SA4_SCOUT + 124)) w48 (wz stg) w80 CTX (proj2 (proj2 (proj2 RM8))) OA8)
      as (j32 & ZB8 & MI8 & C32 & C40b & SH32 & R0b & RS0b & R40b & KBN).
    apply implMDA_prefix04. unfold arm_regsSA.
    first [ eapply (sa4_s7 _ RNG6 (ac_s1 F) pv u j32 _ _ _ _ _ _ m8 FR6 fc6);
            [exact ZB8| first [exact UR | lia]| exact MI8| exact C32| exact C40b| exact SH32| exact R0b| exact RS0b
            | exact R40b|]
          | idtac "THS7"; match goal with |- ?G => idtac G end; fail 1 ].
    intros m9 MU9 WM9 MI9 E32 E40.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    set (oc := bndv04 u) in *.
    assert (OCB : (oc <= CAPN04)%N).
    { subst oc. unfold bndv04. pose proof (N.mod_upper_bound (Z.to_N u) (CAPN04 + 1) ltac:(lia)). lia. }
    assert (EOC : forall L : Z, Z.of_N (CAPN04 + 1) = L -> u mod L = Z.of_N oc).
    { intros L <-. subst oc. unfold bndv04. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
    assert (OBP : OPB04 F FB RNG6 d6 s6 m9 sv hw slot pv so oc [] (wz (SA4_SCOUT + 124)) (wz stg) (wz 0) (wz 0)
                  /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m8 m9).
    { first [ eapply (KBN m9 _ oc); [apply EOC; reflexivity| exact OCB| exact MU9| exact WM9| exact MI9| exact E32| exact E40]
            | idtac "THBND"; match goal with |- ?G => idtac G end; fail 1 ]. }
    destruct OBP as [OB9 PR89].
    pose proof (presFA_trans04 _ _ _ _ _ PR08 PR89) as PR09.
     
    first [ eapply (implMDA_run_bind04 RNG6 _ (fun d0 : DS => (hd_lookup (zt_heads (d_t d0)) (ds_gzhead ds), d0)));
            [intros s0; reflexivity|]
          | idtac "THHDGET"; match goal with |- ?G => idtac G end; fail 1 ].
    cbn [fst snd]. cbv beta.
    first [ match goal with |- context [DeflateGz.deflateParams_pm ?g ?a ?b ?c ?e] =>
              destruct (DeflateGz.deflateParams_pm g a b c e) as [ds' zr] eqn:EPAR end
          | idtac "THPARM"; match goal with |- ?G => idtac G end; fail 1 ].
    cbv beta iota zeta.
    first [ match goal with |- context [DeflateApi2.deflatePending14_m ?a] =>
              destruct (DeflateApi2.deflatePending14_m a) as [[rcp pend] bits] eqn:EPEND end
          | idtac "THPENDM"; match goal with |- ?G => idtac G end; fail 1 ].
    cbv beta iota zeta.
    first [ eapply (implMDA_run_bind04 RNG6 _ (fun d0 : DS => (tt, hsd04 slot (zr_strm zr) ds' (Z.lor hnv 256) d0)));
            [intros s0; reflexivity|]
          | idtac "THHST2"; match goal with |- ?G => idtac G end; fail 1 ].
    cbn [fst snd]. cbv beta.
    apply implMDA_prefix04.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
    { first [ eapply (DPAR04 F FB RNG6 d d6 s6 m9 sv hw slot pv so oc (wz (SA4_SCOUT + 124)) (wz stg) _ 21 hnv lvl stg z ds
                        ds' zr);
              [exact CTX| exact OB9| exact RM8| exact BLK8| exact HELD8| exact OCB| exact LVR| exact STR| exact FRM6
              | exact EPAR]
            | idtac "THDPAR"; match goal with |- ?G => idtac G end; fail 1 ]. }
    cbv beta. intros ms10 PO10. unfold dpar_post04 in PO10.
    destruct PO10 as (fc10 & m10 & RT10 & FRM10 & RCR & OB10 & PR910 & RM10 & BLK10 & HELD10).
    destruct RT10 as (ra10 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR10 & ->).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    pose proof (presFA_trans04 _ _ _ _ _ PR09 PR910) as PR010.
    set (d7 := hsd04 slot (zr_strm zr) ds' (Z.lor hnv 256) d6) in *.
    set (rcv := zr_rc zr) in *.
     
    apply implMDA_prefix04. unfold arm_regsSA.
    eapply (sa4_s8 _ RNG6 m10 FR10 fc10).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
    { first [ eapply (DPEND04 F FB RNG6 d d7 s6 m10 sv hw slot pv so oc (zr_output zr) (wz (SA4_SCOUT + 124)) (wz stg) _ 21
                        (Z.lor hnv 256) rcp pend bits (zr_strm zr) ds');
              [exact CTX| exact OB10| exact RM10| exact HELD10| exact EPEND| exact FRM10]
            | idtac "THDPEND"; match goal with |- ?G => idtac G end; fail 1 ]. }
    cbv beta.
    intros ms11 (q0 & fc11 & m11 & RT11 & FRM11 & PDR & PBR & OB11 & PR1011 & F0 & F1 & F8 & MI11 & C416 & C432 & R416
                 & R432).
    destruct RT11 as (ra11 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR11 & ->).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    pose proof (presFA_trans04 _ _ _ _ _ PR010 PR1011) as PR011.
     
    apply implMDA_prefix04. unfold arm_regsSA.
    first [ eapply (sa4_s9 _ RNG6 (V_A F) FB pend bits m11 FR11 fc11);
            [exact F0| exact F1| exact F8| exact MI11| exact PDR| exact PBR| exact C416| exact C432| exact R416| exact R432|]
          | idtac "THS9"; match goal with |- ?G => idtac G end; fail 1 ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD04.
    { first [ eapply (NOTE04 F FB RNG6 d d7 s6 m11 sv hw slot pv so oc (zr_output zr) (wz (SA4_SCOUT + 124)) (wz stg) _ 21
                        lvl stg rcv pend bits);
              [exact CTX| exact OB11| exact RM10| lia| exact LVR| exact STR| exact RCR| exact PDR| exact PBR| exact FRM11]
            | idtac "THNOTE"; match goal with |- ?G => idtac G end; fail 1 ]. }
    cbv beta. intros [] d12 s12 RNG12 ms12 PO12. cbn [fst snd] in PO12. unfold nt_post04 in PO12.
    destruct PO12 as (FK12 & q12a & fc12 & m12 & RT12 & FRM12 & OB12 & PR1112 & RM12 & EH12).
    destruct RT12 as (ra12 & n0 & n1 & n2 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR12 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK06 FK12) as FK012.
    pose proof (presFA_trans04 _ _ _ _ _ PR011 PR1112) as PR012.
    assert (HELD12 : held04 d12 slot (zr_strm zr) ds' (Z.lor hnv 256))
      by (destruct HELD10 as [HA HB]; split; [exact HA| rewrite EH12; exact HB]).
     
    destruct (RCELL04 F FB RNG12 d12 s12 m12 sv hw slot pv so oc (zr_output zr) (wz stg) (wz pend) (wz bits) CTX OB12)
      as (sor & ZB12 & SORR & MI12 & AOR & OZ1 & OZ2 & C32a & C40a & CSOa & SH32a & R0a & RS0a & R40a & RSOa).
    assert (CB : Z.of_N CAPN04 <= 2 ^ 14) by (apply Z.leb_le; reflexivity).
    assert (OCZ : 0 <= Z.of_N oc <= 2 ^ 14) by lia.
    apply implMDA_prefix04. unfold arm_regsSA.
    first [ eapply (sa4_s10 _ RNG12 (ac_s1 F) (V_A F) pv (Z.of_N oc - zlength (zr_output zr)) (Z.of_N oc) sor (wz stg) _ _
                      m12 FR12 fc12);
            [exact ZB12| lia| lia| exact SORR| exact MI12| exact C32a| exact C40a| exact CSOa| exact SH32a| exact R0a
            | exact RS0a| exact R40a| exact RSOa| |]
          | idtac "THS10"; match goal with |- ?G => idtac G end; fail 1 ].
    -  
      intros GE.
      assert (EO : zr_output zr = []) by (apply OZ1; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      rewrite EO. rewrite EO in OB12. cbv beta iota.
      first [ eapply (implMDA_run_bind04 RNG12 _ (fun d0 : DS => (tt, d0))); [intros s0; reflexivity|]
            | idtac "THNOREP"; match goal with |- ?G => idtac G end; fail 1 ].
      cbn [fst snd]. cbv beta.
      first [ eapply (msg04 _ F FB RNG RNG12 d d12 s12 m m12 sv hw slot pv so oc [] (wz (SA4_SCOUT + 124)) (wz stg)
                        (wz pend) (wz bits) (21 + 1) rcv (Z.lor hnv 256) (zr_strm zr) ds');
              [exact CTX| exact FK012| exact OB12| exact FRM12| exact PR012| exact RM12| lia| exact HELD12| exact RCR
              | intros d0 s0; reflexivity]
            | idtac "THMSG0"; match goal with |- ?G => idtac G end; fail 1 ].
    -  
      intros LT.
      assert (NE : zr_output zr <> []) by (intros E; pose proof (OZ2 E); lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct (zr_output zr) as [|o os] eqn:EO; [exfalso; apply NE; first [reflexivity | exact EO]|].
      try rewrite EO in OB12. try rewrite EO in AOR.
      cbv beta iota.
      replace (Z.of_N oc - (Z.of_N oc - zlength (o :: os))) with (zlength (o :: os)) by lia.
      eapply implMDA_bindD04.
      { first [ eapply (REP04 F FB RNG12 d d12 s12 m12 sv hw slot pv so oc o os (wz (SA4_SCOUT + 124)) (wz stg) (wz pend)
                          (wz bits) _ (21 + 1) rcv sor);
                [exact CTX| exact OB12| exact RM12| lia| exact RCR| lia| exact CSOa| exact FRM12]
              | idtac "THREP"; match goal with |- ?G => idtac G end; fail 1 ]. }
      cbv beta. intros [] d13 s13 RNG13 ms13 PO13. cbn [fst snd] in PO13. unfold nt_post04 in PO13.
      destruct PO13 as (FK13 & q13a & fc13 & m13 & RT13 & FRM13 & OB13 & PR1213 & RM13 & EH13).
      destruct RT13 as (ra13 & r0 & r1 & r2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & r3 & r4 & r5 & r6 & FR13 & ->).
      assert (HELD13 : held04 d13 slot (zr_strm zr) ds' (Z.lor hnv 256))
        by (destruct HELD12 as [HA HB]; split; [exact HA| rewrite EH13; exact HB]).
      first [ eapply (msg04 _ F FB RNG RNG13 d d13 s13 m m13 sv hw slot pv so oc (o :: os) (wz (SA4_SCOUT + 124)) (wz stg)
                        (wz pend) (wz bits) (21 + 1 + 1) rcv (Z.lor hnv 256) (zr_strm zr) ds');
              [exact CTX| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK012 FK13)
              | exact OB13| exact FRM13| exact (presFA_trans04 _ _ _ _ _ PR012 PR1213)| exact RM13| lia| exact HELD13
              | exact RCR| intros d0 s0; reflexivity]
            | idtac "THMSG1"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.
End Arm04SA.
