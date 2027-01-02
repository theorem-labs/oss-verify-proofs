(*                      (                          ;            's YES        /             ): the PROOF of the AU site
                                   at the free librep / hp / AI / glob_shzA, from             's proved AU tail
   (sites/au/acct_tailK_r2_proof.v: tail_generic / tail_rc2 / tail_clamp, pslotsA_keep, tail_sepA) and the AU kit
   D17b/DUAU/Tr2/Sp/A_minvA (           MemInvAc_iff, minvc_close_armA, presF_armA), as       's DU proof (D17b/DU/Tr2/Sp/
   P_infO_lib.acct_postL / acct_from_tailK) does on UBSan. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2_proof.
       local: fnv_fold2_acctA / norm_rc_smallA (DU Tr2/Sp/P_fr_core.v l.71-74, pure), the accounting's VM facts, the
   presFA transitivity / widening, the V bounds and the transports of the cells the tail's V stores do not touch. *)
(* Modified by Theorem Labs, 2026-12. Use the shared client memory frame. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA ASpFrame StackA ShadowWrA StdioFilesA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2 acct_tailK_r2_proof acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Client.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** pure facts of the accounting                                       *)
(* ===================================================================== *)
(** DU Tr2/Sp/P_fr_core.v l.71-74 (   ; pure) *)
Lemma fnv_fold2_acctA : forall d op rc, fnv_fold d [op; rc] = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest d op rc.
Proof. intros. unfold fnv_fold, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest. cbn [fold_left]. rewrite !fnv_step_spec. reflexivity. Qed.
Lemma norm_rc_smallA : forall r, 0 <= r <= 2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.norm_rc r = r.
Proof. intros r Hr. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP. destruct (Z.eqb_spec r 0); destruct (Z.eqb_spec r 1); cbn; lia. Qed.

(** what the accounting keeps *)
Lemma account_funA_keep : forall op r (d : DS),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA op r d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA op r d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA op r d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA op r d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA op r d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA op r d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA op r d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA op r d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d.
Proof.
  intros op r d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA. cbv zeta.
  destruct (_ =? DSL_OK); [|destruct (_ =? DSL_LIBERR)]; repeat split; reflexivity.
Qed.

(** V's record after the tail against the accounted D-state *)
Lemma acct_vm_relA : forall (hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop) PAY CFG (d : DS) c op rcv,
  0 <= rcv <= 2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp PAY CFG d c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp PAY CFG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA op rcv d)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc c op rcv).
Proof.
  intros hp PAY CFG d c op rcv RC REL.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA. cbv zeta. rewrite (norm_rc_smallA rcv RC). rewrite fnv_fold2_acctA.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel in *.
  destruct REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
  unfold DSL_OK, DSL_LIBERR.
  assert (rcv = 0 \/ rcv = 1 \/ rcv = 2) as [ -> | [ -> | -> ] ] by lia;
    cbn -[OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.hs_rel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest];
    repeat match goal with |- _ /\ _ => split end; try assumption; try congruence; try lia.
Qed.

(** the accounted D-state is well formed: the counters stay below the budget the arm's entry state had *)
Lemma acct_vm_wfA : forall (d0 d : DS) op rcv, 0 <= rcv <= 2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d0 d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA op rcv d).
Proof.
  intros d0 d op rcv RC N1 N2 N3 AF WF.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.af_n_ok _ _ AF) as AN1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.af_n_liberr _ _ AF) as AN2.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.af_n_skip _ _ AF) as AN3.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.af_budget _ _ AF) as AB0.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest_range (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_digest d) op rcv) as DR.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA. cbv zeta. rewrite (norm_rc_smallA rcv RC). rewrite fnv_fold2_acctA.
  unfold DSL_OK, DSL_LIBERR.
  destruct WF.
  assert (rcv = 0 \/ rcv = 1 \/ rcv = 2) as [ -> | [ -> | -> ] ] by lia;
    cbn -[OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest] in *;
    constructor; cbn -[OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest]; try assumption; try lia.
Qed.

(* ===================================================================== *)
(** ** presFA: transitivity and widening (   , mine)                       *)
(* ===================================================================== *)
Section PresF.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  Lemma presFA_trans : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof. intros F W m n p.
    exact (Client.trans (Client.Build_interpretation (aclientA AI F W) (fun m x => wview psegs m x <> None)) m n p). Qed.

  Lemma aclientA_anti : forall F (W W' : Z -> Prop) a, (forall x, W x -> W' x) -> aclientA AI F W' a -> aclientA AI F W a.
  Proof.
    intros F W W' a HW C. unfold aclientA in *.
    destruct C as [(C1 & C2)|[C|[(b & Hb & C1 & C2)|[C|(a' & C1 & C2 & C3)]]]].
    - left. split; [exact C1| intro X; apply C2, HW, X].
    - right; left. exact C.
    - right; right; left. exists b. split; [exact Hb| split; [exact C1| intro X; apply C2, HW, X]].
    - right; right; right; left. exact C.
    - right; right; right; right. exists a'. split; [exact C1| split; [intro X; apply C2, HW, X| exact C3]].
  Qed.

  Lemma presFA_widen : forall F (W W' : Z -> Prop) m m', (forall x, W x -> W' x) -> presFA AI F W m m' -> presFA AI F W' m m'.
  Proof. intros F W W' m m' HW P a Ha C. apply P; [exact Ha|]. exact (aclientA_anti F W W' a HW C). Qed.
End PresF.

Lemma winVA_arm : forall F a, winVA F a -> winArmA F a.
Proof. intros F a H. left. exact H. Qed.

(* ===================================================================== *)
(** ** where V is, and what the tail's stores miss                         *)
(* ===================================================================== *)
Section VBounds.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  #[local] Ltac scr_lia :=
    unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in *; lia.

  (** V lies in target_run's fake frame, a client-window block: at or above the image's end, and either below the low
      shadow band (<= KLS) or in high memory (>= 0x10007fff8000), below ATOP *)
  Lemma V_boundsA : forall F, actx_okA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= V_A F
    /\ ((V_A F + A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS)
        \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP)).
  Proof.
    intros F AOK. pose proof (actx_okA_site F AOK) as S.
    destruct S as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    destruct VLOC0 as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk in BK. unfold V_A in *.
    split; [exact VIM|]. unfold A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
  Qed.

  (** the tail's stores: [V+88, V+120) and [V+160, V+168) *)
  Lemma tail_disjA : forall F A n, A + n <= V_A F + 88 \/ V_A F + 168 <= A ->
    disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F) A n.
  Proof. intros F A n H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA. cbn. lia. Qed.

  Lemma tail_warmA : forall F, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.warmA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F) [].
  Proof.
    intros F. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.warmA.
    constructor; [right; right; left; cbn; unfold A_V_SIZE; lia|].
    constructor; [right; right; left; cbn; unfold A_V_SIZE; lia|].
    constructor.
  Qed.

  (** the run's stack window [ac_lo, ac_sp) is above V *)
  Lemma stk_disjA : forall F, actx_okA F ->
    disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F) (ac_lo F) (ac_sp F - ac_lo F).
  Proof.
    intros F AOK. apply tail_disjA. pose proof (V_boundsA F AOK) as (_ & VB).
    pose proof AOK as (_ & ALO & _). pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, A_V_SIZE in VB. lia.
  Qed.

  (** the shadow of the stack below sp, [shadow_of (sp - STK), shadow_of (sp - 1) + 1), is apart from V *)
  Lemma stksh_disjA : forall F, actx_okA F ->
    disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_sp F - ARM_STACK_A))
      (Z.of_nat (length (repeat (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A)))).
  Proof.
    intros F AOK. apply tail_disjA. rewrite repeat_length.
    pose proof AOK as (_ & ALO & ALS & AAB & AB47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc).
    unfold ARM_STACK_A in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.div8_bounds (ac_sp F - 131072)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.div8_bounds (ac_sp F - 131072 + 131072 - 1)).
    pose proof (V_boundsA F AOK) as (_ & VB).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. lia.
  Qed.

  (** the stdout FILE (232 bytes) and its buffer (1024) lie in the image, below V *)
  Lemma file_disjA : forall F, actx_okA F ->
    disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT 232
    /\ disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF 1024.
  Proof.
    intros F AOK. pose proof (V_boundsA F AOK) as (VIM & _).
    assert (E1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi)
      by (unfold Z.le; vm_compute; discriminate).
    assert (E2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi)
      by (unfold Z.le; vm_compute; discriminate).
    split; apply tail_disjA; lia.
  Qed.

  (** the shadow of a run in the real frame [s1, s1 + 536) is apart from V *)
  Lemma realsh_disjA : forall F off len, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    0 <= off -> 0 < len -> off + len <= 536 ->
    disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + off))
      (Z.of_nat (length (repeat (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + off) len)))).
  Proof.
    intros F off len AOK S1 TOPB O1 L1 OL. apply tail_disjA. rewrite repeat_length.
    pose proof AOK as (_ & ALO & ALS & AAB & AB47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc).
    unfold ARM_STACK_A in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.div8_bounds (ac_s1 F + off)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.div8_bounds (ac_s1 F + off + len - 1)).
    pose proof (V_boundsA F AOK) as (_ & VB).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. lia.
  Qed.

  Lemma cb_size64 : forall l, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 64 l]) = 64.
  Proof. intros l. reflexivity. Qed.
  Lemma cb_size8 : forall l, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 l]) = 8.
  Proof. intros l. reflexivity. Qed.
  Lemma cb_size32 : forall l, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 32 l]) = 32.
  Proof. intros l. reflexivity. Qed.
  Lemma cb_size448 : forall l, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 448 l]) = 448.
  Proof. intros l. reflexivity. Qed.
  Lemma fkband_size : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) < 512.
  Proof. unfold Z.lt. vm_compute. reflexivity. Qed.

  (** the arm's frame cells ride through the tail: the real-frame scratch runs and their shadow, the locals band, the fake
      frame's shadow band *)
  Lemma pscratchA_tail : forall F m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    pscratchA F m -> munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F) m m' ->
    wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> pscratchA F m'.
  Proof.
    intros F m m' AOK S1 TOPB (P1 & P2 & P3 & P4 & P5 & P6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) MU WM.
    pose proof (V_boundsA F AOK) as (VIM & VB).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1) as SEP.
    pose proof AOK as (_ & ALO & ALS & AAB & AB47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc). pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc).
    unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in *.
    unfold V_A, A_V_OFF, A_V_SIZE in SEP, VB, VIM.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *.
    split; [destruct P1 as (j & P1); exists j; eapply rw_cells_transport; [exact P1| exact MU| exact WM|]; rewrite cb_size64; apply tail_disjA; scr_lia|].
    split; [destruct P2 as (j & P2); exists j; eapply rw_cells_transport; [exact P2| exact MU| exact WM|]; rewrite cb_size8; apply tail_disjA; scr_lia|].
    split; [destruct P3 as (j & P3); exists j; eapply rw_cells_transport; [exact P3| exact MU| exact WM|]; rewrite cb_size8; apply tail_disjA; scr_lia|].
    split; [destruct P4 as (j & P4); exists j; eapply rw_cells_transport; [exact P4| exact MU| exact WM|]; rewrite cb_size32; apply tail_disjA; scr_lia|].
    split; [destruct P5 as (j & P5); exists j; eapply rw_cells_transport; [exact P5| exact MU| exact WM|]; rewrite cb_size448; apply tail_disjA; scr_lia|].
    split.
    { eapply rw_cells_transport; [exact P6| exact MU| exact WM|]. apply tail_disjA. pose proof fkband_size as FK.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.div8_bounds (ac_fr F)).
      unfold V_A, A_V_OFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_transport; [exact Z1| exact MU| apply (realsh_disjA F 112 64); [exact AOK| exact S1| exact TOPB| lia| lia| lia]]|].
    split; [eapply wr_at_transport; [exact W1| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_transport; [exact Z2| exact MU| apply (realsh_disjA F 232 8); [exact AOK| exact S1| exact TOPB| lia| lia| lia]]|].
    split; [eapply wr_at_transport; [exact W2| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_transport; [exact Z3| exact MU| apply (realsh_disjA F 360 8); [exact AOK| exact S1| exact TOPB| lia| lia| lia]]|].
    split; [eapply wr_at_transport; [exact W3| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_transport; [exact Z4| exact MU| apply (realsh_disjA F 504 32); [exact AOK| exact S1| exact TOPB| lia| lia| lia]]|].
    eapply wr_at_transport; [exact W4| exact WM].
  Qed.
End VBounds.

(* ===================================================================== *)
(** ** the arm's post at the join (the tail's continuation)                 *)
(* ===================================================================== *)
Section AcctPostProof.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA librep.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA librep.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.

  Lemma acct_postLA : forall F RNG (k : N) (d d4 : DS) (m0 m4 m5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem)
      (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (rcv : Z) (fc : bv 32)
      (ra t0 t1 t2 s0 y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA librep hp AI glob_shzA F RNG k d d4 m0 m4 s c rcv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (V_A F)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc c (Z.of_N k) rcv) ->
    munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F) m4 m5 ->
    wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 m5 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_goalA librep hp AI glob_shzA F RNG k d d4 m0 s rcv s0
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (arm_regsA F ra (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0 y10 y11 y12 a3 a4 a5 a6 a7 s2 s3
            (wz rcv) (wz (Z.of_N k)) s9 t3 t4 t5 t6)
         FR (wz A_ARM_EXIT) fc None m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until FR. intros PRE V5 MU WM MI5.
    destruct PRE as (AOK & S1SP & S1TOP & FP & NOK & NLE & NSK & RCB & KB & MIc & PSL & PSC & PR & DINV & AF & FRM).
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d4 s m4 c) MIc)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    pose proof (account_funA_keep (Z.of_N k) rcv d4) as (KAR & KH & KT & KB2 & KP & KC & KS & KN).
    pose proof (tail_warmA F) as WA.
    assert (SI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.scr_ivsA LA []) by (intros iv []).
    pose proof (V_boundsA F AOK) as (VIM & VB).
    pose proof AOK as (_ & ALO & ALS & AAB & AB47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc).
    (* ---- the cells MemInvAc's closing lemma asks back ---- *)
    assert (STK5 : stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| exact (stk_disjA F AOK)]).
    assert (SO5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s)).
    { destruct SO as (flags & mode & tl & bufb & C1 & C2 & C3 & C4 & C5). pose proof (file_disjA F AOK) as (D1 & D2).
      exists flags, mode, tl, bufb. split; [| split; [exact C2| split; [| split; [exact C4| exact C5]]]].
      - eapply rw_cells_transport; [exact C1| exact MU| exact WM| exact D1].
      - eapply rw_cells_transport; [exact C3| exact MU| exact WM| exact D2]. }
    assert (SZ5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_transport; [exact SZ0| exact MU| exact (stksh_disjA F AOK)]. }
    assert (SCR5 : scratch_okA m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N k) rcv d4) LA).
    { destruct SCR as (Z1 & Z2 & Z3 & Z4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4 & C5 & C6 & C7).
      unfold scratch_okA. rewrite KT. split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (IMG : forall A, A + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi ->
                      disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F) A 8)
        by (intros A HA; apply tail_disjA; lia).
      assert (BLK : forall p A n, In (p, A, n) LA -> forall off len, 16 <= off -> off + len <= n ->
                      disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F) (A + off) len).
      { intros p A n Hin off len O1 O2. apply tail_disjA.
        assert (Hb : In (p, A, n) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hin).
        epose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.V_apart_blk AI F RNG s LA LBL m4 HP AOKs _ Hb) as AP.
        unfold ab3_addr, ab3_size, A_V_SIZE in AP. cbn [fst snd] in AP. lia. }
      assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; simpl; auto 10).
      assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; simpl; auto 10).
      assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; simpl; auto 10).
      split; [eapply rw_cells_transport; [exact C1| exact MU| exact WM| change (Z.of_nat _) with 8; apply IMG; unfold Z.le; vm_compute; discriminate]|].
      split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM| change (Z.of_nat _) with 8; apply IMG; unfold Z.le; vm_compute; discriminate]|].
      split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM| change (Z.of_nat _) with 8; apply IMG; unfold Z.le; vm_compute; discriminate]|].
      split; [eapply rw_cells_transport; [exact C4| exact MU| exact WM| change (Z.of_nat _) with 8; apply IMG; unfold Z.le; vm_compute; discriminate]|].
      split; [eapply rw_cells_transport; [exact C5| exact MU| exact WM| change (Z.of_nat _) with 8192; apply (BLK p1 A1 8208); [exact I1| lia| lia]]|].
      split; [eapply rw_cells_transport; [exact C6| exact MU| exact WM| change (Z.of_nat _) with 16384; apply (BLK p2 A2 16400); [exact I2| lia| lia]]|].
      eapply rw_cells_transport; [exact C7| exact MU| exact WM| change (Z.of_nat _) with 32768; apply (BLK p3 A3 32784); [exact I3| lia| lia]]. }
    assert (REL5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp (ac_pay F) (ac_cfg F)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N k) rcv d4)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc c (Z.of_N k) rcv))
      by (apply acct_vm_relA; [exact RCB| exact REL]).
    assert (WF5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N k) rcv d4))
      by (eapply acct_vm_wfA; [exact RCB| exact NOK| exact NLE| exact NSK| exact AF| exact WF]).
    assert (MI' : MemInvAc librep hp AI glob_shzA F RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N k) rcv d4) s m5
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc c (Z.of_N k) rcv)).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.minvc_close_armA librep hp AI glob_shzA LRF LRV GSF ACIF ACIB
                F RNG d4 _ s s m4 m5 _ [] c _ LA LBL errv);
        [exact MO| exact AOKs| exact MU| exact WM| exact WA| exact SI| exact MI5| exact STK5| exact SO5| reflexivity| exact SZ5| exact SCR5| exact V5
        | exact REL5| exact WF5| reflexivity| reflexivity| exact KAR| exact KH| exact KT| exact KB2| exact KP| exact KC| exact KS| exact KN]. }
    (* ---- the post ---- *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_goalA, arm_postA. cbv beta iota.
    exists ra, t0, t1, t2, y10, y11, y12, a3, a4, a5, a6, a7, s2, s3, (wz rcv), (wz (Z.of_N k)), s9, t3, t4, t5, t6, FR, fc, m5.
    split; [reflexivity|]. split; [exact FRM|].
    split; [exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc c (Z.of_N k) rcv); exact MI'|].
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.pslotsA_keep F m4 m5 PSL);
        [rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_fpA_lit F); exact MU| exact WM|
         exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1SP)]. }
    split; [eapply pscratchA_tail; [exact AOK| exact S1SP| lia| exact PSC| exact MU| exact WM]|].
    split.
    { eapply presFA_trans; [exact PR|]. eapply presFA_widen; [exact (winVA_arm F)|].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.presF_armA AI F RNG s LA LBL m4 m5 _ [] HP AOKs MU WM WA SI). }
    exists rcv, d4. split; [exact RCB|]. split; [exact DINV|]. split; [exact AF|]. reflexivity.
  Qed.

  (** V's record is well formed (     the first half of            's D17b/DUAU/Tr2/Sp/ArmReadA.rd_pre_ofA l.75-112, without
      its non-empty-program premise, which only its u8 half reads) *)
  Lemma vmc_wf_ofA : forall F RNG (d : DS) s m c, actx_siteA F -> MemInvAc librep hp AI glob_shzA F RNG d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf c.
  Proof.
    intros F RNG d s m c AOK MIc.
    destruct MIc as (LA & LBL & errv & V & REL & WF & CH & SCR & HEAP & LIB & AEF & SO & PAYB & CFGB & B1 & B2 & B3 & _).
    destruct AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL. pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    destruct (ac_buf F) as [[p A] n] eqn:EB.
    unfold ab3_addr, ab3_size in B1, B3. cbn [fst snd] in B1, B3.
    assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n)
                     (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
    { apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity|]. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HEAP INH) as (NB & ABR & _).
    destruct ABR as (ABK & N0 & ATP & A16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_prog_len _ WF) as PL.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_cfg_len _ WF) as CL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *.
    assert (AR : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_arena c < 2^64).
    { clear - CH HEAP AH. revert CH. generalize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d) as ar. intros ar CH.
      destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
      destruct CH as (_ & _ & -> & A0P & _ & _).
      assert (INA : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap b') A0 sz)
                       (map to_ablock (ac_lb F ++ ((b', A0, sz) :: LA') ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
    assert (SL : length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_scratch c) = 64%nat).
    { exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.VAT_lengthsA librep glob_shzA _ _ _ V)). }
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
      try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia); try exact AR; exact SL.
  Qed.

  (* ===================================================================== *)
  (** ** the three entries                                                  *)
  (* ===================================================================== *)
  Lemma tail_ctx_ofA : forall F RNG k d d4 m0 m4 s c rcv fc,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA librep hp AI glob_shzA F RNG k d d4 m0 m4 s c rcv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_ctxA F RNG m4
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 (V_A F) c
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf c
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4.
  Proof.
    intros F RNG k d d4 m0 m4 s c rcv fc PRE.
    destruct PRE as (AOK & S1SP & S1TOP & FP & NOK & NLE & NSK & RCB & KB & MIc & PSL & PSC & PR & DINV & AF & FRM).
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d4 s m4 c) MIc)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & _).
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_ctxA; tauto|].
    split; [exact V|]. split; [exact (vmc_wf_ofA F RNG d4 s m4 c (actx_okA_site F AOK) MIc)|]. exact MI.
  Qed.
End AcctPostProof.

(* ===================================================================== *)
(** ** THE SITE's three entries (their law premises are the statement's)    *)
(* ===================================================================== *)
Theorem acct_post_generic_r2A {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall librep hp AI glob_shzA,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt librep hp AI glob_shzA.
Proof.
  intros librep hp AI glob_shzA. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt.
  intros LRF LRV GSF ACIF ACIB F RNG k d d4 m0 m4 s c rcv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc PRE.
  pose proof (tail_ctx_ofA librep hp AI glob_shzA F RNG k d d4 m0 m4 s c rcv fc PRE) as (TC & V4 & WFC & MI4).
  pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & RCB & KB & _). pose proof (N2Z.is_nonneg k).
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_generic _ F RNG c FR fc WFC m4 (Z.of_N k) rcv);
    [lia| exact RCB| exact TC| exact V4| exact MI4|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tailKA.
  intros m5 y10 y11 y12 V5 MU WM MI5. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
  exact (acct_postLA librep hp AI glob_shzA LRF LRV GSF ACIF ACIB F RNG k d d4 m0 m4 m5 s c rcv fc
           ra t0 t1 t2 s0 y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR PRE V5 MU WM MI5).
Qed.

Theorem acct_post_rc2_r2A {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall librep hp AI glob_shzA,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_rc2_r2A_stmt librep hp AI glob_shzA.
Proof.
  intros librep hp AI glob_shzA. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_rc2_r2A_stmt.
  intros LRF LRV GSF ACIF ACIB F RNG k d d4 m0 m4 s c ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s9 t3 t4 t5 t6 FR fc PRE.
  pose proof (tail_ctx_ofA librep hp AI glob_shzA F RNG k d d4 m0 m4 s c 2 fc PRE) as (TC & V4 & WFC & MI4).
  pose proof (N2Z.is_nonneg k). pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & KB & _).
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_rc2 _ F RNG c FR fc WFC m4 (Z.of_N k));
    [lia| exact TC| exact V4| exact MI4|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tailKA.
  intros m5 y10 y11 y12 V5 MU WM MI5. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
  exact (acct_postLA librep hp AI glob_shzA LRF LRV GSF ACIF ACIB F RNG k d d4 m0 m4 m5 s c 2 fc
           ra t0 t1 t2 s0 y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR PRE V5 MU WM MI5).
Qed.

Theorem acct_post_clamp_r2A {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall librep hp AI glob_shzA,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt librep hp AI glob_shzA.
Proof.
  intros librep hp AI glob_shzA. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt.
  intros LRF LRV GSF ACIF ACIB F RNG k d d4 m0 m4 s c rcz ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc RZ PRE.
  pose proof (tail_ctx_ofA librep hp AI glob_shzA F RNG k d d4 m0 m4 s c (Z.min rcz 2) fc PRE) as (TC & V4 & WFC & MI4).
  pose proof (N2Z.is_nonneg k). pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & KB & _).
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG c FR fc WFC m4 (Z.of_N k) rcz);
    [lia| exact RZ| exact TC| exact V4| exact MI4|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tailKA.
  intros m5 y10 y11 y12 V5 MU WM MI5. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
  exact (acct_postLA librep hp AI glob_shzA LRF LRV GSF ACIF ACIB F RNG k d d4 m0 m4 m5 s c (Z.min rcz 2) fc
           ra t0 t1 t2 s0 y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR PRE V5 MU WM MI5).
Qed.
