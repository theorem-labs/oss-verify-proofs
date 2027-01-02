(* seat P (           , on loan to             )             AN ORIG TWIN, A DRAFT, NEVER COMPILED: the 5 hunks of the staged form-A edition                              carried by tool onto the Orig text         ; names re-pathed in the new lines: 1 *)
(*         (C-ASan part 2,           ): LIFT_A, the ASan twin of                   the concrete lift to the budget's
   B form (ArmBudA2.arm_stmtAxB) for every ASan arm but 27, at THE instance (z_stepD_all / zkillD_def / zkillD_inf over
   amallocD RESV / afreeD) and the concrete representation (LibRepA.librepA over ZdRepA.srep_defA / ZiRepA.srep_infA /
   ZtRepA.trepA / ZtRepA.tfpA, i.e. LibRepFullA.librepFullA). The arms that file no def stream and the deflate arms that
   need no stream fact lift with BudConcA.bud_keep_ndA / bud_keep_dfA; push (10) and params (4) read each def slot's
   stream facts off the relation ([MPS_A]: the slot's srep_defA, librepAx's ztinv, the table's extra bytes [byx_A]).
   Arm 2 lifts from its T form ([LIFT_A2]), arm 13 from its P form ([LIFT_A13], A13_resetA.dreset_AP), and [ARMS_AB]
   assembles ASpMach.arm_machA's am_stepA field from the x-form arms and arm 13. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import BudDef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA ArmBudA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require BudConcA.   (*                    the ASan edition *)
(*                  , A LABELLED TRIAL EDITION (the dsk_blk carrier;             's word B2; the ASan twin of
   ZdBudLiftU's edition         ): each lift call passes ONE more keep fact, BlkConcA's blk_keepA at the instance;
   set-dictionary (6) lifts with the stream facts PSd (its block-boundary row needs the slot's dsk_rdi), the budget's
   own fact for it weakened in place. The statements of LIFT_A, LIFT_A2, LIFT_A13, ARMS_AB are unchanged in their words. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require BlkConcA.   (*                    the ASan edition *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

(** the header table's extra buffers are bytes (ZdRdiProjU.byx_U on ZtRepA: head_repA's extra obuf_cellsA) *)
Lemma byx_A : forall (m : mem) (t : zt) (LA : list ablk3) HA g, ZtRepA.trepA m t LA HA ->
  Forall (fun b => 0 <= b < 256) (match gzh_extra (hd_lookup (zt_heads t) g) with Some l => l | None => [] end).
Proof.
  intros m t LA HA g (_ & _ & HR & _). revert HR. generalize (zt_heads t) as l.
  induction l as [| [i h] r IH]; intros HR; cbn [hd_lookup].
  - cbn. constructor.
  - apply Forall_cons_iff in HR as (Hx & Hr). destruct (i =? g).
    + cbn [ZtRepA.head_repA] in Hx. destruct Hx as (_ & _ & OB & _ & _). unfold ZtRepA.obuf_cellsA in OB.
      destruct (gzh_extra h) as [l|]; [destruct OB as (p & _ & _ & _ & _ & _ & _ & FB); exact FB| constructor].
    + exact (IH Hr).
Qed.

Section LiftA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).

  (** every def slot's stream has its facts *)
  Lemma MPS_A : forall F RNG (d : DS) s m, MemInvA LIB LibRepA.hpA AI glob_shzA F RNG d s m -> PSd d.
  Proof.
    intros F RNG d s m [c MI].
    destruct MI as (LA & LBL & errv & V & REL & WF & CH & SCR & HP & [HA LX] & _).
    destruct LX as (_ & (TR & SL) & _ & _ & _ & _ & HL & _ & _ & ZTI & _).
    intros i z ds Hs.
    assert (Hi : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [H|H]; [exact H|]. exfalso.
      rewrite nthN_nth, nth_overflow in Hs by (rewrite HL; exact H). discriminate Hs. }
    pose proof Hs as Hs'. rewrite nthN_nth in Hs'.
    pose proof (SL (N.to_nat i) Hi) as SR. unfold LibRepA.slot_repA in SR. rewrite Hs' in SR.
    destruct SR as (_ & _ & _ & SD).
    assert (HIN : In (nth (N.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite HL; exact Hi).
    destruct ZTI as (_ & _ & GZN & _ & _ & _ & GZX & _ & _ & _ & DHP).
    pose proof (DHP _ z ds HIN Hs') as DH.
    unfold ZdRepA.srep_defA, ZdRepA.srep_defA_hz in SD. destruct SD as (ds' & _ & S0 & R4 & LEG & SYM & RD).
    destruct S0 as (S & p & gh & ZS & _).
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & _).
    unfold Pdef. split; [exact (conj R4 (conj LEG SYM))|].
    split; [exact RD|]. split; [exact TI|]. split; [exact TO|]. split; [exact DT|].
    split; [exact (proj1 DH)|].
    unfold hdrfacts. split.
    - intros NZ. destruct (GZN _ z ds HIN Hs') as [G0|(_ & N1 & N2)]; [contradiction|].
      split; [exact N1|]. split; [exact N2|]. exact (GZX _ z ds HIN Hs' NZ).
    - intros _. exact (byx_A m (d_t d) LA HA (ds_gzhead ds) TR).
  Qed.

  (** every arm but 27 in the x form: the B form (arm 13 is proved at the P form only, [LIFT_A13]) *)
  Theorem LIFT_A : forall zsd zsi k, (k < 28)%N -> k <> 27%N -> k <> 13%N ->
    @arm_stmtAx rc RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI glob_shzA exit_kitA k ->
    @ArmBudA2.arm_stmtAxB rc RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI glob_shzA exit_kitA k.
  Proof.
    intros zsd zsi k Hk H27 H13 AX.
    destruct (BudConcA.bud_ndA k) eqn:ND;
      [exact (ArmBudA2.arm_stmtAxB_of0 _ _ _ _ _ _ _ _ _ _ _ k AX (BudConcA.bud_keep_ndA RESV zsd zsi k ND)
                (BlkConcA.blk_keep_ndA RESV zsd zsi k ND))|].
    (* set-dictionary: the budget needs no stream fact, dblk's row does *)
    destruct (N.eqb_spec k 6) as [->|N6].
    { exact (ArmBudA2.arm_stmtAxB_of _ _ _ _ _ _ _ _ _ _ _ PSd 6%N MPS_A AX
               (fun d s B HB DI _ BD => BudConcA.bud_keep_dfA RESV zsd zsi 6%N eq_refl d s B HB DI I BD)
               (BlkConcA.blk_keep_setdictA RESV zsd zsi)). }
    destruct (BudConcA.bud_dfA k) eqn:DF.
    { assert (BDF : BlkConcA.blk_dfA k = true).
      { clear AX. destruct k as [|p]; [discriminate DF|].
        repeat (destruct p as [p|p|]; try discriminate DF); first [reflexivity | exfalso; apply N6; reflexivity]. }
      exact (ArmBudA2.arm_stmtAxB_of0 _ _ _ _ _ _ _ _ _ _ _ k AX (BudConcA.bud_keep_dfA RESV zsd zsi k DF)
               (BlkConcA.blk_keep_dfA RESV zsd zsi k BDF)). }
    assert (K : k = 4%N \/ k = 10%N).
    { assert (E : exists n, k = N.of_nat n /\ (n < 28)%nat) by (exists (N.to_nat k); split; [rewrite N2Nat.id; reflexivity| lia]).
      destruct E as [n [-> Hn]]. clear AX.
      do 28 (destruct n as [|n];
             [first [discriminate ND | discriminate DF | left; reflexivity | right; reflexivity | exfalso; apply H13; reflexivity
                    | exfalso; apply H27; reflexivity]|]).
      exfalso. lia. }
    destruct K as [-> | ->].
    - exact (ArmBudA2.arm_stmtAxB_of _ _ _ _ _ _ _ _ _ _ _ PSd 4%N MPS_A AX (BudConcA.bud_keep_paramsA RESV zsd zsi)
               (BlkConcA.blk_keep_paramsA RESV zsd zsi)).
    - exact (ArmBudA2.arm_stmtAxB_of _ _ _ _ _ _ _ _ _ _ _ PSd 10%N MPS_A AX (BudConcA.bud_keep_pushA RESV zsd zsi)
               (BlkConcA.blk_keep_pushA RESV zsd zsi)).
  Qed.

  (** arm 2 (uncompress): its T form gives the TB form (ASpMach.am_step2A) *)
  Theorem LIFT_A2 : forall zsd zsi,
    @arm_stmtAxT rc RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI glob_shzA exit_kitA 2%N ->
    @ArmBudA2.arm_stmtAxTB rc RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI glob_shzA exit_kitA 2%N.
  Proof.
    intros zsd zsi AT.
    exact (ArmBudA2.arm_stmtAxTB_of0 _ _ _ _ _ _ _ _ _ _ _ 2%N AT (BudConcA.bud_keep_ndA RESV zsd zsi 2%N eq_refl)
             (BlkConcA.blk_keep_ndA RESV zsd zsi 2%N eq_refl)).
  Qed.

  (** arm 13 (deflateReset): its P form (A13_resetA.dreset_AP) gives the B form *)
  Theorem LIFT_A13 : forall zsd zsi,
    @ArmBudA.arm_stmtAxP rc RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI glob_shzA exit_kitA 13%N ->
    @ArmBudA2.arm_stmtAxB rc RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI glob_shzA exit_kitA 13%N.
  Proof.
    intros zsd zsi AP.
    exact (ArmBudA2.arm_stmtAxB_ofP _ _ _ _ _ _ _ _ _ _ _ PSd 13%N MPS_A AP
             (BudConcA.bud_keep_13A RESV zsd zsi) (BlkConcA.blk_keep_13A RESV zsd zsi)).
  Qed.

  (** ASpMach.arm_machA's am_stepA field at the instance: the x-form arms (k <> 2, 13, 27) and arm 13's P form *)
  Theorem ARMS_AB : forall zsd zsi,
    (forall k, (k < 28)%N -> k <> 27%N -> k <> 2%N -> k <> 13%N ->
       @arm_stmtAx rc RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI glob_shzA exit_kitA k) ->
    @ArmBudA.arm_stmtAxP rc RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI glob_shzA exit_kitA 13%N ->
    forall k, (k < 28)%N -> k <> 27%N -> k <> 2%N ->
      @ArmBudA2.arm_stmtAxB rc RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI glob_shzA exit_kitA k.
  Proof.
    intros zsd zsi AX A13 k Hk H27 H2. destruct (N.eq_dec k 13%N) as [->|H13].
    - exact (LIFT_A13 zsd zsi A13).
    - exact (LIFT_A zsd zsi k Hk H27 H13 (AX k Hk H27 H2 H13)).
  Qed.
End LiftA.
