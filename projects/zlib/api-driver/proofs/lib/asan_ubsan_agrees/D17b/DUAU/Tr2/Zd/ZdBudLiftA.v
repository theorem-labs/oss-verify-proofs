(*                      (                  ;            's piece       , "not urgent: only the composition (C-INST) needs
   it"       ):                              , a PARTIAL AU TWIN of                                    (the ASan text), made
   by                                        (18 path rewrites, 0 AddrA names; REVIEW-VOCAB x3: ArmBudA / ArmBudA2 (line 34),
   used only by the dropped lifts, and ArmStmtA (line 40): MPS_A destructs AU MemInvA / MemInvAc, whose conjunct order
   (LA LBL errv, VAT, vm_rel, vm_wf, arena_chain, scratch_okA, AHEAPa, librep, ...) is the ASan one, read from
   D17b/DUAU/Tr2/ArmStmtA.v l.228-246) and cut by                    to
   - byx_A (the header table's extra buffers are bytes) and
   - MPS_A : forall F RNG d s m, MemInvA LIB LibRepA.hpA AI glob_shzA F RNG d s m -> PSd d (every def slot's stream has
     its facts), the AU composition's discharge of AU_A06 edition 2's Section hypothesis MPSd (        ) and of the other AU
     rows that lift at PSd (                    the statement is fixed by MPSd).
   LIFT_A, LIFT_A2, LIFT_A13 and ARMS_AB are NOT here: the AU rows lift in-row (ArmBudA.arm_stmtAxB_of in each Pf row), so
   their imports (ArmBudA, ArmBudA2, BudConcA, BlkConcA) are left out too. Every kept line is the relabel's, unchanged. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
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
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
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
End LiftA.
