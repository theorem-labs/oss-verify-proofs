(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA RtCellsHeapA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_zallocA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.

Local Ltac clear_nonarith :=
  repeat match goal with
  | H : ?P |- _ =>
      lazymatch type of P with
      | Prop =>
          lazymatch P with
          | (_ <= _)%Z => fail | (_ < _)%Z => fail | (_ >= _)%Z => fail | (_ > _)%Z => fail | @eq Z _ _ => fail
          | (_ <= _)%nat => fail | (_ < _)%nat => fail | @eq nat _ _ => fail | (_ <= _)%N => fail | (_ < _)%N => fail | @eq N _ _ => fail
          | _ /\ _ => fail | _ \/ _ => fail | ~ _ => fail | (_ <> _) => fail
          | _ => clear H
          end
      end
  end.

Local Ltac clear_disj :=
  repeat match goal with
  | H : _ \/ _ |- _ => clear H
  | H : ~ _ |- _ => clear H
  end.
Local Ltac clear_disj_but K :=
  repeat match goal with
  | H : _ \/ _ |- _ => tryif constr_eq H K then fail else clear H
  | H : ~ _ |- _ => tryif constr_eq H K then fail else clear H
  end.
Local Ltac lia_dj :=
  first [ (clear_disj; lia)
        | match goal with
          | K : _ \/ _ |- _ => clear_disj_but K; lia
          | K : ~ _ |- _ => clear_disj_but K; lia
          end
        | lia ].
Local Ltac zlia := clear_nonarith; Z.div_mod_to_equations; lia_dj.

Local Definition djh (P : Prop) : Prop := P.
Local Ltac hide_disj := repeat match goal with H : _ \/ _ |- _ => let T := type of H in change (djh T) in H end.
Local Ltac unhide_disj := repeat match goal with H : djh _ |- _ => unfold djh in H end.

Local Ltac split_or H :=
  lazymatch type of H with
  | _ \/ _ => let H2 := fresh "HH" in destruct H as [H|H2]; [| split_or H2]
  | False => destruct H
  | _ => idtac
  end.

Local Ltac notin_fr :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia_dj; zlia);
  rewrite ?Z.shiftr_div_pow2 in HH by lia_dj;
  split_or HH; zlia.

Lemma zdw_div_bounds : forall a b : Z, 0 < b -> 0 <= a - b * (a / b) < b.
Proof. intros a b Hb. pose proof (Z.mod_pos_bound a b Hb) as H1. rewrite Z.mod_eq in H1 by lia. exact H1. Qed.
Local Ltac dm_pose a b :=
  lazymatch goal with
  | _ : 0 <= a - b * (a / b) < b |- _ => fail
  | _ => pose proof (zdw_div_bounds a b ltac:(reflexivity))
  end.
Local Ltac dm_in H := repeat match type of H with context [?a / ?b] => dm_pose a b end.
Local Ltac dm_goal := repeat match goal with |- context [?a / ?b] => dm_pose a b end.

Local Ltac notin_pre :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia_dj; clear_nonarith; dm_goal;
                              first [ (clear_disj; lia) | (Z.div_mod_to_equations; lia_dj) ]);
  rewrite ?Z.shiftr_div_pow2 in HH by lia_dj;
  split_or HH.
Local Ltac notin_case K1 K2 :=
  clear_nonarith; match goal with H : _ |- _ => dm_in H end;
  first [ (clear_disj_but K1; lia) | (clear_disj_but K2; lia) | (clear_disj; lia) | (Z.div_mod_to_equations; lia_dj) ].

Local Ltac notin_frh2 K1 K2 :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia_dj; clear_nonarith; dm_goal;
                              first [ (clear_disj; lia) | (Z.div_mod_to_equations; lia_dj) ]);
  rewrite ?Z.shiftr_div_pow2 in HH by lia_dj;
  split_or HH; clear_nonarith; dm_in HH;
  first [ (clear_disj_but K1; lia) | (clear_disj_but K2; lia) | (clear_disj; lia) | (Z.div_mod_to_equations; lia_dj) ].

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).
Local Notation FKB c A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) A n).

Section ZsiteKitSAU.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Lemma implMDA_getD : forall {A} RNG (f : DS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj A) (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (f d d) s Q ms -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.getD f d) s Q ms.
  Proof.
    intros A RNG f d s Q ms H. unfold bindD, getD.
    eapply (implMDA_bind RNG _ _ s (fun a s' RNG' ms' => a = (d, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  Lemma implMDA_retD : forall {A} RNG (a : A) (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG (Q (a, d) s RNG) ms -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a d) s Q ms.
  Proof. intros A RNG a d s Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD. apply implMDA_ret. exact H. Qed.

  Lemma implMDA_modify_ret : forall {B} RNG (f : DS -> DS) (b : B) (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG (Q (b, f d) s RNG) ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) (fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B RNG f b d s Q ms H. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. apply implMDA_ret. exact H.
  Qed.

  Lemma implMDA_liftP_bind : forall {A B} RNG (ma : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA A) (f : A -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj B)
      (d : DS) s (Q1 : A -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop) Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG ma s Q1 ms ->
    (forall a s' RNG' ms', Q1 a s' RNG' ms' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG' (f a d) s' Q ms') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.liftP ma) f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD, liftP.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => snd p = d /\ Q1 (fst p) s' RNG' ms')).
    - eapply implMDA_bind; [exact H|]. intros a s' RNG' ms' HQ. apply implMDA_ret. apply evtF_done.
      split; [reflexivity| exact HQ].
    - intros [a d'] s' RNG' ms' [E HQ]. cbn [fst snd] in E, HQ |- *. subst d'. apply K. exact HQ.
  Qed.
End ZsiteKitSAU.


Section ZallocA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).

  Hypothesis MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  Definition zgrantA (d : DS) (p : aptrA) (t : Z) : DS :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_arena_calls (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_live (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_arena d ((p, t) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_live d + t)) (N.succ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena_calls d)).

  Definition dsl_zalloc_postA (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (ra : word) (L : alayout) (sp vA n : Z) (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (d : DS) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (LB : list ablock) (lo : Z) (m : mem)
      (r : bool * DS) (s' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so s
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.zpresA AI LB sp vA m m'
      /\ match r with
         | (true, d') => exists (p : aptrA) (A : Z),
             d' = zgrantA d p (16 + n) /\ a0 = Z_to_bv 64 (A + 16)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_range A (16 + n) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_live v + (16 + n) <= 4194304
             /\ AHEAPa L RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m s') (HB p A (16 + n) :: LB) m'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' A [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_arena v)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (16 + n));
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' vA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_arena v A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_live v + (16 + n)))
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG' A (16 + n)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (16 + n + 7))
         | (false, d') => 4194304 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_live v + (16 + n) /\ d' = d /\ a0 = Z_to_bv 64 0 /\ s' = s
             /\ AHEAPa L RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m s') LB m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' vA v
         end.


  Lemma dsl_zalloc_after_memsetA : forall
      (RNG : footprint)
      (L : alayout)
      (sp vA n lo : Z)
      (v : vmc)
      (d : DS)
      (s : PStateA)
      (LB : list ablock)
      (m : mem)
      (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (m0 : mem)
      (WF : vmc_wf v)
      (AL : vA mod 8 = 0)
      (LIVE : mv_live v = d_live d)
      (LR : 0 <= mv_live v <= 4194304)
      (NR : 0 <= n <= 65536)
      (HA : AHEAPa L RNG (psa_m s) LB m)
      (cV FA fn : Z)
      (INV : In (FKB cV FA fn) LB)
      (FAV : FA <= vA)
      (VFA : vA + 648 <= FA + fn)
      (VR : amem_rng vA 648)
      (MI : mem_inv psegsAUS m0)
      (LOA : ATOP + 4096 <= lo)
      (LOS : lo <= sp - (64 + 4096))
      (SP16 : sp mod 16 = 0)
      (STOP : sp <= ABase.al_top L)
      (U2 : In [ABase.AMALLOC_PC; A_ZALLOC_RA] (ABase.al_U L))
      (U1 : In [ABase.AMALLOC_PC] (ABase.al_U L))
      (RV : AMalloc_iface.aresv_ok L RESV)
      (RT : RtCellsA.rt_cellsA m)
      (SV : Z)
      (SZS : stk_shz0 psegsAUS m sp (64 + 4096))
      (FSTK : rng RNG lo (ABase.al_top L - lo))
      (FIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo))
      (FV : rng RNG vA 648)
      (FVS : rng RNG SV 81)
      (TOP47 : ABase.al_top L <= 2 ^ 47)
      (FB : AddrAUS.img_hi <= FA /\ 0 <= fn /\ FA + fn <= ATOP)
      (R1 : 0 <= mv_live v < 2 ^ 64)
      (R2 : 0 <= mv_arena v < 2 ^ 64)
      (LO0 : 0 <= lo)
      (SPR : 0 <= sp <= 2 ^ 47)
      (SPI : AddrAUS.img_hi + 4096 <= sp - 4160)
      (SHB0 : shbase_ok Segs6a.s6a_segs m)
      (N81 : nshz vA 648 = 81%nat)
      (SZV0 : shz0 psegsAUS m vA 648)
      (VB47 : vA + 648 <= 2 ^ 47)
      (SV0 : 0 <= SV)
      (SVS : SV + 81 <= lo)
      (SVV : SV + 81 <= vA \/ vA + 648 <= SV)
      (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81)
      (ESV : id (SV = Z.shiftr vA 3 + SHB))
      (MU : munch [(sp + -64, sp)] m m0)
      (WM : wmono psegsAUS m m0)
      (NOK : (Z.to_N n <= 65536)%N)
      (RFR0 : rng RNG (sp + -64) 64)
      (ST : stk psegsAUS m0 lo (sp + -64))
      (junk : list byte)
      (RD : ov_read_bytes psegsAUS m0 (wa (SV + 23)) 1 = Some [Z_to_bv 8 0])
      (LOK : (Z.to_N (d_live d) + (16 + Z.to_N n) <= 4194304)%N)
      (LOK2 : mv_live v + (16 + n) <= 4194304)
      (p : aptrA)
      (s' : PStateA)
      (RNG' : footprint)
      (SOE : psa_so s' = psa_so s)
      (LE : ITreeAU2.fp_le RNG RNG')
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (m2 : mem)
      (MI2 : mem_inv psegsAUS m2)
      (ST2 : stk psegsAUS m2 lo (sp + -64))
      (HPR : AMalloc_iface.aheap_pres CI LB (sp + -64) m0 m2)
      (A : Z)
      (junk2 : list byte)
      (BR : ABase.ablock_range A (16 + n))
      (HA2 : AHEAPa L RNG' (fst (psa_m s', Some p)) (HB p A (16 + n) :: LB) m2)
      (BLK : rw_cells psegsAUS m2 A [CB (Z.to_nat (16 + n)) junk2])
      (RA : rng RNG' A (16 + n))
      (RAS : rng RNG' (AsanEmbed.shad A) (AsanEmbed.shlen (16 + n + 7)))
      (BK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk A (A + (16 + n)))
      (BN0 : 0 <= 16 + n)
      (BTOP : A + (16 + n) <= ATOP)
      (BM16 : A mod 16 = 0)
      (A0e : AddrAUS.img_hi <= A)
      (ABS : ABase.ablock_shadow m2 A (16 + n))
      (WRB : wr_at psegsAUS m2 A (16 + n))
      (RLO RHI : Z)
      (RL0 : RLO mod 4096 = 0)
      (RH0 : RHI mod 4096 = 0)
      (RLA : RLO + 64 <= A)
      (RHA : A + (16 + n) + 64 <= RHI)
      (RRW : rng RNG' (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)))
      (WRW : wr_at psegsAUS m2 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)))
      (NEV : HB p A (16 + n) <> FKB cV FA fn)
      (DJV : A + (16 + n) <= FA \/ FA + fn <= A)
      (BV : vA + 648 <= A \/ A + (16 + n) <= vA)
      (V2 : VAT psegsAUS m2 vA v)
      (FR2 : rw_cells psegsAUS m2 (sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
      (SZV2 : u8ro psegsAUS m2 SV (repeat (Z_to_bv 8 0) 81))
      (SZW2 : u8ro psegsAUS m2 (shadow_of (sp - 4160)) (repeat (Z_to_bv 8 0) (nshz (sp - 4160) 4096)))
      (MAPA : MemRel.mapped m2 A (16 + n))
      (A8 : A mod 8 = 0)
      (SHZA : shz psegsAUS m2 A (16 + n))
      (AWIN : Callee6a.asan_win m2 A (16 + n))
      (RT2 : RtCellsA.rt_cellsA m2)
      (SZW2' : stk_shz0 psegsAUS m2 (sp + -64) 4096)
      (MAPS : MemRel.mapped m2 (sp + -64 - 4096) 4096)
      (FIMG2 : rng RNG' AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo))
      (FSTK2 : rng RNG' lo (ABase.al_top L - lo))
      (FV2 : rng RNG' vA 648)
      (FVS2 : rng RNG' SV 81)
      (RSW : rng RNG' (sp + -64 - 4096) 4096)
      (WSR : CalleeF6a.win_shad_rng RNG' A (16 + n))
      (ms' : machine_state)
      (POST : CalleeF6a.asan_memsetF_post (Z_to_bv 64 (AddrAUS.f_dsl_zalloc + 0xac)) (Z_to_bv 64 (sp + -64)) x3 (Z_to_bv 64 RATP_A) (Z_to_bv 64 (vA + 184)) (Z_to_bv 64 A) (Z_to_bv 64 (n + 16)) (Z_to_bv 64 vA) (Z_to_bv 64 (SV + 23)) (Z_to_bv 64 SHB) x22 x23 x24 x25 x26 x27 F fc m2 A 0 (16 + n) ms'),
      evtF psegsAUS RNG' (fun ms'0 : machine_state => ITreeAU2.fp_le RNG RNG' /\ dsl_zalloc_postA x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 L sp vA n v d s LB lo m (true, sd_arena_calls (sd_live (sd_arena d ((p, 16 + n) :: d_arena d)) (d_live d + (16 + n))) (N.succ (d_arena_calls d))) s' RNG' ms'0) ms'.
  Proof.
    intros RNG L sp vA n lo v d s LB m F fc x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m0 WF AL LIVE LR NR HA cV FA fn INV FAV VFA VR MI LOA LOS SP16 STOP U2 U1 RV RT SV SZS FSTK FIMG FV FVS TOP47 FB R1 R2 LO0 SPR SPI SHB0 N81 SZV0 VB47 SV0 SVS SVV HN81 ESV MU WM NOK RFR0 ST junk RD LOK LOK2 p s' RNG' SOE LE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 MI2 ST2 HPR A junk2 BR HA2 BLK RA RAS BK BN0 BTOP BM16 A0e ABS WRB RLO RHI RL0 RH0 RLA RHA RRW WRW NEV DJV BV V2 FR2 SZV2 SZW2 MAPA A8 SHZA AWIN RT2 SZW2' MAPS FIMG2 FSTK2 FV2 FVS2 RSW WSR ms' POST.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold amem_rng, HIGHMEM_LO, SHB in VR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
      destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FL & AG & SZ3 & GR & MI3).
      subst ms'.
      change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs) with (seg_rom psegsAUS).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in SZ3, MI3.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia_dj| reflexivity]) end.
      rewrite unsigned_lit in AG, SZ3 by lia_dj.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in AG, SZ3.
      unfold stk_shz0, shz0 in SZ3. replace (sp + -64 - 4096) with (sp - 4160) in SZ3 by lia_dj.

      assert (SVB : SV + 81 <= A \/ A + (16 + n) <= SV).
      { unfold id in ESV. rewrite ESV. unfold SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
        zlia. }
      assert (SVSS : SV + 81 <= (sp - 4160) / 2 ^ 3 + 2147450880).
      { unfold id in ESV. rewrite ESV. unfold SHB. rewrite !Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
        zlia. }
      assert (V3 : VAT psegsAUS m3 vA v).
      { unfold VAT in V2 |- *. eapply rw_cells_agree; [exact V2| exact AG|].
        intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx.
        notin_pre. notin_case BV VR. notin_case BV VR. notin_case BV VR. }
      lazymatch type of FR2 with rw_cells _ _ _ ?cs =>
        assert (FR3 : rw_cells psegsAUS m3 (sp + -64) cs)
          by (eapply rw_cells_agree; [exact FR2| exact AG|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; notin_frh2 BV VR) end.
      assert (SZV3 : u8ro psegsAUS m3 SV (repeat (Z_to_bv 8 0) 81)).
      { unfold u8ro in SZV2 |- *. eapply bytes_at_agree; [exact SZV2| exact AG|]. intros i Hi. rewrite repeat_length in Hi.
        notin_pre. notin_case SVB VR. notin_case SVB VR. notin_case SVB VR. }
      assert (SAZ2 : u8ro psegsAUS m2 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)).
      { unfold u8ro, bytes_at.
        split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia_dj; zlia|].
        split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia_dj; zlia|].
        intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia_dj.
        pose proof (ABS (Z.of_nat i) ltac:(lia_dj) ltac:(lia_dj)) as E.
        replace (8 * Z.of_nat i + 8 <=? 16 + n) with true in E by (symmetry; apply Z.leb_le; lia_dj).
        unfold mrd.
        replace (wa (Z.shiftr A 3 + SHB + Z.of_nat i)) with (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A + Z.of_nat i))
          by (f_equal; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia_dj).
        rewrite E. reflexivity. }
      assert (SAZ3 : u8ro psegsAUS m3 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)).
      { unfold u8ro in SAZ2 |- *. eapply bytes_at_agree; [exact SAZ2| exact AG|]. intros i Hi. rewrite repeat_length in Hi.
        notin_pre. notin_case BK VR. notin_case BK VR. notin_case BK VR. }
      assert (ST3 : stk psegsAUS m3 lo (sp + -64)).
      { destruct ST2 as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
        destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia_dj; lia_dj).
        assert (NN : m3 (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
        split.
        - unfold wview. destruct (m3 (wa a)) eqn:E; [discriminate| contradiction].
        - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia_dj; lia_dj).
          destruct (m3 (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
      pose proof (wr_at_transport psegsAUS m2 m3 A (16 + n) WRB (wmono_grow psegsAUS m2 m3 GR)) as WRB3.
      pose proof (filled_cells m3 A (16 + n) FL WRB3 ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj)) as FLC.
      destruct (zero_block_splitA m3 A n ltac:(lia_dj) FLC) as [BH BP].
      clear V2 FR2 SZV2 SAZ2 ST2 MAPA SHZA AWIN SZW2' MAPS RSW WSR WRB WRB3 FLC FL BLK RT2 MI2 FIMG2.
      pose proof (munch_refl [(A, A + 16); (vA + 176, vA + 192); (sp + -64, sp)] m3) as MU2.
      pose proof (wmono_refl psegsAUS m3) as WM2.

      assert (SAB : Z.shiftr A 3 + SHB + 2 <= A \/ A + (16 + n) <= Z.shiftr A 3 + SHB).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia. }
      assert (SAV : Z.shiftr A 3 + SHB + 2 <= vA \/ vA + 648 <= Z.shiftr A 3 + SHB).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia. }
      assert (SAS : Z.shiftr A 3 + SHB + 2 <= SV \/ SV + 81 <= Z.shiftr A 3 + SHB).
      { unfold id in ESV. rewrite ESV. unfold SHB. rewrite !Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
        zlia. }
      assert (SAL : 0 <= Z.shiftr A 3 + SHB /\ Z.shiftr A 3 + SHB + 2 <= lo).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia. }

      assert (SVAB : (A + (16 + n) <= SV /\ A + (16 + n) <= Z.shiftr A 3 + SHB) \/ (SV + 81 <= A /\ Z.shiftr A 3 + SHB + 2 <= A)).
      { destruct BK as [[B1 B2]|[B1 B2]]; [left|right]; unfold id in ESV; rewrite ESV; unfold SHB;
          rewrite !Z.shiftr_div_pow2 by lia_dj; change (2 ^ 3) with 8; zlia. }
      assert (RSA : rng RNG' (Z.shiftr A 3 + SHB) 2).
      { eapply rng_sub; [exact RAS| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB;
          rewrite !Z.shiftr_div_pow2 by lia_dj; change (2 ^ 3) with 8; zlia. }
      assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
      set (SA := Z.shiftr A 3 + SHB) in *. assert (ESA : id (SA = Z.shiftr A 3 + SHB)) by reflexivity. clearbody SA.

      lazymatch type of SZ3 with ?T => change (id T) in SZ3 end.
      lazymatch type of SZW2 with ?T => change (id T) in SZW2 end.
      assert (A0 : AddrAUS.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia_dj).
      clear VR BK DJV SAS.
      hide BV. hide SVB. hide SAB. hide SVV. hide SVAB. hide SAV.
      vat_open V3.

      zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land15_mod16 A) by lia_dj. brF_f K. clear K.

      (zstep; zstep; zstep; vsh vA 176 SV ESV; shz_rd SZV3 22;
      zstep; zstep; if_false).

      (zstep; zstep; replace (Z.shiftr A 3 + SHB) with SA by (unfold id in ESA; rewrite ESA; reflexivity);
      shz_rd SAZ3 0; fix0; zstep; zstep; if_false).

      hide SZV3. hide SAZ3.
      zstep. zstep. (unhide BV; zstep; hide BV).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SAZ4 : u8ro psegsAUS mc SA (repeat (Z_to_bv 8 0) 2))
          by (unfold id in SAZ3, SAB, SAV; unfold u8ro in SAZ3 |- *; eapply bytes_at_munch; [exact SAZ3| exact MU2|];
              intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
              first [ (clear - Hi SAB NR; lia) | (clear - Hi SAV; lia) | (clear - Hi SAL LOS; lia) | lia_dj ]) end.

      (zstep; zstep; shr3_lit A 8; replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (unfold id in ESA; rewrite ESA; ring);
      shz_rd SAZ4 1; zstep; zstep; if_false).
      clear SAZ3 SAZ4 SAB.

      (unhide BV; zstep). (zstep; hide BV).

      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZV4 : u8ro psegsAUS mc SV (repeat (Z_to_bv 8 0) 81))
          by (unfold id in SZV3, SVB, SVV; unfold u8ro in SZV3 |- *; eapply bytes_at_munch; [exact SZV3| exact MU2|];
              intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
              first [ (clear - Hi SVB NR; lia) | (clear - Hi SVV; lia) | (clear - Hi SVS LOS; lia) | lia_dj ]) end.
      (shz_rd SZV4 23; zstep; zstep; if_false).
      clear SZV4.

      (zstep; zstep; zstep; unhide BV; zstep; hide BV).

      zstep. brF_f K. clear K.

      zstep. zstep.

      assert (RFR : rng RNG' (sp + -64) 64) by (eapply rng_sub; [exact FSTK2| lia_dj| lia_dj]).
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      unhide BV. unhide SVB. unhide SVV. unfold id in SZ3, SZW2.

      apply evtF_done. split; [exact LE|].
      unfold dsl_zalloc_postA. do 16 eexists.
      split; [reflexivity|]. split; [exact MI3|]. split; [exact ST3|]. split; [exact SOE|].
      lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA ?mf /\ _ =>
        assert (HA3 : AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) m3);
        [ refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m2 m3
                    (fr_ivs ((A, 16 + n) :: stk_out (sp + -64) 4096)) HA2 (agree_out_munch _ _ _ AG) (wmono_grow psegsAUS _ _ GR) _);
          cbn [fr_ivs stk_out fst snd];
          constructor; [right; left; exists (HB p A (16 + n)); split; [left; reflexivity| cbn; lia_dj]|];
          constructor; [left; left; cbn [fst snd]; lia_dj|];
          constructor; [|constructor];
          right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
          rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia_dj; change (2 ^ 3) with 8; zlia);
          rewrite !Z.shiftr_div_pow2 by lia_dj; change (2 ^ 3) with 8; zlia
        | assert (HAf : AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) mf)
            by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m3 mf
                          [(A, A + 16); (vA + 176, vA + 192); (sp + -64, sp)] HA3 MU2 WM2 _);
                constructor; [right; left; exists (HB p A (16 + n)); split; [left; reflexivity| cbn; lia_dj]|];
                constructor; [left; right; right; exists cV, FA, fn; split; [right; exact INV| cbn [fst snd]; lia_dj]|];
                constructor; [left; left; cbn [fst snd]; lia_dj| constructor]) ] end.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].
      split; [unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV;
              unfold id in SZV3; unfold u8ro in SZV3 |- *; eapply bytes_at_munch; [exact SZV3| exact MU2|];
              intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
              first [ (clear - Hi SVB NR; lia) | (clear - Hi SVV; lia) | (clear - Hi SVS LOS; lia) | lia_dj ]|].
      split.
      {
        intros a Ha HC NV. clear BV SVB SVV.
        pose proof (client_lo AI _ _ _ _ _ _ _ HA HC) as HS.
        assert (HC' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -64) a)
          by (destruct HC as [H|H]; [left; lia_dj| right; exact H]).
        destruct (HPR a Ha HC') as [E2 W2].
        assert (NB : ~ (A <= a < A + (16 + n)))
          by (intros HB'; exact (blk_not_client AI _ _ _ _ _ _ _ _ sp a HA2 HB' ltac:(lia_dj) HC)).
        assert (E01 : m0 (wa a) = m (wa a)) by (apply MU; rewrite wa_unsigned by lia_dj; cbn [outside]; split; [lia_dj| exact I]).
        assert (E23 : m3 (wa a) = m2 (wa a)).
        { destruct (Z_lt_le_dec a (shadow_of (sp - 4160))) as [L1|L1];
            [| destruct (Z_lt_le_dec a (shadow_of (sp - 4160) + Z.of_nat (nshz (sp - 4160) 4096))) as [L2|L2]].
          - apply AG. rewrite wa_unsigned by lia_dj. cbn [stk_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
            replace (sp + -64 - 4096) with (sp - 4160) by lia_dj. intros [HH|[HH|[HH|[]]]]; lia_dj.
          - eapply zero_window_eq; [exact SZW2| exact SZ3| lia_dj| | lia_dj].
            unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia.
          - apply AG. rewrite wa_unsigned by lia_dj. cbn [stk_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
            replace (sp + -64 - 4096) with (sp - 4160) by lia_dj. intros [HH|[HH|[HH|[]]]]; lia_dj. }
        lazymatch goal with MUf : munch _ m3 ?mf |- ?mf' (wa a) = m (wa a) /\ _ =>
          assert (E3f : mf (wa a) = m3 (wa a))
            by (apply MUf; rewrite wa_unsigned by lia_dj; cbn [outside]; repeat split; try exact I;
                first [ (clear - NB NR; lia) | (clear - NV; lia) | (clear - HS LOA LOS; lia)
                      | (clear_disj_but NB; lia) | (clear_disj_but NV; lia) | (clear_disj_but HS; lia) | lia_dj ]) end.
        split; [rewrite E3f, E23, E2, E01; reflexivity|].
        intros W0. apply WM2. apply (wmono_grow psegsAUS _ _ GR). apply W2. apply WM. exact W0. }
      exists p, A. split; [reflexivity|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK2|]. split; [exact HAf|].
      split.
      { apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS _ A
                        [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n))]
                        [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
        split; [replace (16 + n) with (n + 16) by lia_dj; exact BH|].
        cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia_dj. exact BP. }
      split; [vat_close; replace (mv_live v + (16 + n)) with (mv_live v + (n + 16)) by lia_dj; exact V3|].
      split; [exact RA| exact RAS].
  Qed.

  Lemma dsl_zalloc_specA : forall (RNG : footprint) (L : alayout) (sp vA n lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAUS m vA v -> vmc_wf v -> vA mod 8 = 0 -> mv_live v = d_live d -> 0 <= mv_live v <= 4194304 ->
    0 <= n <= 65536 ->
    AHEAPa L RNG (psa_m s) LB m -> v_in_fake LB vA -> amem_rng vA VSIZE ->
    mem_inv psegsAUS m -> stk psegsAUS m lo sp -> ATOP + 4096 <= lo -> lo <= sp - ZALLOC_STACK_A -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; A_ZALLOC_RA] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> shz0 psegsAUS m vA VSIZE -> stk_shz0 psegsAUS m sp ZALLOC_STACK_A ->

    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG'
         /\ dsl_zalloc_postA
              x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 L sp vA n v d s LB lo m r s' RNG' ms')
      (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_ZALLOC) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31.
    intros V WF AL LIVE LR NR HA VF VR MI ST LOA LOS SP16 STOP U2 U1 RV RT SZV SZS FSTK FIMG FV FVS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct VF as (cV & FA & fn & INV & FAV & VFA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INV) as FB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FB.
    unfold ZALLOC_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK, VSIZE in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FB.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).

    assert (SPR : 0 <= sp <= 2 ^ 47) by lia_dj.
    assert (SPI : AddrAUS.img_hi + 4096 <= sp - 4160) by lia_dj.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.

    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (zlia). reflexivity. }
    pose proof SZV as SZV0.
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    rewrite N81 in FVS. unfold shadow_of in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in VR; lia_dj).
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia_dj; zlia).
    assert (SVS : Z.shiftr vA 3 + SHB + 81 <= lo).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia. }
    assert (SVV : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
      zlia. }
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply implMDA_getD.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia_dj. cbn in NBIG. lia_dj. }
    apply implMDA_prefix.
    vat_open V. unfold A_DSL_ZALLOC.

    assert (RFR0 : rng RNG (sp + -64) 64) by (eapply rng_sub; [exact FSTK| lia_dj| lia_dj]).
    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.

    zstep. zstep. brF_f K. clear K.

    zstep. zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land7_mod8 vA) by lia_dj. brF_f K. clear K.

    zstep. zstep. zstep. zstep. zstep. zstep.

    vsh vA 184 SV ESV. shz_rd SZV 23.
    zstep. zstep. if_false.

    zstep. zstep. zstep. zstep. zstep.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (HA1 : AHEAPa L RNG (psa_m s) LB m1)
        by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m m1 [(sp + -64, sp)] HA MU WM _);
            constructor; [|constructor]; cbn [fst snd]; left; left; lia_dj) end.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    -
      assert (LB2 : 4194304 < mv_live v + (16 + n))
        by (apply N2Z.inj_lt in LBIG; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia_dj; cbn in LBIG; lia_dj).
      brF_f K. clear K.
      apply evtF_done. cbv beta iota. apply implMDA_retD.

      zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl|].
      unfold dsl_zalloc_postA. do 16 eexists.
      split; [reflexivity|]. split; [exact MI|]. split; [exact ST|]. split; [reflexivity|].
      lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA ?mf /\ _ =>
        assert (HAf : AHEAPa L RNG (psa_m s) LB mf)
          by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m mf [(sp + -64, sp)] HA MU WM _);
              constructor; [|constructor]; cbn [fst snd]; left; left; lia_dj) end.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].
      split; [unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV|].
      split.
      { intros a Ha HC _. destruct (client_lo AI _ _ _ _ _ _ _ HA HC) as [HS|HS].
        - split; [apply MU; rewrite wa_unsigned by lia_dj; cbn; split; [lia_dj| exact I]| apply WM].
        - split; [apply MU; rewrite wa_unsigned by lia_dj; cbn; split; [lia_dj| exact I]| apply WM]. }
      split; [exact LB2|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HAf|]. vat_close. exact V.
    -
      assert (LOK2 : mv_live v + (16 + n) <= 4194304)
        by (apply N2Z.inj_le in LOK; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia_dj; cbn in LOK; lia_dj).
      brF_t K. clear K.

      zstep. zstep. zstep.
      apply evtF_done. cbv beta iota.
      replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by lia_dj.
      clear GOT SHV.

      lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        assert (SZW1 : shz0 psegsAUS m1 (sp - 4160) 4096)
          by (unfold stk_shz0 in SZS;
              pose proof (shz0_sub psegsAUS m (sp - (64 + 4096)) (64 + 4096) (sp - 4160) 4096 ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj) SZS) as W0;
              unfold shz0, u8ro in W0 |- *; eapply bytes_at_munch; [exact W0| exact MU|];
              intros i Hi; rewrite repeat_length in Hi; cbn [outside]; split; [|exact I];
              unfold shadow_of, SHB, nshz in *; rewrite !Z.shiftr_div_pow2 in * by lia_dj;
              change (2 ^ 3) with 8 in *; zlia) end.

      lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        eapply (implMDA_liftP_bind RNG (amallocD RESV (16 + n)) _ d s
                  (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                     match r with
                     | Some p => psa_so s' = psa_so s
                         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                              (Z_to_bv 64 A_ZALLOC_RA) (Z_to_bv 64 (sp + -64)) x3 (Z_to_bv 64 RATP_A)
                              (Z_to_bv 64 (vA + 184)) x9 (Z_to_bv 64 (n + 16)) (Z_to_bv 64 vA) (Z_to_bv 64 (SV + 23))
                              (Z_to_bv 64 SHB) x22 x23 x24 x25 x26 x27 F fc (psa_m s) LB (16 + n) lo m1 (psa_m s', Some p) RNG' ms'
                     | None => False
                     end)) end.
      { apply implMDA_amalloc.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono.
        - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_malloc AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB (16 + n) lo [] RESV);
            rewrite ?unsigned_lit by (unfold A_ZALLOC_RA; lia_dj);
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX, A_ZALLOC_RA,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
          all: first [ exact HA1 | exact MI | exact ST | exact RV | reflexivity | (f_equal; lia_dj)
                     | (apply aunw_low; rewrite ?unsigned_lit by lia_dj; [lia_dj| lia_dj| exact U2| exact U1| exact FSTK])
                     | (eapply rng_sub; [exact FSTK| lia_dj| lia_dj])
                     | (zlia) | lia_dj ].
        - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }

      intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
      destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                       & EMS & MI2 & ST2 & HPR & RR).
      subst ms'. cbn [snd] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
      cbv beta iota. apply implMDA_modify_ret.
      change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs) with (seg_rom psegsAUS).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in MI2, ST2, BLK.
      replace (ret_pc (Z_to_bv 64 A_ZALLOC_RA)) with (Z_to_bv 64 A_ZALLOC_RA)
        by (symmetry; apply ret_pc_even; [unfold A_ZALLOC_RA; lia_dj| reflexivity]).
      unfold A_ZALLOC_RA.
      rewrite unsigned_lit in HPR, ST2 by lia_dj.
      pose proof BR as (BK & BN0 & BTOP & BM16).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.

      assert (A0e : AddrAUS.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia_dj).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
        as (_ & _ & _ & _ & ABS & WRB & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in WRB, WRW.
      assert (NEV : HB p A (16 + n) <> FKB cV FA fn) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2
                    (or_introl eq_refl) (or_intror INV) NEV) as DJV.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJV.
      assert (BV : vA + 648 <= A \/ A + (16 + n) <= vA) by lia_dj.
      unfold amem_rng, HIGHMEM_LO, SHB in VR.

      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -64) x ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m0 m2 x)
        by (intros x Hx HC; destruct (HPR x Hx HC) as [E W]; apply rd_keep_eq; [exact E| exact W]).
      assert (V0 : VAT psegsAUS m0 vA v) by (vat_close; exact V). clear V.
      assert (V2 : VAT psegsAUS m2 vA v).
      { unfold VAT in V0 |- *. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS m0 m2 vA _ V0).
        intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx. apply KP; [lia_dj|].
        right; right; left. exists (FKB cV FA fn). split; [exact INV| cbn; lia_dj]. }
      lazymatch type of FR with rw_cells _ _ _ ?cs =>
        assert (FR2 : rw_cells psegsAUS m2 (sp + -64) cs)
          by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS m0 m2 _ cs FR);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia_dj| left; lia_dj]) end.
      clear FR.
      assert (SZV2 : u8ro psegsAUS m2 SV (repeat (Z_to_bv 8 0) 81)).
      { unfold u8ro in SZV |- *. apply (bytes_at_keep m0 m2 SV _ SZV). intros i Hi. rewrite repeat_length in Hi.
        refine (proj1 (KP (SV + Z.of_nat i) ltac:(lia_dj) _)).
        right; right; right. exists (8 * (SV + Z.of_nat i - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
        split; [| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.shad_unshad].
        right; right. exists cV, FA, fn. split; [exact INV|].
        unfold id in ESV. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. rewrite ESV. unfold SHB.
        rewrite Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8. zlia. }
      clear SZV.
      assert (SZW2 : u8ro psegsAUS m2 (shadow_of (sp - 4160)) (repeat (Z_to_bv 8 0) (nshz (sp - 4160) 4096))).
      { unfold shz0, u8ro in SZW1 |- *. apply (bytes_at_keep m0 m2 _ _ SZW1). intros i Hi. rewrite repeat_length in Hi.
        refine (proj1 (KP (shadow_of (sp - 4160) + Z.of_nat i) _ _)).
        - unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia_dj. change (2 ^ 3) with 8 in *.
          zlia.
        - right; right; right. exists (8 * (shadow_of (sp - 4160) + Z.of_nat i - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
          split; [| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.shad_unshad].
          left. unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in *.
          rewrite !Z.shiftr_div_pow2 in * by lia_dj. change (2 ^ 3) with 8 in *.
          zlia. }
      clear SZW1 KP V0 HA1.

      hide_disj. zstep. brF_f K. clear K. zstep. zstep. zstep. zstep. unhide_disj.

      pose proof (cells_mapped m2 A _ BLK ltac:(lia_dj)) as MAPA.
      cbn [cells_size csize] in MAPA. rewrite Nat.add_0_r, Z2Nat.id in MAPA by lia_dj.
      assert (A8 : A mod 8 = 0) by (zlia).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any psegsAUS m2 A (16 + n) A (16 + n) ABS
                    ltac:(lia_dj) ltac:(lia_dj) A8 ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj)) as SHZA.
      assert (AWIN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m2 A (16 + n)).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; destruct BK as [[B1 B2]|[B1 B2]]; [left|right]; lia_dj|].
        split; [lia_dj|]. exists RLO, RHI. split; [zlia|]. split; [zlia|].
        split; [lia_dj|]. split; [lia_dj|]. unfold shw. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
        replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
          by (unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia_dj).
        replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
        unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia_dj. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (zlia). zlia. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA2 RT) as RT2.
      assert (SZW2' : stk_shz0 psegsAUS m2 (sp + -64) 4096)
        by (unfold stk_shz0, shz0; replace (sp + -64 - 4096) with (sp - 4160) by lia_dj; exact SZW2).
      pose proof (stk_mapped m2 lo (sp + -64) (sp + -64 - 4096) 4096 ST2 ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj)) as MAPS.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FIMG) as FIMG2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FV) as FV2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FVS) as FVS2.
      assert (RSW : rng RNG' (sp + -64 - 4096) 4096) by (eapply rng_sub; [exact FSTK2| lia_dj| lia_dj]).
      pose proof (win_shad_rng_blk AI _ _ _ _ _ p A (16 + n) A (16 + n) HA2 (or_introl eq_refl) ltac:(lia_dj) ltac:(lia_dj) ltac:(lia_dj)) as WSR.

      hide_disj.
      eapply evtF_cut.
      { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 A 0 (16 + n));
          rewrite ?unsigned_lit by lia_dj;
          change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
        all: first [ assumption | reflexivity | (f_equal; lia) | (intros _; split; assumption) | (intros _; assumption)
                   | (unfold HIGHMEM_LO; lia) | lia ]. }
      intros ms' POST. unhide_disj.
      exact (dsl_zalloc_after_memsetA RNG L sp vA n lo v d s LB m F fc x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m0 WF AL LIVE LR NR HA cV FA fn INV FAV VFA VR MI LOA LOS SP16 STOP U2 U1 RV RT SV SZS FSTK FIMG FV FVS TOP47 FB R1 R2 LO0 SPR SPI SHB0 N81 SZV0 VB47 SV0 SVS SVV HN81 ESV MU WM NOK RFR0 ST junk RD LOK LOK2 p s' RNG' SOE LE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 MI2 ST2 HPR A junk2 BR HA2 BLK RA RAS BK BN0 BTOP BM16 A0e ABS WRB RLO RHI RL0 RH0 RLA RHA RRW WRW NEV DJV BV V2 FR2 SZV2 SZW2 MAPA A8 SHZA AWIN RT2 SZW2' MAPS FIMG2 FSTK2 FV2 FVS2 RSW WSR ms' POST).
  Qed.
End ZallocA.
