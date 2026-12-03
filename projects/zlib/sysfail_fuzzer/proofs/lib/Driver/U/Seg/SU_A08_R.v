(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2 dsl_flag_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_stages SU_A08_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation U8PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc.

 
Lemma u32_sim8 : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (A26D.u16D d) + 65536 * fst (A26D.u16D (snd (A26D.u16D d))) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (A26D.u16D (snd (A26D.u16D d)))) (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc c (to_bytes (d_prog d))))
  /\ vm_wf (snd (A26D.u16D (snd (A26D.u16D d)))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d (snd (A26D.u16D (snd (A26D.u16D d)))).
Proof.
  intros hp PAY CFG d c R WF.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp PAY CFG d c R WF) as (U1 & R1 & W1 & K1).
  unfold A26D.u16D. destruct (A26D.u8D d) as [a d1] eqn:E1. cbn [fst snd] in U1, R1, W1, K1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as (U2 & R2 & W2 & K2).
  destruct (A26D.u8D d1) as [b d2] eqn:E2. cbn [fst snd] in U2, R2, W2, K2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp PAY CFG d2 _ R2 W2) as (U3 & R3 & W3 & K3).
  destruct (A26D.u8D d2) as [c3 d3] eqn:E3. cbn [fst snd] in U3, R3, W3, K3.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp PAY CFG d3 _ R3 W3) as (U4 & R4 & W4 & K4).
  destruct (A26D.u8D d3) as [c4 d4] eqn:E4. cbn [fst snd] in U4, R4, W4, K4 |- *.
  rewrite E3. cbn beta iota. rewrite E4. cbn [fst snd].
  pose proof K1 as (P1 & _). pose proof K2 as (P2 & _). pose proof K3 as (P3 & _).
  rewrite P1 in U2. rewrite P2, P1 in U3. rewrite P3, P2, P1 in U4.
  set (P := to_bytes (d_prog d)) in *.
  assert (OB : forall (c0 : vmc), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (mv_frame_end c0) P (mv_pc c0)
                                  = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c0 P, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c0)).
  { intros c0. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u8_val_obyte c0 P),
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u8_pc_obyte c0 P).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte _ _ _); reflexivity. }
  assert (SP2 : forall (c0 : vmc) p q, set_pc (set_pc c0 p) q = set_pc c0 q) by (intros [] p q; reflexivity).
  assert (FE : forall (c0 : vmc) p, mv_frame_end (set_pc c0 p) = mv_frame_end c0) by (intros [] p; reflexivity).
  assert (PC : forall (c0 : vmc) p, mv_pc (set_pc c0 p) = p) by (intros [] p; reflexivity).
  pose proof (OB c) as O1. rewrite <- U1 in O1.
  pose proof (OB (set_pc c (U8PC c))) as O2. rewrite <- U2, FE, PC in O2.
  pose proof (OB (set_pc (set_pc c (U8PC c)) (U8PC (set_pc c (U8PC c))))) as O3. rewrite <- U3, !FE, PC in O3.
  pose proof (OB (set_pc (set_pc (set_pc c (U8PC c)) (U8PC (set_pc c (U8PC c))))
                  (U8PC (set_pc (set_pc c (U8PC c)) (U8PC (set_pc c (U8PC c))))))) as O4.
  rewrite <- U4, !FE, PC in O4.
  rewrite !SP2 in R4.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_fun.
  rewrite O1. cbn beta iota. rewrite O2. cbn beta iota. rewrite O3. cbn beta iota. rewrite O4. cbn [fst snd].
  split; [lia|]. split; [exact R4|]. split; [exact W4|].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K1| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K2| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K3| exact K4]]].
Qed.

 
Definition u32D8 (d : DS) : Z * DS :=
  (fst (A26D.u16D d) + 65536 * fst (A26D.u16D (snd (A26D.u16D d))), snd (A26D.u16D (snd (A26D.u16D d)))).

Section Run8.
  Context {St : Type}.
  Lemma dsl_u32_run8 : forall (d : DS) (st : St),
    (DslPrimD.dsl_u32 : MD St bptr DslZlibS.zt DslZlibS.zobj Z) d st = mret (u32D8 d) st.
  Proof.
    intros d st. unfold DslPrimD.dsl_u32, DslPrimD.dsl_u16, DslPrimD.dsl_u8, DslPrimD.ret, u32D8, A26D.u16D.
    change (pureD _) with (pureD (T:=DslZlibS.zt) (H:=DslZlibS.zobj) (St:=St) A26D.u8D).
    unfold bindD, pureD, retD, mbind, mret. cbn [ITree.ebind ITree.bind fst snd].
    destruct (A26D.u8D d) as [a1 d1]. cbn [ITree.ebind ITree.bind fst snd].
    destruct (A26D.u8D d1) as [a2 d2]. cbn [ITree.ebind ITree.bind fst snd].
    destruct (A26D.u8D d2) as [a3 d3]. cbn [ITree.ebind ITree.bind fst snd].
    destruct (A26D.u8D d3) as [a4 d4]. reflexivity.
  Qed.
End Run8.

 
Definition rstep8 (d d1 : DS) : Prop := dinv d1 /\ mf 0 d d1 /\ d_steps d1 = d_steps d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d d1.

Lemma rstep8_trans : forall d d1 d2 : DS, rstep8 d d1 -> rstep8 d1 d2 -> rstep8 d d2.
Proof.
  intros d d1 d2 (D1 & M1 & S1 & K1) (D2 & M2 & S2 & K2). split; [exact D2|].
  split; [exact (mf_trans 0 0 _ _ _ M1 M2 ltac:(lia) ltac:(lia))|].
  split; [congruence| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans _ _ _ K1 K2)].
Qed.

Lemma rstep8_u8 : forall d : DS, dinv d -> rstep8 d (snd (A26D.u8D d)).
Proof.
  intros d DI. pose proof (vw_cur _ (di_wf _ DI)) as (_ & LE & _). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d) as PS.
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS LE DI)|]. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS LE)|].
  split; [exact (SU_A15_lib.u8D_stepsSU d)|].
  unfold A26D.u8D. destruct (d_fe d <=? d_pc d); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_refl| destruct d; repeat split; reflexivity].
Qed.

Lemma u16D_snd8 : forall d : DS, snd (A26D.u16D d) = snd (A26D.u8D (snd (A26D.u8D d))).
Proof. intros d. unfold A26D.u16D. destruct (A26D.u8D d) as [a d1]. cbn [snd]. destruct (A26D.u8D d1) as [b d2]. reflexivity. Qed.

Lemma rstep8_u16 : forall d : DS, dinv d -> rstep8 d (snd (A26D.u16D d)).
Proof.
  intros d DI. rewrite u16D_snd8. pose proof (rstep8_u8 d DI) as R1. pose proof R1 as (D1 & _).
  exact (rstep8_trans _ _ _ R1 (rstep8_u8 _ D1)).
Qed.

Lemma rstep8_u32 : forall d : DS, dinv d -> rstep8 d (snd (u32D8 d)).
Proof.
  intros d DI. unfold u32D8. cbn [snd]. pose proof (rstep8_u16 d DI) as R1. pose proof R1 as (D1 & _).
  exact (rstep8_trans _ _ _ R1 (rstep8_u16 _ D1)).
Qed.

Lemma choice256_8 : forall d : DS, 0 <= fst (A26D.u8D d) < 256 ->
  Z.of_N (fst (A26D.choiceD 256 d)) = fst (A26D.u8D d) /\ snd (A26D.choiceD 256 d) = snd (A26D.u8D d)
  /\ (fst (A26D.choiceD 256 d) < 256)%N.
Proof.
  intros d R. unfold A26D.choiceD. destruct (A26D.u8D d) as [b1 d1]. cbn [fst snd N.eqb] in R |- *.
  split; [lia|]. split; [reflexivity| lia].
Qed.

Lemma rstep8_choice : forall d : DS, dinv d -> rstep8 d (snd (A26D.choiceD 256 d)).
Proof.
  intros d DI. replace (snd (A26D.choiceD 256 d)) with (snd (A26D.u8D d)) by (unfold A26D.choiceD; destruct (A26D.u8D d); reflexivity).
  exact (rstep8_u8 d DI).
Qed.

Lemma flagD_steps8 : forall d : DS, d_steps (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d)) = d_steps d.
Proof.
  intros d. transitivity (d_steps (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_refill d)).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_refill d); reflexivity.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_refill. destruct (d_nbits d =? 0); [|reflexivity].
    pose proof (SU_A15_lib.u8D_stepsSU d) as E. destruct (A26D.u8D d) as [b1 d1]. cbn [snd] in E. rewrite <- E.
    destruct d1; reflexivity.
Qed.

Lemma rstep8_flag : forall d : DS, dinv d -> rstep8 d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d)).
Proof.
  intros d DI. pose proof (vw_cur _ (di_wf _ DI)) as (_ & LE & _).
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_dinv d DI)|]. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_mf d LE)|].
  split; [exact (flagD_steps8 d)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_keep d)].
Qed.

 
Lemma su8_struct_split8 : forall (m : mem) A tx tm xfl osv xl hc pe pn pc,
  su8_struct m A tx tm xfl osv xl hc pe pn pc <->
  rw_cells psegsUS m (A + 16) [C4 (Z_to_bv 64 tx)] /\ rw_cells psegsUS m (A + 16 + 4) [CB 4 (repeat (Z_to_bv 8 0) 4)]
  /\ rw_cells psegsUS m (A + 16 + 8) [C8 (Z_to_bv 64 tm)] /\ rw_cells psegsUS m (A + 16 + 16) [C4 (Z_to_bv 64 xfl)]
  /\ rw_cells psegsUS m (A + 16 + 20) [C4 (Z_to_bv 64 osv)]
  /\ rw_cells psegsUS m (A + 40) [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 xl); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn);
                                  C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (A + 16 + 68) [C4 (Z_to_bv 64 hc)]
  /\ rw_cells psegsUS m (A + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)].
Proof.
  intros m A tx tm xfl osv xl hc pe pn pc. unfold su8_struct.
  change [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm); C4 (Z_to_bv 64 xfl); C4 (Z_to_bv 64 osv)]
    with ([C4 (Z_to_bv 64 tx)] ++ [CB 4 (repeat (Z_to_bv 8 0) 4)] ++ [C8 (Z_to_bv 64 tm)] ++ [C4 (Z_to_bv 64 xfl)]
          ++ [C4 (Z_to_bv 64 osv)]).
  rewrite !rw_cells_app. cbn [cells_size csize Nat.add].
  replace (A + 16 + Z.of_nat 4) with (A + 16 + 4) by lia.
  replace (A + 16 + 4 + Z.of_nat 4) with (A + 16 + 8) by lia.
  replace (A + 16 + 8 + Z.of_nat 8) with (A + 16 + 16) by lia.
  replace (A + 16 + 16 + Z.of_nat 4) with (A + 16 + 20) by lia.
  replace (A + 84) with (A + 16 + 68) by lia.
  tauto.
Qed.

Ltac st8_close C MU WM :=
  apply su8_struct_split8;
  match goal with H : su8_struct _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    apply su8_struct_split8 in H; destruct H as (? & ? & ? & ? & ? & ? & ? & ?) end;
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))));
  first [exact C | eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn; lia]].

Lemma su8_struct_tx8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc tx',
  su8_struct m A tx tm xfl osv xl hc pe pn pc -> munch [(A + 16, A + 16 + 4)] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' (A + 16) [C4 (Z_to_bv 64 tx')] -> su8_struct m' A tx' tm xfl osv xl hc pe pn pc.
Proof. intros m m' A tx tm xfl osv xl hc pe pn pc tx' S MU WM C. st8_close C MU WM. Qed.

Lemma su8_struct_tm8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc tm',
  su8_struct m A tx tm xfl osv xl hc pe pn pc -> munch [(A + 16 + 8, A + 16 + 16)] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' (A + 16 + 8) [C8 (Z_to_bv 64 tm')] -> su8_struct m' A tx tm' xfl osv xl hc pe pn pc.
Proof. intros m m' A tx tm xfl osv xl hc pe pn pc tm' S MU WM C. st8_close C MU WM. Qed.

Lemma su8_struct_xf8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc xfl',
  su8_struct m A tx tm xfl osv xl hc pe pn pc -> munch [(A + 16 + 16, A + 16 + 20)] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' (A + 16 + 16) [C4 (Z_to_bv 64 xfl')] -> su8_struct m' A tx tm xfl' osv xl hc pe pn pc.
Proof. intros m m' A tx tm xfl osv xl hc pe pn pc xfl' S MU WM C. st8_close C MU WM. Qed.

Lemma su8_struct_os8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc osv',
  su8_struct m A tx tm xfl osv xl hc pe pn pc -> munch [(A + 16 + 20, A + 16 + 24)] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' (A + 16 + 20) [C4 (Z_to_bv 64 osv')] -> su8_struct m' A tx tm xfl osv' xl hc pe pn pc.
Proof. intros m m' A tx tm xfl osv xl hc pe pn pc osv' S MU WM C. st8_close C MU WM. Qed.

Lemma su8_struct_hc8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc hc',
  su8_struct m A tx tm xfl osv xl hc pe pn pc -> munch [(A + 16 + 68, A + 16 + 72)] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' (A + 16 + 68) [C4 (Z_to_bv 64 hc')] -> su8_struct m' A tx tm xfl osv xl hc' pe pn pc.
Proof. intros m m' A tx tm xfl osv xl hc pe pn pc hc' S MU WM C. st8_close C MU WM. Qed.

Ltac cw8 := unfold su8_callW; repeat (apply Forall_cons; [cbn [fst snd]; unfold VSIZE in *; lia|]); apply Forall_nil.

Section SU8R.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.

   
  Lemma su8K_hb8 : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc),
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    0 < blk_addr hb /\ blk_addr hb mod 16 = 0 /\ blk_addr hb + 96 <= 2^64 /\ blk_size hb = 96 /\ In hb pre
    /\ mem_inv psegsUS mC.
  Proof using Type.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC K.
    destruct K as ((LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                    & SYS & SB & MEMI & ST & AUX & G23) & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED
                   & RWR & INhb & HBS & BD & PRA).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm_G23] | _ => idtac end.    
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INhb)) as (R1 & R2 & R3 & R4 & R5).
    pose proof ATOP_hi as AH. rewrite HBS in R4.
    split; [lia|]. split; [exact R2|]. split; [lia|]. split; [exact HBS|]. split; [exact INhb| exact MEMI].
  Qed.

   
  Lemma su8_flag_K : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc)
      (tx tm xfl osv xl hc pe pn pc : Z) (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
    (forall (mC' : mem) (y1 y11 y12 y13 : word),
       su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC)) st mC'
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.flag_vmc cC (to_bytes (d_prog dC))) ->
       su8_struct mC' (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
       evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (ac_sp F - 352)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.b2z (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC))))
                          y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     FR (ret_pc x1) fc None mC' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 (ac_sp F - 352)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
                       x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  FR (Z_to_bv 64 SU8_FLAG) fc None mC (seg_rom psegsUS)).
  Proof using LR_FRAME.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC tx tm xfl osv xl hc pe pn pc Q FR fc
           x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK K S0 CONT.
    pose proof K as ((LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23) & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED
                     & RWR & INhb & HBS & BD & PRA).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm_G23] | _ => idtac end.    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof (SU_A15_lib.u8_pre_ofSU hp F dC st mC cC (pre ++ LA0) LBL AOK V0 REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & F3 & F4 & F5 & Frest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
    set (P := to_bytes (d_prog dC)) in *.
    assert (PBY : u8ro psegsUS mC (mv_prog cC) P) by (rewrite F1; unfold u8ro; subst P; exact PAY).
    assert (FOK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.flag_ok cC).
    { pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.flag_ok. rewrite EB, ENB. lia. }
    destruct (stk_split _ _ _ (ac_sp F - 352) _ ST ltac:(lia)) as [STlo SThi].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (FV & REL1 & WF1 & _).
    pose proof (rstep8_flag dC DI) as (DI1 & MF1 & EST1 & DK1).
    pose proof DK1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    eapply evt_cut.
    { change (Z_to_bv 64 SU8_FLAG) with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.U_DSL_FLAG).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2_proof.dsl_flag_spec_r2
                (ac_sp F - 352) (ac_sp F + SU_V_OFF) cC P (ac_lo F) mC FR fc);
        [exact V0| exact PBY| exact MEMI| exact PRE| exact FOK| exact STlo| lia| lia| clear - F1 F2 PTOP CE ALO AL; unfold zlength in *; lia]. }
    cbv beta. intros ms1 (y1 & y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & STlo1).
    rewrite <- FV.
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STlo1| eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; lia]| lia]).
    apply CONT.
    - eapply (su8K_callV librep hp LR_FRAME);
        [exact AOK| exact K| exact MU1| exact WM1| cw8| exact MI1| exact ST1| exact V1| exact REL1| exact WF1
        | reflexivity| reflexivity| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC| exact KS| exact KN| exact EST1
        | exact DI1| exact MF1].
    - eapply (su8_struct_callV librep hp); [exact AOK| exact K| exact S0| exact MU1| exact WM1| cw8].
  Qed.

   
  Lemma su8_u32_K : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc)
      (tx tm xfl osv xl hc pe pn pc : Z) (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
    (forall (mC' : mem) (y1 y11 y12 y13 : word),
       su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (snd (u32D8 dC)) st mC'
            (set_pc cC (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_pc cC (to_bytes (d_prog dC)))) ->
       su8_struct mC' (blk_addr hb) tx tm xfl osv xl hc pe pn pc -> 0 <= fst (u32D8 dC) < 2^32 ->
       evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (ac_sp F - 352)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (fst (u32D8 dC)))
                          y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     FR (ret_pc x1) fc None mC' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 (ac_sp F - 352)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
                       x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  FR (Z_to_bv 64 SU8_U32) fc None mC (seg_rom psegsUS)).
  Proof using LR_FRAME.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC tx tm xfl osv xl hc pe pn pc Q FR fc
           x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK K S0 CONT.
    pose proof K as ((LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23) & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED
                     & RWR & INhb & HBS & BD & PRA).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm_G23] | _ => idtac end.    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof (SU_A15_lib.u8_pre_ofSU hp F dC st mC cC (pre ++ LA0) LBL AOK V0 REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & F3 & F4 & F5 & Frest).
    set (P := to_bytes (d_prog dC)) in *.
    assert (PBY : u8ro psegsUS mC (mv_prog cC) P) by (rewrite F1; unfold u8ro; subst P; exact PAY).
    destruct (stk_split _ _ _ (ac_sp F - 352) _ ST ltac:(lia)) as [STlo SThi].
    pose proof (u32_sim8 hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (UV & REL1 & WF1 & _).
    pose proof (rstep8_u32 dC DI) as (DI1 & MF1 & EST1 & DK1).
    pose proof DK1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    pose proof PRE as (_ & _ & _ & _ & _ & LEpc & _).
    assert (UV' : fst (u32D8 dC) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_val cC P)
      by (unfold u32D8; cbn [fst]; exact UV).
    assert (TR : 0 <= fst (u32D8 dC) < 2^32)
      by (rewrite UV'; exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_bounds _ _ _ LEpc))).
    eapply evt_cut.
    { change (Z_to_bv 64 SU8_U32) with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.U_DSL_U32).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.dsl_u32_spec
                (ac_sp F - 352) (ac_sp F + SU_V_OFF) cC P (ac_lo F) mC FR fc);
        [exact V0| exact PBY| exact MEMI| exact PRE| exact STlo| lia| lia| clear - F1 F2 PTOP CE ALO AL; unfold zlength in *; lia]. }
    cbv beta. intros ms1 (y1 & y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & STlo1).
    rewrite <- UV'.
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STlo1| eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; lia]| lia]).
    apply CONT; [| | exact TR].
    - eapply (su8K_callV librep hp LR_FRAME);
        [exact AOK| exact K| exact MU1| exact WM1| cw8| exact MI1| exact ST1| exact V1| exact REL1| exact WF1
        | reflexivity| reflexivity| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC| exact KS| exact KN| exact EST1
        | exact DI1| exact MF1].
    - eapply (su8_struct_callV librep hp); [exact AOK| exact K| exact S0| exact MU1| exact WM1| cw8].
  Qed.

   
  Lemma su8_u8_K : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc)
      (tx tm xfl osv xl hc pe pn pc : Z) (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
    (forall (mC' : mem) (y11 y12 y13 : word),
       su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (snd (A26D.choiceD 256 dC)) st mC'
            (set_pc cC (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc cC)) ->
       su8_struct mC' (blk_addr hb) tx tm xfl osv xl hc pe pn pc -> (fst (A26D.choiceD 256 dC) < 256)%N ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.of_N (fst (A26D.choiceD 256 dC))))
                          y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     FR (ret_pc x1) fc None mC' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
                       x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  FR (Z_to_bv 64 SU8_U8) fc None mC (seg_rom psegsUS)).
  Proof using LR_FRAME.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC tx tm xfl osv xl hc pe pn pc Q FR fc
           x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK K S0 CONT.
    pose proof K as ((LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23) & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED
                     & RWR & INhb & HBS & BD & PRA).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm_G23] | _ => idtac end.    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof (SU_A15_lib.u8_pre_ofSU hp F dC st mC cC (pre ++ LA0) LBL AOK V0 REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & F3 & F4 & F5 & Frest).
    set (P := to_bytes (d_prog dC)) in *.
    assert (PBY : u8ro psegsUS mC (mv_prog cC) P) by (rewrite F1; unfold u8ro; subst P; exact PAY).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (U1 & REL1 & WF1 & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range cC P) as UR8. rewrite <- U1 in UR8.
    pose proof (choice256_8 dC UR8) as (CV & CS & CR).
    pose proof (rstep8_choice dC DI) as (DI1 & MF1 & EST1 & DK1).
    pose proof DK1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    eapply evt_cut.
    { change (Z_to_bv 64 SU8_U8) with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.U_DSL_U8).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.dsl_u8_spec (ac_sp F + SU_V_OFF) cC P mC FR fc);
        [exact V0| exact PBY| exact MEMI| exact PRE]. }
    cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
    rewrite <- U1, <- CV.
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    apply CONT; [| | exact CR].
    - eapply (su8K_callV librep hp LR_FRAME);
        [exact AOK| exact K| exact MU1| exact WM1| cw8| exact MI1| exact ST1| exact V1| rewrite CS; exact REL1
        | rewrite CS; exact WF1
        | reflexivity| reflexivity| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC| exact KS| exact KN| exact EST1
        | exact DI1| exact MF1].
    - eapply (su8_struct_callV librep hp); [exact AOK| exact K| exact S0| exact MU1| exact WM1| cw8].
  Qed.

  #[local] Abbreviation POST8 F d m sv := (arm_postSU librep hp F 8%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)).
  #[local] Abbreviation VR F := (Z_to_bv 64 (ac_sp F + SU_V_OFF)).

   
  Lemma su8_hb0_8 : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc),
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    0 <= blk_addr hb + 16 /\ blk_addr hb + 16 + 80 <= 2^64 /\ (blk_addr hb + 16) mod 8 = 0.
  Proof using Type.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC K.
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (HB0 & HB16 & HBT & _).
    split; [lia|]. split; [lia|]. clear - HB16. lia.
  Qed.

   
  Lemma su8_R5 : su8_E_stmt librep hp ->
    forall (F : actxSU) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d ->
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> frm0 fc ->
    implM psegsUS (bindD DslPrimD.dsl_flag
                     (fun hcrc => HT8.hdr_extra8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc) dC)
      st (POST8 F d m sv)
      (su8_ms F hb rw pv FR fc SU8_FLAG mC (Z_to_bv 64 SU8_RET_FL2) x5 x6 x7 (Z_to_bv 64 2) (VR F)
              x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof using LR_FRAME.
    intros STE F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hb FR fc x5 x6 x7 x11 x12 x13 x14 x15 x16
           x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK ROOM K S0 TR OSR XFR FRM.
    unfold su8_ms.
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (_ & _ & _ & HBS & INhb & _).
    pose proof (su8_hb0_8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (W0 & W80 & W8).
    eapply (SU_A15_lib.implMD_run_bindSU _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD); [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dsl_flag_run|]. cbv beta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su8_flag_K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre); [exact AOK| exact K| exact S0|].
    intros m9 y9 y91 y92 y93 K9 S9.
    rewrite (ret_pc_even SU8_RET_FL2) by (unfold SU8_RET_FL2; cbn; lia).
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K9) as (_ & _ & _ & _ & _ & MI9).
    pose proof (proj1 (su8_struct_split8 _ _ _ _ _ _ _ _ _ _ _) S9) as (_ & _ & _ & _ & _ & _ & T6 & _).
    eapply (su8_s10 _ (blk_addr hb + 16)); [exact W0| exact W80| exact W8| exact MI9| exact T6|].
    intros m10 MU10 WM10 MI10 C10.
    pose proof (su8K_storeH librep hp LR_FRAME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb (blk_addr hb + 16 + 68) (blk_addr hb + 16 + 72)
                  AOK K9 INhb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MU10 WM10 MI10) as K10.
    pose proof (su8_struct_hc8 _ _ _ _ _ _ _ _ _ _ _ _ _ S9 MU10 WM10 C10) as S10.
    apply evt_done. cbv beta.
    unfold su8_E_stmt, su8_ms in STE. unfold Z.b2z in S10.
    eapply STE.
    - exact AOK.
    - exact ROOM.
    - exact K10.
    - exact S10.
    - exact TR.
    - exact OSR.
    - exact XFR.
    - exact FRM.
  Qed.

   
  Lemma su8_R4 : su8_E_stmt librep hp ->
    forall (F : actxSU) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os : N) (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d ->
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) (if text then 1 else 0) time 0 (Z.of_N os) 0 0 0 0 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> frm0 fc ->
    implM psegsUS (bindD (DslPrimD.dsl_choice 256) (fun xf => bindD DslPrimD.dsl_flag
                     (fun hcrc => HT8.hdr_extra8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc)) dC)
      st (POST8 F d m sv)
      (su8_ms F hb rw pv FR fc SU8_U8 mC (Z_to_bv 64 SU8_RET_U8B) x5 x6 x7 (Z_to_bv 64 2) (VR F)
              x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof using LR_FRAME.
    intros STE F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os hb FR fc x5 x6 x7 x11 x12 x13 x14 x15 x16
           x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK ROOM K S0 TR OSR FRM.
    unfold su8_ms.
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (_ & _ & _ & HBS & INhb & _).
    pose proof (su8_hb0_8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (W0 & W80 & W8).
    eapply (SU_A15_lib.implMD_run_bindSU _ (A26D.choiceD 256)); [intros st0; apply A26D.dsl_choice_run|]. cbv beta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su8_u8_K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre); [exact AOK| exact K| exact S0|].
    intros m7 y71 y72 y73 K7 S7 XFR.
    rewrite (ret_pc_even SU8_RET_U8B) by (unfold SU8_RET_U8B; cbn; lia).
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K7) as (_ & _ & _ & _ & _ & MI7).
    pose proof (proj1 (su8_struct_split8 _ _ _ _ _ _ _ _ _ _ _) S7) as (_ & _ & _ & T3 & _).
    eapply (su8_s9 _ (blk_addr hb + 16)); [exact W0| exact W80| exact W8| exact MI7| exact T3|].
    intros m8 MU8 WM8 MI8 C8'.
    pose proof (su8K_storeH librep hp LR_FRAME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb (blk_addr hb + 16 + 16) (blk_addr hb + 16 + 20)
                  AOK K7 INhb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MU8 WM8 MI8) as K8.
    pose proof (su8_struct_xf8 _ _ _ _ _ _ _ _ _ _ _ _ _ S7 MU8 WM8 C8') as S8.
    apply evt_done. cbv beta.
    pose proof (su8_R5 STE) as R5. unfold su8_ms in R5.
    eapply R5.
    - exact AOK.
    - exact ROOM.
    - exact K8.
    - exact S8.
    - exact TR.
    - exact OSR.
    - exact XFR.
    - exact FRM.
  Qed.

   
  Lemma su8_R3 : su8_E_stmt librep hp ->
    forall (F : actxSU) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d ->
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) (if text then 1 else 0) time 0 0 0 0 0 0 0 ->
    0 <= time < 2^32 -> frm0 fc ->
    implM psegsUS (bindD (DslPrimD.dsl_choice 256) (fun os => bindD (DslPrimD.dsl_choice 256) (fun xf => bindD DslPrimD.dsl_flag
                     (fun hcrc => HT8.hdr_extra8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc))) dC)
      st (POST8 F d m sv)
      (su8_ms F hb rw pv FR fc SU8_U8 mC (Z_to_bv 64 SU8_RET_U8A) x5 x6 x7 (Z_to_bv 64 2) (VR F)
              x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof using LR_FRAME.
    intros STE F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time hb FR fc x5 x6 x7 x11 x12 x13 x14 x15 x16
           x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK ROOM K S0 TR FRM.
    unfold su8_ms.
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (_ & _ & _ & HBS & INhb & _).
    pose proof (su8_hb0_8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (W0 & W80 & W8).
    eapply (SU_A15_lib.implMD_run_bindSU _ (A26D.choiceD 256)); [intros st0; apply A26D.dsl_choice_run|]. cbv beta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su8_u8_K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre); [exact AOK| exact K| exact S0|].
    intros m5 y51 y52 y53 K5 S5 OSR.
    rewrite (ret_pc_even SU8_RET_U8A) by (unfold SU8_RET_U8A; cbn; lia).
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K5) as (_ & _ & _ & _ & _ & MI5).
    pose proof (proj1 (su8_struct_split8 _ _ _ _ _ _ _ _ _ _ _) S5) as (_ & _ & _ & _ & T4 & _).
    eapply (su8_s8 _ (blk_addr hb + 16)); [exact W0| exact W80| exact W8| exact MI5| exact T4|].
    intros m6 MU6 WM6 MI6 C6.
    pose proof (su8K_storeH librep hp LR_FRAME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb (blk_addr hb + 16 + 20) (blk_addr hb + 16 + 24)
                  AOK K5 INhb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MU6 WM6 MI6) as K6.
    pose proof (su8_struct_os8 _ _ _ _ _ _ _ _ _ _ _ _ _ S5 MU6 WM6 C6) as S6.
    apply evt_done. cbv beta.
    pose proof (su8_R4 STE) as R4. unfold su8_ms in R4.
    eapply R4.
    - exact AOK.
    - exact ROOM.
    - exact K6.
    - exact S6.
    - exact TR.
    - exact OSR.
    - exact FRM.
  Qed.

   
  Lemma su8_R2 : su8_E_stmt librep hp ->
    forall (F : actxSU) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d ->
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) (if text then 1 else 0) 0 0 0 0 0 0 0 0 -> frm0 fc ->
    implM psegsUS (bindD DslPrimD.dsl_u32 (fun time => bindD (DslPrimD.dsl_choice 256) (fun os =>
                     bindD (DslPrimD.dsl_choice 256) (fun xf => bindD DslPrimD.dsl_flag
                     (fun hcrc => HT8.hdr_extra8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc)))) dC)
      st (POST8 F d m sv)
      (su8_ms F hb rw pv FR fc SU8_U32 mC (Z_to_bv 64 SU8_RET_U32) x5 x6 x7 (Z_to_bv 64 2) (VR F)
              x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof using LR_FRAME.
    intros STE F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text hb FR fc x5 x6 x7 x11 x12 x13 x14 x15 x16
           x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK ROOM K S0 FRM.
    unfold su8_ms.
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (_ & _ & _ & HBS & INhb & _).
    pose proof (su8_hb0_8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (W0 & W80 & W8).
    eapply (SU_A15_lib.implMD_run_bindSU _ u32D8); [intros st0; apply dsl_u32_run8|]. cbv beta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su8_u32_K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre); [exact AOK| exact K| exact S0|].
    intros m3 y3 y31 y32 y33 K3 S3 TR.
    rewrite (ret_pc_even SU8_RET_U32) by (unfold SU8_RET_U32; cbn; lia).
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3) as (_ & _ & _ & _ & _ & MI3).
    pose proof (proj1 (su8_struct_split8 _ _ _ _ _ _ _ _ _ _ _) S3) as (_ & _ & T2 & _).
    eapply (su8_s7 _ (blk_addr hb + 16)); [exact W0| exact W80| exact W8| exact MI3| exact T2|].
    intros m4 MU4 WM4 MI4 C4'.
    pose proof (su8K_storeH librep hp LR_FRAME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb (blk_addr hb + 16 + 8) (blk_addr hb + 16 + 16)
                  AOK K3 INhb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MU4 WM4 MI4) as K4.
    pose proof (su8_struct_tm8 _ _ _ _ _ _ _ _ _ _ _ _ _ S3 MU4 WM4 C4') as S4.
    apply evt_done. cbv beta.
    pose proof (su8_R3 STE) as R3. unfold su8_ms in R3.
    eapply R3.
    - exact AOK.
    - exact ROOM.
    - exact K4.
    - exact S4.
    - exact TR.
    - exact FRM.
  Qed.

   
  Lemma su8_R_of_E : su8_E_stmt librep hp -> su8_R_stmt librep hp.
  Proof using LR_FRAME.
    intros STE. unfold su8_R_stmt, su8_ms.
    intros F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv hb FR fc x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24
           x25 x26 x27 x28 x29 x30 x31 AOK ROOM K S0 FRM.
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (_ & _ & _ & HBS & INhb & _).
    pose proof (su8_hb0_8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (W0 & W80 & W8).
    unfold HT8.hdr_fields8.
    eapply (SU_A15_lib.implMD_run_bindSU _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD); [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dsl_flag_run|]. cbv beta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su8_flag_K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC); [exact AOK| exact K| exact S0|].
    intros m1 y1 y11 y12 y13 K1 S1.
    rewrite (ret_pc_even SU8_RET_FL1) by (unfold SU8_RET_FL1; cbn; lia).
    pose proof (su8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1) as (_ & _ & _ & _ & _ & MI1).
    pose proof (proj1 (su8_struct_split8 _ _ _ _ _ _ _ _ _ _ _) S1) as (T0 & _).
    eapply (su8_s6 _ (blk_addr hb + 16)); [exact W0| exact W80| exact W8| exact MI1| exact T0|].
    intros m2 MU2 WM2 MI2 C2 z11.
    pose proof (su8K_storeH librep hp LR_FRAME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb (blk_addr hb + 16) (blk_addr hb + 16 + 4)
                  AOK K1 INhb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MU2 WM2 MI2) as K2.
    pose proof (su8_struct_tx8 _ _ _ _ _ _ _ _ _ _ _ _ _ S1 MU2 WM2 C2) as S2.
    apply evt_done. cbv beta.
    unfold Z.b2z in S2.
    pose proof (su8_R2 STE) as R2. unfold su8_ms in R2.
    eapply R2.
    - exact AOK.
    - exact ROOM.
    - exact K2.
    - exact S2.
    - exact FRM.
  Qed.
End SU8R.
