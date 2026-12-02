(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS SysAbsentOk AstrOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA ImplA FrameOccA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU SchedRepSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_minvA A_zallocA ArmKeepKitSAU KillKeepSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzFrameShadowAU GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation rdk := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS).

 
Lemma rw_cells_rejunk_mrdA : forall m m' A n (bs : list byte),
  rw_cells psegsAUS m A [CB n bs] -> (forall i, 0 <= i < Z.of_nat n -> exists b, mrd psegsAUS m' (wa (A + i)) = Some b) ->
  (forall i, 0 <= i < Z.of_nat n -> wview psegsAUS m' (wa (A + i)) <> None) ->
  exists bs', rw_cells psegsAUS m' A [CB n bs'].
Proof.
  intros m m' A n bs [[Hwf (B0 & B1 & B2)] (W0 & W1 & W2)] SOME WV. cbn in Hwf. destruct Hwf as [L _].
  cbn [cells_bytes cbytes app] in B1, B2. rewrite app_nil_r in B1, B2. cbn [cells_size csize Nat.add] in W1, W2. rewrite Nat.add_0_r in W1, W2.
  assert (G : forall k, (k <= n)%nat -> exists bs', length bs' = k /\ forall i, (i < k)%nat -> mrd psegsAUS m' (wa (A + Z.of_nat i)) = nth_error bs' i).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. intros i Hi; lia.
    - destruct (IH ltac:(lia)) as (bs' & Hlen & Hbs).
      destruct (SOME (Z.of_nat k) ltac:(lia)) as [b Hb].
      exists (bs' ++ [b]). split. { rewrite length_app; cbn; lia. }
      intros i Hi. destruct (Nat.eqb_spec i k).
      + subst i. rewrite nth_error_app2 by lia. rewrite Hlen, Nat.sub_diag. cbn. exact Hb.
      + rewrite nth_error_app1 by lia. apply Hbs. lia. }
  destruct (G n ltac:(lia)) as (bs' & Hlen & Hbs). exists bs'.
  split; [split; [cbn; split; [exact Hlen| exact I]|]|].
  - cbn [cells_bytes cbytes app]. rewrite app_nil_r. split; [exact B0|]. split; [rewrite Hlen; rewrite L in B1; exact B1|].
    intros i Hi. rewrite Hlen in Hi. apply Hbs. exact Hi.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. split; [exact W0|]. split; [exact W1|]. intros i Hi. apply WV. exact Hi.
Qed.

 
Lemma rw_cells_CB_byteA : forall m A n bs i, rw_cells psegsAUS m A [CB n bs] -> 0 <= i < Z.of_nat n ->
  exists b, mrd psegsAUS m (wa (A + i)) = Some b.
Proof.
  intros m A n bs i [[Hwf (B0 & B1 & B2)] _] Hi. cbn in Hwf. destruct Hwf as [L _].
  cbn [cells_bytes cbytes app] in B2. rewrite app_nil_r in B2.
  destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:NE.
  - exists b. pose proof (B2 (Z.to_nat i)) as H. rewrite NE in H.
    assert (LT : (Z.to_nat i < length bs)%nat) by (apply nth_error_Some; congruence).
    specialize (H LT). rewrite Z2Nat.id in H by lia. exact H.
  - exfalso. apply nth_error_None in NE. lia.
Qed.
Lemma rw_cells_CB_wviewA : forall m A n bs i, rw_cells psegsAUS m A [CB n bs] -> 0 <= i < Z.of_nat n ->
  wview psegsAUS m (wa (A + i)) <> None.
Proof.
  intros m A n bs i [_ (_ & _ & HW)] Hi. apply HW. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. exact Hi.
Qed.

 
Lemma img_layout_fA :
  AddrAUS.d_sc_io + 32769 <= AddrAUS.img_hi
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <= AddrAUS.img_hi
  /\ AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS <= SHB
  /\ SHB + 2 ^ 44 <= (addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH).
Proof.
  assert (H1 : (AddrAUS.d_sc_io + 32769 <=? AddrAUS.img_hi) = true) by (vm_compute; reflexivity).
  assert (H2 : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <=? AddrAUS.img_hi) = true)
    by (vm_compute; reflexivity).
  assert (H3 : (AddrAUS.img_hi <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS) = true) by (vm_compute; reflexivity).
  assert (H4 : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS <=? SHB) = true) by (vm_compute; reflexivity).
  assert (H5 : (SHB + 2 ^ 44 <=? (addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH)) = true) by (vm_compute; reflexivity).
  apply Z.leb_le in H1, H2, H3, H4, H5. repeat split; assumption.
Qed.

 
Lemma statics_layout_fA :
  PAEF_BLOCK + 24 <= AddrAUS.img_hi /\ PAEF_EXT + 4096 <= AddrAUS.img_hi
  /\ A_DSLC_LO <= AddrAUS.d_sc_io /\ AddrAUS.d_sc_io + 32769 <= A_DSLC_HI
  /\ A_DSLC_LO <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <= A_DSLC_HI
  /\ A_DSLC_LO <= PAEF_BLOCK /\ PAEF_BLOCK + 24 <= A_DSLC_HI
  /\ A_DSLC_LO <= PAEF_EXT /\ PAEF_EXT + 4096 <= A_DSLC_HI.
Proof.
  assert (H1 : (PAEF_BLOCK + 24 <=? AddrAUS.img_hi) = true) by (vm_compute; reflexivity).
  assert (H2 : (PAEF_EXT + 4096 <=? AddrAUS.img_hi) = true) by (vm_compute; reflexivity).
  assert (H3 : (A_DSLC_LO <=? AddrAUS.d_sc_io) = true) by (vm_compute; reflexivity).
  assert (H4 : (AddrAUS.d_sc_io + 32769 <=? A_DSLC_HI) = true) by (vm_compute; reflexivity).
  assert (H5 : (A_DSLC_LO <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) = true)
    by (vm_compute; reflexivity).
  assert (H6 : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <=? A_DSLC_HI) = true)
    by (vm_compute; reflexivity).
  assert (H7 : (A_DSLC_LO <=? PAEF_BLOCK) = true) by (vm_compute; reflexivity).
  assert (H8 : (PAEF_BLOCK + 24 <=? A_DSLC_HI) = true) by (vm_compute; reflexivity).
  assert (H9 : (A_DSLC_LO <=? PAEF_EXT) = true) by (vm_compute; reflexivity).
  assert (H10 : (PAEF_EXT + 4096 <=? A_DSLC_HI) = true) by (vm_compute; reflexivity).
  apply Z.leb_le in H1, H2, H3, H4, H5, H6, H7, H8, H9, H10. repeat split; assumption.
Qed.

 
Definition apartb (l1 n1 l2 n2 : Z) : bool := (l1 + n1 <=? l2) || (l2 + n2 <=? l1).
Lemma apartb_ok : forall l1 n1 l2 n2 a, apartb l1 n1 l2 n2 = true -> l1 <= a < l1 + n1 -> ~ (l2 <= a < l2 + n2).
Proof.
  intros l1 n1 l2 n2 a H R1 R2. unfold apartb in H. apply orb_true_iff in H.
  destruct H as [H|H]; apply Z.leb_le in H; lia.
Qed.
 
Definition xoffb (lo n : Z) : bool :=
  apartb lo n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent
     - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
  && apartb lo n RERRNO_A 4 && apartb lo n PAEF_BLOCK 24 && apartb lo n PAEF_EXT 4096.
Lemma xoffb_ok : forall lo n a, xoffb lo n = true -> lo <= a < lo + n ->
  ~ ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a
      < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent)
     \/ (RERRNO_A <= a < RERRNO_A + 4) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_fpSAU a).
Proof.
  intros lo n a H R. unfold xoffb in H.
  apply andb_true_iff in H. destruct H as [H H4]. apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  pose proof (apartb_ok _ _ _ _ a H1 R) as N1. pose proof (apartb_ok _ _ _ _ a H2 R) as N2.
  pose proof (apartb_ok _ _ _ _ a H3 R) as N3. pose proof (apartb_ok _ _ _ _ a H4 R) as N4.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_fpSAU.
  intros [Q|[Q|[Q|Q]]]; [apply N1; lia| apply N2; lia| apply N3; lia| apply N4; lia].
Qed.
 
Definition offb (lo n : Z) : bool := xoffb lo n && apartb lo n AddrAUS.d_sc_io 32769.
Lemma offb_ok : forall lo n a, offb lo n = true -> lo <= a < lo + n ->
  ~ (AddrAUS.d_sc_io <= a < AddrAUS.d_sc_io + 32769)
  /\ ~ ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a
         < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent)
        \/ (RERRNO_A <= a < RERRNO_A + 4) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_fpSAU a).
Proof.
  intros lo n a H R. unfold offb in H. apply andb_true_iff in H. destruct H as [H1 H2].
  split; [exact (apartb_ok _ _ _ _ a H2 R)| exact (xoffb_ok _ _ a H1 R)].
Qed.
 
Definition dslcb (lo n : Z) : bool := (A_DSLC_LO <=? lo) && (lo + n <=? A_DSLC_HI).
Lemma dslcb_ok : forall lo n a, dslcb lo n = true -> lo <= a < lo + n -> A_DSLC_LO <= a < A_DSLC_HI.
Proof.
  intros lo n a H R. unfold dslcb in H. apply andb_true_iff in H. destruct H as [H1 H2].
  apply Z.leb_le in H1, H2. lia.
Qed.

 
Lemma stk_keepA : forall (m m' : mem) lo hi,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m lo hi ->
  (forall a, lo <= a < hi -> rdk m m' a) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' lo hi.
Proof.
  intros m m' lo hi (L0 & H0 & HS) K. split; [exact L0|]. split; [exact H0|].
  intros a Ha. destruct (HS a Ha) as [W [b B]]. destruct (K a Ha) as [E WV].
  split; [apply WV; exact W|]. exists b. rewrite E. exact B.
Qed.

 
Lemma mrd_eq_ofA : forall (m m' : word -> option byte) a, m' a = m a -> mrd psegsAUS m' a = mrd psegsAUS m a.
Proof. intros m m' a E. unfold mrd. rewrite E. reflexivity. Qed.

 
Definition xsA (a : Z) : Prop :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a
   < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent)
  \/ (RERRNO_A <= a < RERRNO_A + 4) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_fpSAU a.

 
Local Ltac cszA H := match type of H with context [Z.of_nat (cells_size ?cs)] =>
  let k := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with k in H end.

 
Lemma zt_flags_setA : forall (t : zt) s e,
  zt_in_ok (zt_set_errno (zt_set_sys t s) e) = zt_in_ok t
  /\ zt_out_ok (zt_set_errno (zt_set_sys t s) e) = zt_out_ok t
  /\ zt_dict_ok (zt_set_errno (zt_set_sys t s) e) = zt_dict_ok t
  /\ zt_win_ok (zt_set_errno (zt_set_sys t s) e) = zt_win_ok t.
Proof. intros t s e. destruct t. repeat split. Qed.

Section GzArmCallAf.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable rt_cellsS : mem -> Prop.
   
  Hypothesis H_RTC2 : forall m : mem, rt_cellsS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
   
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAUS.d___stack_chk_guard /\ AddrAUS.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= (addr! (AddrAUS.d_ofl_lock / 64 * 64)) /\ (addr! ((AddrAUS.d_stdout__buf + 0x428 + 63) / 64 * 64)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAUS.img_lo /\ (AddrAUS.seg1_lo + 0x1000) <= snd iv.

   
  #[local] Abbreviation GZPOSTA :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_call_postA rc psegsAUS
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI)
       (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_apresA rc AI)
       (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_repSAU zt zobj)
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_fpSAU rauxv_okA
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells
       (fun tp : word => bv_unsigned tp + (-164))
       (fun a : Z => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a
                     < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent)
       rt_cellsS glob_shzSAU).

  

  Definition minv_of_gz_call_post_stmtA : Prop :=
    forall (F : actxA) (FB : Z) (RNG RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d d' : DS)
           (s s' : PStateA) (m m' : mem) (c : vmc) (LA LBL LBL' : list ablk3) (X : Z -> Prop) (sp D : Z) (fc' : bv 32) (n : Z),
      actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
        (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
      fpA F RNG ->
      0 < D -> ac_sp F - ARM_STACK_A + D <= sp -> sp <= ac_s1 F ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL
        (Z_to_bv 64 (zt_errno (d_t d))) ->
      GZPOSTA D (Z_to_bv 64 sp) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) (ac_L F) RNG
        (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB)) X (ac_lo F) m s' d' m' LBL' fc' (ac_ab F) RNG' ->
      (forall a, X a -> (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                         \/ (AddrAUS.d_sc_io <= a < AddrAUS.d_sc_io + n)) ->
      0 <= n <= 32769 -> (exists junk, rw_cells psegsAUS m' AddrAUS.d_sc_io [CB (Z.to_nat n) junk]) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallSAU.zlift_exitA d d' -> 0 <= d_alloc_n d' < 2 ^ 31 ->
      psa_so s' = psa_so s -> librep m' d' (pws c) LA LBL' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) RNG' d' s' m' c LA LBL'
        (Z_to_bv 64 (zt_errno (d_t d')))
      /\ fpA F RNG'
      /\ presFA AI (arm_ctxA F FB) (fun _ : Z => False) m m'
      /\ (forall a, sp <= a < 2 ^ 47 -> rdk m m' a)
      /\ frm0 fc' /\ List.NoDup (map fst (d_blocks d'))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_ids_okA (d_blocks d') (d_alloc_n d').

  Lemma minv_of_gz_call_postA : minv_of_gz_call_post_stmtA.
  Proof.
    unfold minv_of_gz_call_post_stmtA.
    intros F FB RNG RNG' d d' s s' m m' c LA LBL LBL' X sp D fc' n AOK ASP FBK FP D0 DLO DHI MI POST XIN N0 WIO ZE AN SO LR'.
    destruct MI as (V & REL & WF & CH & SC & HP & LR & AEF & SOF & PAY & CFG & B1 & B2 & B3 & ERR & SOP & MEMI & ST & AUX
                    & RTC & SHZ & SHW & VSZ & GSZ & VH & PENV & EV & SYSC & SB & GZB).
    destruct POST as ((FPK & MEMI' & STK' & AUX' & HP' & LBR' & AP & SYSC' & ERR' & SCHED' & KL & RTC' & GSZ' & SHZ' & SHW')
                      & FC' & ND' & IDS').
     
    pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallSAU.sys_below_atopA rc) as (SYSB & ATPB & ATPR & ATPE).
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallSAU.errno_in_imgA as EIMG.
    pose proof img_layout_fA as (LY1 & LY2 & LY3 & LY4 & LY5).
    pose proof statics_layout_fA as (SL1 & SL2 & SL3 & SL4 & SL5 & SL6 & SL7 & SL8 & SL9 & SL10).
    pose proof (@ATOP_range rc) as AR.
    assert (IB0 : (AddrAUS.img_hi <=? ATOP_MIN) = true) by (vm_compute; reflexivity). apply Z.leb_le in IB0.
    assert (IM0 : (0 <=? AddrAUS.img_lo) && (AddrAUS.img_lo <=? AddrAUS.img_hi) = true) by (vm_compute; reflexivity).
    apply andb_true_iff in IM0. destruct IM0 as [IM1 IM2]. apply Z.leb_le in IM1, IM2.
    assert (SHBv : SHB = 2147450880) by reflexivity.
    unfold ATOP_MIN, ATOP_MAX in AR, IB0.
    pose proof AOK as (A32 & ALO & AROOM & AAB & AB47 & AFR & INB & ATOPL & AFZ & AFKB & (cfr & INFR & VSZF) & _ & _ & _
                       & AMV & AIMG & AVAB & _ & _ & ATR).
    unfold arm_ctxA, push_fkA in *.
    cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L] in *.
    unfold SAU_DS_FRAME in *.
    assert (SPR : 0 <= sp < 2 ^ 64) by lia.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit sp) in STK', AP, SHZ', SHW' by exact SPR.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallSAU.gz_blocks_armA in AP, HP'.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP)
      in ERR' by exact ATPR.
    rewrite ATPE in ERR'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallSAU.zlift_exitA in ZE.
     
    assert (LBE : map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F
                  = map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ds_fkblkA FB :: ac_fk F)).
    { rewrite !map_app, <- !app_assoc. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as NDB.
    pose proof NDB as NDB2. rewrite LBE in NDB2.
    assert (BRh : forall b, In b (ac_lb F ++ LA ++ LBL) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
              /\ 1 <= ab3_size b /\ ab3_addr b + ab3_size b <= ATOP).
    { intros b Hb. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _
                            (push_fkA F (ds_fkblkA FB)) LA LBL m b HP Hb). }
    assert (ABK : forall lo hi, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk lo hi ->
                  (AddrAUS.img_hi <= lo /\ hi <= SHB) \/ (SHB + 2 ^ 44 <= lo /\ hi <= ATOP)).
    { intros lo hi [[H1 H2]|[H1 H2]].
      - left. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1. lia.
      - right. lia. }
    assert (OXS : forall a, xsA a -> a < AddrAUS.img_hi).
    { intros a [Q|[Q|Q]]; [lia| lia|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_fpSAU in Q. lia. }
    assert (OX : forall a, X a -> (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b
                                   /\ ((AddrAUS.img_hi <= ab3_addr b /\ ab3_addr b + ab3_size b <= SHB)
                                       \/ (SHB + 2 ^ 44 <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP)))
                                  \/ (AddrAUS.d_sc_io <= a < AddrAUS.d_sc_io + n)).
    { intros a Xa. destruct (XIN a Xa) as [(b & Hb & Rb)|W]; [left| right; exact W].
      exists b. split; [exact Hb|]. split; [exact Rb|].
      apply ABK. apply (BRh b). apply in_or_app. right. apply in_or_app. right. exact Hb. }
     
    assert (O_hi : forall a, ATOP <= a -> ~ X a /\ ~ xsA a).
    { intros a Ha. split.
      - intros Xa. destruct (OX a Xa) as [(b & _ & Rb & [[L1 L2]|[L1 L2]])|W]; lia.
      - intros Q. pose proof (OXS a Q). lia. }
    assert (O_sh : forall a, SHB <= a < SHB + 2 ^ 44 -> ~ X a /\ ~ xsA a).
    { intros a Ha. split.
      - intros Xa. destruct (OX a Xa) as [(b & _ & Rb & [[L1 L2]|[L1 L2]])|W]; lia.
      - intros Q. pose proof (OXS a Q). lia. }
    assert (O_blk : forall b a, In b (ac_lb F ++ LA) -> ab3_addr b <= a < ab3_addr b + ab3_size b -> ~ X a /\ ~ xsA a).
    { intros b a Hb Ra. assert (HbF : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Hb).
      pose proof (ABK _ _ (proj1 (BRh b HbF))) as BB. split.
      - intros Xa. destruct (OX a Xa) as [(b2 & Hb2 & Rb2 & _)|W]; [| destruct BB as [[L1 L2]|[L1 L2]]; lia].
        assert (NE : to_ablock b <> to_ablock b2).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.nodup_app_neq _ _ _ _ NDB2);
            [apply in_map; exact Hb| apply in_or_app; left; apply in_map; exact Hb2]. }
        assert (I1 : In (to_ablock b) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F))
          by (apply in_or_app; left; apply in_map; exact HbF).
        assert (I2 : In (to_ablock b2) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F))
          by (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; right; exact Hb2).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_disjoint AI _ _ _ (push_fkA F (ds_fkblkA FB))
                      LA LBL m _ _ HP I1 I2 NE) as DJ.
        destruct b as [[p1 A1] k1], b2 as [[p2 A2] k2]. unfold ab3_addr, ab3_size in *. cbn in DJ, Ra, Rb2. lia.
      - intros Q. pose proof (OXS a Q). destruct BB as [[L1 L2]|[L1 L2]]; lia. }
    assert (FKB : forall b, In b (ds_fkblkA FB :: ac_fk F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b)).
    { intros b [E|Hb]; [subst b; unfold ds_fkblkA; cbn; exact FBK| exact (AFKB b Hb)]. }
    assert (O_fk : forall b a, In b (ds_fkblkA FB :: ac_fk F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= a
              < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b -> ~ X a /\ ~ xsA a).
    { intros b a Hb Ra. pose proof (ABK _ _ (FKB b Hb)) as BB. split.
      - intros Xa. destruct (OX a Xa) as [(b2 & Hb2 & Rb2 & _)|W]; [| destruct BB as [[L1 L2]|[L1 L2]]; lia].
        assert (NE : to_ablock b2 <> b).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.nodup_app_neq _ _ _ _ NDB);
            [apply in_map; apply in_or_app; right; apply in_or_app; right; exact Hb2| exact Hb]. }
        assert (I1 : In (to_ablock b2) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F))
          by (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; right; exact Hb2).
        assert (I2 : In b (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F))
          by (apply in_or_app; right; exact Hb).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_disjoint AI _ _ _ (push_fkA F (ds_fkblkA FB))
                      LA LBL m _ _ HP I1 I2 NE) as DJ.
        destruct b2 as [[p2 A2] k2]. unfold ab3_addr, ab3_size in *. cbn in DJ, Rb2. lia.
      - intros Q. pose proof (OXS a Q). destruct BB as [[L1 L2]|[L1 L2]]; lia. }
     
    assert (KPe : forall a, 0 <= a < 2 ^ 64 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI
                (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F) sp a ->
              ~ X a -> ~ xsA a ->
              m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
    { intros a Ha HC NX NS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_apresA in AP.
      apply AP; [exact Ha| exact HC|]. intros [Xa|Sa]; [exact (NX Xa)|]. apply NS.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_xsysA in Sa. cbv beta in Sa.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP)
        in Sa by exact ATPR.
      rewrite ATPE in Sa. unfold xsA. exact Sa. }
    assert (KS : forall a, sp <= a < 2 ^ 47 -> rdk m m' a).
    { intros a Ha. destruct (O_hi a ltac:(lia)) as [NX NS].
      destruct (KPe a ltac:(lia) ltac:(left; lia) NX NS) as [E W].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (KB : forall b a, In b (ac_lb F ++ LA) -> ab3_addr b <= a < ab3_addr b + ab3_size b -> rdk m m' a).
    { intros b a Hb Ra. destruct (O_blk b a Hb Ra) as [NX NS].
      assert (HbF : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Hb).
      pose proof (BRh b HbF) as (BK & _ & TB). destruct (ABK _ _ BK) as [[L1 L2]|[L1 L2]];
        (destruct (KPe a ltac:(lia) ltac:(right; right; left; exists (to_ablock b); split;
                     [apply in_or_app; left; apply in_map; exact HbF|
                      destruct b as [[p A] k]; unfold ab3_addr, ab3_size in Ra; cbn; cbn in Ra; lia]) NX NS) as [E W];
         apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption). }
    assert (KF : forall b a, In b (ds_fkblkA FB :: ac_fk F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= a
              < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b -> rdk m m' a).
    { intros b a Hb Ra. destruct (O_fk b a Hb Ra) as [NX NS].
      destruct (ABK _ _ (FKB b Hb)) as [[L1 L2]|[L1 L2]];
        (destruct (KPe a ltac:(lia) ltac:(right; right; left; exists b; split; [apply in_or_app; right; exact Hb| exact Ra])
                    NX NS) as [E W];
         apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption). }
    assert (KIe : forall iv a, In iv CI -> fst iv <= a < snd iv -> ~ (AddrAUS.d_sc_io <= a < AddrAUS.d_sc_io + n) -> ~ xsA a ->
              m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
    { intros iv a IN Ra NW NS.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
      apply KPe; [lia| right; left; exists iv; split; [exact IN| lia]| | exact NS].
      intros Xa. destruct (OX a Xa) as [(b & _ & Rb & [[L1 L2]|[L1 L2]])|W]; [lia| lia| exact (NW W)]. }
    assert (DK : forall lo k a, dslcb lo k = true -> offb lo k = true -> lo <= a < lo + k -> rdk m m' a).
    { intros lo k a H1 H2 Ra. pose proof (dslcb_ok _ _ a H1 Ra) as Da. pose proof (offb_ok _ _ a H2 Ra) as (NW & NS).
      destruct ACI_DSLC as (iv & IN & L1 & L2).
      destruct (KIe iv a IN ltac:(lia) ltac:(intros Q; apply NW; lia) NS) as [E W].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (SHR : forall a', 0 <= a' < 2 ^ 47 -> SHB <= shadow_of a' < SHB + 2 ^ 44).
    { intros a' R. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div. pose proof (Z.div_pos a' 8 ltac:(lia) ltac:(lia)).
      assert (a' / 8 < 2 ^ 44) by (apply Z.div_lt_upper_bound; lia). lia. }
    assert (KHe : forall a', 0 <= a' < 2 ^ 47 ->
              (ATOP <= a' < 2 ^ 47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a'
               \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake
                    (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F) a') ->
              m' (wa (shadow_of a')) = m (wa (shadow_of a'))
              /\ (wview psegsAUS m (wa (shadow_of a')) <> None -> wview psegsAUS m' (wa (shadow_of a')) <> None)).
    { intros a' R H. pose proof (SHR a' R) as SR. destruct (O_sh (shadow_of a') SR) as [NX NS].
      apply KPe; [lia| | exact NX| exact NS].
      right; right; right. exists a'. split; [exact H| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shad_shadow_of]. }
    assert (KH : forall a', 0 <= a' < 2 ^ 47 ->
              (ATOP <= a' < 2 ^ 47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a'
               \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake
                    (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F) a') ->
              rdk m m' (shadow_of a')).
    { intros a' R H. destruct (KHe a' R H) as [E W]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. }
     
    assert (EA : d_arena d' = d_arena d) by (rewrite ZE; destruct d; reflexivity).
    assert (EP : d_prog d' = d_prog d) by (rewrite ZE; destruct d; reflexivity).
    assert (EC : d_cfg d' = d_cfg d) by (rewrite ZE; destruct d; reflexivity).
    assert (ET : d_t d' = zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t d'))) (zt_errno (d_t d'))).
    { etransitivity; [exact (f_equal d_t ZE)|]. destruct d; reflexivity. }
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c) by (rewrite ZE; destruct d; exact REL).
    assert (WF' : vm_wf d') by (rewrite ZE; destruct d; destruct WF; constructor; cbn; try assumption; exact AN).
    assert (GZB' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) ->
                   GzBoundS.gz_runU (d_steps d') g) by (rewrite ZE; destruct d; exact GZB).
     
    assert (FS1024 : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cfr)
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.fk_fsize_1024; unfold SAU_V_OFF, SAU_V_SIZE in VSZF; lia).
    assert (INFR' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cfr) (ac_fr F)
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cfr)) (ds_fkblkA FB :: ac_fk F))
      by (right; exact INFR).
    pose proof (ABK _ _ (FKB _ INFR')) as FRB. cbn in FRB.
    assert (V' : VAT psegsAUS m' (V_A F) c).
    { unfold VAT, V_A in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact V|].
      intros x Hx. rewrite vcells_size in Hx. apply (KF _ x INFR'). cbn.
      unfold VSIZE, SAU_V_OFF, SAU_V_SIZE in *. lia. }
    assert (CH' : arena_chain psegsAUS m' (mv_arena c) (d_arena d') LA).
    { rewrite EA. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.arena_chain_keepA; [| exact CH].
      intros b A cs Hb H1 H2 RC. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
      intros x Hx. apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
    assert (SC' : scratch_okA m' d' LA).
    { destruct SC as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCI & SCO & SCD & SCW
                      & J1 & J2 & J3).
      unfold scratch_okA. rewrite ET.
      destruct (zt_flags_setA (d_t d) (zt_sys (d_t d')) (zt_errno (d_t d'))) as (Z1 & Z2 & Z3 & Z4).
      rewrite Z1, Z2, Z3, Z4. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (IN : forall p A sz, In (p, A, sz) [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                   In (p, A, sz) (ac_lb F ++ LA))
        by (intros p A sz Hi; apply in_or_app; right; rewrite ELA; apply in_or_app; right; exact Hi).
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SCI|]. intros x Hx. cszA Hx.
               apply (DK AddrAUS.d_sc_in 8 x); [vm_compute; reflexivity| vm_compute; reflexivity| lia]. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SCO|]. intros x Hx. cszA Hx.
               apply (DK AddrAUS.d_sc_out 8 x); [vm_compute; reflexivity| vm_compute; reflexivity| lia]. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SCD|]. intros x Hx. cszA Hx.
               apply (DK AddrAUS.d_sc_dict 8 x); [vm_compute; reflexivity| vm_compute; reflexivity| lia]. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SCW|]. intros x Hx. cszA Hx.
               apply (DK AddrAUS.d_sc_win 8 x); [vm_compute; reflexivity| vm_compute; reflexivity| lia]. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact J1|]. intros x Hx. cszA Hx.
               apply (KB (p1, A1, 8208) x); [apply IN; cbn; tauto| unfold ab3_addr, ab3_size; cbn; lia]. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact J2|]. intros x Hx. cszA Hx.
               apply (KB (p2, A2, 16400) x); [apply IN; cbn; tauto| unfold ab3_addr, ab3_size; cbn; lia]. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact J3|]. intros x Hx. cszA Hx.
      apply (KB (p3, A3, 32784) x); [apply IN; cbn; tauto| unfold ab3_addr, ab3_size; cbn; lia]. }
    assert (FK1 : forall x, RSTDOUT <= x < RSTDOUT + 232 -> rdk m m' x).
    { destruct ACI_FILE as (iv & IN & L1 & L2). intros x Hx.
      pose proof (offb_ok RSTDOUT 232 x ltac:(vm_compute; reflexivity) Hx) as (NW & NS).
      destruct (KIe iv x IN ltac:(lia) ltac:(intros Q; apply NW; lia) NS) as [E W].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (BK1 : forall x, RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024 -> rdk m m' x).
    { destruct ACI_BUF as (iv & IN & L1 & L2). intros x Hx.
      pose proof (offb_ok RSTDOUT_BUF 1024 x ltac:(vm_compute; reflexivity) Hx) as (NW & NS).
      destruct (KIe iv x IN ltac:(lia) ltac:(intros Q; apply NW; lia) NS) as [E W].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (SOF' : stdout_file m' (psa_so s')).
    { rewrite SO. destruct SOF as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|].
               intros x Hx. cszA Hx. apply FK1. lia. }
      split; [exact F2|].
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|].
               intros x Hx. cszA Hx. apply BK1. lia. }
      split; [exact F4|]. split; [exact F5| exact F6]. }
    assert (INBb : In (ac_buf F) (ac_lb F ++ LA)) by (apply in_or_app; left; exact INB).
    assert (PAY' : bytes_at psegsAUS m' (ac_pay F) (to_bytes (d_prog d'))).
    { rewrite EP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact PAY|]. intros i Hi.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
      apply (proj1 (KB (ac_buf F) (ac_pay F + Z.of_nat i) INBb ltac:(lia))). }
    assert (CFG' : bytes_at psegsAUS m' (ac_cfg F) (to_bytes (d_cfg d'))).
    { rewrite EC. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact CFG|]. intros i Hi.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
      apply (proj1 (KB (ac_buf F) (ac_cfg F + Z.of_nat i) INBb ltac:(lia))). }
    assert (B2' : ac_cfg F + zlength (d_cfg d') <= ac_pay F) by (rewrite EC; exact B2).
    assert (B3' : ac_pay F + zlength (d_prog d') <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)) by (rewrite EP; exact B3).
    assert (RELK : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= x
                             < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> rdk m m' x).
    { intros x Hx. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep_none;
        [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP x Hx)
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP' x Hx)]. }
    assert (SOP' : astdout_ptr_cells m').
    { destruct SOP as [U1 U2]. split.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact U1|]. intros x Hx. cszA Hx.
        apply RELK. clear - Hx. unfold A_GOT_STDOUT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI in *. lia.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact U2|]. intros x Hx. cszA Hx.
        apply RELK. clear - Hx. unfold A_STDOUT_CONST, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI in *. lia. }
    assert (ST' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [_ STH].
      pose proof (stk_keepA m m' sp (ac_sp F) STH (fun a Ha => KS a ltac:(lia))) as STH'.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_merge psegsAUS m' (ac_lo F) sp (ac_sp F) STK' STH' ltac:(lia)). }
    assert (SHZ'' : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzFrameShadowAU.shz0_keepSA;
        [exact SHZ| lia| unfold ARM_STACK_A; lia|].
      intros a' Ha'. apply KH; [lia| left; lia]. }
    assert (SHW'' : stk_shw psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shw in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzFrameShadowAU.shw_keepSA;
        [exact SHW| lia| unfold ARM_STACK_A; lia|].
      intros a' Ha'. apply KH; [lia| left; lia]. }
    assert (VSZ' : shz0 psegsAUS m' (V_A F) SAU_V_SIZE).
    { unfold V_A in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzFrameShadowAU.shz0_keepSA;
        [exact VSZ| unfold SAU_V_OFF in *; lia| unfold SAU_V_SIZE; lia|].
      intros a' Ha'. apply KH; [unfold SAU_V_OFF, SAU_V_SIZE in *; destruct FRB as [[L1 L2]|[L1 L2]]; lia|].
      right; right. exists cfr, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cfr).
      split; [apply in_or_app; right; exact INFR'| unfold SAU_V_OFF, SAU_V_SIZE in *; lia]. }
    assert (HPa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG' (psa_m s')
                    ((map to_ablock (ac_lb F ++ LA ++ LBL') ++ [ds_fkblkA FB]) ++ ac_fk F) m')
      by (rewrite <- app_assoc; exact HP').
    assert (VH' : vhull_okA RNG' m' (V_A F)).
    { destruct VH as (VHW & VHR). unfold V_A in *.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.vhullA_in_frame1 (ac_fr F)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cfr) AFR
                    ltac:(destruct FRB as [[L1 L2]|[L1 L2]]; lia) FS1024) as (VH1 & _ & _ & VH4 & VH5).
      split.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzFrameShadowAU.shw_keepSA; [exact VHW| lia| lia|].
        intros a' Ha'. apply KH; [destruct FRB as [[L1 L2]|[L1 L2]]; lia|].
        right; right. exists cfr, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cfr).
        split; [apply in_or_app; right; exact INFR'| lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPK| exact VHR|].
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.vhull_zapart AI F _ _ _ _ (actx_okA_site F AOK) HPa). }
    assert (PENV' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG' m').
    { destruct PENV as (PM & PR). split.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdKillCloseAS.penvA_m_keepXA AI
          ltac:(destruct ACI_BUFH as (iv & IN & L & H); exists iv; split; [exact IN|]; cbn in L,H |- *; split;lia) ACI_RSEG m m');
          [| | exact HP| exact HP'| | exact PM].
        + intros a Ha. destruct Ha as [Ha|Ha].
          * destruct ACI_SSP as (iv & IN & L1 & L2).
            pose proof (offb_ok AddrAUS.d___stack_chk_guard 8 a ltac:(vm_compute; reflexivity) Ha) as (NW & NS).
            apply (KIe iv a IN); [lia| intros Q; apply NW; lia| exact NS].
          * destruct ACI_RSEG as (iv & IN & L1 & L2).
            pose proof (offb_ok AddrAUS.img_lo (AddrAUS.seg1_lo + 0x1000 - AddrAUS.img_lo) a ltac:(vm_compute; reflexivity)
                          ltac:(lia)) as (NW & NS).
            apply (KIe iv a IN); [lia| intros Q; apply NW; lia| exact NS].
        + intros a' Ha'. destruct Ha' as (iv & IN & R).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
          apply KHe; [lia| right; left; exists iv; split; [exact IN| exact R]].
        + intros x HX. destruct ACI_BUFH as (iv & IN & LO & HI).
          let l := eval vm_compute in (AsanEmbed.shad (Stdio_kit.r_rlo Stdio_kit.RBstdout)) in
          let h := eval vm_compute in (AsanEmbed.shad (Stdio_kit.r_rhi Stdio_kit.RBstdout)) in
          change (l<=x<h) in HX.
          replace x with (shadow_of ((x-2147450880)*8)) by
            (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations;lia).
          apply KHe; [lia|]. right;left. exists iv; split;[exact IN|cbn in LO,HI;lia].
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.penvA_rng_fpk _ _ _ FPK PR). }
    assert (SIO : forall a, AddrAUS.d_sc_io + n <= a < AddrAUS.d_sc_io + 32769 ->
                  m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
    { intros a Ha. destruct ACI_DSLC as (iv & IN & L1 & L2).
      pose proof (xoffb_ok AddrAUS.d_sc_io 32769 a ltac:(vm_compute; reflexivity) ltac:(lia)) as NS.
      apply (KIe iv a IN); [lia| lia| exact NS]. }
    assert (SB' : sbufs_cellsA m').
    { destruct SB as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)). destruct WIO as (junk & WJ).
      split; [| split; [| split]].
      - apply (rw_cells_rejunk_mrdA m m' AddrAUS.d_sc_io 32769 io S1).
        + intros i Hi. replace (Z.of_nat 32769) with 32769 in Hi by reflexivity.
          destruct (Z_lt_ge_dec i n) as [LT|GE].
          * apply (rw_cells_CB_byteA m' AddrAUS.d_sc_io (Z.to_nat n) junk i WJ). rewrite Z2Nat.id by lia. lia.
          * destruct (rw_cells_CB_byteA m AddrAUS.d_sc_io 32769 io i S1
                        ltac:(replace (Z.of_nat 32769) with 32769 by reflexivity; lia)) as [b B].
            exists b. destruct (SIO (AddrAUS.d_sc_io + i) ltac:(lia)) as [E _]. rewrite (mrd_eq_ofA m m' _ E). exact B.
        + intros i Hi. replace (Z.of_nat 32769) with 32769 in Hi by reflexivity.
          destruct (Z_lt_ge_dec i n) as [LT|GE].
          * apply (rw_cells_CB_wviewA m' AddrAUS.d_sc_io (Z.to_nat n) junk i WJ). rewrite Z2Nat.id by lia. lia.
          * destruct (SIO (AddrAUS.d_sc_io + i) ltac:(lia)) as [_ W]. apply W.
            apply (rw_cells_CB_wviewA m AddrAUS.d_sc_io 32769 io i S1).
            replace (Z.of_nat 32769) with 32769 by reflexivity. lia.
      - exists fb. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact S2|]. intros x Hx. cszA Hx.
        apply (DK AddrAUS.d_sc_file 65536 x); [vm_compute; reflexivity| vm_compute; reflexivity| lia].
      - exists sa. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact S3|]. intros x Hx. cszA Hx.
        apply (DK AddrAUS.d_sc_astr 40001 x); [vm_compute; reflexivity| vm_compute; reflexivity| lia].
      - exists sw. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact S4|]. intros x Hx. cszA Hx.
        apply (DK AddrAUS.d_ser_win 32768 x); [vm_compute; reflexivity| vm_compute; reflexivity| lia]. }
     
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo.
      cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
      refine (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj LR' (conj SCHED' (conj SOF' (conj PAY'
             (conj CFG' (conj B1 (conj B2' (conj B3' (conj ERR' (conj SOP' (conj MEMI' (conj ST' (conj AUX' (conj (H_RTC2 m' RTC')
             (conj SHZ'' (conj SHW'' (conj VSZ' (conj GSZ' (conj VH' (conj PENV' (conj eq_refl (conj SYSC' (conj SB'
             GZB'))))))))))))))))))))))))))))). }
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_ok AI F RNG RNG' RNG' (psa_m s') _ m' AOK HPa FPK FP)|].
    split.
    { intros a Ha HC. unfold aclientA, winArmSAU, winVA in HC. cbn [ac_sp ac_lb ac_fk ac_fr] in HC.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      - destruct (O_hi a ltac:(lia)) as [NX NS]. apply KPe; [exact Ha| left; lia| exact NX| exact NS].
      - assert (HbL : In b (ac_lb F ++ LA)) by (apply in_or_app; left; exact Hb).
        destruct (O_blk b a HbL Hr) as [NX NS]. apply KPe; [exact Ha| | exact NX| exact NS].
        right; right; left. exists (to_ablock b).
        split; [apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb|].
        destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn in Hr |- *. lia.
      - destruct (O_fk b a Hb Hr) as [NX NS]. apply KPe; [exact Ha| | exact NX| exact NS].
        right; right; left. exists b. split; [apply in_or_app; right; exact Hb| exact Hr].
      - destruct Hi as (iv & IN & R).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as I1.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in I1.
        apply KPe; [exact Ha| right; left; exists iv; split; [exact IN| exact R]| |].
        + intros Xa. destruct (OX a Xa) as [(b & _ & Rb & [[L1 L2]|[L1 L2]])|W]; [lia| lia|].
          apply NA. unfold alib_w. left. lia.
        + intros Q. apply NA. unfold alib_w. destruct Q as [Q|[Q|Q]].
          * left. lia.
          * right; right; right. exact Q.
          * left. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_fpSAU in Q. lia.
      - destruct Ha' as [Hs|(b & Hb & Hr)].
        + apply KHe; [lia| left; lia].
        + pose proof (ABK _ _ (FKB b Hb)) as BB.
          assert (R' : 0 <= a' < 2 ^ 47) by (destruct BB as [[L1 L2]|[L1 L2]]; lia).
          destruct b as [[q|cl] A k].
          * assert (INb : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap q) A k)
                               (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F))
              by (apply in_or_app; right; exact Hb).
            assert (INb' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap q) A k)
                                (map to_ablock (ac_lb F ++ LA ++ LBL') ++ ds_fkblkA FB :: ac_fk F))
              by (apply in_or_app; right; exact Hb).
            cbn in Hr.
            destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A k a'
                        HP INb HP' INb' Hr) as [E W].
            split; [exact E| intros _; exact W].
          * apply KHe; [exact R'| right; right; exists cl, A, k; split; [apply in_or_app; right; exact Hb| cbn in Hr; exact Hr]]. }
    split; [exact KS|].
    split; [exact FC'|]. split; [exact ND'| exact IDS'].
  Qed.
End GzArmCallAf.
