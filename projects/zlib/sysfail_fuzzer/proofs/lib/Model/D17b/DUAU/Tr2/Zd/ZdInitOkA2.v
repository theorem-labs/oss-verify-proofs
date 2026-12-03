(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate DeflInitLib DeflateApi2
  DeflateLz Trees Api14.
Import -(notations) ZIface DeflateState DeflateLz Trees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require A_di5F. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdInitRstA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdInitRsA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdInitOkA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitOkU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitCellU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqInitU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdReset2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdResetU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A_deffInitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ArmStmtA.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma cbsz4096A : forall l, Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 4096 l]) = 4096.
Proof. intros l. reflexivity. Qed.

 
Lemma aef_cells_munchI : forall W (m m' : word -> option byte) (d : DS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_EXT m d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m m' ->
  (forall X n, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_BLOCK <= X /\ X + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_BLOCK + 24) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_EXT <= X /\ X + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_EXT + 4096) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W X n) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_EXT m' d.
Proof.
  intros W m m' d (A1 & A2 & A3 & (rest & RL & A4)) MU WM DJ.
  split; [eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact A4| exact MU| exact WM| apply DJ; right; rewrite cbsz4096A; lia].
Qed.

 
Lemma srep_at_HAA : forall za zf hdr m L HA HA' pv z ds S p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA' pv z ds S p 0.
Proof.
  intros za zf hdr m L HA HA' pv z ds S p G (ZS & PS & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PS (conj S0 (conj S8 (conj SH (conj _ R)))))). rewrite G. unfold ZRepA.gzh_addrA. reflexivity.
Qed.

 
Lemma lm_twinA : forall body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B, 0 <= wr <= 2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.lm_init (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_init (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.cs_init OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.zc0)
                                       wr wb9 ml lv st0 B) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm0))
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflInitLib.sLM (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitCellU.bor body) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitCellU.bor bW) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitCellU.bor bP) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitCellU.bor bH)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitCellU.bor bB) b0 bw bp bh bb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.cs_init OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.zc0) wr wb9 ml lv st0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_DEFLATED.
Proof.
  intros body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B Hw.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdReset2U.dr_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb (Deflate.cs_init OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.zc0)
                                 wr wb9 ml lv st0 B) zstrm0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.twin_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) as E1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.reset_twin body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B Hw) as E2.
  change (mkZCall [] 0 zstrm0) with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.zc0 in E1.
  rewrite E1 in E2.
   
  exact (proj1 (proj1 (pair_equal_spec _ _ _ _) E2)).
Qed.



Lemma lm_twin14A : forall body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B, 0 <= wr <= 2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.lm_init14 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.cs_init OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.zc0)
                                      wr wb9 ml lv st0 B) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm0)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflInitLib.sLM (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitCellU.bor body) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitCellU.bor bW) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitCellU.bor bP) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitCellU.bor bH)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitCellU.bor bB) b0 bw bp bh bb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.cs_init OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.zc0) wr wb9 ml lv st0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_DEFLATED.
Proof.
  intros body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B Hw.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdReset2U.dr14_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb (Deflate.cs_init OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.zc0)
                                   wr wb9 ml lv st0 B) zstrm0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.twin_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) as E1.
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdReset2U.dr14_eq (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb (Deflate.cs_init OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.zc0)
                                wr wb9 ml lv st0 B) zstrm0 eq_refl) in E1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.reset_twin body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B Hw) as E2.
  change (mkZCall [] 0 zstrm0) with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitOkU.zc0 in E1.
  rewrite E1 in E2.
  exact (proj1 (proj1 (pair_equal_spec _ _ _ _) E2)).
Qed.

Lemma nodup_app_notinA {X : Type} : forall (l1 l2 : list X) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  cbn [app] in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct H1 as [<-|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND H1 H2)].
Qed.

 
Section NewBlk.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  Lemma in_oldA : forall (NL OB : list ablk3) (FK : list ablock) b,
    In b (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock OB ++ FK) -> In b (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ OB) ++ FK).
  Proof. intros NL OB FK b Hb. rewrite map_app, <- app_assoc. apply in_or_app. right. exact Hb. Qed.

   
  Lemma blk_bandA : forall L RNG st LB (m : mem) (blk : ablk3) x, AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk).
  Proof.
    intros L RNG st LB m [[p A] k] x HP IN X R. unfold to_ablock, ab3_addr, ab3_size in IN, R. cbn [fst snd] in IN, R.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP IN)
      as (_ & (ABK & _) & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold SHB, HIGHMEM_LO in X. lia.
  Qed.

   
  Lemma aclient_split2A : forall L RNG st (NL OB : list ablk3) (FK : list ablock) (m : mem) SP a,
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ OB) ++ FK) m -> aclient (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock OB ++ FK) SP a -> SP <= a \/ a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP.
  Proof.
    intros L RNG st NL OB FK m SP a HP X. pose proof (@ATOP_lo rc) as AL.
    destruct X as [X|[X|[X|X]]]; [left; lia| right| right| right].
    - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
    - destruct X as (b & Hb & R).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (in_oldA NL OB FK b Hb))
        as (_ & _ & B). lia.
    - destruct X as (a' & Ha' & ->).
      assert (A47 : a' < 2^47).
      { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A & n & Hin & R)]]; [lia| |].
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (in_oldA NL OB FK _ Hin)) as (_ & _ & B).
          cbn in B. lia. }
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma newblk_not_clientA : forall L RNG st (NL OB : list ablk3) (FK : list ablock) (m : mem) p A k SP a,
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ OB) ++ FK) m -> In (p, A, k) NL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= SP -> A <= a < A + k ->
    ~ aclient (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock OB ++ FK) SP a.
  Proof.
    intros L RNG st NL OB FK m p A k SP a HP IN SPT R HC.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (INB : In (to_ablock (p, A, k)) (map to_ablock (NL ++ OB) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact IN).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP INB)
      as (_ & (ABK & _) & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INB) as (_ & _ & BT).
    unfold to_ablock in BT. cbn in BT.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    destruct HC as [X|[X|[X|X]]].
    - lia.
    - destruct X as (iv & Hiv & R'). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
    - destruct X as (bb & Hbb & R').
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      assert (NE : to_ablock (p, A, k) <> bb).
      { intros <-. rewrite map_app, <- app_assoc in ND.
        apply (nodup_app_notinA (map to_ablock NL) (map to_ablock OB ++ FK) (to_ablock (p, A, k)) ND); [| exact Hbb].
        apply in_map. exact IN. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INB
                    (in_oldA NL OB FK bb Hbb) NE) as DJ.
      unfold to_ablock in DJ. cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      lia.
    - destruct X as (a' & Ha' & ->).
      assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [Ha'|[(iv & Hiv & R')|(cls & A1 & n1 & Hin & R')]]; [lia| |].
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as B'.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (in_oldA NL OB FK _ Hin)) as (B0 & _ & B).
          cbn in B0, B. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in R.
      rewrite Z.shiftr_div_pow2 in R by lia. Z.div_mod_to_equations. lia.
  Qed.

  

  Definition kiv (NL : list ablk3) (pv SP : Z) (iv : Z * Z) : Prop :=
    (exists p A k, In (p, A, k) NL /\ A <= fst iv /\ snd iv <= A + k)
    \/ (pv <= fst iv /\ snd iv <= pv + 112) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= fst iv /\ snd iv <= SP).

   
  Lemma munch_keep_newA : forall L RNG st (NL OB : list ablk3) (FK : list ablock) (mh m m' : mem) W SP pv a,
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ OB) ++ FK) mh -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> Forall (kiv NL pv SP) W ->
    0 <= a < 2^64 -> aclient (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock OB ++ FK) SP a -> ~ (pv <= a < pv + 112) ->
    m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a).
  Proof.
    intros L RNG st NL OB FK mh m m' W SP pv a HP SPT MU FW Ha HC NP.
    apply MU. rewrite Mem.wa_unsigned by lia. clear MU.
    pose proof (aclient_split2A L RNG st NL OB FK mh SP a HP HC) as SPL.
    induction FW as [|[l h] W' Hiv FW' IH]; cbn [outside]; [exact I|]. split; [|exact IH].
    unfold kiv in Hiv. cbn [fst snd] in Hiv. intros R.
    destruct Hiv as [(p & A & k & IN & B1 & B2)|[(B1 & B2)|(B1 & B2)]].
    - exact (newblk_not_clientA L RNG st NL OB FK mh p A k SP a HP IN SPT ltac:(lia) HC).
    - apply NP. lia.
    - lia.
  Qed.

   
  Lemma shadow_client2A : forall LB SP a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= a < 2^47 -> aclient LB SP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of a).
  Proof.
    intros LB SP a Ha. right; right; right. exists a. split; [left; exact Ha|].
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
    lia.
  Qed.

  Lemma aclient_lower2A : forall LB SP SP' a, SP' <= SP -> aclient LB SP a -> aclient LB SP' a.
  Proof. intros LB SP SP' a H [X|X]; [left; lia| right; exact X]. Qed.

  

  Lemma aef_cells_presO : forall LB SP (m m' : mem) (d : DS),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_EXT m d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.PAEF_EXT m' d.
  Proof.
    intros LB SP m m' d (A1 & A2 & A3 & (rest & RL & A4)) (_ & (iv1 & Hiv1 & I1 & I2) & (iv2 & Hiv2 & J1 & J2)) PR.
    assert (K : forall X cs, rw_cells psegs m X cs ->
              (forall x, X <= x < X + Z.of_nat (cells_size cs) ->
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI x) ->
              rw_cells psegs m' X cs).
    { intros X cs H HX. pose proof H as [_ (W0 & W1 & _)].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi.ZiRepLawsA.rw_cells_keepK; [exact H|].
      intros x R. exact (proj1 (PR x ltac:(lia) (or_intror (or_introl (HX x R))))). }
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX in *.
    split; [apply K; [exact A1|]; intros x Hx; exists iv1; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat] in Hx;
            split; [exact Hiv1| lia]|].
    split; [apply K; [exact A2|]; intros x Hx; exists iv1;
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; split; [exact Hiv1| lia]|].
    split; [apply K; [exact A3|]; intros x Hx; exists iv1;
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; split; [exact Hiv1| lia]|].
    exists rest. split; [exact RL|]. apply K; [exact A4|]. intros x Hx. exists iv2.
    rewrite cbsz4096A in Hx. split; [exact Hiv2| lia].
  Qed.
End NewBlk.
