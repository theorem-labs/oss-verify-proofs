(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ir2StmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2StmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iinitStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2FS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_initRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiInitCellA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Lemma fresh_splitA : forall (m : word -> option byte) pv,
  rw_cells psegsAUS m pv A_i2wStmt.fresh_zstreamA <->
  rw_cells psegsAUS m pv [CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ rw_cells psegsAUS m (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0)
  /\ rw_cells psegsAUS m (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)].
Proof.
  intros m pv.
  assert (E : rw_cells psegsAUS m pv A_i2wStmt.fresh_zstreamA <->
              rw_cells psegsAUS m pv ([CB 48 (repeat (Z_to_bv 8 0) 48)]
                                   ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0
                                   ++ [CB 24 (repeat (Z_to_bv 8 0) 24)])).
  { split; intros H; (eapply Stdio_pure.rw_cells_recast; [exact H| | |]); cbn; repeat split; reflexivity. }
  rewrite E, !rw_cells_app. cbn [cells_size csize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm app length Nat.add].
  replace (pv + Z.of_nat 48 + Z.of_nat 40) with (pv + 88) by lia. replace (pv + Z.of_nat 48) with (pv + 48) by lia.
  reflexivity.
Qed.

Lemma aef_cells_munchA : forall W (m m' : word -> option byte) (d : DS),
  aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegsAUS m m' ->
  (forall X n, (PAEF_BLOCK <= X /\ X + n <= PAEF_BLOCK + 24) \/ (PAEF_EXT <= X /\ X + n <= PAEF_EXT + 4096) -> disjoint_from W X n) ->
  aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (A1 & A2 & A3 & (rest & RL & A4)) MU WM DJ.
  split; [eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply DJ; left; cbn; lia]|].

  exists rest. split; [exact RL|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM| apply DJ; right;
    lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end; lia].
Qed.

Section I2wA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Hypothesis MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.asan_memset_run6aF.

  Lemma implMDA_nolog_retA : forall {A} RNG (d : DS) s Q ms t (a : A),
    evtF psegsAUS RNG (Q (a, sd_alloc_n d t) s RNG) ms ->
    implMDA RNG (bindD (replayD (amallocD RESV) afreeD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) [])
                       (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 t)) (fun _ => retD a)) d) s Q ms.
  Proof. intros A RNG d s Q ms t a H. exact H. Qed.

  Lemma aclient_splitA : forall L RNG st LB (m : word -> option byte) SP a, AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB SP a -> SP <= a \/ a < ATOP.
  Proof.
    intros L RNG st LB m SP a HP X. pose proof (@ATOP_lo rc) as AL.
    destruct X as [X|[X|[X|X]]]; [left; lia| right| right| right].
    - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B. lia.
    - destruct X as (b & Hb & R).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (_ & _ & B). lia.
    - destruct X as (a' & Ha' & ->).
      assert (A47 : a' < 2^47).
      { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A & n & Hin & R)]]; [lia| |].
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B. lia.
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (_ & _ & B).
          cbn in B. lia. }
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  Qed.

  Lemma aclient_lowerA : forall LB SP SP' a, SP' <= SP ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB SP a ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB SP' a.
  Proof. intros LB SP SP' a H [X|X]; [left; lia| right; exact X]. Qed.

  Lemma hpres_rw_cellsA : forall LB SP X (m m' : word -> option byte) A cs,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI LB SP X m m' -> rw_cells psegsAUS m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB SP x /\ ~ X x) ->
    rw_cells psegsAUS m' A cs.
  Proof.
    intros LB SP X m m' A cs HPR RW K. pose proof RW as [_ (W0 & W1 & _)].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.rw_cells_keepK; [exact RW|].
    intros x R. destruct (K x R) as [C NX]. exact (proj1 (HPR x ltac:(lia) C NX)).
  Qed.

  Lemma munch_keepA : forall W (m m' : word -> option byte) x, munch W m m' -> 0 <= x < 2^64 -> outside W x ->
    m' (Mem.wa x) = m (Mem.wa x).
  Proof. intros W m m' x MU Hx O. apply MU. rewrite Mem.wa_unsigned by lia. exact O. Qed.

  Lemma shadow_clientA : forall LB SP a, ATOP <= a < 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB SP (shadow_of a).
  Proof.
    intros LB SP a Ha. right; right; right. exists a. split; [left; exact Ha|].
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
    lia.
  Qed.

  Lemma ai2A_fp_monoA : forall RNG RNG' sp pv, ITreeAU2.fp_le RNG RNG' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG sp pv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG' sp pv.
  Proof.
    intros RNG RNG' sp pv HL (F1 & F2 & F3 & F4).
    refine (conj _ (conj _ (conj _ _))); eapply ITreeAU2.rng_fp_le; eassumption.
  Qed.

  Lemma ai2A_fp_fpkA : forall L RNG RNG' sp pv,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk L RNG RNG' ->
    ATOP <= sp - 80 - 144 -OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart L pv 112 -> rng RNG' (shadow_of pv) 14 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG sp pv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG' sp pv.
  Proof.
    intros L RNG RNG' sp pv K HS HZ HSH (F1 & F2 & F3 & F4).
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact F1|];
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img;
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI; lia|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact F2|];
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop; lia|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact F3| exact HZ]| exact HSH].
  Qed.

  Lemma blk_fpkA : forall L RNG st LB (m : word -> option byte) p A n pv k, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) LB ->
    A <= pv -> pv + 8 * k <= A + n -> 0 <= k ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart L pv (8 * k) /\ rng RNG (shadow_of pv) k.
  Proof.
    intros L RNG st LB m p A n pv k HP HB H1 H2 Hk.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP HB)
      as (_ & (BK & B0 & BT & B16) & _ & BS & _).
    split.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_ablk.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_sub; [exact BK| lia| lia].
    - eapply rng_sub; [exact BS| |];
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  Lemma implMDA_retswapA : forall {A B} RNG (l : list zev) (M : DS -> DS) (a : A) (b' : B) (d : DS) s Q1 Q ms,
    implMDA RNG (bindD (replayD (amallocD RESV) afreeD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) l)
                       (fun _ => bindD (modifyD M) (fun _ => retD a)) d) s Q1 ms ->
    (forall d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> evtF psegsAUS RNG' (Q (b', d') s' RNG') ms') ->
    implMDA RNG (bindD (replayD (amallocD RESV) afreeD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) l)
                       (fun _ => bindD (modifyD M) (fun _ => retD b')) d) s Q ms.
  Proof.
    intros A B RNG l M a b' d s Q1 Q ms H K.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ZLiftSplitA.implMDA_bindD_invA in H.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ZLiftSplitA.implMDA_bindD_fwdA; [exact H|].
    intros [] d1 s1 RNG1 ms1 H1. cbn [fst snd] in H1.
    change (evtF psegsAUS RNG1 (Q1 (a, M d1) s1 RNG1) ms1) in H1.
    change (evtF psegsAUS RNG1 (Q (b', M d1) s1 RNG1) ms1).
    eapply evtF_cut; [exact H1|]. intros ms2 HQ. exact (K _ _ _ _ HQ).
  Qed.

  Lemma aef_cells_presA : forall LB SP (m m' : word -> option byte) (d : DS),
    aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_ciA CI ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' ->
    aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    intros LB SP m m' d (A1 & A2 & A3 & (rest & RL & A4)) (_ & (iv1 & Hiv1 & I1 & I2) & (iv2 & Hiv2 & J1 & J2)) PR.
    assert (K : forall X cs, rw_cells psegsAUS m X cs ->
              (forall x, X <= x < X + Z.of_nat (cells_size cs) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI x) ->
              rw_cells psegsAUS m' X cs).
    { intros X cs H HX. eapply (hpres_rw_cellsA LB SP (fun _ => False)); [intros a Ha HC _; exact (PR a Ha HC)| exact H|].
      intros x Hx. split; [right; left; exact (HX x Hx)| intros []]. }
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX in *.
    split; [apply K; [exact A1|]; intros x Hx; exists iv1; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat] in Hx;
            split; [exact Hiv1| lia]|].
    split; [apply K; [exact A2|]; intros x Hx; exists iv1; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
            split; [exact Hiv1| lia]|].
    split; [apply K; [exact A3|]; intros x Hx; exists iv1; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
            split; [exact Hiv1| lia]|].
    exists rest. split; [exact RL|]. apply K; [exact A4|]. intros x Hx. exists iv2.
    lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 in Hx end. split; [exact Hiv2| lia].
  Qed.
End I2wA.

Lemma lb_remove_noneA : forall p LB, ~ In p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids LB) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove p LB = LB.
Proof.
  intros p LB. induction LB as [|[k A' n'] LB IH]; intros H; [reflexivity|].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove in *.
  destruct k as [p'|c].
  - assert (NE : p' <> p) by (intros E; apply H; left; exact E).
    rewrite stdpp.list_basics.list.filter_cons_True.
    + f_equal. apply IH. intros X; apply H; right; exact X.
    + cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.abkind_eqb].
      apply N.eqb_neq in NE. rewrite NE. exact I.
  - rewrite stdpp.list_basics.list.filter_cons_True; [f_equal; apply IH; exact H| exact I].
Qed.

Lemma m32_smallA : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x.
Proof.
  intros x Hx. unfold DslBytes.m32, DslBytes.ones32. change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.

Lemma glueA : forall (m : word -> option byte) A A' c cs, rw_cells psegsAUS m A [c] -> A' = A + Z.of_nat (csize c) ->
  rw_cells psegsAUS m A' cs -> rw_cells psegsAUS m A (c :: cs).
Proof.
  intros m A A' c cs H1 E H2. change (c :: cs) with ([c] ++ cs). apply (proj2 (rw_cells_app psegsAUS m A [c] cs)).
  split; [exact H1|]. cbn [cells_size]. rewrite Nat.add_0_r, <- E. exact H2.
Qed.
Lemma unglueA : forall (m : word -> option byte) A c cs, rw_cells psegsAUS m A (c :: cs) ->
  rw_cells psegsAUS m A [c] /\ rw_cells psegsAUS m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply (proj1 (rw_cells_app psegsAUS m A [c] cs)) in H.
  cbn [cells_size] in H. rewrite Nat.add_0_r in H. exact H.
Qed.

Definition bv4 (bs : list byte) (o : nat) : Z := bytes_le_to_Z (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.sl bs o 4).
Definition bv8 (bs : list byte) (o : nat) : Z := bytes_le_to_Z (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.sl bs o 8).

Lemma piece_cbA : forall (m : word -> option byte) A (bs : list byte) (o n : nat),
  rw_cells psegsAUS m A [CB (length bs) bs] -> (o + n <= length bs)%nat ->
  rw_cells psegsAUS m (A + Z.of_nat o) [CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.sl bs o n)].
Proof.
  intros m A bs o n H L.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookF.rw_cells_split_CBA m A (length bs) o bs ltac:(lia) H) as [_ H2].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookF.rw_cells_split_CBA m (A + Z.of_nat o) (length bs - o) n (skipn o bs) ltac:(lia) H2) as [H3 _].
  exact H3.
Qed.

Lemma cb4_cellA : forall (m : word -> option byte) A (bs : list byte), rw_cells psegsAUS m A [CB 4 bs] ->
  rw_cells psegsAUS m A [C4 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H. pose proof H as [[[W _] _] _].
  eapply Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le4_Z_to_bv.
  rewrite <- W at 1. apply ZiInitCellA.le_roundtrip.
Qed.
Lemma cb8_cellA : forall (m : word -> option byte) A (bs : list byte), rw_cells psegsAUS m A [CB 8 bs] ->
  rw_cells psegsAUS m A [C8 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H. pose proof H as [[[W _] _] _].
  eapply Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv.
  rewrite <- W at 1. apply ZiInitCellA.le_roundtrip.
Qed.

Lemma body_cellsA : forall (m : word -> option byte) S (body : list byte), length body = 7176%nat ->
  rw_cells psegsAUS m S [CB 7176 body] ->
  rw_cells psegsAUS m (S + 12) [C4 (Z_to_bv 64 (bv4 body 12))] /\ rw_cells psegsAUS m (S + 24) [C4 (Z_to_bv 64 (bv4 body 24))]
  /\ rw_cells psegsAUS m (S + 28) [C4 (Z_to_bv 64 (bv4 body 28))] /\ rw_cells psegsAUS m (S + 32) [C4 (Z_to_bv 64 (bv4 body 32))]
  /\ rw_cells psegsAUS m (S + 48) [C8 (Z_to_bv 64 (bv8 body 48))] /\ rw_cells psegsAUS m (S + 56) [C8 (Z_to_bv 64 (bv8 body 56))]
  /\ rw_cells psegsAUS m (S + 72) [C4 (Z_to_bv 64 (bv4 body 72))] /\ rw_cells psegsAUS m (S + 76) [C4 (Z_to_bv 64 (bv4 body 76))]
  /\ rw_cells psegsAUS m (S + 80) [C4 (Z_to_bv 64 (bv4 body 80))]
  /\ rw_cells psegsAUS m (S + 96) [C8 (Z_to_bv 64 (bv8 body 96))] /\ rw_cells psegsAUS m (S + 104) [C4 (Z_to_bv 64 (bv4 body 104))]
  /\ rw_cells psegsAUS m (S + 120) [C8 (Z_to_bv 64 (bv8 body 120))] /\ rw_cells psegsAUS m (S + 128) [C8 (Z_to_bv 64 (bv8 body 128))]
  /\ rw_cells psegsAUS m (S + 160) [C8 (Z_to_bv 64 (bv8 body 160))]
  /\ rw_cells psegsAUS m (S + 7160) [C4 (Z_to_bv 64 (bv4 body 7160))]
  /\ rw_cells psegsAUS m (S + 7164) [C4 (Z_to_bv 64 (bv4 body 7164))].
Proof.
  intros m S body LBD H.
  assert (H' : rw_cells psegsAUS m S [CB (length body) body]) by (rewrite LBD; exact H).
  assert (P4 : forall o : nat, Nat.leb (o + 4) 7176 = true -> rw_cells psegsAUS m (S + Z.of_nat o) [C4 (Z_to_bv 64 (bv4 body o))]).
  { intros o Ho. apply cb4_cellA. apply piece_cbA; [exact H'| rewrite LBD; apply Nat.leb_le; exact Ho]. }
  assert (P8 : forall o : nat, Nat.leb (o + 8) 7176 = true -> rw_cells psegsAUS m (S + Z.of_nat o) [C8 (Z_to_bv 64 (bv8 body o))]).
  { intros o Ho. apply cb8_cellA. apply piece_cbA; [exact H'| rewrite LBD; apply Nat.leb_le; exact Ho]. }
  exact (conj (P4 12%nat eq_refl) (conj (P4 24%nat eq_refl) (conj (P4 28%nat eq_refl) (conj (P4 32%nat eq_refl)
           (conj (P8 48%nat eq_refl) (conj (P8 56%nat eq_refl) (conj (P4 72%nat eq_refl) (conj (P4 76%nat eq_refl)
           (conj (P4 80%nat eq_refl) (conj (P8 96%nat eq_refl) (conj (P4 104%nat eq_refl) (conj (P8 120%nat eq_refl)
           (conj (P8 128%nat eq_refl) (conj (P8 160%nat eq_refl) (conj (P4 7160%nat eq_refl) (P4 7164%nat eq_refl)))))))))))))))).
Qed.

Lemma z48_cellsA : forall (m : word -> option byte) A, rw_cells psegsAUS m A [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegsAUS m A [C8 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m (A + 8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsAUS m (A + 16) [C8 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m (A + 24) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegsAUS m (A + 32) [C4 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m (A + 40) [C8 (Z_to_bv 64 0)].
Proof.
  intros m A H.
  assert (H' : rw_cells psegsAUS m A [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0);
                                   C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0)])
    by (eapply Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| cbn; reflexivity| cbn; reflexivity]).
  apply unglueA in H'. destruct H' as [X0 H']. apply unglueA in H'. destruct H' as [X8 H'].
  apply unglueA in H'. destruct H' as [_ H']. apply unglueA in H'. destruct H' as [X16 H'].
  apply unglueA in H'. destruct H' as [X24 H']. apply unglueA in H'. destruct H' as [X32 H'].
  apply unglueA in H'. destruct H' as [_ X40].
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  split; [exact X0|]. split; [at_addr X8|]. split; [at_addr X16|]. split; [at_addr X24|]. split; [at_addr X32| at_addr X40].
Qed.
Lemma z24_cellsA : forall (m : word -> option byte) A, rw_cells psegsAUS m A [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
  rw_cells psegsAUS m A [C4 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m (A + 8) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegsAUS m (A + 16) [C8 (Z_to_bv 64 0)].
Proof.
  intros m A H.
  assert (H' : rw_cells psegsAUS m A [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])
    by (eapply Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| cbn; reflexivity| cbn; reflexivity]).
  apply unglueA in H'. destruct H' as [X0 H']. apply unglueA in H'. destruct H' as [_ H'].
  apply unglueA in H'. destruct H' as [X8 X16]. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  split; [exact X0|]. split; [at_addr X8| at_addr X16].
Qed.
Lemma aii_cellsA : forall (m : word -> option byte) A msg st zah zfh opq,
  rw_cells psegsAUS m A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm msg st zah zfh opq) ->
  rw_cells psegsAUS m A [C8 (Z_to_bv 64 msg)] /\ rw_cells psegsAUS m (A + 8) [C8 (Z_to_bv 64 st)]
  /\ rw_cells psegsAUS m (A + 16) [C8 (Z_to_bv 64 zah)] /\ rw_cells psegsAUS m (A + 24) [C8 (Z_to_bv 64 zfh)]
  /\ rw_cells psegsAUS m (A + 32) [C8 (Z_to_bv 64 opq)].
Proof.
  intros m A msg st zah zfh opq H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm in H.
  apply unglueA in H. destruct H as [X0 H]. apply unglueA in H. destruct H as [X8 H].
  apply unglueA in H. destruct H as [X16 H]. apply unglueA in H. destruct H as [X24 X32].
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  split; [exact X0|]. split; [at_addr X8|]. split; [at_addr X16|]. split; [at_addr X24| at_addr X32].
Qed.

Lemma c44_c8A : forall (m : word -> option byte) A (x y v : Z), rw_cells psegsAUS m A [C4 (Z_to_bv 64 x)] ->
  rw_cells psegsAUS m (A + 4) [C4 (Z_to_bv 64 y)] ->
  v mod 2^32 = x mod 2^32 -> (v / 2^32) mod 2^32 = y mod 2^32 -> rw_cells psegsAUS m A [C8 (Z_to_bv 64 v)].
Proof.
  intros m A x y v H1 H2 E1 E2.
  assert (H : rw_cells psegsAUS m A [C4 (Z_to_bv 64 x); C4 (Z_to_bv 64 y)]) by (eapply glueA; [exact H1| reflexivity| exact H2]).
  eapply Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv.
  assert (B1 : Z_to_le_bytes 4 v = Z_to_le_bytes 4 x)
    by (rewrite <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia); rewrite E1; apply Z_to_le_bytes_mod; cbn; lia).
  assert (B2 : Z_to_le_bytes 4 (v / 2^32) = Z_to_le_bytes 4 y)
    by (rewrite <- (Z_to_le_bytes_mod 4 (v / 2^32) 32) by (cbn; lia); rewrite E2; apply Z_to_le_bytes_mod; cbn; lia).
  rewrite A_initRepA.le8_splitA, B1, B2. reflexivity.
Qed.

Lemma shz0_of_ablockA : forall (m : word -> option byte) (A n P len : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m A n -> 0 <= A -> A + n <= 2^60 -> A mod 8 = 0 ->
  n mod 8 = 0 -> A <= P -> P + len <= A + n -> 0 < len ->
  shz0 psegsAUS m P len.
Proof.
  intros m A n P len SB A0 AN AM NM PA PL L0.
  pose proof (nshz_pos P len ltac:(lia) L0) as Hn.
  unfold shz0, u8ro, bytes_at, shadow_of. rewrite repeat_length.
  assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi.
  set (g := P / 8 + Z.of_nat i - A / 8).
  assert (G0 : 0 <= g) by (subst g; Z.div_mod_to_equations; lia).
  assert (G8 : 8 * g + 8 <= n) by (subst g; Z.div_mod_to_equations; lia).
  specialize (SB g G0 ltac:(lia)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa in SB.
  rewrite Z.shiftr_div_pow2 in SB by lia. change (2 ^ 3) with 8 in SB.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa.
  replace (P / 8 + 2147450880 + Z.of_nat i) with (2147450880 + A / 8 + g) by (subst g; lia).
  rewrite SB. rewrite nth_error_repeat by exact Hi.
  replace (8 * g + 8 <=? n) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

Lemma z16_cellsA : forall (m : word -> option byte) A, rw_cells psegsAUS m A [CB 16 (repeat (Z_to_bv 8 0) 16)] ->
  rw_cells psegsAUS m A [C8 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m (A + 8) [C8 (Z_to_bv 64 0)].
Proof.
  intros m A H.
  assert (H' : rw_cells psegsAUS m A [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])
    by (eapply Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| cbn; reflexivity| cbn; reflexivity]).
  apply unglueA in H'. destruct H' as [X0 X8]. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in X8. exact (conj X0 X8).
Qed.

Lemma shz0_munch_amemA : forall W (m m' : word -> option byte) P len,
  shz0 psegsAUS m P len -> munch W m m' -> Forall (fun iv => amem_rng (fst iv) (snd iv - fst iv)) W ->
  0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2^47 -> shz0 psegsAUS m' P len.
Proof.
  intros W m m' P len H MU FW P0 P8 L0 PH.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [exact P0| exact P8| exact L0| exact H|].
  intros a Ha.
  assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  apply MU. rewrite Mem.wa_unsigned by (unfold SHB in SR; lia).
  clear - FW SR. induction FW as [|[l h] W' Hlh FW' IH]; cbn [outside fst snd] in *; [exact I|].
  split; [| exact IH]. unfold amem_rng, HIGHMEM_LO, SHB in *. lia.
Qed.

Lemma shz0_byteA : forall (m : word -> option byte) P len x, shz0 psegsAUS m P len ->
  shadow_of P <= x < shadow_of P + Z.of_nat (nshz P len) -> AddrAUS.img_hi <= x < 2^64 -> m (Mem.wa x) = Some (Z_to_bv 8 0).
Proof.
  intros m P len x H R X. unfold shz0, u8ro, bytes_at in H. destruct H as (_ & _ & H). rewrite repeat_length in H.
  specialize (H (Z.to_nat (x - shadow_of P)) ltac:(lia)).
  rewrite Z2Nat.id in H by lia. replace (shadow_of P + (x - shadow_of P)) with x in H by lia.
  rewrite nth_error_repeat in H by lia.
  rewrite ref_mrd_overlay in H; [exact H|]. rewrite Mem.wa_unsigned by lia. lia.
Qed.

Lemma ir2_ok_rangesA : forall w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_ok w -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap w <= 7 /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_bits w <= 15.
Proof.
  intros w [O1 O2]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_bits in *.
  destruct (Z.ltb_spec w 0); [lia|]. destruct (Z.ltb_spec w 48) as [H48|H48]; [| lia].
  assert (E : Z.land w 15 = w mod 16) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite E in *. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
Qed.

Lemma car_init2A : forall wb b gr, A_i2ModelA.ir2_okb wb = true ->
  InflateCarDef.CAR (A_i2ModelA.init_st2A gr b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_bits wb)).
Proof.
  intros wb b gr OK. apply A_i2ModelA.ir2_okb_iff in OK.
  eapply (InflateCarrier.car_init2 ivar_16 unit
            (mkHooks (fun _ _ (g : unit) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (Some (b, gr), g)) (fun _ (g : unit) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (tt, g)))
            (mkZCall [] 0 zstrm0) wb tt); [reflexivity|].
  rewrite A_i2ModelA.i2_splitA. unfold sbind at 1. cbn [zalloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind].
  unfold A_i2ModelA.i2k, sbind. cbn [fst snd].
  rewrite (A_i2ModelA.ir2_runA_ok _ (A_i2ModelA.i2s0 gr b) A_i2ModelA.i2z0 wb tt eq_refl eq_refl OK). cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind fst snd].

  change (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (A_i2ModelA.i2s0 gr b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb))
                                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_bits wb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_bits wb))
    with (A_i2ModelA.init_pre2A gr b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_bits wb)).
  unfold A_i2ModelA.i2z0. rewrite A_i2ModelA.reset_init2A. reflexivity.
Qed.
