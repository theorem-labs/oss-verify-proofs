From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack InfBackArrs1 InfBackStart InflateInv.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require ItRec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Callee6ia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbE3aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbEntA4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbEntA4c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module ZB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.
Module IC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.
Module EA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA.IbE3aA.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size.
#[local] Abbreviation in_block := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block.
#[local] Abbreviation in_fake := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake.
#[local] Abbreviation fk_keep := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep.
Notation FKBo c F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

Lemma wa_lensA : forall s L W C, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackArrs1.wa s L W C) = L. Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_workA : forall s L W C, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackArrs1.wa s L W C) = W. Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_codesA : forall s L W C, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackArrs1.wa s L W C) = C. Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_wsizeA : forall s L W C, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackArrs1.wa s L W C) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s. Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_wnextA : forall s L W C, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackArrs1.wa s L W C) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s. Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_saneA : forall s L W C, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackArrs1.wa s L W C) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s. Proof. intros s L W C. destruct s; reflexivity. Qed.


Lemma shz0_of_shz8A : forall (m : word -> option byte) P len, 0 <= P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len.
Proof.
  intros m P len H0 HP HL Hl (r & Hr & Hb). unfold shz0. destruct Hr as [-> | (R1 & R2)].
  - rewrite shz_bytes_zero in Hb by lia. exact Hb.
  - exfalso. assert (E : (P + len - 1) mod 8 = 7) by (Z.div_mod_to_equations; lia). lia.
Qed.


Lemma bytes_keepA : forall LB (m M : mem) A bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A bs -> fk_keep LB m M ->
  (forall i, (i < length bs)%nat -> in_block LB (A + Z.of_nat i)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M A bs.
Proof.
  intros LB m M A bs (H0 & H1 & H) FK IN. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  assert (E : M (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))) by (apply FK; [lia| left; exact (IN i Hi)]).
  rewrite E. reflexivity.
Qed.

Lemma rw_cells_keepA : forall LB (m M : mem) A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> fk_keep LB m M ->
  (forall x, m x <> None -> M x <> None) ->
  (forall i, (i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs)%nat -> in_block LB (A + Z.of_nat i)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M A cs.
Proof.
  intros LB m M A cs [[Hwf HB] HW] FK G IN. split; [split; [exact Hwf|]|].
  - eapply bytes_keepA; [exact HB | exact FK |]. intros i Hi. apply IN. rewrite <- (cells_bytes_length cs Hwf). exact Hi.
  - exact (wr_at_transport psegs m M A _ HW (ShadowKitA.wmono_grow _ m M G)).
Qed.


Lemma bytes_keep_shA : forall LB (m M : mem) P len bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) bs ->
  length bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  (forall x, P <= x < P + len -> in_fake LB x) -> fk_keep LB m M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) bs.
Proof.
  intros LB m M P len bs (H0 & H1 & H) EL HP Hl HPl IF FK. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  rewrite EL in Hi. unfold nshz in Hi. rewrite Z.shiftr_div_pow2 in Hi by lia. rewrite Z.shiftr_div_pow2 in Hi by lia.
  change (2 ^ 3) with 8 in Hi.
  set (a' := Z.max P (8 * (P / 8 + Z.of_nat i))).
  assert (A1 : P <= a' < P + len) by (unfold a'; Z.div_mod_to_equations; lia).
  assert (A2 : shadow_of a' = shadow_of P + Z.of_nat i).
  { unfold a', shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    destruct (Nat.eq_dec i 0) as [->|Ni].
    - rewrite Z.max_l by (Z.div_mod_to_equations; lia). lia.
    - rewrite Z.max_r by (Z.div_mod_to_equations; lia).
      rewrite Z.mul_comm, Z.div_mul by lia. lia. }
  assert (E : M (wa (shadow_of P + Z.of_nat i)) = m (wa (shadow_of P + Z.of_nat i))).
  { rewrite <- A2. unfold wa. apply FK.
    - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - right. exists a'. split; [exact (IF a' A1) | reflexivity]. }
  rewrite E. reflexivity.
Qed.


Ltac blk_side X M8 :=
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
  try lia; first [ exact X | reflexivity | (clear - M8; Z.div_mod_to_equations; lia) ].

Section E3dA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).


  Lemma shz_blkA : forall L RNG st (LBk : list ablock) (m M : mem) F P len b,
    AHEAPa L RNG st (FKBo 0 F :: LBk) M -> fk_keep LBk m M -> In b LBk -> ab_addr b <= P ->
    P + len <= ab_addr b + ab_size b -> 0 < len -> 0 <= P -> P + len <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M P len.
  Proof using.
    intros L RNG st LBk m M F P len [[p | c] A n] HM FK Hb B1 B2 Hl HP HPl H; cbn in B1, B2.
    - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI L RNG st _ M p A n HM
                    (or_intror Hb)) as (_ & (AB1 & AB2 & AB3 & AB4) & _ & _ & SB & _).
      pose proof (@ATOP_hi rc) as AHi.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB1.
      apply (ShzHeapA.shz_of_ablock_any psegs M A n P len SB); [lia | lia | Z.div_mod_to_equations; lia | lia | lia | lia].
    - destruct H as (r & Hr & HB). exists r. split; [exact Hr|].
      eapply bytes_keep_shA; [exact HB | | exact HP | exact Hl | exact HPl | | exact FK].
      + unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        pose proof (nshz_pos P len HP Hl) as Hn. lia.
      + intros x Hx. exists c, A, n. split; [exact Hb | lia].
  Qed.

  Lemma shz0_blkA : forall L RNG st (LBk : list ablock) (m M : mem) F P len b,
    AHEAPa L RNG st (FKBo 0 F :: LBk) M -> fk_keep LBk m M -> In b LBk -> ab_addr b <= P ->
    P + len <= ab_addr b + ab_size b -> 0 < len -> 0 <= P -> P + len <= 2 ^ 47 -> P mod 8 = 0 -> len mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M P len.
  Proof using.
    intros L RNG st LBk m M F P len [[p | c] A n] HM FK Hb B1 B2 Hl HP HPl P8 L8 H; cbn in B1, B2.
    - apply (shz0_of_shz8A M P len HP P8 L8 Hl).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI L RNG st _ M p A n HM
                    (or_intror Hb)) as (_ & (AB1 & AB2 & AB3 & AB4) & _ & _ & SB & _).
      pose proof (@ATOP_hi rc) as AHi.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB1.
      apply (ShzHeapA.shz_of_ablock_any psegs M A n P len SB); [lia | lia | Z.div_mod_to_equations; lia | lia | lia | lia].
    - unfold shz0, u8ro in *. eapply bytes_keep_shA; [exact H | | exact HP | exact Hl | exact HPl | | exact FK].
      + rewrite repeat_length. reflexivity.
      + intros x Hx. exists c, A, n. split; [exact Hb | lia].
  Qed.

  Lemma bstate_cells_sizeA : forall j0 j1 jp j3 j3' j4 w ist, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (ZB.bstate_cellsA j0 j1 jp j3 j3' j4 w ist)) = 7176.
  Proof using. intros. vm_compute. reflexivity. Qed.

  Lemma wr_at_subA : forall (m : mem) a n a' n', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a' n'.
  Proof using.
    intros m a n a' n' (Ha & Hn & H) H1 H2 H3. split; [lia|]. split; [lia|].
    intros i Hi. replace (a' + i) with (a + (a' - a + i)) by lia. apply H. lia.
  Qed.


  Lemma ihl_in_block : forall (LBk : list ablock) P n, ZB.in_heap_listA LBk P n ->
    forall i, (Z.of_nat i < n) -> in_block LBk (P + Z.of_nat i).
  Proof using. intros LBk P n (b & Hb & B1 & B2) i Hi. exists b. split; [exact Hb | lia]. Qed.

  Lemma e3_memA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB : list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)) (FK : list ablock)
      (BM : N -> option (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)) (m M : mem)
      (R0 : bvmap 5 word) (sp lo pv S w cp inp nin F : Z) (j1 j2 : list byte) (pad : word) (ist : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state)
      (win : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (in_null : bool) (bytes : list Z) (ic : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_inst) (oc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_outst),
    let LBk := map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LB ++ FK in
    let v := IC.IBCV sp R0 pv S cp w 32768 nin inp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd ic)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bytes) F (IC.fa_of sp) in
    IC.ibctx v ->

    ZB.brep_infA m BM S w ist ->
    (forall b blk, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA ist) -> BM b = Some blk -> In blk LB) ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.seg0_lo <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.seg1_hi -> m x = None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + ZB.IB_STACK_A <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp ZB.IB_STACK_A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp ZB.IB_STACK_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv (ZB.zstrm_back_in_cellsA nin (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bytes) j1 S j2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv ZB.ZSTRM_SIZE_BA -> ZB.in_heap_listA LBk pv ZB.ZSTRM_SIZE_BA ->
    (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) -> (in_null = false -> fst ic = true) ->
    (in_null = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m nin (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes bytes) /\ 0 < nin) ->
    (in_null = false -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bytes ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m nin (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bytes) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m nin (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bytes) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng nin (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bytes)
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= nin /\ ZB.in_heap_listA LBk nin (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bytes)) ->
    Forall (fun b => 0 <= b < 256) bytes -> ZB.ib_in_nA bytes ic < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd ic) < 2^31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m w [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat ZB.WIN_A) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice win 0 ZB.WIN_A))] ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= w /\ w + ZB.WIN_A <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m w ZB.WIN_A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m w ZB.WIN_A ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize ist <= ZB.WIN_A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len win = ZB.WIN_A -> (forall j, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get win j < 256) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext ist = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane ist = 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m cp (ZB.ibctx_cellsA inp ic oc pad) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m cp ZB.IBC_SIZE_A ->
    ZB.in_heap_listA LBk cp ZB.IBC_SIZE_A ->
    ZB.ibctx_okA ic oc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m inp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (snd ic)) ->
    (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd ic) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m inp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd ic)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m inp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd ic))
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng inp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd ic)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= inp /\ ZB.in_heap_listA LBk inp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd ic))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_calls oc <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_total oc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ZB.IB_LENFIX_A 2048 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ZB.IB_DISTFIX_A 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ZB.IB_ORDER_A 38 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate_table__lbase 62 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate_table__lext 62 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate_table__dbase 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate_table__dext 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->

    AHEAPa L RNG st (FKBo 0 F :: LBk) M -> 0 < F -> F mod 64 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M F 64 ->
    (exists (j0 j1 j2 : word) (junk : list byte),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M F [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 32 junk;
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F))]) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (IC.fa_of sp) 4096 ->
    (forall x : word, ~ (IC.fa_of sp <= bv_unsigned x < sp) ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out (IC.fa_of sp) 4096) (bv_unsigned x) -> M x = m x) ->
    fk_keep LBk m M -> (forall x : word, m x <> None -> M x <> None) ->
    (forall r o, In (r, o) IC.ib_saved ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp - IC.IB_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r)))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (IC.fa_of sp + 352) 8 cp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (IC.fa_of sp + 360) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_out ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (IC.fa_of sp + 448) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (IC.fa_of sp + 456) 8 cp ->
    exists Lr Wr Cr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len Lr = 320 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len Wr = 288 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len Cr = 1444
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackStart.ib_start_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackArrs1.wa ist Lr Wr Cr) win in_null bytes ic oc
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA.IbEntA4c.ib_callmemA v M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackArrs1.wa ist Lr Wr Cr) win bytes ic oc
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_mem AHEAPa L RNG st (FKBo 0 F :: LBk) (IC.fa_of sp) M
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (F + 56) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F).
  Proof using.
    intros L RNG st LB FK BM m M R0 sp lo pv S w cp inp nin F j1 j2 pad ist win in_null bytes ic oc LBk v
      C BR LBin ROD ST AL LS SZ SW ZS ZS0 ZH NULL NB N1 NIN NINS BF IN31 IC31 WC WB WSZ WAW Ws Wl Wbytes Wn Sn
      CC CS0 CH ICOK INB INPS CALLS TLF TDF TOR TLB TLE TDB TDE FKA HM F0 F64 SWF FRC MI RT SZM AGo FKK GR SV C352 C360 C448 C456.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (IC.fa_of_bounds sp) as (Fa1 & Fa2). unfold IC.IB_SAVE in Fa1.
    unfold ZB.IB_STACK_A in LS, SZ, SW. unfold ZB.ZSTRM_SIZE_BA in ZS0, ZH. unfold ZB.IBC_SIZE_A in CS0, CH.
    change ZB.WIN_A with 32768 in WC, WB, WSZ, WAW, Ws, Wl.
    assert (Ei : AddrAU.img_hi = (addr! AddrAU.img_hi)) by reflexivity.
    pose proof C as C'. subst v.
    pose proof (IC.bx_sp _ C') as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (IC.bx_NF _ C') as (CNF1 & CNF2 & CNF3).
    pose proof (IC.bx_ZP _ C') as (CZ1 & CZ2 & CZ3). pose proof (IC.bx_S _ C') as (CS1 & CS2 & CS3).
    pose proof (IC.bx_CP _ C') as (CC1 & CC2 & CC3). pose proof (IC.bx_W _ C') as (CW1 & CW2 & CW3).
    pose proof (IC.bx_INP _ C') as (CI1 & CI2 & CI3). pose proof (IC.bx_NIN _ C') as (NI1 & NI2 & NI3 & NI4).
    pose proof (IC.bx_o_Z _ C') as OZ. pose proof (IC.bx_o_C _ C') as OC. pose proof (IC.bx_o_S _ C') as OS.
    pose proof (IC.bx_o_W _ C') as OW. pose proof (IC.bx_CShi _ C') as CShi.
    cbn [IC.bc_sp IC.bc_R0 IC.bc_ZP IC.bc_S IC.bc_CP IC.bc_W IC.bc_WN IC.bc_NIN IC.bc_INP IC.bc_INN IC.bc_NN IC.bc_NF
         IC.bc_CSP] in *.
    unfold IC.IB_SAVE, IC.IB_NFR, IC.IB_CSTK in *.
    set (FA := IC.fa_of sp) in *.
    assert (ZB0 : 0 <= zlength bytes) by (unfold zlength; lia).
    assert (ZI0 : 0 <= zlength (snd ic)) by (unfold zlength; lia).

    assert (HBB : forall b, In b LBk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab_addr b
                   /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP).
    { intros b Hb. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st _ M b HM
                            (or_intror Hb)). }

    destruct BR as (GA & _ & (j0 & j1' & jp & j3 & j3' & j4 & SC) & BL1 & BL2 & BL3 & SZS & _ & SI & S16).
    destruct GA as (blk & Eb & ES & EN).
    unfold A_hookStmt.HOOK_HDR_A in ES. unfold ZB.ISTATE_SIZE_A in EN, SZS. change AddrAUo.osz_inflate_state with 7176 in EN, SZS.
    assert (IBk : In (ArmStmtA.to_ablock blk) LBk).
    { unfold LBk. apply in_or_app. left. apply in_map. apply (LBin (is_self_blk ist)); [left; reflexivity | exact Eb]. }
    pose proof (HBB _ IBk) as (SB1 & SB2 & SB3).
    cbn [ArmStmtA.to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in SB1, SB2, SB3.
    destruct WB as (bw & IW & W1 & W2).
    assert (IWk : In (ArmStmtA.to_ablock bw) LBk) by (unfold LBk; apply in_or_app; left; apply in_map; exact IW).
    pose proof (HBB _ IWk) as (WB1 & WB2 & WB3).
    cbn [ArmStmtA.to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in WB1, WB2, WB3.
    unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size in W1, W2.
    pose proof ZH as (bz & Hbz & Z1 & Z2). pose proof CH as (bc & Hbc & C1 & C2).
    pose proof (HBB _ Hbz) as (ZB1 & ZB2 & ZB3). pose proof (HBB _ Hbc) as (CB1 & CB2 & CB3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *.

    assert (AGm : MemRel.agree_out ((FA, sp - FA) :: FrameA.fake_out L ++ stk_out FA 4096) m M).
    { intros x Hx. apply AGo; intros H; apply Hx; cbn [MemRel.in_franges]; [left; lia | right; exact H]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HM)
      as (Ly1 & Ly2 & Ly3 & Ly4 & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AF1.

    assert (SC' : rw_cells psegs M S (ZB.bstate_cellsA j0 j1' jp j3 j3' j4 w ist)).
    { apply (rw_cells_keepA LBk m M S _ SC FKK GR). intros i Hi. pose proof (bstate_cells_sizeA j0 j1' jp j3 j3' j4 w ist) as EZ.
      exists (ArmStmtA.to_ablock blk). split; [exact IBk|]. cbn. lia. }
    assert (ZS' : rw_cells psegs M pv (ZB.zstrm_back_in_cellsA nin (zlength bytes) j1 S j2)).
    { apply (rw_cells_keepA LBk m M pv _ ZS FKK GR). intros i Hi. apply (ihl_in_block LBk pv 112 ZH).
      cbn in Hi. lia. }
    assert (CC' : rw_cells psegs M cp (ZB.ibctx_cellsA inp ic oc pad)).
    { apply (rw_cells_keepA LBk m M cp _ CC FKK GR). intros i Hi. apply (ihl_in_block LBk cp 48 CH).
      cbn in Hi. lia. }
    assert (WLEN : Z.of_nat (length (to_bytes (arr_slice win 0 32768))) = 32768).
    { unfold to_bytes. rewrite length_map. pose proof (arr_slice_length win 0 32768) as E. unfold zlength in E. lia. }
    assert (WCb : bytes_at psegs M w (to_bytes (arr_slice win 0 32768))).
    { apply (bytes_keepA LBk m M w _ (EA.rw_cells_bytes_CBA m w _ _ WC) FKK). intros i Hi.
      exists (ArmStmtA.to_ablock bw). split; [exact IWk|]. cbn. lia. }
    assert (WCw : wr_at psegs M w 32768).
    { pose proof (EA.rw_cells_wr_CBA m w _ _ WC) as X. rewrite Z2Nat.id in X by lia.
      exact (wr_at_transport psegs m M w _ X (ShadowKitA.wmono_grow _ m M GR)). }
    assert (NINb : in_null = false -> bytes_at psegs M nin (to_bytes bytes)).
    { intros Hf. apply (bytes_keepA LBk m M nin _ (proj1 (NIN Hf)) FKK). intros i Hi.
      unfold to_bytes in Hi. rewrite length_map in Hi.
      destruct (NINS Hf ltac:(unfold zlength; lia)) as (_ & _ & _ & _ & H).
      apply (ihl_in_block LBk nin _ H). unfold zlength. lia. }
    assert (INPb : bytes_at psegs M inp (to_bytes (snd ic))).
    { apply (bytes_keepA LBk m M inp _ INB FKK). intros i Hi.
      unfold to_bytes in Hi. rewrite length_map in Hi.
      destruct (INPS ltac:(unfold zlength; lia)) as (_ & _ & _ & _ & H).
      apply (ihl_in_block LBk inp _ H). unfold zlength. lia. }

    set (bs := cells_bytes (ZB.bstate_cellsA j0 j1' jp j3 j3' j4 w ist)).
    pose proof (EA.rw_cells_bytesA M S _ SC') as SB. fold bs in SB.
    assert (Lbs : Z.of_nat (length bs) = 7176).
    { unfold bs. rewrite cells_bytes_length by exact (proj1 (proj1 SC')). exact (bstate_cells_sizeA j0 j1' jp j3 j3' j4 w ist). }
    set (Lr := EA.rd_arrA bs 168 2 320). set (Wr := EA.rd_arrA bs 808 2 288). set (Cr := EA.rd_arrA bs 1384 4 1444).
    exists Lr, Wr, Cr.
    assert (EL1 : arr_len Lr = 320) by (apply EA.rd_arrA_len; lia).
    assert (EL2 : arr_len Wr = 288) by (apply EA.rd_arrA_len; lia).
    assert (EL3 : arr_len Cr = 1444) by (apply EA.rd_arrA_len; lia).
    split; [exact EL1|]. split; [exact EL2|]. split; [exact EL3|].
    destruct ICOK as (IC32 & ICb & OT & OCa & OS' & OH).
    split.
    { unfold InfBackStart.ib_start_ok. rewrite wa_lensA, wa_workA, wa_codesA, wa_wsizeA, wa_wnextA, wa_saneA.
      split; [exact EL1|]. split; [exact EL2|]. split; [exact EL3|].
      split.
      { unfold InflateInv.ARRB. split; [| split].
        - intros i Hi. exact (EA.rd_arrA_bound bs 168 2 320 i ltac:(lia) Hi ltac:(lia)).
        - intros i Hi. exact (EA.rd_arrA_bound bs 808 2 288 i ltac:(lia) Hi ltac:(lia)).
        - intros i Hi. exact (EA.rd_arrA_bound bs 1384 4 1444 i ltac:(lia) Hi ltac:(lia)). }
      split; [lia|]. split; [exact Wn|]. split; [exact Sn|]. split; [exact Wl|]. split; [exact Wbytes|].
      split; [exact NB|]. split; [exact N1|]. split; [exact BF|]. split; [exact ICb|].
      unfold ZB.ib_in_nA in IN31.
      split; [exact IN31|]. split; [exact IC31|]. split; [exact OT|].
      split; [lia|]. split; [exact OH|]. exact OS'. }

    assert (DJI : forall P len, 0 <= P -> P + len <= AddrAU.img_hi -> 0 < len ->
              MemRel.disj_franges ((FA, sp - FA) :: FrameA.fake_out L ++ stk_out FA 4096) (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H0 H1 H2 x Hx Hin.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FKA.
      cbn [FrameA.fake_out stk_out app MemRel.in_franges] in Hin.
      clear - Hx Hin H0 H1 H2 FKA AF1 AF2 ALo AHi Fa1 Fa2 LS AL.
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
      rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      rewrite Z2Nat.id in * by (Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia. }
    split.
    { unfold IbEntA4c.ib_callmemA.
      cbn [IC.bc_sp IC.bc_R0 IC.bc_ZP IC.bc_S IC.bc_CP IC.bc_W IC.bc_WN IC.bc_NIN IC.bc_INP IC.bc_INN IC.bc_NN IC.bc_NF
           IC.bc_CSP].
      fold FA. unfold IC.IB_CSTK, IC.IB_NFR, IC.IB_SAVE. rewrite wa_lensA, wa_workA, wa_codesA, wa_wsizeA, wa_wnextA, wa_saneA.
      split.
      { intros x Hx. rewrite (AGo x).
        - apply ROD. unfold IC.RODA_LO, IC.RODA_HI in Hx. exact Hx.
        - unfold IC.RODA_LO, IC.RODA_HI in Hx. assert (E1 : AddrAU.seg1_hi <= AddrAU.img_hi) by (vm_compute; congruence). lia.
        - unfold IC.RODA_LO, IC.RODA_HI in Hx. assert (E1 : AddrAU.seg1_hi <= AddrAU.img_hi) by (vm_compute; congruence).
          cbn [FrameA.fake_out stk_out app MemRel.in_franges].
          unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
          clear - Hx E1 AF1 AF2 ALo Fa1 LS AL. Z.div_mod_to_equations. lia. }
      split; [exact (EA.rw_cells_cell8A M pv _ 56 S ZS' eq_refl)|].
      split; [pose proof (EA.rw_cells_cell8A M pv _ 0 nin ZS' eq_refl) as X; rewrite Z.add_0_r in X; exact X|].
      split; [intros _; exact (EA.rw_cells_cell4A M pv _ 8 (zlength bytes) ZS' eq_refl)|].
      split; [exact (EA.rw_cells_cell4A M S _ 72 (is_wsize ist) SC' eq_refl)|].
      split; [exact (EA.rw_cells_cell8A M S _ 88 w SC' eq_refl)|].
      split; [exact (EA.rw_cells_cell4A M S _ 80 (is_wnext ist) SC' eq_refl)|].
      split; [exact (EA.rw_cells_cell4A M S _ 7160 (is_sane ist) SC' eq_refl)|].
      split; [exact (EA.rd_arrA_cells M S bs 168 2 320 SB ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [exact (EA.rd_arrA_cells M S bs 808 2 288 SB ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [exact (EA.rd_arrA_cells M S bs 1384 4 1444 SB ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [exact (EA.bytes_cells_sliceA M w win 32768 ltac:(lia) WCb)|].
      split.
      { destruct in_null.
        - rewrite (NB eq_refl). intros i Hi. exfalso. unfold zlength in Hi. cbn in Hi. lia.
        - exact (EA.bytes_cells_arrA M nin bytes (NINb eq_refl)). }
      split; [pose proof (EA.rw_cells_cell8A M cp _ 0 inp CC' eq_refl) as X; rewrite Z.add_0_r in X; exact X|].
      split; [exact (EA.rw_cells_cell4A M cp _ 8 (zlength (snd ic)) CC' eq_refl)|].
      split; [exact (EA.rw_cells_cell4A M cp _ 12 (if fst ic then 1 else 0) CC' eq_refl)|].
      split; [exact (EA.rw_cells_cell8A M cp _ 16 (ZArmsGen.ibo_total oc) CC' eq_refl)|].
      split; [exact (EA.rw_cells_cell8A M cp _ 24 (ZArmsGen.ibo_calls oc) CC' eq_refl)|].
      split; [exact (EA.rw_cells_cell4A M cp _ 32 (ZArmsGen.ibo_stopped oc) CC' eq_refl)|].
      split; [exact (EA.rw_cells_cell8A M cp _ 40 (ZArmsGen.ibo_h oc) CC' eq_refl)|].
      split; [intros _; exact (EA.bytes_cells_arrA M inp (snd ic) INPb)|].
      split; [exact C352|]. split; [exact C360|]. split; [exact C448|]. split; [exact C456|].
      split; [exact SV|].

      assert (MST : forall a n, lo <= a -> a + n <= sp -> MemRel.mapped M a n).
      { intros a n H1 H2 x Hx. apply GR. exact (ZdDeflRepA.mapped_of_stkA m lo sp a n ST H1 H2 ltac:(lia) x Hx). }
      destruct FRC as (k0 & k1 & k2 & jk & FRC).
      split; [apply MST; lia|].
      split.
      { apply (EA.mapped_of_wr_atA M F 64); [| right; lia].
        exact (EA.rw_cells_wrA M F _ FRC). }
      split.
      { apply (EA.mapped_of_wr_atA M (shadow_of F) 8).
        - unfold shw in SWF. replace (Z.of_nat (nshz F 64)) with 8 in SWF; [exact SWF|].
          unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          replace ((F + 64 - 1) / 8 - F / 8 + 1) with 8 by (clear - F64; Z.div_mod_to_equations; lia). reflexivity.
        - right. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - CNF1. Z.div_mod_to_equations. lia. }
      split; [apply (EA.mapped_of_wr_atA M pv 112); [exact (EA.rw_cells_wrA M pv _ ZS') | right; lia]|].
      split; [apply (EA.mapped_of_wr_atA M S 7176); [pose proof (EA.rw_cells_wrA M S _ SC') as X;
                rewrite (bstate_cells_sizeA j0 j1' jp j3 j3' j4 w ist) in X; exact X | right; lia]|].
      split; [apply (EA.mapped_of_wr_atA M w 32768); [exact WCw | right; lia]|].
      split; [apply (EA.mapped_of_wr_atA M cp 48); [exact (EA.rw_cells_wrA M cp _ CC') | right; lia]|].
      split; [apply MST; unfold FA in *; lia|].

      pose proof RT as (SHB0 & _).
      pose proof (ShadowE1.shbase_cells s6a_segs M SHB0) as (CSG & CSV).
      split; [exact CSG|]. split; [exact CSV|].

      split; [apply (shz0_blkA L RNG st LBk m M F S 7176 (ArmStmtA.to_ablock blk) HM FKK IBk); blk_side SZS S16|].
      split; [apply (shz0_blkA L RNG st LBk m M F pv 112 bz HM FKK Hbz); blk_side ZS0 CZ3|].
      split; [apply (shz0_blkA L RNG st LBk m M F cp 48 bc HM FKK Hbc); blk_side CS0 CC3|].
      split; [apply (shz_blkA L RNG st LBk m M F w 32768 (ArmStmtA.to_ablock bw) HM FKK IWk); blk_side WSZ CW3|].
      split.
      { intros II0. destruct (INPS II0) as (X1 & _ & _ & _ & (bi & Hbi & I1 & I2)).
        pose proof (HBB _ Hbi) as (IB1 & IB2 & IB3).
        apply (shz_blkA L RNG st LBk m M F inp (zlength (snd ic)) bi HM FKK Hbi); try lia; exact X1. }
      split.
      { intros NN0. destruct in_null; [rewrite (NB eq_refl) in NN0; unfold zlength in NN0; cbn in NN0; lia|].
        destruct (NINS eq_refl NN0) as (X1 & _ & _ & _ & (bi & Hbi & I1 & I2)).
        pose proof (HBB _ Hbi) as (IB1 & IB2 & IB3).
        apply (shz_blkA L RNG st LBk m M F nin (zlength bytes) bi HM FKK Hbi); try lia; exact X1. }
      assert (BLF : 0 <= ZB.IB_LENFIX_A /\ ZB.IB_LENFIX_A + 2048 <= AddrAU.img_hi) by (split; vm_compute; congruence).
      assert (BDF : 0 <= ZB.IB_DISTFIX_A /\ ZB.IB_DISTFIX_A + 128 <= AddrAU.img_hi) by (split; vm_compute; congruence).
      assert (BOR : 0 <= ZB.IB_ORDER_A /\ ZB.IB_ORDER_A + 38 <= AddrAU.img_hi) by (split; vm_compute; congruence).
      split; [exact (ShadowE1.shz0_agree s6a_segs _ m M ZB.IB_LENFIX_A 2048 AGm
                       (DJI ZB.IB_LENFIX_A 2048 ltac:(lia) ltac:(lia) ltac:(lia)) TLF)|].
      split; [exact (ShadowE1.shz0_agree s6a_segs _ m M ZB.IB_DISTFIX_A 128 AGm
                       (DJI ZB.IB_DISTFIX_A 128 ltac:(lia) ltac:(lia) ltac:(lia)) TDF)|].
      split; [exact (ShadowE1.shz_agree s6a_segs _ m M ZB.IB_ORDER_A 38 ltac:(lia) ltac:(lia) AGm
                       (DJI ZB.IB_ORDER_A 38 ltac:(lia) ltac:(lia) ltac:(lia)) TOR)|].

      split.
      { unfold StackA.stk_shz0 in *. unfold stk_shz0 in SZ, SZM.
        assert (K1 : shz0 s6a_segs m (FA - 16384) 12288).
        { apply (IbEntA4a.shz0_mid m (sp - 17024) 17024); [exact SZ | clear - Csp3; Z.div_mod_to_equations; lia | lia
            | clear - Fa2; Z.div_mod_to_equations; lia | lia | lia | reflexivity | reflexivity | lia]. }
        assert (K2 : shz0 s6a_segs M (FA - 16384) 12288).
        { apply (ShadowE1.shz0_agree s6a_segs _ m M _ _ AGm); [| exact K1].
          intros x Hx Hin.
          cbn [FrameA.fake_out stk_out app MemRel.in_franges] in Hin.
          clear - Hx Hin FKA AF1 AF2 ALo AHi Fa1 Fa2 LS AL Csp4.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FKA.
          unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite !Z2Nat.id in * by (Z.div_mod_to_equations; lia).
          Z.div_mod_to_equations. lia. }
        replace 16384 with (8 * (1536 + 512)) by lia. replace 12288 with (8 * 1536) in K2 by lia.
        apply (proj2 (IbStk6a.shz0_split M (FA - 8 * (1536 + 512)) 1536 512
                        ltac:(clear - Fa2; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) ltac:(lia))).
        replace (FA - 8 * (1536 + 512)) with (FA - 16384) by lia. split; [exact K2|].
        replace (FA - 16384 + 8 * 1536) with (FA - 4096) by lia. replace (8 * 512) with 4096 by lia. exact SZM. }
      split; [exact RT|]. split; [exact MI|].

      assert (AWT : forall P n, Callee6a.asan_win m P n -> Callee6a.asan_win M P n).
      { intros P n (Ha & Hn & RLO & RHI & R1 & R2 & R3 & R4 & Hw). split; [exact Ha|]. split; [exact Hn|].
        exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
        unfold shw in *. exact (wr_at_transport psegs m M _ _ Hw (ShadowKitA.wmono_grow _ m M GR)). }
      split; [exact (AWT _ _ WAW)|].
      split; [intros II0; exact (AWT _ _ (proj1 (proj2 (INPS II0))))|].
      intros NN0. destruct in_null; [rewrite (NB eq_refl) in NN0; unfold zlength in NN0; cbn in NN0; lia|].
      exact (AWT _ _ (proj1 (proj2 (NINS eq_refl NN0)))). }
    split.
    {
      constructor.
      - exact HM.
      - exact (ShadowE1.shz_agree s6a_segs _ m M AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) AGm
                 (DJI AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) ltac:(lia)) TLB).
      - exact (ShadowE1.shz_agree s6a_segs _ m M AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) AGm
                 (DJI AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) ltac:(lia)) TLE).
      - exact (ShadowE1.shz0_agree s6a_segs _ m M AddrAU.d_inflate_table__dbase 64 AGm (DJI AddrAU.d_inflate_table__dbase 64 ltac:(lia) ltac:(lia) ltac:(lia)) TDB).
      - exact (ShadowE1.shz0_agree s6a_segs _ m M AddrAU.d_inflate_table__dext 64 AGm (DJI AddrAU.d_inflate_table__dext 64 ltac:(lia) ltac:(lia) ltac:(lia)) TDE).
      - unfold stk_shw, shw, Callee6ia.ITSTK_a, Callee6ia.ITFR_a, Callee6a.AM_STK in *.
        eapply wr_at_subA; [exact (wr_at_transport psegs m M _ _ SW (ShadowKitA.wmono_grow _ m M GR)) | | | lia].
        + unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - Fa1 LS AL ALo. Z.div_mod_to_equations. lia.
        + unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia).
          clear - Fa1 Fa2 LS AL ALo Csp3. Z.div_mod_to_equations. lia. }
    destruct FRC as (k0 & k1 & k2 & jk & FRC).
    exact (EA.rw_cells_cell8A M F _ 56 _ FRC eq_refl).
  Qed.
End E3dA.
