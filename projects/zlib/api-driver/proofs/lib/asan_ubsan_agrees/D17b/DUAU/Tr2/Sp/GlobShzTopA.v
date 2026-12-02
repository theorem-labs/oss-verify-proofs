(*                      (                      ; api r2          ASAN+UBSAN, pin                     , lps         ):
   PROVISIONAL (    ): built over       (l0bn) plus an     copy of             's AU           42006044 (unplaced; through
   EkitPresA). Approved by                    (     paths only). D17b/DUAU/Tr2/Sp/GlobShzTopA.v, the AU port of the
   11-15 text D17b/Both/DUA/Sp/GlobShzTopA.v (      unreplayed copy, md5                                 ) by           
   (                , TOOLS         ,            ): module paths only. No image literal in the text (retarget_r5: none);
   statements and proofs unchanged, as             's ASan twin. AU SpineStmtA.glob_shzS has the 12 conjuncts
   gs_frameTopA destructs, each inside an AU ADslRanges row (dsl.c statics and the tramp_* hook cells in the bss row,
   errno, the stdout FILE and buffer). *)
(* b6 DRAFT, UNBUILT: both twin of                      (template md5         ); made by                         *)
(*           (ASan layer, r0           , defect relro2 (c);          ): the composition's glob_shzA. Every arm and site
   takes glob_shzA as a Section Variable with the law GS_FRAME / GS_ACI (rebuilt from the kept aci shadow alone), the
   spine takes GS_SPINE (glob_shzA gives SpineStmtA.glob_shzS and the writable shadow of dsl.c's statics), and the glue
   takes ASpFrags.ekit_presA. After H35 (SpineStmtA r9 drops the RELRO stdout-const byte from glob_shzS) all of them
   hold for ONE predicate,
     glob_shzTopA m := GlobShzA.glob_shz_tabA m /\ SpineStmtA.glob_shzS m /\ shw over [A_DSLC_LO, A_DSLC_HI),
   since every conjunct is a fact about the shadow of addresses in ADslRanges.drv_img_ranges:
   - [sh_coverA]: each shadow byte of [P, P + n) is the shadow of an address in [P, P + n);
   - [bytes_at_agreeA] / [wr_at_agreeA] (and shz / shz0 / shw): so a read / a writability of that shadow survives
     GS_FRAME's agreement;
   - [gs_frameTopA AI ACI] closes GS_FRAME and GS_ACI at aci AI = drv_img_ranges, [gs_spineTopA] closes GS_SPINE,
     [ekit_presTopA AI ACI] closes ASpFrags.ekit_presA AI glob_shzTopA (ExitA.exit_kitA UnregA.UPRE_A) (by
     EkitPresA.ekit_presA_inst), and [gs_tabTopA] hands GlobShzA's lemmas (glob_okA, glob_shz0A, trees_tab_shz_bodyA,
     glob_windowsA) their premise.
   Statements and proofs only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require UnregA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require EkitPresA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
Import ListNotations.
Open Scope Z_scope.

Notation mem := (word -> option byte).

Section GlobShzTopA.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Definition glob_shzTopA (m : mem) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.glob_shzS m
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO).

Lemma gs_tabTopA : forall m, glob_shzTopA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m.
Proof. intros m (G & _ & _). exact G. Qed.

(** GS_SPINE *)
Lemma gs_spineTopA : forall m, glob_shzTopA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.glob_shzS m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO).
Proof. intros m (_ & S & W). split; [exact S| exact W]. Qed.

(** each shadow byte of [P, P + n) is the shadow of an address in [P, P + n): P's own for the first, a granule start
    for the others *)
Lemma sh_coverA : forall P n x, 0 <= P -> 0 < n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) -> exists a, P <= a < P + n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a = x.
Proof.
  intros P n x HP Hn Hx. unfold shadow_of, nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
  change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
  destruct (Z.eq_dec x (P / 8 + SHB)) as [E|NE].
  - exists P. split; [lia|]. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia.
  - exists (8 * (x - SHB)). unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z.mul_comm, Z.div_mul by lia. split; [|lia]. Z.div_mod_to_equations. lia.
Qed.

Section Agree.
Variables (CI : list (Z * Z)) (m m' : mem).
(** GS_FRAME's agreement *)
Hypothesis AG : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
  m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
  /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None).

(** a read of [P, P + n)'s shadow survives the agreement *)
Lemma bytes_at_agreeA : forall P n bs, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a) ->
  length bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) bs.
Proof.
  intros P n bs HP Hn HR HL (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|].
  intros i Hi. rewrite <- (B2 i Hi). unfold mrd.
  destruct (sh_coverA P n (shadow_of P + Z.of_nat i) HP Hn ltac:(rewrite <- HL; lia)) as (a & Ha & Ea).
  rewrite <- Ea. rewrite (proj1 (AG a (HR a Ha))). reflexivity.
Qed.

(** the writability of [P, P + n)'s shadow survives the agreement *)
Lemma wr_at_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n)).
Proof.
  intros P n HP Hn HR (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. destruct (sh_coverA P n (shadow_of P + i) HP Hn ltac:(lia)) as (a & Ha & Ea).
  rewrite <- Ea. apply (proj2 (AG a (HR a Ha))). rewrite Ea. exact (W2 i Hi).
Qed.

Lemma shz_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P n.
Proof.
  intros P n HP Hn HR (r & Hr & U). exists r. split; [exact Hr|]. unfold u8ro in *.
  apply (bytes_at_agreeA P n); [exact HP| exact Hn| exact HR| | exact U].
  unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  pose proof (nshz_pos P n HP Hn). lia.
Qed.

Lemma shz0_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P n.
Proof.
  intros P n HP Hn HR U. unfold shz0, u8ro in *.
  apply (bytes_at_agreeA P n); [exact HP| exact Hn| exact HR| apply repeat_length| exact U].
Qed.

Lemma shw_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P n.
Proof. intros P n HP Hn HR W. unfold shw in *. exact (wr_at_agreeA P n HP Hn HR W). Qed.
End Agree.

(** an interval inside the driver's client image ranges, by search *)
Ltac in_drvA :=
  let a := fresh "a" in let Ha := fresh "Ha" in
  intros a Ha; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges;
  solve [repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.EkitPresA.in_ranges_consA; cbn [fst snd]; first [left; lia| right])].

(** GS_FRAME and GS_ACI at the instance's client image ranges: `exact (gs_frameTopA AI ACI)` *)
Lemma gs_frameTopA : forall AI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges -> forall (m m' : mem),
  glob_shzTopA m ->
  (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
     m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
     /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
  glob_shzTopA m'.
Proof.
  intros AI ACI m m' (G & S & W) AG. rewrite ACI in AG.
  destruct G as (F & W1 & W2 & W3).
  split; [split|split].
  - apply Forall_forall. intros g Ig. cbv beta.
    pose proof GlobShzA.asan_globals_whereA as WH. pose proof GlobShzA.asan_globals_rowsA as RW.
    rewrite Forall_forall in F, WH, RW.
    destruct (RW g Ig) as (R1 & R2 & R3 & R4).
    destruct (WH g Ig) as [(H1 & H2)|[(H1 & H2)|H3]]; [| |left; exact H3];
      (destruct (F g Ig) as [Rg|Hz]; [left; exact Rg| right];
       apply (shz_agreeA _ m m' AG); [lia| lia| in_drvA| exact Hz]).
  - split; [apply (shw_agreeA _ m m' AG); [lia| lia| in_drvA| exact W1]|].
    split; [apply (shw_agreeA _ m m' AG); [lia| lia| in_drvA| exact W2]|].
    apply (shw_agreeA _ m m' AG); [lia| lia| in_drvA| exact W3].
  - unfold SpineStmtA.glob_shzS in *.
    destruct S as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12).
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RTlsA.RERRNO_A in *.
    repeat match goal with |- _ /\ _ => split end;
      first [ apply (shz_agreeA _ m m' AG); [lia| lia| in_drvA| assumption]
            | apply (shz0_agreeA _ m m' AG); [lia| lia| in_drvA| assumption] ].
  - unfold ArmStmtA.A_DSLC_LO, ArmStmtA.A_DSLC_HI in *.
    apply (shw_agreeA _ m m' AG); [lia| lia| in_drvA| exact W].
Qed.

(** the glue's ekit_presA at this glob_shzA and the top's exit kit: `exact (ekit_presTopA AI ACI)` closes
    ASpFrags.ekit_presA AI glob_shzTopA (ExitA.exit_kitA UnregA.UPRE_A) *)
Lemma ekit_presTopA : forall AI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges -> forall F W (m m' : mem),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m' -> glob_shzTopA m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ExitA.exit_kitA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.UnregA.UPRE_A m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ExitA.exit_kitA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.UnregA.UPRE_A m'.
Proof.
  intros AI ACI F W m m' P _ G K. exact (EkitPresA.ekit_presA_inst AI F W m m' ACI P (gs_tabTopA m' G) K).
Qed.

End GlobShzTopA.
