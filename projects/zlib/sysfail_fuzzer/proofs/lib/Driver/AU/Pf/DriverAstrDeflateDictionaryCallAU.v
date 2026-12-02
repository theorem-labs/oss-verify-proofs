(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrImageAU DriverAstrStreamLawsAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SrepEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateDictionarySlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate Api14 DeflateHpk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeF6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA TrampSysStmtSAU ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP ShadowKitA BlkFactsKA ShzArithA ASpPresSAU A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsStateA RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA ZdStmtA ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A6_bk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZArmsDef2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateDictionaryCallSiteA DeflateDictionaryCallPreA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
 
 
 
Lemma img_hi_atopDS {rc : runConstT} : AddrAUS.img_hi <= ATOP.
Proof.
  pose proof ATOP_range as (AR & _).
  assert (X : AddrAUS.img_hi <= ATOP_MIN) by (intro X; vm_compute in X; discriminate X).
  lia.
Qed.
Lemma outside_appDS : forall (W1 W2 : list (Z * Z)) a, outside W1 a -> outside W2 a -> outside (W1 ++ W2) a.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 a H1 H2; cbn [app outside] in *; [exact H2|].
  destruct H1 as [N1 H1]. split; [exact N1| exact (IH W2 a H1 H2)].
Qed.
Lemma outside_blk_ivlsDS : forall (L : N -> option ablk3) ids a,
  ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L ids a ->
  outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA L ids) a.
Proof.
  intros L ids a. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros NF; cbn [flat_map]; [exact I|].
  apply outside_appDS.
  - destruct (L b) as [blk|] eqn:E; cbn [outside]; [| exact I].
    split; [| exact I]. intros R. apply NF. exists b, blk. split; [left; reflexivity|]. split; [exact E| exact R].
  - apply IH. intros (b' & blk' & Hb' & E' & R'). apply NF. exists b', blk'.
    split; [right; exact Hb'|]. split; [exact E'| exact R'].
Qed.
 
Lemma outside_strmDS : forall (L : N -> option ablk3) pv (ds : deflate_state) lo sp a,
  ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a ->
  ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds) a ->
  ~ (lo <= a < sp) ->
  outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv ds ++ [(lo, sp)]) a.
Proof.
  intros L pv ds lo sp a NS NB NK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA.
  apply outside_appDS; [| cbn [outside]; split; [exact NK| exact I]].
  cbn [outside]. split; [exact NS| exact (outside_blk_ivlsDS L _ a NB)].
Qed.
Lemma outside_lowDS : forall (W : list (Z * Z)) B a, Forall (fun iv : Z * Z => B <= fst iv) W -> a < B -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros B a HF H; cbn [outside]; [exact I|].
  inversion HF as [|? ? F1 F2]; subst. cbn [fst] in F1. split; [lia| exact (IH B a F2 H)].
Qed.
Lemma disj_ofDS : forall (W : list (Z * Z)) A n, Forall (fun iv : Z * Z => A + n <= fst iv \/ snd iv <= A) W -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros A n HF; cbn [disjoint_from]; [exact I|].
  inversion HF as [|? ? F1 F2]; subst. cbn [fst snd] in F1. split; [exact F1| exact (IH A n F2)].
Qed.
Lemma cb_size4096DS : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096.
Proof. intros l. reflexivity. Qed.
 
Lemma lremA_subDS : forall b bl (LBL : list ablk3) k,
  In k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b bl LBL) -> In k LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk LBL] k H; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA] in H;
    try exact H.
  revert H. destruct (N.eqb b' b); intros H; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH LBL k H)].
Qed.
Lemma lremsA_subDS : forall F bl (LBL : list ablk3) k,
  In k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k H; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA] in H; [exact H|].
  apply (lremA_subDS b bl LBL k). exact (IH _ _ _ H).
Qed.
Lemma lremA_permDS : forall b bl (LBL : list ablk3) blk,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some blk ->
  Permutation LBL (blk :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b bl LBL).
Proof.
  induction bl as [|[b' [p n]] bl IH]; intros LBL blk R E; [destruct LBL; discriminate E|].
  destruct LBL as [|blk0 LBL]; [cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA] in R; destruct R|].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA] in R. destruct R as (_ & _ & R).
  revert E. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA].
  destruct (N.eqb b' b); intros E.
  - injection E as <-. reflexivity.
  - etransitivity; [apply perm_skip; exact (IH LBL blk R E)| apply perm_swap].
Qed.
Lemma lremA_noneDS : forall b bl (LBL : list ablk3),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = None ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b bl LBL = LBL.
Proof.
  induction bl as [|[b' [p n]] bl IH]; intros LBL R E; [destruct LBL; reflexivity|].
  destruct LBL as [|blk0 LBL]; [reflexivity|].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA] in R. destruct R as (_ & _ & R).
  revert E. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA].
  destruct (N.eqb b' b); intros E; [discriminate E|]. f_equal. exact (IH LBL R E).
Qed.
Lemma nodup_lremDS : forall b bl (LBL : list ablk3), List.NoDup (map to_ablock LBL) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL ->
  List.NoDup (map to_ablock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b bl LBL)).
Proof.
  intros b bl LBL ND Hr. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b) as [blk|] eqn:E.
  - pose proof (lremA_permDS b bl LBL blk Hr E) as P. apply (Permutation_map to_ablock) in P.
    pose proof (Permutation_NoDup P ND) as ND2. cbn [map] in ND2. inversion ND2; assumption.
  - rewrite (lremA_noneDS b bl LBL Hr E). exact ND.
Qed.
 
Lemma lremsA_apartDS : forall F bl (LBL : list ablk3) k' b k,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map to_ablock LBL) -> In k' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL) -> In b F ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some k -> to_ablock k' <> to_ablock k.
Proof.
  induction F as [|b0 F IH]; intros bl LBL k' b k Hr ND NDL Hk' HbF E; [destruct HbF|].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA] in Hk'.
  destruct (N.eq_dec b0 b) as [->|NE].
  - pose proof (lremA_permDS b bl LBL k Hr E) as P. apply (Permutation_map to_ablock) in P.
    pose proof (Permutation_NoDup P NDL) as ND2. cbn [map] in ND2. apply NoDup_cons_iff in ND2. destruct ND2 as [NI _].
    intros EQ. apply NI. rewrite <- EQ. apply in_map. exact (lremsA_subDS F _ _ k' Hk').
  - destruct HbF as [HbF|HbF]; [exact (False_ind _ (NE HbF))|].
    apply (IH (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremA b0 bl)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b0 bl LBL) k' b k
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.lremA_bremA_rel _ _ _ Hr)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.NoDup_bremA _ _ ND) (nodup_lremDS _ _ _ NDL Hr) Hk' HbF).
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bremA_remove.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_rem b0 bl LBL b ND (not_eq_sym NE) Hr). exact E.
Qed.
 
Lemma nodup_map_neqDS {T U} (f : T -> U) : forall (l1 l2 : list T) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros l1 l2 x y ND H1 H2. rewrite map_app in ND.
  exact (nodup_app_neqDS _ _ _ _ ND (in_map f _ _ H1) (in_map f _ _ H2)).
Qed.
 
Lemma hs_rel_sameDS : forall (hp : option zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, 0 <= pv < 2^64 -> hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN.
    destruct R1 as (R1 & R2 & R3 & R4). split; [exact R1|]. split; [exact (EP p R3 R2)|]. split; [exact R3| exact R4].
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.
Lemma vm_rel_sameDS : forall (hp : option zobj -> Z -> Prop) PAY CFG (d : DS) c i e',
  vm_rel hp PAY CFG d c -> (i < length (d_h d))%nat ->
  h_kind e' = h_kind (nth i (d_h d) h_empty) -> h_n e' = h_n (nth i (d_h d) h_empty) ->
  (forall pv, 0 <= pv < 2^64 -> hp (h_p (nth i (d_h d) h_empty)) pv -> hp (h_p e') pv) ->
  vm_rel hp PAY CFG (sd_h d (set_nth i (d_h d) e')) c.
Proof.
  intros hp PAY CFG d c i e' R Hi EK EN EP. destruct d. unfold vm_rel in *. cbn in *.
  destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
  repeat (split; [assumption|]).
  split; [eapply hs_rel_sameDS; [exact HSR| exact Hi| reflexivity| exact EK| exact EN| exact EP]|].
  split; assumption.
Qed.
Lemma Forall_set_nthDS {A} : forall (P : A -> Prop) (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
Proof.
  intros P l. induction l as [|x l IH]; intros [|i] v FA PV; cbn; try exact FA.
  - inversion FA; subst. constructor; assumption.
  - inversion FA; subst. constructor; [assumption| apply IH; assumption].
Qed.
Lemma vm_wf_setDS : forall (d : DS) i e, vm_wf d -> 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64 ->
  vm_wf (sd_h d (set_nth i (d_h d) e)).
Proof.
  intros d i e W He. destruct d. destruct W. constructor; cbn in *;
    first [ assumption
          | rewrite length_set_nth; assumption
          | apply Forall_set_nthDS; assumption ].
Qed.
 
 
 
Lemma shad_shadow_ofDS : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad a = shadow_of a.
Proof.
  intros a. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, shadow_of,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB. lia.
Qed.
 
Lemma shadow_bandDS {rc : runConstT} : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= a -> a < ATOP ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS < shadow_of a /\ shadow_of a < HIGHMEM_LO.
Proof.
  intros a H1 H2. pose proof (@ATOP_hi rc). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, HIGHMEM_LO in *.
  unfold SHB. Z.div_mod_to_equations. lia.
Qed.
 
Lemma shadow_apartDS : forall A1 n1 A2 n2 x1 x2, A1 mod 16 = 0 -> A2 mod 16 = 0 -> 0 <= A1 -> 0 <= A2 ->
  (A1 + n1 <= A2 \/ A2 + n2 <= A1) -> A1 <= x1 < A1 + n1 -> A2 <= x2 < A2 + n2 -> shadow_of x1 <> shadow_of x2.
Proof.
  intros A1 n1 A2 n2 x1 x2 M1 M2 P1 P2 D R1 R2 E.
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div in E.
  clear - M1 M2 P1 P2 D R1 R2 E. Z.div_mod_to_equations. lia.
Qed.
 
Lemma shad_rng_ofDS : forall RNG P n, 0 <= P -> 0 < n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of P) 1.
Proof.
  intros RNG P n H0 Hn W. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in W.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact W| |];
    rewrite <- shad_shadow_ofDS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad;
    rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H0 Hn; Z.div_mod_to_equations; lia.
Qed.
 
Lemma shz0_byteDS : forall (m : word -> option byte) P len a, 0 <= P -> P <= a -> a + 1 <= P + len -> P + len <= 2 ^ 60 ->
  shz0 psegsAUS m P len -> u8ro psegsAUS m (shadow_of a) [Z_to_bv 8 0].
Proof.
  intros m P len a H0 H1 H2 H3 SZ.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m P len a 1 H0 H1 ltac:(lia) H2 H3 SZ) as S1.
  unfold shz0 in S1.
  assert (N1 : nshz a 1 = 1%nat) by (unfold nshz; replace (a + 1 - 1) with a by lia; rewrite Z.sub_diag; reflexivity).
  rewrite N1 in S1. exact S1.
Qed.
 
Lemma strm_shz0A {rc : runConstT} : forall m L HA pv z ds,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA m L HA pv z ds ->
  shz0 psegsAUS m pv 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiDefU.dsk_rdi ds z.
Proof.
  intros m L HA pv z ds SR.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_hz,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA0_hz,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz in SR.
  destruct SR as (ds' & _ & (S & p & gh & AT) & _ & _ & _ & RDI).
  split; [| exact RDI].
  destruct AT as (_ & EP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SH).
  destruct SH as (SH & _). rewrite EP in SH. exact SH.
Qed.
Lemma outside_highDS : forall (W : list (Z * Z)) B a, Forall (fun iv : Z * Z => snd iv <= B) W -> B <= a -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros B a HF H; cbn [outside]; [exact I|].
  inversion HF as [|? ? F1 F2]; subst. cbn [snd] in F1. split; [lia| exact (IH B a F2 H)].
Qed.
Lemma outside_bandDS : forall (W : list (Z * Z)) B1 B2 a, Forall (fun iv : Z * Z => snd iv <= B1 \/ B2 <= fst iv) W ->
  B1 < a < B2 -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros B1 B2 a HF H; cbn [outside]; [exact I|].
  inversion HF as [|? ? F1 F2]; subst. cbn [fst snd] in F1. split; [lia| exact (IH B1 B2 a F2 H)].
Qed.
 
Lemma shadow_band_allDS : forall a, 0 <= a < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS < shadow_of a /\ shadow_of a < HIGHMEM_LO.
Proof.
  intros a H. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, HIGHMEM_LO, SHB.
  clear - H. Z.div_mod_to_equations. lia.
Qed.
Lemma img_hi_klsDS : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS. intro X. vm_compute in X. discriminate X. Qed.
Lemma img_hi_posDS : 0 <= AddrAUS.img_hi.
Proof. intro X. vm_compute in X. discriminate X. Qed.
 
Lemma sd_h_keepsDS : forall (d : DS) h,
  d_arena (sd_h d h) = d_arena d /\ d_t (sd_h d h) = d_t d /\ d_blocks (sd_h d h) = d_blocks d
  /\ d_prog (sd_h d h) = d_prog d /\ d_cfg (sd_h d h) = d_cfg d /\ d_steps (sd_h d h) = d_steps d /\ d_h (sd_h d h) = h.
Proof. intros d h. destruct d. repeat split; reflexivity. Qed.
Lemma aef_cells_sd_hDS : forall segs AB AX (m : word -> option byte) (d : DS) h,
  aef_cells segs AB AX m d -> aef_cells segs AB AX m (sd_h d h).
Proof. intros segs AB AX m d h H. destruct d. exact H. Qed.
Lemma zt_set_selfDS : forall t : zt, zt_set_errno (zt_set_sys t (zt_sys t)) (zt_errno t) = t.
Proof. intros t. destruct t. reflexivity. Qed.
 
Lemma heap_disjDS {rc : runConstT} : forall AI L RNG st F LA LBL m (b1 b2 : ablk3),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st (LBa F LA LBL) m ->
  In b1 (ac_lb F ++ LA ++ LBL) -> In b2 (ac_lb F ++ LA ++ LBL) -> to_ablock b1 <> to_ablock b2 ->
  ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
Proof.
  intros AI L RNG st F LA LBL m b1 b2 HP H1 H2 NE.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                (In_LBa_l _ _ _ _ H1) (In_LBa_l _ _ _ _ H2) NE) as DJ.
  destruct b1 as [[p1 A1] k1], b2 as [[p2 A2] k2]. cbn in DJ. unfold ab3_addr, ab3_size. cbn [fst snd]. exact DJ.
Qed.
Lemma heap_apartDS {rc : runConstT} : forall AI L RNG st F LA LBL m (b1 b2 : ablk3) a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st (LBa F LA LBL) m ->
  In b1 (ac_lb F ++ LA ++ LBL) -> In b2 (ac_lb F ++ LA ++ LBL) -> to_ablock b1 <> to_ablock b2 ->
  ab3_addr b1 <= a < ab3_addr b1 + ab3_size b1 -> ab3_addr b2 <= a < ab3_addr b2 + ab3_size b2 -> False.
Proof.
  intros AI L RNG st F LA LBL m b1 b2 a HP H1 H2 NE R1 R2.
  pose proof (heap_disjDS AI L RNG st F LA LBL m b1 b2 HP H1 H2 NE). lia.
Qed.
Lemma blk_al16DS {rc : runConstT} : forall AI L RNG st F LA LBL m (b : ablk3),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st (LBa F LA LBL) m ->
  In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b mod 16 = 0.
Proof.
  intros AI L RNG st F LA LBL m [[p A] n] HP Hb.
  assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n)
                  (LBa F LA LBL)).
  { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| exact Hb]. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (_ & ABR & _).
  destruct ABR as (_ & _ & _ & AL). unfold ab3_addr. cbn [fst snd]. exact AL.
Qed.
 
 
 
Lemma k14DS : forall ds z dc ds' zr, Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) dc = (ds', zr) ->
  LibInvD.def_blks ds' = LibInvD.def_blks ds /\ ds_gzhead ds' = ds_gzhead ds /\ DeflateHpk.hpk ds' = DeflateHpk.hpk ds.
Proof.
  intros ds z dc ds' zr ER. unfold Api14.deflateSetDictionary14_m in ER.
  revert ER. lazymatch goal with |- (if ?cnd then _ else _) = _ -> _ => destruct cnd end; intros ER.
  - injection ER as <- _. split; [reflexivity|]. split; [reflexivity| exact (ZdHdrpApiU.hpk_set_strm ds _)].
  - split; [exact (ZArmsDef2.def_blks_of_bk _ _ (A6_bk.setdict_bk _ _ _ _ _ ER))|].
    split; [exact (ZtKeepD.dsetdict_gzhead _ _ _ _ _ ER)|].
    lazymatch type of ER with Deflate.deflateSetDictionary_m ?a ?b ?c = _ =>
      pose proof (ZdHdrpApiU.hpk_setdict a b c) as W end; rewrite ER in W; exact W.
Qed.
Lemma def_blksA_LibInvDS : forall (z:zstrm) ds,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds = LibInvD.def_blks ds.
Proof.
  intros z ds. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.obj_blksA_LibInvD (Some (ZO_def z ds))) as E.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA LibInvD.obj_blks] in E. exact E.
Qed.
Lemma zlen_eqDS : forall l : list Z, ZIface.zlength l = zlength l.
Proof. intros l. reflexivity. Qed.
 
 
 
Section DsdProofSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation bmapA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA.
  Hypothesis SDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.deflateSetDictionary_stmtA.
  Hypothesis LRSD : DeflateDictionarySlotA.slot librep AI
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA.
  Hypothesis LRBK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_BLKS_lawA librep.
  Hypothesis LRZT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_ZTINV_lawA librep.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lib_lawsA librep hp.
  Hypothesis GS_ACI : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAUS.d___stack_chk_guard /\ AddrAUS.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAUS.d_ofl_lock /\ (AddrAUS.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAUS.img_lo /\ (AddrAUS.seg1_lo + 0x1000) <= snd iv.
  Theorem deflateSetDictionary_siteSA_ok : deflateSetDictionary_siteSA_body (DriverAstrSerializationFrameAU.with_string librep) hp AI.
  Proof.
    unfold deflateSetDictionary_siteSA_body.
    intros F RNG sp d s m c slot hnv z ds dp dc frame x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MC FRM FRB SP16 SPT SPD DI SLT NTH SDp IBY IBOK ILEN RA FC.
    unfold DSD_DEPTH_SA, SAU_DS_FRAME in SPT, SPD, FRB.
    apply DriverAstrStreamLawsAU.closed in MC as [MC buffer].
    destruct (proj1 (MemInvAc_iff librep hp AI F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZ).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB0 & TOP & FKR & FKA & VLOC & _).
    unfold ARM_STACK_A in ALS, SPD.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof img_hi_atopDS as IHA.
    pose proof img_hi_posDS as IH0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as NDALL.
    unfold LBa in NDALL. apply NoDup_app_remove_r in NDALL.
    assert (NDAL : List.NoDup (map to_ablock (LA ++ LBL))).
    { pose proof NDALL as N0. rewrite map_app in N0. apply NoDup_app_remove_l in N0. exact N0. }
    assert (NDL : List.NoDup (map to_ablock LBL)).
    { pose proof NDAL as N0. rewrite map_app in N0. apply NoDup_app_remove_l in N0. exact N0. }
    pose proof ACI_DSLC as (ivd & INd & Ld & Hd).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI ivd INd) as HId.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HId.
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & SCI & SCO & SCD & SCW & J1 & J2 & J3).
    assert (IN3 : In (p3, A3, 32784) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. cbn. tauto. }
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; exact (In_scr_tailA _ _ IN3)).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN3L) as (R31 & R32 & R33).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ R31) as (_ & R3P & _ & R3T).
    unfold ab3_addr, ab3_size in R32, R33, R3P, R3T. cbn [fst snd] in R32, R33, R3P, R3T.
    assert (EDPm : dp mod 2 ^ 64 = A3 + 16).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.rw_cells_C8_eqHA m AddrAUS.d_sc_dict _ _ SDp SCD) as E.
      apply (f_equal bv_unsigned) in E. rewrite Z_to_bv_unsigned in E.
      rewrite MState.unsigned_lit in E by lia. unfold bv_wrap, bv_modulus in E. exact E. }
    assert (EDP : dp = A3 + 16).
    { pose proof IBY as (DP0 & DP1 & _).
      destruct (Z.eq_dec dp (2 ^ 64)) as [E|NE]; [subst dp; rewrite Z.mod_same in EDPm by lia; lia|].
      rewrite Z.mod_small in EDPm by lia. exact EDPm. }
    subst dp. clear EDPm.
    assert (NR : 0 <= zlength dc) by (unfold zlength; lia).
     
    assert (NTHp : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
    assert (HAT : DeflateDictionarySlotA.heap_atA AI m LA LBL)
      by (exists (ac_L F), RNG, (psa_m s), (ac_lb F), (ac_fk F); exact HP).
    destruct (LRSD m d (pws c) LA LBL slot z ds LR SLT NTHp HAT) as (HA & SREP & CLOSE).
    set (pv := nthN slot (pws c) 0) in *.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_zstrmA _ _ LAWS m d (pws c) LA LBL slot (ZO_def z ds) LR SLT NTHp
                (or_introl (ex_intro _ z (ex_intro _ ds eq_refl)))) as (pb & Ab & tb & INB & BLO & BHI).
    fold pv in BLO, BHI.
    assert (INBL : In (pb, Ab, tb) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ INB)).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INBL) as (RB1 & RB2 & RB3).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ RB1) as (_ & RBP & _ & RBT).
    unfold ab3_addr, ab3_size in RB2, RB3, RBP, RBT. cbn [fst snd] in RB2, RB3, RBP, RBT.
    destruct (LRBK m d (pws c) LA LBL LR) as [PERM3 LREL].
    pose proof (proj2 (di_ids _ DI)) as ND3.
    pose proof (vw_h_len _ WF) as HLEN.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    assert (INe : In {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} (d_h d)).
    { rewrite <- NTHn. apply nth_In. rewrite HLEN. lia. }
    assert (HNR : 0 <= hnv < 2 ^ 64).
    { pose proof (vw_h _ WF) as handle_valid. rewrite Forall_forall in handle_valid. pose proof (handle_valid _ INe) as X. cbn in X. lia. }
    destruct (strm_shz0A m _ HA pv z ds SREP) as (_ & RDI).
     
    set (lo := ac_lo F + 4096).
    destruct (dsd_callpreSA librep hp AI F RNG d s m c LA LBL errv pv ds (pb, Ab, tb) lo sp x1 fc AOK FP MO INB
                ltac:(unfold ab3_addr; cbn [fst snd]; lia) ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; lia) eq_refl
                ltac:(lia) SP16 ltac:(unfold ARM_STACK_A; lia) RA FC) as (ZP & SA & ZF).
    destruct (dsd_dictSA AI F RNG (psa_m s) m LA LBL (p3, A3, 32784) (pb, Ab, tb) (A3 + 16) (zlength dc) pv lo sp
                (bmapA (d_blocks d) LBL) ds HP AOK IN3 eq_refl NR ltac:(unfold ab3_size; cbn [snd]; lia) INB
                ltac:(unfold ab3_addr; cbn [fst snd]; lia) ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; lia)
                ltac:(intros b blk _ E; exact (bmapA_InDS _ _ _ _ E)) ltac:(unfold lo; lia)) as (DP0 & DAP & DFP & DSL).
    pose proof (ck_tabs_of_globSA m (proj1 GS)) as CK.
    assert (USP : bv_unsigned (wz sp) = sp) by (apply MState.unsigned_lit; lia).
     
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (SDS RNG (bmapA (d_blocks d) LBL) HA m FR fc) with (lo := lo) (pv := pv) (dp := A3 + 16) (d := dc) (z := z) (ds := ds).
      1: exact SREP. 1: exact ZP. 1: exact SA. 1: exact ZF. 1: exact CK. 1: exact IBY. 1: exact IBOK.
      1: (rewrite ?zlen_eqDS; lia). 1: exact DP0. 1: (rewrite USP, ?zlen_eqDS; exact DAP).
      1: (rewrite ?zlen_eqDS; exact DFP). 1: (rewrite ?zlen_eqDS; exact DSL). }
    intros ms'.
    destruct (Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) dc) as [ds' zr] eqn:ER.
    intros POST. cbv beta iota in POST |- *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_retA in POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FC' & RCV
                      & MU & WM & MI' & RT' & ST' & SZ' & SR').
    cbv beta in SR'. rewrite USP in MU, ST', SZ'.
    pose proof (k14DS ds z dc ds' zr ER) as K14.
    assert (EBLK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds).
    { rewrite (def_blksA_LibInvDS (zr_strm zr) ds'), (def_blksA_LibInvDS z ds). exact (proj1 K14). }
     
    set (W := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA (bmapA (d_blocks d) LBL) pv ds ++ [(lo, sp)]) in *.
    assert (WIV : Forall (fun iv : Z * Z => (fst iv = lo /\ snd iv = sp)
                    \/ (exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= fst iv /\ snd iv <= ab3_addr b + ab3_size b)) W).
    { unfold W, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA. apply Forall_app. split.
      - constructor.
        + right. exists (pb, Ab, tb). split; [exact INBL|]. unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
        + apply blk_ivlsDS. intros b blk Hb E. right. exists blk.
          split; [apply in_or_app; right; apply in_or_app; right; exact (bmapA_InDS _ _ _ _ E)|]. cbn [fst snd]. lia.
      - constructor; [left; cbn [fst snd]; split; reflexivity| constructor]. }
    assert (WAB : Forall (fun iv : Z * Z => AddrAUS.img_hi <= fst iv /\ snd iv <= sp
                    /\ (snd iv <= ATOP \/ (fst iv = lo /\ snd iv = sp))) W).
    { eapply Forall_impl; [| exact WIV]. intros [l h] HX. cbn [fst snd] in HX |- *.
      destruct HX as [(E1 & E2)|(b & Hb & H1 & H2)].
      - rewrite E1, E2. unfold lo. lia.
      - pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (B1 & _ & B3).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ B1) as (B4 & _ & _).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B4. unfold lo. lia. }
    assert (WLO : Forall (fun iv : Z * Z => AddrAUS.img_hi <= fst iv) W)
      by (eapply Forall_impl; [| exact WAB]; intros iv (X & _); exact X).
    assert (WHI : Forall (fun iv : Z * Z => snd iv <= sp) W)
      by (eapply Forall_impl; [| exact WAB]; intros iv (_ & X & _); exact X).
    assert (WSH : Forall (fun iv : Z * Z => snd iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS \/ HIGHMEM_LO <= fst iv) W).
    { eapply Forall_impl; [| exact WIV]. intros [l h] HX. cbn [fst snd] in HX |- *.
      destruct HX as [(E1 & E2)|(b & Hb & H1 & H2)].
      - right. rewrite E1. unfold lo, HIGHMEM_LO. lia.
      - pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (B1 & _ & _).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, HIGHMEM_LO in B1 |- *. lia. }
    assert (IMG : forall A n, A + n <= AddrAUS.img_hi -> disjoint_from W A n).
    { intros A n H. apply disj_ofDS. eapply Forall_impl; [| exact WLO]. intros iv X. left. exact (Z.le_trans _ _ _ H X). }
    assert (KA : forall x, 0 <= x < 2 ^ 64 -> x < AddrAUS.img_hi -> m' (Mem.wa x) = m (Mem.wa x)).
    { intros x Hx0 Hx. apply MU. rewrite Mem.wa_unsigned by lia. exact (outside_lowDS W AddrAUS.img_hi x WLO Hx). }
     
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m').
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m' W HP MU WM).
      eapply Forall_impl; [| exact WIV]. intros [l h] HX. cbn [fst snd] in HX |- *.
      destruct HX as [(E1 & E2)|(b & Hb & H1 & H2)].
      - left. left. rewrite E1, E2. split; [unfold lo; lia| lia].
      - right. left. exists (to_ablock b). split; [exact (In_LBa_l _ _ _ _ Hb)|].
        destruct b as [[pq A] k]. cbn. unfold ab3_addr, ab3_size in H1, H2. cbn [fst snd] in H1, H2. lia. }
    assert (ST2 : stk psegsAUS m' (ac_lo F) sp).
    { destruct (stk_split psegsAUS m (ac_lo F) lo (ac_sp F) STK0 ltac:(unfold lo; lia)) as [SB _].
      apply (stk_merge psegsAUS m' (ac_lo F) lo sp); [| exact ST' | unfold lo; lia].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact SB| exact MU| exact WM|].
      apply disj_ofDS. eapply Forall_impl; [| exact WAB].
      intros [l h] (W1 & W2 & [W3|(W3 & W4)]); cbn [fst snd] in W1, W2, W3 |- *; [right; lia| left; rewrite W3; lia]. }
     
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}).
    set (d' := sd_h d (set_nthN slot (d_h d) e')).
    pose proof (sd_h_keepsDS d (set_nthN slot (d_h d) e')) as (KA1 & KT1 & KB1 & KP1 & KC1 & KS1 & KH1).
    fold d' in KA1, KT1, KB1, KP1, KC1, KS1, KH1.
    assert (AEF' : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d').
    { pose proof (aef_cells_sd_hDS _ _ _ _ _ (set_nthN slot (d_h d) e') AEF) as AEFd. fold d' in AEFd.
      unfold aef_cells in AEFd |- *. destruct AEFd as (AE1 & AE2 & AE3 & (rest & RL' & AE4)).
      assert (KD : forall x, 0 <= x < 2 ^ 64 -> A_DSLC_LO <= x < A_DSLC_HI -> m' (Mem.wa x) = m (Mem.wa x))
        by (intros x Hx0 Hx; apply (KA x Hx0); lia).
      unfold PAEF_BLOCK, PAEF_EXT in AE1, AE2, AE3, AE4 |- *.
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA; [exact AE1|];
              intros x Hx0 Hx; apply (KD x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA; [exact AE2|];
              intros x Hx0 Hx; apply (KD x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA; [exact AE3|];
              intros x Hx0 Hx; apply (KD x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
      exists rest. split; [exact RL'|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA; [exact AE4|].
      intros x Hx0 Hx. apply (KD x Hx0). rewrite cb_size4096DS in Hx. unfold A_DSLC_LO, A_DSLC_HI. lia. }
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c).
    { unfold d'. rewrite set_nthN_set_nth.
      apply vm_rel_sameDS; [exact REL| rewrite HLEN; lia| rewrite NTHn; reflexivity| rewrite NTHn; reflexivity|].
      intros pv0 R0 Hp. rewrite NTHn in Hp. cbn [h_p] in Hp. unfold e'. cbn [h_p].
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_hp_someA _ _ LAWS).
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_hp_nzA _ _ LAWS _ _ Hp)| lia]. }
    assert (WF' : vm_wf d').
    { unfold d'. rewrite set_nthN_set_nth. apply vm_wf_setDS; [exact WF|]. unfold e'. cbn [h_kind h_n].
      split; [unfold K_DEF; lia| exact HNR]. }
    assert (ZT5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d').
    { pose proof (LRZT _ _ _ _ _ LR) as ZT3. unfold d'. rewrite set_nthN_set_nth.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.ztinvA_set; [exact ZT3|].
      pose proof ZT3 as (_ & _ & DG & _ & _ & _ & XL & (RD & _) & _ & _ & DH & _ & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA. unfold e'. cbn [h_p h_n].
      rewrite (proj1 (proj2 K14)). split.
      - destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0|G0]; [left; exact G0| right].
        destruct (DG _ z ds INe eq_refl) as [G1|(GI & GN)]; [exact (False_ind _ (G0 G1))|].
        split; [exact GI|]. split; [exact GN|]. split; [exact (XL _ z ds INe eq_refl G0)| exact (RD _ z ds INe eq_refl)].
      - exact (A_deffU.dho_hpk _ _ ds ds' (proj2 (proj2 K14)) (DH _ z ds INe eq_refl)). }
    assert (PERM5 : Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA (d_h d'))).
    { rewrite KB1, KH1, set_nthN_set_nth.
      rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.slots_blksA_LibInvD in PERM3.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.slots_blksA_set_nth (d_h d) (N.to_nat slot) e'
                    ltac:(rewrite HLEN; lia)) as P.
      rewrite NTHn in P. unfold e' in P. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA] in P.
      rewrite EBLK in P. apply Permutation_app_inv_r in P.
      eapply Permutation_trans; [exact PERM3| apply Permutation_sym; exact P]. }
    assert (GZ' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) ->
                  GzBoundS.gz_runU (d_steps d') g).
    { intros i g Hi Hg. rewrite KS1. rewrite KH1, !nthN_nth, set_nthN_set_nth in Hg.
      destruct (N.eq_dec i slot) as [->|NE].
      - rewrite nth_set_nth_same in Hg by (rewrite HLEN; lia). unfold e' in Hg. cbn [h_p] in Hg. discriminate Hg.
      - rewrite nth_set_nth_other in Hg by (clear -NE;lia). apply (GZ i g Hi). rewrite nthN_nth. exact Hg. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d'))).
    { rewrite KT1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sys_cells_imgSAU; [exact SYS| exact MU|].
      apply IMG. first [lia | (intro X; vm_compute in X; discriminate X)]. }
    assert (SBUF' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU|].
      apply IMG. first [lia | (intro X; vm_compute in X; discriminate X)]. }
     
    assert (LR' : librep m' d' (pws c) LA LBL).
    { apply (CLOSE m' d' LBL (zr_strm zr) ds' (zt_sys (d_t d)) (zt_errno (d_t d)) [] [] []).
      - rewrite KH1, NTH. reflexivity.
      - rewrite KT1. symmetry. exact (zt_set_selfDS (d_t d)).
      - exact KA1.
      - intros x Hx; destruct Hx.
      - exact KB1.
      - reflexivity.
      - exact I.
      - exact (proj2 (stdpp.base.NoDup_ListNoDup _) ND3).
      - rewrite KB1. exact (proj2 (stdpp.base.NoDup_ListNoDup _) ND3).
      - exact PERM5.
      - exact ZT5.
      - rewrite KB1. exact SR'.
      -  
        intros a Ha HK. split; [| intros Y; apply WM; exact Y]. apply MU. rewrite Mem.wa_unsigned by lia.
        destruct HK as [[HX|(x & HX & ->)]|HS].
        + destruct HX as [(k' & Hk' & Rk')|((k' & Hk' & Rk') & NPV)].
          * pose proof (lremsA_subDS _ _ _ _ Hk') as Hk3.
            assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hk3).
            lazymatch type of Rk' with (_ <= ?x < _) => change (ab3_addr k' <= x < ab3_addr k' + ab3_size k') in Rk' end.
            pose proof (blkA_range AI _ _ _ F LA LBL m k' HP Hk'L) as (_ & _ & K3).
            apply outside_strmDS.
            -- intros Fs. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in Fs.
               apply (heap_apartDS AI _ _ _ F LA LBL m k' (pb, Ab, tb) a HP Hk'L INBL);
                 [| exact Rk'| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
               apply not_eq_sym. apply (nodup_map_neqDS to_ablock LA LBL); [exact NDAL| exact (In_lib_arenaA _ _ INB)| exact Hk3].
            -- intros (b0 & blk0 & Hb0 & E0 & R0).
               assert (Hb0L : In blk0 (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; right; exact (bmapA_InDS _ _ _ _ E0)).
               exact (heap_apartDS AI _ _ _ F LA LBL m k' blk0 a HP Hk'L Hb0L
                        (lremsA_apartDS _ _ _ _ _ _ LREL ND3 NDL Hk' Hb0 E0) Rk' R0).
            -- unfold lo. lia.
          * assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
              by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ Hk')).
            lazymatch type of Rk' with (_ <= ?x < _) => change (ab3_addr k' <= x < ab3_addr k' + ab3_size k') in Rk' end.
            pose proof (blkA_range AI _ _ _ F LA LBL m k' HP Hk'L) as (_ & _ & K3).
            apply outside_strmDS; [exact NPV| | unfold lo; lia].
            intros (b0 & blk0 & Hb0 & E0 & R0).
            pose proof (bmapA_InDS _ _ _ _ E0) as Hb3.
            assert (Hb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb3).
            exact (heap_apartDS AI _ _ _ F LA LBL m k' blk0 a HP Hk'L Hb0L
                     (nodup_map_neqDS to_ablock LA LBL k' blk0 NDAL (In_lib_arenaA _ _ Hk') Hb3) Rk' R0).
        + assert (XB : 0 <= x < 2 ^ 47).
          { destruct HX as [(k' & Hk' & Rk')|((k' & Hk' & Rk') & _)].
            - assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
                by (apply in_or_app; right; apply in_or_app; right; exact (lremsA_subDS _ _ _ _ Hk')).
              lazymatch type of Rk' with (_ <= ?x < _) => change (ab3_addr k' <= x < ab3_addr k' + ab3_size k') in Rk' end.
              pose proof (blkA_range AI _ _ _ F LA LBL m k' HP Hk'L) as (K1 & _ & _).
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ K1) as (_ & K4 & _ & K5). lia.
            - assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
                by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ Hk')).
              lazymatch type of Rk' with (_ <= ?x < _) => change (ab3_addr k' <= x < ab3_addr k' + ab3_size k') in Rk' end.
              pose proof (blkA_range AI _ _ _ F LA LBL m k' HP Hk'L) as (K1 & _ & _).
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ K1) as (_ & K4 & _ & K5). lia. }
          exact (outside_bandDS W _ _ _ WSH (shadow_band_allDS x XB)).
        + apply (outside_lowDS W AddrAUS.img_hi a WLO).
          destruct HS as [HS|HS];
            [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.statics_rngA_dslc in HS
            |apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.ihdr_rangeA_dslc in HS]; lia.
      -  
        rewrite KB1, EBLK. intros a HW.
        destruct HW as [(b0 & blk & Hb0 & E0 & R0)|(x & (b0 & blk & Hb0 & E0 & R0) & ->)].
        + pose proof (bmapA_InDS _ _ _ _ E0) as Hb3.
          assert (HbL : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb3).
          lazymatch type of R0 with (_ <= ?x < _) => change (ab3_addr blk <= x < ab3_addr blk + ab3_size blk) in R0 end.
          pose proof (blkA_range AI _ _ _ F LA LBL m blk HP HbL) as (BK1 & _ & _).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ BK1) as (BK4 & BK5 & _ & BK6).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK4.
          split; [| split].
          * intros [(k' & Hk' & Rk')|(y & (k' & Hk' & Rk') & Ey)].
            -- assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; right; exact (lremsA_subDS _ _ _ _ Hk')).
               exact (heap_apartDS AI _ _ _ F LA LBL m k' blk a HP Hk'L HbL
                        (lremsA_apartDS _ _ _ _ _ _ LREL ND3 NDL Hk' Hb0 E0) Rk' R0).
            -- assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; right; exact (lremsA_subDS _ _ _ _ Hk')).
               lazymatch type of Rk' with (_ <= ?x < _) => change (ab3_addr k' <= x < ab3_addr k' + ab3_size k') in Rk' end.
               pose proof (blkA_range AI _ _ _ F LA LBL m k' HP Hk'L) as (K1 & _ & _).
               pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ K1) as (_ & K4 & _ & K5).
               pose proof (shadow_band_allDS y ltac:(lia)) as (S1 & S2). rewrite <- Ey in S1, S2.
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, HIGHMEM_LO in BK1, S1, S2. clear -BK1 S1 S2 R0;lia.
          * intros [(k' & Hk' & Rk')|(y & (k' & Hk' & Rk') & Ey)].
            -- assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ Hk')).
               exact (heap_apartDS AI _ _ _ F LA LBL m k' blk a HP Hk'L HbL
                        (nodup_map_neqDS to_ablock LA LBL k' blk NDAL (In_lib_arenaA _ _ Hk') Hb3) Rk' R0).
            -- assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ Hk')).
               lazymatch type of Rk' with (_ <= ?x < _) => change (ab3_addr k' <= x < ab3_addr k' + ab3_size k') in Rk' end.
               pose proof (blkA_range AI _ _ _ F LA LBL m k' HP Hk'L) as (K1 & _ & _).
               pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ K1) as (_ & K4 & _ & K5).
               pose proof (shadow_band_allDS y ltac:(lia)) as (S1 & S2). rewrite <- Ey in S1, S2.
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, HIGHMEM_LO in BK1, S1, S2. clear -BK1 S1 S2 R0;lia.
          * intros HS. destruct HS as [HS|HS];
              [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.statics_rngA_dslc in HS
              |apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.ihdr_rangeA_dslc in HS]; lia.
        + pose proof (bmapA_InDS _ _ _ _ E0) as Hb3.
          assert (HbL : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb3).
          lazymatch type of R0 with (_ <= ?x < _) => change (ab3_addr blk <= x < ab3_addr blk + ab3_size blk) in R0 end.
          pose proof (blkA_range AI _ _ _ F LA LBL m blk HP HbL) as (BK1 & _ & _).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ BK1) as (BK4 & BK5 & _ & BK6).
          pose proof (shadow_band_allDS x ltac:(lia)) as (S1 & S2).
          pose proof (blk_al16DS AI _ _ _ F LA LBL m blk HP HbL) as AL1.
          split; [| split].
          * intros [(k' & Hk' & Rk')|(y & (k' & Hk' & Rk') & Ey)].
            -- assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; right; exact (lremsA_subDS _ _ _ _ Hk')).
               lazymatch type of Rk' with (_ <= ?x < _) => change (ab3_addr k' <= x < ab3_addr k' + ab3_size k') in Rk' end.
               pose proof (blkA_range AI _ _ _ F LA LBL m k' HP Hk'L) as (K1 & _ & _).
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, HIGHMEM_LO in K1, S1, S2. clear -K1 S1 S2 Rk';lia.
            -- assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; right; exact (lremsA_subDS _ _ _ _ Hk')).
               lazymatch type of Rk' with (_ <= ?x < _) => change (ab3_addr k' <= x < ab3_addr k' + ab3_size k') in Rk' end.
               pose proof (blkA_range AI _ _ _ F LA LBL m k' HP Hk'L) as (K1 & _ & _).
               pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ K1) as (_ & K4 & _ & _).
               pose proof (blk_al16DS AI _ _ _ F LA LBL m k' HP Hk'L) as AL2.
               pose proof (heap_disjDS AI _ _ _ F LA LBL m blk k' HP HbL Hk'L
                             (not_eq_sym (lremsA_apartDS _ _ _ _ _ _ LREL ND3 NDL Hk' Hb0 E0))) as DJ.
               exact (shadow_apartDS _ _ _ _ x y AL1 AL2 BK5 K4 DJ R0 Rk' Ey).
          * intros [(k' & Hk' & Rk')|(y & (k' & Hk' & Rk') & Ey)].
            -- assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ Hk')).
               lazymatch type of Rk' with (_ <= ?x < _) => change (ab3_addr k' <= x < ab3_addr k' + ab3_size k') in Rk' end.
               pose proof (blkA_range AI _ _ _ F LA LBL m k' HP Hk'L) as (K1 & _ & _).
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, HIGHMEM_LO in K1, S1, S2. clear -K1 S1 S2 Rk';lia.
            -- assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ Hk')).
               lazymatch type of Rk' with (_ <= ?x < _) => change (ab3_addr k' <= x < ab3_addr k' + ab3_size k') in Rk' end.
               pose proof (blkA_range AI _ _ _ F LA LBL m k' HP Hk'L) as (K1 & _ & _).
               pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ K1) as (_ & K4 & _ & _).
               pose proof (blk_al16DS AI _ _ _ F LA LBL m k' HP Hk'L) as AL2.
               pose proof (heap_disjDS AI _ _ _ F LA LBL m blk k' HP HbL Hk'L
                             (not_eq_sym (nodup_map_neqDS to_ablock LA LBL k' blk NDAL (In_lib_arenaA _ _ Hk') Hb3))) as DJ.
               exact (shadow_apartDS _ _ _ _ x y AL1 AL2 BK5 K4 DJ R0 Rk' Ey).
          * pose proof img_hi_klsDS as IK.
            intros HS. destruct HS as [HS|HS];
              [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.statics_rngA_dslc in HS
              |apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.ihdr_rangeA_dslc in HS]; lia. }
     
    set (X := fun a => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a
                       \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA (bmapA (d_blocks d) LBL)
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds) a).
    assert (FRK : forall a, 0 <= a < 2 ^ 64 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
              m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)).
    { intros a Ha HC NX. unfold X in NX. split; [| intros Y; apply WM; exact Y]. apply MU. rewrite Mem.wa_unsigned by lia.
      apply outside_strmDS; [intros Y; apply NX; left; exact Y| intros Y; apply NX; right; exact Y|].
      destruct HC as [HC|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
      - lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI. unfold lo. lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (_ & _ & BT).
        unfold lo. lia.
      - assert (A0 : 0 <= a' < 2 ^ 47).
        { destruct Ha' as [H1|[(iv & Hiv & Hr)|(cls & A & n & INf & Hr)]].
          - lia.
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI. lia.
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INf) as (B0 & _ & BT).
            cbn in B0, BT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0. lia. }
        rewrite shad_shadow_ofDS. pose proof (shadow_band_allDS a' A0) as (_ & S2).
        destruct ZP as (_ & _ & _ & _ & _ & HL & _). unfold lo in HL |- *. lia. }
    assert (XOK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdKillCloseAS.call_X_okLA LA LBL X).
    { intros a Xa. unfold X in Xa. destruct Xa as [Xa|(b0 & blk & Hb0 & E0 & R0)].
      - left. exists (pb, Ab, tb). split; [exact INB|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in Xa.
        unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - right. right. exists blk. split; [exact (bmapA_InDS _ _ _ _ E0)| exact R0]. }
    assert (MO' : MemInvAo librep hp AI F RNG d' s m' c LA LBL errv).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdKillCloseAS.minvc_close_killA librep hp AI GS_ACI ACI_DSLC ACI_ERRNO
                ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG librep F RNG RNG d d' s s m m' c LA LBL LBL
                errv sp X);
        [ exact AOK| exact MO| lia| lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl
        | exact FRK| exact XOK| exact HP'| reflexivity| exact AEF'| exact MI'| exact RT'| exact ST2
        | exact REL'| exact WF'| exact KA1| exact KT1| exact KP1| exact KC1| exact LR'| exact SYS'| exact SBUF'| exact GZ'| ].
      intros x hx. change (0x800e6bd0 <= x < 0x800e6c58) in hx.
      split;[|intros Y;apply WM;exact Y]. apply MU. rewrite Mem.wa_unsigned by lia.
      eapply outside_bandDS;[exact WSH|]. change (0x7fff7000 < x < 0x10007fff8000). lia. }
     
    pose proof ZF as (_ & _ & _ & SLS & _).
    assert (OA : 0 <= AddrAUS.o_z_stream__adler /\ AddrAUS.o_z_stream__adler + 8 <= 112)
      by (split; intro Y; vm_compute in Y; discriminate Y).
    destruct (SLS (pv + AddrAUS.o_z_stream__adler) 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RA8 & WS8).
    destruct (adler_of_srepSA m' _ HA pv (zr_strm zr) ds' SR') as (ADL & ADR).
    destruct (strm_shz0A m' _ HA pv (zr_strm zr) ds' SR') as (SH0 & _).
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc', m'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact RCV|].
    split.
    { apply DriverAstrStreamLawsAU.closed. split.
      - apply (proj2 (MemInvAc_iff librep hp AI F RNG d' s m' c));exists LA,LBL,errv;exact MO'.
      - eapply DriverAstrImageAU.preserved;[exact MU|exact WM|apply IMG;lia|exact buffer]. }
    split.
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|].
      apply disj_ofDS. eapply Forall_impl; [| exact WHI]. intros iv H. right. exact H. }
    split.
    {  
      intros a Ha HC. split; [| intros Y; apply WM; exact Y]. apply MU. rewrite Mem.wa_unsigned by lia.
      unfold aclientA in HC.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NX)|[[(iv & Hiv & Hr) _]|(a' & Ha' & NX & ->)]]]].
      - exact (outside_highDS W sp a WHI ltac:(lia)).
      - assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
        pose proof (blkA_range AI _ _ _ F LA LBL m b HP HbA) as (_ & _ & B3).
        apply outside_strmDS; [| | unfold lo; lia].
        + intros Fs. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in Fs.
          apply (heap_apartDS AI _ _ _ F LA LBL m b (pb, Ab, tb) a HP HbA INBL); [| exact Hr| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
          apply (nodup_map_neqDS to_ablock (ac_lb F) (LA ++ LBL)); [exact NDALL| exact Hb|].
          apply in_or_app. left. exact (In_lib_arenaA _ _ INB).
        + intros (b0 & blk0 & Hb0 & E0 & R0).
          pose proof (bmapA_InDS _ _ _ _ E0) as Hb3.
          assert (Hb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb3).
          apply (heap_apartDS AI _ _ _ F LA LBL m b blk0 a HP HbA Hb0L); [| exact Hr| exact R0].
          apply (nodup_map_neqDS to_ablock (ac_lb F) (LA ++ LBL)); [exact NDALL| exact Hb|].
          apply in_or_app. right. exact Hb3.
      - pose proof (FKA _ Hb) as FK.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ FK) as (_ & _ & FK3 & _).
        assert (INF : In b (LBa F LA LBL)) by (unfold LBa; apply in_or_app; right; exact Hb).
        apply outside_strmDS; [| | unfold lo; lia].
        + intros Fs. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in Fs.
          assert (NE : to_ablock (pb, Ab, tb) <> b).
          { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as N0.
            unfold LBa in N0. exact (nodup_app_neqDS _ _ _ _ N0 (in_map _ _ _ INBL) Hb). }
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                        (In_LBa_l _ _ _ _ INBL) INF NE) as DJ.
          cbn in DJ. lia.
        + intros (b0 & blk0 & Hb0 & E0 & R0).
          pose proof (bmapA_InDS _ _ _ _ E0) as Hb3.
          assert (Hb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb3).
          assert (NE : to_ablock blk0 <> b).
          { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as N0.
            unfold LBa in N0. exact (nodup_app_neqDS _ _ _ _ N0 (in_map _ _ _ Hb0L) Hb). }
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                        (In_LBa_l _ _ _ _ Hb0L) INF NE) as DJ.
          destruct blk0 as [[pq A] k]. cbn in DJ. unfold ab3_addr, ab3_size in R0. cbn [fst snd] in R0. clear -DJ Hr R0;lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
        exact (outside_lowDS W AddrAUS.img_hi a WLO ltac:(lia)).
      - assert (A0 : 0 <= a' < 2 ^ 47).
        { destruct Ha' as [H1|(b & Hb & Hr)]; [lia|].
          pose proof (FKA _ Hb) as FK.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ FK) as (_ & FK2 & _ & FK4). lia. }
        exact (outside_bandDS W _ _ _ WSH (shadow_band_allDS a' A0)). }
    split; [exact ADL|]. split; [exact ADR|].
    split; [lia|]. split; [lia|]. split.
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepEntryA.srep_defA_entryA m (d_blocks d) LBL HA pv z ds SREP) as entry.
      repeat match type of entry with ex _ => destruct entry as [? entry] | _ /\ _ => destruct entry as [? entry] end;exact entry. }
    split; [exact (shz0_byteDS m' pv 112 (pv + AddrAUS.o_z_stream__adler) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SH0)|].
    split; [exact RA8|].
    exact (shad_rng_ofDS RNG (pv + AddrAUS.o_z_stream__adler) 8 ltac:(lia) ltac:(lia) WS8).
  Qed.
End DsdProofSA.
