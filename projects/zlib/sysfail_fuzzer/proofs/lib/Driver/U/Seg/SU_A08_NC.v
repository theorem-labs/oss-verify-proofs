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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma cells_size_map_C8_8N : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

 
Lemma su8_struct_keep : forall (m m' : mem) (hb : block) tx tm xfl osv xl hc pe pn pc, blk_size hb = 96 ->
  su8_struct m (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
  (forall A0 cs, rw_cells psegsUS m A0 cs -> blk_addr hb <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr hb + blk_size hb ->
     rw_cells psegsUS m' A0 cs) ->
  su8_struct m' (blk_addr hb) tx tm xfl osv xl hc pe pn pc.
Proof.
  intros m m' hb tx tm xfl osv xl hc pe pn pc HBS (S1 & S2 & S3 & S4) K. rewrite HBS in K.
  split; [apply (K _ _ S1); [lia| cbn [cells_size csize Nat.add]; lia]|].
  split; [apply (K _ _ S2); [lia| cbn [cells_size csize Nat.add]; lia]|].
  split; [apply (K _ _ S3); [lia| cbn [cells_size csize Nat.add]; lia]|].
  apply (K _ _ S4); [lia| cbn [cells_size csize Nat.add]; lia].
Qed.

 
Lemma hbuf_keep : forall (m m' : mem) (pre pre' : list block) o b p, hbufO m pre o b p ->
  (forall x, In x pre -> In x pre') ->
  (forall b0 A0 cs, In b0 pre -> rw_cells psegsUS m A0 cs -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
     rw_cells psegsUS m' A0 cs) ->
  hbufO m' pre' o b p.
Proof.
  intros m m' pre pre' o b p HB INC K. unfold hbufO in *. destruct o as [l|]; [| exact HB].
  destruct HB as (Hb & Ep & Sz & RC & FB & LN).
  split; [exact (INC b Hb)|]. split; [exact Ep|]. split; [exact Sz|]. split; [| split; [exact FB| exact LN]].
  apply (K b _ _ Hb RC); [lia| cbn [cells_size csize]; lia].
Qed.

 
Lemma su8_bands_keep : forall F (m m' : mem) sv hnv,
  (forall A0 cs, rw_cells psegsUS m A0 cs -> ac_sp F - 352 <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F ->
     rw_cells psegsUS m' A0 cs) ->
  su8_bands F m sv hnv -> su8_bands F m' sv hnv.
Proof.
  intros F m m' sv hnv K ((w0 & j1 & w80 & j2 & j3 & B0 & B1) & HN & LSV & SV).
  split; [exists w0, j1, w80, j2, j3; split; [apply K; [exact B0| lia| cbn [cells_size csize Nat.add]; lia]
                                             | apply K; [exact B1| lia| cbn [cells_size csize Nat.add]; lia]]|].
  split; [apply K; [exact HN| lia| cbn [cells_size csize Nat.add]; lia]|].
  split; [exact LSV|]. apply K; [exact SV| unfold SU_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_8N, LSV; unfold SU_DS_SAVES_OFF; lia].
Qed.

 
Lemma zgrant_mf8 : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (dsl_zalloc_spec_r2.zgrant d p t).
Proof.
  intros d p t PCF. unfold dsl_zalloc_spec_r2.zgrant. constructor; cbn; try reflexivity; try lia.
  - exists []. reflexivity.
  - exists [(p, t)]. reflexivity.
Qed.

Lemma zgrant_steps8 : forall (d : DS) p t, d_steps (dsl_zalloc_spec_r2.zgrant d p t) = d_steps d.
Proof. intros d p t. destruct d; reflexivity. Qed.

 
Lemma nodup_split8 : forall (L1 L2 : list block) x, List.NoDup (map blk_id (L1 ++ L2)) -> In x L1 -> In x L2 -> False.
Proof.
  induction L1 as [|y L1 IH]; intros L2 x ND H1 H2; [destruct H1|].
  cbn [app map] in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct H1 as [E|H1]; [subst y| exact (IH L2 x ND H1 H2)].
  apply NI. apply in_map. apply in_or_app. right. exact H2.
Qed.

Lemma nodup_map_inj8 : forall (L : list block) x y, List.NoDup (map blk_id L) -> In x L -> In y L -> blk_id x = blk_id y -> x = y.
Proof.
  induction L as [|z L IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn [map] in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct Hx as [Hx|Hx]; destruct Hy as [Hy|Hy].
  - congruence.
  - exfalso. apply NI. rewrite Hx, E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite Hy, <- E. apply in_map. exact Hx.
  - exact (IH x y ND Hx Hy E).
Qed.

 
Lemma in_pre_heap8 : forall (LB pre LA0 LBL : list block) b, In b pre -> In b (LB ++ (pre ++ LA0) ++ LBL).
Proof. intros LB pre LA0 LBL b Hb. apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb. Qed.

Section RcNC.
  Context {rc : runConstT}.

Lemma heap_apart8 : forall st (L : list block) m b b', RHEAP st L m -> In b L -> In b' L -> b <> b' ->
  blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
Proof.
  intros st L m b b' HP Hb Hb' NE. apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st L m b b' HP Hb Hb').
  intros E. apply NE. eapply nodup_map_inj8; [exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact Hb| exact Hb'| exact E].
Qed.

 
Lemma munch_join8 : forall (a b c : Z) (m m' : mem), a <= b <= c -> munch [(a, b); (b, c)] m m' -> munch [(a, c)] m m'.
Proof. intros a b c m m' L MU x O. apply MU. cbn [outside] in *. destruct O as [O _]. split; [lia| split; [lia| exact I]]. Qed.

   
  Lemma stk_of_rpres8 : forall LB SP (X : Z -> Prop) m m' lo hi, rpres LB SP X m m' -> stk psegsUS m lo hi -> SP <= lo ->
    (forall a, lo <= a < hi -> ~ X a) -> stk psegsUS m' lo hi.
  Proof.
    intros LB SP X m m' lo hi RP (H1 & H2 & H) LS NX. split; [exact H1|]. split; [exact H2|].
    intros a Ha. destruct (H a Ha) as [W (b & R)].
    destruct (RP a ltac:(lia) ltac:(left; lia) (NX a Ha)) as [E WV].
    split; [exact (WV W)|]. exists b. unfold mrd in *. rewrite E. exact R.
  Qed.

 
Lemma hbuf_store : forall st (LB pre LA0 LBL : list block) (m m' : mem) o b p (hb : block) l h,
  RHEAP st (LB ++ (pre ++ LA0) ++ LBL) m -> In hb pre -> (o <> None -> b <> hb) ->
  blk_addr hb <= l -> h <= blk_addr hb + blk_size hb ->
  munch [(l, h)] m m' -> wmono psegsUS m m' -> hbufO m pre o b p -> hbufO m' pre o b p.
Proof.
  intros st LB pre LA0 LBL m m' o b p hb l h HP Hhb NE L1 L2 MU WM HB.
  unfold hbufO in *. destruct o as [bs|]; [| exact HB].
  destruct HB as (Hb & Ep & Sz & RC & FB & LN).
  split; [exact Hb|]. split; [exact Ep|]. split; [exact Sz|]. split; [| split; [exact FB| exact LN]].
  eapply rw_cells_transport; [exact RC| exact MU| exact WM|].
  assert (NEB : b <> hb) by (apply NE; discriminate).
  pose proof (heap_apart8 st _ m b hb HP (in_pre_heap8 LB pre LA0 LBL b Hb) (in_pre_heap8 LB pre LA0 LBL hb Hhb) NEB) as D.
  cbn [disjoint_from cells_size csize fst snd]. split; [| exact I]. lia.
Qed.
End RcNC.
