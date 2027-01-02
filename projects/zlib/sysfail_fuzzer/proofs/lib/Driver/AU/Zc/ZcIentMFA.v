(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInflateStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfWEA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcFkKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiBackStmtA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadObliv InflatePad InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require IbE3aA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflMem6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require MsgA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_CallH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation fk_keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0)).

 
Ltac sharM :=
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz in *; rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
  rewrite ?Z2Nat.id in * by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.

 
Lemma roda_of_invM : forall M, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbCtx6a.roda_clear M.
Proof.
  intros M HI x Hx. destruct (M x) as [b|] eqn:E; [|reflexivity]. exfalso.
  pose proof (HI x b E) as R. unfold s6a_segs in R. rewrite DAUSImg.p_ro_addr in R.
  apply andb_false_iff in R. unfold RODA_LO, RODA_HI in Hx.
  destruct R as [R|R]; [apply Z.leb_gt in R | apply Z.ltb_ge in R]; lia.
Qed.

 
Lemma bytes_keepM : forall LB (m M : mem) A bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A bs -> fk_keep LB m M ->
  (forall i, (i < length bs)%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB (A + Z.of_nat i)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS M A bs.
Proof.
  intros LB m M A bs (H0 & H1 & H) FK IN. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  assert (E : M (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))) by (apply FK; [lia| left; exact (IN i Hi)]).
  rewrite E. reflexivity.
Qed.

Lemma rw_cells_keepM : forall LB (m M : mem) A cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A cs -> fk_keep LB m M ->
  (forall x, m x <> None -> M x <> None) ->
  (forall i, (i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs)%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB (A + Z.of_nat i)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS M A cs.
Proof.
  intros LB m M A cs [[Hwf HB] HW] FK G IN. split; [split; [exact Hwf|]|].
  - eapply bytes_keepM; [exact HB | exact FK |]. intros i Hi. apply IN. rewrite <- (cells_bytes_length cs Hwf). exact Hi.
  - exact (wr_at_transport psegsAUS m M A _ HW (ShadowKitA.wmono_grow _ m M G)).
Qed.

 
Lemma blk_inM : forall (LB3 : list ablk3) (FK : list ablock) b P n, In b LB3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= P ->
  P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b ->
  forall a, P <= a < P + n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) a.
Proof.
  intros LB3 FK b P n Hb H1 H2 a Ha. exists (ArmStmtSAU.to_ablock b). split.
  - apply in_or_app. left. apply in_map. exact Hb.
  - unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size in *. cbn. lia.
Qed.

 
Lemma keep_agreeM : forall LB (m M : mem) P n, fk_keep LB m M ->
  (forall a, P <= a < P + n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB a) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(0, P); (P + n, 2 ^ 64 - (P + n))] m M.
Proof.
  intros LB m M P n FK IN x Hx. cbn [MemRel.in_franges] in Hx.
  pose proof (bv_unsigned_in_range 64 x) as Rx. change (bv_modulus 64) with (2 ^ 64) in Rx.
  pose proof (FK (bv_unsigned x) ltac:(lia) (or_introl (IN (bv_unsigned x) ltac:(lia)))) as E.
  rewrite !Z_to_bv_bv_unsigned in E. exact E.
Qed.

Lemma disj_inM : forall P n Q k, P <= Q -> Q + k <= P + n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges [(0, P); (P + n, 2 ^ 64 - (P + n))] Q k.
Proof. intros P n Q k H1 H2 x Hx Hin. cbn [MemRel.in_franges] in Hin. lia. Qed.

 
Lemma cells_keepM : forall LB (m M : mem) A n P st w k f, fk_keep LB m M ->
  (forall a, A <= a < A + n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB a) -> 0 <= A -> A + n <= 2 ^ 64 ->
  A <= P -> P + st * k <= A + n -> Z.of_nat w <= st -> 0 <= P ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m P st w k f -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M P st w k f.
Proof.
  intros LB m M A n P st w k f FK IN HA HAn H1 H2 Hw HP H.
  exact (MemRel.cells_agree_out s6a_segs _ m M P st w k f (keep_agreeM LB m M A n FK IN) (disj_inM A n P (st * k) H1 H2)
           Hw HP ltac:(lia) H).
Qed.

 
Lemma zs_cell8M : forall LB (m M : mem) pv o x, fk_keep LB m M -> (forall y, m y <> None -> M y <> None) ->
  (forall a, pv <= a < pv + 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB a) -> 0 <= o -> o + 8 <= 112 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + o) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz x)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (pv + o) 8 x.
Proof.
  intros LB m M pv o x FK GR IN H0 H1 H.
  pose proof (rw_cells_keepM LB m M (pv + o) _ H FK GR ltac:(intros i Hi; apply IN; cbn in Hi; lia)) as H'.
  pose proof (IbE3aA.rw_cells_cell8A M (pv + o) _ 0 x H' eq_refl) as X. rewrite Z.add_0_r in X. exact X.
Qed.

Lemma zs_cell4M : forall LB (m M : mem) pv o x, fk_keep LB m M -> (forall y, m y <> None -> M y <> None) ->
  (forall a, pv <= a < pv + 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB a) -> 0 <= o -> o + 4 <= 112 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + o) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz x)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (pv + o) 4 x.
Proof.
  intros LB m M pv o x FK GR IN H0 H1 H.
  pose proof (rw_cells_keepM LB m M (pv + o) _ H FK GR ltac:(intros i Hi; apply IN; cbn in Hi; lia)) as H'.
  pose proof (IbE3aA.rw_cells_cell4A M (pv + o) _ 0 x H' eq_refl) as X. rewrite Z.add_0_r in X. exact X.
Qed.

Lemma msg_okM : forall msg p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.zmsg_infA msg p -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.MsgA.msgA_ok msg p.
Proof. intros msg p [(-> & ->) | (_ & H)]; [exact MsgA.msgA_ok_null | right; exact H]. Qed.

 
Lemma in_cellsM : forall (M : mem) inp (inb : list Z) ocap z (pd : list Z),
  length pd = 4%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS M (inp - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes pd) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS M inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes inb) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (inp - 4) 1 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_CallH.cpA pd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb ocap z)))).
Proof.
  intros M inp inb ocap z pd PL B0 B1 i Hi.
  assert (EI : ic_input (InflA_CallH.cpA pd (mkZCall inb ocap z))
               = InflatePadObliv.arr_padp pd (InflateInvC.arr_pad4 (arr_of_list inb))) by reflexivity.
  rewrite EI.
  destruct (Z_lt_dec i 4) as [H4 | H4].
  - pose proof (IbE3aA.bytes_cells1A M (inp - 4) pd B0 i ltac:(unfold zlength; cbn [length]; lia)) as C.
    unfold InflatePadObliv.arr_padp. rewrite InflatePadObliv.arr_get_init'. cbv beta.
    replace (i <? 4) with true by (symmetry; apply Z.ltb_lt; lia). exact C.
  - pose proof (IbE3aA.bytes_cells1A M inp inb B1 (i - 4) ltac:(lia)) as C.
    rewrite InflatePadObliv.arr_get_padp by lia. rewrite InflatePad.arr_get_pad4.
    rewrite IbE3aA.e3_arr_get_of_listA by lia.
    replace (inp - 4 + 1 * i) with (inp + 1 * (i - 4)) by lia. exact C.
Qed.

 
Lemma shz0_midM : forall (m : mem) P len Q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m P len -> P mod 8 = 0 -> 0 <= P ->
  Q mod 8 = 0 -> P <= Q -> Q + n <= P + len -> len mod 8 = 0 -> n mod 8 = 0 -> 0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m Q n.
Proof.
  intros m P len Q n H HP HP0 HQ PQ QL Hl Hn Hn0.
  assert (Ea : exists a, Q = P + 8 * a /\ 0 <= a) by (exists ((Q - P) / 8); Z.div_mod_to_equations; split; lia).
  assert (Eb : exists b, n = 8 * b /\ 0 < b) by (exists (n / 8); Z.div_mod_to_equations; split; lia).
  assert (Ec : exists c, len = 8 * (((Q - P) / 8) + n / 8 + c) /\ 0 <= c)
    by (exists ((P + len - Q - n) / 8); Z.div_mod_to_equations; split; lia).
  destruct Ea as (a & -> & Ha). destruct Eb as (b & -> & Hb). destruct Ec as (c & Elen & Hc).
  replace ((P + 8 * a - P) / 8) with a in Elen by (Z.div_mod_to_equations; lia).
  replace (8 * b / 8) with b in Elen by (Z.div_mod_to_equations; lia).
  rewrite Elen in H. clear Elen.
  assert (H1 : shz0 s6a_segs m (P + 8 * a) (8 * (b + c))).
  { destruct (Z.eq_dec a 0) as [-> | Ha0].
    - replace (P + 8 * 0) with P by lia. replace (0 + b + c) with (b + c) in H by lia. exact H.
    - replace (a + b + c) with (a + (b + c)) in H by lia.
      exact (proj2 (proj1 (IbStk6a.shz0_split m P a (b + c) HP HP0 ltac:(lia) ltac:(lia)) H)). }
  assert (HQ8 : (P + 8 * a) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct (Z.eq_dec c 0) as [-> | Hc0].
  - replace (b + 0) with b in H1 by lia. exact H1.
  - exact (proj1 (proj1 (IbStk6a.shz0_split m (P + 8 * a) b c HQ8 ltac:(lia) Hb ltac:(lia)) H1)).
Qed.

 
Lemma sh_lowerM : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + (addr! (AddrAUS.img_hi / 8)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a.
Proof. intros a Ha. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma sh_hiM : forall a, 0 <= a <= 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO.
Proof.
  intros a Ha. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Lemma sh_fakeM : forall a b, 0 <= a -> a + (addr! AFake_iface.FAKESZ) <= b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a + (addr! (AFake_iface.FAKESZ / 8)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of b.
Proof. intros a b H0 H1. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

 
Lemma sh_rangeM : forall Q k x, 0 <= Q -> Q mod 8 = 0 -> 0 < k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of Q <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of Q + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz Q (8 * k)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of Q <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (Q + 8 * k).
Proof. intros Q k x H0 H1 H2 H. sharM. Qed.

Lemma sh_tabM : forall P len x, 0 <= P -> P + len <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi -> 0 < len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + (addr! (AddrAUS.img_hi / 8)).
Proof. intros P len x H0 H1 H2 H. sharM. Qed.

Section MemA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).

   
  Lemma shz_heapM : forall L RNG st (LB3 : list ablk3) (FK : list ablock) (M : mem) F P len b,
    AHEAPa L RNG st (FKBo0 F :: map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) M -> In b LB3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= P ->
    P + len <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b -> 0 < len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS M P len.
  Proof using.
    intros L RNG st LB3 FK M F P len [[p A] n] HM Hb B1 B2 Hl.
    unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size in B1, B2. cbn in B1, B2.
    assert (Hb' : In (ArmStmtSAU.to_ablock (p, A, n)) (FKBo0 F :: map ArmStmtSAU.to_ablock LB3 ++ FK))
      by (right; apply in_or_app; left; apply in_map; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI L RNG st _ M p A n HM Hb')
      as (_ & (AB1 & AB2 & AB3 & AB4) & _ & _ & SB & _).
    pose proof (@ATOP_hi rc) as AHi.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in AB1.
    apply (ShzHeapA.shz_of_ablock_any psegsAUS M A n P len SB); [lia | lia | Z.div_mod_to_equations; lia | lia | lia | lia].
  Qed.

  Lemma shz0_heapM : forall L RNG st (LB3 : list ablk3) (FK : list ablock) (M : mem) F P len b,
    AHEAPa L RNG st (FKBo0 F :: map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) M -> In b LB3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= P ->
    P + len <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b -> 0 < len -> 0 <= P -> P mod 8 = 0 -> len mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS M P len.
  Proof using.
    intros L RNG st LB3 FK M F P len b HM Hb B1 B2 Hl HP P8 L8.
    apply (GlobShzA.shz0_of_shz8A M P len HP P8 L8 Hl).
    exact (shz_heapM L RNG st LB3 FK M F P len b HM Hb B1 B2 Hl).
  Qed.

   
  Lemma tab_disjM : forall (SP lo FA fk P len x : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + 17152 <= SP -> SP - 703 <= FA <= SP - 672 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fk (fk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) -> 0 <= P -> P + len <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi -> 0 < len ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges ([(SP - 672, 672)] ++ [(fk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of fk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8)]
                  ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out FA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) x.
  Proof using.
    intros SP lo FA fk P len x AL LS Fa FKA H0 H1 H2 Hx Hin.
    pose proof (@ATOP_lo rc) as ALo.
    pose proof (sh_tabM P len x H0 H1 H2 Hx) as Bx. clear Hx.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ in FKA.
    pose proof (sh_lowerM fk ltac:(lia)) as Bf. pose proof (sh_lowerM (FA - 4096) ltac:(lia)) as Bs.
    unfold FrameA.SM_STK, stk_out, AFake_iface.FAKESZ in Hin. cbn [app MemRel.in_franges] in Hin.
    unfold SHB in *. lia.
  Qed.

   
  Lemma stk_disjM : forall (SP lo FA fk x : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + 17152 <= SP -> SP <= 2 ^ 47 -> SP - 703 <= FA <= SP - 672 -> FA mod 32 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fk (fk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) -> fk + (addr! AFake_iface.FAKESZ) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (FA - 16384) <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (FA - 16384) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (FA - 16384) 12288) ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges ([(SP - 672, 672)] ++ [(fk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of fk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8)]
                  ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out FA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) x.
  Proof using.
    intros SP lo FA fk x AL LS SP47 Fa Fm FKA FKT Hx Hin.
    pose proof (@ATOP_lo rc) as ALo.
    assert (Bx : shadow_of (FA - 16384) <= x < shadow_of (FA - 16384 + 8 * 1536)).
    { apply sh_rangeM; [lia | clear - Fm; Z.div_mod_to_equations; lia | lia | exact Hx]. }
    clear Hx. replace (FA - 16384 + 8 * 1536) with (FA - 4096) in Bx by lia.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ in FKA.
    pose proof (sh_hiM (FA - 4096) ltac:(lia)) as B1.
    pose proof (sh_lowerM (FA - 16384) ltac:(lia)) as B2.
    pose proof (sh_fakeM fk (FA - 16384) ltac:(lia) ltac:(lia)) as B3.
    unfold FrameA.SM_STK, stk_out, AFake_iface.FAKESZ in Hin. cbn [app MemRel.in_franges] in Hin.
    change ((addr! AFake_iface.FAKESZ) / 8) with (addr! (AFake_iface.FAKESZ / 8)) in Hin. unfold SHB, HIGHMEM_LO in *. lia.
  Qed.

   
  Lemma ent_memA : forall (R0 : bvmap 5 word) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB3 : list ablk3) (FK : list ablock)
      (BM : N -> option ablk3) (HA : Z -> option Z) (m m' : mem)
      (SP lo pv S inp outp W ocap flush F : Z) (inb : list Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (sT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (junk : list byte)
      (pd : list Z),
    (forall b blk, BM b = Some blk -> In blk LB3) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INFW_STACK_A <= SP -> SP <= 2 ^ 47 -> SP mod 16 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INFW_STACK_A ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_at_hz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHkStmtA.HKA_ZC) m BM
      HA pv z sT S W 0 ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LB3 pv 112 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK pv 112) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.zi_cursorsA m pv inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) outp ocap ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes inb) -> length pd = 4%nat ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (inp - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes pd) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LB3 (inp - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (inp - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m outp [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat ocap) junk] -> 0 <= ocap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= outp ->
    (0 < ocap -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LB3 outp ocap \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK outp ocap)
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m outp ocap /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m outp ocap) -> outp + ocap <= 2 ^ 47 ->
     
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window sT) <> 0 -> W <> 0) ->
    (0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window sT) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m W (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window sT))) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_LENFIX_A 2048 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_DISTFIX_A 128 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_ORDER_A 38 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out ([(SP - 672, 672)] ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA SP) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) m m' ->
    fk_keep (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) m m' -> (forall x, m x <> None -> m' x <> None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA SP) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK ->
    AHEAPa L RNG st (FKBo0 F :: map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwEntry.infw_fkokA L F ->
    (exists (j0 j1 j2 : word) (jk : list byte),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' F [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 32 jk; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F))]) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_En5a.CMEMA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcInfWEA.infw_cvZA R0 SP pv S inp outp W (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) ocap (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window sT)) flush
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_total_out z) F L)
      sT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_CallH.cpA pd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb ocap z)) m'.
  Proof using.
    intros R0 L RNG st LB3 FK BM HA m m' SP lo pv S inp outp W ocap flush F inb z sT junk pd
      BMI ST AL LS SP47 SPm SZ0 SR PVB CUR INB PL IN0 IIB IAW OUT OC0 OI OPOS OP47 WNZ WAW TLF TDF TOR FKA
      AGo FKK GR MI RT SZM HM FOK FRC.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (fa_ofA_bounds SP) as (Fa1 & Fa2). unfold IA_SAVE in Fa1.
    unfold A_infwStmt.INFW_STACK_A in LS, SZ0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HM)
      as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    set (WN := arr_len (is_window sT)) in *.
    assert (ZI0 : 0 <= zlength inb) by (unfold zlength; lia).
     
    destruct SR as (ZS & _ & SC & SL & SW & SCo & SWn & _ & (GS & GW) & (WRS & WRW & WRZ) & _ & IV & SHk).
    destruct IV as (Sm & SI & S47 & _ & PVI & PVAm & _ & WP & _).
    destruct SHk as (ZSH & _).
    assert (PV47 : pv + 112 <= 2 ^ 47) by (clear - PVAm; unfold amem_rng, SHB, HIGHMEM_LO in PVAm; lia).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in *.
    destruct ZS as (ZSs & ZSa & ZSf & ZSo & ZSti & ZSto & ZSdt & ZSad & ZSm & _ & _ & _ & _ & _ & PV0 & PVm & _).
    destruct CUR as (CNi & CAi & CNo & CAo).
    assert (S8 : S mod 8 = 0) by (clear - Sm; Z.div_mod_to_equations; lia).
     
    pose proof (ZcFkKitA.in_block_of_placeZ LB3 FK pv 112 PVB) as INZ.
    destruct GS as (bs & EbS & ES & ENS). change (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) with 0 in ES, ENS.
    pose proof (BMI _ _ EbS) as IbS.
    assert (SB1 : ArmStmtSAU.ab3_addr bs <= S) by (unfold ArmStmtSAU.ab3_addr; lia).
    assert (SB2 : S + 7176 <= ArmStmtSAU.ab3_addr bs + ArmStmtSAU.ab3_size bs)
      by (unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size; lia).
    pose proof (blk_inM LB3 FK bs S 7176 IbS SB1 SB2) as INS.
    assert (WBK : WN <> 0 -> exists bw, In bw LB3 /\ ArmStmtSAU.ab3_addr bw <= W
                                       /\ W + WN <= ArmStmtSAU.ab3_addr bw + ArmStmtSAU.ab3_size bw).
    { intros Hw. pose proof (WNZ Hw) as W0. unfold ZRepA.ogrant_atA in GW. revert GW.
      destruct (is_window_blk sT) as [b|]; intros GW; [| exfalso; exact (W0 GW)].
      destruct GW as (bw & Eb & E1 & E2). change (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) with 0 in E1, E2.
      exists bw. unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size. split; [exact (BMI _ _ Eb) | lia]. }
    destruct IIB as (bi & Hbi & I1 & I2).
    pose proof (blk_inM LB3 FK bi (inp - 4) (zlength inb + 4) Hbi I1 I2) as INI.
     
    assert (INB' : bytes_at psegsAUS m' inp (Stdio.to_bytes inb)).
    { apply (bytes_keepM _ m m' inp _ INB FKK). intros i Hi. unfold Stdio.to_bytes in Hi. rewrite length_map in Hi.
      apply INI. unfold zlength. lia. }
    assert (IN0' : bytes_at psegsAUS m' (inp - 4) (Stdio.to_bytes pd)).
    { apply (bytes_keepM _ m m' (inp - 4) _ IN0 FKK). intros i Hi. unfold Stdio.to_bytes in Hi.
      rewrite length_map in Hi. cbn [length] in Hi. apply INI. lia. }
     
    set (c := InflA_CallH.cpA pd (mkZCall inb ocap z)).
    pose proof (in_cellsM m' inp inb ocap z pd PL IN0' INB') as IC. fold c in IC.
    assert (Eni : ic_next_in c = 4) by reflexivity.
    assert (Eai : ic_avail_in c = zlength inb) by reflexivity.
    assert (Eti : ic_total_in c = zs_total_in z) by reflexivity.
    assert (Eno : ic_next_out c = 0) by reflexivity.
    assert (Eao : ic_avail_out c = ocap) by reflexivity.
    assert (Eto : ic_total_out c = zs_total_out z) by reflexivity.
    assert (Ems : ic_msg c = zs_msg z) by reflexivity.
    assert (Ead : ic_adler c = zs_adler z) by reflexivity.
    assert (Edt : ic_data_type c = zs_data_type z) by reflexivity.
    clearbody c.
     
    assert (AWT : forall P n, Callee6a.asan_win m P n -> Callee6a.asan_win m' P n).
    { intros P n (Ha & Hn & RLO & RHI & R1 & R2 & R3 & R4 & Hw). split; [exact Ha|]. split; [exact Hn|].
      exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      unfold shw in *. exact (wr_at_transport psegsAUS m m' _ _ Hw (ShadowKitA.wmono_grow _ m m' GR)). }
    assert (MWR : forall a n, wr_at psegsAUS m a n -> AddrAUS.img_hi <= a -> MemRel.mapped m' a n).
    { intros a n H Ha. apply (IbE3aA.mapped_of_wr_atA m' a n); [| right; exact Ha].
      exact (wr_at_transport psegsAUS m m' a n H (ShadowKitA.wmono_grow _ m m' GR)). }
    assert (MST : forall a n, lo <= a -> a + n <= SP -> MemRel.mapped m' a n).
    { intros a n H1 H2 x Hx. apply GR. exact (ZdDeflRepA.mapped_of_stkA m lo SP a n ST H1 H2 ltac:(lia) x Hx). }
     
    assert (TD : forall P len, 0 <= P -> P + len <= AddrAUS.img_hi -> 0 < len ->
              MemRel.disj_franges ([(SP - 672, 672)] ++ FrameA.fake_out L ++ stk_out (fa_ofA SP) FrameA.SM_STK)
                (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H0 H1 H2 x Hx.
      exact (tab_disjM SP lo (fa_ofA SP) (ABase.al_fake L) P len x AL ltac:(lia) ltac:(lia) FKA H0 H1 H2 Hx). }
    unfold ZcInfWEA.infw_cvZA.
    apply InflA_En5a.CMA;
      cbn [ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_flush ca_TOT0 ca_fa ca_ff ca_opq ca_NF
           ca_CSP ca_SCR ca_FK].
    -  
      exact (roda_of_invM m' MI).
    -  
      unfold ZiRepA.LENFIX_A, ZiRepA.DISTFIX_A in SC. unfold IA_LENFIX, IA_DISTFIX.
      exact (ISLayout.isl_scalars_agree s6a_segs _ _ _ m m' S _ _ SC (keep_agreeM _ m m' S 7176 FKK INS)
               (disj_inM S 7176 S ISLayout.isl_SIZE ltac:(lia) ltac:(unfold ISLayout.isl_SIZE; lia))
               ltac:(lia) ltac:(unfold ISLayout.isl_SIZE; lia)).
    -  
      refine (cells_keepM _ m m' S 7176 _ _ _ _ _ FKK INS _ _ _ _ _ _ SL); lia.
    -  
      refine (cells_keepM _ m m' S 7176 _ _ _ _ _ FKK INS _ _ _ _ _ _ SW); lia.
    -  
      refine (cells_keepM _ m m' S 7176 _ _ _ _ _ FKK INS _ _ _ _ _ _ SCo); lia.
    -  
      intros Hw. pose proof (WNZ Hw) as W0. destruct (WBK Hw) as (bw & Hbw & W1 & W2).
      destruct (WP W0) as (_ & _ & _ & WI & W47 & _).
      refine (cells_keepM _ m m' W WN _ _ _ _ _ FKK (blk_inM LB3 FK bw W WN Hbw W1 W2) _ _ _ _ _ _ (SWn W0)); lia.
    -  
      exact IC.
    -  
      rewrite Eno. intros i Hi. exfalso. lia.
    -  
      unfold izsA. cbn [ca_ZP ca_I0 ca_P0 ca_S ca_fa ca_ff ca_opq].
      rewrite Eni, Eai, Eti, Eno, Eao, Eto, Ems, Ead, Edt.
      replace (inp - 4 + 4) with inp by lia. replace (outp + 0) with outp by lia.
      split; [exact (zs_cell8M _ m m' pv 0 inp FKK GR INZ ltac:(lia) ltac:(lia) CNi)|].
      split; [exact (zs_cell4M _ m m' pv 8 (zlength inb) FKK GR INZ ltac:(lia) ltac:(lia) CAi)|].
      split; [exact (zs_cell8M _ m m' pv 16 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSti)|].
      split; [exact (zs_cell8M _ m m' pv 24 outp FKK GR INZ ltac:(lia) ltac:(lia) CNo)|].
      split; [exact (zs_cell4M _ m m' pv 32 ocap FKK GR INZ ltac:(lia) ltac:(lia) CAo)|].
      split; [exact (zs_cell8M _ m m' pv 40 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSto)|].
      split.
      { destruct ZSm as (ma & Mok & Mc). exists ma.
        split; [exact (zs_cell8M _ m m' pv 48 ma FKK GR INZ ltac:(lia) ltac:(lia) Mc) | exact (msg_okM _ _ Mok)]. }
      split; [exact (zs_cell8M _ m m' pv 56 S FKK GR INZ ltac:(lia) ltac:(lia) ZSs)|].
      split; [exact (zs_cell8M _ m m' pv 64 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSa)|].
      split; [exact (zs_cell8M _ m m' pv 72 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSf)|].
      split; [exact (zs_cell8M _ m m' pv 80 0 FKK GR INZ ltac:(lia) ltac:(lia) ZSo)|].
      split; [exact (zs_cell8M _ m m' pv 96 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSad)|].
      exact (zs_cell4M _ m m' pv 88 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSdt).
    -  
      split; [exact (shz0_heapM L RNG st LB3 FK m' F S 7176 bs HM IbS SB1 SB2 ltac:(lia) ltac:(lia) S8 eq_refl)|].
      split.
      { destruct PVB as [(bz & Hbz & Z1 & Z2) | PVF].
        - exact (shz0_heapM L RNG st LB3 FK m' F pv 112 bz HM Hbz Z1 Z2 ltac:(lia) ltac:(lia) PVm eq_refl).
        -  
          exact (ZcFkKitA.shz0_keep_fkZ _ FK m m' pv 112 (fun b Hb => in_or_app _ _ _ (or_intror Hb)) FKK PVF ltac:(lia) ltac:(lia)
                   PV47 ZSH). }
      split; [intros _; exact (shz_heapM L RNG st LB3 FK m' F (inp - 4) (zlength inb + 4) bi HM Hbi I1 I2 ltac:(lia))|].
      split.
      { intros Ho. destruct (OPOS Ho) as ([(bo & Hbo & O1 & O2) | OF] & _ & OSH).
        - exact (shz_heapM L RNG st LB3 FK m' F outp ocap bo HM Hbo O1 O2 Ho).
        -  
          exact (ZcFkKitA.shz_keep_fkZ _ FK m m' outp ocap (fun b Hb => in_or_app _ _ _ (or_intror Hb)) FKK OF ltac:(lia) Ho OP47 OSH). }
      split.
      { intros Hw. destruct (WBK ltac:(lia)) as (bw & Hbw & W1 & W2).
        exact (shz_heapM L RNG st LB3 FK m' F W WN bw HM Hbw W1 W2 Hw). }
      assert (BLF : 0 <= IA_LENFIX /\ IA_LENFIX + 2048 <= AddrAUS.img_hi) by (unfold IA_LENFIX; lia).
      assert (BDF : 0 <= IA_DISTFIX /\ IA_DISTFIX + 128 <= AddrAUS.img_hi) by (unfold IA_DISTFIX; lia).
      assert (BOR : 0 <= IA_ORDER /\ IA_ORDER + 38 <= AddrAUS.img_hi) by (unfold IA_ORDER; lia).
      split; [exact (ShadowE1.shz0_agree s6a_segs _ m m' IA_LENFIX 2048 AGo
                       (TD IA_LENFIX 2048 (proj1 BLF) (proj2 BLF) ltac:(lia)) TLF)|].
      split; [exact (ShadowE1.shz0_agree s6a_segs _ m m' IA_DISTFIX 128 AGo
                       (TD IA_DISTFIX 128 (proj1 BDF) (proj2 BDF) ltac:(lia)) TDF)|].
      split; [exact (ShadowE1.shz_agree s6a_segs _ m m' IA_ORDER 38 (proj1 BOR) ltac:(lia) AGo
                       (TD IA_ORDER 38 (proj1 BOR) (proj2 BOR) ltac:(lia)) TOR)|].
       
      assert (K1 : shz0 s6a_segs m (fa_ofA SP - 16384) 12288).
      { unfold stk_shz0 in SZ0.
        apply (shz0_midM m (SP - (768 + 16384)) (768 + 16384)); [exact SZ0 | clear - SPm; Z.div_mod_to_equations; lia
            | lia | clear - Fa2; Z.div_mod_to_equations; lia | lia | lia | reflexivity | reflexivity | lia]. }
      assert (K2 : shz0 s6a_segs m' (fa_ofA SP - 16384) 12288).
      { apply (ShadowE1.shz0_agree s6a_segs _ m m' _ _ AGo); [| exact K1].
        intros x Hx.
        exact (stk_disjM SP lo (fa_ofA SP) (ABase.al_fake L) x AL ltac:(lia) SP47 ltac:(lia) Fa2 FKA AF2 Hx). }
      unfold StackA.stk_shz0, IA_CSTK. unfold stk_shz0, FrameA.SM_STK in SZM.
      replace 16384 with (8 * (1536 + 512)) by lia. replace 12288 with (8 * 1536) in K2 by lia.
      apply (proj2 (IbStk6a.shz0_split m' (fa_ofA SP - 8 * (1536 + 512)) 1536 512
                      ltac:(clear - Fa2; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) ltac:(lia))).
      replace (fa_ofA SP - 8 * (1536 + 512)) with (fa_ofA SP - 16384) by lia. split; [exact K2|].
      replace (fa_ofA SP - 16384 + 8 * 1536) with (fa_ofA SP - 4096) by lia. replace (8 * 512) with 4096 by lia.
      exact SZM.
    -  
      exact RT.
    -  
      exact MI.
    -  
      split; [intros Hw; exact (AWT _ _ (WAW Hw))|].
      split; [intros _; exact (AWT _ _ IAW)|].
      intros Ho. exact (AWT _ _ (proj1 (proj2 (OPOS Ho)))).
    -  
      apply MST; lia.
    -  
      unfold IA_NFR. destruct FRC as (k0 & k1 & k2 & jk & FRC).
      apply (IbE3aA.mapped_of_wr_atA m' F 64); [exact (IbE3aA.rw_cells_wrA m' F _ FRC) | right].
      destruct FOK as (_ & _ & FB & _). unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in FB. lia.
    -  
      exact (MWR pv 112 WRZ PVI).
    -  
      exact (MWR S 7176 WRS SI).
    -  
      pose proof (IbE3aA.rw_cells_wr_CBA m outp _ _ OUT) as X. rewrite Z2Nat.id in X by lia.
      exact (MWR outp ocap X OI).
    -  
      intros Hw. pose proof (WNZ Hw) as W0. destruct (WP W0) as (_ & _ & _ & WI & _).
      exact (MWR W WN (WRW W0) WI).
    -  
      unfold IA_CSTK. apply MST; lia.
  Qed.
End MemA.
