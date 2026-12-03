(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_copyCS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_icStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_icwStmt.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_icViewA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq InflateCarDef InflateCarrier Api14 InflateCarrier14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateTabSame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2wKitA.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation CPA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A).
Lemma seq_copy_factsA : forall s s', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateIeq.SEQ s s' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lencode s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lencode s
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_self_blk s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_self_blk s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head s
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.
Lemma seq_copyA : forall s s' b ow A A', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateIeq.SEQ s s' -> (ow = None <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk s = None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len A' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len A -> (forall i, 0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get A' i = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get A i) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len A = match ow with Some _ => 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s | None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) end ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateIeq.SEQ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_window_blk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_self_blk s b) ow) A)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_window_blk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_self_blk s' b) ow) A').
Proof.
  intros s s' b ow A A' (CE & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & WD & C19)
    HO HL HAG HA.
  unfold InflateIeq.SEQ, InflateIeq.SEQX.
  split.
  { unfold InflateIeq.icoreq in *.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_total is_head is_wbits is_wsize is_whave is_wnext
         is_window_blk is_hold is_bits is_lencode is_distcode is_next is_sane is_back is_self_blk is_reqwrap is_reqbits
         iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits].
    injection CE. intros. congruence. }
  split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|]. split; [exact C6|]. split; [exact C7|].
  split; [exact C8|]. split; [exact C9|]. split; [exact C10|]. split; [exact C11|]. split; [exact C12|].
  split; [exact HL|]. split; [exact C14|]. split; [exact C15|]. split; [exact C16|]. split; [exact HAG|].
  split; [| exact C19].
  unfold InflateIeq.WDW in *.
  cbn [is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits].
  destruct WD as (W1 & W2 & W3 & W4 & W5 & W6).
  split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|]. split; [exact W5|].
  destruct ow as [w|]; destruct (is_window_blk s) as [w0|].
  - destruct W6 as (_ & W6b). split; [exact HA| exact W6b].
  - exfalso. assert (E : @None N = None) by reflexivity. apply (proj2 HO) in E. discriminate.
  - exfalso. assert (E : @None N = None) by reflexivity. apply (proj1 HO) in E. discriminate.
  - destruct W6 as (W6a & W6b). split; [exact W6a| rewrite HA; exact W6b].
Qed.
Lemma icopy_keep_formA : forall st dd, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_icwStmt.icopy_keepA st dd -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateIeq.WDW st ->
  exists bS ow A, dd = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_window_blk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_self_blk st bS) ow) A
    /\ (ow = None <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk st = None)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len A = match ow with Some _ => 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits st | None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window st) end
    /\ (forall i, 0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave st -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get A i = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window st) i).
Proof.
  intros st dd (bS & ow & HO & [(EO & ED)|(wb & g & EO & ED)]) WD.
  - exists bS, ow, (is_window st). subst ow dd.
    split; [reflexivity|]. split; [exact HO|]. split; [reflexivity|]. intros i _. reflexivity.
  - exists bS, ow, (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits st))) 0 (is_window st) 0 (is_whave st)). subst ow dd.
    split; [reflexivity|]. split; [exact HO|].
    destruct WD as (WBI & _ & (WH0 & WH1) & _ & _ & WM).
    destruct (is_window_blk st) as [w0|] eqn:EW;
      [| exfalso; assert (E : @None N = None) by reflexivity; apply (proj2 HO) in E; discriminate].
    destruct WM as (WL & WS).
    assert (PW : 0 < 2 ^ is_wbits st) by (apply Z.pow_pos_nonneg; lia).
    assert (AL : arr_len (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits st))) 0 (is_window st) 0 (is_whave st))
                 = 2 ^ is_wbits st)
      by (rewrite arr_len_blit; unfold iarr_u8_of; rewrite arr_len_init; apply InflateCarrier.car_shl32; exact WBI).
    split; [exact AL|].
    intros i Hi. rewrite arr_get_blit.
    assert (K : (0 <=? i) && (i <? 0 + Z.max 0 (is_whave st)) && arr_inb (iarr_u8_of g 0 (shl32 1 (is_wbits st))) i = true).
    { unfold arr_inb, iarr_u8_of. rewrite arr_len_init, (InflateCarrier.car_shl32 _ WBI).
      apply andb_true_intro. split; [apply andb_true_intro; split; [apply Z.leb_le; lia| apply Z.ltb_lt; lia]|].
      apply andb_true_intro. split; [apply Z.leb_le; lia| apply Z.ltb_lt; destruct WS as [WS|WS]; lia]. }
    rewrite K. f_equal. lia.
Qed.
Lemma firstn1_skipnA : forall {T} (l : list T) (i : nat) (d : T), (i < length l)%nat ->
  firstn 1 (skipn i l) = [nth i l d].
Proof.
  induction l as [|x l IH]; intros i d H; [cbn in H; lia|].
  destruct i as [|i]; [reflexivity|]. cbn [skipn nth]. apply IH. cbn in H. lia.
Qed.
Lemma nth_firstn_ltA : forall (T : Type) (n i : nat) (l : list T) (d : T), (i < n)%nat ->
  nth i (firstn n l) d = nth i l d.
Proof.
  induction n as [|n IH]; intros i l d H; [lia|].
  destruct l as [|x l]; [destruct i; reflexivity|]. destruct i as [|i]; [reflexivity|]. cbn [firstn nth]. apply IH. lia.
Qed.
Lemma cb_cells1A : forall (m : word -> option byte) A n bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB n bs] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A 1 1 (Z.of_nat n) (fun i => bv_unsigned (nth (Z.to_nat i) bs (Z_to_bv 8 0))).
Proof.
  intros m A n bs [[[LEN _] B] _] i Hi. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. cbn [cell_wf] in LEN.
  unfold MemRel.cell.
  pose proof (Mem.bytes_at_rdn psegsAUS m A bs (Z.to_nat i) 1 B ltac:(lia)) as R.
  rewrite Z2Nat.id in R by lia. rewrite Z.mul_1_l.
  etransitivity; [exact R|]. f_equal.
  rewrite (firstn1_skipnA bs (Z.to_nat i) (Z_to_bv 8 0)) by lia.
  cbn [Z_to_le_bytes]. f_equal.
  apply bv_eq. rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.
Lemma cell1_detA : forall (m : word -> option byte) a v1 v2,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m a 1 v1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m a 1 v2 -> 0 <= v1 < 256 -> 0 <= v2 < 256 -> v1 = v2.
Proof.
  intros m a v1 v2 C1 C2 R1 R2. unfold MemRel.cell in C1, C2. rewrite C1 in C2.
  cbn [Z_to_le_bytes] in C2.
  assert (E : Z_to_bv 8 v1 = Z_to_bv 8 v2) by congruence.
  apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
  change (2 ^ Z.of_N 8) with 256 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.
Lemma apart_of_pointwiseA : forall a n b k, 0 < n -> 0 < k -> (forall x, a <= x < a + n -> ~ (b <= x < b + k)) ->
  a + n <= b \/ b + k <= a.
Proof.
  intros a n b k N K H. destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (b + k) a) as [L2|L2]; [right; exact L2|]. exfalso. apply (H (Z.max a b)); lia.
Qed.
Lemma shz0_of_ablock2A : forall (m : word -> option byte) (A n P len : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m A n -> 0 <= A -> A + n <= 2^60 -> A mod 8 = 0 ->
  A <= P -> P + len <= A + n -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P len.
Proof.
  intros m A n P len SB A0 AN AM PA PL P8 L8 L0.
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
Lemma cpa_in_codesA : forall S c, (match c with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CDyn ofs => 0 <= ofs < 1444 | _ => True end) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= S ->
  ((S + 1384 <=? CPA S c) && (CPA S c <=? S + 7156))
  = (match c with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CDyn _ => true | _ => false end).
Proof.
  intros S c OK SI. destruct c as [o| |]; cbn [ISLayout.codeptr_addr].
  - apply andb_true_iff; split; apply Z.leb_le; lia.
  - unfold ZiRepA.LENFIX_A. apply andb_false_iff; left; apply Z.leb_gt; lia.
  - unfold ZiRepA.DISTFIX_A. apply andb_false_iff; left; apply Z.leb_gt; lia.
Qed.
Section L2.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variable walk : A_icwStmt.copy_walkA AI RESV.
  Lemma blk_factsA : forall L RNG st LB (m : word -> option byte) p A0 n,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (p, A0, n)) LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk A0 (A0 + n) /\ A0 mod 16 = 0
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m A0 n.
  Proof.
    intros L RNG st LB m p A0 n HP IN.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A0 n HP IN)
      as (_ & (B & _ & _ & A16) & _ & _ & ASH & _).
    exact (conj B (conj A16 ASH)).
  Qed.
  Definition srep_infTA (m : word -> option byte) (Lm : N -> option ablk3) (HA : Z -> option Z) (pv : Z)
      (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
      (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) : Prop :=
    ZiRepA.srep_infA m Lm HA pv z st /\ InflateTabSame.TABS st.
  Lemma tabs_fieldsA : forall s s' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state,
    is_mode s' = is_mode s -> is_lencode s' = is_lencode s ->
    is_distcode s' = is_distcode s -> InflateTabSame.TABS s -> InflateTabSame.TABS s'.
  Proof.
    intros s s' EM EL ED T. unfold InflateTabSame.TABS, InflateTabSame.tab_same, InflateTabSame.tab_dyn in *.
    rewrite EM, EL, ED. exact T.
  Qed.
  Lemma tabs_keepA : forall st dd, A_icwStmt.icopy_keepA st dd -> InflateTabSame.TABS st -> InflateTabSame.TABS dd.
  Proof.
    intros st dd (bS & ow & HO & [(EO & ED)|(wb & g & EO & ED)]) T; subst ow dd;
      (apply (tabs_fieldsA st); [reflexivity| reflexivity| reflexivity| exact T]).
  Qed.
  Lemma cars_keepA : forall st dd, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_icwStmt.icopy_keepA st dd -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.CARS st -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.CARS dd.
  Proof.
    intros st dd (bS & ow & HO & [(EO & ED)|(wb & g & EO & ED)]) (C & CQ & CW); subst ow dd.
    - split; [| split; [exact CQ| exact CW]].
      assert (EW : is_window_blk st = None) by (apply HO; reflexivity).
      assert (E : iset_window_blk (iset_self_blk st bS) None = iset_self_blk st bS)
        by (unfold iset_window_blk, iset_self_blk; cbn; rewrite EW; reflexivity).
      rewrite E. exact (InflateCarrier.car_self_blk st bS C).
    - split; [| split; [exact CQ| exact CW]].
      destruct (is_window_blk st) as [w0|] eqn:EW;
        [| exfalso; assert (E : @None N = None) by reflexivity; apply (proj2 HO) in E; discriminate].
      exact (InflateCarrier14.car_copy_win14 st bS wb g w0 C EW).
  Qed.
  Theorem icopy_okA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_copyCS.copy_call_stmtA AI RESV srep_infTA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA
      (fun s s' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head s /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.CARS s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.CARS s'))
      (fun hk st => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.inflateCopy14_m hk st) 2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateCopy OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_icwStmt.ICOPY_STK_A
      [[OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_icStmt.A_IC_RA_ZF]].
  Proof.
    unfold A_copyCS.copy_call_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv pd z st pdj HP RV HCI LREL AEF SCH AN0 AN2 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM0 U2 U1
      UTRS SR PV0 PVB PDC PD8 PD0 SHD PDR PDI PDS PDB PDAP FSTK FSTKS FIMG FIMGS FPD FPDS FPV FPVS.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct SR as [SR TBF].
    pose proof SR as (st' & (SQ & RQ) & S & W & h & SAt).
    destruct (seq_copy_factsA st st' SQ) as (EMD & EWB & EWN & ELC & EDC & ESF & EHD & EWH).
    pose proof SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CWL & _ & _ & _ & CWA & WDI & _).
    pose proof SAt as (ZSR & _ & _ & _ & _ & _ & WN & RG & (GS & GW) & _ & APS & IV & (SHZ & SHS & SHW)).
    pose proof ZSR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV8 & PVH).
    pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WPr & _).
    pose proof RG as (RM1 & _ & _ & _ & _ & _ & _ & _ & RWB & _ & _ & _ & _ & _ & _ & _ & _ & RLC & RDC & _ & _ & _ & _ & _ & _
                      & RNX & _ & _ & _ & _ & _ & _ & RWIN & _).
    unfold HEAD, SYNC in RM1.
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SHS, SH47, SM, APS.
    destruct (A_icViewA.copy_openA m _ HA pv z st' S W h SAt)
      as (z0 & z1 & b1 & b2 & b2' & b3 & b4 & b5 & wb & ZSC & ISC & WCC).
    assert (WHB : W <> 0 -> 0 <= is_whave st' <= 2 ^ is_wbits st').
    { intros WNZ. rewrite EWH, EWB.
      unfold InflateIeq.WDW in WDI. destruct WDI as (WBI & _ & (WH0 & WH1) & _ & _ & WM).
      assert (0 < 2 ^ is_wbits st) by (apply Z.pow_pos_nonneg; lia).
      destruct (is_window_blk st) as [bw|] eqn:EBI.
      - destruct WM as (_ & [WS0|WS0]); lia.
      - exfalso. apply WNZ. apply WEQ. first [exact EWN | rewrite EWN; first [reflexivity | exact EBI]]. }
    cbn [ZRepA.hka_hdr ZRepA.HKA_FA] in GS, GW.
    destruct GS as ([[pS AS] nS] & LS & ES & ESZ). cbn [fst snd] in ES, ESZ.
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ESZ.
    pose proof (LibRepAP.bmapA_In _ _ _ _ LS) as HSB.
    assert (WBLK : W <> 0 -> exists pW AW nW, In (pW, AW, nW) LBL /\ W = AW + A_hookStmt.HOOK_HDR_A
                                            /\ W + 2 ^ is_wbits st' <= AW + nW).
    { intros WNZ. destruct (WPr WNZ) as (WB0 & WLEN & _).
      unfold ZRepA.ogrant_atA in GW. destruct (is_window_blk st') as [bw|] eqn:EBW; [| exfalso; exact (WNZ GW)].
      destruct GW as ([[pW AW] nW] & LW & EW & RW). cbn [fst snd] in EW, RW.
      exists pW, AW, nW. split; [exact (LibRepAP.bmapA_In _ _ _ _ LW)|]. rewrite WLEN in RW. split; [exact EW| exact RW]. }
    eapply ImplAKit.implMDA_mono.
    { apply (walk L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv pd S W z st z0 z1 pdj b1 b2 b2' b3 b4 b5 wb 0 (is_mode st')
               (is_wbits st') (is_whave st') (CPA S (is_lencode st')) (CPA S (is_distcode st'))
               (S + 1384 + 4 * is_next st')).
      - exact HP.
      - exact RV.
      - exact HCI.
      - exact LREL.
      - exact AEF.
      - exact SCH.
      - exact AN0.
      - exact AN2.
      - exact CFG.
      - exact IDS.
      - exact MI.
      - exact RT.
      - exact ST.
      - exact LOA.
      - exact LOH.
      - exact LOS.
      - exact SPT.
      - exact SP16.
      - exact SZ0.
      - exact TP.
      - exact RA2.
      - exact FRM0.
      - exact U2.
      - exact U1.
      - exact (Forall_inv UTRS).
      - exact ZSC.
      - exact PV0.
      - exact PV8.
      - exact SHZ.
      - exact PVM.
      - exact PVI.
      - left. destruct PVB as (bP & HbP & PB1 & PB2).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                      (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl HbP)))))) as (_ & _ & B).
        cbn [to_ablock OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]
          in B.
        unfold ab3_addr, ab3_size in PB1, PB2. clear - B PB2 LOA. lia.
      - lia.
      - exact PVB.
      - exact ISC.
      - exact SHS.
      - exists pS, AS, nS. split; [exact HSB|]. split; [exact ES|]. clear - ESZ. lia.
      - clear - RM1. lia.
      - clear - RLC SI SH47. destruct (is_lencode st'); cbn [ISLayout.codeptr_addr];
          unfold ZiRepA.LENFIX_A, ZiRepA.DISTFIX_A; lia.
      - clear - RDC SI SH47. destruct (is_distcode st'); cbn [ISLayout.codeptr_addr];
          unfold ZiRepA.LENFIX_A, ZiRepA.DISTFIX_A; lia.
      -
        rewrite (cpa_in_codesA S _ RLC SI), (cpa_in_codesA S _ RDC SI), ELC, EDC.
        exact (proj1 TBF).
      - clear - RNX. lia.
      - destruct (Z.eq_dec W 0) as [E|E]; [lia|].
        destruct (WPr E) as (WB0 & WLEN & W16 & WI & WH & _). assert (0 < 2 ^ is_wbits st') by (apply Z.pow_pos_nonneg; lia).
        clear - WI WH WLEN H. lia.
      - intros WNZ. destruct (WPr WNZ) as (WB0 & WLEN & _).
        split; [exact WB0|]. split; [exact (WCC WNZ)|]. split; [rewrite <- WLEN; exact (SHW WNZ)|].
        split; [destruct (proj2 APS WNZ) as (_ & X); rewrite WLEN in X; unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in X;
                clear - X; lia|].
        split; [exact (WHB WNZ)| exact (WBLK WNZ)].
      - exact PDC.
      - exact PD8.
      - exact PD0.
      - exact SHD.
      - exact PDR.
      - exact PDI.
      - exact PDS.
      - exact PDB.
      - exact (apart_of_pointwiseA pd 112 pv 112 ltac:(lia) ltac:(lia) (fun x Hx => proj1 (PDAP x Hx))).
      - exact FSTK.
      - exact FSTKS.
      - exact FIMG.
      - exact FIMGS.
      - exact FPD.
      - exact FPDS.
      - exact FPV.
      - exact FPVS.
      - unfold Inflate.inflateStateCheck, HEAD, SYNC. rewrite <- EMD.
        apply Bool.orb_false_iff. split; apply Z.ltb_ge; clear - RM1; lia.
      - symmetry. exact EWB.
      - symmetry. exact EWH.
      - rewrite <- EWN. exact WEQ. }
    intros [[os rcv] d'] s' RNG' ms' H.
    unfold A_copyCS.copy_postA in H |- *. cbv beta iota zeta in H |- *.
    destruct H as (FPLE & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                   & nb & NL & EMS & FRM' & ED & AN' & NBR & NBD & LNL & HP' & SO' & AEF' & MI' & RT' & ST' & SZ' & KEEP'
                   & RCV & HM).
    split; [exact FPLE|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', nb, NL.
    split; [exact EMS|]. split; [exact FRM'|]. split; [exact ED|]. split; [exact AN'|]. split; [exact NBR|].
    split; [exact NBD|]. split; [exact LNL|]. split; [exact HP'|]. split; [exact SO'|]. split; [exact AEF'|].
    split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|]. split; [exact SZ'|]. split; [exact KEEP'|].
    split; [exact RCV|].
    destruct os as [dd|]; [| exact HM].
    destruct HM as (RC & PERM & BYTES & KEEPS).
    split; [exact RC|]. split; [exact PERM|].
    pose proof (cars_keepA st dd KEEPS) as CK.
    pose proof (tabs_keepA st dd KEEPS TBF) as TK.
    destruct (icopy_keep_formA st dd KEEPS WDI) as (bS & ow & A & EDD & HO & ALEN & AAG). subst dd.
    destruct BYTES as (blkS & NS & W' & LNS & ENS & NSZ & APN & MW & WE & CSC & PDCC & WB').
    cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]
      in LNS, MW.
    destruct blkS as [[pS' AS'] nS']. unfold ab3_addr, ab3_size, A_hookStmt.HOOK_HDR_A in ENS, NSZ. cbn [fst snd] in ENS, NSZ.
    assert (INH : forall blk, In blk (NL ++ LBL) -> In (to_ablock blk) (map to_ablock (LB ++ NL ++ LBL) ++ FK))
      by (intros blk Hb; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hb).
    destruct (blk_factsA _ _ _ _ _ _ _ _ HP' (INH _ (LibRepAP.bmapA_In _ _ _ _ LNS))) as (ABS & A16S & ASHS).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABS.
    assert (MWX : forall bw, ow = Some bw -> exists pW' AW' nW',
                    LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL) bw = Some (pW', AW', nW')
                    /\ W' = AW' + 32 /\ W' + 2 ^ is_wbits st' <= AW' + nW'
                    /\ (pd + 112 <= W' \/ W' + 2 ^ is_wbits st' <= pd) /\ (NS + 7176 <= W' \/ W' + 2 ^ is_wbits st' <= NS)
                    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk AW' (AW' + nW') /\ AW' mod 16 = 0
                    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m' AW' nW').
    { intros bw E. subst ow. cbn iota in MW.
      destruct MW as ([[pW' AW'] nW'] & LW & EW' & WSZ & WA1 & WA2). exists pW', AW', nW'.
      unfold ab3_addr, ab3_size, A_hookStmt.HOOK_HDR_A in EW', WSZ. cbn [fst snd] in EW', WSZ.
      destruct (blk_factsA _ _ _ _ _ _ _ _ HP' (INH _ (LibRepAP.bmapA_In _ _ _ _ LW))) as (ABW & A16W & ASHW).
      exact (conj LW (conj EW' (conj WSZ (conj WA1 (conj WA2 (conj ABW (conj A16W ASHW))))))). }
    assert (WO : W' = 0 <-> ow = None).
    { destruct ow as [bw|]; [| split; [intros _; reflexivity| intros _; exact MW]].
      destruct (MWX bw eq_refl) as (pW' & AW' & nW' & _ & EW' & _ & _ & _ & ABW & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABW.
      split; [intros E; exfalso; clear - E EW' ABW; lia| intros E; discriminate E]. }
    assert (WLN : W' <> 0 -> arr_len (is_window st') = 2 ^ is_wbits st').
    { intros WNZ'. assert (WNZ : W <> 0) by (intros E; apply WNZ'; apply WE; exact E).
      destruct (WPr WNZ) as (_ & WLEN & _). exact WLEN. }
    assert (WSM : W' <> 0 -> exists pW' AW' nW', ow <> None /\
                    LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL) (match ow with Some bw => bw | None => 0%N end)
                      = Some (pW', AW', nW')
                    /\ W' = AW' + 32 /\ W' + 2 ^ is_wbits st' <= AW' + nW'
                    /\ (pd + 112 <= W' \/ W' + 2 ^ is_wbits st' <= pd) /\ (NS + 7176 <= W' \/ W' + 2 ^ is_wbits st' <= NS)
                    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk AW' (AW' + nW') /\ AW' mod 16 = 0
                    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m' AW' nW').
    { intros WNZ'. destruct ow as [bw|]; [| exfalso; apply WNZ'; apply WO; reflexivity].
      destruct (MWX bw eq_refl) as (pW' & AW' & nW' & X). exists pW', AW', nW'. split; [discriminate| exact X]. }
    assert (TW : exists A' : arr, arr_len A' = arr_len (is_window st')
               /\ (W' <> 0 -> MemRel.cells psegsAUS m' W' 1 1 (arr_len A') (arr_get A') /\ wr_at psegsAUS m' W' (arr_len A'))
               /\ (forall i, 0 <= i < arr_len A' -> 0 <= arr_get A' i < 256)
               /\ (forall i, 0 <= i < is_whave st -> arr_get A' i = arr_get A i)).
    { destruct (Z.eq_dec W' 0) as [WZ'|WNZ'].
      - exists (is_window st'). split; [reflexivity|]. split; [intros H; exfalso; exact (H WZ')|]. split; [exact RWIN|].
        intros i Hi. rewrite (CWA i Hi). symmetry. apply AAG. exact Hi.
      - assert (WNZ : W <> 0) by (intros E; apply WNZ'; apply WE; exact E).
        destruct (WPr WNZ) as (WB0 & WLEN & _).
        destruct (WB' WNZ') as (wb' & RWB' & FEQ).
        pose proof (WHB WNZ) as (WH0 & WH1).
        assert (PW : 0 < 2 ^ is_wbits st') by (apply Z.pow_pos_nonneg; lia).
        exists (arr_init (2 ^ is_wbits st') (fun i => bv_unsigned (nth (Z.to_nat i) wb' (Z_to_bv 8 0)))).
        split; [rewrite arr_len_init; symmetry; exact WLEN|].
        split.
        { intros _. rewrite arr_len_init. split.
          - intros i Hi. rewrite arr_get_init. cbv beta.
            assert (IB : 0 <= i < Z.of_nat (Z.to_nat (2 ^ is_wbits st'))) by (rewrite Z2Nat.id by lia; exact Hi).
            exact (cb_cells1A m' W' _ wb' RWB' i IB).
          - pose proof RWB' as [_ WRX]. cbn [cells_size csize Nat.add] in WRX.
            rewrite Nat.add_0_r, Z2Nat.id in WRX by lia. exact WRX. }
        split.
        { intros i Hi. rewrite arr_get_init. cbv beta.
          pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) wb' (Z_to_bv 8 0))) as RB. unfold bv_modulus in RB.
          change (2 ^ Z.of_N 8) with 256 in RB. exact RB. }
        intros i Hi. rewrite arr_get_init. cbv beta.
        assert (IW : 0 <= i < is_whave st') by (rewrite EWH; exact Hi).
        replace (nth (Z.to_nat i) wb' (Z_to_bv 8 0)) with (nth (Z.to_nat i) wb (Z_to_bv 8 0)).
        2:{ rewrite <- (nth_firstn_ltA _ (Z.to_nat (is_whave st')) (Z.to_nat i) wb) by first [(clear - IW; lia) | lia].
            rewrite <- (nth_firstn_ltA _ (Z.to_nat (is_whave st')) (Z.to_nat i) wb') by first [(clear - IW; lia) | lia].
            rewrite FEQ. reflexivity. }
        assert (IB : 0 <= i < Z.of_nat (Z.to_nat (2 ^ is_wbits st'))) by (rewrite Z2Nat.id by lia; lia).
        pose proof (cb_cells1A m W _ wb (WCC WNZ) i IB) as C1. cbv beta in C1.
        assert (IB2 : 0 <= i < arr_len (is_window st')) by (rewrite WLEN; lia).
        pose proof (WN WNZ i IB2) as C2.
        assert (EV : bv_unsigned (nth (Z.to_nat i) wb (Z_to_bv 8 0)) = arr_get (is_window st') i).
        { apply (cell1_detA m (W + 1 * i) _ _ C1 C2); [| apply RWIN; exact IB2].
          pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) wb (Z_to_bv 8 0))) as RB. unfold bv_modulus in RB.
          change (2 ^ Z.of_N 8) with 256 in RB. exact RB. }
        rewrite EV. rewrite (CWA i Hi). symmetry. apply AAG. exact Hi. }
    destruct TW as (A' & TLEN & TCELL & TBY & TAG).
    split.
    {
      unfold srep_infTA. split; [| exact TK].
      unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
      exists (iset_window (iset_window_blk (iset_self_blk st' bS) ow) A'). split.
      { split; [| exact RQ].
        apply seq_copyA; [exact SQ| exact HO| | exact TAG| exact ALEN].
        rewrite TLEN, ALEN. destruct ow as [bw|]; [| exact CWL].
        assert (WNZ' : W' <> 0) by (intros E; apply (proj1 WO) in E; discriminate).
        assert (WNZ : W <> 0) by (intros E; apply WNZ'; apply WE; exact E).
        destruct (WPr WNZ) as (_ & WLEN & _). rewrite WLEN, EWB. reflexivity. }
      exists NS, W', h.
      eapply (A_icViewA.copy_closeA m m' _ _ HA pv pd z st' S W h NS W' bS ow A' z0 z1 b1 b2 b2' b3 b4 b5 SAt ZSC ISC CSC PDCC
                TLEN TCELL TBY WE WO).
      - exists (pS', AS', nS'). split; [exact LNS|]. cbn [fst snd]. unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
        cbn [ZRepA.hka_hdr ZRepA.HKA_FA]. unfold A_hookStmt.HOOK_HDR_A. clear - ENS NSZ. split; lia.
      - unfold ZRepA.ogrant_atA. destruct ow as [bw|]; [| exact (proj2 WO eq_refl)].
        destruct (MWX bw eq_refl) as (pW' & AW' & nW' & LW & EW' & WSZ & _).
        assert (WNZ' : W' <> 0) by (intros E; apply WO in E; discriminate E).
        exists (pW', AW', nW'). split; [exact LW|]. cbn [fst snd]. rewrite (WLN WNZ'). unfold A_hookStmt.HOOK_HDR_A.
        clear - EW' WSZ. split; lia.
      - exact PD0.
      - exact PD8.
      - clear - PDR. unfold amem_rng, HIGHMEM_LO, SHB in PDR. lia.
      - exact PDI.
      - exact PDR.
      - rewrite ENS. clear - A16S. Z.div_mod_to_equations. lia.
      - clear - ABS ENS. lia.
      - clear - ABS ENS NSZ AH. lia.
      - unfold amem_rng, HIGHMEM_LO, SHB. clear - ABS ENS NSZ AH. lia.
      - intros WNZ'. destruct (WSM WNZ') as (pW' & AW' & nW' & _ & _ & EW' & WSZ & _ & _ & ABW & A16W & _).
        rewrite (WLN WNZ').
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABW.
        split; [rewrite EW'; clear - A16W; Z.div_mod_to_equations; lia|].
        split; [clear - ABW EW'; lia|]. split; [clear - ABW EW' WSZ AH; lia|].
        unfold amem_rng, HIGHMEM_LO, SHB. clear - ABW EW' WSZ AH. lia.
      - exact APN.
      - intros WNZ'. destruct (WSM WNZ') as (pW' & AW' & nW' & _ & _ & _ & _ & WA1 & WA2 & _).
        rewrite (WLN WNZ'). exact (conj WA1 WA2).
      - destruct PDB as (bD & HbD & DB1 & DB2). destruct bD as [[pD AD] nD]. unfold ab3_addr, ab3_size in DB1, DB2.
        cbn [fst snd] in DB1, DB2.
        destruct (blk_factsA _ _ _ _ _ _ _ _ HP'
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl HbD))))))
          as (ABD & A16D & ASHD).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABD.
        eapply (shz0_of_ablock2A m' AD nD pd 112 ASHD); clear - ABD A16D DB1 DB2 PD8 AH; Z.div_mod_to_equations; lia.
      - eapply (shz0_of_ablock2A m' AS' nS' NS 7176 ASHS); clear - ABS A16S ENS NSZ AH; Z.div_mod_to_equations; lia.
      - intros WNZ'. destruct (WSM WNZ') as (pW' & AW' & nW' & _ & _ & EW' & WSZ & _ & _ & ABW & A16W & ASHW).
        rewrite (WLN WNZ').
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABW.
        assert (0 < 2 ^ is_wbits st') by (apply Z.pow_pos_nonneg; lia).
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any psegsAUS m' AW' nW' W' (2 ^ is_wbits st') ASHW);
          clear - ABW A16W EW' WSZ AH H; Z.div_mod_to_equations; lia. }
    split; [cbn [is_head iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]; reflexivity|].
    exact CK.
  Qed.
End L2.
