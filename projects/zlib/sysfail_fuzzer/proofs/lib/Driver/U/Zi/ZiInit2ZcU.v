(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require SymUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool FMapPositive.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiInitCellU H_reset2U H_ir2RunU ZiReset2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiResetU ZiInitU ZiInit2WU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_zmisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU ZcHkStmtIU ZcHookUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZcHkStmtI2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts ZHooksSBrk LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma ir2_init_keep : forall {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (wb wr w : Z) (g : St),
  Inflate.inflateStateCheck s = false -> is_window_blk s = None -> H_reset2U.ir2_wb wb = (false, wr, w) ->
  (w = 0 \/ 8 <= w <= 15) ->
  Inflate.inflateReset2 ivar_16 hooks s z wb g
  = Prog.MRet (Inflate.inflateReset ivar_16 (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wr) wr) w) w) z, g).
Proof.
  intros St hooks s z wb wr w g C WB OK WOK. unfold Inflate.inflateReset2. rewrite C.
  unfold H_reset2U.ir2_wb in OK. revert OK.
  destruct (wb <? 0); intros OK; cbv beta iota zeta in OK |- *; ZiReset2U.ir2_split OK wr w; rewrite WB; reflexivity.
Qed.

Definition init_pre2 (g : Z -> Z) (b : Prog.blk) (wr w : Z) : inflate_state :=
  iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap
    (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) g b) None) (arr_make 0 0)) HEAD) wr) wr) w) w.
Definition init_st2 (g : Z -> Z) (b : Prog.blk) (wr w : Z) : inflate_state :=
  fst (fst (Inflate.inflateReset ivar_16 (init_pre2 g b wr w) zstrm0)).

Lemma reset_init2 : forall g b wr w, Inflate.inflateReset ivar_16 (init_pre2 g b wr w) (zs_set_msg MSG_NULL zstrm0)
  = (init_st2 g b wr w, mkZS 0 0 (if wr =? 0 then 0 else Z.land wr 1) 0 MSG_NULL, Z_OK).
Proof.
  intros g b wr w. unfold init_st2. rewrite (ZiInitU.reset_fst (init_pre2 g b wr w) zstrm0 (zs_set_msg MSG_NULL zstrm0)).
  unfold init_pre2, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn.
  destruct (wr =? 0); reflexivity.
Qed.

Lemma init_st2_wbits : forall g b wr w, is_wbits (init_st2 g b wr w) = w.
Proof. intros. reflexivity. Qed.
Lemma init_st2_wrap : forall g b wr w, is_wrap (init_st2 g b wr w) = wr.
Proof. intros. reflexivity. Qed.

Lemma seq_init2 : forall g g' b wr w, 0 <= wr <= 7 -> 0 <= w <= 15 -> InflateIeq.SEQ (init_st2 g b wr w) (init_st2 g' b wr w).
Proof.
  intros g g' b wr w WRR WR. unfold InflateIeq.SEQ, InflateIeq.SEQX.
  rewrite ?init_st2_wbits, ?init_st2_wrap.
  unfold init_st2, init_pre2, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn.
  repeat split; try reflexivity; try discriminate; try (intros; discriminate); try (intros; lia); try lia.
  all: match goal with |- context [is_wbits ?t] => change (is_wbits t) with w end; lia.
Qed.

Lemma init_st2_self : forall g b wr w, is_self_blk (init_st2 g b wr w) = b.
Proof. intros. unfold init_st2, init_pre2, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2_wblk : forall g b wr w, is_window_blk (init_st2 g b wr w) = None.
Proof. intros. unfold init_st2, init_pre2, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2_head : forall g b wr w, is_head (init_st2 g b wr w) = 0.
Proof. intros. unfold init_st2, init_pre2, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2_wsize : forall g b wr w, is_wsize (init_st2 g b wr w) = 0.
Proof. intros. unfold init_st2, init_pre2, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.

Definition ist2 (b : Prog.blk) (wr w : Z) : inflate_state :=
  mkIS HEAD 0 wr 0 (-1) 32768 0 0 0 w 0 0 0 (arr_make 0 0) None 0 0 0 0 0 (CDyn 0) (CDyn 0) 0 0 0 0 0 0 0
       (iarr_u16_of (fun _ : Z => 0) 152 320) (iarr_u16_of (fun _ : Z => 0) 792 288) (iarr_u32_of (fun _ : Z => 0) 1368 1444)
       1 (-1) 0 b wr w.
Lemma init_st2_eq : forall b wr w, init_st2 (fun _ : Z => 0) b wr w = ist2 b wr w.
Proof. intros b wr w. reflexivity. Qed.

 
Lemma ir2_wb31 : H_reset2U.ir2_wb 31 = (false, 6, 15).
Proof. reflexivity. Qed.

 
Lemma init_rep2 : forall (mb m' : mem) S pv b (iwr iw : Z),
  0 <= iwr < 2^31 -> 0 <= iw < 2^31 ->
  rw_cells psegsUS mb S [CB 7176 (ZiInitU.zb 7176)] ->
  (forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m' (wa x) = mb (wa x)) ->
  0 <= S -> S + 7176 <= 2^64 -> 0 <= pv < 2^64 ->
  rw_cells psegsUS m' S [C8 (Z_to_bv 64 pv)] -> rw_cells psegsUS m' (S + 8) [C8 (Z_to_bv 64 16180)] ->
  rw_cells psegsUS m' (S + 16) [C4 (Z_to_bv 64 iwr)] -> rw_cells psegsUS m' (S + 20) [C4 (Z_to_bv 64 iwr)] ->
  rw_cells psegsUS m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
  rw_cells psegsUS m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
  rw_cells psegsUS m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (S + 56) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegsUS m' (S + 64) [C4 (Z_to_bv 64 iw)] -> rw_cells psegsUS m' (S + 68) [C4 (Z_to_bv 64 iw)] ->
  rw_cells psegsUS m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (S + 80) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegsUS m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (S + 104) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegsUS m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegsUS m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegsUS m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegsUS m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
  IS6.is6_scalars m' S (ISLayout.ISP pv 0) (iset_head (init_st2 (fun _ : Z => 0) b iwr iw) 0)
  /\ IS6.is6_arrays m' S (init_st2 (fun _ : Z => 0) b iwr iw)
  /\ ZiRepU.isk_ranges (init_st2 (fun _ : Z => 0) b iwr iw).
Proof.
  intros mb m' S pv b iwr iw IWRR IWR B AG S0 SH PVR C0 C8 C16 C20 C24 C32 C48 C56 C64 C68 C72 C80 C96 C104 C120 C128 C160 C7160.
  assert (LBD : length (ZiInitU.zb 7176) = 7176%nat) by (unfold ZiInitU.zb; apply repeat_length).
  assert (B' : rw_cells psegsUS mb S [CB 7176 (ZiInitCellU.sl (ZiInitU.zb 7176) 0 7176)]).
  { unfold ZiInitCellU.sl. rewrite skipn_O, firstn_all2 by (rewrite LBD; apply Nat.le_refl). exact B. }
  assert (L0 : (0 + 7176 <= length (ZiInitU.zb 7176))%nat) by (rewrite LBD; apply Nat.le_refl).
  assert (SZ : S + Z.of_nat (0 + 7176) <= 2^64) by (change (Z.of_nat (0 + 7176)) with 7176; exact SH).
  assert (NB : forall (f w : nat), Z.of_nat f + Z.of_nat w <= 7176 -> (f + w <= 0 + 7176)%nat).
  { intros f w H. apply Nat2Z.inj_le. rewrite !Nat2Z.inj_add. change (Z.of_nat 0 + Z.of_nat 7176) with 7176. exact H. }
  assert (J4 : forall f, 0 <= f -> f + 4 <= 7176 -> (forall x, S + f <= x < S + f + 4 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegsUS m' (S + f) 4 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegsUS m' (S + f) 4 (init_u32 (ZiInitCellU.bor (ZiInitU.zb 7176)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZdLawsU.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellU.piece_u32 mb S _ 0 7176 (ZiInitU.zb 7176) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 4%nat Hf)| exact S0| exact SZ]. }
    rewrite ZiInitU.u32_zb in H. exact H. }
  assert (J8 : forall f, 0 <= f -> f + 8 <= 7176 -> (forall x, S + f <= x < S + f + 8 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegsUS m' (S + f) 8 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegsUS m' (S + f) 8 (init_u64 (ZiInitCellU.bor (ZiInitU.zb 7176)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZdLawsU.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellU.piece_u64 mb S _ 0 7176 (ZiInitU.zb 7176) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 8%nat Hf)| exact S0| exact SZ]. }
    rewrite ZiInitU.u64_zb in H. exact H. }
  assert (J2 : forall f, 0 <= f -> f + 2 <= 7176 -> (forall x, S + f <= x < S + f + 2 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegsUS m' (S + f) 2 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegsUS m' (S + f) 2 (init_u16 (ZiInitCellU.bor (ZiInitU.zb 7176)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZdLawsU.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellU.piece_u16 mb S _ 0 7176 (ZiInitU.zb 7176) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 2%nat Hf)| exact S0| exact SZ]. }
    rewrite ZiInitU.u16_zb in H. exact H. }
  apply ZiResetU.rw_cells_split8, rw_cells_cons2 in C8. destruct C8 as (C8a & C8b).
  apply ZiResetU.rw_cells_split8, rw_cells_cons2 in C24. destruct C24 as (C24a & C24b).
  apply ZiResetU.rw_cells_split8, rw_cells_cons2 in C72. destruct C72 as (C72a & C72b).
  apply ZiResetU.rw_cells_split8, rw_cells_cons2 in C7160. destruct C7160 as (C7160a & C7160b).
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C8b, C24b, C72b, C7160b.
  replace (S + 8 + 4) with (S + 12) in C8b by lia. replace (S + 24 + 4) with (S + 28) in C24b by lia.
  replace (S + 72 + 4) with (S + 76) in C72b by lia. replace (S + 7160 + 4) with (S + 7164) in C7160b by lia.
  rewrite init_st2_eq.
  split; [|split].
  - unfold ist2. cbn.
    split; [rewrite Z.add_0_r; ZiInitU.w8 C0|].
    split; [ZiInitU.w4 C8a HEAD|]. split; [ZiInitU.w4 C8b 0|]. split; [ZiInitU.w4 C16 iwr|]. split; [ZiInitU.w4 C24a 0|].
    split; [ZiInitU.w4 C24b (-1)|]. split; [ZiInitU.w4 C32 32768|].
    split; [ZiInitU.jz J8 AG|].
    split; [ZiInitU.w8 C48|]. split; [ZiInitU.w8 C56|]. split; [ZiInitU.w4 C68 iw|]. split; [ZiInitU.w4 C72a 0|].
    split; [ZiInitU.w4 C72b 0|]. split; [ZiInitU.w4 C80 0|]. split; [ZiInitU.jz J8 AG|]. split; [ZiInitU.w8 C96|].
    split; [ZiInitU.w4 C104 0|].
    split; [ZiInitU.jz J4 AG|]. split; [ZiInitU.jz J4 AG|]. split; [ZiInitU.jz J4 AG|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; ZiInitU.w8 C120|]. split; [rewrite Z.mul_0_r, Z.add_0_r; ZiInitU.w8 C128|].
    split; [ZiInitU.jz J4 AG|]. split; [ZiInitU.jz J4 AG|]. split; [ZiInitU.jz J4 AG|].
    split; [ZiInitU.jz J4 AG|]. split; [ZiInitU.jz J4 AG|]. split; [ZiInitU.jz J4 AG|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; ZiInitU.w8 C160|].
    split; [ZiInitU.w4 C7160a 1|]. split; [ZiInitU.w4 C7160b (-1)|].
    split; [ZiInitU.jz J4 AG|].
    split; [ZiInitU.w4 C20 iwr|]. split; [ZiInitU.w4 C64 iw| exact I].
  - split; [|split]; intros i Hi; unfold ist2; cbn [is_lens is_work is_codes];
      first [rewrite ZiInitU.arr16_zero| rewrite ZiInitU.arr32_zero].
    + replace (S + 168 + 2 * i) with (S + (168 + 2 * i)) by lia. ZiInitU.jz J2 AG.
    + replace (S + 808 + 2 * i) with (S + (808 + 2 * i)) by lia. ZiInitU.jz J2 AG.
    + replace (S + 1384 + 4 * i) with (S + (1384 + 4 * i)) by lia. ZiInitU.jz J4 AG.
  - unfold ZiRepU.isk_ranges, ist2.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
         is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
         is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window].
    unfold HEAD, SYNC.
    repeat match goal with |- _ /\ _ => split end; try
      first [ lia
            | intros i Hi; first [rewrite ZiInitU.arr16_zero| rewrite ZiInitU.arr32_zero]; lia
            | intros i Hi; cbn in Hi; lia
            | cbn; lia ].
Qed.

 
 
 
Lemma zc_bytes_eq_unsigned : forall (l1 l2 : list byte), map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in E; try discriminate E; [reflexivity|].
  injection E as E1 E2. f_equal; [apply bv_eq; exact E1| exact (IH _ E2)].
Qed.

Lemma zc_split : forall (m : mem) pv nin (j1 j2 : list byte),
  rw_cells psegsUS m pv [C8 nin; C4 (Z_to_bv 64 0); CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j2] ->
  rw_cells psegsUS m pv [C8 nin] /\ rw_cells psegsUS m (pv + 8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl j1 0 4)] /\ (exists v, rw_cells psegsUS m (pv + 16) [C8 v])
  /\ (exists v, rw_cells psegsUS m (pv + 24) [C8 v]) /\ (exists v, rw_cells psegsUS m (pv + 32) [C4 v])
  /\ rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl j1 24 4)] /\ (exists v, rw_cells psegsUS m (pv + 40) [C8 v])
  /\ (exists v, rw_cells psegsUS m (pv + 48) [C8 v]) /\ (exists v, rw_cells psegsUS m (pv + 56) [C8 v])
  /\ rw_cells psegsUS m (pv + 64) [C8 (Z_to_bv 64 0)] /\ rw_cells psegsUS m (pv + 72) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (pv + 80) [C8 (Z_to_bv 64 0)] /\ rw_cells psegsUS m (pv + 88) [CB 4 (ZiInitCellU.sl j2 0 4)]
  /\ rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl j2 4 4)] /\ (exists v, rw_cells psegsUS m (pv + 96) [C8 v])
  /\ (exists v, rw_cells psegsUS m (pv + 104) [C8 v]).
Proof.
  intros m pv nin j1 j2 H.
  rewrite !rw_cells_cons2 in H. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  destruct H as (H0 & H8 & HJ1 & HZA & HZF & HOP & HJ2).
  repeat match goal with
  | H : context [Z.of_nat ?n] |- _ => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in H
  end.
  repeat match goal with
  | H : rw_cells _ _ (?a + ?x + ?y) _ |- _ =>
      is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y) in replace (a + x + y) with (a + v) in H by lia
  end.
  assert (L1 : length j1 = 52%nat) by (destruct HJ1 as [[[W _] _] _]; exact W).
  assert (L2 : length j2 = 24%nat) by (destruct HJ2 as [[[W _] _] _]; exact W).
  rewrite <- L1 in HJ1. rewrite <- L2 in HJ2.
  Local Ltac pc H L b o n NM :=
    let P := fresh "P" in
    pose proof (ZiInitU.piece_cb _ _ b o n H ltac:(rewrite L; apply Nat.leb_le; vm_compute; reflexivity)) as P;
    let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P;
    rewrite <- Z.add_assoc in P; let s := eval vm_compute in (12 + z) in try change (12 + z) with s in P;
    let s2 := eval vm_compute in (88 + z) in try change (88 + z) with s2 in P; rename P into NM.
  pc HJ1 L1 j1 0%nat 4%nat C12. pc HJ1 L1 j1 4%nat 8%nat C16. pc HJ1 L1 j1 12%nat 8%nat C24.
  pc HJ1 L1 j1 20%nat 4%nat C32. pc HJ1 L1 j1 24%nat 4%nat C36. pc HJ1 L1 j1 28%nat 8%nat C40.
  pc HJ1 L1 j1 36%nat 8%nat C48. pc HJ1 L1 j1 44%nat 8%nat C56.
  pc HJ2 L2 j2 0%nat 4%nat C88. pc HJ2 L2 j2 4%nat 4%nat C92. pc HJ2 L2 j2 8%nat 8%nat C96. pc HJ2 L2 j2 16%nat 8%nat C104.
  split; [exact H0|]. split; [exact H8|]. split; [exact C12|].
  split; [exact (ZiInitU.cells8_c8 _ _ _ C16 eq_refl)|]. split; [exact (ZiInitU.cells8_c8 _ _ _ C24 eq_refl)|].
  split; [exact (ZiInitU.cells4_c4 _ _ _ C32 eq_refl)|]. split; [exact C36|].
  split; [exact (ZiInitU.cells8_c8 _ _ _ C40 eq_refl)|]. split; [exact (ZiInitU.cells8_c8 _ _ _ C48 eq_refl)|].
  split; [exact (ZiInitU.cells8_c8 _ _ _ C56 eq_refl)|].
  split; [exact HZA|]. split; [exact HZF|]. split; [exact HOP|].
  split; [exact C88|]. split; [exact C92|].
  split; [exact (ZiInitU.cells8_c8 _ _ _ C96 eq_refl)| exact (ZiInitU.cells8_c8 _ _ _ C104 eq_refl)].
Qed.

 
 
 
Lemma initE_t_blocks : forall (D : DS) l n, d_t (sd_alloc_n (sd_blocks D l) n) = d_t D.
Proof. intros D l n. destruct D; reflexivity. Qed.

Lemma initE_sd_t_same : forall (D : DS), sd_t D (DslZlibS.zt_set_errno (d_t D) (DslZlibS.zt_errno (d_t D))) = D.
Proof. intros D. rewrite ZHooksSFacts.zt_set_errno_same. destruct D; reflexivity. Qed.

Lemma initE_d_nodeny : forall (d : DS) (l : list (N * (bptr * Z))) (n : Z),
  sd_alloc_n (sd_blocks d l) n
  = sd_alloc_n (sd_blocks (sd_t d (DslZlibS.zt_set_errno (d_t d) (DslZlibS.zt_errno (d_t (sd_alloc_n (sd_blocks d l) n))))) l)
               (d_alloc_n (sd_alloc_n (sd_blocks d l) n)).
Proof. intros d l n. rewrite initE_t_blocks, initE_sd_t_same. destruct d; reflexivity. Qed.

Lemma initE_alloc_t : forall (D : DS) x, d_alloc_n (sd_t D x) = d_alloc_n D.
Proof. intros D x. destruct D; reflexivity. Qed.

Lemma initE_d_deny : forall (d : DS) (n : Z),
  sd_t (sd_alloc_n d n) (DslZlibS.zt_set_errno (d_t (sd_alloc_n d n)) DslZlibS.ENOMEM)
  = sd_alloc_n (sd_blocks (sd_t d (DslZlibS.zt_set_errno (d_t d)
                                     (DslZlibS.zt_errno (d_t (sd_t (sd_alloc_n d n)
                                                                (DslZlibS.zt_set_errno (d_t (sd_alloc_n d n)) DslZlibS.ENOMEM))))))
                          ([] ++ d_blocks d))
               (d_alloc_n (sd_t (sd_alloc_n d n) (DslZlibS.zt_set_errno (d_t (sd_alloc_n d n)) DslZlibS.ENOMEM))).
Proof. intros d n. destruct d; reflexivity. Qed.

Ltac blit := lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv_concl_iota
  end.

 
Lemma c8_as_cb8 : forall (m : mem) A (v : word), rw_cells psegsUS m A [C8 v] -> rw_cells psegsUS m A [CB 8 (le8 v)].
Proof. intros m A v H. eapply rw_cells_recast; [exact H| cbn; tauto| |reflexivity]. cbn [cells_bytes cbytes]. reflexivity. Qed.

 
Lemma evt_sp_wrap : forall (Q : machine_state -> Prop)
    (x1 sp x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (pc : word) (fc : bv 32) (m : mem),
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                         x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F pc fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 sp x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                         x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F pc fc None m (seg_rom psegsUS)).
Proof. intros until m. rewrite MState.Z_to_bv_bv_unsigned. exact (fun H => H). Qed.

 
Definition zcu_rng (P : Prop) : Prop := P.

 
 
 
Section InitZc.
  Context {rc : runConstT}.

  Ltac zplc PLC := let pb := fresh "pb" in let PBin := fresh "PBin" in let PB0 := fresh "PB0" in
    let PB1 := fresh "PB1" in let F0 := fresh "F0" in let F1 := fresh "F1" in
    destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)];
    [ right; right; exists pb; cbn [fst snd]; simpl_sizes; split; [first [exact PBin| right; exact PBin]| first [clear - PB0 PB1; lia| lia]]
    | left; cbn [fst snd]; simpl_sizes; first [clear - F0 F1; lia| lia] ].
  Ltac zs_over_zc C RP PLC := eapply rpres_rw_cells; [exact RP| exact C| zplc PLC
                                                    | simpl_sizes; intros a Ha HX; unfold ZcHookU.zc_X, PAEF_BLOCK in HX;
                                                      first [match goal with E : zcu_rng _ |- _ => clear - Ha HX E; unfold zcu_rng in E; lia end| lia]].
   
  Ltac zto1 C MU WM := eapply rw_cells_transport; [exact C| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes;
                        first [match goal with E : zcu_rng _ |- _ => clear - E; unfold zcu_rng in E; lia end| lia]].
  Ltac zmv H m1 MU WM := match type of H with rw_cells ?sg _ ?A ?cs =>
      let C := fresh "C" in assert (C : rw_cells sg m1 A cs) by zto1 H MU WM; clear H; rename C into H end.
   
  Ltac zm2 K MU WM RP PLC :=
    match type of K with rw_cells _ _ ?A ?cs =>
      let C := fresh "C" in assert (C : rw_cells psegsUS _ A cs) by zto1 K MU WM;
      eapply rpres_rw_cells; [exact RP| exact C| zplc PLC| simpl_sizes; intros a Ha HX; unfold ZcHookU.zc_X, PAEF_BLOCK in HX;
                              first [match goal with E : zcu_rng _ |- _ => clear - Ha HX E; unfold zcu_rng in E; lia end| lia]]
    end.
   
  Ltac tr5z C MU WM ARB := eapply rw_cells_transport; [exact C| exact MU| exact WM|
                        cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
  Ltac tr7z C MU WM ARB := eapply rw_cells_transport; [exact C| exact MU| exact WM|
                        unfold H_reset2U.ir_body_W; cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
   
  Ltac z35 H NM m4 m5 MU4 WM4 MU5 WM5 ARB := match type of H with rw_cells ?sg _ ?A ?cs =>
      let C := fresh "C" in assert (C : rw_cells sg m4 A cs) by tr5z H MU4 WM4 ARB;
      assert (NM : rw_cells sg m5 A cs) by tr5z C MU5 WM5 ARB; clear C end.
   
  Ltac zs_m6z K m1 m3 MU WM RP3 PLC MU36 WM36 ARB :=
    match type of K with rw_cells _ _ ?A ?cs =>
      let C := fresh "C" in let C' := fresh "C" in
      assert (C : rw_cells psegsUS m1 A cs) by zto1 K MU WM;
      assert (C' : rw_cells psegsUS m3 A cs) by zs_over_zc C RP3 PLC;
      tr5z C' MU36 WM36 ARB
    end.
   
  Ltac zc8z ZBl LZ S o NM :=
    let P := fresh "P" in
    pose proof (ZiInitU.cells8_val _ _ _ (ZiInitU.piece_cb _ S (ZiInitU.zb 7176) o 8 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
    change (bytes_le_to_Z (cells_bytes [CB 8 (ZiInitCellU.sl (ZiInitU.zb 7176) o 8)])) with 0 in P;
    let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P; rename P into NM.
  Ltac zc4z ZBl LZ S o NM :=
    let P := fresh "P" in
    pose proof (ZiInitU.cells4_val _ _ _ (ZiInitU.piece_cb _ S (ZiInitU.zb 7176) o 4 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
    change (bytes_le_to_Z (cells_bytes [CB 4 (ZiInitCellU.sl (ZiInitU.zb 7176) o 4)])) with 0 in P;
    let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P; rename P into NM.
  Ltac zmv5 H m5 MU5 WM5 ARB := match type of H with rw_cells ?sg _ ?A ?cs =>
      let C := fresh "C" in assert (C : rw_cells sg m5 A cs) by tr5z H MU5 WM5 ARB; clear H; rename C into H end.
  Hypothesis ZAD : ZcHookUE.zc_zalloc_denied_e.
  Hypothesis ZAG : ZcHookUE.zc_zalloc_granted_e.
  Hypothesis KM : forall n, BrkKeep.brk_keeps (raw_malloc n).
  Hypothesis KF : forall p, BrkKeep.brk_keeps (raw_free p).

  Definition initE2_post0 (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab pv : Z)
      : option inflate_state * ZRet * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
      exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (nb : list (N * (bptr * Z))) (NL : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3' a4' a5' a6' a7'
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                 FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
        /\ frm0 fc'
        /\ d' = sd_alloc_n (sd_blocks (sd_t d (DslZlibS.zt_set_errno (d_t d) (DslZlibS.zt_errno (d_t d'))))
                                    (nb ++ d_blocks d)) (d_alloc_n d')
        /\ (DslZlibS.zt_errno (d_t d') = DslZlibS.zt_errno (d_t d) \/ DslZlibS.zt_errno (d_t d') = DslZlibS.ENOMEM)
        /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDU.ZI_TICKS
        /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
        /\ LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
        /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
        /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp)
        /\ rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))] /\ rauxv_ok m' ab
        /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIU.ziicX pv) m m'
        /\ wr_at psegsUS m' pv ZiStmtDU.ZSTRM_SIZE'
        /\ -2^31 <= zr_rc zr < 2^31
        /\ match os with
           | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist)
                         /\ ZiRepU.srep_inf_h ZRepU.HK_ZC m' (LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv
                              (zr_strm zr) ist
                         /\ is_head ist = 0
                         /\ DslZlibS.zt_errno (d_t d') = DslZlibS.zt_errno (d_t d)
           | None => zr_rc zr = Z_MEM_ERROR /\ nb = [] /\ NL = []
                     /\ DslZlibS.zt_errno (d_t d') = DslZlibS.ENOMEM
           end.

  Lemma initE_ret_tt_then {B : Type} (f : DS -> DS) (b : B) (d : DS) (s : PState)
      (Q : B * DS -> PState -> machine_state -> Prop) (ms : machine_state) :
    evt psegsUS (Q (b, f d) s) ms -> implM psegsUS ((modify f;;; (ret tt;;; ret b)) d) s Q ms.
  Proof.
    intros H. apply ZcLift.implMD_modify_l. cbv beta. apply implM_ret_then. cbv beta.
    apply ZcLift.implMD_modify_r with (f := fun d0 : DS => d0) (g := fun _ : unit => ret b).
    apply implM_modify_ret'. exact H.
  Qed.

  

  Definition init2_zcU_core (gb : bool) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word)
           (fc : bv 32) (lo ab pv : Z) (errv : word) (junk1 junk2 : list byte),
      RHEAP st (LB ++ LBL) m -> LibBlkMap.lbl_rel (d_blocks d) LBL -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsUS m RERRNO [C4 errv] ->
      errv = Z_to_bv 64 (DslZlibS.zt_errno (d_t d)) ->
      Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
      rauxv_ok m ab -> mem_inv psegsUS m -> ArmStmtSU.prelro_cells0 m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDU.ZI_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegsUS m pv [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 52 junk1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                           C8 (Z_to_bv 64 0); CB 24 junk2] ->
      pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZiStmtDU.ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZiStmtDU.ZSTRM_SIZE' <= ab)) ->
      pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = gb ->
      implM psegsUS (ZHooksS.zliftZC raw_malloc raw_free req_zc G0
                     (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) ZcHkStmtI2U.GZ_WBITS) d) st
        (initE2_post0 d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZcHkStmtI2U.GZ_WBITS)
                 (Z_to_bv 64 ZiStmtDU.U_ZLIB_VERSION_STR') (Z_to_bv 64 ZiStmtDU.ZSTRM_SIZE') a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZiStmtDU.U_INFLATEINIT2_) fc None m (seg_rom psegsUS)).

   
  Lemma init2_zcU_den : init2_zcU_core true.
  Proof using ZAD.
    unfold init2_zcU_core. intros until junk2.
    intros HP LBL0 AEF ERR EV CB0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB GB1.
    destruct (ex_intro (fun x => x = Z_to_bv 64 0) (Z_to_bv 64 0) eq_refl) as (nin & Enin).
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ZiStmtDU.ZI_STACK_U in LOSP. unfold ZiStmtDU.ZI_TICKS in AN1.
    unfold ZiStmtDU.ZSTRM_SIZE', ZiStmtDU.U_ZLIB_VERSION_STR', ZiStmtDU.U_INFLATEINIT2_, ZcHkStmtI2U.GZ_WBITS in *.
    rename PVBLK into PLC.
    assert (PVB : (pv + 112 <= ATOP /\ (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv))
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrUS.img_hi <= pv /\ ATOP <= pv)).
    { destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)]; [left| right; lia].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP PBin) as (QB0 & QB1 & QB2 & QB3 & QB4). lia. }
    pose proof (conj PVB (conj ATL (conj LOSP (conj AL (conj AH (conj PV0 (conj PV8 (conj PVAB (conj SPAB AB))))))))) as ARBE0.
    match type of ARBE0 with ?T => assert (ARBE : zcu_rng T) by exact ARBE0 end. clear ARBE0.
    destruct (zc_split m pv nin junk1 junk2 ltac:(rewrite Enin; exact ZSF))
      as (Z0 & Z8 & Z12 & (v16 & Z16) & (v24 & Z24) & (v32 & Z32) & Z36 & (v40 & Z40) & (v48 & Z48) & (v56 & Z56)
          & ZZA & ZZF & ZOP & Z88 & Z92 & (v96 & Z96) & (v104 & Z104)).
    assert (LJ2 : length junk2 = 24%nat) by (destruct ZSF as [[W _] _]; cbn in W; lia).
    clear ZSF.
     
    assert (WLO : lo + 48 <= bv_unsigned sp) by lia.
    assert (WSPH : bv_unsigned sp <= 2^47) by lia.
    assert (WPV : 0 < pv /\ pv mod 8 = 0 /\ pv + 112 <= 2^47) by lia.
    assert (WPVA : pv + 112 <= lo \/ bv_unsigned sp <= pv) by lia.
    assert (PRE0 : ZiInit2WU.i2u_pre (bv_unsigned sp) lo pv m (le8 v48)).
    { unfold ZiInit2WU.i2u_pre. split; [exact ST|]. split; [exact MI|]. split; [exact (c8_as_cb8 _ _ _ Z48)|].
      apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact ZZA|]. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
      apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [replace (pv + 64 + 8) with (pv + 72) by lia; exact ZZF|].
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (pv + 64 + 8 + 8) with (pv + 80) by lia. exact ZOP. }
    unfold ZHooksS.zliftZC. apply implM_getD'. unfold Inflate.inflateInit2_m.
    apply implM_prefix'.
    apply evt_sp_wrap.
    eapply (ZiInit2WU.i2u_enter FR fc (bv_unsigned sp) lo pv WLO WSPH WPV WPVA); [exact PRE0|].
    intros m1 j0 MID0.
    clear Z48 ZZA ZZF ZOP PRE0.
    destruct MID0 as (MU & WM & MI1 & ST1 & FR0 & Z48 & ZH1).
    rewrite !rw_cells_cons2 in ZH1. cbn [csize] in ZH1.
    repeat match type of ZH1 with context [Z.of_nat ?n] =>
      let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in ZH1 end.
    destruct ZH1 as (ZZA & ZZF & ZOP).
    replace (pv + 64 + 8 + 8) with (pv + 80) in ZOP by lia. replace (pv + 64 + 8) with (pv + 72) in ZZF by lia.
     
    assert (ZKh : hide (rw_cells psegsUS m pv [C8 nin] /\ rw_cells psegsUS m (pv + 8) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)] /\ rw_cells psegsUS m (pv + 16) [C8 v16]
               /\ rw_cells psegsUS m (pv + 24) [C8 v24] /\ rw_cells psegsUS m (pv + 32) [C4 v32]
               /\ rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)] /\ rw_cells psegsUS m (pv + 40) [C8 v40]
               /\ rw_cells psegsUS m (pv + 56) [C8 v56] /\ rw_cells psegsUS m (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)]
               /\ rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)] /\ rw_cells psegsUS m (pv + 96) [C8 v96]
               /\ rw_cells psegsUS m (pv + 104) [C8 v104]))
      by exact (conj Z0 (conj Z8 (conj Z12 (conj Z16 (conj Z24 (conj Z32 (conj Z36 (conj Z40 (conj Z56 (conj Z88
                  (conj Z92 (conj Z96 Z104)))))))))))).
    clear Z0 Z8 Z12 Z16 Z24 Z32 Z36 Z40 Z56 Z88 Z92 Z96 Z104.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48) by (rewrite unsigned_lit by lia; lia).
    unfold ZiInit2WU.i2u_frame in FR0.
     
    assert (ERR0 : rw_cells psegsUS m1 RERRNO [C4 errv]) by (unfold RERRNO; zto1 ERR MU WM).
    zmv AR m1 MU WM. zmv NC m1 MU WM. zmv EL m1 MU WM.
    assert (EXT1 : rw_cells psegsUS m1 AddrUS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]).
    { eapply rw_cells_transport; [exact EXT| exact MU| exact WM|]. cbn [disjoint_from].
      match goal with |- context [Z.of_nat (cells_size ?cs)] =>
        let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.
      repeat split; lia. }
    clear EXT.
    assert (WOKS : Forall (rclient_write_ok (LB ++ LBL))
                     [(bv_unsigned sp - 48, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)]).
    { constructor; [left; cbn [fst]; lia| constructor; [| constructor; [| constructor]]]; zplc PLC. }
    assert (HP0 : RHEAP st (LB ++ LBL) m1)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| exact WOKS]).
    assert (AUX0 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]]. }
    assert (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 ZiInit2WU.U_I2_RA_ZA) (Z_to_bv 64 (bv_unsigned sp + -48))
                     tp fc lo ab).
    { unfold hook_preR. rewrite USP.
      split; [exact HP0|].
      split; [unfold aef_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT1]|].
      split; [exact ERR0|]. split; [exact AUX0|]. split; [exact MI1|].
      split; [replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia; exact ST1|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_U; lia|]. split; [lia|]. split; [exact AB|].
      split; [lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    clear RL.
    unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
    rewrite GB1.
    cbn [Prog.mbind fst snd].
    eapply evt_cut.
    { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
        [exact HPR1| lia| lia| lia| exact GB1]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                          & E1 & FRM' & HP' & AEF' & MI' & ST' & ERR' & AUX' & RP').
    subst ms1. rewrite USP in RP', ST'.
    replace (ret_pc (Z_to_bv 64 ZiInit2WU.U_I2_RA_ZA)) with (Z_to_bv 64 ZiInit2WU.U_I2_RA_ZA)
      by (symmetry; apply ret_pc_even; [unfold ZiInit2WU.U_I2_RA_ZA; lia| reflexivity]).
    match type of FR0 with rw_cells _ _ ?A ?cs =>
      assert (FR1 : rw_cells psegsUS m2 A cs)
        by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold ZcHookU.zc_X, PAEF_BLOCK in HX; lia])
    end.
    eapply (ZiInit2WU.i2u_zalloc_null FR' fc' (bv_unsigned sp) lo WLO WSPH _ m2 j0 ra s0 s1 s2 s3).
    { replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) by lia. exact ST'. }
    { exact MI'. }
    { unfold ZiInit2WU.i2u_frame. exact FR1. }
    intros STf. cbv beta.
    rewrite MState.Z_to_bv_bv_unsigned.
    cbn [rev app zg_log replayD zg_tick].
    apply implM_ret_then.
    cbn [ZHooksS.has_deny].
    apply ZcLift.implMD_modify_l. cbv beta. apply implM_modify_ret'. apply evt_done.
    unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
    assert (WZ2 : wr_at psegsUS m2 pv 112).
    { assert (Y0 : rw_cells psegsUS m2 pv [C8 nin]) by zm2 K0 MU WM RP' PLC.
      assert (Y8 : rw_cells psegsUS m2 (pv + 8) [C4 (Z_to_bv 64 0)]) by zm2 K8 MU WM RP' PLC.
      assert (Y12 : rw_cells psegsUS m2 (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)]) by zm2 K12 MU WM RP' PLC.
      assert (Y16 : rw_cells psegsUS m2 (pv + 16) [C8 v16]) by zm2 K16 MU WM RP' PLC.
      assert (Y24 : rw_cells psegsUS m2 (pv + 24) [C8 v24]) by zm2 K24 MU WM RP' PLC.
      assert (Y32 : rw_cells psegsUS m2 (pv + 32) [C4 v32]) by zm2 K32 MU WM RP' PLC.
      assert (Y36 : rw_cells psegsUS m2 (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)]) by zm2 K36 MU WM RP' PLC.
      assert (Y40 : rw_cells psegsUS m2 (pv + 40) [C8 v40]) by zm2 K40 MU WM RP' PLC.
      assert (Y48 : rw_cells psegsUS m2 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_zc Z48 RP' PLC.
      assert (Y56 : rw_cells psegsUS m2 (pv + 56) [C8 v56]) by zm2 K56 MU WM RP' PLC.
      assert (Y64 : rw_cells psegsUS m2 (pv + 64) [C8 (Z_to_bv 64 AddrUS.f_zcalloc)]) by zs_over_zc ZZA RP' PLC.
      assert (Y72 : rw_cells psegsUS m2 (pv + 72) [C8 (Z_to_bv 64 AddrUS.f_zcfree)]) by zs_over_zc ZZF RP' PLC.
      assert (Y80 : rw_cells psegsUS m2 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_zc ZOP RP' PLC.
      assert (Y88 : rw_cells psegsUS m2 (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)]) by zm2 K88 MU WM RP' PLC.
      assert (Y92 : rw_cells psegsUS m2 (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)]) by zm2 K92 MU WM RP' PLC.
      assert (Y96 : rw_cells psegsUS m2 (pv + 96) [C8 v96]) by zm2 K96 MU WM RP' PLC.
      assert (Y104 : rw_cells psegsUS m2 (pv + 104) [C8 v104]) by zm2 K104 MU WM RP' PLC.
      apply ZiRepU.wr_at_strm_parts;
        [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 Y16)| exact (proj2 Y24)| exact (proj2 Y32)
        | exact (proj2 Y36)| exact (proj2 Y40)| exact (proj2 Y48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
        | exact (proj2 Y80)| exact (proj2 Y88)| exact (proj2 Y92)| exact (proj2 Y96)| exact (proj2 Y104)]. }
    unfold initE2_post0.
    do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
    split; [reflexivity|]. split; [exact FRM'|].
    split; [apply initE_d_deny|].
    split; [right; reflexivity|].
    split; [rewrite initE_alloc_t, d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZiStmtDU.ZI_TICKS; lia|].
    split; [intros b []|]. split; [constructor|].
    split; [exact I|].
    split; [cbn [app]; exact HP'|].
    split; [reflexivity|].
    split; [unfold dd_tick in AEF'; exact AEF'|].
    split; [exact MI'|]. split; [exact STf|]. split; [exact ERR'|]. split; [exact AUX'|].
    split.
    { eapply rpres_trans.
      - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
        constructor; [right; cbn [fst snd]; split; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIU.ziicX, ZiStmtDU.ZSTRM_SIZE'; left; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIU.ziicX, ZiStmtDU.ZSTRM_SIZE'; left; lia|].
        constructor.
      - eapply rpres_weaken; [exact RP'| lia| auto| intros a Ha; right; exact Ha]. }
    split; [exact WZ2|].
    cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm]. split; [unfold Z_MEM_ERROR; lia|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    first [reflexivity | (destruct d; reflexivity)
          | (destruct d; cbn; repeat match goal with |- context [DslZlibS.zt_set_errno ?t _] => destruct t end; reflexivity)].
  Qed.

   
  Lemma init2_zcU_grpost :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (s0 : word)
      (s1 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (errv : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (EV : errv = Z_to_bv 64 (zt_errno (d_t d)))
      (CB0 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (nin : word)
      (Enin : nin = z64)
      (PVB : (pv + 112 <= ATOP /\ (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv)) \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrUS.img_hi <= pv /\ ATOP <= pv))
      (v24 : word)
      (v32 : word)
      (v96 : word)
      (v104 : word)
      (LJ2 : length junk2 = 24%nat)
      (WLO : lo + 48 <= bv_unsigned sp)
      (WSPH : bv_unsigned sp <= 2 ^ 47)
      (WPV : 0 < pv /\ pv mod 8 = 0 /\ pv + 112 <= 2 ^ 47)
      (WPVA : pv + 112 <= lo \/ bv_unsigned sp <= pv)
      (m1 : mem)
      (MU : munch [(bv_unsigned sp - 48, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegsUS m m1)
      (K0 : rw_cells psegsUS m pv [C8 nin])
      (K8 : rw_cells psegsUS m (pv + 8) [C4 z64])
      (K12 : rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)])
      (K24 : rw_cells psegsUS m (pv + 24) [C8 v24])
      (K32 : rw_cells psegsUS m (pv + 32) [C4 v32])
      (K36 : rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)])
      (K92 : rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)])
      (K104 : rw_cells psegsUS m (pv + 104) [C8 v104])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48)
      (ist1 : inflate_state)
      (Eist1 : ist1 = init_st2 (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) 6 15)
      (q1 : bptr)
      (pst3 : PState)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (S : Z)
      (CB3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, S, req_zc 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) ZcHookU.zc_X m1 m3)
      (EQ : req_zc 1 7176 = 7176)
      (RA1 : 0 < S)
      (RA2 : S mod 16 = 0)
      (RA3 : 0 <= 7176)
      (RA4 : S + 7176 <= ATOP)
      (RA5 : S + 7176 <= AddrUS.img_lo \/ AddrUS.img_hi <= S)
      (ERR3h : hide (rw_cells psegsUS m3 RERRNO [C4 errv]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (ZZA3 : rw_cells psegsUS m3 (pv + 64) [C8 (Z_to_bv 64 AddrUS.f_zcalloc)])
      (ZZF3 : rw_cells psegsUS m3 (pv + 72) [C8 (Z_to_bv 64 AddrUS.f_zcfree)])
      (OP3 : rw_cells psegsUS m3 (pv + 80) [C8 z64])
      (SSv : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2 ^ 47)
      (SAv : S + 7176 <= lo)
      (SPVv : S + 7176 <= pv \/ pv + 112 <= S)
      (m4 : mem)
      (m5 : mem)
      (t0'' : word)
      (t1'' : word)
      (t2'' : word)
      (a6'' : word)
      (a7'' : word)
      (t3'' : word)
      (t4'' : word)
      (t5'' : word)
      (t6'' : word)
      (MU4 : munch [(S, S + 7176)] m3 m4)
      (WM4 : wmono psegsUS m3 m4)
      (MU5 : munch [(pv + 56, pv + 64); (S, S + 12)] m4 m5)
      (WM5 : wmono psegsUS m4 m5)
      (C56 : rw_cells psegsUS m5 (pv + 56) [C8 (Z_to_bv 64 S)])
      (LZ : length (ZiInitU.zb 7176) = 7176%nat)
      (ZBh : hide (rw_cells psegsUS m4 S [CB 7176 (ZiInitU.zb 7176)]))
      (C0 : rw_cells psegsUS m5 S [C8 (Z_to_bv 64 pv)])
      (m6 : mem)
      (z11 : word)
      (z12 : word)
      (z13 : word)
      (z14 : word)
      (z15 : word)
      (MU6 : munch ((bv_unsigned sp + -48 - 48, bv_unsigned sp + -48) :: (S + 16, S + 24) :: (S + 64, S + 72) :: H_reset2U.ir_body_W pv S) m5 m6)
      (WM6 : wmono psegsUS m5 m6)
      (MI6 : mem_inv psegsUS m6)
      (N20 : rw_cells psegsUS m6 (S + 20) [C4 (Z_to_bv 64 6)])
      (N64 : rw_cells psegsUS m6 (S + 64) [C4 (Z_to_bv 64 15)])
      (N68 : rw_cells psegsUS m6 (S + 68) [C4 (Z_to_bv 64 15)])
      (NEW : H_ir2RunU.ir_new pv S m6 6 v96)
      (STf : stk psegsUS m6 lo (bv_unsigned sp)),
    initE2_post0 d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := Z.land 6 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK, sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_zc 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_zc 1 SIZEOF_inflate_state)] |})) pst3 (MS (mkR ra sp gp tp t0'' t1'' t2'' s0 s1 z64 z11 z12 z13 z14 z15 a6'' a7'' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'') FR' (ret_pc ra) fc' None m6 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv errv junk1 junk2 HP EV CB0 ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 CFG PV8 PV0 PLC PVAB GB1 nin Enin PVB v24 v32 v96 v104 LJ2 WLO WSPH WPV WPVA m1 MU WM K0 K8 K12 K24 K32 K36 K92 K104 USP ist1 Eist1 q1 pst3 FR' fc' m3 S CB3 FRM3 HP3 SO3 AEF3 AUX3 RP3 EQ RA1 RA2 RA3 RA4 RA5 ERR3h PVS ZZA3 ZZF3 OP3 SSv SAv SPVv m4 m5 t0'' t1'' t2'' a6'' a7'' t3'' t4'' t5'' t6'' MU4 WM4 MU5 WM5 C56 LZ ZBh C0 m6 z11 z12 z13 z14 z15 MU6 WM6 MI6 N20 N64 N68 NEW STf.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (conj PVB (conj ATL (conj LOSP (conj AL (conj AH (conj PV0 (conj PV8 (conj PVAB (conj SPAB AB))))))))) as ARBE0.
    match type of ARBE0 with ?T => assert (ARBE : zcu_rng T) by exact ARBE0 end. clear ARBE0.
    pose proof (conj PVS (conj PVB (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0)))))))) as ARB0.
    match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
       
      unfold hide in ZBh, ERR3h. unfold RERRNO in ERR3h.
      set (L1 := (q1, S, req_zc 1 7176) : block).
      destruct NEW as (N8 & N16 & N24 & N32 & N48 & N56 & N72 & N80 & N96 & N104 & N120 & N128 & N160 & N7160
                       & P16 & P40 & P48 & P88 & P96).
      assert (MU36 : munch [(bv_unsigned sp - 96, bv_unsigned sp - 48); (pv + 16, pv + 24); (pv + 40, pv + 64);
                            (pv + 88, pv + 92); (pv + 96, pv + 104); (S, S + 7176)] m3 m6).
      { eapply munch_trans; [eapply H_ir2RunU.munch_sub; [| exact MU4]; intros x H; cbn [outside] in H |- *; lia|].
        eapply munch_trans; [eapply H_ir2RunU.munch_sub; [| exact MU5]; intros x H; cbn [outside] in H |- *; lia|].
        eapply H_ir2RunU.munch_sub; [| exact MU6]. intros x H. unfold H_reset2U.ir_body_W. cbn [outside] in H |- *. lia. }
      assert (WM36 : wmono psegsUS m3 m6) by (eapply wmono_trans; [exact WM4| eapply wmono_trans; [exact WM5| exact WM6]]).
      assert (WK36 : Forall (rclient_write_ok (L1 :: LB ++ LBL))
                       [(bv_unsigned sp - 96, bv_unsigned sp - 48); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                        (pv + 96, pv + 104); (S, S + 7176)]).
      { constructor; [left; cbn [fst]; clear - ATL LOSP; lia|].
        do 4 (constructor; [zplc PLC|]).
        constructor; [right; right; exists L1; split; [left; reflexivity| unfold L1; rewrite EQ; cbn [blk_addr blk_size fst snd]; lia]|].
        constructor. }
      assert (HP6 : RHEAP pst3 (L1 :: LB ++ LBL) m6)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU36| exact WM36| exact WK36]).
      assert (AUX6 : rauxv_ok m6 ab).
      { eapply rauxv_ok_frame; [exact AUX3| exact MU36| exact WM36|]. unfold RAUXV_CELL.
        repeat (constructor; [cbn [fst snd]; clear - PVAB PVB RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
      assert (ERR6 : rw_cells psegsUS m6 RERRNO [C4 errv]) by (unfold RERRNO; tr5z ERR3h MU36 WM36 ARB).
      assert (AEF6 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m6 (dd_tick d)).
      { destruct AEF3 as (E1 & E2 & E3 & (rst & RL3 & E5)). unfold PAEF_BLOCK, PAEF_EXT in E1, E2, E3, E5 |- *.
        split; [tr5z E1 MU36 WM36 ARB|]. split; [tr5z E2 MU36 WM36 ARB|]. split; [tr5z E3 MU36 WM36 ARB|].
        exists rst. split; [exact RL3|].
        eapply rw_cells_transport; [exact E5| exact MU36| exact WM36|].
        cbn [disjoint_from].
        match goal with |- context [Z.of_nat (cells_size ?cs)] =>
          let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.
        clear - ARB. unfold hide in ARB. repeat split; lia. }
      assert (CLI : forall a, rclient_addr (LB ++ LBL) (bv_unsigned sp) a -> ~ ZcHkStmtIU.ziicX pv a ->
                      ~ (pv + 12 <= a < pv + 112) /\ ~ (S <= a < S + 7176) /\ ~ (bv_unsigned sp - 96 <= a < bv_unsigned sp)).
      { intros a HC HX. split; [intros H; apply HX; left; exact H|]. split.
        - pose proof (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 S (req_zc 1 7176) (bv_unsigned sp) a HP3 HC ltac:(clear - ATL LOSP; lia)) as NF.
          rewrite EQ in NF. clear - NF. lia.
        - destruct HC as [H|[(H & _)|(b & Hb & Hr)]]; [clear - H; lia| clear - H AL ATL LOSP; lia|].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
          clear - Hr R4 ATL LOSP. lia. }
      assert (RP6 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIU.ziicX pv) m3 m6).
      { eapply rpres_of_munch'; [exact MU36| exact WM36|]. intros a Ha HC HX. destruct (CLI a HC HX) as (NA1 & NA2 & NA3).
        cbn [outside]. clear - NA1 NA2 NA3. repeat split; try exact I; lia. }
      assert (OPQ6 : rw_cells psegsUS m6 (pv + 80) [C8 (Z_to_bv 64 0)]) by tr5z OP3 MU36 WM36 ARB.
      assert (Y0 : rw_cells psegsUS m6 pv [C8 nin]) by zs_m6z K0 m1 m3 MU WM RP3 PLC MU36 WM36 ARB.
      assert (Y8 : rw_cells psegsUS m6 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_m6z K8 m1 m3 MU WM RP3 PLC MU36 WM36 ARB.
      assert (Y24 : rw_cells psegsUS m6 (pv + 24) [C8 v24]) by zs_m6z K24 m1 m3 MU WM RP3 PLC MU36 WM36 ARB.
      assert (Y32 : rw_cells psegsUS m6 (pv + 32) [C4 v32]) by zs_m6z K32 m1 m3 MU WM RP3 PLC MU36 WM36 ARB.
      assert (Y104 : rw_cells psegsUS m6 (pv + 104) [C8 v104]) by zs_m6z K104 m1 m3 MU WM RP3 PLC MU36 WM36 ARB.
      assert (Y56 : rw_cells psegsUS m6 (pv + 56) [C8 (Z_to_bv 64 S)]) by tr7z C56 MU6 WM6 ARB.
      assert (Y64 : rw_cells psegsUS m6 (pv + 64) [C8 (Z_to_bv 64 AddrUS.f_zcalloc)]) by tr5z ZZA3 MU36 WM36 ARB.
      assert (Y72 : rw_cells psegsUS m6 (pv + 72) [C8 (Z_to_bv 64 AddrUS.f_zcfree)]) by tr5z ZZF3 MU36 WM36 ARB.
      assert (WZ6 : wr_at psegsUS m6 pv 112).
      { assert (Y12 : rw_cells psegsUS m6 (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)]) by zs_m6z K12 m1 m3 MU WM RP3 PLC MU36 WM36 ARB.
        assert (Y36 : rw_cells psegsUS m6 (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)]) by zs_m6z K36 m1 m3 MU WM RP3 PLC MU36 WM36 ARB.
        assert (Y92 : rw_cells psegsUS m6 (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)]) by zs_m6z K92 m1 m3 MU WM RP3 PLC MU36 WM36 ARB.
        apply ZiRepU.wr_at_strm_parts;
          [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 P16)| exact (proj2 Y24)| exact (proj2 Y32)
          | exact (proj2 Y36)| exact (proj2 P40)| exact (proj2 P48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
          | exact (proj2 OPQ6)| exact (proj2 P88)| exact (proj2 Y92)| exact (proj2 P96)| exact (proj2 Y104)]. }
      assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                           \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m6 (wa x) = m4 (wa x)).
      { intros x Hx. assert (X0 : 0 <= x < 2^64) by (clear - Hx RA1 RA4 AH; lia).
        transitivity (m5 (wa x)).
        - apply MU6. rewrite wa_unsigned by (clear - X0; lia). unfold H_reset2U.ir_body_W. cbn [outside].
          clear - Hx PVS RA4 ATL LOSP. repeat split; try exact I; lia.
        - apply MU5. rewrite wa_unsigned by (clear - X0; lia). cbn [outside].
          clear - Hx PVS. repeat split; try exact I; lia. }
      assert (C0' : rw_cells psegsUS m6 S [C8 (Z_to_bv 64 pv)]) by tr7z C0 MU6 WM6 ARB.
      destruct (init_rep2 m4 m6 S pv (Z.to_N (d_alloc_n d)) 6 15 ltac:(lia) ltac:(lia) ZBh AG
                  ltac:(clear - RA1; lia) ltac:(clear - RA4 AH; lia) ltac:(clear - PV0 PVB AH; lia)
                  C0' N8 N16 N20 N24 N32 N48 N56 N64 N68 N72 N80 N96 N104 N120 N128 N160 N7160) as (IS1 & IS2 & IS3).
      assert (WA4 : wr_at psegsUS m4 S 7176).
      { eapply rw_cells_wr_at; [exact ZBh|]. change (Z.of_nat (cells_size [CB 7176 (ZiInitU.zb 7176)])) with 7176. lia. }
      unfold initE2_post0.
      do 16 eexists. exists m6, [(Z.to_N (d_alloc_n d), (q1, req_zc 1 SIZEOF_inflate_state))], [L1].
      split; [reflexivity|]. split; [exact FRM3|].
      split; [apply initE_d_nodeny|].
      split; [left; reflexivity|].
      split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by (clear - AN0 AN1; lia); unfold ZiStmtDU.ZI_TICKS; clear - AN0 AN1; lia|].
      split.
      { intros b0 Hb. cbn [map fst In] in Hb. destruct Hb as [<-|[]]. rewrite d_alloc_n_sd. cbn [zg_tick].
        rewrite m32_small by (clear - AN0 AN1; lia). rewrite Z2N.id by (clear - AN0; lia). clear - AN0 AN1. lia. }
      split; [cbn [map fst]; constructor; [intros []| constructor]|].
      split; [unfold L1; cbn; repeat split|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP_perm; [exact HP6| cbn [app]; apply Permutation.Permutation_middle]|].
      split; [exact SO3|].
      split; [unfold dd_tick in AEF6; exact AEF6|].
      split; [exact MI6|]. split; [exact STf|]. split; [rewrite EV in ERR6; exact ERR6|]. split; [exact AUX6|].
      split.
      { eapply rpres_trans; [eapply rpres_trans|].
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| clear - AL ATL; lia].
          constructor; [right; cbn [fst snd]; clear - LOSP; split; lia|].
          constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIU.ziicX, ZiStmtDU.ZSTRM_SIZE'; left; clear - Ha; lia|].
          constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIU.ziicX, ZiStmtDU.ZSTRM_SIZE'; left; clear - Ha; lia|].
          constructor.
        - eapply rpres_weaken; [exact RP3| clear - LOSP; lia| auto| intros a Ha; right; exact Ha].
        - exact RP6. }
      split; [exact WZ6|].
      cbn [zr_rc zr_strm zret0].
      split; [unfold Z_OK; clear - AN0; lia|]. split; [reflexivity|].
      rewrite Eist1.
      split; [unfold inf_blks; rewrite init_st2_self, init_st2_wblk; cbn [map fst oblk]; apply Permutation.Permutation_refl|].
      split; [| split; [apply init_st2_head | first [rewrite initE_t_blocks; reflexivity | destruct d; reflexivity]]].
      unfold ZiRepU.srep_inf_h, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x_hz.
      cbn [ZRepU.hk_za ZRepU.hk_zf ZRepU.hk_hdr ZRepU.HK_ZC].
      exists (init_st2 (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) 6 15). split; [split; [apply seq_init2; lia| reflexivity]|].
      exists S, 0, 0. unfold ZiRepU.srep_inf_at_hz.
      split.
      { unfold ZRepU.zsrep_hz. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
        split; [exact Y56|]. split; [exact Y64|]. split; [exact Y72|]. split; [exact OPQ6|].
        split; [exact P16|]. split; [exact P40|]. split; [exact P88|]. split; [exact P96|].
        split; [exists 0; split; [reflexivity| exact P48]|].
        split; [exists nin, (Z_to_bv 64 0), v24, v32, v104;
                split; [rewrite Z.add_0_r; exact Y0| split; [exact Y8| split; [exact Y24| split; [exact Y32| exact Y104]]]]|].
        clear - PV0 PV8 PVB AH.
        repeat match goal with |- context [if ?c then ?a else ?b] =>
          let v := eval vm_compute in (if c then a else b) in change (if c then a else b) with v end.
        repeat match goal with |- context [Z.land ?x ?y] =>
          let v := eval vm_compute in (Z.land x y) in change (Z.land x y) with v end.
        repeat match goal with |- _ /\ _ => split end; lia. }
      split; [rewrite init_st2_head; exact eq_refl|].
      split; [exact IS1|]. split; [exact IS2|].
      split; [intros H; exfalso; apply H; reflexivity|].
      split; [exact IS3|].
      split.
      { unfold ZiRepU.isk_blocks_hz. rewrite init_st2_self, init_st2_wblk. split; [| exact eq_refl].
        unfold ZRepU.grant_at_hz. exists L1. split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|].
        unfold L1, ZiRepU.IS_SIZE, ISLayout.isl_SIZE. rewrite EQ. cbn [blk_addr blk_size fst snd]. clear - RA1. lia. }
      split.
      { unfold ZiRepU.isk_wr. split; [| split; [intros H; exfalso; apply H; reflexivity| exact WZ6]].
        unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE.
        eapply wr_at_transport; [eapply wr_at_transport; [exact WA4| exact WM5]| exact WM6]. }
      split; [unfold ZiRepU.isk_apart, ZiRepU.IS_SIZE, ISLayout.isl_SIZE; split; [exact PVS| intros H; exfalso; apply H; reflexivity]|].
      unfold ZiRepU.isk_inv, ZiRepU.IS_SIZE, ISLayout.isl_SIZE. rewrite init_st2_wblk, init_st2_wsize.
      split; [clear - RA2; lia|].
      split; [clear - RA1 RA5; lia|].
      split; [clear - RA4 AH; lia|].
      split; [split; intros _; reflexivity|].
      split; [intros H; exfalso; apply H; reflexivity|].
      split; [left; reflexivity|].
      split; intros H; exfalso; apply H; reflexivity.
  Qed.

  

  Lemma init2_zcU_gr : init2_zcU_core false.
  Proof using ZAG.
    unfold init2_zcU_core. intros until junk2.
    intros HP LBL0 AEF ERR EV CB0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB GB1.
    destruct (ex_intro (fun x => x = Z_to_bv 64 0) (Z_to_bv 64 0) eq_refl) as (nin & Enin).
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ZiStmtDU.ZI_STACK_U in LOSP. unfold ZiStmtDU.ZI_TICKS in AN1.
    unfold ZiStmtDU.ZSTRM_SIZE', ZiStmtDU.U_ZLIB_VERSION_STR', ZiStmtDU.U_INFLATEINIT2_, ZcHkStmtI2U.GZ_WBITS in *.
    rename PVBLK into PLC.
    assert (PVB : (pv + 112 <= ATOP /\ (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv))
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrUS.img_hi <= pv /\ ATOP <= pv)).
    { destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)]; [left| right; lia].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP PBin) as (QB0 & QB1 & QB2 & QB3 & QB4). lia. }
    pose proof (conj PVB (conj ATL (conj LOSP (conj AL (conj AH (conj PV0 (conj PV8 (conj PVAB (conj SPAB AB))))))))) as ARBE0.
    match type of ARBE0 with ?T => assert (ARBE : zcu_rng T) by exact ARBE0 end. clear ARBE0.
    destruct (zc_split m pv nin junk1 junk2 ltac:(rewrite Enin; exact ZSF))
      as (Z0 & Z8 & Z12 & (v16 & Z16) & (v24 & Z24) & (v32 & Z32) & Z36 & (v40 & Z40) & (v48 & Z48) & (v56 & Z56)
          & ZZA & ZZF & ZOP & Z88 & Z92 & (v96 & Z96) & (v104 & Z104)).
    assert (LJ2 : length junk2 = 24%nat) by (destruct ZSF as [[W _] _]; cbn in W; lia).
    clear ZSF.
     
    assert (WLO : lo + 48 <= bv_unsigned sp) by lia.
    assert (WSPH : bv_unsigned sp <= 2^47) by lia.
    assert (WPV : 0 < pv /\ pv mod 8 = 0 /\ pv + 112 <= 2^47) by lia.
    assert (WPVA : pv + 112 <= lo \/ bv_unsigned sp <= pv) by lia.
    assert (PRE0 : ZiInit2WU.i2u_pre (bv_unsigned sp) lo pv m (le8 v48)).
    { unfold ZiInit2WU.i2u_pre. split; [exact ST|]. split; [exact MI|]. split; [exact (c8_as_cb8 _ _ _ Z48)|].
      apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact ZZA|]. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
      apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [replace (pv + 64 + 8) with (pv + 72) by lia; exact ZZF|].
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (pv + 64 + 8 + 8) with (pv + 80) by lia. exact ZOP. }
    unfold ZHooksS.zliftZC. apply implM_getD'. unfold Inflate.inflateInit2_m.
    apply implM_prefix'.
    apply evt_sp_wrap.
    eapply (ZiInit2WU.i2u_enter FR fc (bv_unsigned sp) lo pv WLO WSPH WPV WPVA); [exact PRE0|].
    intros m1 j0 MID0.
    clear Z48 ZZA ZZF ZOP PRE0.
    destruct MID0 as (MU & WM & MI1 & ST1 & FR0 & Z48 & ZH1).
    rewrite !rw_cells_cons2 in ZH1. cbn [csize] in ZH1.
    repeat match type of ZH1 with context [Z.of_nat ?n] =>
      let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in ZH1 end.
    destruct ZH1 as (ZZA & ZZF & ZOP).
    replace (pv + 64 + 8 + 8) with (pv + 80) in ZOP by lia. replace (pv + 64 + 8) with (pv + 72) in ZZF by lia.
     
    assert (ZKh : hide (rw_cells psegsUS m pv [C8 nin] /\ rw_cells psegsUS m (pv + 8) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)] /\ rw_cells psegsUS m (pv + 16) [C8 v16]
               /\ rw_cells psegsUS m (pv + 24) [C8 v24] /\ rw_cells psegsUS m (pv + 32) [C4 v32]
               /\ rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)] /\ rw_cells psegsUS m (pv + 40) [C8 v40]
               /\ rw_cells psegsUS m (pv + 56) [C8 v56] /\ rw_cells psegsUS m (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)]
               /\ rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)] /\ rw_cells psegsUS m (pv + 96) [C8 v96]
               /\ rw_cells psegsUS m (pv + 104) [C8 v104]))
      by exact (conj Z0 (conj Z8 (conj Z12 (conj Z16 (conj Z24 (conj Z32 (conj Z36 (conj Z40 (conj Z56 (conj Z88
                  (conj Z92 (conj Z96 Z104)))))))))))).
    clear Z0 Z8 Z12 Z16 Z24 Z32 Z36 Z40 Z56 Z88 Z92 Z96 Z104.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48) by (rewrite unsigned_lit by lia; lia).
    unfold ZiInit2WU.i2u_frame in FR0.
     
    assert (ERR0 : rw_cells psegsUS m1 RERRNO [C4 errv]) by (unfold RERRNO; zto1 ERR MU WM).
    zmv AR m1 MU WM. zmv NC m1 MU WM. zmv EL m1 MU WM.
    assert (EXT1 : rw_cells psegsUS m1 AddrUS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]).
    { eapply rw_cells_transport; [exact EXT| exact MU| exact WM|]. cbn [disjoint_from].
      match goal with |- context [Z.of_nat (cells_size ?cs)] =>
        let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.
      repeat split; lia. }
    clear EXT.
    assert (WOKS : Forall (rclient_write_ok (LB ++ LBL))
                     [(bv_unsigned sp - 48, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)]).
    { constructor; [left; cbn [fst]; lia| constructor; [| constructor; [| constructor]]]; zplc PLC. }
    assert (HP0 : RHEAP st (LB ++ LBL) m1)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| exact WOKS]).
    assert (AUX0 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]]. }
    assert (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 ZiInit2WU.U_I2_RA_ZA) (Z_to_bv 64 (bv_unsigned sp + -48))
                     tp fc lo ab).
    { unfold hook_preR. rewrite USP.
      split; [exact HP0|].
      split; [unfold aef_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT1]|].
      split; [exact ERR0|]. split; [exact AUX0|]. split; [exact MI1|].
      split; [replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia; exact ST1|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_U; lia|]. split; [lia|]. split; [exact AB|].
      split; [lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    clear RL.
    unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
    rewrite GB1.
    cbn [Prog.mbind fst snd].
    rewrite (ir2_init_keep _ _ _ 31 6 15) by first [reflexivity | lia].
    cbn [Prog.mbind fst snd].
    match goal with |- context [Inflate.inflateReset ivar_16 ?s0 ?z0] =>
      change (Inflate.inflateReset ivar_16 s0 z0)
        with (Inflate.inflateReset ivar_16 (init_pre2 (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) 6 15) (zs_set_msg MSG_NULL zstrm0))
    end.
    rewrite reset_init2.
    remember (init_st2 (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) 6 15) as ist1 eqn:Eist1.
    cbn [negb Z.eqb Z_OK ZIface.sret].
    apply evt_done. cbn [rev app zg_log replayD].
    apply implMD_bind_cps. apply implMD_bind_cps.
    eapply implMD_liftP.
    { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
        [exact HPR1| exact CB0| lia| lia| lia| exact GB1]. }
    cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
    eapply evt_cut; [exact HR|]. cbv beta.
    intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & S
                & E4 & CB3 & FRM3 & HP3 & SO3 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
    subst ms4. rewrite USP in RP3, ST3.
    replace (ret_pc (Z_to_bv 64 ZiInit2WU.U_I2_RA_ZA)) with (Z_to_bv 64 ZiInit2WU.U_I2_RA_ZA)
      by (symmetry; apply ret_pc_even; [unfold ZiInit2WU.U_I2_RA_ZA; lia| reflexivity]).
    assert (EQ : req_zc 1 7176 = 7176) by reflexivity.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, S, req_zc 1 7176) HP3 (or_introl eq_refl)) as RG1.
    unfold rblock_range in RG1. rewrite EQ in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
    change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
    assert (ERR3h : hide (rw_cells psegsUS m3 RERRNO [C4 errv])) by exact ERR3. clear ERR3.
    assert (PVS : pv + 112 <= S \/ S + 7176 <= pv).
    { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
      apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 S _ (bv_unsigned sp) a HP3); [| lia| rewrite EQ; lia].
      zplc PLC. }
    pose proof (conj PVS (conj PVB (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0)))))))) as ARB0.
    match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
    unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
     
    assert (K56' : rw_cells psegsUS m1 (pv + 56) [C8 v56]) by zto1 K56 MU WM.
    assert (Z56 : rw_cells psegsUS m3 (pv + 56) [C8 v56]) by zs_over_zc K56' RP3 PLC. clear K56'.
    assert (ZZA3 : rw_cells psegsUS m3 (pv + 64) [C8 (Z_to_bv 64 AddrUS.f_zcalloc)]) by zs_over_zc ZZA RP3 PLC.
    assert (ZZF3 : rw_cells psegsUS m3 (pv + 72) [C8 (Z_to_bv 64 AddrUS.f_zcfree)]) by zs_over_zc ZZF RP3 PLC.
    assert (OP3 : rw_cells psegsUS m3 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_zc ZOP RP3 PLC.
    assert (K16' : rw_cells psegsUS m1 (pv + 16) [C8 v16]) by zto1 K16 MU WM.
    assert (Z16 : rw_cells psegsUS m3 (pv + 16) [C8 v16]) by zs_over_zc K16' RP3 PLC. clear K16'.
    assert (K40' : rw_cells psegsUS m1 (pv + 40) [C8 v40]) by zto1 K40 MU WM.
    assert (Z40 : rw_cells psegsUS m3 (pv + 40) [C8 v40]) by zs_over_zc K40' RP3 PLC. clear K40'.
    assert (Z48' : rw_cells psegsUS m3 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_zc Z48 RP3 PLC.
    assert (K88' : rw_cells psegsUS m1 (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)]) by zto1 K88 MU WM.
    assert (Z88 : rw_cells psegsUS m3 (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)]) by zs_over_zc K88' RP3 PLC. clear K88'.
    assert (K96' : rw_cells psegsUS m1 (pv + 96) [C8 v96]) by zto1 K96 MU WM.
    assert (Z96 : rw_cells psegsUS m3 (pv + 96) [C8 v96]) by zs_over_zc K96' RP3 PLC. clear K96'.
    match type of FR0 with rw_cells _ _ ?A ?cs =>
      assert (FR3 : rw_cells psegsUS m3 A cs)
        by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold ZcHookU.zc_X, PAEF_BLOCK in HX; lia])
    end.
    clear FR0.
     
    assert (SSv : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47) by (clear - RA1 RA2 RA4 AH; lia).
    assert (SAv : S + 7176 <= lo) by (clear - RA4 ATL; lia).
    assert (SPVv : S + 7176 <= pv \/ pv + 112 <= S) by (clear - PVS; lia).
    eapply (ZiInit2WU.i2u_zalloc_block FR' fc' (bv_unsigned sp) lo pv S WLO WSPH WPV WPVA SSv SAv SPVv _ m3 j0 body1 v56
              ra s0 s1 s2 s3).
    { replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) by lia. exact ST3. }
    { exact MI3. }
    { unfold ZiInit2WU.i2u_frame. exact FR3. }
    { exact BODY1. }
    { exact Z56. }
    intros m4 m5 t0'' t1'' t2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' MU4 WM4 MI4 ZB MU5 WM5 MI5 ST5 FR5 C56 CS.
    change (repeat (Z_to_bv 8 0) 7176) with (ZiInitU.zb 7176) in ZB.
    assert (LZ : length (ZiInitU.zb 7176) = 7176%nat) by (unfold ZiInitU.zb; apply repeat_length).
    assert (ZBl : rw_cells psegsUS m4 S [CB (length (ZiInitU.zb 7176)) (ZiInitU.zb 7176)]) by (rewrite LZ; exact ZB).
    assert (ZBh : hide (rw_cells psegsUS m4 S [CB 7176 (ZiInitU.zb 7176)])) by exact ZB. clear ZB.
    zc4z ZBl LZ S 12%nat Q12. zc4z ZBl LZ S 16%nat Q16. zc4z ZBl LZ S 20%nat Q20. zc8z ZBl LZ S 24%nat Q24.
    zc4z ZBl LZ S 32%nat Q32. zc8z ZBl LZ S 48%nat Q48. zc8z ZBl LZ S 56%nat Q56. zc4z ZBl LZ S 64%nat Q64.
    zc4z ZBl LZ S 68%nat Q68. zc8z ZBl LZ S 72%nat Q72. zc4z ZBl LZ S 80%nat Q80. zc8z ZBl LZ S 88%nat Q88.
    zc8z ZBl LZ S 96%nat Q96. zc4z ZBl LZ S 104%nat Q104. zc8z ZBl LZ S 120%nat Q120. zc8z ZBl LZ S 128%nat Q128.
    zc8z ZBl LZ S 160%nat Q160. zc8z ZBl LZ S 7160%nat Q7160.
    clear ZBl.
    zmv5 Q12 m5 MU5 WM5 ARB. zmv5 Q16 m5 MU5 WM5 ARB. zmv5 Q20 m5 MU5 WM5 ARB. zmv5 Q24 m5 MU5 WM5 ARB.
    zmv5 Q32 m5 MU5 WM5 ARB. zmv5 Q48 m5 MU5 WM5 ARB. zmv5 Q56 m5 MU5 WM5 ARB. zmv5 Q64 m5 MU5 WM5 ARB.
    zmv5 Q68 m5 MU5 WM5 ARB. zmv5 Q72 m5 MU5 WM5 ARB. zmv5 Q80 m5 MU5 WM5 ARB. zmv5 Q88 m5 MU5 WM5 ARB.
    zmv5 Q96 m5 MU5 WM5 ARB. zmv5 Q104 m5 MU5 WM5 ARB. zmv5 Q120 m5 MU5 WM5 ARB. zmv5 Q128 m5 MU5 WM5 ARB.
    zmv5 Q160 m5 MU5 WM5 ARB. zmv5 Q7160 m5 MU5 WM5 ARB.
    z35 ZZA3 ZZA5 m4 m5 MU4 WM4 MU5 WM5 ARB. z35 ZZF3 ZZF5 m4 m5 MU4 WM4 MU5 WM5 ARB.
    z35 Z16 Z16m m4 m5 MU4 WM4 MU5 WM5 ARB. z35 Z40 Z40m m4 m5 MU4 WM4 MU5 WM5 ARB.
    z35 Z48' Z48m m4 m5 MU4 WM4 MU5 WM5 ARB. z35 Z88 Z88m m4 m5 MU4 WM4 MU5 WM5 ARB.
    z35 Z96 Z96m m4 m5 MU4 WM4 MU5 WM5 ARB.
    clear Z16 Z40 Z48' Z88 Z96 Z56.
    pose proof CS as CS'. rewrite !rw_cells_cons2 in CS'. cbn [csize] in CS'.
    repeat match type of CS' with context [Z.of_nat ?n] =>
      let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in CS' end.
    destruct CS' as (C0 & CM).
     
    eapply (H_ir2RunU.ir2_run_keep FR' fc' (bv_unsigned sp + -48) lo pv S
              ltac:(clear - LOSP; lia) ltac:(clear - SPAB AB; lia) ltac:(clear - PV0 PV8 PVB AH; lia)
              SSv ltac:(clear - PVB ATL LOSP; lia) SAv
              ltac:(clear - AL ATL; lia) ltac:(clear - RA5; lia) ltac:(clear - PVB; lia) PVS)
      with (wb := 31) (wr := 6) (w := 15) (W := 0) (za := AddrUS.f_zcalloc) (zf := AddrUS.f_zcfree) (mode := 16180)
           (wbits := 0) (p96 := v96).
    + unfold H_reset2U.ir2_pre.
      split; [exact ST5|]. split; [exact MI5|]. split; [exact C56|]. split; [exact ZZA5|]. split; [exact ZZF5|].
      split; [exact CS|]. lia.
    + lia.
    + exact ir2_wb31.
    + lia.
    + exact Q68.
    + exact Q88.
    + lia.
    + lia.
    + intros (NE & _). apply NE. reflexivity.
    + eexists; exact Q16.
    + eexists; exact Q20.
    + eexists; exact Q64.
    + unfold H_ir2RunU.ir_old.
      split.
      { apply (ZiInitU.cells8_c8 _ _ [C4 (Z_to_bv 64 16180); C4 (Z_to_bv 64 0)]); [| reflexivity].
        apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact CM|].
        cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (S + 8 + 4) with (S + 12) by lia. exact Q12. }
      split; [eexists; exact Q24|]. split; [eexists; exact Q32|]. split; [eexists; exact Q48|].
      split; [eexists; exact Q56|]. split; [eexists; exact Q72|]. split; [eexists; exact Q80|].
      split; [eexists; exact Q96|]. split; [eexists; exact Q104|]. split; [eexists; exact Q120|].
      split; [eexists; exact Q128|]. split; [eexists; exact Q160|]. split; [eexists; exact Q7160|].
      split; [eexists; exact Z16m|]. split; [eexists; exact Z40m|]. split; [eexists; exact Z48m|].
      split; [exact (ZiInitU.cells4_c4 _ _ _ Z88m eq_refl)| exact Z96m].
    + intros m6 z11 z12 z13 z14 z15 MU6 WM6 MI6 ST6 N20 N64 N68 NEW.
      cbv beta. apply implM_prefix'.
      replace (ret_pc (Z_to_bv 64 ZiInit2WU.U_I2_RA_IR2)) with (Z_to_bv 64 ZiInit2WU.U_I2_RA_IR2)
        by (symmetry; apply ret_pc_even; [unfold ZiInit2WU.U_I2_RA_IR2; lia| reflexivity]).
      unfold ZiInit2WU.i2u_frame in FR5.
      match type of FR5 with rw_cells _ _ ?A ?cs => assert (FR6 : rw_cells psegsUS m6 A cs) by tr7z FR5 MU6 WM6 ARB end.
       
      eapply (ZiInit2WU.i2u_reset2_ok FR' fc' (bv_unsigned sp) lo WLO WSPH _ m6 j0 ra s0 s1 s2 s3).
      { exact ST6. }
      { exact MI6. }
      { unfold ZiInit2WU.i2u_frame. exact FR6. }
      intros STf. cbv beta. rewrite MState.Z_to_bv_bv_unsigned.
      cbn [fst snd].
      apply implM_modify_ret'. apply evt_done. cbn [fst snd].
      cbn [ZHooksS.has_deny].
      apply initE_ret_tt_then. apply evt_done.
      exact (init2_zcU_grpost d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv errv junk1 junk2 HP EV CB0 ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 CFG PV8 PV0 PLC PVAB GB1 nin Enin PVB v24 v32 v96 v104 LJ2 WLO WSPH WPV WPVA m1 MU WM K0 K8 K12 K24 K32 K36 K92 K104 USP ist1 Eist1 q1 pst3 FR' fc' m3 S CB3 FRM3 HP3 SO3 AEF3 AUX3 RP3 EQ RA1 RA2 RA3 RA4 RA5 ERR3h PVS ZZA3 ZZF3 OP3 SSv SAv SPVv m4 m5 t0'' t1'' t2'' a6'' a7'' t3'' t4'' t5'' t6'' MU4 WM4 MU5 WM5 C56 LZ ZBh C0 m6 z11 z12 z13 z14 z15 MU6 WM6 MI6 N20 N64 N68 NEW STf).
  Qed.

  Theorem init2_zcU : ZcHkStmtI2U.inflateInit2_zcU.
  Proof using ZAD ZAG KM KF.
    unfold ZcHkStmtI2U.inflateInit2_zcU. intros until junk2.
    intros HP LBL0 AEF ERR EV CB0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB.
    match goal with |- implM ?sg ?p ?s _ ?ms =>
      enough (HW : implM sg p s (initE2_post0 d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv) ms)
        by (eapply implM_mono; [exact (ZHooksSBrk.c_brk_keep_zliftZC raw_malloc raw_free KM KF sg _ _ _ _ _ _ _ HW CB0)|];
            intros [[os zr] d'] st' ms' [HQ T]; unfold initE2_post0 in HQ; cbv beta iota in HQ |- *;
            destruct HQ as (t0' & t1' & t2' & a1 & a2 & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                            & nb & NL & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10);
            exists t0', t1', t2', a1, a2, a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', nb, NL;
            exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 (conj E8 (conj E9 (conj T E10)))))))))))
    end.
    destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB.
    - exact (init2_zcU_den d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               FR fc lo ab pv errv junk1 junk2 HP LBL0 AEF ERR EV CB0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM
               SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB GB).
    - exact (init2_zcU_gr d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               FR fc lo ab pv errv junk1 junk2 HP LBL0 AEF ERR EV CB0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM
               SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB GB).
  Qed.
End InitZc.



Section DischargeZc.
  Context {rc : runConstT}.

  Theorem init2_zcU_ok : ZcHkStmtI2U.inflateInit2_zcU.
  Proof.
    exact (init2_zcU ZcHookUE.zc_zalloc_denied_e_proof (ZcHookUE.zc_zalloc_granted_e_ok RF_mallocE.rmalloc_spec_e)
             BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free).
  Qed.
End DischargeZc.
