(* reloc14 0990c122b49f227e8c59c55158e1afa7 *)
(* pc-inflate            (Part D, ZI2_U's init_ field, on env14 / set-16 + the variant batch + r12): the U twin of
   mmap-port's ZiInitP (                 ): ZiStmt2DU.inflateInit__stmtU (r12's block premise) on the concrete
   ZiRepU.srep_inf, over the graded UBSan build (AddrU.f_inflateInit_, inflateInit2_'s body inlined). mmap-port's text with
   the U names; the walk is U's: the frame first, then the version / size / NULL checks, two UBSan alignment checks
   (strm, then the state), the zalloc hook (HookRawU), the denied branch (Z_MEM_ERROR, the z_stream as it was), the
   granted branch's stores and        's inflateReset2 run (H_ir2RunU.ir2_run_keep), the epilogue. The twin of the
   model's state reads the grant's own bytes ([init_st (bor body) b]); [seq_init] makes it SEQ to the G0 state. NEW.
                    , zlib 1.4 (the walk re-read against the 1.4 image, AddrU.f_inflateInit_ = inflate+0x450, 356 bytes):
   the grant is zeroed by memset (+ 0x7c), so the model reads the zero oracle and the twin is the model's own state
   ([init_st (fun _ => 0) b]); strm and mode are stored, then wrap / reqwrap (S + 16) and reqbits / wbits (S + 64)
   as two 8-byte stores, then `jal inflateReset` (+ 0xcc; H_ir2RunU.ir_run_keep): no inflateReset2 call and no
   window test in this function at 1.4. The statement is unchanged. *)
(*           decmapU: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2U.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool FMapPositive.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import HookRawU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU ZiInitCellU H_reset2U H_ir2RunU H_uwrunU HookRawUProof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiResetU ZiUpdU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require U2Kit F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
(*           speed (     step 1): lia without the div/mod cleanup pass *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** ** the fresh z_stream (dsl.c's new_stream), field by field *)
Definition zb (n : nat) : list byte := repeat (Z_to_bv 8 0) n.

Lemma fresh_split : forall (m : mem) pv, rw_cells psegs m pv fresh_zstream_cells' ->
  rw_cells psegs m pv [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 U_FA_ZALLOC_HOOK'')] /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 U_FA_ZFREE_HOOK'')]
  /\ rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)].
Proof.
  intros m pv H. unfold fresh_zstream_cells' in H.
  rewrite !rw_cells_cons2 in H. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  destruct H as (H64 & HZA & HZF & HOP & H24).
  apply (recast_CB m pv 64 _ [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (zb 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                              C4 (Z_to_bv 64 0); CB 4 (zb 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]) in H64;
    [| cbn; repeat split; reflexivity| reflexivity| reflexivity].
  apply (recast_CB m (pv + 64 + 8 + 8 + 8) 24 _ [C4 (Z_to_bv 64 0); CB 4 (zb 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]) in H24;
    [| cbn; repeat split; reflexivity| reflexivity| reflexivity].
  rewrite !rw_cells_cons2 in H64. rewrite !rw_cells_cons2 in H24. cbn [csize] in H64, H24.
  repeat match goal with
  | H : context [Z.of_nat ?n] |- _ => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in H
  end.
  destruct H64 as (C0 & C8' & C12 & C16 & C24 & C32 & C36 & C40 & C48 & C56).
  destruct H24 as (C88 & C92 & C96 & C104).
  repeat match goal with
  | H : rw_cells _ _ (?a + ?x + ?y) _ |- _ =>
      is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y) in replace (a + x + y) with (a + v) in H by lia
  end.
  repeat match goal with |- rw_cells _ _ _ _ /\ _ => split; [assumption|] end; assumption.
Qed.

(** and back, for a call that leaves it as it was *)
Lemma fresh_join : forall (m : mem) pv,
  rw_cells psegs m pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 12) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 36) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 U_FA_ZALLOC_HOOK'')] -> rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 U_FA_ZFREE_HOOK'')] ->
  rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 92) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m pv fresh_zstream_cells'.
Proof.
  intros m pv C0 C8' C12 C16 C24 C32 C36 C40 C48 C56 CZA CZF COP C88 C92 C96 C104.
  assert (H64 : rw_cells psegs m pv [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (zb 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                                     C4 (Z_to_bv 64 0); CB 4 (zb 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
  { rewrite !rw_cells_cons2. cbn [csize]. repeat match goal with |- context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v end.
    repeat match goal with
    | |- context [?a + ?x + ?y] => is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y) in replace (a + x + y) with (a + v) by lia
    end.
    repeat match goal with |- rw_cells _ _ _ _ /\ _ => split; [assumption|] end; assumption. }
  assert (H24 : rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0); CB 4 (zb 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
  { rewrite !rw_cells_cons2. cbn [csize]. repeat match goal with |- context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v end.
    repeat match goal with
    | |- context [?a + ?x + ?y] => is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y) in replace (a + x + y) with (a + v) by lia
    end.
    repeat match goal with |- rw_cells _ _ _ _ /\ _ => split; [assumption|] end; assumption. }
  assert (B64 : rw_cells psegs m pv [CB 64 (repeat (Z_to_bv 8 0) 64)])
    by (eapply rw_cells_recast; [exact H64| cbn; split; reflexivity| reflexivity| reflexivity]).
  assert (B24 : rw_cells psegs m (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)])
    by (eapply rw_cells_recast; [exact H24| cbn; split; reflexivity| reflexivity| reflexivity]).
  unfold fresh_zstream_cells'. rewrite !rw_cells_cons2. cbn [csize]. repeat match goal with |- context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v end.
  repeat match goal with
  | |- context [?a + ?x + ?y] => is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y) in replace (a + x + y) with (a + v) by lia
  end.
  repeat match goal with |- rw_cells _ _ _ _ /\ _ => split; [assumption|] end; assumption.
Qed.

(** ** the fresh grant's bytes: a slice of them, and any 8 / 4 bytes read as one cell *)
Lemma piece_cb : forall (m : mem) A (b : list byte) (o n : nat), rw_cells psegs m A [CB (length b) b] ->
  (o + n <= length b)%nat -> rw_cells psegs m (A + Z.of_nat o) [CB n (ZiInitCellU.sl b o n)].
Proof. intros m A b o n H L. destruct (H_uwrunU.cb_split3 m A b o n H L) as (_ & H2 & _). exact H2. Qed.

Lemma cells4_val : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 4%nat ->
  rw_cells psegs m A [C4 (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs)))].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellU.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

Lemma cells8_c8 : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 8%nat -> exists v, rw_cells psegs m A [C8 v].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  exists (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs))).
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellU.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

Lemma cells4_c4 : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 4%nat -> exists v, rw_cells psegs m A [C4 v].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  exists (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs))).
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellU.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

(** the same with the value (cells4_val's 8-byte twin) *)
Lemma cells8_val : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 8%nat ->
  rw_cells psegs m A [C8 (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs)))].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellU.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

(** a 4-byte cell holds its value's low 32 bits only *)
Lemma c4_low : forall (m : mem) A v w, rw_cells psegs m A [C4 (Z_to_bv 64 v)] -> v mod 2^32 = w mod 2^32 ->
  rw_cells psegs m A [C4 (Z_to_bv 64 w)].
Proof.
  intros m A v w H E. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r, !CellBridge.le4_Z_to_bv.
  rewrite <- (Z_to_le_bytes_mod 4 w 32), <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

(** ** zlib 1.4: inflateInit_ zeroes the state (zmemzero), so the grant's bytes are never read. A zero block's byte
    oracle is 0 everywhere *)
Lemma nth_zb : forall n k, nth k (zb n) (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof. unfold zb. induction n as [|n IH]; intros [|k]; cbn [repeat nth]; first [reflexivity| apply IH]. Qed.

Lemma bor_zb : forall n a, ZiInitCellU.bor (zb n) a = 0.
Proof. intros n a. unfold ZiInitCellU.bor. destruct (_ && _); [rewrite nth_zb; reflexivity| reflexivity]. Qed.

Lemma u16_zb : forall n base i, init_u16 (ZiInitCellU.bor (zb n)) base i = 0.
Proof. intros n base i. unfold init_u16. rewrite !bor_zb. reflexivity. Qed.
Lemma u32_zb : forall n base i, init_u32 (ZiInitCellU.bor (zb n)) base i = 0.
Proof. intros n base i. unfold init_u32. rewrite !u16_zb. reflexivity. Qed.
Lemma u64_zb : forall n base i, init_u64 (ZiInitCellU.bor (zb n)) base i = 0.
Proof. intros n base i. unfold init_u64. rewrite !u32_zb. reflexivity. Qed.

(** the model: inflateReset2(strm, 15) on a state with a valid mode and no window is pure: zlib 1.4's four stores
    (wrap, reqwrap := 5; wbits, reqbits := 15), then inflateReset *)
Lemma ir2_init_m : forall {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (g : St),
  Inflate.inflateStateCheck s = false -> is_window_blk s = None ->
  Inflate.inflateReset2 ivar_16 hooks s z DEF_WBITS g
  = Prog.MRet (Inflate.inflateReset ivar_16 (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s 5) 5) 15) 15) z, g).
Proof.
  intros St hooks s z g CK WB. unfold Inflate.inflateReset2. rewrite CK. rewrite WB. reflexivity.
Qed.

(** ** the state inflateInit_ leaves: the oracle's fresh state (zlib 1.4's model reads the ZERO oracle), no window,
    HEAD, then inflateReset2(15)'s pure part *)
Definition init_pre (g : Z -> Z) (b : Prog.blk) : inflate_state :=
  iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap
    (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) g b) None) (arr_make 0 0)) HEAD) 5) 5) 15) 15.
Definition init_st (g : Z -> Z) (b : Prog.blk) : inflate_state := fst (fst (Inflate.inflateReset ivar_16 (init_pre g b) zstrm0)).

(** inflateReset's state does not read the z_stream *)
Lemma reset_fst : forall s z z', fst (fst (Inflate.inflateReset ivar_16 s z)) = fst (fst (Inflate.inflateReset ivar_16 s z')).
Proof.
  intros s z z'. unfold Inflate.inflateReset, Inflate.inflateResetKeep.
  destruct (Inflate.inflateStateCheck s); [reflexivity|].
  destruct (Inflate.inflateStateCheck _); reflexivity.
Qed.

(** inflateReset on inflateInit2_'s state: init_st, the stream's totals and msg cleared and adler = wrap & 1, Z_OK; over
    an abstract oracle *)
Lemma reset_init : forall g b, Inflate.inflateReset ivar_16 (init_pre g b) (zs_set_msg MSG_NULL zstrm0)
  = (init_st g b, mkZS 0 0 1 0 MSG_NULL, Z_OK).
Proof.
  intros g b. unfold init_st. rewrite (reset_fst (init_pre g b) zstrm0 (zs_set_msg MSG_NULL zstrm0)).
  unfold init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity.
Qed.

(** two oracles give SEQ-equal states: every core field is set, and HEAD reads no other *)
Lemma seq_init : forall g g' b, InflateIeq.SEQ (init_st g b) (init_st g' b).
Proof.
  intros g g' b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn.
  unfold InflateIeq.SEQ, InflateIeq.SEQX. cbn.
  repeat split; try reflexivity; try discriminate; try (intros; discriminate); try (intros; lia).
Qed.

(** the fields the post reads: the grant's id, no window, no header, an empty window *)
Lemma init_st_self : forall g b, is_self_blk (init_st g b) = b.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st_wblk : forall g b, is_window_blk (init_st g b) = None.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st_head : forall g b, is_head (init_st g b) = 0.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st_wsize : forall g b, is_wsize (init_st g b) = 0.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.

(** ** the oracle's readers: ranges, shifts, and the arrays it builds *)
Lemma wrap8_rng : forall x, 0 <= wrap8 x < 256.
Proof. intros x. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

Lemma u16_rng : forall g base i, 0 <= init_u16 g base i < 2^16.
Proof.
  intros g base i. unfold init_u16.
  pose proof (wrap8_rng (g (base + 2 * i))). pose proof (wrap8_rng (g (base + 2 * i + 1))). lia.
Qed.

Lemma u32_rng : forall g base i, 0 <= init_u32 g base i < 2^32.
Proof.
  intros g base i. unfold init_u32.
  pose proof (u16_rng g base (2 * i)). pose proof (u16_rng g base (2 * i + 1)). lia.
Qed.

Lemma u64_rng : forall g base i, 0 <= init_u64 g base i < 2^64.
Proof.
  intros g base i. unfold init_u64.
  pose proof (u32_rng g base (2 * i)). pose proof (u32_rng g base (2 * i + 1)). lia.
Qed.

Lemma u16_shift : forall g base i, init_u16 g base i = init_u16 g (base + 2 * i) 0.
Proof.
  intros g base i. unfold init_u16.
  replace (base + 2 * i + 2 * 0) with (base + 2 * i) by lia. replace (base + 2 * i + 2 * 0 + 1) with (base + 2 * i + 1) by lia.
  reflexivity.
Qed.

Lemma u32_shift : forall g base i, init_u32 g base i = init_u32 g (base + 4 * i) 0.
Proof.
  intros g base i. unfold init_u32, init_u16.
  replace (base + 4 * i + 2 * (2 * 0)) with (base + 2 * (2 * i)) by lia.
  replace (base + 4 * i + 2 * (2 * 0) + 1) with (base + 2 * (2 * i) + 1) by lia.
  replace (base + 4 * i + 2 * (2 * 0 + 1)) with (base + 2 * (2 * i + 1)) by lia.
  replace (base + 4 * i + 2 * (2 * 0 + 1) + 1) with (base + 2 * (2 * i + 1) + 1) by lia.
  reflexivity.
Qed.

Lemma arr_get_init : forall {A : Type} n (f : Z -> A) i, arr_get (arr_init n f) i = f i.
Proof. intros A n f i. unfold arr_get, arr_init. destruct (_ && _); [rewrite PositiveMap.gempty|]; reflexivity. Qed.

(** zlib 1.4's state after inflateInit_, field by field: the stores' values, zero elsewhere (the three arrays read the
    zero oracle), the requested pair (5, 15) *)
Definition ist0 (b : Prog.blk) : inflate_state :=
  mkIS HEAD 0 5 0 (-1) 32768 0 0 0 15 0 0 0 (arr_make 0 0) None 0 0 0 0 0 (CDyn 0) (CDyn 0) 0 0 0 0 0 0 0
       (iarr_u16_of (fun _ : Z => 0) 152 320) (iarr_u16_of (fun _ : Z => 0) 792 288) (iarr_u32_of (fun _ : Z => 0) 1368 1444)
       1 (-1) 0 b 5 15.
Lemma init_st_eq : forall b, init_st (fun _ : Z => 0) b = ist0 b.
Proof. intros b. reflexivity. Qed.

Lemma arr16_zero : forall off n i, arr_get (iarr_u16_of (fun _ : Z => 0) off n) i = 0.
Proof. intros off n i. unfold iarr_u16_of. rewrite arr_get_init. reflexivity. Qed.
Lemma arr32_zero : forall off n i, arr_get (iarr_u32_of (fun _ : Z => 0) off n) i = 0.
Proof. intros off n i. unfold iarr_u32_of. rewrite arr_get_init. reflexivity. Qed.

(** ** the twin's exact part after zlib 1.4's inflateInit_ (the twin IS the model's state: both read zeros): the
    written fields from their cells, every other field and the three arrays from the memset's zero bytes.
    [mb] is the memory right after the memset, [m'] the memory at the return. Cells as the 1.4 code leaves them:
    inflateReset's (H_ir2RunU.ir_new) and inflateInit_'s own (strm; reqwrap at S + 20; reqbits, wbits at S + 64) *)
Lemma init_rep : forall (mb m' : mem) S pv b,
  rw_cells psegs mb S [CB 7176 (zb 7176)] ->
  (forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m' (wa x) = mb (wa x)) ->
  0 <= S -> S + 7176 <= 2^64 -> 0 <= pv < 2^64 ->
  rw_cells psegs m' S [C8 (Z_to_bv 64 pv)] -> rw_cells psegs m' (S + 8) [C8 (Z_to_bv 64 16180)] ->
  rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 5)] -> rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 5)] ->
  rw_cells psegs m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
  rw_cells psegs m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
  rw_cells psegs m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 15)] -> rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 15)] ->
  rw_cells psegs m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 104) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegs m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegs m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegs m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
  IS6.is6_scalars m' S (ISLayout.ISP pv 0) (iset_head (init_st (fun _ : Z => 0) b) 0)
  /\ IS6.is6_arrays m' S (init_st (fun _ : Z => 0) b)
  /\ ZiRepU.isk_ranges (init_st (fun _ : Z => 0) b).
Proof.
  intros mb m' S pv b B AG S0 SH PVR C0 C8 C16 C20 C24 C32 C48 C56 C64 C68 C72 C80 C96 C104 C120 C128 C160 C7160.
  assert (LBD : length (zb 7176) = 7176%nat) by (unfold zb; apply repeat_length).
  assert (B' : rw_cells psegs mb S [CB 7176 (ZiInitCellU.sl (zb 7176) 0 7176)]).
  { unfold ZiInitCellU.sl. rewrite skipn_O, firstn_all2 by (rewrite LBD; apply Nat.le_refl). exact B. }
  (* 7176 is a large nat literal (Nat.of_num_uint), opaque to lia: bound in Z, bridge to nat by hand *)
  assert (L0 : (0 + 7176 <= length (zb 7176))%nat) by (rewrite LBD; apply Nat.le_refl).
  assert (SZ : S + Z.of_nat (0 + 7176) <= 2^64) by (change (Z.of_nat (0 + 7176)) with 7176; exact SH).
  assert (NB : forall (f w : nat), Z.of_nat f + Z.of_nat w <= 7176 -> (f + w <= 0 + 7176)%nat).
  { intros f w H. apply Nat2Z.inj_le. rewrite !Nat2Z.inj_add. change (Z.of_nat 0 + Z.of_nat 7176) with 7176. exact H. }
  (* an unwritten field: the memset's zero, unchanged since *)
  assert (J4 : forall f, 0 <= f -> f + 4 <= 7176 -> (forall x, S + f <= x < S + f + 4 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + f) 4 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegs m' (S + f) 4 (init_u32 (ZiInitCellU.bor (zb 7176)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZdLawsU.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellU.piece_u32 mb S _ 0 7176 (zb 7176) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 4%nat Hf)| exact S0| exact SZ]. }
    rewrite u32_zb in H. exact H. }
  assert (J8 : forall f, 0 <= f -> f + 8 <= 7176 -> (forall x, S + f <= x < S + f + 8 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + f) 8 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegs m' (S + f) 8 (init_u64 (ZiInitCellU.bor (zb 7176)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZdLawsU.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellU.piece_u64 mb S _ 0 7176 (zb 7176) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 8%nat Hf)| exact S0| exact SZ]. }
    rewrite u64_zb in H. exact H. }
  assert (J2 : forall f, 0 <= f -> f + 2 <= 7176 -> (forall x, S + f <= x < S + f + 2 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + f) 2 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegs m' (S + f) 2 (init_u16 (ZiInitCellU.bor (zb 7176)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZdLawsU.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellU.piece_u16 mb S _ 0 7176 (zb 7176) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 2%nat Hf)| exact S0| exact SZ]. }
    rewrite u16_zb in H. exact H. }
  (* the written int pairs, split *)
  apply ZiResetU.rw_cells_split8, rw_cells_cons2 in C8. destruct C8 as (C8a & C8b).
  apply ZiResetU.rw_cells_split8, rw_cells_cons2 in C24. destruct C24 as (C24a & C24b).
  apply ZiResetU.rw_cells_split8, rw_cells_cons2 in C72. destruct C72 as (C72a & C72b).
  apply ZiResetU.rw_cells_split8, rw_cells_cons2 in C7160. destruct C7160 as (C7160a & C7160b).
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C8b, C24b, C72b, C7160b.
  replace (S + 8 + 4) with (S + 12) in C8b by lia. replace (S + 24 + 4) with (S + 28) in C24b by lia.
  replace (S + 72 + 4) with (S + 76) in C72b by lia. replace (S + 7160 + 4) with (S + 7164) in C7160b by lia.
  (* a written cell's value, as the field holds it *)
  Ltac w8 C := let H := fresh in pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ C) as H; rewrite unsigned_lit in H by lia; exact H.
  Ltac w4 C v := let H := fresh in pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C) as H; rewrite unsigned_lit in H by lia;
                 apply (ZiUpdU.cell_eqm32 _ _ _ v H); reflexivity.
  Ltac jz J AG := apply J; [lia| lia| let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply AG; lia].
  rewrite init_st_eq.
  split; [|split].
  - (* the 34 scalars, in the layout's order *)
    unfold ist0. cbn.
    split; [rewrite Z.add_0_r; w8 C0|].
    split; [w4 C8a HEAD|]. split; [w4 C8b 0|]. split; [w4 C16 5|]. split; [w4 C24a 0|].
    split; [w4 C24b (-1)|]. split; [w4 C32 32768|].
    split; [jz J8 AG|].
    split; [w8 C48|]. split; [w8 C56|]. split; [w4 C68 15|]. split; [w4 C72a 0|].
    split; [w4 C72b 0|]. split; [w4 C80 0|]. split; [jz J8 AG|]. split; [w8 C96|]. split; [w4 C104 0|].
    split; [jz J4 AG|]. split; [jz J4 AG|]. split; [jz J4 AG|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8 C120|]. split; [rewrite Z.mul_0_r, Z.add_0_r; w8 C128|].
    split; [jz J4 AG|]. split; [jz J4 AG|]. split; [jz J4 AG|].
    split; [jz J4 AG|]. split; [jz J4 AG|]. split; [jz J4 AG|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8 C160|].
    split; [w4 C7160a 1|]. split; [w4 C7160b (-1)|].
    split; [jz J4 AG|].
    split; [w4 C20 5|]. split; [w4 C64 15| exact I].
  - (* the arrays: the memset's zeros *)
    split; [|split]; intros i Hi; unfold ist0; cbn [is_lens is_work is_codes];
      first [rewrite arr16_zero| rewrite arr32_zero].
    + replace (S + 168 + 2 * i) with (S + (168 + 2 * i)) by lia. jz J2 AG.
    + replace (S + 808 + 2 * i) with (S + (808 + 2 * i)) by lia. jz J2 AG.
    + replace (S + 1384 + 4 * i) with (S + (1384 + 4 * i)) by lia. jz J4 AG.
  - (* the ranges: literals and zeros *)
    unfold ZiRepU.isk_ranges, ist0.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
         is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
         is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window].
    unfold HEAD, SYNC.
    repeat match goal with |- _ /\ _ => split end; try
      first [ lia
            | intros i Hi; first [rewrite arr16_zero| rewrite arr32_zero]; lia
            | intros i Hi; cbn in Hi; lia
            | cbn; lia ].
    all: match goal with |- ?G => idtac "INITREP-RNG" G end.
Qed.

(** a z_stream cell across the prologue's stores (the frame and strm->msg) *)
(*           speed (     step 3, clear-before-lia): the lia sees only the z_stream's placement and the frame bounds (its
   certificate over the whole context was the main Qed's cost: stub bisection, rounds zq1 / zq2) *)
(* the facts are found by their shapes at run time (Ltac checks `clear -` names when a tactic is defined) *)
Ltac clr_fr2 H1 H2 := match goal with ATL : ATOP <= ?lo, LOSP : ?lo + _ <= _ |- _ => clear - H1 H2 ATL LOSP end.
Ltac clr_pvb_fr := match goal with PVB : (_ + 112 <= ATOP /\ _) \/ _ |- _ =>
                     match goal with ATL : ATOP <= ?lo, LOSP : ?lo + _ <= _ |- _ => clear - PVB ATL LOSP end end.
Ltac clr_pvb2 H1 H2 := match goal with PVB : (_ + 112 <= ATOP /\ _) \/ _ |- _ => clear - H1 H2 PVB end.
Ltac zs_to_m0 C MU WM := eapply rw_cells_transport; [exact C| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes;
                                                    first [solve [clr_pvb_fr; lia]| lia]].

(** memset_spec with Z arguments, a zero fill, and the post handed to a continuation (ZiCopyWalkUProof.memset_Z0's
    text, which lives in a section over the hook premises). zlib 1.4's inflateInit_ / inflateInit2_ zero the fresh
    state with it.        's ir2_run_keep0 (the 1.3.1 no-window run without a wbits premise) is gone with its need:
    at 1.4 the wbits cell is a memset zero, and inflateInit_ calls inflateReset itself *)
Lemma memset_Z0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D n : Z) (junk : list byte),
  0 <= D -> D + n <= 2^64 -> 0 < n < 2^64 ->
  rw_cells psegs m D [CB (Z.to_nat n) junk] -> mem_inv psegs m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(D, D + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' D [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
     evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 0) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_memset) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 DH N0 DST MI K.
  eapply evt_cut.
  { eapply F_memset.memset_spec with (junk := junk);
      rewrite ?(unsigned_lit D), ?(unsigned_lit n) by lia; [exact DST| exact MI]. }
  cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC).
  subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit n), ?(unsigned_lit 0) in * by lia.
  change (0 mod 256) with 0 in DC.
  eapply K; eassumption.
Qed.

Section InitU.
  Context {rc : runConstT}.

  (** a z_stream cell across a hook call: the z_stream is a client block, off the hook's statics *)
  (** r13: the z_stream lies in a heap block of LB ++ LBL, or in the caller's frame (at or above the entry sp): a
      client range / write / address goal for its cells, by the case at hand *)
  Ltac plc PLC := let pb := fresh "pb" in let PBin := fresh "PBin" in let PB0 := fresh "PB0" in
    let PB1 := fresh "PB1" in let F0 := fresh "F0" in let F1 := fresh "F1" in
    destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)];
    [ right; right; exists pb; cbn [fst snd]; simpl_sizes; split; [first [exact PBin| right; exact PBin]| first [solve [clear - PB0 PB1; lia]| lia]]
    | left; cbn [fst snd]; simpl_sizes; first [solve [clr_fr2 F0 F1; lia]| lia] ].
  Ltac zs_over_hook C RP PLC := eapply rpres_rw_cells; [exact RP| exact C| plc PLC
                                                     | simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX;
                                                       first [solve [clr_pvb2 Ha HX; lia]| lia]].
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : zalloc_hook_granted.

  (** ZiStmt2DU.inflateInit__stmtU on ZiRepU.srep_inf with the premise asked for at         the z_stream lies in a block
      of LB ++ LBL (r9's rule), in place of `rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE'` *)
  Definition inflateInit__stmtU2 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegs m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist)
                              /\ ZiRepU.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells'
                          /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 U_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATEINIT_) fc None m (seg_rom psegs)).

  (*           speed: the Ltacs the moved suffixes define, hoisted *)
      Ltac tr5 C MU5 WM5 ARB := eapply rw_cells_transport; [exact C| exact MU5| exact WM5|
                        cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
      Ltac zc8 ZBl LZ S o NM :=
        let P := fresh "P" in
        pose proof (cells8_val _ _ _ (piece_cb _ S (zb 7176) o 8 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
        change (bytes_le_to_Z (cells_bytes [CB 8 (ZiInitCellU.sl (zb 7176) o 8)])) with 0 in P;
        let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P; rename P into NM.
      Ltac zc4 ZBl LZ S o NM :=
        let P := fresh "P" in
        pose proof (cells4_val _ _ _ (piece_cb _ S (zb 7176) o 4 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
        change (bytes_le_to_Z (cells_bytes [CB 4 (ZiInitCellU.sl (zb 7176) o 4)])) with 0 in P;
        let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P; rename P into NM.
      Ltac mv6 X MU6 WM6 ARB :=
        match type of MU6 with munch _ _ ?mm =>
        match type of X with rw_cells _ _ ?A ?cs =>
          let Y := fresh "Y" in
          assert (Y : rw_cells psegs mm A cs)
            by (eapply rw_cells_transport; [exact X| exact MU6| exact WM6|
                  cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia]);
          clear X; rename Y into X
        end end.
        Ltac tr7 C MU7 WM7 ARB := eapply rw_cells_transport; [exact C| exact MU7| exact WM7|
                        unfold H_reset2U.ir_body_W; cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
        Ltac tr37 C MU37 WM37 ARB := eapply rw_cells_transport; [exact C| exact MU37| exact WM37|
                        cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
        Ltac zs_m7 K m0 m3 MU WM RP3 PLC MU37 WM37 ARB :=
          match type of K with rw_cells _ _ ?A ?cs =>
            let C := fresh "C" in let C' := fresh "C" in
            assert (C : rw_cells psegs m0 A cs) by zs_to_m0 K MU WM;
            assert (C' : rw_cells psegs m3 A cs) by zs_over_hook C RP3 PLC;
            tr37 C' MU37 WM37 ARB
          end.

  (**           speed (     step 4): the suffix of init__U2 from its POST seam, a Section lemma of its own (own Qed) *)
  Lemma init__U2_post :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0 : mem),
    forall (AR : rw_cells psegs m0 PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC : rw_cells psegs m0 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
    forall (EL : rw_cells psegs m0 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (EXT : rw_cells psegs m0 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m0),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (PLC : (∃ b : block, In b (LB ++ LBL) ∧ blk_addr b <= pv ∧ pv + 112 <= blk_addr b + blk_size b) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab),
    forall (PVAB : pv + 112 <= ab),
    forall (PVB : pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv),
    forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64]),
    forall (K0 : rw_cells psegs m pv [C8 z64]),
    forall (K8 : rw_cells psegs m (pv + 8) [C4 z64]),
    forall (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)]),
    forall (K16 : rw_cells psegs m (pv + 16) [C8 z64]),
    forall (K24 : rw_cells psegs m (pv + 24) [C8 z64]),
    forall (K32 : rw_cells psegs m (pv + 32) [C4 z64]),
    forall (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)]),
    forall (K40 : rw_cells psegs m (pv + 40) [C8 z64]),
    forall (K56 : rw_cells psegs m (pv + 56) [C8 z64]),
    forall (K88 : rw_cells psegs m (pv + 88) [C4 z64]),
    forall (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)]),
    forall (K96 : rw_cells psegs m (pv + 96) [C8 z64]),
    forall (K104 : rw_cells psegs m (pv + 104) [C8 z64]),
    forall (ERRh : rw_cells psegs m RERRNO [C4 errv]),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64]),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32),
    forall (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]),
    forall (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]),
    forall (HP0 : RHEAP st (LB ++ LBL) m0),
    forall (AUX0 : rauxv_ok m0 ab),
    forall (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    let ist1 : inflate_state := init_st (λ _ : Z, 0) (Z.to_N (d_alloc_n d)) in
    forall (q1 : bptr),
    forall (pst3 : PState),
    forall (ms3 : machine_state),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR' : bvmap 5 word),
    forall (fc' : bv 32),
    forall (m3 : mem),
    forall (errv3 : word),
    forall (A1 : Z),
    forall (FRM3 : frm0 fc'),
    forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3),
    forall (SO3 : ps_so pst3 = ps_so st),
    forall (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
    forall (body1 : list byte),
    forall (S : Z),
    forall (ES : S = A1 + 32),
    forall (BODY1 : rw_cells psegs m3 S [CB (7176%nat) body1]),
    forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d)),
    forall (MI3 : mem_inv psegs m3),
    forall (ST3 : stk psegs m3 lo (bv_unsigned sp - 32)),
    forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3]),
    forall (AUX3 : rauxv_ok m3 ab),
    forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3),
    forall (RA1 : 0 < A1),
    forall (RA2 : A1 mod 16 = 0),
    forall (RA3 : 0 <= 32 + 1 * 7176),
    forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
    forall (RA5 : A1 + (32 + 1 * 7176) <= AddrU.img_lo ∨ AddrU.img_hi <= A1),
    forall (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])),
    forall (PVS : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (ARB : hide ((pv + 112 <= S ∨ S + 7176 <= pv) ∧ (pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv) ∧ S = A1 + 32 ∧ 0 < A1 ∧ A1 + (32 + 1 * 7176) <= ATOP ∧ (A1 + (32 + 1 * 7176) <= AddrU.img_lo ∨ AddrU.img_hi <= A1) ∧ ATOP <= lo ∧ lo + 16384 <= bv_unsigned sp ∧ 140735332483072 <= ATOP ∧ 0 < pv)),
    forall (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m : word),
    forall (m5 m6 : mem),
    forall (MI5 : mem_inv psegs m6),
    forall (ST5 : stk psegs m6 lo (bv_unsigned sp - 32)),
    forall (ZZA5 : rw_cells psegs m6 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (MU5h : hide (munch [(S, S + 7176)] m3 m5)),
    forall (WM5h : hide (wmono psegs m3 m5)),
    forall (LZ : length (zb (7176%nat)) = 7176%nat),
    forall (ZBh : hide (rw_cells psegs m5 S [CB (7176%nat) (zb (7176%nat))])),
    forall (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (Z56m : rw_cells psegs m6 (pv + 56) [C8 (Z_to_bv 64 S)]),
    forall (C0 : rw_cells psegs m6 S [C8 (Z_to_bv 64 pv)]),
    forall (CM : rw_cells psegs m6 (S + 8) [C4 (Z_to_bv 64 16180)]),
    forall (C16 : rw_cells psegs m6 (S + 16) [C8 (Z_to_bv 64 21474836485)]),
    forall (C64 : rw_cells psegs m6 (S + 64) [C8 (Z_to_bv 64 64424509455)]),
    forall (Q12 : rw_cells psegs m6 (S + 12) [C4 z64]),
    forall (Q24 : rw_cells psegs m6 (S + 24) [C8 z64]),
    forall (Q32 : rw_cells psegs m6 (S + 32) [C4 z64]),
    forall (Q48 : rw_cells psegs m6 (S + 48) [C8 z64]),
    forall (Q56 : rw_cells psegs m6 (S + 56) [C8 z64]),
    forall (Q72 : rw_cells psegs m6 (S + 72) [C8 z64]),
    forall (Q80 : rw_cells psegs m6 (S + 80) [C4 z64]),
    forall (Q96 : rw_cells psegs m6 (S + 96) [C8 z64]),
    forall (Q104 : rw_cells psegs m6 (S + 104) [C4 z64]),
    forall (Q120 : rw_cells psegs m6 (S + 120) [C8 z64]),
    forall (Q128 : rw_cells psegs m6 (S + 128) [C8 z64]),
    forall (Q160 : rw_cells psegs m6 (S + 160) [C8 z64]),
    forall (Q7160 : rw_cells psegs m6 (S + 7160) [C8 z64]),
    forall (C88 : rw_cells psegs m6 (S + 88) [C8 z64]),
    forall (Z16m : rw_cells psegs m6 (pv + 16) [C8 z64]),
    forall (Z40m : rw_cells psegs m6 (pv + 40) [C8 z64]),
    forall (Z48m : rw_cells psegs m6 (pv + 48) [C8 z64]),
    forall (Z88m : rw_cells psegs m6 (pv + 88) [C4 z64]),
    forall (Z96m : rw_cells psegs m6 (pv + 96) [C8 z64]),
    forall (ZZF5 : rw_cells psegs m6 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (FR5 : rw_cells psegs m6 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (C16a : rw_cells psegs m6 (S + 16) [C4 (Z_to_bv 64 5)]),
    forall (C16b : rw_cells psegs m6 (S + 20) [C4 (Z_to_bv 64 5)]),
    forall (C64a : rw_cells psegs m6 (S + 64) [C4 (Z_to_bv 64 15)]),
    forall (C64b : rw_cells psegs m6 (S + 68) [C4 (Z_to_bv 64 15)]),
    forall (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32),
    forall (m7 : mem),
    forall (z11 z12 z13 z14 z15 : word),
    forall (MU7 : munch ((bv_unsigned sp + -32 - 32, bv_unsigned sp + -32) :: (S + 68, S + 72) :: H_reset2U.ir_body_W pv S) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (MI7 : mem_inv psegs m7),
    forall (N68 : rw_cells psegs m7 (S + 68) [C4 (Z_to_bv 64 15)]),
    forall (NEW7 : H_ir2RunU.ir_new pv S m7 5 z64),
    forall (ST7 : stk psegs m7 lo (bv_unsigned sp)),
    ∃ (t0'0 t1'0 t2'0 a1 a2 a0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6m) TEmpty) (Some z15) TEmpty) (Some t2m) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some z11) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7m) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0m) (TNode (TNode TEmpty (Some s5) TEmpty) (Some z64) (TNode TEmpty (Some t4m) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6m) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some z12) (TNode TEmpty (Some t3m) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1m) (TNode (TNode TEmpty (Some s6) TEmpty) (Some z14) (TNode TEmpty (Some t5m) TEmpty))))) FR' (ret_pc ra) fc' None m7 (seg_rom psegs) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc (zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) ∧ frm0 fc'0 ∧ sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}) = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}))) ∧ d_alloc_n d <= d_alloc_n (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) <= d_alloc_n d + ZI_TICKS ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}))) ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP pst3 (LB ++ NL ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' ∧ - (2147483648) <= zr_rc (zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK) < 2147483648 ∧ zr_rc (zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK) = Z_OK ∧ Permutation.Permutation (map fst nb) (inf_blks ist1) ∧ ZiRepU.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm (zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) ist1 ∧ is_head ist1 = 0.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 ist1 q1 pst3 ms3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS ARB ZZA3 ZZF3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 ST5 ZZA5 MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM C16 C64 Q12 Q24 Q32 Q48 Q56 Q72 Q80 Q96 Q104 Q120 Q128 Q160 Q7160 C88 Z16m Z40m Z48m Z88m Z96m ZZF5 FR5 C16a C16b C64a C64b SPZ m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 N68 NEW7 ST7.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
        (* ---- the post ---- *)
        unfold hide in ZBh, ERR3h, MU5h, WM5h. unfold RERRNO in ERR3h.
        assert (EI : ist1 = init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) by reflexivity.
        set (L1 := (q1, A1, req_fa 1 7176) : block).
        destruct NEW7 as (N8 & N16 & N24 & N32 & N48 & N56 & N72 & N80 & N96 & N104 & N120 & N128 & N160 & N7160
                          & P16 & P40 & P48 & P88 & P96).
        (* the three steps since the hook (the memset, the init stores, inflateReset) as ONE write set *)
        assert (MU37 : munch [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                              (pv + 96, pv + 104); (S, S + 7176)] m3 m7).
        { eapply munch_trans; [eapply H_ir2RunU.munch_sub; [| exact MU5h]; intros x H; cbn [outside] in H |- *; lia|].
          eapply munch_trans; [eapply H_ir2RunU.munch_sub; [| exact MU6]; intros x H; cbn [outside] in H |- *; lia|].
          eapply H_ir2RunU.munch_sub; [| exact MU7]. intros x H. unfold H_reset2U.ir_body_W. cbn [outside] in H |- *. lia. }
        assert (WM37 : wmono psegs m3 m7) by (eapply wmono_trans; [exact WM5h| eapply wmono_trans; [exact WM6| exact WM7]]).
        (* the write set lies in the grown heap's client blocks (or the frame below sp) *)
        assert (WK37 : Forall (rclient_write_ok (L1 :: LB ++ LBL))
                         [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                          (pv + 96, pv + 104); (S, S + 7176)]).
        { constructor; [left; cbn [fst]; clear - ATL LOSP; lia|].
          do 4 (constructor; [plc PLC|]).
          constructor; [right; right; exists L1; split; [left; reflexivity| unfold L1, req_fa; cbn [blk_addr blk_size fst snd]; clear - ES; lia]|].
          constructor. }
        assert (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7) by (eapply DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU37| exact WM37| exact WK37]).
        assert (AUX7 : rauxv_ok m7 ab).
        { eapply rauxv_ok_frame; [exact AUX3| exact MU37| exact WM37|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB ES RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        assert (ERR7 : rw_cells psegs m7 RERRNO [C4 errv3]) by (unfold RERRNO; tr37 ERR3h MU37 WM37 ARB).
        assert (AEF7 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 (dd_tick d)).
        { destruct AEF3 as (E1 & E2 & E3 & (rst & RL3 & E4)). unfold PAEF_BLOCK, PAEF_EXT in *.
          split; [tr37 E1 MU37 WM37 ARB|]. split; [tr37 E2 MU37 WM37 ARB|]. split; [tr37 E3 MU37 WM37 ARB|].
          exists rst. split; [exact RL3|].
          (*           speed (    ): the 4096-byte extension cell's size stated once, not recomputed by simpl_sizes *)
          match type of E4 with rw_cells _ _ _ ?cs => assert (SZ4 : Z.of_nat (cells_size cs) = 4096) by reflexivity end.
          eapply rw_cells_transport; [exact E4| exact MU37| exact WM37|].
          cbn [disjoint_from]. rewrite !SZ4. clear - ARB. unfold hide in ARB. lia. }
        (* the client addresses the run keeps: off the z_stream, the fresh block and the frames *)
        assert (CLI : forall a, rclient_addr (LB ++ LBL) (bv_unsigned sp) a -> ~ ziiX pv a ->
                        ~ (pv <= a < pv + 112) /\ ~ (A1 <= a < A1 + 7208) /\ ~ (bv_unsigned sp - 80 <= a < bv_unsigned sp)).
        { intros a HC HX. split; [intros H; apply HX; left; exact H|]. split.
          - pose proof (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 (req_fa 1 7176) (bv_unsigned sp) a HP3 HC ltac:(clear - ATL LOSP; lia)) as NF.
            unfold req_fa, HookU.HOOK_HDR in NF. clear - NF. lia.
          - destruct HC as [H|[(H & _)|(b & Hb & Hr)]]; [clear - H; lia| clear - H AL ATL LOSP; lia|].
            pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
            clear - Hr R4 ATL LOSP. lia. }
        assert (RP7 : rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m3 m7).
        { eapply rpres_of_munch'; [exact MU37| exact WM37|]. intros a Ha HC HX. destruct (CLI a HC HX) as (NA1 & NA2 & NA3).
          cbn [outside]. clear - NA1 NA2 NA3 ES. repeat split; try exact I; lia. }
        (* the z_stream's cells at m7 *)
        assert (OPQ7 : rw_cells psegs m7 (pv + 80) [C8 (Z_to_bv 64 0)]).
        { assert (C : rw_cells psegs m3 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_hook ZOP RP3 PLC. tr37 C MU37 WM37 ARB. }
        assert (Y0 : rw_cells psegs m7 pv [C8 (Z_to_bv 64 0)]) by zs_m7 K0 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y8 : rw_cells psegs m7 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_m7 K8 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y24 : rw_cells psegs m7 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_m7 K24 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y32 : rw_cells psegs m7 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_m7 K32 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y104 : rw_cells psegs m7 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_m7 K104 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y56 : rw_cells psegs m7 (pv + 56) [C8 (Z_to_bv 64 S)]) by tr7 Z56m MU7 WM7 ARB.
        assert (Y64 : rw_cells psegs m7 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]) by tr37 ZZA3 MU37 WM37 ARB.
        assert (Y72 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]) by tr37 ZZF3 MU37 WM37 ARB.
        (* isk_wr r7 (pc-inflate): the z_stream's 112 bytes are writable at m7, piece by piece (the padding at 12 / 36 / 92
           carried as the other fresh cells are) *)
        assert (WZ7 : wr_at psegs m7 pv 112).
        { assert (Y12 : rw_cells psegs m7 (pv + 12) [CB 4 (zb 4)]) by zs_m7 K12 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y36 : rw_cells psegs m7 (pv + 36) [CB 4 (zb 4)]) by zs_m7 K36 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y92 : rw_cells psegs m7 (pv + 92) [CB 4 (zb 4)]) by zs_m7 K92 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          apply ZiRepU.wr_at_strm_parts;
            [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 P16)| exact (proj2 Y24)| exact (proj2 Y32)
            | exact (proj2 Y36)| exact (proj2 P40)| exact (proj2 P48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
            | exact (proj2 OPQ7)| exact (proj2 P88)| exact (proj2 Y92)| exact (proj2 P96)| exact (proj2 Y104)]. }
        (* the state struct at m7: the init stores' cells, inflateReset's, and the memset's zeros elsewhere *)
        assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m7 (wa x) = m5 (wa x)).
        { intros x Hx. assert (X0 : 0 <= x < 2^64) by (clear - Hx ES RA1 RA4 AH; lia).
          transitivity (m6 (wa x)).
          - apply MU7. rewrite wa_unsigned by (clear - X0; lia). unfold H_reset2U.ir_body_W. cbn [outside].
            clear - Hx PVS ES RA4 ATL LOSP. repeat split; try exact I; lia.
          - apply MU6. rewrite wa_unsigned by (clear - X0; lia). cbn [outside].
            clear - Hx PVS ES. repeat split; try exact I; lia. }
        assert (C0' : rw_cells psegs m7 S [C8 (Z_to_bv 64 pv)]) by tr7 C0 MU7 WM7 ARB.
        assert (N20 : rw_cells psegs m7 (S + 20) [C4 (Z_to_bv 64 5)]) by tr7 C16b MU7 WM7 ARB.
        assert (N64 : rw_cells psegs m7 (S + 64) [C4 (Z_to_bv 64 15)]) by tr7 C64a MU7 WM7 ARB.
        destruct (init_rep m5 m7 S pv (Z.to_N (d_alloc_n d)) ZBh AG
                    ltac:(clear - ES RA1; lia) ltac:(clear - ES RA4 AH; lia) ltac:(clear - PV0 PVB AH; lia)
                    C0' N8 N16 N20 N24 N32 N48 N56 N64 N68 N72 N80 N96 N104 N120 N128 N160 N7160) as (IS1 & IS2 & IS3).
        assert (WA5 : wr_at psegs m5 S 7176).
        { eapply rw_cells_wr_at; [exact ZBh|]. change (Z.of_nat (cells_size [CB 7176 (zb 7176)])) with 7176. lia. }
        (* the post, conjunct by conjunct *)
        do 16 eexists. exists m7, errv3, [(Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))], [L1].
        split; [reflexivity|]. split; [exact FRM3|].
        split; [rewrite d_alloc_n_sd; reflexivity|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by (clear - AN0 AN1; lia); unfold ZI_TICKS; clear - AN0 AN1; lia|].
        split.
        { intros b0 Hb. cbn [map fst In] in Hb. destruct Hb as [<-|[]]. rewrite d_alloc_n_sd. cbn [zg_tick].
          rewrite m32_small by (clear - AN0 AN1; lia). rewrite Z2N.id by (clear - AN0; lia). clear - AN0 AN1. lia. }
        split; [cbn [map fst]; constructor; [intros []| constructor]|].
        split; [unfold L1; cbn; repeat split|].
        split; [eapply DU.RMalloc_iface.RHEAP_perm; [exact HP7| cbn [app]; apply Permutation.Permutation_middle]|].
        split; [exact SO3|].
        split; [unfold dd_tick in AEF7; exact AEF7|].
        split; [exact MI7|]. split; [exact ST7|]. split; [exact ERR7|]. split; [exact AUX7|].
        split.
        { eapply rpres_trans; [eapply rpres_trans|].
          - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| clear - AL ATL; lia].
            constructor; [right; cbn [fst snd]; clear - LOSP; split; lia|
                          constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; clear - Ha; lia| constructor]].
          - eapply rpres_weaken; [exact RP3| clear - LOSP; lia| auto| intros a Ha; right; exact Ha].
          - exact RP7. }
        cbn [zr_rc zr_strm zret0].
        split; [unfold Z_OK; clear - AN0; lia|]. split; [reflexivity|].
        rewrite EI.
        split; [unfold inf_blks; rewrite init_st_self, init_st_wblk; cbn [map fst oblk]; apply Permutation.Permutation_refl|].
        split; [| apply init_st_head].
        unfold ZiRepU.srep_inf, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x, ZiRepU.srep_inf_x_hz.
        (* the twin is the model's own state: zlib 1.4 zeroes the grant, so neither reads its bytes *)
        exists (init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))). split; [split; [apply seq_init| reflexivity]|].
        exists S, 0, 0. unfold ZiRepU.srep_inf_at, ZiRepU.srep_inf_at_hz.
        split.
        { unfold ZRepU.zsrep, ZRepU.zsrep_hz. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
          split; [exact Y56|]. split; [exact Y64|]. split; [exact Y72|]. split; [exact OPQ7|].
          split; [exact P16|]. split; [exact P40|]. split; [exact P88|]. split; [exact P96|].
          split; [exists 0; split; [reflexivity| exact P48]|].
          split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
                  split; [rewrite Z.add_0_r; exact Y0| split; [exact Y8| split; [exact Y24| split; [exact Y32| exact Y104]]]]|].
          clear - PV0 PV8 PVB AH. repeat match goal with |- _ /\ _ => split end; lia. }
        split; [rewrite init_st_head; exact eq_refl|].
        split; [exact IS1|]. split; [exact IS2|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [exact IS3|].
        split.
        { unfold ZiRepU.isk_blocks, ZiRepU.isk_blocks_hz. rewrite init_st_self, init_st_wblk. split; [| exact eq_refl].
          unfold ZRepU.grant_at, ZRepU.grant_at_hz. exists L1. split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|].
          unfold L1, ZiRepU.IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR, req_fa. cbn [blk_addr blk_size fst snd]. clear - ES. lia. }
        split.
        { unfold ZiRepU.isk_wr. split; [| split; [intros H; exfalso; apply H; reflexivity| exact WZ7]].
          unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE.
          eapply wr_at_transport; [eapply wr_at_transport; [exact WA5| exact WM6]| exact WM7]. }
        split; [unfold ZiRepU.isk_apart, ZiRepU.IS_SIZE, ISLayout.isl_SIZE; split; [exact PVS| intros H; exfalso; apply H; reflexivity]|].
        unfold ZiRepU.isk_inv, ZiRepU.IS_SIZE, ISLayout.isl_SIZE. rewrite init_st_wblk, init_st_wsize.
        split; [clear - ES RA2; lia|].
        split; [clear - ES RA1 RA5; lia|].
        split; [clear - ES RA4 AH; lia|].
        split; [split; intros _; reflexivity|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [left; reflexivity|].
        split; intros H; exfalso; apply H; reflexivity.
  Qed.

  (**           speed (     step 4): the suffix of init__U2 from its STOR seam, a Section lemma of its own (own Qed) *)
  Lemma init__U2_stor :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0 : mem),
    forall (AR : rw_cells psegs m0 PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC : rw_cells psegs m0 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
    forall (EL : rw_cells psegs m0 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (EXT : rw_cells psegs m0 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m0),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (PLC : (∃ b : block, In b (LB ++ LBL) ∧ blk_addr b <= pv ∧ pv + 112 <= blk_addr b + blk_size b) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab),
    forall (PVAB : pv + 112 <= ab),
    forall (PVB : pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv),
    forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64]),
    forall (K0 : rw_cells psegs m pv [C8 z64]),
    forall (K8 : rw_cells psegs m (pv + 8) [C4 z64]),
    forall (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)]),
    forall (K16 : rw_cells psegs m (pv + 16) [C8 z64]),
    forall (K24 : rw_cells psegs m (pv + 24) [C8 z64]),
    forall (K32 : rw_cells psegs m (pv + 32) [C4 z64]),
    forall (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)]),
    forall (K40 : rw_cells psegs m (pv + 40) [C8 z64]),
    forall (K56 : rw_cells psegs m (pv + 56) [C8 z64]),
    forall (K88 : rw_cells psegs m (pv + 88) [C4 z64]),
    forall (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)]),
    forall (K96 : rw_cells psegs m (pv + 96) [C8 z64]),
    forall (K104 : rw_cells psegs m (pv + 104) [C8 z64]),
    forall (ERRh : rw_cells psegs m RERRNO [C4 errv]),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64]),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32),
    forall (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]),
    forall (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]),
    forall (HP0 : RHEAP st (LB ++ LBL) m0),
    forall (AUX0 : rauxv_ok m0 ab),
    forall (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    let ist1 : inflate_state := init_st (λ _ : Z, 0) (Z.to_N (d_alloc_n d)) in
    forall (q1 : bptr),
    forall (pst3 : PState),
    forall (ms3 : machine_state),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR' : bvmap 5 word),
    forall (fc' : bv 32),
    forall (m3 : mem),
    forall (errv3 : word),
    forall (A1 : Z),
    forall (FRM3 : frm0 fc'),
    forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3),
    forall (SO3 : ps_so pst3 = ps_so st),
    forall (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
    forall (body1 : list byte),
    forall (S : Z),
    forall (ES : S = A1 + 32),
    forall (BODY1 : rw_cells psegs m3 S [CB (7176%nat) body1]),
    forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d)),
    forall (MI3 : mem_inv psegs m3),
    forall (ST3 : stk psegs m3 lo (bv_unsigned sp - 32)),
    forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3]),
    forall (AUX3 : rauxv_ok m3 ab),
    forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3),
    forall (RA1 : 0 < A1),
    forall (RA2 : A1 mod 16 = 0),
    forall (RA3 : 0 <= 32 + 1 * 7176),
    forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
    forall (RA5 : A1 + (32 + 1 * 7176) <= AddrU.img_lo ∨ AddrU.img_hi <= A1),
    forall (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])),
    forall (PVS : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (ARB : hide ((pv + 112 <= S ∨ S + 7176 <= pv) ∧ (pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv) ∧ S = A1 + 32 ∧ 0 < A1 ∧ A1 + (32 + 1 * 7176) <= ATOP ∧ (A1 + (32 + 1 * 7176) <= AddrU.img_lo ∨ AddrU.img_hi <= A1) ∧ ATOP <= lo ∧ lo + 16384 <= bv_unsigned sp ∧ 140735332483072 <= ATOP ∧ 0 < pv)),
    forall (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m : word),
    forall (m5 : mem),
    forall (MI5 : mem_inv psegs m5),
    forall (ST5 : stk psegs m5 lo (bv_unsigned sp - 32)),
    forall (Z56m : rw_cells psegs m5 (pv + 56) [C8 z64]),
    forall (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (MU5h : hide (munch [(S, S + 7176)] m3 m5)),
    forall (WM5h : hide (wmono psegs m3 m5)),
    forall (LZ : length (zb (7176%nat)) = 7176%nat),
    forall (ZBh : hide (rw_cells psegs m5 S [CB (7176%nat) (zb (7176%nat))])),
    forall (C0 : rw_cells psegs m5 S [C8 z64]),
    forall (CM : rw_cells psegs m5 (S + 8) [C4 z64]),
    forall (C16 : rw_cells psegs m5 (S + 16) [C8 z64]),
    forall (C64 : rw_cells psegs m5 (S + 64) [C8 z64]),
    forall (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5 m5),
    forall (WM6 : wmono psegs m5 m5),
    forall (UNT : hide (rw_cells psegs m5 (S + 12) [C4 z64] ∧ rw_cells psegs m5 (S + 24) [C8 z64] ∧ rw_cells psegs m5 (S + 32) [C4 z64] ∧ rw_cells psegs m5 (S + 48) [C8 z64] ∧ rw_cells psegs m5 (S + 56) [C8 z64] ∧ rw_cells psegs m5 (S + 72) [C8 z64] ∧ rw_cells psegs m5 (S + 80) [C4 z64] ∧ rw_cells psegs m5 (S + 96) [C8 z64] ∧ rw_cells psegs m5 (S + 104) [C4 z64] ∧ rw_cells psegs m5 (S + 120) [C8 z64] ∧ rw_cells psegs m5 (S + 128) [C8 z64] ∧ rw_cells psegs m5 (S + 160) [C8 z64] ∧ rw_cells psegs m5 (S + 7160) [C8 z64] ∧ rw_cells psegs m5 (S + 88) [C8 z64] ∧ rw_cells psegs m5 (pv + 16) [C8 z64] ∧ rw_cells psegs m5 (pv + 40) [C8 z64] ∧ rw_cells psegs m5 (pv + 48) [C8 z64] ∧ rw_cells psegs m5 (pv + 88) [C4 z64] ∧ rw_cells psegs m5 (pv + 96) [C8 z64] ∧ rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))] ∧ rw_cells psegs m5 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])),
    evt psegs (λ ms' : machine_state, implM psegs (match (Some q1, d).1 with | Some p => modify (λ d0 : DS, sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (λ (pr : () * DS) (s' : PState) (ms'0 : machine_state), implM psegs ((modify (λ d0 : DS, sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (λ (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state), let '(os, zr, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2 a0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' ∧ - (2147483648) <= zr_rc zr < 2147483648 ∧ match os with | Some ist => zr_rc zr = Z_OK ∧ Permutation.Permutation (map fst nb) (inf_blks ist) ∧ ZiRepU.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist ∧ is_head ist = 0 | None => zr_rc zr ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rw_cells psegs m' pv fresh_zstream_cells' ∧ ∃ ma : Z, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma ∧ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 7176) (Z_to_bv 64 S) a1m a2m a3m a4m a5m a6m a7m (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x80)%Z))) fc' None m5 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 ist1 q1 pst3 ms3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS ARB ZZA3 ZZF3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MI5 ST5 Z56m ZZA5 MU5h WM5h LZ ZBh C0 CM C16 C64 MU6 WM6 UNT.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
      (* and a0,s0,7 ; sd s0,56(s2) ; bnez a0 (UBSan: the state is 8-aligned) *)
      zstep. zstep. zstep.
      first [br_f_by BA2 ltac:(apply BA2; apply land7_mod8; clear - ES RA1 RA2 RA3 RA4 RA5; lia); try clear BA2 | idtac].
      (* mv a1,s2 ; ld a0,64(s2) ; lui ; add ; sd s2,0(s0) ; sw a2,8(s0) ; beqz a0 (zalloc is set: the inlined
         inflateStateCheck passes) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. bf B8.
      (* li a0,5 ; li a2,15 ; sll ; sll ; add ; add ; sd a0,16(s0) (wrap, reqwrap := 5) ; sd a2,64(s0) (reqbits,
         wbits := 15) ; mv a0,a1 ; jal inflateReset *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      match type of MU6 with munch _ _ ?mm => rename mm into m6 end.
      (*           speed: the hidden cells, back at m6 under their names (one munch, clear-before-lia) *)
      unfold hide in UNT.
      destruct UNT as (Q12 & Q24 & Q32 & Q48 & Q56 & Q72 & Q80 & Q96 & Q104 & Q120 & Q128 & Q160 & Q7160 & C88 & Z16m & Z40m
                       & Z48m & Z88m & Z96m & ZZF5 & FR5).
      mv6 Q12 MU6 WM6 ARB. mv6 Q24 MU6 WM6 ARB. mv6 Q32 MU6 WM6 ARB. mv6 Q48 MU6 WM6 ARB. mv6 Q56 MU6 WM6 ARB.
      mv6 Q72 MU6 WM6 ARB. mv6 Q80 MU6 WM6 ARB. mv6 Q96 MU6 WM6 ARB. mv6 Q104 MU6 WM6 ARB. mv6 Q120 MU6 WM6 ARB.
      mv6 Q128 MU6 WM6 ARB. mv6 Q160 MU6 WM6 ARB. mv6 Q7160 MU6 WM6 ARB. mv6 C88 MU6 WM6 ARB. mv6 Z16m MU6 WM6 ARB.
      mv6 Z40m MU6 WM6 ARB. mv6 Z48m MU6 WM6 ARB. mv6 Z88m MU6 WM6 ARB. mv6 Z96m MU6 WM6 ARB. mv6 ZZF5 MU6 WM6 ARB.
      mv6 FR5 MU6 WM6 ARB.
      (* the two 8-byte stores as their int halves *)
      first [ match type of C16 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] => pose proof (ZiResetU.rw_cells_split8 _ _ v C16) as H16 end
            | match type of C16 with ?T => idtac "INIT-C16" T end; fail ].
      apply rw_cells_cons2 in H16. destruct H16 as (C16a & C16b).
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C16b. replace (S + 16 + 4) with (S + 20) in C16b by lia.
      apply (c4_low _ _ _ 5) in C16a; [| reflexivity]. apply (c4_low _ _ _ 5) in C16b; [| reflexivity].
      first [ match type of C64 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] => pose proof (ZiResetU.rw_cells_split8 _ _ v C64) as H64 end
            | match type of C64 with ?T => idtac "INIT-C64" T end; fail ].
      apply rw_cells_cons2 in H64. destruct H64 as (C64a & C64b).
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C64b. replace (S + 64 + 4) with (S + 68) in C64b by lia.
      apply (c4_low _ _ _ 15) in C64a; [| reflexivity]. apply (c4_low _ _ _ 15) in C64b; [| reflexivity].
      (* inflateReset:        's run re-cut on the 1.4 code (H_ir2RunU.ir_run_keep): reqbits = wbits, nothing freed *)
      assert (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
      eapply (H_ir2RunU.ir_run_keep FR' fc' (bv_unsigned sp + -32) lo pv S
                ltac:(clear - LOSP; lia) ltac:(clear - SPAB AB; lia) ltac:(clear - PV0 PV8 PVB AH; lia)
                ltac:(clear - ES RA1 RA2 RA4 AH; lia) ltac:(clear - PVB ATL; lia) ltac:(clear - ES RA4 ATL; lia)
                ltac:(clear - AL ATL; lia) ltac:(clear - ES RA5; lia) ltac:(clear - PVB; lia) PVS)
        with (W := 0) (rb := 15) (wbits := 15) (rqw := 5) (za := (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z))) (zf := (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z))) (mode := 16180)
             (p96 := Z_to_bv 64 0).
      + unfold H_reset2U.ir2_pre. rewrite SPZ.
        split; [exact ST5|]. split; [exact MI5|]. split; [exact Z56m|]. split; [exact ZZA5|]. split; [exact ZZF5|].
        split; [apply (proj2 (rw_cells_cons2 _ _ _ _ _)); split; [exact C0| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; exact CM]|].
        lia.
      + exact C16b.
      + exact C64a.
      + exact C64b.
      + exact C88.
      + lia.
      + lia.
      + lia.
      + lia.
      + intros (NE & _). apply NE. reflexivity.
      + exists (Z_to_bv 64 5). exact C16a.
      + unfold H_ir2RunU.ir_old.
        split.
        { apply (cells8_c8 _ _ [C4 (Z_to_bv 64 16180); C4 (Z_to_bv 64 0)]); [| reflexivity].
          apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact CM|].
          cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (S + 8 + 4) with (S + 12) by lia. exact Q12. }
        split; [eexists; exact Q24|]. split; [eexists; exact Q32|]. split; [eexists; exact Q48|].
        split; [eexists; exact Q56|]. split; [eexists; exact Q72|]. split; [eexists; exact Q80|].
        split; [eexists; exact Q96|]. split; [eexists; exact Q104|]. split; [eexists; exact Q120|].
        split; [eexists; exact Q128|]. split; [eexists; exact Q160|]. split; [eexists; exact Q7160|].
        split; [eexists; exact Z16m|]. split; [eexists; exact Z40m|]. split; [eexists; exact Z48m|].
        split; [eexists; exact Z88m| exact Z96m].
      + intros m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7.
        match type of FR5 with rw_cells _ _ ?A ?cs => assert (FR7 : rw_cells psegs m7 A cs) by tr7 FR5 MU7 WM7 ARB end.
        apply implM_prefix'.
        replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0xd0)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0xd0)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        (* beqz a0 (taken) ; li a3,0 ; mv a0,a3 ; ld ra / s0 / s1 / s2 ; addi sp ; ret *)
        zstep. bt B9. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR7 ST7 (bv_unsigned sp). zstep. zstep.
        apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done.
        exact (init__U2_post d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 q1 pst3 ms3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS ARB ZZA3 ZZF3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 ST5 ZZA5 MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM C16 C64 Q12 Q24 Q32 Q48 Q56 Q72 Q80 Q96 Q104 Q120 Q128 Q160 Q7160 C88 Z16m Z40m Z48m Z88m Z96m ZZF5 FR5 C16a C16b C64a C64b SPZ m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 N68 NEW7 ST7).
  Qed.

  (**           speed (     step 4): the suffix of init__U2 from its GRA seam, a Section lemma of its own (own Qed) *)
  Lemma init__U2_gra :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0 : mem),
    forall (AR : rw_cells psegs m0 PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC : rw_cells psegs m0 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
    forall (EL : rw_cells psegs m0 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (EXT : rw_cells psegs m0 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m0),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (PLC : (∃ b : block, In b (LB ++ LBL) ∧ blk_addr b <= pv ∧ pv + 112 <= blk_addr b + blk_size b) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab),
    forall (PVAB : pv + 112 <= ab),
    forall (PVB : pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv),
    forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64]),
    forall (ZKh : hide (rw_cells psegs m pv [C8 z64] ∧ rw_cells psegs m (pv + 8) [C4 z64] ∧ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 16) [C8 z64] ∧ rw_cells psegs m (pv + 24) [C8 z64] ∧ rw_cells psegs m (pv + 32) [C4 z64] ∧ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 40) [C8 z64] ∧ rw_cells psegs m (pv + 56) [C8 z64] ∧ rw_cells psegs m (pv + 88) [C4 z64] ∧ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 96) [C8 z64] ∧ rw_cells psegs m (pv + 104) [C8 z64])),
    forall (ERRh : rw_cells psegs m RERRNO [C4 errv]),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (FR0 : rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64]),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32),
    forall (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]),
    forall (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]),
    forall (HP0 : RHEAP st (LB ++ LBL) m0),
    forall (AUX0 : rauxv_ok m0 ab),
    forall (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    evt psegs (λ ms' : machine_state, implM psegs (match Prog.mbind (Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) (λ p : option (Prog.blk * (Z → Z)) * zghost, match p.1 with | Some (b, _) => λ s : zghost, Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (λ _ : Z, 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) DEF_WBITS s) (λ p1 : inflate_state * zstrm * Z * zghost, (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then λ s13 : zghost, Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (λ p3 : () * zghost, ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(os, zr, d') := r in ∃ (t0' t1' t2' a1 a2 a0 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a0) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' ∧ - (2147483648) <= zr_rc zr < 2147483648 ∧ match os with | Some ist => zr_rc zr = Z_OK ∧ Permutation.Permutation (map fst nb) (inf_blks ist) ∧ ZiRepU.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist ∧ is_head ist = 0 | None => zr_rc zr ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rw_cells psegs m' pv fresh_zstream_cells' ∧ ∃ ma : Z, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma ∧ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP ZKh ERRh MU WM ST junk FR0 Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1.
    pose proof (@ATOP_lo rc) as AL.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
      cbn [Prog.mbind fst snd].
      rewrite ir2_init_m by reflexivity.
      cbn [Prog.mbind fst snd].
      (* inflateReset's result by reset_init, over the model's ZERO oracle (zlib 1.4's zmemzero) *)
      match goal with |- context [Inflate.inflateReset ivar_16 ?s0 ?z0] =>
        change (Inflate.inflateReset ivar_16 s0 z0)
          with (Inflate.inflateReset ivar_16 (init_pre (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) (zs_set_msg MSG_NULL zstrm0))
      end.
      rewrite reset_init.
      set (ist1 := init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))).
      cbn [negb Z.eqb Z_OK ZIface.sret].
      apply evt_done. cbn [rev app zg_log replayD].
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                  & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* the grant: its block, the state struct S = A1 + 32 and its 7176 junk bytes *)
      pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
      unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
      unfold HOOK_HDR in *.
      change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
      assert (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])) by exact ERR3.
      (* the new block lies apart from the z_stream's block (a client block of the old heap) *)
      assert (PVS : pv + 112 <= A1 + 32 \/ A1 + 32 + 7176 <= pv).
      { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
        apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 _ (bv_unsigned sp) a HP3); [| lia| unfold req_fa; lia].
        plc PLC. }
      remember (A1 + 32) as S eqn:ES.
      pose proof (@ATOP_hi rc) as AH.
      (* the placement facts, hidden: the context's other lia calls do not split their disjunctions *)
      pose proof (conj PVS (conj PVB (conj ES (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0))))))))) as ARB0.
      match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      (* the z_stream's cells the walk reads and inflateReset overwrites, at m3 *)
      assert (K56' : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM.
      assert (Z56 : rw_cells psegs m3 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_over_hook K56' RP3 PLC. clear K56'.
      assert (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]) by zs_over_hook ZZA RP3 PLC.
      assert (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]) by zs_over_hook ZZF RP3 PLC.
      assert (K16' : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM.
      assert (Z16 : rw_cells psegs m3 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_over_hook K16' RP3 PLC. clear K16'.
      assert (K40' : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM.
      assert (Z40 : rw_cells psegs m3 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_over_hook K40' RP3 PLC. clear K40'.
      assert (Z48' : rw_cells psegs m3 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hook Z48 RP3 PLC.
      assert (K88' : rw_cells psegs m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM.
      assert (Z88 : rw_cells psegs m3 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_over_hook K88' RP3 PLC. clear K88'.
      assert (K96' : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM.
      assert (Z96 : rw_cells psegs m3 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_over_hook K96' RP3 PLC. clear K96'.
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m3 A cs)
          by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* beqz a0 ; mv s0,a0 ; li a1,0 ; mv a2,s1 ; jal memset (zlib 1.4's zmemzero of the whole state) *)
      zstep. bf B7. zstep. zstep. zstep. zstep.
      eapply memset_Z0 with (D := S) (n := 7176) (junk := body1);
        [clear - ES RA1; lia| clear - ES RA4 AH; lia| lia| exact BODY1| exact MI3|].
      intros t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* what the walk needs across the memset: the frame, the stack, the z_stream's cells *)
      match type of FR1 with rw_cells _ _ ?A ?cs => assert (FR5 : rw_cells psegs m5 A cs) by tr5 FR1 MU5 WM5 ARB end.
      assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 32)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5|]. cbn. clear - ARB. unfold hide in ARB. lia. }
      assert (Z56m : rw_cells psegs m5 (pv + 56) [C8 (Z_to_bv 64 0)]) by tr5 Z56 MU5 WM5 ARB.
      assert (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]) by tr5 ZZA3 MU5 WM5 ARB.
      assert (ZZF5 : rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]) by tr5 ZZF3 MU5 WM5 ARB.
      assert (Z16m : rw_cells psegs m5 (pv + 16) [C8 (Z_to_bv 64 0)]) by tr5 Z16 MU5 WM5 ARB.
      assert (Z40m : rw_cells psegs m5 (pv + 40) [C8 (Z_to_bv 64 0)]) by tr5 Z40 MU5 WM5 ARB.
      assert (Z48m : rw_cells psegs m5 (pv + 48) [C8 (Z_to_bv 64 0)]) by tr5 Z48' MU5 WM5 ARB.
      assert (Z88m : rw_cells psegs m5 (pv + 88) [C4 (Z_to_bv 64 0)]) by tr5 Z88 MU5 WM5 ARB.
      assert (Z96m : rw_cells psegs m5 (pv + 96) [C8 (Z_to_bv 64 0)]) by tr5 Z96 MU5 WM5 ARB.
      clear FR1 Z56 Z16 Z40 Z48' Z88 Z96.
      (* the memset's own facts, hidden from the stepper: it is to find one munch / wmono ending at m5 *)
      assert (MU5h : hide (munch [(S, S + 7176)] m3 m5)) by exact MU5.
      assert (WM5h : hide (wmono psegs m3 m5)) by exact WM5. clear MU5 WM5.
      (* the zero block, and the cells of it the walk stores into or inflateReset overwrites *)
      change (Z.to_nat 7176) with 7176%nat in ZB. change (repeat (Z_to_bv 8 0) 7176) with (zb 7176) in ZB.
      assert (LZ : length (zb 7176) = 7176%nat) by (unfold zb; apply repeat_length).
      assert (ZBl : rw_cells psegs m5 S [CB (length (zb 7176)) (zb 7176)]) by (rewrite LZ; exact ZB).
      assert (ZBh : hide (rw_cells psegs m5 S [CB 7176 (zb 7176)])) by exact ZB. clear ZB.
      zc8 ZBl LZ S 0%nat C0. rewrite Z.add_0_r in C0.
      zc4 ZBl LZ S 8%nat CM. zc4 ZBl LZ S 12%nat Q12. zc8 ZBl LZ S 16%nat C16.
      zc8 ZBl LZ S 24%nat Q24. zc4 ZBl LZ S 32%nat Q32. zc8 ZBl LZ S 48%nat Q48. zc8 ZBl LZ S 56%nat Q56.
      zc8 ZBl LZ S 64%nat C64. zc8 ZBl LZ S 72%nat Q72. zc4 ZBl LZ S 80%nat Q80. zc8 ZBl LZ S 88%nat C88.
      zc8 ZBl LZ S 96%nat Q96. zc4 ZBl LZ S 104%nat Q104. zc8 ZBl LZ S 120%nat Q120. zc8 ZBl LZ S 128%nat Q128.
      zc8 ZBl LZ S 160%nat Q160. zc8 ZBl LZ S 7160%nat Q7160.
      clear ZBl.
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5) as MU6.
      pose proof (wmono_refl psegs m5) as WM6.
      (*           speed (    ): the cells the five stores below neither read nor write, hidden from the stepper across them
         (it carries every visible cell over each store: 4 s u a store), and carried to m6 after the stretch by MU6 *)
      pose proof (conj Q12 (conj Q24 (conj Q32 (conj Q48 (conj Q56 (conj Q72 (conj Q80 (conj Q96 (conj Q104 (conj Q120
                  (conj Q128 (conj Q160 (conj Q7160 (conj C88 (conj Z16m (conj Z40m (conj Z48m (conj Z88m (conj Z96m
                  (conj ZZF5 FR5)))))))))))))))))))) as UNT0.
      match type of UNT0 with ?T => assert (UNT : hide T) by exact UNT0 end.
      clear UNT0 Q12 Q24 Q32 Q48 Q56 Q72 Q80 Q96 Q104 Q120 Q128 Q160 Q7160 C88 Z16m Z40m Z48m Z88m Z96m ZZF5 FR5.
      exact (init__U2_stor d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 q1 pst3 ms3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS ARB ZZA3 ZZF3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MI5 ST5 Z56m ZZA5 MU5h WM5h LZ ZBh C0 CM C16 C64 MU6 WM6 UNT).
  Qed.

  (**           speed (     step 4): the refused-zalloc branch of init__U2 (Z_MEM_ERROR), a Section lemma of its own (own Qed) *)
  Lemma init__U2_ref :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0 : mem),
    forall (AR : rw_cells psegs m0 PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC : rw_cells psegs m0 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
    forall (EL : rw_cells psegs m0 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (EXT : rw_cells psegs m0 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m0),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (PLC : (∃ b : block, In b (LB ++ LBL) ∧ blk_addr b <= pv ∧ pv + 112 <= blk_addr b + blk_size b) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab),
    forall (PVAB : pv + 112 <= ab),
    forall (PVB : pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv),
    forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64]),
    forall (ZKh : hide (rw_cells psegs m pv [C8 z64] ∧ rw_cells psegs m (pv + 8) [C4 z64] ∧ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 16) [C8 z64] ∧ rw_cells psegs m (pv + 24) [C8 z64] ∧ rw_cells psegs m (pv + 32) [C4 z64] ∧ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 40) [C8 z64] ∧ rw_cells psegs m (pv + 56) [C8 z64] ∧ rw_cells psegs m (pv + 88) [C4 z64] ∧ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 96) [C8 z64] ∧ rw_cells psegs m (pv + 104) [C8 z64])),
    forall (ERRh : rw_cells psegs m RERRNO [C4 errv]),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (FR0 : rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64]),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32),
    forall (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]),
    forall (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]),
    forall (HP0 : RHEAP st (LB ++ LBL) m0),
    forall (AUX0 : rauxv_ok m0 ab),
    forall (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    evt psegs (λ ms' : machine_state, implM psegs (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (d_alloc_n d)] |})) (λ p : option (Prog.blk * (Z → Z)) * zghost, match p.1 with | Some (b, _) => λ s : zghost, Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (λ _ : Z, 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) DEF_WBITS s) (λ p1 : inflate_state * zstrm * Z * zghost, (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then λ s13 : zghost, Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (λ p3 : () * zghost, ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(os, zr, d') := r in ∃ (t0' t1' t2' a1 a2 a0 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a0) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' ∧ - (2147483648) <= zr_rc zr < 2147483648 ∧ match os with | Some ist => zr_rc zr = Z_OK ∧ Permutation.Permutation (map fst nb) (inf_blks ist) ∧ ZiRepU.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist ∧ is_head ist = 0 | None => zr_rc zr ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rw_cells psegs m' pv fresh_zstream_cells' ∧ ∃ ma : Z, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma ∧ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP ZKh ERRh MU WM ST junk FR0 Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1.
    pose proof (@ATOP_lo rc) as AL.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
      cbn [Prog.mbind fst snd].
      eapply evt_cut.
      { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                            & E1 & FRM' & HP' & ALLOCINJ' & MI' & ST' & ERR' & AUX' & RP').
      subst ms1. rewrite USP in RP', ST'.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m2 A cs)
          by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* beqz a0 (taken) ; li s0,-4 ; j ; mv a0,s0 ; ld ra / s0 / s1 / s2 ; addi sp ; ret *)
      zstep. bt B6. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST' (bv_unsigned sp). zstep. zstep.
      apply evt_done.
      cbn [rev app zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      (* the z_stream at m2: fresh as it was, msg = 0 *)
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      assert (FRESH2 : rw_cells psegs m2 pv fresh_zstream_cells').
      { unfold U_FA_ZALLOC_HOOK'', U_FA_ZFREE_HOOK''.
        apply fresh_join.
        - assert (C : rw_cells psegs m0 pv [C8 (Z_to_bv 64 0)]) by zs_to_m0 K0 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K8 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 12) [CB 4 (zb 4)]) by zs_to_m0 K12 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K24 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K32 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 36) [CB 4 (zb 4)]) by zs_to_m0 K36 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM. zs_over_hook C RP' PLC.
        - zs_over_hook Z48 RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM. zs_over_hook C RP' PLC.
        - zs_over_hook ZZA RP' PLC.
        - zs_over_hook ZZF RP' PLC.
        - zs_over_hook ZOP RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 92) [CB 4 (zb 4)]) by zs_to_m0 K92 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K104 MU WM. zs_over_hook C RP' PLC. }
      assert (MSG2 : rw_cells psegs m2 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hook Z48 RP' PLC.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM'|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZI_TICKS; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP'|].
      split; [reflexivity|].
      split; [unfold dd_tick in ALLOCINJ'; exact ALLOCINJ'|].
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
          constructor; [right; cbn [fst snd]; split; lia| constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; lia| constructor]].
        - eapply rpres_weaken; [exact RP'| lia| auto| intros a Ha; right; exact Ha]. }
      cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm]. split; [unfold Z_MEM_ERROR; lia|].
      split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact FRESH2|].
      exists 0. split; [reflexivity| exact MSG2].
  Qed.

  Theorem init__U2 : inflateInit__stmtU2.
  Proof.
    unfold inflateInit__stmtU2. intros until errv.
    intros HP LBL0 ALLOCINJ ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB.
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    unfold ZI_STACK_U in LOSP. unfold ZI_TICKS in AN1. unfold ZSTRM_SIZE', U_ZLIB_VERSION_STR', U_INFLATEINIT_ in *.
    (* the z_stream's block: off the image, below ATOP *)
    rename PVBLK into PLC.
    assert (PVB : (pv + 112 <= ATOP /\ (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv))
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrU.img_hi <= pv /\ ATOP <= pv)).
    { destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)]; [left| right; lia].
      pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP PBin) as (QB0 & QB1 & QB2 & QB3 & QB4). lia. }
    destruct (fresh_split m pv ZSF) as (Z0 & Z8 & Z12 & Z16 & Z24 & Z32 & Z36 & Z40 & Z48 & Z56 & ZZA & ZZF & ZOP & Z88 & Z92 & Z96 & Z104).
    clear ZSF.
    (* the cells the prologue only keeps, hidden from the stepper *)
    assert (ZKh : hide (rw_cells psegs m pv [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)])) by (unfold hide; tauto).
    clear Z0 Z8 Z12 Z16 Z24 Z32 Z36 Z40 Z56 Z88 Z92 Z96 Z104.
    assert (ERRh : hide (rw_cells psegs m RERRNO [C4 errv])) by exact ERR. clear ERR.
    unfold U_FA_ZALLOC_HOOK'', U_FA_ZFREE_HOOK'' in *.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    unfold zliftD. apply implM_getD'. unfold Inflate.inflateInit2_m.
    apply implM_prefix'.
    (* addi sp,sp,-32 ; sd ra / s0 / s1 / s2 *)
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    (* li a3,-6 ; beqz a1 ; li a4,112 ; bne a2,a4 ; lbu a1,0(a1) ; li a2,49 ; bne a1,a2 ; beqz a0 ; andi a1,a0,7 ;
       bnez a1 (UBSan: strm is 8-aligned) *)
    zstep. zstep. bf B0. zstep. zstep. bf B1. zstep. zstep. zstep. bf B2. zstep. bf B3.
    zstep. zstep. first [br_f_by BA ltac:(apply BA; apply land7_mod8; first [solve [clear - PV8 PV0 PVB; lia]| lia]); try clear BA | idtac].
    (* ld a3 = zalloc ; sd zero,48(a0) ; beqz a3 ; ld a1 = zfree ; beqz a1 ; mv s2,a0 ; ld a0 = opaque ; lui ;
       addw s1 (= 7176, kept for the memset) ; li a1,1 ; mv a2,s1 ; jalr a3 (the zalloc hook; ra = + 0x6c) *)
    zstep. zstep. zstep. bf B4. zstep. zstep. bf B5. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* the hook's PRE at m0 *)
    (*           speed (     step 3): the prologue's arithmetic over the few facts it uses, the full lia as fallback *)
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by (first [solve [clear - LOSP ATL AL SPAB AB; lia]| lia]); clear; lia).
    unfold hide in ERRh.
    assert (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; unfold RERRNO; simpl_sizes;
        first [solve [clear - LOSP ATL AL PVB; lia]| lia]]. }
    assert (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]).
    { constructor; [left; cbn [fst]; first [solve [clear - LOSP ATL; lia]| lia]| constructor; [| constructor]].
      plc PLC. }
    assert (HP0 : RHEAP st (LB ++ LBL) m0) by (eapply DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| exact WOKS]).
    assert (AUX0 : rauxv_ok m0 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; first [solve [clear - LOSP ATL AL PVB SPAB AB; lia]| lia]|
                    constructor; [cbn [fst snd]; first [solve [clear - LOSP ATL AL PVB SPAB AB; lia]| lia]| constructor]]. }
    assert (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab).
    { unfold hook_preR. rewrite USP.
      split; [exact HP0|].
      split; [unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT]|].
      split; [exact ERR0|]. split; [exact AUX0|]. split; [exact MI|].
      split; [match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 32) with h by (clear; lia); exact ST end|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_U; first [solve [clear - LOSP; lia]| lia]|].
      split; [first [solve [clear - SPAB LOSP; lia]| lia]|]. split; [exact AB|].
      split; [first [solve [clear - SP16; lia]| lia]|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [first [solve [clear - AN1 AN0; lia]| lia]|]. exact CFG. }
    unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
    destruct (allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
    - (* the state's zalloc is refused: Z_MEM_ERROR *)
      exact (init__U2_ref d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP ZKh ERRh MU WM ST junk FR0 Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1).
    - (* the state's zalloc is granted *)
      exact (init__U2_gra d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP ZKh ERRh MU WM ST junk FR0 Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1).
  Qed.
End InitU.

(** the hook steps from malloc's contract (pc-inflate's HookRawPProof), as ZiSetdictPProof discharges them *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.

  Theorem init__U2_ok : inflateInit__stmtU2.
  Proof. exact (init__U2 HookRawUProof.zalloc_hook_denied_ok (HookRawUProof.zalloc_hook_granted_ok MALLOC)). Qed.

  (** the record field's own statement (ZI2_U's zi2_init_), at the concrete representation, by conversion *)
  Theorem init__U_ok : ZiStmt2DU.inflateInit__stmtU ZiRepU.srep_inf.
  Proof. exact init__U2_ok. Qed.
End Discharge.
