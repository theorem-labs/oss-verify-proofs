(*                      (                     ): r2 port (ASan pin) of         D17b/DUA/Zc/ZcIInitKitA.v (replay 0) by           's relabel_a1 + repath_a1; no hand rule. Names and statements are kept otherwise. *)
(*         (ZC on ASan, ITEM 4 piece 2;           item 2): the kit of inflateInit_ at the zc hooks
   (ZcHkStmtIA.inflateInit__zcA), over just the facts each clause reads, after           's A_i1wPostA:
   - the unwinder chain: its length bound, and its anchor lowered below the first frame (malloc's walk starts at
     inflateInit_'s sp - 112, the statement's chain at its caller's sp);
   - the z_stream as uncompress2 leaves it (ZcHkStmtIA.ziz_strm0A), field by field, the junk fields as cells of
     unknown value (unit-d's DU ZiInitZcU.zc_split / dt_cell, over DAImg);
   - three clauses of the post on Z_OK: the stack's shadow over IIZ_STACK_A, the caller's kept client addresses off
     iizX, and the stream's representation at HKA_ZC. NEW.
   zlib 1.4 (                         ): the three clauses are 1.4's (iiz_stk4A, iiz_keep4A, iiz_srep4A, after s3's
   A_i2wA at hdr 0): after the grant come inflateInit2_'s memset and set-up (A_i2Stmt.ai2A_zaS, store set zaSW) and
   inflateReset (A_irStmt.airA, store set irW); the stream is the model's, data_type 0 (ZcHkStmtIA r5). The 1.3.1
   clauses (iiz_stkA, iiz_keepA, iiz_srepA over A_i1wPostA's write set) are gone with that code. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier InflateIeqApi.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge Mem PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_zallocA A_sitesA ZLiftSplitA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_ir2Stmt A_i2Stmt A_hookStmt A_irStmt A_iinitStmt A_hookF A_i2ModelA A_initRepA ZiInitCellA A_i2wStmt A_i2wKeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtA ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zc Require ZcU2DtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_i2wKitA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** close a cell goal with a fact at the same address, up to arithmetic *)
Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.
(** a cell carried across a store it misses, with a shadow range in the store *)
Local Ltac tr4 X m' MU WM := match type of X with rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_4" in
  assert (Y : rw_cells sg m' a cs)
    by (eapply rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [disjoint_from fst snd cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK;
          rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; Z.div_mod_to_equations; lia]) end.
(** an address off every range of a store *)
Local Ltac outK := cbn [outside fst snd]; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK;
             rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; Z.div_mod_to_equations; lia.

(** one cell off the head of a cell run; the rest stays under the run's name, at address a *)
Local Ltac ung H F a :=
  apply unglueA in H; destruct H as [F H]; cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by lia] end.

(** ** the unwinder chain *)
Lemma uchain_lenA : forall (m : mem) top pc prev frame k tr,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain m top pc prev frame k tr -> (length tr <= k)%nat.
Proof.
  intros m top pc prev frame k tr H. induction H; [cbn; lia| cbn; lia|].
  destruct (ra =? pc); cbn [app length]; lia.
Qed.

Lemma uchain_lowerA : forall (m : mem) top pc prev prev' frame k tr,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain m top pc prev frame k tr -> prev' <= prev -> prev < frame ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain m top pc prev' frame k tr.
Proof.
  intros m top pc prev prev' frame k tr H. revert prev'. destruct H; intros prev' L F.
  - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_stop. intros (A1 & A2 & A3 & A4). apply H.
    exact (conj F (conj A2 (conj A3 A4))).
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_lowpc; try eassumption; lia.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_step; try eassumption; lia.
Qed.

(** ** the z_stream as uncompress2 leaves it *)
(** two C4 cells with the same low 32 bits are the same cell (U's ZiInitZcU.zc_C4_eqm, over DAImg) *)
Lemma c4_eqmA : forall (m : mem) A (w w' : word), bv_unsigned w mod 2^32 = bv_unsigned w' mod 2^32 ->
  rw_cells psegs m A [C4 w] -> rw_cells psegs m A [C4 w'].
Proof.
  intros m A w w' E H. eapply Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold le4.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.Z_to_le_bytes_mod 4 (bv_unsigned w) 32) by (cbn; lia).
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.Z_to_le_bytes_mod 4 (bv_unsigned w') 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

(** the data_type cell, in the form the post's stream states it (U's ZiInitZcU.dt_cell) *)
Lemma dt_cellA : forall (m : mem) A (j2 : list byte),
  rw_cells psegs m A [CB 4 (ZiInitCellA.sl j2 0 4)] -> rw_cells psegs m A [C4 (wz (ZcU2DtU.dt_of j2))].
Proof.
  intros m A j2 H. pose proof (cb4_cellA m A _ H) as C.
  eapply c4_eqmA; [| exact C].
  unfold ZcU2DtU.dt_of, ZiInitCellA.sl. rewrite skipn_O.
  generalize (bytes_le_to_Z (firstn 4 j2)). intros x.
  rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Lemma bv8_range : forall bs o, (o + 8 <= length bs)%nat -> 0 <= bv8 bs o < 2 ^ 64.
Proof.
  intros bs o L. unfold bv8. split; [apply ZiInitCellA.bytes_le_to_Z_nonneg|].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.bytes_le_to_Z_bound (ZiInitCellA.sl bs o 8)) as B.
  rewrite ZiInitCellA.sl_len in B by exact L. exact B.
Qed.

(** the fields of uncompress2's z_stream: next_in, avail_in = 0, the junk words of total_in .. state, zalloc = zfree
    = opaque = 0, the junk data_type, adler and reserved *)
Lemma zc_splitA : forall (m : mem) pv nin (j1 j2 : list byte),
  rw_cells psegs m pv (ZcHkStmtIA.ziz_strm0A nin j1 j2) ->
  rw_cells psegs m pv [C8 nin] /\ rw_cells psegs m (pv + 8) [C4 (wz 0)]
  /\ rw_cells psegs m (pv + 16) [C8 (wz (bv8 j1 4))] /\ rw_cells psegs m (pv + 24) [C8 (wz (bv8 j1 12))]
  /\ rw_cells psegs m (pv + 32) [C4 (wz (bv4 j1 20))] /\ rw_cells psegs m (pv + 40) [C8 (wz (bv8 j1 28))]
  /\ rw_cells psegs m (pv + 48) (A_iinitStmt.aii_strm (bv8 j1 36) (bv8 j1 44) 0 0 0)
  /\ rw_cells psegs m (pv + 88) [C4 (wz (ZcU2DtU.dt_of j2))] /\ rw_cells psegs m (pv + 96) [C8 (wz (bv8 j2 8))]
  /\ rw_cells psegs m (pv + 104) [C8 (wz (bv8 j2 16))]
  /\ 0 <= bv8 j1 4 < 2 ^ 64 /\ 0 <= bv8 j1 28 < 2 ^ 64 /\ 0 <= bv8 j1 36 < 2 ^ 64 /\ 0 <= bv8 j1 44 < 2 ^ 64
  /\ 0 <= bv8 j2 8 < 2 ^ 64.
Proof.
  intros m pv nin j1 j2 H. unfold ZcHkStmtIA.ziz_strm0A in H.
  apply unglueA in H. destruct H as [H0 H]. apply unglueA in H. destruct H as [H8 H].
  apply unglueA in H. destruct H as [HJ1 H]. apply unglueA in H. destruct H as [HZA H].
  apply unglueA in H. destruct H as [HZF H]. apply unglueA in H. destruct H as [HOP HJ2].
  cbn [csize] in H8, HJ1, HZA, HZF, HOP, HJ2.
  repeat match goal with
  | Hx : context [Z.of_nat ?n] |- _ => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in Hx
  end.
  assert (L1 : length j1 = 52%nat) by (destruct HJ1 as [[[W _] _] _]; exact W).
  assert (L2 : length j2 = 24%nat) by (destruct HJ2 as [[[W _] _] _]; exact W).
  rewrite <- L1 in HJ1. rewrite <- L2 in HJ2.
  assert (P1 : forall o : nat, Nat.leb (o + 8) 52 = true ->
            rw_cells psegs m (pv + 8 + 4 + Z.of_nat o) [C8 (wz (bv8 j1 o))]).
  { intros o Ho. apply cb8_cellA. apply piece_cbA; [exact HJ1| rewrite L1; apply Nat.leb_le; exact Ho]. }
  assert (P2 : forall o : nat, Nat.leb (o + 8) 24 = true ->
            rw_cells psegs m (pv + 8 + 4 + 52 + 8 + 8 + 8 + Z.of_nat o) [C8 (wz (bv8 j2 o))]).
  { intros o Ho. apply cb8_cellA. apply piece_cbA; [exact HJ2| rewrite L2; apply Nat.leb_le; exact Ho]. }
  pose proof (P1 4%nat eq_refl) as C16. pose proof (P1 12%nat eq_refl) as C24. pose proof (P1 28%nat eq_refl) as C40.
  pose proof (P1 36%nat eq_refl) as C48. pose proof (P1 44%nat eq_refl) as C56.
  pose proof (P2 8%nat eq_refl) as C96. pose proof (P2 16%nat eq_refl) as C104.
  pose proof (cb4_cellA m _ _ (piece_cbA m _ j1 20 4 HJ1 ltac:(rewrite L1; lia))) as C32.
  pose proof (dt_cellA m _ j2 (piece_cbA m _ j2 0 4 HJ2 ltac:(rewrite L2; lia))) as C88.
  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in C16, C24, C40, C48, C56, C96, C104, C32, C88.
  split; [exact H0|]. split; [at_addr H8|]. split; [at_addr C16|]. split; [at_addr C24|].
  split; [unfold bv4; at_addr C32|]. split; [at_addr C40|].
  split.
  { unfold A_iinitStmt.aii_strm.
    eapply glueA; [at_addr C48| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    eapply glueA; [at_addr C56| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    eapply glueA; [at_addr HZA| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    eapply glueA; [at_addr HZF| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    at_addr HOP. }
  split; [at_addr C88|]. split; [at_addr C96|]. split; [at_addr C104|].
  split; [apply bv8_range; rewrite L1; lia|]. split; [apply bv8_range; rewrite L1; lia|].
  split; [apply bv8_range; rewrite L1; lia|]. split; [apply bv8_range; rewrite L1; lia|].
  apply bv8_range; rewrite L2; lia.
Qed.

(** ** zlib 1.4 (              ,           ): the post on Z_OK after inflateInit2_'s two callees. At 1.4 inflateInit_
    is a jump to inflateInit2_ (A_iinitStmt.aiiA_jump); after the grant come inflateInit2_'s memset and set-up
    (A_i2Stmt.ai2A_zaS, store set [zaSW]) and inflateReset (A_irStmt.airA, store set [irW], at inflateInit2_'s
    sp - 112). Three clauses of the post, each over just the facts it reads (A_i2wA's clauses, at hdr 0, the zc
    write set iizX and the 8192-byte stack window): [iiz_stk4A], [iiz_keep4A], [iiz_srep4A]. *)
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.

Definition zaSW (sp pv S : Z) : list ivl :=
  [(sp - 112 - AM_STK, sp); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112)); (pv + 56, pv + 64); (S, S + 7176)].
Definition irW (sp pv S : Z) : list ivl :=
  [(sp - 112 - 144 - AM_STK, sp - 112); (shadow_of (sp - 112 - 144 - AM_STK), shadow_of (sp - 112 - 144));
   (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
   (S + 48, S + 64); (S + 68, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
   (S + 7160, S + 7168)].

(** the stack's zero shadow over 8192 bytes at both returns: each callee's window from its post, the rest kept *)
Lemma iiz_stk4A : forall (spZ lo pv S : Z) (m2 m3 m4 : mem),
  17594333495296 <= lo -> lo + 8448 <= spZ -> spZ <= 2 ^ 47 -> spZ mod 16 = 0 ->
  amem_rng pv 112 -> amem_rng S 7176 ->
  stk_shz0 psegs m2 spZ 8192 ->
  munch (zaSW spZ pv S) m2 m3 -> stk_shz0 psegs m3 (spZ - 112) (144 + AM_STK) ->
  munch (irW spZ pv S) m3 m4 -> stk_shz0 psegs m4 (spZ - 112 - 144) AM_STK ->
  stk_shz0 psegs m3 spZ 8192 /\ stk_shz0 psegs m4 spZ 8192.
Proof.
  intros spZ lo pv S m2 m3 m4 LOH LOS SP47 SP16 PVR SAR SZ2 MU3 SZ3 MU4 SZ4.
  unfold zaSW, irW in *.
  pose proof PVR as PVR'. pose proof SAR as SAR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR', SAR'.
  assert (S3 : stk_shz0 psegs m3 spZ 8192).
  { eapply (A_i2wKeepA.stk_shz0_patchA _ m2 m3 spZ 8192 112 (144 + AM_STK) SZ2 MU3 SZ3);
      try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; Z.div_mod_to_equations; lia).
    intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in Hx. outK. }
  split; [exact S3|].
  replace (spZ - 112 - 144) with (spZ - 256) in SZ4 by lia.
  eapply (A_i2wKeepA.stk_shz0_patchA _ m3 m4 spZ 8192 256 AM_STK S3 MU4 SZ4);
    try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; Z.div_mod_to_equations; lia).
  intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in Hx. outK.
Qed.

(** the stream's representation at HKA_ZC on Z_OK: the state struct by init_rep2A, the z_stream from inflateReset's
    post (data_type 0, as the model's stream) and the junk words it does not write (A_i2wA's clause at hdr 0) *)
Lemma iiz_srep4A : forall (d : DS) (LBL : list ablk3) HA (m2 m3 m4 : mem) (spZ pv S : Z) (p : aptrA) (b : Prog.blk)
    (gr : Z -> Z) (nin : word) (j1 j2 : list byte),
  0 < S -> S mod 16 = 0 -> amem_rng S 7176 -> AddrA.img_hi <= S -> S + 7176 <= 2 ^ 47 ->
  (S + 7176 <= spZ - 4352 \/ spZ - 112 <= S) ->
  AddrA.img_hi <= pv -> amem_rng pv 112 -> 0 < pv -> pv mod 8 = 0 -> (pv + 112 <= S \/ S + 7176 <= pv) ->
  pv + 112 <= spZ - 4352 -> 17594333495296 <= spZ - 4352 -> spZ <= 2 ^ 47 ->
  wr_at psegs m2 S 7176 -> wr_at psegs m2 pv 112 -> wmono psegs m2 m3 -> wmono psegs m3 m4 ->
  rw_cells psegs m3 S (A_i2Stmt.ai2_fresh pv (A_ir2Stmt.ir2_wrap DEF_WBITS) (A_ir2Stmt.ir2_bits DEF_WBITS)) ->
  munch (irW spZ pv S) m3 m4 ->
  rw_cells psegs m3 pv [C8 nin] -> rw_cells psegs m3 (pv + 8) [C4 (wz 0)] ->
  rw_cells psegs m3 (pv + 24) [C8 (wz (bv8 j1 12))] -> rw_cells psegs m3 (pv + 32) [C4 (wz (bv4 j1 20))] ->
  rw_cells psegs m3 (pv + 104) [C8 (wz (bv8 j2 16))] ->
  A_irStmt.airA_cells1 m4 pv S AddrA.f_zcalloc AddrA.f_zcfree 0 (bv8 j2 8) (A_ir2Stmt.ir2_wrap DEF_WBITS)
    (A_ir2Stmt.ir2_bits DEF_WBITS) 0 ->
  ZiRepA.srep_infA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC)
    m4 (LibRepA.bmapA ([(b, (p, 7176))] ++ d_blocks d) ([(p, S, 7176)] ++ LBL)) HA pv
    (zr_strm (zret0 {| zs_total_in := 0; zs_total_out := 0;
                       zs_adler := if A_ir2Stmt.ir2_wrap DEF_WBITS =? 0 then 0 else Z.land (A_ir2Stmt.ir2_wrap DEF_WBITS) 1;
                       zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK))
    (A_i2ModelA.init_st2A gr b (A_ir2Stmt.ir2_wrap DEF_WBITS) (A_ir2Stmt.ir2_bits DEF_WBITS)).
Proof.
  intros d LBL HA m2 m3 m4 spZ pv S p b gr nin j1 j2 SA0 S16 SAR SAI S47 SAP PVI PVR PV0 PV8 SAV PVL SPL SPH
    WRA WRP WM3 WM4 SCf MU4 Z0 Z8 Z24 Z32 Z104 C1.
  unfold irW in MU4. cbn [zr_rc zr_strm zret0].
  destruct C1 as (TI4 & TO4 & AD4 & SP4 & AS4 & RQ4 & W644 & W884 & SS4).
  assert (OK : A_ir2Stmt.ir2_ok DEF_WBITS) by (apply A_i2ModelA.ir2_okb_iff; vm_compute; reflexivity).
  pose proof (ir2_ok_rangesA DEF_WBITS OK) as (WRR & WR).
  pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'. pose proof SAR as SAR'.
  unfold amem_rng, HIGHMEM_LO, SHB in SAR'.
  assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                         \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m4 (Mem.wa x) = m3 (Mem.wa x)).
  { intros x Hx. assert (X0 : 0 <= x < 2^64) by lia. apply (munch_keepA _ _ _ _ MU4 X0); outK. }
  destruct (A_initRepA.init_rep2A m3 m4 S pv b gr (A_ir2Stmt.ir2_wrap DEF_WBITS) (A_ir2Stmt.ir2_bits DEF_WBITS)
              ltac:(lia) ltac:(lia) SCf AG ltac:(lia) ltac:(lia) ltac:(lia) AS4 RQ4 W644 W884)
    as (IS1 & IS2 & IS3 & IS4 & IS5).
  unfold ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
  exists (A_i2ModelA.init_st2A gr b (A_ir2Stmt.ir2_wrap DEF_WBITS) (A_ir2Stmt.ir2_bits DEF_WBITS)).
  split; [apply A_i2ModelA.seqr_init2A; lia|].
  exists S, 0, 0. unfold ZiRepA.srep_infA_at_hz.
  unfold ZcHkStmtA.HKA_ZC. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.hka_hdr].
  split.
  { (* the z_stream: total_in, total_out / msg (16 zero bytes), state, the hooks, opaque, data_type and adler from
       inflateReset's post; the junk words it does not write from m3 *)
    ung TO4 T40 (pv + 56). ung TO4 T56 (pv + 64). ung TO4 T64 (pv + 72). ung TO4 T72 (pv + 80).
    ung TO4 T80 (pv + 88).
    destruct (z16_cellsA m4 (pv + 40) T40) as [T40' T48].
    tr4 Z0 m4 MU4 WM4. tr4 Z8 m4 MU4 WM4. tr4 Z24 m4 MU4 WM4. tr4 Z32 m4 MU4 WM4. tr4 Z104 m4 MU4 WM4.
    assert (LA : 0 <= Z.land (A_ir2Stmt.ir2_wrap DEF_WBITS) 1 <= 1)
      by (pose proof (Z.land_ones (A_ir2Stmt.ir2_wrap DEF_WBITS) 1 ltac:(lia)) as E; change (Z.ones 1) with 1 in E;
          rewrite E; pose proof (Z.mod_pos_bound (A_ir2Stmt.ir2_wrap DEF_WBITS) (2^1) ltac:(lia)); lia).
    unfold ZRepA.zsrepA. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
    split; [at_addr T56|]. split; [at_addr T64|]. split; [at_addr T72|]. split; [at_addr T80|].
    split; [at_addr TI4|]. split; [at_addr T40'|]. split; [at_addr TO4|]. split; [at_addr AD4|].
    split; [exists 0; split; [unfold ZiRepA.zmsg_infA; left; split; reflexivity| at_addr T48]|].
    split; [exists nin, (Z_to_bv 64 0), (Z_to_bv 64 (bv8 j1 12)), (Z_to_bv 64 (bv4 j1 20)), (Z_to_bv 64 (bv8 j2 16));
            split; [at_addr Z0_4| split; [at_addr Z8_4| split; [at_addr Z24_4| split; [at_addr Z32_4| at_addr Z104_4]]]]|].
    destruct (A_ir2Stmt.ir2_wrap DEF_WBITS =? 0); repeat split; lia. }
  split; [rewrite A_i2ModelA.init_st2A_head; exact eq_refl|].
  split; [exact IS1|]. split; [exact IS2|]. split; [exact IS3|]. split; [exact IS4|].
  split; [intros H0; exfalso; apply H0; reflexivity|].
  split; [exact IS5|].
  split.
  { unfold ZiRepA.isk_blocksA. rewrite A_i2ModelA.init_st2A_self, A_i2ModelA.init_st2A_wblk. split; [| reflexivity].
    unfold ZRepA.grant_atA. exists (p, S, 7176).
    split; [cbn [LibRepA.bmapA app]; rewrite N.eqb_refl; reflexivity|].
    cbn [fst snd]. cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE]. lia. }
  split.
  { unfold ZiRepA.isk_wrA. cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
    split; [| split; [intros H0; exfalso; apply H0; reflexivity|]].
    - eapply wr_at_transport; [eapply wr_at_transport; [exact WRA| exact WM3]| exact WM4].
    - eapply wr_at_transport; [eapply wr_at_transport; [exact WRP| exact WM3]| exact WM4]. }
  split; [unfold ZiRepA.isk_apartA; cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE];
          split; [lia| intros H0; exfalso; apply H0; reflexivity]|].
  split.
  { unfold ZiRepA.isk_invA. rewrite A_i2ModelA.init_st2A_wblk, A_i2ModelA.init_st2A_wsize.
    cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [unfold amem_rng, HIGHMEM_LO, SHB; lia|].
    split; [lia|]. split; [exact PVR|]. split; [split; intros _; reflexivity|].
    split; [intros H0; exfalso; apply H0; reflexivity|]. split; [left; reflexivity|].
    split; intros H0; exfalso; apply H0; reflexivity. }
  unfold ZiRepA.isk_shA. split; [exact SP4| split; [exact SS4| intros H0; exfalso; apply H0; reflexivity]].
Qed.

Section ZcIInitKit14.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).

  (** the caller's client addresses off iizX: kept; a shadow byte of the stack window is zero at both ends (two
      callees wrote stack shadow) *)
  Lemma iiz_keep4A : forall L RNG s LB LBL FK (m m2 m3 m4 : mem) (spZ lo pv S : Z),
    AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
    17594333495296 <= lo -> lo + 8448 <= spZ -> spZ <= 2 ^ 47 -> spZ mod 16 = 0 -> ATOP + 4096 <= lo ->
    amem_rng pv 112 -> amem_rng S 7176 ->
    stk_shz0 psegs m spZ 8192 -> stk_shz0 psegs m4 spZ 8192 ->
    munch (zaSW spZ pv S) m2 m3 -> wmono psegs m2 m3 -> munch (irW spZ pv S) m3 m4 -> wmono psegs m3 m4 ->
    (forall a, S <= a < S + 7176 ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a ->
       ~ ZcHkStmtIA.iizX pv a -> m2 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m2 (wa a) <> None)) ->
    forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a ->
      ~ ZcHkStmtIA.iizX pv a -> m4 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m4 (wa a) <> None).
  Proof.
    intros L RNG s LB LBL FK m m2 m3 m4 spZ lo pv S HP LOH LOS SP47 SP16 LOA PVR SAR SZ0 SZ4 MU3 WM3 MU4 WM4 NEWX KEEP2
      a Ha HC NX.
    unfold zaSW, irW in MU3, MU4. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof PVR as PVR'. pose proof SAR as SAR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR', SAR'.
    destruct (KEEP2 a Ha HC NX) as [E2 W2].
    split; [| intros X; apply WM4, WM3, W2, X].
    pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
    assert (NA : ~ (S <= a < S + 7176)) by (intros R; exact (NEWX a R HC)).
    assert (NP : ~ (pv + 12 <= a < pv + 112)) by (intros X; apply NX; left; exact X).
    unfold stk_shz0 in SZ0, SZ4.
    destruct (Z_le_gt_dec (shadow_of (spZ - 8192)) a) as [L1|L1];
      [destruct (Z_lt_ge_dec a (shadow_of spZ)) as [L2|L2]|].
    - assert (AI0 : AddrA.img_hi <= a < 2^64)
        by (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia; Z.div_mod_to_equations; lia).
      rewrite (shz0_byteA m4 _ _ a SZ4), (shz0_byteA m _ _ a SZ0); [reflexivity| | exact AI0| | exact AI0];
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.nshz_val by lia;
        unfold shadow_of, SHB in L1, L2 |- *;
        repeat rewrite Z.shiftr_div_pow2 in L1 by lia; repeat rewrite Z.shiftr_div_pow2 in L2 by lia;
        repeat rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia.
    - unfold shadow_of, SHB in L1, L2. rewrite Z.shiftr_div_pow2 in L1 by lia. rewrite Z.shiftr_div_pow2 in L2 by lia.
      transitivity (m3 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU4 Ha); outK|].
      transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2].
    - unfold shadow_of, SHB in L1. rewrite Z.shiftr_div_pow2 in L1 by lia.
      transitivity (m3 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU4 Ha); outK|].
      transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2].
  Qed.
End ZcIInitKit14.
