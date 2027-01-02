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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZcIInitKitA () := KReplay.lz_vm "##n^I<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanW5ABase7alayout00C9!s|ULibA5ExecF9footprintI!snU3DUA6ModelA7PStateA00I47Corelib4Init9Datatypes4list!sF?prod!uFYSpec8AsanCtrl4aptr!t4,7Numbers7BinNums1Z00!wPo6ablock00I45stdpp9bitvector;definitions2bv00K!td=N02!sD=8positive!sKI3!w&<6option00C!uxh=AMalloc_iface5AHEAPC!y^`5psa_mC!u6;3app!sC,5Lists7ListDef3mapC;!uMa8ArmStmtA9to_!xG%C56Stdlib6ZArith6BinInt1Z2le!x>>Z!wqI1!t,<3add!sC=pow!xS25Logic2eq00!s]<6modulo!u,@1!x/WLib8RunConst4ATOP!wOc7LayoutA8amem_rng!swc6StackA8stk_shz0C:!sv]5DAImg5psegs!vLZ5Frame5munch!}Bc2Zc;ZcIInitKitA4zaSW!teawmono!ter3irW!zq83and!zr>2ltC!s]8not!#4tv<aclient_addr!t/w3aci!vzf:ZcHkStmtIA4iizX!x`Z3Mem2waC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewK!#9eB2!#3Zb7ATOP_lo!snihiK!zG<1!waei9A_i2wKitA>!yc'splitA!#7Y8or!#>X-!s@2!t^mStmt<ZSTRM_SIZE_A!zCrzcXAC4!}|1:!s,%_dec;Z_le_gt_dec!#8lcShadowA9s!s-$_of!#;p<sub!w=26Specif7sumbool!#4&>gt!uHBt_ge!uH$!si=e!#4m76eq_in!#=x<6shiftr!uN=div!sC<?!sc%_div_pow2!}W<!#Hb$1I!u['9micromega:ZM!s1';!t+%!wn$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#K0<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#Dx:1!va=!|H%K!sFA1!tZA=!tZ0C!yQ<4f!|8?7div_mo!#GS=mul!sC<=mod_pos_bou!t3>!sM$neg!sM25!tu$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!w%<:comparison!#4Q=7!sL%e!#;`U6Common7RunDraw:atop_range!t<<>pow!vL$nonneg!#:n74True!u$>:pow!sf&!#4FA2K!#4FL3!|nD5Psatz06!sOK4!~3>3Pol01!#M^?!t_L!#7D<3nat!sEC1!vBN2!taK5!sOK7!tLN1!#90?3!sD@2!#90E8!sJF5!#7OD!t9G3!sJF7!vbD3Op2!#91F3!sIE5!t;I!uuF7!sIE4!~U85False00!#@|78!#@|$_r!#JIC1C!#_,?7Z_to_bv!#Hto:shz0_byteA!xGF6!#C:<of_nat!#F\j4nshz!u_dSp7A_minvA8nshz_val!#<X59SatDivModCZ_mod!#7G%!#7N8!#86-!#[uZ9LiaTuning9zify_done!yQ<trans!xap;munch_keepA!#9|<pro!#Oxe3D6A8Callee6a6AM_STK!}fI4!#Ze_7outside!t:I6".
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
    ltac2:(KReplay.run1z (kr_t_ZcIInitKitA ()) [] "#/Myp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g001Fg002Ng003VS10g0046S11Q11g004Vg005\S12O2Q12O2S13O1S14Q14Q!sS$6:S15O1g007OS16g0082S17g008PS18Q!s%1g0095S19O1O1S1:O1S1;O1S1<!s7%=O1S1>!st$9ZQ16Q17Q!sG%?O1S1@O1S1ApB1000S1BQ!s%,2!s%+g00:<p,2rcp,2AIf=f<g00;VS1Cf;!t$$<ZS1DQ15g00=7S1EQ13!s4&SS1FQ1DQ13f:f9O3O4f8O3f7O7g00>fS1Gg00?BS1HQ!uP4!s%>g00?`S1IQ!s%Q!ss8=O1!s$,S1JO1S1K!s:/!s$WS1Lf3O2Q!uV$@ES1Mf4Q!u[?IQ!wx%!so5NO2f5!sq$f6g00@bS1O!sq'!xd&P!s6$!u`2!sB&QO1S1RO1S1SO1S1TO1S1UO2S1VO2g00A?S1W!xS%AYS1Xf7!sr$<O1S1Y!sH$B9S1ZO3Q1GQ1Mg00BWS1[!x}$O1!sR$!vP$\O2f7!sV$C\S1]!sm&!uX2I!td+^O1S1_!s2%`O1S1aO1S1bO2Q!sb5!x#+a!sV%c!v</d!tB$DmS1eg00F=S1ff?f;!sh$KO1S1gO4Q1eQ1ff=f<Q1gO4g00GES1hg00HHf=f;f:O3f@f?O3g00I\S1iQ1ffAf@O3Q!sM$J_f?f=f<O3!s<'!sH$BfAO3!vZ%L2S1jQ1Gf?f0!t`$LMS1kf0Q1Mf?Q1dO2S1lO2!sA%iS1mg00MBS1n!vg$g00Nc!|p,O2S1o!|D$5Q!|['Q!|V+JfI!|V$HO3fCf1O5O1!}v%i201apB1120!}o$j!wy$Zf0O2S1pQ!t]%OQ!yD&!~w$qO2S1rO2O2S1sQ!t\&Q!tK>KfJ!tK$IO3fDf1O5Q!uA$P;S1tfCf2O2O1!tH$WQ1AfIg00QNS1uf3O1O1fJQ!s1'O3Q1m!sL%g00RLS1vQ1f!sG,3g00SIS1wQ!#4Q$xO3O1!sY+Q!sT-4!ss%!sG$!u~%O2!s-%!s+2!v5'!u^HLfK!u^$JO3fE!u^&Q1tfD!uY%g00Sk!{j+GQ!#4mQ!s%=!#4h=I!s%F!|e$yO!#3N5O1S1z!s?9!s$OS1{Q!~\+O2S1|g00U3!v%/!~z08!s%g!ug>zO1S1}!u-E!s$B2S1~f?Q1]fGQ1bO2!s2+dO2f8f7f6f5f4O4!{A,NQ1uf7O1O1fO!s1+!{<-!za&!sB+!za'!sG88!{&6!t9,!sI+1fP!s1+!t95P!sp3!sG89!t94!uJ29!t7$Q!s1+!t75Q!sn3!uJ8:!uJ6f0!t8&Q!sH'1fR!s1+!t85SQ1uf;!t8>!sG$<!t84g00V;S2!t<0<!t<$T!s1+!t<5T!ss3S2!t?4!t|$=!t?8V!#AY,ZfYQ1CfXO1!#3h;WfVO3O4fUO3fTfPf<fLf:O;g00X2S22Q1GfPf<O2Q1kf<!}&/!y1&GfNf=!sE%=Q1MfN!zk$O2O2S23f@f>f0f<O3i211RpB01!uB%2!uM$4eQ24!#8o&MfP!}a-!#=9'25O1S26O1S27O2f>!t9%>!sV&b!t9'8f<g00XL!st,QQ!sW$?!sW%?!s9$g00Xf!sY%g00Z@f?O1f0O3O1i221X!tn$2!tn$8O1S29eQ29g00[Sg00\:S2:g00]LS2;fSQ1gO2O1S2<f?!st$]iS2=Q1GQ!s8+^IS2>!s5&O2Q!sD&:Q2;fT!se+?f@O2Q2>Q!s0&!yA%VQ1ufA!yA$Y!s1+O3f0!si,U!si+@fA!t>%efBQ2:fVO1!t=&k!s7-g00_LS2A!s9-!sL+CQ2:fW!s]%A!s4/!t\%!tQ$D!t\$\!s1+!t\%kfDQ2:fX!t0'hS2B!#?q$`DS2CQ2;fY!tw$S2D!#DL&!xG&EO!#IO$!wt$0!#7MT!#6mCS2FO2S2GfFO2i231z!xN$3f3g00`dS2HQ2D!#?p%2EO2S2IO2S2Jg00aAS2KQ2DQ2Eg00ajS2Lg00bJS2MO1Q10Q2MO1g00c6S2NQ1!#<x$cTS2O!s3'd2S2Pg00dVS2Q!s;'eAS2Rg00e`S2SQ2Sg00f@S2Tg00f`S2U!vW%gKS2V!v8$ZO2S2Wg00gnS2XQ!s<%2EO2O4g00hUS2YO7g00i5Q!t3&Q2TO2S2Zg00iWf0f2g00jIS2[g00jcS2\g00kCS2]!xJ%!s6%cf0f!xz$]O3dg00lO!tL%f1O3O4S2^i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!#Cv$!vr&_f0i277__arith!sG$7S2`O3O6S2a!xl%Q2JQ2FO2f!sX$bg00lnS2cQ2;fZ!yS&dQ2IO2!#5]&2Q2IQ1ZO3S2eO1S2f!s<';f[!sW&g!#JD$mOS2hQ2IQ2HQ2g!sk$S2iO2Q1X!s6'O2O3!#6='mlS2j!s@'Q1k!u?$!s[$k!#FH'!sb$;f\!t8&l!sG&m!sW%2m!s|&!sz+nSS2nQ!sN&!sI$I!xJ&o!sz$!s7%!sz$]!sz&p!sz&qO!|/$2q!sW$!sz-o:S2rQ!sN&Q2e!uw'HQ2;f^!sl&s!t@&Z!uW-o`S2tQ!sA'!s_+!tM%_!s_&u!tM&vQ2u!sb'!t&$!s?%!sW,`!sW&w!s>+2cfaQ1Y!wr/1Y!wr&xO1S2y!s<%fb!xg$hQ1YQ2Hfb!sZ$S2z!wa$!s5+{!wc,Q2j!s=&!w]&!sH%|!w]/fc!s<&}!w/&}!s6$!vV'Q2n!sH&!si$Y!wL&~!wL&1YQ1Xfd!si%30!wA%30!wA0Q2r!sH&Q2x!w;+fe!s|&!w0+Q2t!s;'!sN+1Xff!t'&1ff!vv-!s=&!sJ&g!s3'f5Q2[g010FS32g010lS33!up'O2Q2|eS34O1S35!u8$!#Mr&!sD$S36f=Q2[Q32Q!s\%!zT%Q2keS37O1S38!#NZ+8!v1$f8!xf%39O2S3:g011MS3;!#Go'jQ1|Q1~O2S3<g012ZS3=!#6<'3>!w^'PO2S3?Q2_Q2k!uZ%S3@!s/'A!ws'!sL$Bg013BS3Cg013^S3D!su%f1O3pB0000i282HapB0128S3EQ3BQ3C!#3g&I!#My,!sF$FQ!t_%1UO2S3GQ3?!t<'U!yM,V!s\'S3H!s/'I!t#&!tO%1U!tO,!tI'J!tI01VO2S3K!tL1L!tL'qO2S3M!tL-q!tL,r!tL,N!s/'O!tL1q!tL5P!tL1rO2S3Q!tL1Rf1!x]01P!x]$3?eS3SO1S3TQ3Nf4Q!s3%UQ3Hf7!s3&VQ3@p-0!s%%Q!#_Y,!s%/g014BS3WQ2Mg014bS3Xg015NS3Y!sD%67S3Z!s1&`!s-%7A!#>+$2S3[g017_S3\!s@%8HS3]Q!s%7g018gS3^O1O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO2S3fO3Q!tR$Q!t'$Q3dO2S3g!s:1cO2S3hQ!to$Q3[!s='_O2S3iO3S3jO3O3O3g019FS3kQ!uL':2S3l!s1&[S3m!v'$H!#cB$3nO2S3o!ss'^O2S3pO3S3q!tK1!uP%eO1S3rO1S3sO2S3t!sJ1!xA$u!s:'l!s+$oQ3hO3S3v!sQ1aO2S3w!s:1`O2S3x!s:'i!sh-!tQ+^!wO%yO3S3z!ud%!s$'g01;DS3{!#3#$LQ2M!#Jy$!#@w&1<0S3|!so$!s+,g01<NS3}Q12f6O2f4Q!#AB%O4S3~f!sR+!sG$7O2S40f8!sJ,O4f1!sI05O2S41f3!s;08O2S42!s^1O4Q!#BG'1<lS43!#A5+RQ2S!s%$Tg01=PS44!sB7Q2P!s=9UQ12!#BF%1{O2S45Q2Xg01>4S46!s<$QO2S47O4Q2YO7S48g01>WS49!sv7f:O6S4:O7Q1wQ2SO1Q!ty9Q!u8<?;S4;!u8\YO2S4<g01?_S4=Q2W!u,&O6S4>!tb+!sp@!ul&!#I+%2S4?Q4=g01@FS4@!xs%@iS4A!sR$<!sU'RO2S4BO3!s6':O2S4CO3!tN'8!v/D!w}9!w,:;O6S4D!u?H8Q1QO1S4EO2S4Fg01ALS4Gg01B3S4H!vZ-PO2S4IQ17!#Ky+O3S4J!u9'!xBZQ!x=W4JQ!x,3K!x,Hg01BVS4L!sk$?!uQ'gO2S4MO3Q4=Q!x3$Q!x-&J!vD';O2S4NO3S4OQ4F!w~N!u=A!t:%N!#L7&FO2S4PO3S4QQ2X!tJ'9O2S4R!t@&!y>q<O6S4S!tsBRQ4GQ!xy%4IQ1>!ut+S4T!t_E!uwG7!wO'\O2S4UO3S4V!uw-8!|z+W!u|J!tCAC!yS0!u7gW!u7'NO2S4XO3S4Y!u7$?!t34!#6}\!#UeL!#hf18Q26O1S4Z!#Ut@!s$'S4[O2!u4$!z3+4TO7O8!s$3Q2ZQ2^!#Rb$!#RV$!#RM$i294__x1pB0129i2:4__x2!s4$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=i2>4__x6!s4$>i2?4__x7!s4$?i2@4__x8!s4$@i2A4__p!t>%Ai2B4__p!t>%Bi2C4__p!t>%C!#CZC!#Iw&{f4O2S4\f8O2Q2xg01C9S4]!#Ev%4^!#Nq%4!#Nq'f9!#x\$!#L3'1jf;Q39!#Pa$!s`,_!#TG+6Q1gO2!sh&2I!sh$:!sh/GQ1Mf9!#U_$4O2Q1jf?Q1kf5Q!#ry$!sH&:Q!#x3&!td&:Q!#xf+f9!zS&`f:O!uU'4[f9!#LN$9!sq&!#G`'!s+S129!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!#`N$1Zfa!uE&ZfDO2Q1~f>fDfE!#e5+f=fuftfaf:fCf;fJfKf`flfmfoOD!#Y:$i2D7__sat53!s7$Di2E!s7&1!s7$Ei2F!s7%49!s7$Fi2G!s7&8!s7$G!s='H!s_&0!s7$H!se'I!s=&2!s7$I!t5'J2H!sw%Ji2K2H!s[%Ki2L2H!{x%Li2M2r!s>%Mi2N2q!s2%Ni2O2H!tJ%Oi2P2H7!s2$Pi2Q2H6!s2$Q!sh'R2H!|t%Ri2S1r!s1$Si2T1q!s1$Ti2U2H!uq%Ui2V2H!tt%Vi2W2H!ux%W!th'X1!uJ%Xi2Y2L!sC%Y!y3,E!y3%E!y3&g01CVS4aQ1Ag01D4Q1@g01DVQ1?!#Ua%S4bQ1A!#dK%0f_Q1ufG!#3R$cO3i2Z1o!}7$ZQ!sl$Q!sU-Q4bf0O!}V%ZQ2[!s9%O2f^Q1ufFO1O1g01E<S4df^Q2dQ1gfFfN!so$!|K%;!#['$!s2$d!|b&H!#9%%Q3nO!#[K$d!s1$!sB/S4e!~P,2:Q2gO1S4ffG!ut%GQ1MQ4ff0O2!|0%0123Q2B!}t$CQ2dQ!#f/,2GfG!sJ'f4!t?&2IO2S4gQ2K!sT%Q!#`t$!}O%Q4g!~8%FO2!s|+f[!s{,kfHQ2GO2S4h!s~&2Q2Hf[!s}&iQ2K!sU$!s|+!u%'i!s~$O2!vA&2H!#_P&S4j!ug-Gf!#_c$fI!vX$G!vj4p!vj<p!vj4!vB1c!#`j'!#bg+p!#5?'!si&!#Yt&q!#]h/!#`P+!#b=1!#`-$S4k!u'$Q4k!sg&!s`'n!#`Q+!#a{,2v!#3^$2v!#]K2!#`I'!#aa/!#`E&!#]M-!s<+!#aR1a!#Dg%!ua&4l!#aO-!s<'!sT+b!sT&m!s>+2c!w0';fc!sD&n!w:8!#ao'3n!#ao$4oO1S4p!#9B'!sl&!{d%S4q!sl2S4r!wD&3n!tk$r!x/+X!s3,!wL/!s;&!#ZB%3nO2S4s!#fn1!tC&e!tC&t!tC4u!s_&v!wy&v!t7&!wy,!sI&Q1k!uQ&2S4w!x+&3n!t50f!t5&x!t54y!t5&z!xY%4z!xY4!sI&Q4o!#g<-!t#&g!t#&{!t#4|!tk&!x{0!s<'!sr+!ts/h!sr&}!sr4~!s\&~!y;0!s<&!sl2i!sl%50!x{9!yP&fj!sM&1!t%&!x},fk!sA&2!xe052!xe-!s3+!xe/!s;&Q!xZ4fl!sx&3!w3%54!w|%54!xB4!sI&Q!x74fm!sj&5!sj&6!ww%56!ww4!sI&!ww2f!|+%S57!w_7!s<'!w_1fo!sZ&8!sD%58!wG/!s<'!sT+!#5J$S59!w2-fq!#4z0fr!#4y-fr!#4x&1X!s2+!vr-!s:&!#4~1f!#4}%5:!vf&:!#4}2f!#4|51Xft!s^&;!vZ&;!#kS3t!#5,3fu!#5+5f!#5U21Xfv!s9$fv!vA-!s:&!sG&!#o</x!#l<%!#n~&y!v5&!#n~$y!#k[&1X!s2&S5<!v81!s=%Q!#np1z!sS&!$%z$Q5=!so&!v8,!sH%Q!#ne1{!s^&>!v8&>!v84{!#n=12Hf|!s[&?!v;2|!sQ21Xf!#pH$S5@f}!v>/}!#n[&Q1Xf~!s3+35Q36Q38Q3:fE!#hU/!}9&4seS5A!#m[%GQ1Zf@O2S5BQ1kf@!sK&fMQ!sI1HO2S5C!#>Z$!sI&UQ37O1S5D!sL,P!vX$fP!yi&S5EQ!#nr+3<Q3>Q3AQ3EQ3FQ3GQ3IQ3JQ3LQ3MQ3OQ3PQ3RQ3TQ3NQ3UQ3HQ!#j,0!s%5!us$!s%O3WQ2MQ!#gz&!#g;0!s%5sO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO2S5N!sz'!#iN05LO2S5OO3S5P!#gy3tO3S5Q!s=4gO3S5R!s='vQ3i!#gF+Q3{O2S5S!uA&!s/+3X!tN93]Q5MO1S5TO2S5U!#kg15GO2S5V!s:1FO2S5W!so-xO3S5X!tN'!v[+!#jy35T!#8{$!s<$5U!t_35N!tL+5O!vL:KO2S5YO3S5Z!tc1JO2S5[!s:1IO2S5\!v]35WO3S5]!s='wQ3zO3S5^!#k-0!vj+O2S5_!vl'!s/~!s/'!x$-!#lM'!s$A!#lk&Q!#lf3!#kf/@O!#kc/f4!s>&<O2S5`O4!#lu1:O2S5af6!s5&>O2O4S5b!#lz-!sT-9O2S5cf5!s5&=!sT%d!#m91;O2S5ef7!s5&?O2!#m;0!#arQ!#^?@5Q2XQ4N!#[p'!#bG8BO6S5f!#gJ\!#kcO25O2S5g!#fL3!#kT'<O2O3S5h!s6'^O2S5i!#kTd!#`T@W!#cY,yO2S5j!vSBCO6S5k!vS]!#j1HQ!vH6JQ4BO3S5lQ5j!v5~!v54_O2S5m!v5BDO6S5n!#n-~!#n-3!#eX$!#F4$o!#n925p!z[JL!w4'MO3S5q!w<35oQ4CO3Q5m!#rv{EO6S5r!#rvGIQ25O1S5sO2S5tQ4GQ5oO!#rIa!vHQ!v:%5q!vN$!#i{,!#Mh$5u!#qf45oQ4?O3Q5t!v`|FO6S5v!#44G6O2S5wQ4GQ!#u{e!~&Kq!~&7RO3S5xQ5w!#tgkW!uM$!t5%BQ4PO3S5y!#p_mR!sz&z!~{$!|{'S5{!v^D;!xSO!tYG!#~-':O1S5|O2S5}!#wW&7O2S5~O3!tt0!vYM!so+1bO2S60O3S61!yA+O6!uc~!uc4F!u:Z4F!u:'dO2S62O3S63!u:Mg01FTS64!u?O!}Q:GO6S65!u0A6!wq%P!}F,!#w7]LO2S66!sw$F!#:RAHO6!~\G!u~hIO6!u{B1!u{g!up%5}!}R'6!us<J!usI!}CGNQ4U!|}&7!#3uf5i!#~Jl5g!tf$!$%_'7Q1TO1O3S68!#5pm7Q4X!ux%5g!s}4!x595{!#4AMz!t7'!$/J&!#?z$uO3!#93+!#~J5!s$9!#~`:pB0129!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@i2[4__x!sX%[i2\5__x1!$CS$\i2]!s5$!#~>$]i2^!s5$!#nL$^i2_!s5$!#sh$_i2`!s5$!$#Y$`i2a!s5$!$#Z$ai2b!s5$!to%b!s+$A!s+$B!s+$Ci2c4__p!sd%ci2d4__p!sc%di2e4__p!sb%ei2f4__p!$$?$fi2g4__p!$$?$gi2h4__p!uE%h!#YPn!#[J%{f7O2f@O2Q!$$9'7!#`+'fAO2f8!$$9/Q5BfCO2Q!$$,&f9!#ci'f>O2fB!sT1!#\U$A!#tk%4o!$$n+69!#hS+;!#i5%!#hP%f9O2fC!$%X0I!$_8$!#^Q%!sc-!#j$%=!si&!#i}0!sx+:O2fD!sx1L!$_d%!#ei$!$&M-?!t]/2I!sc$E!sc/kf;Q1MfD!$6F$6:O!$&?&;!#wO$<O!v~+!sL$7O2!$f#/D!$dl'!v-+!sV%fF!$e</F!$fO'!sN,22Q1jfS!t'&!$n^$!#wm&!tB&LfGO2S6;fT!s<$!sX%V!sX,b!sX06;fW!s2%!sF'\!vK%!xO&G!$+R&fGQ1V!sN/NO2fH!tE+6:!#~L,MQ6:!w`&F!#{m$!#xN21!$+tX!s+e!$,^T[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!$|d$b!s+$!$-6/!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!$-Z%Mp+01N!wf%!w0+Z!s;$!w='p+01M!xb%!sH1MO2S6<!|~&\!s@'f!$T&$fN!#nc%kfG!#k^%~fAfGfNfUf\fH!sg$!tK&!$/m'@p+01Pp+01OfOfVf{f]f:fFf>fMf=fTf<f[f;fbfcfdflfmftfup+01Gp+01!sx$Ip+01JO]pB212!$-,$!$0O$E!s+$F!s+$G!s2-H!sD-!$/Y'i3H!#8`%i!s+$K!s+$Li2j3H1!$/C$ji2k3H1!#9$$ki2l3H2!s@%li2m2r!$-i$mi2n2q!s2%ni2o3H2!s3%oi2p3H2!$/'$pi2q3H2!$-g$q!sk'r3H1!$1/$ri2s2r!sR%si2t2q!s2%ti2u3H1!$0p$ui2v3H1!uj%vi2w3H1!$0r$w!tr'x3H1!uM%xi2y2r!t?%yi2z2q!s2%zi2{3H1!tr%{i2|3H1!t:%|i2}3H1!sM%}!s+$j!s+$J!s+$M!s+$N!s+$O!s+$P!s+$!$2>%!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!$1t%!s+$XQ2CQ2l!$,D$2K!s1%!$+x%i2~2L!tb%~!s+$!$28&2:Q2dO1S6=fF!z6%F!~r$=Q4e!~_%eg01G8g01GX!$0Z&O1g01He!s5%!#nF1!#n:+g01J9f]!#pM%!{K$]!s0'!s;-Q1Xf_!#q>$6>!#3v0!#n|/2cf`!#qx%!#tL&a!#tL/!$e$$O2Q1X!s2&S6?!#tL0!$eK%!#tL-2{!um$Q2{!#tB3b!#tB4!$db$GQ2}!#t83c!#t84!$d2%!#t50d!#t54!$d2$fe!sM'g01JjS6@g01KF!sD&S6AeQ6Af4Q34!#sE,Q31!u6%31!u6&f1Q3CQ3Bf9f0f1!$17%0Q3BQ3QpB1120f:Q3SO1!$^$%!sR$?!sR4K!sR&@!sR&H!#@UJ!#pC;u!#p0+jQ3pO!#oY0!#mz$!$\$$YO2!sG$!sB'!$[L'u!#n9,!s/%x!#qy4O2S6B!tU&!s/~!s/I!#nG_}Q12f4O2S6C!#my'42f6!$[f741f3Q40!#m'G!s=:!#kXJR!#kM6FO3Q4?!#h$~1!#nY'C!#TI'!$[~F!#\,r5gQ!#[g'7!#YSH7!#NL,gQ!#[\$D!#[\~!#[\<5i!u/[iQ!#[Q$E!u/N!#XLQ!$]6A6E!#X4mi!y[+S!#Zf~!#Zf/=!#ZfCD!uXn!#VK'!t\:>O6S6F!#ZfjC!#Zf+!$Y>h?!$Z2m!$Yq$!$^p3!s[@!#tu%!#Y'$R!#rA$6G!#56'!#Xgz!s+$!#WH/!s+$c!s+$d!#<uJ!#U{'1!#U{+8O2f3!#UM04\!$UM$!#Rb&7!#Rb$6!#D:$6!s9%!#Rb:9!$V_$kf7!$VT%!#Rb9=!t'&:!#Rb8:O2S6Hf>O!#Rb+@!sX,!#Rb1HfAO!#Rb+9!$X629!#Rb&Q4`!$}G$!#Cl$;f9!#F9$!$W}~!$W}?!s+$!#Pm%!#PU&fl!#PR2fl!uR+k!#PL2fkO2Q1~Q2Hfn!#DB%IfkflfZ!%HW-X!sC+Jfmfnf=fCfKfLfSfTfefffhO!#O&$!#Lb$!#N|$Ei302zhpB213!#NN$!#OZ,!s8&W!vi&4xO2e!s8$!#Kg-!#K[:!#PD@X!#AV&!#A6'!#@h%!#@P'!}WC4GQ4M!#:i'!}79!%#<&gO2f!uB%7O4O6S6Kf0O7O6f[!$VU'Q4df[!$VP'MQ!sI'i313AI!sc$3!#br$~f0O1Q2A!%=1,Q2aQ2b!$Tg+Z!$Tg'2AfGQ2!$Ud+1Q2Hf!%5J%6LQ2K!sR$!$Td&2A!#NC%L!{_&g01LQS6MQ1A!%>Z$GO1O1f]!$YI+6NQ4cg01LoS6OQ3WQ11!~f%O2S6Pg01NHS6Q!~y&2;!s%%f[!#tS%R!$go25|!s|%S!$f|%6TO2S6Ug01NhS6VO2S6WQ6RO4Q3WQ6PQ!t%,:Q6WO1S6X!s1$UO1S6Y!sM51MfY!zc&Z!s3&HQ4ZO1S6[O2S6\!sY;!tu'4EO1S6]O1S6^O1S6_O2S6`!sK,`O1S6aO2S6b!sqC18Q1R!$i^'6cO2S6d!sJ3!v#+eO2S6f!tmD!uA$g!sY%hO2S6i!tD55s!tD,jO2S6k!s}8X!$,z$6l!s3%1HQ!un%mO2S6n!sY:!ve%o!sY,SO1S6pO2S6q!sY:1HQ6gO1S6rO2S6s!s;&qO2S6t!sY=!$mt+;!uB'uO1S6vO2S6w!sM54E!sM'xO1S6yO2S6z!u;;!vX${!sk55sO1S6|!sp'}O2S6~!trD8Q!%X|+S70O2S71!sJ/6u!s@%2O2S73!suC6^!sp'4O2S75!sp0x!s@%6O2S77!tgG!%X80!uQ'!s$/S78O2S79!sc68Q!%dU/7:O2S7;O4Q2LQ6PO1S7<!#Q2>S7=f]f\fGfKfF!$aW,;Q6U!$v}$7>!#4Y$7?!u4$jQ1m!#\,&!#3Q&\!#3Q$7@Q6TO2S7A!s`&B!#hF$kfHQ7@O2O2O1S7C!sj1GfHO2S7D!sM%1MQ2CQ7A!#]^%F!#?9$!#XA%m!#@8+!#\2$!t,,!s9$6[!sU=6_!sU5aO2S7E!sX<c!sX5e!t/>h!sU5j!sU;Y!~5$!sU0YQ6m!sU86\!sN3p!s}=6r!s}4!}|$7F!sX<v!tW5y!tW9i!sN3}!tW=70!s}472!sU>4!sU56!sU>8!sU5:!sU+3C!s1&!s$4S7GO!$he+!{T+6U!{I&H!{I&!zc21MQ2HQ7B!sL&I!#sE$HO2Q4h!t@$!s}020!s`,7>!$mT+6RO2S7J!uH6Q7?!sy%!$n$-7H!{f-S7K!wR1Z!s~-\!sJ'L!sJ1`!sJ-b!sJ'M!sJ1d!sJ-f!sJ'N!sJ1i!sJ-k!sJ'O!sJ1l!sJ-n!sJ'P!sJ1o!sJ-q!sJ'Q!sJ1s!sJ-t!sJ'R!sJ1w!sJ-z!sJ'S!sJ1{!sJ-~!sJ'T!sJ071!sJ,73!sJ'U!sJ15!sJ-7!sJ'V!sJ19!sJ-;!sJ'W!zE$S7XO2S7YO2S7ZO2S7[O2S7\O2S7]O2S7^O2S7_O2S7`O2S7aO2S7bO2S7cO2Q2c!$r;&7d!$bK+\Q!$bK-\!#{`&1X!s2+!#OI&S7eQ2j!s=&S7f!$bQ2]!s?&g!u4$Q7!%T[&!sd'hQ2n!sK+i!$bW2^!s?&jO2!u|$j!#j3/S7kQ2r!sK+l!$b]/_!#u4%!#j9'S7mQ2t!s>&S7n!$bc/`!s<$f`!sS,oQ2H!s=&S7p!sM&a!s6&q!t3$cQ!$pg%S7r!$s{+4n!v[/Q4n!v\,!s3,!t6,sQ2j!s>'S7t!$t124!$g-$S7u!v_&u!v_2vQ2n!sL,w!v`2Q4!$f:%7x!va&x!va2yQ2r!sL,z!$tH/4x!s=&{!vf0|Q2t!sB,}!$tQ/4{!s=&~Q4{!sY+8!$n8$!sB&81!sS'}!s7&!#IQ$cfi!#I&$83!#q9+j!#q9/j!#nB%Q1X!s2+!t4,4Q2j!s=&S85!$fb2k!s?&!#Vy$Q86!sf&!sd'7Q2n!sK+8!$fh2l!s?&9!vf%89!vf18:Q2r!sK+;!#q\/m!s<&<!vd/8=Q2t!sA+>!sW,6Jfn!sL,?Q6I!z;&o!sR&@Q1!$fi237O1S8AQ1jQ!$fK&!vw%BO2S8C!$e`hQ!#E2%!s%$!#q;%k!#p>6!s/%iQ3y!#n:%3{O!%KW,S8D!#nL2}Q12f2O2S8E!#n,'6Cf3!#nF-S8F!$\:Y48!#b~:6O6O7S8G!#eqY!#o'B!$Je/8H!sVB!#Vj$!#jU&O7S8I!#bq`!%?u$!%=d&S8J!#e[f?!$>I'!#cs'S8!$P7+!#ornL!s+4R!#o@$8L!$G4%6TO2S8MO3!#g@5!w3F8L!#n#,O8O8S8N!#e?[A!#d[3!#4&${f3O2S8Of4O2S8PQ!%w4$1!{U%QQ1kf2f4O!s4$R!sW$Mf5!#bS$!sW$S!s:,N!#e4$S8!#?J$!#M3,4!#M3$8U!v0$!sd%5!#>n$5Q8UO!#da-!s+>!#b_<Af0Q1~!$21,}fjf~f:f]fufxO9S8!#`$$!$1RY!s+$x!s+$!$1K%!s+$!$-I$y!s+$z!s+${!s+$|!s+$!$-m~!$-m%0Q7KQ7cQ2cQ!#QY%!#=~+7B!#=~+7I!#=v$!#I5&8W!%$q0!s>&!%2~3!x-']!x-&X!x-,S8Y!sr&Z!#:N%Z!#>8/Q2nQ!sI&!#>22!s}+^!s}&[!|7&\!t$&!#BN%8^!#:j%^!%%B3!sI&!%nQ1!s}&_!s}&_!s}&`!s}&!#AT$!%%X1!s<'!%460!sp&`!sp&b!sp&c!sp&!%s-%8d!sp,HQ!s<'!sj2a!sj&e!sj&f!sj$!sQ+!%4_$!%4z$!sN$g!sN&h!x>2!sL%c!sL&i!sL&j!#CS/8j!vX&k!x^%!s6+l!x^1!s>&!x^8fd!t1&m!t1&!#D&%8o!xV&o!xV5n!xV=fe!su&p!su&!#D9%8r!xK&r!xK5q!xK:ff!sr&s!sr&t!x@8t!x@:fg!se&u!se&!%'M%8!%'b-Q8v!x54fh!s_&w!{f%!x&,fi!uD&x!#Kc+!wY0f!w0%O!#D@%2!#H+08y!#D@$!sj%z!#Kc2!%<}$S8!$6`%8{!w@0S8|!#D@$!sK%}!#Kc2!%@-%8~!w/&~!#D@090!#D@$!sK$91!#Kc/m!vv3S92!#D=$!sT%3!#Kc/!xl%!#DD,94!#qY$!sS%5!sM&!yN%S9!$g/$cQ59!s7&7!{K/f!%<V$S98!{@098!vf,!s3,!t@,9Q2j!s>'S9:!{@5fr!s~&;!sJ&!&34$Q9<!vs19=Q2nQ!sL+>!{;5fs!sp&?!sJ&@!w#%9@!w#2AQ2rQ!sL+B!{62f!%=r$S9C!w35DQ2tQ!s?&S9E!%A[2u!s`&F!s`%9F!s`,G!vK$!s?%S9H!sZ,v!$OP$!s>%I!z|&w!#I%$9J!#L>+x!#L>/x!#L>,x!#L>29KQ2j!s=&S9L!#L>/5!v}&5<!#L409MQ2n!%4j&9N!#L4/!%4L$GQ5=!vg2OQ2r!%4q&9P!#L&/!%4,%!v[/QQ2t!%4g&9R!$>f/!%40$f|!sS,SQ5?Q12Q5!#K|2Q8AQ8CfM!#L&$9TQ1jQ!%3+&!yG%S9UQ5DQ!%2g~!$X:H!#LZ15W!$>x3t!%-\+!%12-!#Lw'q!#j'+!%1;$9V!s|&!s/+!$?v45\!%1$2H!%00+VQ!%0d&S9W!%0g55Y!s/'!%/_&!%335uO3S9X!u#4!%1J$bO2S9!sl'3w!$@U/!uA-O2S9Z!u:,!t[9!tR+V!u[4W!vY,QQ!%0x-!t++[!vI'!s/+Z!s/4[!s/a!wT-!$AFIS9\!%0jC5`f7!%0c,!#R+,!#RC'!s8&f5Q5eO4O4f<!sh042f4Q5a!%17,5c!$B<0O4S9]!%02|!$9z'S9^Q6FO7S9_!$>IC!$CCa7!$CC+5hQ5g!$C8,S9`!$C;Y!#UW9?!$;5B5m!$|:1S9a!uw[K!uwVl!%&x0S9b!uwZ!$9?E5t!x[+c!vO;@O6S9dO7S9e!u}~!u}$!#UO-7!#UO$9fQ8MO3S9!%2\7?O3S9hQ5tO3S9!zw'!%#[cg01P<Q!%#OK!$~JtNQ!$~+]4N!vX&j!#X9,S9k!u=~!u=35}!u2Z5}!$IF$9l!u20m!#`<Y!~xQAO6S9n!t{A9l!$G2/S9o!$G5<67Q5f!$I=t5k!tqBj!tq2p!$I$_!%Aj'S9qQ5n!$Hhi5i!#`N+!$S@&S9r!t$`!%>_$!$Hk'S9s!twa7Q2XQ!$|C'S9t!unf4C!#d{+!&3S'9u!t$,!};P!%;jC!~u/?Q4P!&%J+9v!#d0&!s$1S9w!$J_{[!s+$\!s+$]!s+$^!#dv%B!$Jw9B012e!s+$f!s+$g!#IL_!#eu'5!$ve$S9x!$KZ+5!$KZ+=!$K4$!#LA+y!%zr'!#R9&S9z!$zd+!${:&2If<!&]A$!sa,{!#O#'!s}$BO2S9|!$y#-Q!$I~$bO2S9}!#aC%!st'7O2S9~f?O2S:0!#YH+A!$Ls$>!$K|1Mf=!$M@$!$Lp-=!t%$O!$M@5?!&Is+!&ry$!$M92H!s|&@!$M98@O2S:1f!#VA$!sX%K!sX,bO2S:!s[/:1fLO!$M<+@!#i%$=O!$M<&@Q!$xx&@!$xx-@!#i{$A!sk$fRQ!&`a&@!$-E'!#i]F!s+>S:3!sSJ!$xJl!$x2M!$NU']!$1B$!%mT%!$ws'!$Ni'!$wf%!s>$L!$x36L!x\%!$3[$!zQ&NO!$wt%NfUfO!sL$!s~&!$wp0!sA$NfVfzf:fF!$wh'cfkflfsftp+01F!$wg1OSS:!#3:$!#m9^!$w^/!s+$!#lm$k!s+$l!s+$m!s+$n!s+$o!s+$!&]6$q!sJ-!&#o$s!s+$!&]E$u!s+$v!s+$w!sz-!#nS$!#nA~!#nADLQ7bQ7dQ7eQ7fQ7hQ7iQ7kQ7lQ7mQ7nQ7oQ!$,x$!$,n$7rQ7sQ7tQ7vQ7wQ7yQ7zQ7|Q7}Q80Q!$&[$!$&P$83Q84Q85Q87Q88Q8:Q8;Q8=Q8>Q!$#_'8!#ZW8!#Z2e!#7-%!$Sg2!#RF$8Ef1!&Jh,:5!#RBC!#HFsR!#HF_!#zI$!#F7-:6!#=oY!t{I4<!t{_!#|>%[O2O3S:!$#k+O6!#>5HS:8Q!#<F/Mf0!#9v$!$xM$f1!s9%!#9v3S:9!sY,!$xq$f2!sY%2!s9%6[O2S::!#8+8!#7,'S:;f0fjf|f[O3S:<!tq$!#z,~!#z,~!#z,<MQ7a!~j~!~j~!~jW!~UE!|c~!{}-_O2!|kfa!|k%=!|kV>!v?&!|;16_!|;5aO2S:?!|;D@Q!|1~!|1~!|1FNQ7`!|1~!|1~!|1~!|1~!|1%c!|1heO2!#;{/!|-KA!|-9c!|-5e!#JF:!|'-B!|'~!|'~!|'GOQ7_!|'~!|'~!|'~!|'~!|'%h!|'4S:C!|-Wj!|-ZD!|-9h!|-%S:E!|1/j!|1FF!|1~!|1~!|1GPQ7^!|1~!|1~!|1y!{~Q!$KmI!{>'6!{61S:G!}F~RQ5o!#:Cem!};Z!$2L$!#M8%!%Ef$!#M0-!%,r2S:I!}c/3n!#:k4m!}`FJf0fjf{f\O3S:!{N%!}j~!}j~!}j?QQ7]!#:u~!#:u~!#:uw!|Ux:7!|Jdp!|JZL!v%&!{z+::!{s3p!{sFMQ!{i~!{i~!{iFRQ7\!{i~!{i~!{i~!{it!{63r!#Lef1q!{|-S:N!|#OO!|#3!{s%r!#8{3!t3$2S:P!|1BQ!|1~!|1~!|1GSQ7[!|1~!|1~!|1~!|1~!|1%v!#Upgy!#9/YR!|-9v!#B'4y!#96ES!|'~!|'~!|'GTQ7Z!|'~!|'~!|'~!|'W!#U0X}!{FZT!{F0!#Tw0}!{8FU!{8~!{8~!{8GUQ7Y!#8=~!#8=~!#8=~!#8=~Q70!#8=f72!{uZVQ!#8=670!#8=3!%=@&!|'@W!|'~!|'~!|'GVQ7X!|'~!|'~!|'~!|'~!|'%4!|'h6!|'ZX!|'94!|'56!|'FY!|'~!|'~!|'GWQ3C!|'~!|'~!|'~!|'~!|'%8!|'h:!|'ZZ!|'98!|'5:!|'F[!|'~!|'~!|'C6@!$g[$!s$9Q2CQ6U!&6^'!s1$!%fr'CQ7>!sA+!s1$!'<s'!%LC-WfGO2Q!%PQ56X!%L],!$u?$1Q7cO!&7$%PcS:\Q7=fGO2eO7Q6MQ1AQ6N!'AI$GO1O1Q4cQ!%gc$!%fP/;Q6RQ6VO2S:]f[!%fq7:]O1S:^Q2:Q6RO1S:_!sM56bQ7F!s=4fXQ!%]f$dO2S:`O4Q!%]B+S:af^f]fGfM!%]-2R!%-G$:b!$x_$:c!st$!v+-2;Q7!$Ld$S:d!%U}'f!%S,&:e!sT,!%\f1@!%\f?7E!%[#1!#[}$!sN3fY!%Yx2d!sM+!%WA$S:fO2O!%W,4R!uH&g!uH&!tx/!}'$Q2HQ:!'D6%:h!%W,3!s}0!%W,-:b!y6+f[O2S:i!uS41MQ:c!%W+4:g!%W+-:j!z51!s},Q!%\P&S:k!v'0!zX-:`!sI'l!%R{$:mO2S:nO2!#9F~!#9F~!#9F=!$Xy2!%H#,!%GSD!%FtD!%EVD!%E%D!%DI~8L!%C}X!%F7'!$^s&S:o!%C}l8PQ8RQ8SQ!%C,-8U!%Bs0!%Cx$!$X;F!#:r'!s+$!%Br/Q!%BS~!%BS~!%BSB:jQ:nQ2cQ!#6~%!%4n+:d!%4d+:hO2Q1X!#4[+pO!%<s/!s>&!%<s58X!#7`%!%;r%:r!w]$Q:!'AA&!sk'nQ!sI&!%<i58[!sk&!'AL%:tO2Q1GQ:t!%<_3:!+0v2!#9\$8_!sh&!'@y6Q:!'@z4!s[$b!s[&!%<5%:!%<K/:!%<K28e!%AE38g!vs28i!%@s0!%<b%:w!v~%!s6+x!v~1!s>&!v~38!%:c%:y!vs&y!vs4!sI&!vs38!+5F%:!$^U%:!'M'48!+5A58s!v]78!+5258!vq&8!+4}/8!+4}/8!'D]+8xQ8yQ8zQ8|Q8}Q90Q91Q92Q93Q94Q!%<f$!%<\$97Q99Q9:Q9=Q9>Q9AQ9BQ9DQ9EQ9GQ!%8u$!%8c$9JQ9KQ9LQ9MQ9NQ9OQ9PQ9QQ9RQ!%6&BQ9TQ!%5i~!%5iN!%/d,!%-=D!%,ID!%+ED!%'<D!%&8D!%%%~U!v4$fQ4=Q!%$I6!$q>~!$q>~!$q>E9xQ9yQ9zQ9{Q!$os-9}Q!$oM,!$k^~!$k^dQ!$iR~!$iR~!$iR~!$iRF:kQ:m!$KV~!$KV~!$KV~!$KVp:=!#Fc0!$,yP{!uD&!$J[':?f2O2Q!$,aC|!$JC~!$JC~!$JCC:l!#b@~!#b@~!#b@~!#b@$:G!yoK}!yo'IQ1jQ!%iC%!$4\%!$G42!yv7~!#`3~!#`3~!#`3JQ2CQ6R!#_w+R!#_w0:b!sA+!s1$!#_w6:]fGO2Q!#YD5:^!#XE,_!#[C%:nO2O2eQ:\Q:a!#_r%f<O6O!&s;$!&pj%!x/$~f0O1i321si331li341gn200113200021113311134i352s!&Jz$!',M$Y!&Jz$>Q!+bT$!'yW,;fV!%Y3$;0!&J{+>Q2GfC!#[|&f0Q2HQ;0!#Ic$;1Q2K!s4$!v8,>Q1MQ;1!#[p$BO2!#b'$fXQ1ufCO!+d='!s1$S;2!&M5$!s4&3!#bA8!%0i$W!%-I$;4!%c#$;5!#bV$;6Q;4!#bW7;6O1S;7!s1$5O1S;8!&Ac7U!%X\$;9!s3%6[O2S;:!sQ:6_O2S;;!s3&aO2S;<!sQ;cO2S;=!s3&eO2S;>!sQ;hO2S;?!s3&jO2S;@!sQ8T!&H}$;A!s3%6mO2S;B!sQ:!u@%C!s3&pO2S;D!sQ;rO2S;E!s3%1qO2S;F!sQ;vO2S;G!s3&yO2S;H!sQ;!uM$I!s3&}O2S;J!sQ:70O2S;K!s3&2O2S;L!sQ;4O2S;M!s3&6O2S;N!sQ;8O2S;O!s3&:O2S;P!#gl/!%Ut7;QfYfXfCfGfB!#h$/;!%x&$S;!#e^%;S!t8$!#h$0!zk%X!zk&T!zk&!&Fj%;V!'/x$kfDQ;T!#ct%;W!sj1GfDO2S;X!sM%!#hH$;U!&F0BV!$}U$!t,+!s9$!&F0<V!$to$!sU2!{7$Y!sX<c!sX5e!t/>h!sU5!&F0;U!$YZ$!sU/U!&F0:;:!sN3!&F0;U!$H\$!sU1!{G%Z!sX<v!tW5!&F08;?!sN3!&F0;U!$/n$!sU1!&F0<U!$#@$!sU26!sU>8!sU5!&F0G;!y9$!#8+$!{T,;5!{I&\!{I&!zc2!#n%$;V!sL&!%:q%!tN+2GO2S;^!tJ$!t/0!#n3-;RfC!sW%CQ;!~3$_!uR6Q;S!t'%!sR+1MQ;\!#n4-;`!w\19!s~-:!sJ'a!sJ1;!sJ-<!sJ'b!sJ1=!sJ->!sJ'c!sJ1?!sJ-!&Q9&;d!sJ1A!sJ-B!sJ'!#qq0;C!sJ-D!sJ'f!sJ1E!sJ-!#p\&;g!sJ1G!sJ-H!sJ'h!sJ1I!sJ-J!sJ'i!sJ1K!sJ-L!sJ'!#r<0;M!sJ-N!sJ'!#r</Q;O!sJ-P!sJ'!#r=%;mO2S;nO2S;oO2S;pO2S;!}R$rO2S;sO2S;tO2S;uO2S;vO2S;wO2S;xO!+,h&W!%qo,;y!%v%/X!#@Y%z!#dN/;z!#cW%Q1X!s3,!%I[';{Q2j!s>'S;|!#hN3D!s@&!+n\%;!&@S$!%qD';~Q2n!sL+<0!#hI3!#ie%<1O2Q1GQ<1!%r+0<2Q2r!sL,!%yA,2i!%q~-<4Q2t!+ud'<5!sN-mQ2!+7~'S<6Q!+<1$2!&F4%f^!#@|$<7!%u++_!%u+/_!%u+&6!%Ll-<8Q2j!'5`&<9!&B=2!'5R$S<!+,3%<:!%u/0<;Q2n!sK+<!%u//6?!v%%6?!v%2=Q2r!'6%&<!&AZ,2z!v$0?Q2t!+ss&<@!sM-}fc!sL,AQ2H!+sa&<BQ12Q30Q!#O-1!#emj!#?h&!s%-!%t41!'3V/HQ1!+fV$<CQ3g!%s=+h!%p}29Y!sC,!%re'w!s:2<CQ3x!s:6iO3Q!+gZ0!&Bx2<!&Bx3!%o3-1!%ny-f2!%ou53~!&C:1<E!$u4C!#YE8!&C:<8O6O7S<F!#g2C!#ZFU!%jf%!'\M&!tQ;9!tQ%G!#h]~12Q6G!%jD,OQ5}!%m_-<H!tLC!#|8@Qg01QhS<I!%%J,<!#~M+!&A?$!#icg!#i?&!#ha;jQ8Of6O2S<K!#3X'f6!'V-$S<L!'SW/3!'SW'9~!'VN-S<M!#Q-$f7!#>i$4O2S<N!ss$Mf7!#}T$!t2$O!s:,!,R'%S<!&\3$!#I2,6!#I2$<Q!&B/,!%Z#'<QO!#~;I!#j7T!#ik%!,6S'IO2Q1~!+VU1qf^frf:!+VQ%iflO>S<!#X0$!#Z$^!#YD$!#Z$-!#`Hu;`Q;xQ2cQ!#MX%!#=G+;V!#==+;]!#=5%V!#=51Q2j!s;'!&B+;Y!x'&S!&B+,<T!#;n%!,#%%<U!#=L/Q2nQ!sI&!&B+;Z!s}&V!s}/W!s}&X!#=c%X!#{93!sI&!#=5+7!+=N1!&E1+!sH'8WQ7B!sH+7!#bR$Z!{h$cQ8\!vV28`!#~=0!&]K$!v^%!s3+!#~7/`!v^88c!uB&Y!vA&Y!vA4!sI&!#~73f!s`&Z!u|&Z!#~74f!uZ22HQ!&Ba&!#~71h!v+3lQ8j!sH+8k!s:$o!v+&!&]P&<[!&_h,x!v/,7{!v#%!&]E%!#37-\Q2j!&]]'<]!v,07~!uz%7~!uz0S<^Q2n!&]_'<_!v$08!w;$GQ82!#@U1`Q2r!&^''<a!u{050!u{3S<bQ2t!s?'S<c!$%:/51!sV%51!sV,d!so$!s?%S<e!sP'!#G;%<f!vJ%!&]4&<g!#C~+m!#C~+8<!vH$!&]%%!vG/hQ2j!&]@&<i!#C~/6J!vF%6J!#Ct1jQ2n!'2F&<k!#Ct/8!&=f%8!&=f1<lQ2r!&]|&<m!&9}/p!s<$!vC0nQ2t!s>&S<o!&9}/q!s<$fq!sS,pQ2H!s=&S<q!sM&r!s6&rQ1!$'5<!$'/~!$'/E!s%%!#Dj1!&8''!&6E+[O3S<s!&6H+!#DR2f!&:@/x!#D11S<t!t2&!s/+!&:-'!+ER'!&7c'!+Cg/w!so,!&8F4!+FW&!+C:'!+By'!+BC'9Y!tt-!&9Y1!&8Q&<u!tl'!s/O!vM5!v?5!&;D/!v45v!t4=v!s/4u!va3<v!&9DK<w!#HG>2f4Q!+Be%!+BD/!+A{,5e!&9b-!#HJ$x!#HJY9^Q9dO7S<y!#F_Z!&89U!'TV'5mO3!&8D1<z!#IcY9cQ9nO7S<{!#Hy~1!&4U,!,&p:F!+802S<|!#L0}w!#L0&5fO7S<}!$5O~12Q!&76-9hQ5wO3S<~!$5]4!u_Q!&/BB4BQ4!&=20=0!xV~!xV,9g!$K?$!&==+x!+ER$=1!ujL!$`$FFQ4PO3Q!#Nb-!s}C!&8$D!&6>r5nQ!&5NBrO!&5NtvQ!&4y>9qQ65!tDG!&3lD!&3?D!&2jD!&22\{Q!&1R;=2!s93!$?>~!$?>'_!s+$`!#U1/B!&1b~!s%,!#EL${f6!&0f$S=3!&1h+6!#FH'f?!#T[$!#D+'=!,h+'Zf>!&,U$S=5!#VU/8!+'-1=!+-H$!si,6!si,?!#oL$S=7!&1p2!'Uc$S=8!&1p18O2S=9!tF%:!#L8'1jfGQ8BO2S=;!sp2Q2;f<!ss&<!#P}+Q1MQ=9f!sY$=!#MJ+>Q1MfAQ2FO2S=>!'X}0@!%wk$!#ek$f:Q:2!#Wb/!sO%fBf;!sG%;Q1MfB!'Xv;M!s|&C!&2c8CO2S=?fN!s<$!sX%P!sX,!'Xv0=?f!#Y=$!sF+\!+2\%!x>%CQ!&2`&C!&2`-C!#ZT$D!tE+=>fB!u2%B!sF%!&2hj=@!s_V!$F<l!++@-!&3$Up+01A!&2o,1!&2W&AO!&39,@!&2y6!#N]%1Zf!z6$kfM!#QX%kf!&d?%1~f@fFfMfTfG!sX$!t<&!#]7'?p+01Cp+01BfNfnfUf:fEf=fLf<fSf;fZf[f_f`fgfhfyfzf{f|OWS=ApB!#]Yar!#\],!$HS4!$G{~!$G{m;aQ;wQ;yQ;{Q;|Q;~Q<0Q<2Q<3Q<4Q<5Q!#r11<7Q<8Q<9Q<;Q<<Q<=Q<>Q<?Q<@Q<AQ!#oQ|Q:8Q:;f0f^fpfOO3S=B!u;$!#bb~!#bbhbQ;v!w#~!w#m>Q:@Q!vu~!vuqcQ;u!vu~!vumAQ:B!vu~!vurdQ;t!vu~!vumDQ:F!vu~!vureQ;s!vu~!vumHQ:Jf0f^fofPO3S=C!u;$!w#~!w#jfQ;r!w#~!w#mLQ:MQ!vu~!vuqgQ;q!vu~!vumOQ:Q!vu~!vurhQ;p!vu~!vumRQ:S!vu~!vuriQ;o!vu~!vumTQ:U!vu~!vurjQ;n!vu~!vumVQ:W!vu~!vurkQ;m!vu~!vumXQ:Y!vu~!vurlQ3C!vu~!vumZQ:[!vu~!vun!%I@D;5!$h+'!s1$!$hG,;!$hb+;R!$hG9;6fCO2Q!$SW5;7!$NO,8O2!$TQ$xO!$hG&;QfC!%I;-;2fZ!$ex'Q!$ex:;4!$ec$=DfW!$eb7=DO1S=EQ2:Q;4O1S=!$b=5;<Q;Z!%I;4TQ!$bt$dO2S=G!%I;0=HfZfYfCfI!$`924!$7J$=I!$/n$=JQ1!$`93;T!sK&K!$W`'fX!v1%S=!'uB,!$_q1T!$_q?;Y!$^21!%I;9U!$]'2!%I;3=MO!$Z864!uH&N!uH&=!'w<0!$Z8$=K!sL&O!$Z8+!$Z-%!s}0!$Z--=!$Un+fWO2S=P!uS41MQ=J!$Z,4=N!$Z,-=!'vq0;<!z0-!$_[%S=!'vq/fT!sI,=G!sI'S!$U|$=TO2S=UO2!#43~!#43i!#o};!$Ms,!$M,D!$LND!$KED!$JAD!$Ig,!%G%$O!$Ig~!$Ig&<KQ<LQ<MQ<NQ<OQ!$HL-<Q!$H:0f6O!$H9~112BQ!$G`~!$G`n=QQ=UQ2cQ!#5#%!$A#+=K!$A#+=OO2Q1X!~\'!$D$0!s;&!$G`5<S!#5^%!$fM%=W!wH$Q=!$F<$!$D3-!sI&!$GN5<V!sk&X!sk&!+jb%=Y!$D>3!sI&!$@i+:c!$D61!%Ir'!sH+pQ:!'aG+:h!s:$rQ1!$G<$[!v228_!$G<0!'~6$!v:%!s3+!$G</_!v:88!%[I%=!'e]%=!'e]5b!v/88e!s`&[!u|&[!$G<4e!uZ22H!%Hm'!$G<1g!v+3xQ8i!v+,w!s:$y!|m$[Q<\Q<]Q<^Q<_Q<`Q<aQ<bQ<cQ<dQ!$DM$!$DB$<gQ<hQ<iQ<jQ<kQ<lQ<mQ<nQ<oQ<pQ!$A^$!$AT~!$ATi!$<',!$;:D!$:sD!$9dD!$9ED!$8'D!$7:~!$7:$fQ4=Q!$7+M!$6;~!$6;-f!$6;'!$6,6!$/<~!$/<~!$/<[=3Q=4Q=5Q=6Q!$,i-=8Q!$,C,!$,91=<!$,#$!$+u,!$$~~!$$~|Q!#~s~!#~s~!#~sr=RQ=T!#Sj~!#Sjk{Q:|!#s+~!#s+o=S!#Wa~!#Wan}Q:~!#Wa~!#WavQ2CQ;4!#W2+4!#WM0=I!sA+!s1$!#WM6=DfCO2Q!#Pw5=!%$z,=!%$z%Q=UO!#WM&=H!#WM%f8!%@n'!%@h$Yf0O1!%@Y8pB2135i362N!u{$36i372NA!s2$7i383SP!v0$38Q21f@!/&@%fB!s/'1f0!,>z$!t8$2O4i392W!s4$39i3:2E!s2%:!sP$2n201100001012!s/$00i3;2a!%B,$;i3<4SAR'!s4$<i3=4PV!s4&=i3>2A!xU$3>i3?2A!tg%?i3@2NX!t4$@i3A2HC!s2$!#:U$!,H|$0i3B5KEEP!t[%Bi3C4NEW!s[%Ci3D3WM4!s3$Di3E3MU!s3%Ei3F3WM3!s3$Fi3G3MU!s3%Gi3H3SZ!sM%Hi3I3SZ0!s3$Ii3J3SAR!s3$Ji3K3PV!s3%Ki3L3LO!tf$3Li3M4SP!,Kl$3Mi3N4SP47!s4$Ni3O3LOS!s3$Oi3P3LOH!s3$Pi3Q2HP!s2$Qi3R1!sJ%Ri3S2pv!s2$Si3T2lo!s2$Ti3U3spZ!s3$Ui3V2m!u$%Vi3W2m!uA%Wi3X2m!v7%Xi3Y1m!s1$Yi3Z2FK!s2$Zi3[3LBL!s3$[i3\2LB!s2$\!s+$2i3]3RNG!s3$]i3^1!sP%^o").
Qed.
End ZcIInitKit14.
