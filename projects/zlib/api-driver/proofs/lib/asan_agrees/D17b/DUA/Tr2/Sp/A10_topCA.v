(*              r2 EDITION (          ; row A_A10 helper; owner               ;           's split       ):           's
   e12 relabel base          over the r2 walk (front Sp/A10_segA          = W1 A10_segA1          + W2 A10_segA2         ),
   A10_topDA          and A10_topHA           A4_curA.X -> D17b.DUA.Tr2.Pf.A_A04_cur.X (         's r2 home, same names).
   CHANGED STATEMENTS (row-internal; r2 frame and register roles; A_A10_stmt and ArmStmtA.ascrA untouched; the principle
   agreed by the owner and           ,        -       ):
   - aflo_set6_10 -> aflo_set7_10. OLD: six scratch words 136, 144, 152, 160, 224, 240 under one munch, ax_496 carried.
     NEW: seven words 136 .. 176 and 248 (r2 ascrA; written at target_run + 0x3778 .. + 0x3820), ax_424 carried.
   - c8x6_cbA: NEW local helper (six frame words as 8-byte runs); c8x4_cbA unchanged.
   - p10o_callA. (1) X4, OLD: ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (sh (pv+8)) (sh pv) (pv+24) (pv+8) (sh (pv+32))
     (pv+32) (ax_496 X); NEW: ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (sh pv) (pv+24) (zlength inb) (pv+8) (sh (pv+32))
     (sh (pv+8)) (pv+32) (ax_424 X), the values of A10_segA1.a10o_s5's post-frame (152 = n_in = zlength inb), 424 carried
     (W2 parks s4 there only at + 0x3c0c, after A10_T). (2) the K3 register file, OLD (11-15 roles): t0 = zlength inb,
     a6 = bb mod 7, s2 = pv, s8 = SHB, s11 = V; NEW (a10o_s5's pre-state): a5 = bb mod 7, a7 = zlength inb, s3 = pv,
     s6 = SHB, s10 = V. (3) the A10_T register file of the continuation, OLD: a4 = zlength inb, s2 = pv, s3 = fl,
     s4 = sh (pv+8), s6 = rc, s8 = cap, s9 = sh (pv+24), s11 = V; NEW (the chain a10o_s5 -> dfl10A -> a10o_s6 ->
     hset10o_closeA, = A10_segA2.a10o_s7's pre-state roles): a4 free, s2 = fl, s3 = pv, s4 / s7 / s9 / s11 carried from
     K3, s5 = sh (pv+24), s6 = rc, s8 = cap, s10 = V; the continuation quantifies one more free word (w14). (4) binders
     renamed to the positions. Every other conjunct unchanged. sh x := Z.shiftr x 3 + SHB. K3 is target_run + 0x374c
     and A10_T + 0x3bf8 (the + 0x39f4 / + 0x3f84 in the older comments below are the 11-15 image's).
   The comments below are the e12 text's. *)
(*        (G2 piece 4): ARM 10 [def_push] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run), THE TOP's
   CALL PART: from target_run + 0x39f4 (after the three inlined reads) to the tail entry A10_T, at       's phase
   invariant with no new block. SPECULATIVE AND UNREAD.
   THIS IS THE PATCHED                             (      ; the mover's twin                               ) RESTATED
   FOR THE INLINED ARM. WHAT DIFFERS:
   (1) NO dsl_step FRAME AND NO FAKE FRAME OF ITS OWN: the context is F itself; sp = ac_sp F - 704 = target_run's
       frame base; the invariant's frame is target_run's whole frame `aframe_cells (ac_fr F) T X (wz hn) ..`. The
       cursor piece (A10_segA.a10o_s5) writes SIX of its scratch words (136, 144, 152, 160, 224, 240) in one walk:
       the frame after it is the same cells at the scratch record X4 (my `aflo_set6_10`, a local lemma: TO BE
       REPLACED BY AFrameWA's if        states a many-words form; asked           ).
   (2) PATCH 14's GUARD IS GONE: no call of dslp_deflate_bad, no refusal block (REFUSE, EKP, GBAD, GBSLA and
       exit_kitA are not hypotheses here). The model's test `dslp_deflate_bad .. = false` is supplied by the
       never-fires law ZdNoGuardU.rdi_deflate_bad_false over       's ATopKitA.srep_defA_rdiA at the slot's
       representation; deflate's contract takes it as its last premise, as in the patched text.
   (3) the walks are the original's (a10o_s5, a10o_s6), the deflate call is A10_topDA.dfl10A, the inlined dsl_hset
       is A10_topHA.hset10o_closeA; the cursor close is       's A_A04_cur.cur_closeA with the stack bound sp + 248.
   (4) the 16-bit value is the two inlined bytes: cap = (b0 + 256 * b1) mod 16385.
   LOCAL COPIES, marked: `pay_arena_tail20`, `blk_apart_split20` (the mover's twin                               
   l.57-63, l.91-111, word for word: TO BE REPLACED BY       's ATopKitA's, the lead's ruling).
   The lines not named above are the twin's, spliced by line range. No admitted proof, no axiom, no parameter. *)
(* EDITION 2 (row owner               's re-cut,                  ; SUPERSEDES         ): r2's OP: the model is
   A10_modelA2.p10A_callM_r2 (r2's op_def_push_r2 has no patch-14x guard), so the guard step `rewrite NB. cbv iota.` is
   gone; NB stays (A10_topDA takes the guard's answer as a premise, a true model fact). Nothing else changed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA LibRepFullA FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit TreesApiF6a DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_refileS A_refileOS RelroLawsA A_zallocA A_hsiteS A_hsiteA A_ksiteA ShadowKitA ArmFrameA A10_segA A_refileA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A10_modelA2.   (* r2: op_def_push_r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A10_topDA A10_topHA ATopKitA ASegKitA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdNoGuardU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A04_cur.   (*          's r2 home of A4_curA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).

(** dsl_step's flushes[fl] = fl (U's A10_push.def_flushes_mod7) *)
Lemma def_flushes_mod7c : forall b, 0 <= b < 256 -> ZArmsGen.def_flushes (Z.to_N b mod 7) = b mod 7.
Proof.
  intros b Hb. assert (R : (0 <= b mod 7 < 7)) by (apply Z.mod_pos_bound; lia).
  replace (Z.to_N b mod 7)%N with (Z.to_N (b mod 7)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  assert (C : b mod 7 = 0 \/ b mod 7 = 1 \/ b mod 7 = 2 \/ b mod 7 = 3 \/ b mod 7 = 4 \/ b mod 7 = 5 \/ b mod 7 = 6) by lia.
  destruct C as [E | [E | [E | [E | [E | [E | E]]]]]]; rewrite E; reflexivity.
Qed.

(** a granule of a zero-shadow slice reads 0 (shz0_gran20) *)
Lemma shz0_gran10 : forall m P len k, shz0 psegs m P len -> P mod 8 = 0 -> 0 <= P -> P + len <= 2 ^ 60 ->
  0 <= k -> 8 * k + 8 <= len -> u8ro psegs m (Z.shiftr (P + 8 * k) 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros m P len k SZ P8 P0 PT K0 KL.
  pose proof (ShadowKitA.shz0_sub psegs m P len (P + 8 * k) 8 P0 ltac:(lia) ltac:(lia) ltac:(lia) PT SZ) as S1.
  unfold shz0 in S1.
  assert (N1 : nshz (P + 8 * k) 8 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((P + 8 * k + 8 - 1) / 8) with ((P + 8 * k) / 8) by (clear - P8 P0 K0; Z.div_mod_to_equations; lia).
    replace ((P + 8 * k) / 8 - (P + 8 * k) / 8 + 1) with 1 by lia. reflexivity. }
  rewrite N1 in S1. exact S1.
Qed.

(** the shadow byte of flushes[fl] (flush_sh20 for the 7 entries: the last granule is partial) *)
Lemma flush_sh10 : forall m fl, shz psegs m A10_segA.A_FLUSHES10 28 -> 0 <= fl < 7 ->
  exists kf, u8ro psegs m (Z.shiftr (A10_segA.A_FLUSHES10 + 4 * fl) 3 + SHB) [Z_to_bv 8 kf]
    /\ (kf = 0 \/ (1 <= kf <= 7 /\ (A10_segA.A_FLUSHES10 + 4 * fl) mod 8 + 3 < kf)).
Proof.
  intros m fl (r & SL & U) FL. unfold shz_bytes in U.
  replace (nshz A10_segA.A_FLUSHES10 28) with 4%nat in U by (vm_compute; reflexivity).
  cbn [Nat.pred repeat app] in U. unfold u8ro, shadow_of in *.
  change [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 r]
    with ([Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 r]) in U.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app in U. destruct U as [U0 U123].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app in U123. destruct U123 as [U1 U23].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app in U23. destruct U23 as [U2 U3].
  cbn [length Z.of_nat Pos.of_succ_nat] in U1, U2, U3.
  assert (C : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4 \/ fl = 5 \/ fl = 6) by lia.
  destruct C as [E|[E|[E|[E|[E|[E|E]]]]]]; subst fl.
  - exists 0. split; [exact U0| left; reflexivity].
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (A10_segA.A_FLUSHES10 + 4 * 1) 3 + SHB) with (Z.shiftr A10_segA.A_FLUSHES10 3 + SHB) by reflexivity.
    exact U0.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (A10_segA.A_FLUSHES10 + 4 * 2) 3 + SHB) with (Z.shiftr A10_segA.A_FLUSHES10 3 + SHB + 1) by reflexivity.
    exact U1.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (A10_segA.A_FLUSHES10 + 4 * 3) 3 + SHB) with (Z.shiftr A10_segA.A_FLUSHES10 3 + SHB + 1) by reflexivity.
    exact U1.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (A10_segA.A_FLUSHES10 + 4 * 4) 3 + SHB) with (Z.shiftr A10_segA.A_FLUSHES10 3 + SHB + 1 + 1)
      by reflexivity.
    exact U2.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (A10_segA.A_FLUSHES10 + 4 * 5) 3 + SHB) with (Z.shiftr A10_segA.A_FLUSHES10 3 + SHB + 1 + 1)
      by reflexivity.
    exact U2.
  - exists r. split.
    + replace (Z.shiftr (A10_segA.A_FLUSHES10 + 4 * 6) 3 + SHB) with (Z.shiftr A10_segA.A_FLUSHES10 3 + SHB + 1 + 1 + 1)
        by reflexivity.
      exact U3.
    + unfold shz_last_ok in SL. destruct SL as [SL|SL]; [left; exact SL| right].
      unfold A10_segA.A_FLUSHES10 in *. cbn in SL |- *. lia.
Qed.

(** two words of in-range values agree only if the values do *)
Lemma wz_inj10 : forall a b, wz a = wz b -> 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 -> a = b.
Proof.
  intros a b E Ha Hb. apply (f_equal (@bv_unsigned 64)) in E. rewrite !Z_to_bv_unsigned in E.
  unfold bv_wrap, bv_modulus in E. change (2 ^ Z.of_N 64) with (2 ^ 64) in E.
  rewrite !Z.mod_small in E by lia. exact E.
Qed.

(** the stream's four cursor cells, kept by a store outside them *)
Lemma curs_munch10 : forall W (m m' : mem) pv DI ni DO oc, munch W m m' ->
  (forall x, pv <= x < pv + 36 -> outside W x) ->
  ZdDeflRepA.zs_cursorsA m pv DI ni DO oc -> ZdDeflRepA.zs_cursorsA m' pv DI ni DO oc.
Proof.
  intros W m m' pv DI ni DO oc MU OUT (C0 & C8 & C24 & C32).
  unfold ZdDeflRepA.zs_cursorsA in *.
  split; [| split; [| split]];
    (eapply ShadowKitA.rw_cells_munch; [eassumption| exact MU|]; intros x Hx; apply OUT; cbn in Hx; lia).
Qed.

(** re-filing a slot moves no meter (A4A.mfA_hput4 at A_refileS.refile_dA) *)
Lemma mfA_refile10 : forall (d : DS) slot z ds n, d_pc d <= d_fe d -> mfA 0 d (A_refileS.refile_dA d slot z ds n).
Proof.
  intros d slot z ds n LE. unfold A_refileS.refile_dA. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia. all: exists []; reflexivity.
Qed.

Ltac zl10c := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

(** a disjunctive fact kept out of every lia's case split until a goal unfolds it (A_ipushCA's HIDE20) *)
Definition HIDE10c (P : Prop) : Prop := P.
Ltac hide10c H := let T := type of H in change (HIDE10c T) in H.

(* ---- LOCAL COPIES, TO BE REPLACED BY       's ATopKitA's (Orig/DUA/Sp/A_ipushPA l.57-63, l.73-77, l.91-111) ---- *)
(** the payload arena of an arena ending in the four scratch blocks is what precedes them *)
Lemma pay_arena_tail20 : forall (LA0 : list ablk3) b4 b3 b2 b1, A_hsiteS.pay_arenaA (LA0 ++ [b4; b3; b2; b1]) = LA0.
Proof.
  intros LA0 b4 b3 b2 b1. unfold A_hsiteS.pay_arenaA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 4)%nat with (length LA0) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r.
Qed.

Section P20L.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** two live heap blocks from two separate pieces of the heap's list lie apart (AI_blocks_nodup, AI_blocks_disjoint) *)
  Lemma blk_apart_split20 : forall L RNG st (LP L1 L2 LS : list ablk3) FK m (b1 b2 : ablk3),
    AHEAPa L RNG st (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK) m -> In b1 L1 -> In b2 L2 ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros L RNG st LP L1 L2 LS FK m b1 b2 HP H1 H2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros E. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.nodup_app_lA in ND.
      rewrite app_assoc in ND. apply NoDup_app_remove_r in ND.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.nodup_app_disjA _ _ (to_ablock b1) ND);
        [apply in_map; exact H1| rewrite E; apply in_map; exact H2]. }
    assert (I1 : In (to_ablock b1) (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; left. exact H1. }
    assert (I2 : In (to_ablock b2) (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left.
      exact H2. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP I1 I2 NE) as D.
    destruct b1 as [[p1 A1] n1], b2 as [[p2 A2] n2]. unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.
End P20L.

(** four frame words as four 8-byte runs (ASegKitA.c8_cb8S four times) *)
Lemma c8x4_cbA : forall segs (m : mem) A (a b c d : word), rw_cells segs m A [C8 a; C8 b; C8 c; C8 d] ->
  rw_cells segs m A [CB 8 (le8 a); CB 8 (le8 b); CB 8 (le8 c); CB 8 (le8 d)].
Proof.
  intros segs m A a b c d H.
  change [C8 a; C8 b; C8 c; C8 d] with ([C8 a] ++ [C8 b] ++ [C8 c] ++ [C8 d]) in H.
  change [CB 8 (le8 a); CB 8 (le8 b); CB 8 (le8 c); CB 8 (le8 d)]
    with ([CB 8 (le8 a)] ++ [CB 8 (le8 b)] ++ [CB 8 (le8 c)] ++ [CB 8 (le8 d)]).
  apply Startup_kit.rw_cells_app in H. destruct H as [H1 H].
  apply Startup_kit.rw_cells_app in H. destruct H as [H2 H].
  apply Startup_kit.rw_cells_app in H. destruct H as [H3 H4].
  apply (proj2 (Startup_kit.rw_cells_app segs m A _ _)). split; [exact (ASegKitA.c8_cb8S _ _ _ _ H1)|].
  apply (proj2 (Startup_kit.rw_cells_app segs m _ _ _)). split; [exact (ASegKitA.c8_cb8S _ _ _ _ H2)|].
  apply (proj2 (Startup_kit.rw_cells_app segs m _ _ _)). split; [exact (ASegKitA.c8_cb8S _ _ _ _ H3)|].
  exact (ASegKitA.c8_cb8S _ _ _ _ H4).
Qed.

(** six frame words as six 8-byte runs (c8x4_cbA, then ASegKitA.c8_cb8S twice); r2: the slots 136 .. 176 *)
Lemma c8x6_cbA : forall segs (m : mem) A (a b c d e f : word), rw_cells segs m A [C8 a; C8 b; C8 c; C8 d; C8 e; C8 f] ->
  rw_cells segs m A [CB 8 (le8 a); CB 8 (le8 b); CB 8 (le8 c); CB 8 (le8 d); CB 8 (le8 e); CB 8 (le8 f)].
Proof.
  intros segs m A a b c d e f H.
  change [C8 a; C8 b; C8 c; C8 d; C8 e; C8 f] with ([C8 a; C8 b; C8 c; C8 d] ++ [C8 e] ++ [C8 f]) in H.
  change [CB 8 (le8 a); CB 8 (le8 b); CB 8 (le8 c); CB 8 (le8 d); CB 8 (le8 e); CB 8 (le8 f)]
    with ([CB 8 (le8 a); CB 8 (le8 b); CB 8 (le8 c); CB 8 (le8 d)] ++ [CB 8 (le8 e)] ++ [CB 8 (le8 f)]).
  apply Startup_kit.rw_cells_app in H. destruct H as [H1 H].
  apply Startup_kit.rw_cells_app in H. destruct H as [H5 H6].
  apply (proj2 (Startup_kit.rw_cells_app segs m A _ _)). split; [exact (c8x4_cbA _ _ _ _ _ _ _ H1)|].
  apply (proj2 (Startup_kit.rw_cells_app segs m _ _ _)). split; [exact (ASegKitA.c8_cb8S _ _ _ _ H5)|].
  exact (ASegKitA.c8_cb8S _ _ _ _ H6).
Qed.

(** target_run's frame below the out slot after arm 10's cursor piece (r2): SEVEN scratch words written under ONE munch,
    136 .. 176 and 248 (A10_segA1.a10o_s5's post-frame, target_run + 0x3778 .. + 0x3820), ax_424 carried.
    A LOCAL LEMMA (AFrameWA.aframe_setsA states the same over aframeA) *)
Lemma aflo_set7_10 : forall {rc : runConstT} (m m' : mem) (S1 FB : Z) (T : atrsA) (X : ascrA) (W : list (Z * Z))
    (v136 v144 v152 v160 v168 v176 v248 : Z),
  rw_cells psegs m S1 (aflo_cells FB T X) -> munch W m m' ->
  (forall x, S1 <= x < S1 + 136 -> outside W x) -> (forall x, S1 + 184 <= x < S1 + 248 -> outside W x) ->
  (forall x, S1 + 256 <= x < S1 + 568 -> outside W x) ->
  rw_cells psegs m' (S1 + 136) [C8 (wz v136); C8 (wz v144); C8 (wz v152); C8 (wz v160); C8 (wz v168); C8 (wz v176)] ->
  rw_cells psegs m' (S1 + 248) [C8 (wz v248)] ->
  rw_cells psegs m' S1
    (aflo_cells FB T (ASCRA (ax_112 X) (ax_120 X) (ax_128 X) v136 v144 v152 v160 v168 v176 v248 (ax_424 X))).
Proof.
  intros rc m m' S1 FB T X W v136 v144 v152 v160 v168 v176 v248 FLO MU O1 O2 O3 N136 N248.
  set (cs := aflo_cells FB T X) in *.
  assert (E : aflo_cells FB T (ASCRA (ax_112 X) (ax_120 X) (ax_128 X) v136 v144 v152 v160 v168 v176 v248 (ax_424 X))
              = firstn 17 cs ++ [C8 (wz v136); C8 (wz v144); C8 (wz v152); C8 (wz v160); C8 (wz v168); C8 (wz v176)]
                ++ firstn 8 (skipn 23 cs) ++ [C8 (wz v248)] ++ skipn 32 cs) by reflexivity.
  rewrite E. clear E.
  pose proof (A_tr_closeA.rw_cells_takeA m S1 cs 17 FLO) as P1.
  pose proof (A_tr_closeA.rw_cells_takeA _ _ _ 8 (A_tr_closeA.rw_cells_skipA m S1 cs 23 FLO)) as P2.
  pose proof (A_tr_closeA.rw_cells_skipA m S1 cs 32 FLO) as P4.
  change (Z.of_nat (cells_size (firstn 23 cs))) with 184 in P2.
  change (Z.of_nat (cells_size (firstn 32 cs))) with 256 in P4.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' S1 _ _)). split.
  { apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P1 MU). intros x Hx.
    change (Z.of_nat (cells_size (firstn 17 cs))) with 136 in Hx. exact (O1 x Hx). }
  change (Z.of_nat (cells_size (firstn 17 cs))) with 136.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 136) _ _)). split; [exact N136|].
  change (Z.of_nat (cells_size [C8 (wz v136); C8 (wz v144); C8 (wz v152); C8 (wz v160); C8 (wz v168); C8 (wz v176)]))
    with 48.
  replace (S1 + 136 + 48) with (S1 + 184) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 184) _ _)). split.
  { apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P2 MU). intros x Hx.
    change (Z.of_nat (cells_size (firstn 8 (skipn 23 cs)))) with 64 in Hx. apply O2. lia. }
  change (Z.of_nat (cells_size (firstn 8 (skipn 23 cs)))) with 64. replace (S1 + 184 + 64) with (S1 + 248) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 248) _ _)). split; [exact N248|].
  change (Z.of_nat (cells_size [C8 (wz v248)])) with 8. replace (S1 + 248 + 8) with (S1 + 256) by lia.
  apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P4 MU). intros x Hx.
  change (Z.of_nat (cells_size (skipn 32 cs))) with 312 in Hx. apply O3. lia.
Qed.

Section P10C.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable RESV : list (Z * Z).
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation AX8 := (ax8A LIB LibRepA.hpA AI glob_shzA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the re-files: the cursor stores in place (A4_curA), and the slot after deflate with sc_out written *)
  Hypothesis REFILE : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA
                        AI glob_shzA.
  Hypothesis REFILEO : A_refileOS.refile_def_outA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
                         LibRepA.hpA AI glob_shzA.
  (** deflate() at the dsl's hook kind, the header form r2 (            's ZdDeflW4A, flush up to Z_TREES;          
      FIT       ), and its heap / image premises (A4A's) *)
  Hypothesis DEFL : ZdDeflW4A.deflate_hkGA AI ZRepA.HKA_FA.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  (** dsl_step's static flushes[7] (a10A_s4's flush read; its last granule is partial) *)
  Hypothesis GS_FL10 : forall m, glob_shzA m -> shz psegs m A10_segA.A_FLUSHES10 28.

  (** THE CALL, from A10_K3 (r2 target_run + 0x374c) to the tail A10_T (r2 + 0x3bf8) *)
  Lemma p10o_callA : forall (F : actxA) (RNG0 RNG : footprint) (m0 : mem) (d0 d2 : DS) LA2 LBL ps K
      (d : DS) s m c errv (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (pv : Z) (inb : list Z)
      (b0 b1 bb DI DO : Z) (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A3 A4 : Z)
      (T : atrsA) (X : ascrA) (sn stw h2 : word) (fsv : list cell)
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 y5 y6 y7 x8 y10 y13 y14 y16 y18 x20 x21 x23 x24 x25 x27 y28 y29 y30 y31 : word)
      (Q : Z * DS -> PStateA -> footprint -> machine_state -> Prop),
    let sp := ac_sp F - 704 in
    let X4 := ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (Z.shiftr pv 3 + SHB) (pv + 24) (zlength inb)
                    (pv + 8) (Z.shiftr (pv + 32) 3 + SHB) (Z.shiftr (pv + 8) 3 + SHB) (pv + 32) (ax_424 X) in
    actx_okA F -> fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    cells_size fsv = 104%nat ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp (aframe_cells (ac_fr F) T X (wz hn) sn stw h2 fsv) K d s m c [] errv ->
    0 <= K ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot ps 0 = pv -> 0 <= hn < 2^64 ->
    LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, DO - 16, 16400); (p1, DI - 16, 8208)] ->
    zlength inb <= 8192 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegs m DI (to_bytes inb) ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= bb < 256 -> frm0 fc -> 0 < zlength (d_prog d) ->
    (* the continuation at the tail, the slot re-filed at hn | DEF_USED; the arena list (and the scratch blocks in it)
       read again from the invariant's scratch layer *)
    (forall (ds' : deflate_state) (zr : ZRet) (s' : PStateA) (RNG' : footprint) (m' : mem) (c' : vmc)
            (LA2' LBL' : list ablk3) (errv' : word) (LA0' : list ablk3) (p1' p2' p3' p4' : aptrA) (A3' A4' : Z)
            (t0 t1 t2 w10 w12 w13 w14 w15 w17 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (junk : list byte),
       let d4 := A_refileS.refile_dA d slot (zr_strm zr) ds' (Z.lor hn 256) in
       let cap := (b0 + 256 * b1) mod 16385 in
       let fl := bb mod 7 in
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' -> frm0 fc' -> mfA 0 d d4 ->
       LA2' = LA0' ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', DO - 16, 16400); (p1', DI - 16, 8208)] ->
       AX8 F RNG' m0 d0 d4 LA2' LBL' ps sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv) K d4 s' m' c' []
         errv' ->
       -2^31 <= zr_rc zr < 2^31 ->
       ZdDeflRepA.zs_cursorsA m' pv (DI + zr_consumed zr) (zlength inb - zr_consumed zr)
         (DO + zlength (zr_output zr)) (cap - zlength (zr_output zr)) ->
       rw_cells psegs m' DO [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                             CB (Z.to_nat (cap - zlength (zr_output zr))) junk] ->
       0 <= zr_consumed zr <= zlength inb -> zlength (zr_output zr) <= cap ->
       Forall (fun b => 0 <= b < 256) (zr_output zr) ->
       implMDA RNG' (A10_modelA.p10A_tailM RESV hn (zlength inb) cap fl zr d4) s' Q
         (MS (mkR (wz A10_segA.A10_RET_DEFL) (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 (wz sp) w10
                  (wz (Z.lor hn 256)) w12 w13 w14 w15 (wz hn) w17
                  (wz fl) (wz pv) x20 (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz (zr_rc zr)) x23 (wz cap)
                  x25 (wz (V_A F)) x27 t3 t4 t5 t6)
             FR' (wz A10_segA.A10_T) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (A10_modelA2.p10A_callM_r2 RESV slot hn z ds inb (Z.to_N ((b0 + 256 * b1) mod 16385)) (Z.to_N bb mod 7)%N d) s Q
      (MS (mkR y1 (wz sp) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 (wz sp) y10 (wz b0) (wz (b1 * 256))
               y13 y14 (wz (bb mod 7)) y16 (wz (zlength inb))
               y18 (wz pv) x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 y28 y29 y30 y31)
          FR (wz A10_segA.A10_K3) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m0 d0 d2 LA2 LBL ps K d s m c errv slot hn z ds pv inb b0 b1 bb DI DO LA0 p1 p2 p3 p4 A3 A4
           T X sn stw h2 fsv FR fc y1 y5 y6 y7 x8 y10 y13 y14 y16 y18 x20 x21 x23 x24 x25 x27 y28 y29 y30 y31 Q
           sp X4 AOK FP FPLE FSV AX K0 SLT NTH PWSL HNR ELA INL INB BYI B0R B1R BBR FC PLP KC.
    pose proof (actx_okA_site F AOK) as AOK2.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI0 & PWS & LR2 & ABO2).
    assert (FP2 : fpA F RNG) by (fpAk FPLE; exact FP).
    cbn [app] in MO.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA2 LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INBF & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB).
    hide10c FKR. hide10c RV.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FAKR2 & FV2 & FVS2 & FFR2 & FFRS2).
    change (ac_sp F) with (ac_sp F) in *. change (ac_lo F) with (ac_lo F) in *. change (V_A F) with (V_A F) in *.
    change (ac_L F) with (ac_L F) in *. change (ac_gp F) with (ac_gp F) in *.
    assert (NTHd : nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
      by (rewrite EH; exact NTH).
    assert (PWSc : nthN slot (pws c) 0 = pv) by (rewrite PWS; exact PWSL).
    (* ---- the z_stream: its block in the library arena, its cursor cells, its shadow ---- *)
    destruct LR as (HA & LX).
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (SLOTS (N.to_nat slot) ltac:(lia)) as SR0.
    rewrite <- !nthN_nth in SR0. rewrite NTHd, PWSc in SR0.
    unfold LibRepA.slot_repA in SR0. cbn [h_p h_kind h_n] in SR0.
    destruct SR0 as (_ & HPV & ([[psb Asb] ksb] & Hsblk & EPV & BSZ) & SREP).
    unfold ab3_addr, ab3_size in EPV, BSZ. cbn [fst snd] in EPV, BSZ.
    assert (INLs : In (psb, Asb, ksb) LA2) by exact (A_refileA.pay_arena_InA _ _ Hsblk).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ psb Asb ksb HP
                  (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl INLs))))))
      as (_ & ABR & RS1 & RS2 & SHs & _).
    pose proof ABR as (BKs & K0s & BTs & A16s).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BKs.
    assert (BKs0 : AddrA.img_hi <= Asb) by (clear - BKs; lia).
    hide10c BKs.
    assert (HsL : In (psb, Asb, ksb) (ac_lb F ++ LA2 ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; exact INLs).
    destruct (ZdRepLawsA.srep_defA_cur _ _ _ _ _ _ SREP) as (ni0 & ai0 & no0 & ao0 & CNI & CAI & CNO & CAO).
    rewrite Z.add_0_r in CNI.
    assert (C0 : rw_cells psegs m pv [C8 ni0; C4 ai0])
      by (apply (proj2 (Startup_kit.rw_cells_app psegs m pv [C8 ni0] [C4 ai0])); split; [exact CNI| exact CAI]).
    assert (C24 : rw_cells psegs m (pv + 24) [C8 no0; C4 ao0])
      by (apply (proj2 (Startup_kit.rw_cells_app psegs m (pv + 24) [C8 no0] [C4 ao0]));
          split; [exact CNO| replace (pv + 24 + Z.of_nat (cells_size [C8 no0])) with (pv + 32) by (cbn; lia); exact CAO]).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m psb Asb ksb pv 112 HP (In_LBa_l _ _ _ _ HsL) ltac:(lia) ltac:(lia)
                ltac:(lia))
      as (SZP & AWP & RPV & WPV).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DKitDA.shz_shz0D psegs m pv 112
                  ltac:(clear - A16s EPV; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) SZP) as SZ0P.
    assert (SHP : forall k, 0 <= k < 14 -> u8ro psegs m (Z.shiftr (pv + 8 * k) 3 + SHB) [Z_to_bv 8 0])
      by (intros k Hk; exact (shz0_gran10 m pv 112 k SZ0P ltac:(clear - A16s EPV; Z.div_mod_to_equations; lia)
                                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
    (* ---- the scratch: sc_in = DI (8208-byte block), sc_out = DO (16400-byte block) ---- *)
    pose proof SCR as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3s & B4s & k1 & k2 & k3 & ELA' & CIN & COUT & CDI
                       & CWI & J1 & J2 & J3).
    assert (EB12 : B1 = DI - 16 /\ B2 = DO - 16).
    { rewrite ELA in ELA'. apply (f_equal (@rev ablk3)) in ELA'. rewrite !rev_app_distr in ELA'. cbn [rev app] in ELA'.
      injection ELA'. intros. split; lia. }
    destruct EB12 as [EB1 EB2]. subst B1 B2.
    replace (DI - 16 + 16) with DI in CIN, J1 by lia. replace (DO - 16 + 16) with DO in COUT, J2 by lia.
    assert (HiL : In (p1, DI - 16, 8208) (ac_lb F ++ LA2 ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right.
      right; right; right; left; reflexivity. }
    assert (HoL : In (p2, DO - 16, 16400) (ac_lb F ++ LA2 ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right.
      right; right; left; reflexivity. }
    pose proof (blkA_range AI _ _ _ F LA2 LBL m _ HP HiL) as (BKi & _ & BTi).
    pose proof (blkA_range AI _ _ _ F LA2 LBL m _ HP HoL) as (BKo & _ & BTo).
    unfold ab3_addr, ab3_size in BKi, BTi, BKo, BTo. cbn [fst snd] in BKi, BTi, BKo, BTo.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKi, BKo.
    assert (BKi0 : AddrA.img_hi <= DI - 16) by (clear - BKi; lia). assert (BKo0 : AddrA.img_hi <= DO - 16) by (clear - BKo; lia).
    hide10c BKi. hide10c BKo.
    (* ---- the model: hd_get ; the flush and the cap as the machine's ---- *)
    unfold A10_modelA2.p10A_callM_r2. cbv zeta.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d1 => (hd_lookup (zt_heads (d_t d1)) (ds_gzhead ds), d1)));
      [intros s0'; reflexivity|].
    cbv beta. cbn [fst snd].
    rewrite (def_flushes_mod7c bb BBR).
    pose proof (Z.mod_pos_bound (b0 + 256 * b1) 16385 ltac:(lia)) as CAPR. pose proof (Z.mod_pos_bound bb 7 ltac:(lia)) as FLR.
    rewrite Z2N.id by lia.
    set (cap := (b0 + 256 * b1) mod 16385) in *. set (fl := bb mod 7) in *.
    (* ---- target_run's frame: the words the cursor piece reads and overwrites ---- *)
    pose proof FRM as FRM0. unfold aframe_cells in FRM0.
    destruct (proj1 (Startup_kit.rw_cells_app psegs m sp (aflo_cells (ac_fr F) T X) _) FRM0) as [FLO FHI].
    rewrite aflo_cells_size in FHI. change (Z.of_nat 568) with 568 in FHI.
    assert (C488 : rw_cells psegs m (sp + 488) [C8 (wz A10_segA.A10_P508)])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 61 FLO)).
    assert (C472 : rw_cells psegs m (sp + 472) [C8 (wz A10_segA.A10_P510)])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 59 FLO)).
    assert (Q136 : rw_cells psegs m (sp + 136) [CB 8 (le8 (wz (ax_136 X))); CB 8 (le8 (wz (ax_144 X)));
                                                CB 8 (le8 (wz (ax_152 X))); CB 8 (le8 (wz (ax_160 X)));
                                                CB 8 (le8 (wz (ax_168 X))); CB 8 (le8 (wz (ax_176 X)))])
      by exact (c8x6_cbA psegs m (sp + 136) (wz (ax_136 X)) (wz (ax_144 X)) (wz (ax_152 X)) (wz (ax_160 X))
                  (wz (ax_168 X)) (wz (ax_176 X))
                  (A_tr_closeA.rw_cells_takeA _ _ _ 6 (A_tr_closeA.rw_cells_skipA _ _ _ 17 FLO))).
    assert (Q248 : rw_cells psegs m (sp + 248) [CB 8 (le8 (wz (ax_248 X)))])
      by exact (ASegKitA.c8_cb8S psegs m (sp + 248) (wz (ax_248 X))
                  (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 31 FLO))).
    (* ---- the flush's shadow byte ---- *)
    destruct (flush_sh10 m fl (GS_FL10 m GS) ltac:(lia)) as (kf & SHF & KF). hide10c KF.
    (* ==== a10o_s5: the four cursors, the parked addresses, the cap, the flush ; jal deflate ==== *)
    assert (SPR : 2 ^ 32 <= sp /\ sp + 704 <= 2 ^ 47) by (subst sp; unfold ARM_STACK_A in *; lia).
    apply A_zallocA.implMDA_prefix.
    eapply (A10_segA.a10o_s5 FR fc sp (V_A F) _ RNG m pv (zlength inb) b0 b1 fl DI DO kf ni0 ai0 no0 ao0
              (le8 (wz (ax_136 X))) (le8 (wz (ax_144 X))) (le8 (wz (ax_152 X))) (le8 (wz (ax_160 X)))
              (le8 (wz (ax_168 X))) (le8 (wz (ax_176 X))) (le8 (wz (ax_248 X)))).
    { unfold ASegKitA.zsblkS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
      subst sp. unfold ARM_STACK_A in *. clear - BKs EPV BSZ BTs AL AH ALO ALS AAB AB47. unfold HIDE10c in *.
      Z.div_mod_to_equations. lia. }
    { clear - SPR. lia. }
    { clear - SPR. lia. }
    { (unfold zlength in *; clear - INL; lia). }
    { clear - B0R. lia. }
    { clear - B1R. lia. }
    { clear - FLR. lia. }
    { clear - BKi0 BTi AH. lia. }
    { clear - BKo0 BTo AH. lia. }
    { exact MI. }
    { exact C488. }
    { exact C472. }
    { exact CIN. }
    { exact COUT. }
    { exact SHF. }
    { unfold HIDE10c in KF. exact KF. }
    { exact C0. }
    { exact C24. }
    { pose proof (SHP 0 ltac:(lia)) as X0. rewrite Z.mul_0_r, Z.add_0_r in X0. exact X0. }
    { exact (SHP 1 ltac:(lia)). }
    { exact (SHP 3 ltac:(lia)). }
    { exact (SHP 4 ltac:(lia)). }
    { exact Q136. }
    { exact Q248. }
    { exact FIMG2. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RPV| lia| lia]. }
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPV.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPV| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - A16s EPV BKs0; Z.div_mod_to_equations; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FIMGS2| |];
        unfold shadow_of, A10_segA.A_FLUSHES10; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
        clear - FLR; Z.div_mod_to_equations; lia. }
    intros m4 MU4 WM4 MI4 C0' C24' N136 N248 z12 z13 z14.
    replace (b1 * 256 + b0) with (b0 + 256 * b1) in C24' |- * by lia.
    change ((b0 + 256 * b1) mod 16385) with cap in C24' |- *.
    set (W4 := [(pv, pv + 12); (pv + 24, pv + 36); (sp + 136, sp + 184); (sp + 248, sp + 256)])
      in MU4.
    (* ---- the frame after the stores: the six parked words (the scratch record X4), the rest kept ---- *)
    assert (OUTF : forall x, sp <= x -> ~ (sp + 136 <= x < sp + 184) -> ~ (sp + 248 <= x < sp + 256) -> outside W4 x).
    { intros x H1 H2 H3. subst W4. cbn [outside]. subst sp. unfold ARM_STACK_A in *.
      clear - H1 H2 H3 EPV BSZ BTs ALO ALS AL. repeat split; try exact I; lia. }
    assert (FLO4 : rw_cells psegs m4 sp (aflo_cells (ac_fr F) T X4)).
    { apply (aflo_set7_10 m m4 sp (ac_fr F) T X W4 _ _ _ _ _ _ _ FLO MU4);
        [ intros x Hx; apply OUTF; clear - Hx; lia | intros x Hx; apply OUTF; clear - Hx; lia
        | intros x Hx; apply OUTF; clear - Hx; lia | exact N136 | exact N248 ]. }
    assert (FHI4 : rw_cells psegs m4 (sp + 568) (C8 (wz hn) :: afhi_cells sn stw h2 fsv)).
    { apply (ShadowKitA.rw_cells_munch psegs W4 m m4 _ _ FHI MU4). intros x [Hx _]. apply OUTF; clear - Hx; lia. }
    assert (FR4 : rw_cells psegs m4 sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)).
    { unfold aframe_cells. apply (proj2 (Startup_kit.rw_cells_app psegs m4 sp _ _)). split; [exact FLO4|].
      rewrite aflo_cells_size. change (Z.of_nat 568) with 568. exact FHI4. }
    assert (FSZ4 : sp + Z.of_nat (cells_size (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)) = ac_sp F).
    { rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). subst sp. lia. }
    (* ---- the cursor stores and the parked words as a re-file in place (A_A04_cur.cur_closeA below sp + 256) ---- *)
    assert (ST4 : stk psegs m4 (ac_lo F) (sp + 256)).
    { destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(subst sp; unfold ARM_STACK_A in *; lia)) as [S1 _].
      pose proof (stk_transport_disjoint psegs W4 m m4 (ac_lo F) sp S1 MU4 WM4) as S2.
      assert (S3 : stk psegs m4 (ac_lo F) sp).
      { apply S2. subst W4. cbn [disjoint_from]. subst sp. unfold ARM_STACK_A in *.
        clear - EPV BSZ BTs ALO ALS AL. repeat split; try exact I; lia. }
      exact (stk_release psegs m4 (ac_lo F) sp _ S3 (A_tr_closeA.rw_cells_takeA _ _ _ 32 FLO4)
               ltac:(subst sp; unfold ARM_STACK_A in *; lia)). }
    assert (CUR4 : exists ni ai no ao : word, LibRepA.zs_curwA m4 pv ni ai no ao).
    { exists (wz DI), (wz (zlength inb)), (wz DO), (wz cap). unfold LibRepA.zs_curwA. rewrite Z.add_0_r.
      destruct (proj1 (Startup_kit.rw_cells_app psegs m4 pv [C8 (wz DI)] [C4 (wz (zlength inb))]) C0') as [X1 X2].
      destruct (proj1 (Startup_kit.rw_cells_app psegs m4 (pv + 24) [C8 (wz DO)] [C4 (wz cap)]) C24') as [X3 Xq4].
      split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
      replace (pv + 32) with (pv + 24 + Z.of_nat (cells_size [C8 (wz DO)])) by (cbn; lia). exact Xq4. }
    assert (FW4 : Forall (fun iv : Z * Z => fst iv < snd iv /\
                    ((forall a, fst iv <= a < snd iv -> LibRepA.cur_ivlA pv a) \/ (ac_lo F <= fst iv /\ snd iv <= sp + 256)))
                    W4).
    { subst W4. unfold LibRepA.cur_ivlA.
      constructor; [cbn [fst snd]; split; [lia| left; intros a Ha; lia]|].
      constructor; [cbn [fst snd]; split; [lia| left; intros a Ha; lia]|].
      constructor; [cbn [fst snd]; split; [lia| right; subst sp; unfold ARM_STACK_A in *; lia]|].
      constructor; [cbn [fst snd]; split; [lia| right; subst sp; unfold ARM_STACK_A in *; lia]| constructor]. }
    destruct (A_A04_cur.cur_closeA AI glob_shzA REFILE F RNG d s m m4 c LA2 LBL errv slot z ds hn pv (sp + 256) W4
                AOK2 MO DI0 SLT NTHd PWSc
                ltac:(subst sp; unfold ARM_STACK_A in *; lia)
                ltac:(subst sp; lia)
                MU4 WM4 MI4 FW4 CUR4 ST4)
      as (MC4 & PR4).
    pose proof PR4 as PR5.
    assert (CU4 : ZdDeflRepA.zs_cursorsA m4 pv DI (zlength inb) DO cap).
    { destruct (proj1 (Startup_kit.rw_cells_app psegs m4 pv [C8 (wz DI)] [C4 (wz (zlength inb))]) C0') as [X1 X2].
      destruct (proj1 (Startup_kit.rw_cells_app psegs m4 (pv + 24) [C8 (wz DO)] [C4 (wz cap)]) C24') as [X3 Xq4].
      unfold ZdDeflRepA.zs_cursorsA. rewrite Z.add_0_r.
      split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
      replace (pv + 32) with (pv + 24 + Z.of_nat (cells_size [C8 (wz DO)])) by (cbn; lia). exact Xq4. }
    (* ---- patch 14's test never fires on a represented stream (ZdNoGuardU over the slot's representation) ---- *)
    assert (NB : ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (zlength inb) cap fl = false)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdNoGuardU.rdi_deflate_bad_false _ ds z _ _ _
                  (ATopKitA.srep_defA_rdiA m _ _ pv z ds SREP)).
    (* ---- the staged input and sc_in / sc_out's cells, kept by the cursor stores ---- *)
      set (T4 := [(p4, A4, 32784); (p3, A3, 32784); (p2, DO - 16, 16400); (p1, DI - 16, 8208)]) in *.
      pose proof HP as HPa. unfold LBa in HPa. rewrite ELA, <- app_assoc in HPa.
      pose proof Hsblk as Hsb0. rewrite ELA, pay_arena_tail20 in Hsb0.
      assert (HiT : In (p1, DI - 16, 8208) T4) by (right; right; right; left; reflexivity).
      pose proof (blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hsb0 HiT) as DSI.
      unfold ab3_addr, ab3_size in DSI. cbn [fst snd] in DSI. hide10c DSI.
      assert (BY4 : bytes_at psegs m4 DI (to_bytes inb)).
      { eapply ShadowKitA.bytes_at_munch; [exact BYI| exact MU4|]. intros i Hi. subst W4. cbn [outside].
        assert (LI : length (to_bytes inb) = length inb) by (unfold to_bytes; apply length_map).
        unfold zlength in INL. unfold HIDE10c in DSI.
        clear - Hi LI INL DSI EPV BSZ BTi ALO SPL4. repeat split; try exact I; lia. }
      assert (SCI5 : rw_cells psegs m4 AddrA.d_sc_in [C8 (wz DI)]).
      { apply (ShadowKitA.rw_cells_munch psegs W4 m m4 _ _ CIN MU4). intros x Hx. subst W4. cbn [outside].
        cbn in Hx. clear - Hx EPV BKs0 SPR. repeat split; try exact I; lia. }
      assert (SCO5 : rw_cells psegs m4 AddrA.d_sc_out [C8 (wz DO)]).
      { apply (ShadowKitA.rw_cells_munch psegs W4 m m4 _ _ COUT MU4). intros x Hx. subst W4. cbn [outside].
        cbn in Hx. clear - Hx EPV BKs0 SPR. repeat split; try exact I; lia. }
      (* ==== deflate(s, flush) and the slot's re-file at hn | DEF_USED with sc_out written (A10_topDA) ==== *)
      eapply (A10_topDA.dfl10A AI glob_shzA DEFL REFILEO FHB FGEO GS_TT GS_CK F FR fc RNG d s m4 c slot z ds hn pv DI DO
                cap fl inb (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv));
        [ exact AOK2 | exact FP2 | exact MC4 | exact DI0 | exact FC | exact SLT | exact NTHd | exact PWSc | exact HNR
        | clear - CAPR; lia | clear - FLR; unfold Z_TREES; lia | exact INL | exact INB | exact FR4 | exact CU4
        | exact SCI5 | exact SCO5 | clear - BKi0 BTi AH; lia | clear - BKo0 BTo AH; lia | exact BY4 | exact NB | ].
      intros m6 fc6 ds' zr LA6 LBL6 errv6 HA6 r5 r6 r7 r11 r12 r13 r14 r15 r16 r17 r28 r29 r30 r31 EDG MO6 LX6 DI6 FC6
             MI6 PR56 IK56 FRM6 RCR CUR6 OUT6 CONS6 OUTL6 OUTB6.
      (* ---- the frame at m6: the out slot's word hn, &h[0].n, the parked shadow address of s + 8 ---- *)
      assert (FRM6' : rw_cells psegs m6 sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)) by exact FRM6.
      pose proof FRM6' as FRM6s. unfold aframe_cells in FRM6s.
      destruct (proj1 (Startup_kit.rw_cells_app psegs m6 sp (aflo_cells (ac_fr F) T X4) _) FRM6s) as [FLO6 FHI6].
      rewrite aflo_cells_size in FHI6. change (Z.of_nat 568) with 568 in FHI6.
      destruct (proj1 (Startup_kit.rw_cells_app psegs m6 (sp + 568) [C8 (wz hn)] (afhi_cells sn stw h2 fsv)) FHI6)
        as [C568 _].
      assert (C192 : rw_cells psegs m6 (sp + 192) [C8 (wz (V_A F + 208))])
        by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 24 FLO6)).
      (* ==== a10o_s6: s6 = rc, the scan's registers ==== *)
      eapply (A10_segA.a10o_s6 FR fc6 sp (V_A F) _ RNG m6 hn (wz (zr_rc zr)));
        [ clear - SPR; lia | clear - SPR; lia | exact HNR | exact C568 | exact C192
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
            clear - ALS TOP; lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
            clear - ALS TOP; lia
        | ].
      (* ==== the inlined dsl_hset at hn | DEF_USED, the invariant closed (A10_topHA) ==== *)
      assert (HLd : length (d_h d) = 16%nat) by exact (vw_h_len _ (di_wf _ DI0)).
      assert (NTH6 : nthN slot (d_h (A_refileS.refile_dA d slot (zr_strm zr) ds' hn)) h_empty
                     = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hn |}).
      { unfold A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA. apply A_hsiteA.nthN_set_nthN_sameA. rewrite HLd.
        clear - SLT. lia. }
      assert (VLO : V_A F + VSIZE <= ac_lo F).
      { destruct VFK as (cf & INF & VSZ).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                      (In_LBa_fk _ _ _ _ INF)) as (VB0' & _ & VBB').
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
          in VB0', VBB'.
        clear - VB0' VBB' VSZ ALO. unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
      assert (PVR : 0 <= pv < 2 ^ 64) by (clear - EPV BSZ BKs0 BTs AH; lia).
      eapply (A10_topHA.hset10o_closeA AI glob_shzA GS_FRAME ACI_FILE ACI_BUF F FR fc6 sp RNG
                (A_refileS.refile_dA d slot (zr_strm zr) ds' hn) s m6 c LA6 LBL6 errv6 HA6 slot (zr_strm zr) ds' hn pv);
        [ exact AOK2 | rewrite A10_topHA.refile_dA_twice10; exact MO6 | rewrite A10_topHA.refile_dA_twice10; exact LX6
        | exact DI6 | exact PLP | exact VLO | exact FV2 | exact SLT | exact NTH6 | exact PWSc | exact HNR
        | exact PVR | ].
      intros m7 c7 MC7 DI7 PWS7 MU67 WM67 MI7 PR67 h13 h14 h15.
      rewrite A10_topHA.refile_dA_twice10 in MC7, DI7.
      change (V_A F) with (V_A F) in *.
      set (d4 := A_refileS.refile_dA d slot (zr_strm zr) ds' (Z.lor hn 256)) in *.
      (* ==== the model: the guard said no ; deflate_gm ; the hstore at hn | DEF_USED ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
      unfold A10_modelA.p10A_runM. rewrite EDG. cbv beta iota.
      unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
      change (sd_h d (set_nthN slot (d_h d)
                        {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hn DEF_USED |})) with d4.
      (* ---- the invariant at m7, its scratch layer read again (sc_in = DI, sc_out = DO: their cells are kept) ---- *)
      destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG _ s m7 c7) MC7) as (LA7 & LBL7 & errv7 & MO7).
      pose proof MO7 as (_ & _ & _ & CH7 & SCR7 & HP7 & LR7 & _).
      fold (LBa F LA7 LBL7) in HP7.
      pose proof SCR7 as (_ & _ & _ & _ & LA07 & r1' & r2' & r3' & r4' & B1 & B2 & B3 & B4 & i1 & i2 & i3 & ELA7 & CIN7
                          & COUT7 & _).
      assert (SCI7 : rw_cells psegs m7 AddrA.d_sc_in [C8 (wz DI)]).
      { apply (ShadowKitA.rw_cells_munch psegs _ m6 m7 _ _
                 (IK56 AddrA.d_sc_in [C8 (wz DI)] ltac:(clear; lia) ltac:(cbn; clear; lia) SCI5) MU67).
        intros x Hx. cbn [outside]. cbn in Hx. clear - Hx VIM. repeat split; try exact I; lia. }
      assert (SCO7 : rw_cells psegs m7 AddrA.d_sc_out [C8 (wz DO)]).
      { apply (ShadowKitA.rw_cells_munch psegs _ m6 m7 _ _
                 (IK56 AddrA.d_sc_out [C8 (wz DO)] ltac:(clear; lia) ltac:(cbn; clear; lia) SCO5) MU67).
        intros x Hx. cbn [outside]. cbn in Hx. clear - Hx VIM. repeat split; try exact I; lia. }
      assert (IN1 : In (r1', B1, 8208) (ac_lb F ++ LA7 ++ LBL7)).
      { apply in_or_app; right; apply in_or_app; left. rewrite ELA7. apply in_or_app; right.
        right; right; right; left; reflexivity. }
      assert (IN2 : In (r2', B2, 16400) (ac_lb F ++ LA7 ++ LBL7)).
      { apply in_or_app; right; apply in_or_app; left. rewrite ELA7. apply in_or_app; right.
        right; right; left; reflexivity. }
      pose proof (blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 IN1) as (BK1 & _ & BT1).
      pose proof (blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 IN2) as (BK2 & _ & BT2).
      unfold ab3_addr, ab3_size in BK1, BT1, BK2, BT2. cbn [fst snd] in BK1, BT1, BK2, BT2.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK1, BK2.
      assert (BK10 : AddrA.img_hi <= B1) by (clear - BK1; lia). assert (BK20 : AddrA.img_hi <= B2) by (clear - BK2; lia).
      hide10c BK1. hide10c BK2.
      assert (EB1 : B1 = DI - 16).
      { pose proof (wz_inj10 _ _ (A_hsiteA.rw_cells_C8_eqHA m7 _ _ _ CIN7 SCI7)
                      ltac:(clear - BK10 BT1 AH; lia) ltac:(clear - BKi0 BTi AH; lia)) as E.
        clear - E. lia. }
      assert (EB2 : B2 = DO - 16).
      { pose proof (wz_inj10 _ _ (A_hsiteA.rw_cells_C8_eqHA m7 _ _ _ COUT7 SCO7)
                      ltac:(clear - BK20 BT2 AH; lia) ltac:(clear - BKo0 BTo AH; lia)) as E.
        clear - E. lia. }
      subst B1 B2.
      (* ---- the frame, the cursors and the output, kept by the hset's store into V ---- *)
      assert (FRM7 : rw_cells psegs m7 sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)).
      { apply (ShadowKitA.rw_cells_munch psegs _ m6 m7 _ _ FRM6' MU67). intros x [Hx _]. cbn [outside].
        clear - Hx VLO SLT SPL4. unfold VSIZE in *. repeat split; try exact I; lia. }
      pose proof (pre_blkA AI F RNG s LA2 [] LBL m (psb, Asb, ksb) AOK2 ltac:(rewrite app_nil_r; exact HP) INLs)
        as (_ & _ & VAPs).
      assert (INLo : In (p2, DO - 16, 16400) LA2)
        by (rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
      pose proof (pre_blkA AI F RNG s LA2 [] LBL m (p2, DO - 16, 16400) AOK2 ltac:(rewrite app_nil_r; exact HP) INLo)
        as (_ & _ & VAPo).
      unfold ab3_addr, ab3_size in VAPs, VAPo. cbn [fst snd] in VAPs, VAPo.
      change (V_A F) with (V_A F) in VAPs, VAPo. hide10c VAPs. hide10c VAPo.
      assert (CUR7 : ZdDeflRepA.zs_cursorsA m7 pv (DI + zr_consumed zr) (zlength inb - zr_consumed zr)
                       (DO + zlength (zr_output zr)) (cap - zlength (zr_output zr))).
      { apply (curs_munch10 _ m6 m7 pv _ _ _ _ MU67); [| exact CUR6]. intros x Hx. cbn [outside].
        unfold HIDE10c in VAPs. unfold A_V_SIZE in VAPs.
        clear - Hx VAPs EPV BSZ SLT. repeat split; try exact I; lia. }
      destruct OUT6 as (junk6 & OUT6c).
      assert (OUT7 : rw_cells psegs m7 DO [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                           CB (Z.to_nat (cap - zlength (zr_output zr))) junk6]).
      { apply (ShadowKitA.rw_cells_munch psegs _ m6 m7 _ _ OUT6c MU67). intros x Hx. cbn [outside].
        cbn [cells_size csize] in Hx. unfold HIDE10c in VAPo. unfold A_V_SIZE in VAPo.
        clear - Hx VAPo OUTL6 CAPR SLT. zl10c. repeat split; try exact I; lia. }
      (* ---- the preservation from m0, the meter ---- *)
      assert (PR07 : presFA AI F (winVA F) m0 m7).
      { eapply (A_hsiteA.presFA_transA AI F); [exact PR0|].
        eapply (A_hsiteA.presFA_transA AI F); [exact PR5|].
        eapply (A_hsiteA.presFA_transA AI F); [exact PR56| exact PR67]. }
      assert (PCd : d_pc d <= d_fe d) by (pose proof (mfa_pc _ _ _ MF); pose proof (mfa_fe _ _ _ MF); lia).
      assert (MF0 : mfA 0 d d4) by (unfold d4; apply mfA_refile10; exact PCd).
      (* ==== the continuation ==== *)
      eapply (KC ds' zr s RNG m7 c7 LA7 LBL7 errv7 LA07 r1' r2' r3' r4' B3 B4 _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc6 junk6);
        [ fprf | exact FC6 | exact MF0 | exact ELA7
        | | exact RCR | exact CUR7 | exact OUT7 | exact CONS6 | exact OUTL6 | exact OUTB6 ].
      split; [exact MO7|]. split; [exact FRM7|]. split; [exact FSZ4|]. split; [exact SPL4|].
      split; [exact PR07|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [replace K with (K + 0) by lia; exact (mfA_trans K 0 d0 d d4 MF MF0 K0 ltac:(lia))|].
      split; [exact DI7|]. split; [rewrite PWS7; exact PWS|].
      split; [rewrite <- PWS, <- PWS7; exact LR7|].
      exact (arena_chain_blocks_ofA _ _ _ _ CH7).
  Qed.
End P10C.
