(*                    (the team     's        order: inflateSync on U, before the spine): ZI2_U's inflateSync lemmas on
   the graded UBSan build, the U twins of mmap-port's DP/Zi/ZiSyncLemP. The model lemmas there (the cut at pre_sync /
   sync_tail, both exits on the twins, syncsearch's rounds, the reset's state, the drained bytes) are image-free and are
   cited from ZiSyncLemP by name, never re-proved. NEW here, on ZiRepU / IS6 / the ZiResetU kit:
   - U's two search loops (U's registers; the input loop carries UBSan's next_in + j overflow test);
   - the memory facts of U's stores: the drain's (srep_at_drainU), the tail's (srep_at_have_tinU), the inlined reset's
     (srep_at_resetU, the struct cells it overwrites in sync_old_cellsU: U stores mode and last as one doubleword).
   NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZSeqSync.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU ZiEndWalkU ZiEndWalkUProof ZiLawsU ZiUpdU ZiResetU ZiReset2Rep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem ZiApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiSyncLemP.   (* the image-free model lemmas, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                step 3, text-local (    ): LiaFastL ed.4 *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the munch the stepper leaves, as pointwise agreement (ZiApiKitP.munch_agP's twin) *)
Lemma munch_agU : forall W (m m' : mem), munch W m m' -> forall x, 0 <= x < 2^64 -> outside W x -> m' (wa x) = m (wa x).
Proof. intros W m m' MU x Hx Ho. apply MU. rewrite wa_unsigned by lia. exact Ho. Qed.

(** the resumed count's `got >= 4` test (lw, then bgeu against 4): the sign extension does not matter *)
Lemma sx32_ge4 : forall g, 0 <= g < 2^32 -> (4 <= bv_unsigned (sx32 (Z_to_bv 64 g)) <-> 4 <= g).
Proof.
  intros g Hg. unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648.
  rewrite (Z.mod_small g) by lia. destruct (Z_lt_le_dec g 2147483648) as [Hs|Hs]; split; intros H; Z.div_mod_to_equations; lia.
Qed.

(** the z_stream after the tail's three stores (next_in, avail_in, total_in), the rest kept *)
Lemma zsrep_tin_curU : forall (m m' : mem) pv S z (ni ai tin : word),
  ZRepU.zsrep m pv S z -> (forall x, pv + 24 <= x < pv + 112 -> m' (wa x) = m (wa x)) ->
  rw_cells psegs m' pv [C8 ni] -> rw_cells psegs m' (pv + 8) [C4 ai] -> rw_cells psegs m' (pv + 16) [C8 tin] ->
  ZRepU.zsrep m' pv S (ZIface.zs_set_total_in (bv_unsigned tin) z).
Proof.
  intros m m' pv S z ni ai tin ZS AGS N0 N8 T16. unfold ZRepU.zsrep, ZRepU.zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni0 & ai0 & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 24 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply ZdLawsU.rw_cells_agree; [exact H|]. intros x Hx. apply AGS. lia. }
  destruct z as [ti to ad dt ms]. cbn [ZIface.zs_set_total_in zs_total_in zs_total_out zs_adler zs_data_type zs_msg] in *.
  split; [apply T; [exact C1| lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [rewrite Z_to_bv_bv_unsigned; exact T16|]. split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; split; [rewrite Z.add_0_r; exact N0|]; split; [exact N8|];
          split; [apply T; [exact D3| lia| cbn; lia]|]; split; [apply T; [exact D4| lia| cbn; lia]| apply T; [exact D5| lia| cbn; lia]]|].
  pose proof (bv_unsigned_in_range _ tin) as TR. unfold bv_modulus in TR. change (2 ^ Z.of_N 64) with (2^64) in TR. lia.
Qed.

(** ** the drain buffer's search loop (syncsearch's do-while over the stack buffer). zlib 1.4, the UBSan image
    (                 ;                U inflateSync,        ): +0x168 .. +0x1a4, exit +0x1a8; a5 = the buffer,
    a3 = its byte count, a4 = the index, a6 = 4, a1 = got; each round reads one byte (a7) and the byte got expects
    (t0); a2 = &state->have, kept for the store after the loop. (1.3.1: +0x184 .. +0x1c0 with a6 = the buffer, a4 =
    the count, a5 = the index, a7 = 4, temporaries t0 / t1, a3 = &state->have.) *)
Section BLoopU.
  Context {rc : runConstT}.
  Variables (ra sp gp tp t1 t2 s0 s1 a0 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
  Variable m : mem.
  Variables (B : Z) (bl : list Z).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis BB : bytes_at psegs m B (to_bytes bl).
  Hypothesis BR : Forall (fun b => 0 <= b < 256) bl.
  Hypothesis BL : ZIface.zlength bl <= 4.
  Hypothesis BH : B + ZIface.zlength bl < 2^64.

  (* x5 = t0 and x6 = a7 are the round's two temporaries; x11 = a1 = got; x15 = a4 = the index *)
  Notation ST pc x5 x6 x11 x15 :=
    (MS (mkR ra sp gp tp x5 t1 t2 s0 s1 a0 x11 a2 (Z_to_bv 64 (ZIface.zlength bl)) x15 (Z_to_bv 64 B) (Z_to_bv 64 4) x6
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).

  Lemma bsearch_loopU : forall (K : nat) (j g : Z) (x5 x6 : word) (Q : machine_state -> Prop),
    Z.to_nat (ZIface.zlength bl - j) = K -> 0 <= j < ZIface.zlength bl -> 0 <= g <= 3 ->
    (forall G N (y5 y6 : word), InflateSync.syncsearch_loop (skipn (Z.to_nat j) bl) g j = (G, N) ->
       evt psegs Q (ST (addr! (AddrU.f_inflateSync + 0x1a8)) y5 y6 (Z_to_bv 64 G) (Z_to_bv 64 N))) ->
    evt psegs Q (ST (addr! (AddrU.f_inflateSync + 0x168)) x5 x6 (Z_to_bv 64 g) (Z_to_bv 64 j)).
  Proof.
    induction K as [K IH] using lt_wf_ind; intros j g x5 x6 Q HK Hj Hg KONT.
    assert (NL0 : 0 <= ZIface.zlength bl) by (unfold ZIface.zlength; lia).
    destruct (skipn (Z.to_nat j) bl) as [|b rest] eqn:ESK.
    { exfalso. apply (f_equal (@length Z)) in ESK. rewrite length_skipn in ESK. cbn in ESK. unfold ZIface.zlength in *. lia. }
    assert (RB : 0 <= b < 256).
    { rewrite Forall_forall in BR. apply BR. rewrite <- (firstn_skipn (Z.to_nat j) bl). apply in_or_app. right. rewrite ESK. left. reflexivity. }
    assert (RJ : ro_cells psegs m (B + j) [C1 (Z_to_bv 8 b)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes app].
      pose proof BB as BS. unfold to_bytes in BS. rewrite <- (firstn_skipn (Z.to_nat j) bl) in BS.
      rewrite map_app in BS. apply bytes_at_app in BS. destruct BS as [_ BS].
      rewrite ESK in BS. cbn [map] in BS.
      change (Z_to_bv 8 b :: map (Z_to_bv 8) rest) with ([Z_to_bv 8 b] ++ map (Z_to_bv 8) rest) in BS.
      apply bytes_at_app in BS. destruct BS as [BS _].
      rewrite length_map, length_firstn, Nat.min_l in BS by (unfold ZIface.zlength in *; lia).
      rewrite Z2Nat.id in BS by lia. exact BS. }
    (* add a7,a5,a4 ; lbu a7,0(a7) *)
    zstep. remember (B + j) as BJ eqn:EBJ. zstep. cbv beta.
    rewrite (ZiSyncLemP.unsigned_lit8 b) by lia.
    (* sext.w t0,a1 ; sltiu t0,t0,2 ; add t0,t0,-1 ; zext.b t0,t0 *)
    zstep. zstep. zstep. zstep. rewrite (ZiSyncLemP.expect_val g Hg).
    rewrite (ZiSyncLemP.ss_step b rest g j Hg) in KONT.
    (* +0x19c, where both arms meet: add a4 ; bgeu a4,a3 (the buffer is done) ; bltu a1,a6 (got < 4) *)
    assert (TAIL : forall g' (y5 y6 : word), ZiSyncLemP.ss_next g b = g' -> 0 <= g' <= 4 ->
              evt psegs Q (ST (addr! (AddrU.f_inflateSync + 0x19c)) y5 y6 (Z_to_bv 64 g') (Z_to_bv 64 j))).
    { intros g' y5 y6 EG RG. rewrite EG in KONT. zstep. zstep.
      assert (ESK1 : skipn (Z.to_nat (j + 1)) bl = rest).
      { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn, ESK. reflexivity. }
      if_cases KE; zify_cond KE.
      - (* the buffer is done: rest = [] *)
        assert (RN : rest = []).
        { apply length_zero_iff_nil. apply (f_equal (@length Z)) in ESK1. rewrite length_skipn in ESK1.
          unfold ZIface.zlength in *. lia. }
        apply (KONT g' (j + 1) y5 y6). rewrite RN. reflexivity.
      - zstep. if_cases KG; zify_cond KG.
        + (* got < 4: another round *)
          rewrite <- ESK1 in KONT.
          apply (IH (Z.to_nat (ZIface.zlength bl - (j + 1))) ltac:(lia) (j + 1) g' y5 y6 Q eq_refl ltac:(lia) ltac:(lia) KONT).
        + (* got = 4: falls through to +0x1a8 *)
          assert (G4 : g' = 4) by lia. rewrite G4 in *.
          apply (KONT 4 (j + 1) y5 y6). destruct rest; reflexivity. }
    (* beq t0,a7 *)
    zstep. if_cases KB; zify_cond KB.
    - (* addiw a1,a1,1 *)
      zstep. rewrite (ZiSyncLemP.swrap32_small (g + 1)) by lia.
      apply (TAIL (g + 1)); [unfold ZiSyncLemP.ss_next; rewrite KB, Z.eqb_refl; reflexivity| lia].
    - (* snez t0,t0 ; subw a1,a7,a1 ; addi t0,t0,-1 ; and a1,t0,a1 ; j *)
      zstep. zstep. zstep. zstep. zstep. rewrite (ZiSyncLemP.uneq_val g b Hg ltac:(lia)).
      apply (TAIL (if negb (b =? 0) then 0 else 4 - g)).
      + unfold ZiSyncLemP.ss_next. rewrite (proj2 (Z.eqb_neq b _)) by (intros E; apply KB; symmetry; exact E). reflexivity.
      + destruct (negb (b =? 0)); lia.
  Qed.
End BLoopU.

(** ** the input search loop (the same do-while over next_in). zlib 1.4, the UBSan image: +0x1e0 .. +0x224, exit
    +0x230; a2 = next_in, a5 = ~next_in (UBSan's bound for next_in + j), a3 = a4 = the count so far, a6 = avail_in,
    a7 = 4, a1 = got; each round tests the pointer, reads one byte (t0) and the byte got expects (t1). (1.3.1:
    +0x1fc .. +0x240 with a3 = next_in, a6 = ~next_in, a4 = a5 = the count, a7 = avail_in, t0 = 4, temporaries
    t1 / t2.) *)
Section ILoopU.
  Context {rc : runConstT}.
  Variables (ra sp gp tp t2 s0 s1 a0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
  Variable m : mem.
  Variables (inp : Z) (input : list Z).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis INB : bytes_at psegs m inp (to_bytes input).
  Hypothesis INR : Forall (fun b => 0 <= b < 256) input.
  Hypothesis INL : ZIface.zlength input < 2^32.
  Hypothesis INH : inp + ZIface.zlength input <= 2^64.

  (* x6 = t0 and x7 = t1 are the round's two temporaries; x11 = a1 = got; x14 = a3 and x15 = a4 = the count *)
  Notation ST pc x6 x7 x11 x14 x15 :=
    (MS (mkR ra sp gp tp x6 x7 t2 s0 s1 a0 x11 (Z_to_bv 64 inp) x14 x15 (Z_to_bv 64 (18446744073709551615 - inp))
             (Z_to_bv 64 (ZIface.zlength input)) (Z_to_bv 64 4) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).

  Lemma isearch_loopU : forall (K : nat) (j g : Z) (x6 x7 : word) (Q : machine_state -> Prop),
    Z.to_nat (ZIface.zlength input - j) = K -> 0 <= j < ZIface.zlength input -> 0 <= g <= 3 ->
    (forall G N (y6 y7 : word), InflateSync.syncsearch_loop (skipn (Z.to_nat j) input) g j = (G, N) ->
       evt psegs Q (ST (addr! (AddrU.f_inflateSync + 0x230)) y6 y7 (Z_to_bv 64 G) (Z_to_bv 64 N) (Z_to_bv 64 N))) ->
    evt psegs Q (ST (addr! (AddrU.f_inflateSync + 0x1e0)) x6 x7 (Z_to_bv 64 g) (Z_to_bv 64 j) (Z_to_bv 64 j)).
  Proof.
    induction K as [K IH] using lt_wf_ind; intros j g x6 x7 Q HK Hj Hg KONT.
    assert (NL0 : 0 <= ZIface.zlength input) by (unfold ZIface.zlength; lia).
    destruct (skipn (Z.to_nat j) input) as [|b rest] eqn:ESK.
    { exfalso. apply (f_equal (@length Z)) in ESK. rewrite length_skipn in ESK. cbn in ESK. unfold ZIface.zlength in *. lia. }
    assert (RB : 0 <= b < 256).
    { rewrite Forall_forall in INR. apply INR. rewrite <- (firstn_skipn (Z.to_nat j) input). apply in_or_app. right. rewrite ESK. left. reflexivity. }
    (* the byte at next_in + j, as a read-only cell *)
    assert (RJ : ro_cells psegs m (inp + j) [C1 (Z_to_bv 8 b)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes app].
      pose proof INB as BS. unfold to_bytes in BS. rewrite <- (firstn_skipn (Z.to_nat j) input) in BS.
      rewrite map_app in BS. apply bytes_at_app in BS. destruct BS as [_ BS].
      rewrite ESK in BS. cbn [map] in BS.
      change (Z_to_bv 8 b :: map (Z_to_bv 8) rest) with ([Z_to_bv 8 b] ++ map (Z_to_bv 8) rest) in BS.
      apply bytes_at_app in BS. destruct BS as [BS _].
      rewrite length_map, length_firstn, Nat.min_l in BS by (unfold ZIface.zlength in *; lia).
      rewrite Z2Nat.id in BS by lia. exact BS. }
    (* bltu a6,a5: UBSan's next_in + j overflow test (to the trap), never taken: j < avail_in <= 2^64 - next_in *)
    pose proof (bytes_at_bound psegs m inp (to_bytes input) INB) as IBB. unfold to_bytes in IBB. rewrite length_map in IBB.
    zstep. br_f_by B0 ltac:(rewrite ?ZiSyncLemP.land64_id in B0 by (unfold ZIface.zlength in *; lia); unfold ZIface.zlength in *; lia).
    (* add t1,a3,a5 ; lbu t1,0(t1): the address as one atom, for the stepper's base + offset matcher *)
    zstep. remember (inp + j) as IJ eqn:EIJ. zstep. cbv beta.
    rewrite (ZiSyncLemP.unsigned_lit8 b) by lia.
    (* sext.w t2,a1 ; sltiu t2,t2,2 ; addi t2,t2,-1 ; andi t2,t2,255 *)
    zstep. zstep. zstep. zstep. rewrite (ZiSyncLemP.expect_val g Hg).
    rewrite (ZiSyncLemP.ss_step b rest g j Hg) in KONT.
    (* +0x218, where both arms meet: add a4 ; add a3 ; bgeu a4,a6 (the input is done) ; bltu a1,a7 (got < 4) ; j *)
    assert (TAIL : forall g' (y6 y7 : word), ZiSyncLemP.ss_next g b = g' -> 0 <= g' <= 4 ->
              evt psegs Q (ST (addr! (AddrU.f_inflateSync + 0x218)) y6 y7 (Z_to_bv 64 g') (Z_to_bv 64 j) (Z_to_bv 64 j))).
    { intros g' y6 y7 EG RG. rewrite EG in KONT. zstep. zstep. zstep.
      assert (ESK1 : skipn (Z.to_nat (j + 1)) input = rest).
      { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn, ESK. reflexivity. }
      if_cases KE; zify_cond KE.
      - (* the input is done: rest = [] *)
        assert (RN : rest = []).
        { apply length_zero_iff_nil. apply (f_equal (@length Z)) in ESK1. rewrite length_skipn in ESK1.
          unfold ZIface.zlength in *. lia. }
        apply (KONT g' (j + 1) y6 y7). rewrite RN. reflexivity.
      - zstep. if_cases KG; zify_cond KG.
        + (* got < 4: another round *)
          rewrite <- ESK1 in KONT.
          apply (IH (Z.to_nat (ZIface.zlength input - (j + 1))) ltac:(lia) (j + 1) g' y6 y7 Q eq_refl ltac:(lia) ltac:(lia) KONT).
        + (* got = 4: j +0x24c *)
          assert (G4 : g' = 4) by lia. rewrite G4 in *. zstep.
          apply (KONT 4 (j + 1) y6 y7). destruct rest; reflexivity. }
    (* beq t2,t1 *)
    zstep. if_cases KB; zify_cond KB.
    - (* the expected byte: addiw a1,a1,1 *)
      zstep. rewrite (ZiSyncLemP.swrap32_small (g + 1)) by lia.
      apply (TAIL (g + 1)); [unfold ZiSyncLemP.ss_next; rewrite KB, Z.eqb_refl; reflexivity| lia].
    - (* snez t1,t1 ; subw a1,t0,a1 ; addi t1,t1,-1 ; and a1,t1,a1 ; j *)
      zstep. zstep. zstep. zstep. zstep. rewrite (ZiSyncLemP.uneq_val g b Hg ltac:(lia)).
      apply (TAIL (if negb (b =? 0) then 0 else 4 - g)).
      + unfold ZiSyncLemP.ss_next. rewrite (proj2 (Z.eqb_neq b _)) by (intros E; apply KB; symmetry; exact E). reflexivity.
      + destruct (negb (b =? 0)); lia.
  Qed.
End ILoopU.

(** a new have keeps the ranges when it fits 32 bits *)
Lemma isk_ranges_haveU : forall s g, ZiRepU.isk_ranges s -> 0 <= g < 2^32 -> ZiRepU.isk_ranges (iset_have s g).
Proof. intros s g R Hg. destruct s. unfold ZiRepU.isk_ranges in *. cbn in *. intuition. Qed.

(** a C4 cell holds the low 32 bits only *)
Lemma cell4_recastU : forall (m : mem) a (x : word) v, rw_cells psegs m a [C4 x] -> bv_unsigned x mod 2^32 = v mod 2^32 ->
  MemRel.cell psegs m a 4 v.
Proof.
  intros m a x v H E. apply CellBridge.rw_cells_C4_cell in H. apply CellBridge.cell_ov in H. apply CellBridge.cell_ov.
  rewrite H. f_equal.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.Z_to_le_bytes_mod 4 (bv_unsigned x) 32) by (change (Z.of_nat 4) with 4; lia).
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.Z_to_le_bytes_mod 4 v 32) by (change (Z.of_nat 4) with 4; lia).
  rewrite E. reflexivity.
Qed.

Lemma rw_C4_recastU : forall (m : mem) a (x : word) v, rw_cells psegs m a [C4 x] -> bv_unsigned x mod 2^32 = v mod 2^32 ->
  0 <= a -> a + 4 <= 2^64 -> rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a x v H E A0 A1. pose proof H as (_ & HW). split; [| exact HW].
  apply (CellBridge.cell_ro_cells_C4 psegs); [exact (cell4_recastU m a x v H E)| lia| lia].
Qed.

(** the struct cells U's inlined inflateReset overwrites, any old values: mode and last as ONE doubleword (U stores
    them with one sd), the window counters whave / wnext and the sane / back pair likewise *)
Lemma sync_old_cellsU : forall (m : mem) S p s,
  IS6.is6_scalars m S p s -> wr_at psegs m S 7176 ->
  (exists v, rw_cells psegs m (S + 8) [C8 v])
  /\ (exists v, rw_cells psegs m (S + 24) [C4 v]) /\ (exists v, rw_cells psegs m (S + 32) [C4 v])
  /\ (exists v, rw_cells psegs m (S + 48) [C8 v]) /\ (exists v, rw_cells psegs m (S + 56) [C8 v])
  /\ (exists v, rw_cells psegs m (S + 72) [C4 v]) /\ (exists v, rw_cells psegs m (S + 76) [C8 v])
  /\ (exists v, rw_cells psegs m (S + 96) [C8 v]) /\ (exists v, rw_cells psegs m (S + 104) [C4 v])
  /\ (exists v, rw_cells psegs m (S + 120) [C8 v]) /\ (exists v, rw_cells psegs m (S + 128) [C8 v])
  /\ (exists v, rw_cells psegs m (S + 160) [C8 v]) /\ (exists v, rw_cells psegs m (S + 7160) [C8 v]).
Proof.
  intros m S p s SC WS.
  assert (C4of : forall A v, MemRel.cell psegs m A 4 v -> S <= A -> A + 4 <= S + 7176 -> exists x, rw_cells psegs m A [C4 x])
    by (intros A v C A1 A2; eexists; eapply ZiUpdU.cell_rw_C4; [exact C| exact WS| lia| lia]).
  assert (C8of : forall A v, MemRel.cell psegs m A 8 v -> S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegs m A [C8 x])
    by (intros A v C A1 A2; eexists; eapply ZiUpdU.cell_rw_C8; [exact C| exact WS| lia| lia]).
  assert (C44of : forall A A' v1 v2, MemRel.cell psegs m A 4 v1 -> MemRel.cell psegs m A' 4 v2 -> A' = A + 4 ->
                    S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegs m A [C8 x]).
  { intros A A' v1 v2 C1 C2 EA A1 A2. subst A'. eexists. apply ZiResetU.rw_cells_join44.
    apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [eapply ZiUpdU.cell_rw_C4; [exact C1| exact WS| lia| lia]|].
    cbn [csize]. replace (A + Z.of_nat 4) with (A + 4) by lia. eapply ZiUpdU.cell_rw_C4; [exact C2| exact WS| lia| lia]. }
  split; [eapply C44of; [exact (IS6.is6_mode _ _ _ _ SC)| exact (IS6.is6_last _ _ _ _ SC)| lia| lia| lia]|].
  split; [eapply C4of; [exact (IS6.is6_havedict _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (ZiResetU.is6_dmax _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6.is6_total _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6.is6_head _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (IS6.is6_wsize _ _ _ _ SC)| lia| lia]|].
  split; [eapply C44of; [exact (IS6.is6_whave _ _ _ _ SC)| exact (IS6.is6_wnext _ _ _ _ SC)| lia| lia| lia]|].
  split; [eapply C8of; [exact (IS6.is6_hold _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (IS6.is6_bits _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6.is6_lencode _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6.is6_distcode _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6.is6_next _ _ _ _ SC)| lia| lia]|].
  eapply C44of; [exact (IS6.is6_sane _ _ _ _ SC)| exact (IS6.is6_back _ _ _ _ SC)| lia| lia| lia].
Qed.

(** ** the drain's frame: the 4-byte search buffer is bytes 4 .. 7 of the frame's 8-byte pad *)
Lemma munch_add_syncU : forall (m m' : mem) a b S, munch [(a, b)] m m' ->
  munch [(a, b); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m'.
Proof. intros m m' a b S H. eapply munch_weaken; [| exact H]. intros x Hx. cbn [outside] in *. tauto. Qed.

Lemma frame_split4U : forall (m : mem) A j rest, rw_cells psegs m A (CB 8 j :: rest) ->
  exists p b4 b5 b6 b7, length p = 4%nat /\ rw_cells psegs m A (CB 4 p :: C1 b4 :: C1 b5 :: C1 b6 :: C1 b7 :: rest).
Proof.
  intros m A j rest H. pose proof H as ((WF & _) & _). cbn [cells_wf cell_wf] in WF. destruct WF as (LJ & WFR).
  destruct j as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 j]]]]]]]]]; cbn [length] in LJ; try discriminate LJ.
  exists [x0; x1; x2; x3], x4, x5, x6, x7. split; [reflexivity|].
  eapply rw_cells_recast; [exact H| cbn [cells_wf cell_wf length]; repeat split; first [exact WFR| exact I| reflexivity]| reflexivity| reflexivity].
Qed.

Lemma frame_join4U : forall (m : mem) A p b4 b5 b6 b7 rest, length p = 4%nat ->
  rw_cells psegs m A (CB 4 p :: C1 b4 :: C1 b5 :: C1 b6 :: C1 b7 :: rest) ->
  rw_cells psegs m A (CB 8 (p ++ [b4; b5; b6; b7]) :: rest).
Proof.
  intros m A p b4 b5 b6 b7 rest LP H. pose proof H as ((WF & _) & _). cbn [cells_wf cell_wf] in WF.
  eapply rw_cells_recast; [exact H| | | ].
  - cbn [cells_wf cell_wf]. rewrite length_app, LP. split; [reflexivity| tauto].
  - cbn [cells_bytes cbytes]. rewrite <- app_assoc. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma bytes_at_firstnU : forall (m : mem) A l k, bytes_at psegs m A l -> bytes_at psegs m A (firstn k l).
Proof. intros m A l k H. rewrite <- (firstn_skipn k l) in H. apply bytes_at_app in H. destruct H as [H _]. exact H. Qed.

Lemma frame_bufU : forall (m : mem) A p c4 c5 c6 c7 rest, length p = 4%nat ->
  rw_cells psegs m A (CB 4 p :: C1 c4 :: C1 c5 :: C1 c6 :: C1 c7 :: rest) -> bytes_at psegs m (A + 4) [c4; c5; c6; c7].
Proof.
  intros m A p c4 c5 c6 c7 rest LP ((_ & HB) & _). cbn [cells_bytes cbytes app] in HB.
  change (p ++ c4 :: c5 :: c6 :: c7 :: cells_bytes rest) with (p ++ ([c4; c5; c6; c7] ++ cells_bytes rest)) in HB.
  apply bytes_at_app in HB. destruct HB as [_ HB]. rewrite LP in HB. change (Z.of_nat 4) with 4 in HB.
  apply bytes_at_app in HB. destruct HB as [HB _]. exact HB.
Qed.

(** zlib 1.4 (                 ): U's frame is 64 bytes with six saved registers, so its pad is 16 bytes and the
    4-byte search buffer is bytes 12 .. 15 of it (sb .. 12(sp) .. 15(sp)) *)
Lemma frame_split12U : forall (m : mem) A j rest, rw_cells psegs m A (CB 16 j :: rest) ->
  exists p b4 b5 b6 b7, length p = 12%nat /\ rw_cells psegs m A (CB 12 p :: C1 b4 :: C1 b5 :: C1 b6 :: C1 b7 :: rest).
Proof.
  intros m A j rest H. pose proof H as ((WF & _) & _). cbn [cells_wf cell_wf] in WF. destruct WF as (LJ & WFR).
  destruct j as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 [|x9 [|x10 [|x11 [|x12 [|x13 [|x14 [|x15 [|x16 j]]]]]]]]]]]]]]]]];
    cbn [length] in LJ; try discriminate LJ.
  exists [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11], x12, x13, x14, x15. split; [reflexivity|].
  eapply rw_cells_recast; [exact H| cbn [cells_wf cell_wf length]; repeat split; first [exact WFR| exact I| reflexivity]| reflexivity| reflexivity].
Qed.

Lemma frame_join12U : forall (m : mem) A p b4 b5 b6 b7 rest, length p = 12%nat ->
  rw_cells psegs m A (CB 12 p :: C1 b4 :: C1 b5 :: C1 b6 :: C1 b7 :: rest) ->
  rw_cells psegs m A (CB 16 (p ++ [b4; b5; b6; b7]) :: rest).
Proof.
  intros m A p b4 b5 b6 b7 rest LP H. pose proof H as ((WF & _) & _). cbn [cells_wf cell_wf] in WF.
  eapply rw_cells_recast; [exact H| | | ].
  - cbn [cells_wf cell_wf]. rewrite length_app, LP. split; [reflexivity| tauto].
  - cbn [cells_bytes cbytes]. rewrite <- app_assoc. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma frame_buf12U : forall (m : mem) A p c4 c5 c6 c7 rest, length p = 12%nat ->
  rw_cells psegs m A (CB 12 p :: C1 c4 :: C1 c5 :: C1 c6 :: C1 c7 :: rest) -> bytes_at psegs m (A + 12) [c4; c5; c6; c7].
Proof.
  intros m A p c4 c5 c6 c7 rest LP ((_ & HB) & _). cbn [cells_bytes cbytes app] in HB.
  change (p ++ c4 :: c5 :: c6 :: c7 :: cells_bytes rest) with (p ++ ([c4; c5; c6; c7] ++ cells_bytes rest)) in HB.
  apply bytes_at_app in HB. destruct HB as [_ HB]. rewrite LP in HB. change (Z.of_nat 12) with 12 in HB.
  apply bytes_at_app in HB. destruct HB as [HB _]. exact HB.
Qed.

(** srep_inf_at after the drain's stores (mode SYNC, hold 0, bits 0, have G) and frame-only changes *)
Lemma srep_at_drainU : forall (m mX : mem) L HA pv z s S W h0 SPz G,
  ZiRepU.srep_inf_at m L HA pv z s S W h0 ->
  munch [(SPz + -64, SPz); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegs m mX ->
  S + 7176 <= SPz + -64 -> (pv + 112 <= SPz + -64 \/ SPz <= pv) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> ~ (SPz + -64 <= x < SPz)) ->
  0 <= G < 2^32 ->
  rw_cells psegs mX (S + 8) [C4 (Z_to_bv 64 16211)] -> rw_cells psegs mX (S + 96) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs mX (S + 104) [C4 (Z_to_bv 64 0)] -> rw_cells psegs mX (S + 156) [C4 (Z_to_bv 64 G)] ->
  ZiRepU.srep_inf_at mX L HA pv z (iset_have (iset_bits (iset_hold (iset_mode s SYNC) 0) 0) G) S W h0.
Proof.
  intros m mX L HA pv z s S W h0 SPz G SAt MU WM SF PVF WAP RG C8 C80 C88 C140.
  pose proof SAt as (ZS & GZ & SC & _ & _ & RG0 & _ & _ & APt & IV).
  pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SHI.
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _ & PVH).
  destruct APt as (APS & APW). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
  pose proof (munch_agU _ m mX MU) as AGm.
  pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C8) as K8. pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ C80) as K80.
  pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C88) as K88. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C140) as K140.
  rewrite !unsigned_lit in K8, K80, K88 by lia. rewrite unsigned_lit in K140 by lia.
  eapply ZiResetU.srep_inf_at_updW with (Wr := [(SPz + -64, SPz); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)]);
    [exact SAt| exact AGm| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
    | reflexivity| | exact IV].
  - intros x Hx. cbn [outside]. repeat split; lia.
  - intros WNZ x Hx. destruct (APW WNZ) as (APWP & APWS). pose proof (WAP WNZ x Hx) as NF. cbn [outside]. repeat split; lia.
  - apply (ZdLawsU.zsrep_agree m mX pv S z ZS). intros x Hx. apply AGm; [lia| cbn [outside]; repeat split; lia].
  - exact GZ.
  - eapply ZiResetU.is6_fupdW; [exact SC| lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia
                                | intros x Hx Ho; apply AGm; [unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in Hx; lia| exact Ho]|].
    unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [ZiResetU.fupdW].
    ZiResetU.fupdW_go ltac:(first [exact K8| exact K80| exact K88| exact K140]).
  - unfold ZiRepU.isk_ranges in *. cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits
      is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode
      is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was
      is_self_blk is_reqwrap is_reqbits iset_have iset_bits iset_hold iset_mode]. unfold HEAD, SYNC. ZiResetU.conj_map2 RG0.
Qed.

(** srep_inf_at after the tail's stores: have (S + 156), next_in / avail_in / total_in (pv .. pv + 24) *)
Lemma srep_at_have_tinU : forall (mX m2 : mem) L HA pv z s S W h0 G N (ni ai : word),
  ZiRepU.srep_inf_at mX L HA pv z s S W h0 ->
  munch [(S + 156, S + 160); (pv, pv + 24)] mX m2 -> wmono psegs mX m2 ->
  0 <= G < 2^32 -> 0 <= N < 2^32 ->
  rw_cells psegs m2 (S + 156) [C4 (sx32 (Z_to_bv 64 G))] ->
  rw_cells psegs m2 (pv + 0) [C8 ni] -> rw_cells psegs m2 (pv + 8) [C4 ai] ->
  rw_cells psegs m2 (pv + 16) [C8 (Z_to_bv 64 (zs_total_in z + Z.land N 4294967295))] ->
  ZiRepU.srep_inf_at m2 L HA pv (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) (iset_have s G) S W h0.
Proof.
  intros mX m2 L HA pv z s S W h0 G N ni ai SAt MU WM RG RN HV N0 N8 T16.
  pose proof SAt as (ZS & GZ & SC & _ & _ & RG0 & _ & _ & APt & IV).
  pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SHI.
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _ & PVH).
  destruct APt as (APS & APW). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
  pose proof (munch_agU _ mX m2 MU) as AGm.
  assert (HC4 : MemRel.cell psegs m2 (S + 156) 4 G).
  { apply (cell4_recastU m2 _ _ G HV). pose proof (ZiSyncLemP.zext_sx32 G RG) as E. change 4294967295 with (Z.ones 32) in E.
    rewrite Z.land_ones in E by lia. rewrite E. symmetry. apply Z.mod_small. exact RG. }
  eapply ZiResetU.srep_inf_at_updW with (Wr := [(S + 156, S + 160); (pv, pv + 24)]);
    [exact SAt| exact AGm| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
    | reflexivity| | exact IV].
  - intros x Hx. cbn [outside]. split; [lia| split; [lia| exact I]].
  - intros WNZ x Hx. destruct (APW WNZ) as (APWP & APWS). cbn [outside]. split; [lia| split; [lia| exact I]].
  - rewrite <- (ZiSyncLemP.tin_wrap (zs_total_in z) N RN).
    eapply zsrep_tin_curU; [exact ZS| | rewrite Z.add_0_r in N0; exact N0| exact N8| exact T16].
    intros x Hx. apply AGm; [lia| cbn [outside]; split; [lia| split; [lia| exact I]]].
  - exact GZ.
  - eapply ZiResetU.is6_fupdW; [exact SC| lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia
                                | intros x Hx Ho; apply AGm; [unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in Hx; lia| exact Ho]|].
    unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [ZiResetU.fupdW].
    ZiResetU.fupdW_go ltac:(exact HC4).
  - apply isk_ranges_haveU; [exact RG0| exact RG].
Qed.

(** ** the reset arm's state on the twin side *)
Lemma isk_ranges_syncU : forall s, ZiRepU.isk_ranges s -> ZiRepU.isk_ranges (ZiSyncLemP.sync_ok_st s).
Proof.
  intros s RG. pose proof RG as RG0. unfold ZiRepU.isk_ranges in RG0.
  destruct RG0 as (_ & _ & RW & _ & _ & _ & _ & _ & RB & _).
  pose proof (ZiSyncLemP.wr_sync_range s RW) as WRR.
  assert (W15 : 0 <= ZiSyncLemP.w15 (is_wbits s) < 2^32) by (unfold ZiSyncLemP.w15; destruct (is_wbits s =? 0); lia).
  unfold ZiRepU.isk_ranges in *. unfold ZiSyncLemP.sync_ok_st, ZiReset2Rep.ir2_post. ZiReset2Rep.ir2p.
  unfold HEAD, SYNC, TYPE. ZiResetU.conj_map2 RG.
Qed.

Lemma isk_inv_syncU : forall s S W, ZiRepU.isk_inv s S W -> (W <> 0 -> is_wbits s <> 0) ->
  ZiRepU.isk_inv (ZiSyncLemP.sync_ok_st s) S W.
Proof.
  intros s S W (I1 & I2 & I3 & I4 & I5 & _) KW. unfold ZiRepU.isk_inv.
  unfold ZiSyncLemP.sync_ok_st, ZiReset2Rep.ir2_post. ZiReset2Rep.ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
  split; [intros WNZ; unfold ZiSyncLemP.w15; rewrite (proj2 (Z.eqb_neq _ _) (KW WNZ)); exact (I5 WNZ)|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

(*                    srep_at_resetU (the representation after the 1.3.1 INLINED inflateReset's stores) is gone with
   its code: at 1.4 inflateSync calls inflateReset, taken by its contract; the tail's six stores are
   DU/Zi/ZiSyncFinU.srep_at_finU. It no longer built (q25, the z_stream's cells at the 1.4 layout) *)
