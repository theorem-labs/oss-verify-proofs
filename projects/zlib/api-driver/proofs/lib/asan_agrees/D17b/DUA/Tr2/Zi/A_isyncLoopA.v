(*            (shared C5               , rules               ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                      ;                 /       ): r2 ASan edition. retarget_r5 (         , ASan
   AddrA pair): no literal to relabel; namecheck / decscan clean. Nothing changed but the module paths. *)
(* pc-inflate (ASan arm 22's inflateSync,           ): the input search loop of inflateSync on the dsl ASan image,
   A_INFLATESYNC + 0x3cc .. + 0x434 (syncsearch's do-while over next_in), the ASan twin of                 's
   isearch_loopU: a4 = next_in, t3 = t0 = the count so far, t2 = avail_in, t4 = 4, s10 = the shadow base, a7 = got. Each
   round reads the byte's shadow (lb; bnez to the 1-byte slow path: and t6,a3,7 ; blt t6,t5 back), the byte, and the
   byte got expects. The input's shadow is shz (addressable), so every check passes.
   zlib 1.4 (mmap-port           , HAND-OFF DUA-isync       ; a14.dis        ): the same code 0x10 lower and with
   other registers (1.3.1 + 0x3dc .. + 0x444: a5, t6 / t3, t5, s6, s7, t2; slow path s9 / s8). The step comments below
   keep the 1.3.1 register names; the state notations ST / STB place them at the 1.4 registers. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require ZiSyncLemP.   (* the image-free model lemmas, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Lemma firstn1_skipnI : forall (l : list byte) i d, (i < length l)%nat -> firstn 1 (skipn i l) = [nth i l d].
Proof.
  induction l as [|x l IH]; intros i d H; [cbn in H; lia|].
  destruct i as [|i]; [reflexivity|]. cbn [skipn nth]. apply IH. cbn in H. lia.
Qed.

(** the shadow byte a 1-byte access at P + j checks, for P's addressable [P, P + len): zero, or its granule's last
    byte past (P + j) mod 8 *)
Lemma shz_rd1I : forall (m : mem) P len j, shz psegs m P len -> 0 <= P -> P + len <= 2^47 -> 0 <= j < len ->
  exists k, ov_read_bytes psegs m (wa (Z.shiftr (P + j) 3 + 2147450880)) 1 = Some [Z_to_bv 8 k]
            /\ (k = 0 \/ (1 <= k <= 7 /\ (P + j) mod 8 < k)).
Proof.
  intros m P len j (r & OK & U) P0 PH J. unfold u8ro, shz_bytes in U. unfold shz_last_ok in OK.
  assert (EN : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
  set (i := (P + j) / 8 - P / 8).
  assert (I0 : 0 <= i) by (subst i; Z.div_mod_to_equations; lia).
  assert (I1 : i < Z.of_nat (nshz P len)) by (rewrite EN; subst i; Z.div_mod_to_equations; lia).
  assert (LEN : length (repeat (Z_to_bv 8 0) (Nat.pred (nshz P len)) ++ [Z_to_bv 8 r]) = nshz P len)
    by (rewrite length_app, repeat_length; cbn [length]; lia).
  pose proof (bytes_at_read psegs m _ _ i 1 U I0 ltac:(rewrite LEN; lia)) as R.
  assert (EA : shadow_of P + i = Z.shiftr (P + j) 3 + 2147450880)
    by (subst i; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia).
  rewrite EA in R.
  rewrite (firstn1_skipnI _ _ (Z_to_bv 8 0)) in R by (rewrite LEN; lia).
  destruct (Z_lt_le_dec i (Z.of_nat (nshz P len) - 1)) as [LT|GE].
  - exists 0. split; [| left; reflexivity]. rewrite R. rewrite app_nth1 by (rewrite repeat_length; lia).
    rewrite nth_repeat. reflexivity.
  - exists r. split.
    + rewrite R. rewrite app_nth2 by (rewrite repeat_length; lia). rewrite repeat_length.
      replace (Z.to_nat i - Nat.pred (nshz P len))%nat with 0%nat by lia. reflexivity.
    + destruct OK as [R0|(R1 & R2)]; [left; exact R0| right; split; [exact R1|]].
      assert (SG : (P + j) / 8 = (P + len - 1) / 8) by (subst i; Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia.
Qed.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Local Ltac showr := lazymatch goal with |- evtF _ _ _ (MS ?R _ ?pc _ _ _ _) =>
  let a4 := eval cbn in (reg_get R 14) in let s8 := eval cbn in (reg_get R 24) in
  let t2 := eval cbn in (reg_get R 7) in let s9 := eval cbn in (reg_get R 25) in
  idtac "PC" pc "A4" a4 "S8" s8 "T2" t2 "S9" s9 end.

Section ILoopA.
  Context {rc : runConstT}.
  Variables (z1 z2 z3 z4 z6 z8 z9 z10 z11 z12 z15 z16 z18 z19 z20 z21 z22 z23 z24 z25 z27 : word) (F : bvmap 5 word)
            (fc : bv 32).
  Variable RNG : footprint.
  Variable m : mem.
  Variables (inp : Z) (input : list Z).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis INB : bytes_at psegs m inp (to_bytes input).
  Hypothesis INR : Forall (fun b => 0 <= b < 256) input.
  Hypothesis INL : ZIface.zlength input < 2^32.
  Hypothesis INSH : 0 < ZIface.zlength input -> shz psegs m inp (ZIface.zlength input).
  Hypothesis INA : 0 <= inp /\ inp + ZIface.zlength input <= 2^47.
  Hypothesis RIN : 0 < ZIface.zlength input -> rng RNG inp (ZIface.zlength input).
  Hypothesis RINS : 0 < ZIface.zlength input ->
                    rng RNG (shadow_of inp) (Z.of_nat (nshz inp (ZIface.zlength input))).

  Notation ST pc x7 x14 x24 x25 x28 x31 :=
    (MS (mkR z1 z2 z3 z4 x28 z6 (Z_to_bv 64 (ZIface.zlength input)) z8 z9 z10 z11 z12 x14 (Z_to_bv 64 inp) z15 z16 x7
             z18 z19 z20 z21 z22 z23 z24 z25 (Z_to_bv 64 2147450880) z27 x31 (Z_to_bv 64 4) x24 x25)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).

  Lemma isearch_loopA : forall (K : nat) (j g : Z) (x14 x24 x25 : word) (Q : machine_state -> Prop),
    Z.to_nat (ZIface.zlength input - j) = K -> 0 <= j < ZIface.zlength input -> 0 <= g <= 3 ->
    (forall G N (y14 y24 y25 : word), InflateSync.syncsearch_loop (skipn (Z.to_nat j) input) g j = (G, N) ->
       evtF psegs RNG Q (ST (addr! (AddrA.f_inflateSync + 0x434)) (Z_to_bv 64 G) y14 y24 y25 (Z_to_bv 64 N) (Z_to_bv 64 N))) ->
    evtF psegs RNG Q (ST (addr! (AddrA.f_inflateSync + 0x3cc)) (Z_to_bv 64 g) x14 x24 x25 (Z_to_bv 64 j) (Z_to_bv 64 j)).
  Proof.
    induction K as [K IH] using lt_wf_ind; intros j g x14 x24 x25 Q HK Hj Hg KONT.
    assert (NL0 : 0 <= ZIface.zlength input) by (unfold ZIface.zlength; lia).
    pose proof (RIN ltac:(lia)) as RI. pose proof (RINS ltac:(lia)) as RIS.
    destruct (skipn (Z.to_nat j) input) as [|b rest] eqn:ESK.
    { exfalso. apply (f_equal (@length Z)) in ESK. rewrite length_skipn in ESK. cbn in ESK. unfold ZIface.zlength in *. lia. }
    assert (RB : 0 <= b < 256).
    { rewrite Forall_forall in INR. apply INR. rewrite <- (firstn_skipn (Z.to_nat j) input). apply in_or_app. right.
      rewrite ESK. left. reflexivity. }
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
    (* its shadow byte *)
    destruct (shz_rd1I m inp (ZIface.zlength input) j (INSH ltac:(lia)) ltac:(lia) ltac:(lia) Hj) as (k & RDK & KOK).
    assert (RIJ : rng RNG (inp + j) 1) by (eapply rng_sub; [exact RI| lia| lia]).
    assert (RSJ : rng RNG (Z.shiftr (inp + j) 3 + 2147450880) 1).
    { eapply rng_sub; [exact RIS| |]; unfold shadow_of, SHB, nshz; rewrite !Z.shiftr_div_pow2 by lia;
        change (2 ^ 3) with 8; [Z.div_mod_to_equations; lia|].
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    rewrite (ZiSyncLemP.ss_step b rest g j Hg) in KONT.
    (* +0x420, where both arms meet: add t6 ; add t3 ; bgeu t6,t5 (the input is done) ; bltu t2,s6 (got < 4) ; j *)
    assert (TAIL : forall g' (y14 y24 y25 : word), ZiSyncLemP.ss_next g b = g' -> 0 <= g' <= 4 ->
              evtF psegs RNG Q (ST (addr! (AddrA.f_inflateSync + 0x410)) (Z_to_bv 64 g') y14 y24 y25
                                   (Z_to_bv 64 j) (Z_to_bv 64 j))).
    { intros g' y14 y24 y25 EG RG. rewrite EG in KONT. zstep. zstep. zstep.
      assert (ESK1 : skipn (Z.to_nat (j + 1)) input = rest).
      { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn, ESK. reflexivity. }
      if_cases KE; zify_cond KE.
      - (* the input is done: rest = [] *)
        assert (RN : rest = []).
        { apply length_zero_iff_nil. apply (f_equal (@length Z)) in ESK1. rewrite length_skipn in ESK1.
          unfold ZIface.zlength in *. lia. }
        apply (KONT g' (j + 1)). rewrite RN. reflexivity.
      - zstep. if_cases KG; zify_cond KG.
        + (* got < 4: another round *)
          rewrite <- ESK1 in KONT.
          apply (IH (Z.to_nat (ZIface.zlength input - (j + 1))) ltac:(lia) (j + 1) g' _ _ _ Q eq_refl ltac:(lia)
                   ltac:(lia) KONT).
        + (* got = 4: j +0x444 *)
          assert (G4 : g' = 4) by lia. rewrite G4 in *. zstep.
          apply (KONT 4 (j + 1)). destruct rest; reflexivity. }
    (* add a4,a5,t6 ; srl s8,a4,3 ; add s8,s8,s7 ; lb s8 *)
    zstep. zstep. zstep. zstep. rewrite ?(sxb_small k) by lia.
    (* bnez s8: a zero shadow byte falls through; else the slow path (and s9,a4,7 ; blt s9,s8) comes back *)
    zstep.
    destruct KOK as [K0|(K1 & K2)];
      [ subst k; if_false
      | brF_t K9; clear K9; zstep; zstep;
        replace (Z.land (inp + j) 7) with ((inp + j) mod 8)
          by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
        pose proof (Z.mod_pos_bound (inp + j) 8 ltac:(lia)) as JM8;
        brF_t_by K9 ltac:(rewrite !A_iinitF.signed_small64 in K9 by lia; lia); clear K9 ].
    (* both at +0x3f0: lbu a4,0(a4), the address as one atom for the stepper's base + offset matcher *)
    all: remember (inp + j) as IJ eqn:EIJ.
    all: zstep.
    all: rewrite ?(ZiSyncLemP.unsigned_lit8 b) by lia.
    (* sext.w s8,t2 ; sltiu s8,s8,2 ; addi s8,s8,-1 ; zext.b s8,s8 *)
    all: zstep; zstep; zstep; zstep; rewrite ?(ZiSyncLemP.expect_val g Hg).
    (* beq s8,a4 *)
    all: zstep; if_cases KB; zify_cond KB; rewrite ?(ZiSyncLemP.unsigned_lit8 b) in KB by lia.
    (* the expected byte: addw t2,t2,1 *)
    1, 3: (zstep; rewrite (ZiSyncLemP.swrap32_small (g + 1)) by lia;
           apply (TAIL (g + 1)); [unfold ZiSyncLemP.ss_next; rewrite KB, Z.eqb_refl; reflexivity| lia]).
    (* snez a4,a4 ; subw t2,s6,t2 ; addi a4,a4,-1 ; and t2,a4,t2 ; j *)
    all: (zstep; zstep; zstep; zstep; zstep; rewrite ?(ZiSyncLemP.unsigned_lit8 b) by lia;
          rewrite (ZiSyncLemP.uneq_val g b Hg ltac:(lia));
          apply (TAIL (if negb (b =? 0) then 0 else 4 - g));
          [ unfold ZiSyncLemP.ss_next; rewrite (proj2 (Z.eqb_neq b _)) by (intros E; apply KB; symmetry; exact E);
            reflexivity
          | destruct (negb (b =? 0)); lia ]).
  Qed.
End ILoopA.

(** ** the drain buffer's search loop, A_INFLATESYNC + 0x2f4 .. + 0x368 (zlib 1.4; 1.3.1 + 0x304 .. + 0x378: t3, a6, t2,
    t4, a5, s7, slow path t6 / t5) (the same do-while over the 4-byte buffer in the fake frame): t0 = the buffer, a5 = the
    count so far, a7 = the bytes drained, t1 = 4, a4 = got, s10 = the shadow base. The buffer's
    shadow byte is the frame's 04, so every read takes the 1-byte slow path (and t6,a4,7 ; blt t6,t5) and passes. *)
Section BLoopA.
  Context {rc : runConstT}.
  Variables (z1 z2 z3 z4 z8 z9 z10 z11 z12 z16 z18 z19 z20 z21 z22 z23 z24 z25 z27 z29 z30 z31 : word) (F : bvmap 5 word)
            (fc : bv 32).
  Variable RNG : footprint.
  Variable m : mem.
  Variables (B BN : Z) (bl : list Z).
  Hypothesis BB : bytes_at psegs m B (to_bytes bl).
  Hypothesis BR : Forall (fun b => 0 <= b < 256) bl.
  Hypothesis BSH : shz psegs m B BN.
  Hypothesis BL : ZIface.zlength bl <= BN.
  Hypothesis BA : 0 <= B /\ B + BN <= 2^47.
  Hypothesis RB : rng RNG B BN.
  Hypothesis RBS : rng RNG (shadow_of B) (Z.of_nat (nshz B BN)).

  Notation STB pc x14 x15 x16 x30 x31 :=
    (MS (mkR z1 z2 z3 z4 (Z_to_bv 64 B) (Z_to_bv 64 4) x30 z8 z9 z10 z11 z12 x14 x15 x16 z16 (Z_to_bv 64 (ZIface.zlength bl))
             z18 z19 z20 z21 z22 z23 z24 z25 (Z_to_bv 64 2147450880) z27 x31 z29 z30 z31)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).

  Lemma bsearch_loopA : forall (K : nat) (j g : Z) (x14 x30 x31 : word) (Q : machine_state -> Prop),
    Z.to_nat (ZIface.zlength bl - j) = K -> 0 <= j < ZIface.zlength bl -> 0 <= g <= 3 ->
    (forall G N (y14 y30 y31 : word), InflateSync.syncsearch_loop (skipn (Z.to_nat j) bl) g j = (G, N) ->
       evtF psegs RNG Q (STB (addr! (AddrA.f_inflateSync + 0x368)) y14 (Z_to_bv 64 G) (Z_to_bv 64 N) y30 y31)) ->
    evtF psegs RNG Q (STB (addr! (AddrA.f_inflateSync + 0x2f4)) x14 (Z_to_bv 64 g) (Z_to_bv 64 j) x30 x31).
  Proof.
    induction K as [K IH] using lt_wf_ind; intros j g x14 x30 x31 Q HK Hj Hg KONT.
    assert (NL0 : 0 <= ZIface.zlength bl) by (unfold ZIface.zlength; lia).
    destruct (skipn (Z.to_nat j) bl) as [|b rest] eqn:ESK.
    { exfalso. apply (f_equal (@length Z)) in ESK. rewrite length_skipn in ESK. cbn in ESK. unfold ZIface.zlength in *. lia. }
    assert (RBb : 0 <= b < 256).
    { rewrite Forall_forall in BR. apply BR. rewrite <- (firstn_skipn (Z.to_nat j) bl). apply in_or_app. right.
      rewrite ESK. left. reflexivity. }
    (* the byte at B + j, as a read-only cell *)
    assert (RJ : ro_cells psegs m (B + j) [C1 (Z_to_bv 8 b)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes app].
      pose proof BB as BS. unfold to_bytes in BS. rewrite <- (firstn_skipn (Z.to_nat j) bl) in BS.
      rewrite map_app in BS. apply bytes_at_app in BS. destruct BS as [_ BS].
      rewrite ESK in BS. cbn [map] in BS.
      change (Z_to_bv 8 b :: map (Z_to_bv 8) rest) with ([Z_to_bv 8 b] ++ map (Z_to_bv 8) rest) in BS.
      apply bytes_at_app in BS. destruct BS as [BS _].
      rewrite length_map, length_firstn, Nat.min_l in BS by (unfold ZIface.zlength in *; lia).
      rewrite Z2Nat.id in BS by lia. exact BS. }
    (* its shadow byte *)
    destruct (shz_rd1I m B BN j BSH ltac:(lia) ltac:(lia) ltac:(lia)) as (k & RDK & KOK).
    assert (RIJ : rng RNG (B + j) 1) by (eapply rng_sub; [exact RB| lia| lia]).
    assert (RSJ : rng RNG (Z.shiftr (B + j) 3 + 2147450880) 1).
    { eapply rng_sub; [exact RBS| |]; unfold shadow_of, SHB, nshz; rewrite !Z.shiftr_div_pow2 by lia;
        change (2 ^ 3) with 8; [Z.div_mod_to_equations; lia|].
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    rewrite (ZiSyncLemP.ss_step b rest g j Hg) in KONT.
    (* +0x348, where both arms meet: add a6 ; bgeu a6,t2 (the buffer is done) ; bltu a5,t4 (got < 4) ; j *)
    assert (TAIL : forall g' (y14 y30 y31 : word), ZiSyncLemP.ss_next g b = g' -> 0 <= g' <= 4 ->
              evtF psegs RNG Q (STB (addr! (AddrA.f_inflateSync + 0x338)) y14 (Z_to_bv 64 g') (Z_to_bv 64 j) y30 y31)).
    { intros g' y14 y30 y31 EG RG. rewrite EG in KONT. zstep. zstep.
      assert (ESK1 : skipn (Z.to_nat (j + 1)) bl = rest).
      { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn, ESK. reflexivity. }
      if_cases KE; zify_cond KE.
      - (* the buffer is done: rest = [] *)
        assert (RN : rest = []).
        { apply length_zero_iff_nil. apply (f_equal (@length Z)) in ESK1. rewrite length_skipn in ESK1.
          unfold ZIface.zlength in *. lia. }
        apply (KONT g' (j + 1)). rewrite RN. reflexivity.
      - zstep. if_cases KG; zify_cond KG.
        + (* got < 4: another round *)
          rewrite <- ESK1 in KONT.
          apply (IH (Z.to_nat (ZIface.zlength bl - (j + 1))) ltac:(lia) (j + 1) g' _ _ _ Q eq_refl ltac:(lia)
                   ltac:(lia) KONT).
        + (* got = 4: j +0x378 *)
          assert (G4 : g' = 4) by lia. rewrite G4 in *. zstep.
          apply (KONT 4 (j + 1)). destruct rest; reflexivity. }
    (* add a4,t3,a6 ; srl t5,a4,3 ; add t5,t5,s7 ; lb t5 *)
    zstep. zstep. zstep. zstep. rewrite ?(sxb_small k) by lia.
    (* bnez t5: a zero shadow byte falls through; else the slow path (and t6,a4,7 ; blt t6,t5) comes back *)
    zstep.
    destruct KOK as [K0|(K1 & K2)];
      [ subst k; if_false
      | brF_t K9; clear K9; zstep; zstep;
        replace (Z.land (B + j) 7) with ((B + j) mod 8)
          by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
        pose proof (Z.mod_pos_bound (B + j) 8 ltac:(lia)) as JM8;
        brF_t_by K9 ltac:(rewrite !A_iinitF.signed_small64 in K9 by lia; lia); clear K9 ].
    (* both at +0x318: lbu a4,0(a4) *)
    all: remember (B + j) as IJ eqn:EIJ.
    all: zstep.
    all: rewrite ?(ZiSyncLemP.unsigned_lit8 b) by lia.
    (* sext.w t5,a5 ; sltiu t5,t5,2 ; addi t5,t5,-1 ; zext.b t5,t5 *)
    all: zstep; zstep; zstep; zstep; rewrite ?(ZiSyncLemP.expect_val g Hg).
    (* beq t5,a4 *)
    all: zstep; if_cases KB; zify_cond KB; rewrite ?(ZiSyncLemP.unsigned_lit8 b) in KB by lia.
    (* the expected byte: addw a5,a5,1 *)
    1, 3: (zstep; rewrite (ZiSyncLemP.swrap32_small (g + 1)) by lia;
           apply (TAIL (g + 1)); [unfold ZiSyncLemP.ss_next; rewrite KB, Z.eqb_refl; reflexivity| lia]).
    (* snez a4,a4 ; subw a5,t4,a5 ; addi a4,a4,-1 ; and a5,a4,a5 ; j *)
    all: (zstep; zstep; zstep; zstep; zstep; rewrite ?(ZiSyncLemP.unsigned_lit8 b) by lia;
          rewrite (ZiSyncLemP.uneq_val g b Hg ltac:(lia));
          apply (TAIL (if negb (b =? 0) then 0 else 4 - g));
          [ unfold ZiSyncLemP.ss_next; rewrite (proj2 (Z.eqb_neq b _)) by (intros E; apply KB; symmetry; exact E);
            reflexivity
          | destruct (negb (b =? 0)); lia ]).
  Qed.
End BLoopA.
