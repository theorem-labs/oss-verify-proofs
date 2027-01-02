(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi Require ZiSyncLemP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iinitFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_isyncStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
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



Lemma shz_rd1I : forall (m : mem) P len j, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P len -> 0 <= P -> P + len <= 2^47 -> 0 <= j < len ->
  exists k, ov_read_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (Z.shiftr (P + j) 3 + 2147450880)) 1 = Some [Z_to_bv 8 k]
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
  pose proof (bytes_at_read psegsAUS m _ _ i 1 U I0 ltac:(rewrite LEN; lia)) as R.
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
Local Ltac showr := lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS ?R _ ?pc _ _ _ _) =>
  let a4 := eval cbn in (reg_get R 14) in let s8 := eval cbn in (reg_get R 24) in
  let t2 := eval cbn in (reg_get R 7) in let s9 := eval cbn in (reg_get R 25) in
  idtac "PC" pc "A4" a4 "S8" s8 "T2" t2 "S9" s9 end.

Section ILoopA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variables (z1 z2 z3 z4 z5 z8 z10 z11 z12 z14 z15 z18 z19 z20 z22 z23 z24 z25 z26 z27 z29 : word)
            (F : bvmap 5 word) (fc : bv 32).
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Variable m : mem.
  Variables (inp : Z) (input : list Z).
  Hypothesis MI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m.
  Hypothesis INB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes input).
  Hypothesis INR : Forall (fun b => 0 <= b < 256) input.
  Hypothesis INL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input < 2^32.
  Hypothesis INSH : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input).
  Hypothesis INA : 0 <= inp /\ inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input <= 2^47.
  Hypothesis RIN : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input).
  Hypothesis RINS : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of inp) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input))).
   
  Hypothesis T4 : bv_unsigned z29 = 2 ^ 64 - 1 - inp.

  

  Notation ST pc x6 x9 x13 x17 x28 x31 :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR z1 z2 z3 z4 z5 x6 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input)) z8 x9 z10 z11 z12 x13 z14 z15 (Z_to_bv 64 inp) x17
             z18 z19 z20 (Z_to_bv 64 2147450880) z22 z23 z24 z25 z26 z27 x28 z29 (Z_to_bv 64 4) x31)
        F (Z_to_bv 64 pc) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).

  

  Lemma isearch_loopA : forall (K : nat) (j g : Z) (x9 x13 x31 : word) (Q : machine_state -> Prop),
    Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input - j) = K -> 0 <= j < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input -> 0 <= g <= 3 ->
    (forall G N (y9 y13 y31 : word), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateSync.syncsearch_loop (skipn (Z.to_nat j) input) g j = (G, N) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (ST (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x430)) (Z_to_bv 64 N) y9 y13 (Z_to_bv 64 G) (Z_to_bv 64 N) y31)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (ST (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x3c0)) (Z_to_bv 64 j) x9 x13 (Z_to_bv 64 g) (Z_to_bv 64 j) x31).
  Proof.
    induction K as [K IH] using lt_wf_ind; intros j g x9 x13 x31 Q HK Hj Hg KONT.
    assert (NL0 : 0 <= ZIface.zlength input) by (unfold ZIface.zlength; lia).
    pose proof (RIN ltac:(lia)) as RI. pose proof (RINS ltac:(lia)) as RIS.
    destruct (skipn (Z.to_nat j) input) as [|b rest] eqn:ESK.
    { exfalso. apply (f_equal (@length Z)) in ESK. rewrite length_skipn in ESK. cbn in ESK. unfold ZIface.zlength in *. lia. }
    assert (RB : 0 <= b < 256).
    { rewrite Forall_forall in INR. apply INR. rewrite <- (firstn_skipn (Z.to_nat j) input). apply in_or_app. right.
      rewrite ESK. left. reflexivity. }
     
    assert (RJ : ro_cells psegsAUS m (inp + j) [C1 (Z_to_bv 8 b)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes app].
      pose proof INB as BS. unfold to_bytes in BS. rewrite <- (firstn_skipn (Z.to_nat j) input) in BS.
      rewrite map_app in BS. apply bytes_at_app in BS. destruct BS as [_ BS].
      rewrite ESK in BS. cbn [map] in BS.
      change (Z_to_bv 8 b :: map (Z_to_bv 8) rest) with ([Z_to_bv 8 b] ++ map (Z_to_bv 8) rest) in BS.
      apply bytes_at_app in BS. destruct BS as [BS _].
      rewrite length_map, length_firstn, Nat.min_l in BS by (unfold ZIface.zlength in *; lia).
      rewrite Z2Nat.id in BS by lia. exact BS. }
     
    destruct (shz_rd1I m inp (ZIface.zlength input) j (INSH ltac:(lia)) ltac:(lia) ltac:(lia) Hj) as (k & RDK & KOK).
    assert (RIJ : rng RNG (inp + j) 1) by (eapply rng_sub; [exact RI| lia| lia]).
    assert (RSJ : rng RNG (Z.shiftr (inp + j) 3 + 2147450880) 1).
    { eapply rng_sub; [exact RIS| |]; unfold shadow_of, SHB, nshz; rewrite !Z.shiftr_div_pow2 by lia;
        change (2 ^ 3) with 8; [Z.div_mod_to_equations; lia|].
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_step b rest g j Hg) in KONT.
     
    assert (TAIL : forall g' (y9 y13 y31 : word), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_next g b = g' -> 0 <= g' <= 4 ->
              evtF psegsAUS RNG Q (ST (addr! (AddrAUS.f_inflateSync + 0x408)) (Z_to_bv 64 j) y9 y13 (Z_to_bv 64 g')
                                   (Z_to_bv 64 j) y31)).
    { intros g' y9 y13 y31 EG RG. rewrite EG in KONT. zstep. zstep. zstep.
      assert (ESK1 : skipn (Z.to_nat (j + 1)) input = rest).
      { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn, ESK. reflexivity. }
      if_cases KE; zify_cond KE.
      -  
        assert (RN : rest = []).
        { apply length_zero_iff_nil. apply (f_equal (@length Z)) in ESK1. rewrite length_skipn in ESK1.
          unfold ZIface.zlength in *. lia. }
        apply (KONT g' (j + 1)). rewrite RN. reflexivity.
      - zstep. if_cases KG; zify_cond KG.
        +  
          rewrite <- ESK1 in KONT.
          apply (IH (Z.to_nat (ZIface.zlength input - (j + 1))) ltac:(lia) (j + 1) g' _ _ _ Q eq_refl ltac:(lia)
                   ltac:(lia) KONT).
        +  
          assert (G4 : g' = 4) by lia. rewrite G4 in *. zstep.
          apply (KONT 4 (j + 1)). destruct rest; reflexivity. }
     
    zstep. unfold bv_ltu. rewrite T4. rewrite ?unsigned_lit by lia. brF_f K0. clear K0.
     
    zstep. zstep. zstep. zstep. rewrite ?(sxb_small k) by lia.
     
    zstep.
    destruct KOK as [K0|(K1 & K2)];
      [ subst k; if_false
      | brF_t K9; clear K9; zstep; zstep;
        replace (Z.land (inp + j) 7) with ((inp + j) mod 8)
          by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
        pose proof (Z.mod_pos_bound (inp + j) 8 ltac:(lia)) as JM8;
        brF_t_by K9 ltac:(rewrite !A_iinitFS.signed_small64 in K9 by lia; lia); clear K9 ].
     
    all: remember (inp + j) as IJ eqn:EIJ.
    all: zstep.
    all: rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.unsigned_lit8 b) by lia.
     
    all: zstep; zstep; zstep; zstep; rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.expect_val g Hg).
     
    all: zstep; if_cases KB; zify_cond KB; rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.unsigned_lit8 b) in KB by lia.
     
    1, 3: (zstep; rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.swrap32_small (g + 1)) by lia;
           apply (TAIL (g + 1)); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_next; rewrite KB, Z.eqb_refl; reflexivity| lia]).
     
    all: (zstep; zstep; zstep; zstep; zstep; rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.unsigned_lit8 b) by lia;
          rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.uneq_val g b Hg ltac:(lia));
          apply (TAIL (if negb (b =? 0) then 0 else 4 - g));
          [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_next; rewrite (proj2 (Z.eqb_neq b _)) by (intros E; apply KB; symmetry; exact E);
            reflexivity
          | destruct (negb (b =? 0)); lia ]).
  Qed.
End ILoopA.



Section BLoopA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variables (z1 z2 z3 z4 z8 z9 z10 z11 z12 z14 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 : word)
            (F : bvmap 5 word) (fc : bv 32).
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Variable m : mem.
  Variables (B : Z) (bl : list Z).
  Hypothesis BB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m B (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes bl).
  Hypothesis BR : Forall (fun b => 0 <= b < 256) bl.
  Hypothesis BA : 0 <= B /\ B + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength bl <= 2^47.
  Hypothesis RB : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength bl -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG B (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength bl).

  Notation STB pc x6 x7 x13 x16 :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR z1 z2 z3 z4 (Z_to_bv 64 4) x6 x7 z8 z9 z10 z11 z12 x13 z14 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength bl)) x16
             (Z_to_bv 64 B) z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31)
        F (Z_to_bv 64 pc) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).

  Lemma bsearch_loopA : forall (K : nat) (j g : Z) (x6 x7 : word) (Q : machine_state -> Prop),
    Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength bl - j) = K -> 0 <= j < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength bl -> 0 <= g <= 3 ->
    (forall G N (y6 y7 : word), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateSync.syncsearch_loop (skipn (Z.to_nat j) bl) g j = (G, N) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (STB (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x354)) y6 y7 (Z_to_bv 64 G) (Z_to_bv 64 N))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (STB (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x314)) x6 x7 (Z_to_bv 64 g) (Z_to_bv 64 j)).
  Proof.
    induction K as [K IH] using lt_wf_ind; intros j g x6 x7 Q HK Hj Hg KONT.
    assert (NL0 : 0 <= ZIface.zlength bl) by (unfold ZIface.zlength; lia).
    pose proof (RB ltac:(lia)) as RBl.
    destruct (skipn (Z.to_nat j) bl) as [|b rest] eqn:ESK.
    { exfalso. apply (f_equal (@length Z)) in ESK. rewrite length_skipn in ESK. cbn in ESK. unfold ZIface.zlength in *. lia. }
    assert (RBb : 0 <= b < 256).
    { rewrite Forall_forall in BR. apply BR. rewrite <- (firstn_skipn (Z.to_nat j) bl). apply in_or_app. right.
      rewrite ESK. left. reflexivity. }
     
    assert (RJ : ro_cells psegsAUS m (B + j) [C1 (Z_to_bv 8 b)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes app].
      pose proof BB as BS. unfold to_bytes in BS. rewrite <- (firstn_skipn (Z.to_nat j) bl) in BS.
      rewrite map_app in BS. apply bytes_at_app in BS. destruct BS as [_ BS].
      rewrite ESK in BS. cbn [map] in BS.
      change (Z_to_bv 8 b :: map (Z_to_bv 8) rest) with ([Z_to_bv 8 b] ++ map (Z_to_bv 8) rest) in BS.
      apply bytes_at_app in BS. destruct BS as [BS _].
      rewrite length_map, length_firstn, Nat.min_l in BS by (unfold ZIface.zlength in *; lia).
      rewrite Z2Nat.id in BS by lia. exact BS. }
    assert (RIJ : rng RNG (B + j) 1) by (eapply rng_sub; [exact RBl| lia| lia]).
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_step b rest g j Hg) in KONT.
     
    assert (TAIL : forall g' (y6 y7 : word), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_next g b = g' -> 0 <= g' <= 4 ->
              evtF psegsAUS RNG Q (STB (addr! (AddrAUS.f_inflateSync + 0x348)) y6 y7 (Z_to_bv 64 g') (Z_to_bv 64 j))).
    { intros g' y6 y7 EG RG. rewrite EG in KONT. zstep. zstep.
      assert (ESK1 : skipn (Z.to_nat (j + 1)) bl = rest).
      { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn, ESK. reflexivity. }
      if_cases KE; zify_cond KE.
      -  
        assert (RN : rest = []).
        { apply length_zero_iff_nil. apply (f_equal (@length Z)) in ESK1. rewrite length_skipn in ESK1.
          unfold ZIface.zlength in *. lia. }
        apply (KONT g' (j + 1)). rewrite RN. reflexivity.
      - zstep. if_cases KG; zify_cond KG.
        +  
          rewrite <- ESK1 in KONT.
          apply (IH (Z.to_nat (ZIface.zlength bl - (j + 1))) ltac:(lia) (j + 1) g' _ _ Q eq_refl ltac:(lia)
                   ltac:(lia) KONT).
        +  
          assert (G4 : g' = 4) by lia. rewrite G4 in *.
          apply (KONT 4 (j + 1)). destruct rest; reflexivity. }
     
    zstep. remember (B + j) as IJ eqn:EIJ. zstep.
    rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.unsigned_lit8 b) by lia.
     
    zstep; zstep; zstep; zstep; rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.expect_val g Hg).
     
    zstep; if_cases KB; zify_cond KB; rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.unsigned_lit8 b) in KB by lia.
    -  
      zstep; rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.swrap32_small (g + 1)) by lia;
        apply (TAIL (g + 1)); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_next; rewrite KB, Z.eqb_refl; reflexivity| lia].
    -  
      zstep; zstep; zstep; zstep; zstep; rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.unsigned_lit8 b) by lia;
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.uneq_val g b Hg ltac:(lia));
        apply (TAIL (if negb (b =? 0) then 0 else 4 - g));
        [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_next; rewrite (proj2 (Z.eqb_neq b _)) by (intros E; apply KB; symmetry; exact E);
          reflexivity
        | destruct (negb (b =? 0)); lia ].
  Qed.
End BLoopA.
