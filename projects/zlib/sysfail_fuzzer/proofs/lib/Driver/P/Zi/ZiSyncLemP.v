(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ZiSyncLemP to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateSync.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SymPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ZRepP ZRepLawsP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZSeqSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require IS6P ZiRepP ZiLawsP ZiEndWalkP ZiEndWalkPProof. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiKillP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyWalkPLem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiApiKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require ZiResetU ZiReset2Rep ZiUpdU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiReset2RepP ZiReset2KitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma sx32_u0 : forall n, 0 <= n < 2^32 -> (bv_unsigned (sx32 (Z_to_bv 64 n)) = 0 <-> n = 0).
Proof.
  intros n Hn. unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (2 ^ (Z.of_N 32 - 1)) with 2147483648.
  rewrite (Z.mod_small n) by lia. split; intros H; Z.div_mod_to_equations; lia.
Qed.

 
Lemma sync_m_buf : forall iv s zc, Inflate.inflateStateCheck s = false -> ZIface.zlength (zc_input zc) = 0 -> is_bits s < 8 ->
  InflateSync.inflateSync_m iv s zc = (s, mkZRet 0 [] (zc_strm zc) Z_BUF_ERROR).
Proof.
  intros iv s zc CK N0 B8. unfold InflateSync.inflateSync_m. cbv beta zeta. rewrite CK, N0, (proj2 (Z.ltb_lt _ _) B8). reflexivity.
Qed.



Definition pre_sync (s : inflate_state) : inflate_state :=
  if negb (Z.eqb (is_mode s) SYNC) then
    let s := iset_mode s SYNC in
    let k := Z.land (is_bits s) 7 in
    let s := iset_hold s (Z.shiftr (is_hold s) k) in
    let s := iset_bits s (is_bits s - k) in
    let '(s, buf) := InflateSync.sync_drain (S (Z.to_nat (Z.shiftr (is_bits s) 3))) s [] in
    let s := iset_have s 0 in
    let '(got, _) := InflateSync.syncsearch (is_have s) buf in
    iset_have s got
  else s.

Definition sync_tail (iv : ivariant) (s : inflate_state) (zc : ZCall) : inflate_state * ZRet :=
  let z := zc_strm zc in
  let input := zc_input zc in
  let '(got, len) := InflateSync.syncsearch (is_have s) input in
  let s := iset_have s got in
  let z := ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + len)) z in
  if negb (Z.eqb (is_have s) 4) then (s, ZIface.mkZRet len [] z Z_DATA_ERROR)
  else
    let s := if Z.eqb (is_flags s) (-1) then iset_wrap s 0
             else iset_wrap s (Z.land (is_wrap s) (Z.lnot 4)) in
    let flags := is_flags s in
    let in_ := zs_total_in z in
    let out := zs_total_out z in
    let '(s, z, _) := Inflate.inflateReset iv s z in
    let z := ZIface.zs_set_total_in in_ (ZIface.zs_set_total_out out z) in
    let s := iset_flags s flags in
    let s := if iv_16 iv then (if Z.eqb (is_wbits s) 0 then iset_wbits s 15 else s) else s in
    let s := iset_mode s TYPE in
    (s, ZIface.mkZRet len [] z Z_OK).

Lemma sync_m_split : forall iv s zc, Inflate.inflateStateCheck s = false ->
  (ZIface.zlength (zc_input zc) =? 0) && (is_bits s <? 8) = false ->
  InflateSync.inflateSync_m iv s zc = sync_tail iv (pre_sync s) zc.
Proof.
  intros iv s zc CK NB. unfold InflateSync.inflateSync_m, sync_tail, pre_sync. cbv beta zeta. rewrite CK, NB. reflexivity.
Qed.

 
Lemma expect_val : forall g, 0 <= g <= 3 ->
  Z.land (Z.land (Z.b2z (Z.land (bv_swrap 32 (g + 0)) 18446744073709551615 <? 2) + -1) 18446744073709551615) 255
  = (if g <? 2 then 0 else 255).
Proof. intros g Hg. assert (E : g = 0 \/ g = 1 \/ g = 2 \/ g = 3) by lia. destruct E as [ -> | [ -> | [ -> | -> ] ] ]; vm_compute; reflexivity. Qed.

 
Definition ss_next (g b : Z) : Z :=
  if b =? (if g <? 2 then 0 else 255) then g + 1 else if negb (b =? 0) then 0 else 4 - g.
Lemma ss_step : forall b rest g j, 0 <= g <= 3 ->
  InflateSync.syncsearch_loop (b :: rest) g j = InflateSync.syncsearch_loop rest (ss_next g b) (j + 1).
Proof. intros b rest g j Hg. cbn [InflateSync.syncsearch_loop]. rewrite (proj2 (Z.ltb_lt g 4)) by lia. reflexivity. Qed.

Lemma swrap32_small : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ (Z.of_N 32 - 1)) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

 
Lemma uneq_val : forall g b, 0 <= g <= 3 -> 0 <= b ->
  Z.land (Z.land (Z.b2z (0 <? b) + -1) 18446744073709551615) (Z.land (bv_swrap 32 (4 - g)) 18446744073709551615)
  = (if negb (b =? 0) then 0 else 4 - g).
Proof.
  intros g b Hg Hb. destruct (Z.eq_dec b 0) as [->|NB].
  - assert (E : g = 0 \/ g = 1 \/ g = 2 \/ g = 3) by lia. destruct E as [ -> | [ -> | [ -> | -> ] ] ]; vm_compute; reflexivity.
  - rewrite (proj2 (Z.ltb_lt 0 b)) by lia. rewrite (proj2 (Z.eqb_neq b 0)) by exact NB. reflexivity.
Qed.

 
Lemma sx32_le3 : forall g, 0 <= g < 2^32 -> (bv_unsigned (sx32 (sx32 (Z_to_bv 64 g))) <= 3 <-> g <= 3).
Proof.
  intros g Hg. unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648.
  rewrite (Z.mod_small g) by lia. destruct (Z_lt_le_dec g 2147483648) as [Hs|Hs]; split; intros H; Z.div_mod_to_equations; lia.
Qed.

 
Lemma got_le3 : forall g, 0 <= g < 2^32 ->
  (Z.land (bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 g)) + 0)) 18446744073709551615 <= 3 <-> g <= 3).
Proof.
  intros g Hg. rewrite Z.add_0_r. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648. change (2 ^ 64) with 18446744073709551616.
  rewrite (Z.mod_small g) by lia. destruct (Z_lt_le_dec g 2147483648) as [Hs|Hs]; split; intros H; Z.div_mod_to_equations; lia.
Qed.

 
Lemma zext_sx32 : forall n, 0 <= n < 2^32 -> Z.land (bv_unsigned (sx32 (Z_to_bv 64 n))) 4294967295 = n.
Proof.
  intros n Hn. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296.
  rewrite (Z.mod_small n) by lia. Z.div_mod_to_equations. lia.
Qed.

 
Lemma ss_loop_range : forall l g j G N, InflateSync.syncsearch_loop l g j = (G, N) -> 0 <= g <= 4 ->
  0 <= G <= 4 /\ j <= N <= j + ZIface.zlength l.
Proof.
  unfold ZIface.zlength. induction l as [|b l IH]; intros g j G N E Hg; cbn [InflateSync.syncsearch_loop] in E.
  - injection E as <- <-. cbn. lia.
  - destruct (g <? 4) eqn:G4.
    + apply Z.ltb_lt in G4. apply IH in E; [cbn [length]; lia|].
      destruct (b =? _); [lia|]. destruct (negb (b =? 0)); lia.
    + injection E as <- <-. cbn [length]. lia.
Qed.

 
Lemma zsrep_tin_cur : forall (m m' : mem) pv S z (ni ai tin : word),
  ZRepP.zsrep m pv S z -> (forall x, pv + 24 <= x < pv + 112 -> m' (wa x) = m (wa x)) ->
  rw_cells psegsS m' pv [C8 ni] -> rw_cells psegsS m' (pv + 8) [C4 ai] -> rw_cells psegsS m' (pv + 16) [C8 tin] ->
  ZRepP.zsrep m' pv S (ZIface.zs_set_total_in (bv_unsigned tin) z).
Proof.
  intros m m' pv S z ni ai tin ZS AGS N0 N8 T16. unfold ZRepP.zsrep, ZRepP.zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni0 & ai0 & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegsS m (pv + off) cs -> 24 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegsS m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_agree; [exact H|]. intros x Hx. apply AGS. lia. }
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

Lemma unsigned_lit8 : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b Hb. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact Hb. Qed.



Section ILoop.
  Context {rc : runConstT}.
  Variables (ra sp gp tp t1 t2 s0 s1 a0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
  Variable m : mem.
  Variables (inp : Z) (input : list Z).
  Hypothesis MI : mem_inv psegsS m.
  Hypothesis INB : bytes_at psegsS m inp (to_bytes input).
  Hypothesis INR : Forall (fun b => 0 <= b < 256) input.
  Hypothesis INL : ZIface.zlength input < 2^32.
  Hypothesis INH : inp + ZIface.zlength input <= 2^64.

   
  Notation ST pc x5 x6 x11 x14 x15 :=
    (MS (mkR ra sp gp tp x5 t1 t2 s0 s1 a0 x11 (Z_to_bv 64 inp) x14 x15 (Z_to_bv 64 (ZIface.zlength input)) (Z_to_bv 64 4) x6
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegsS)).

  Lemma isearch_loop : forall (K : nat) (j g : Z) (x5 x6 : word) (Q : machine_state -> Prop),
    Z.to_nat (ZIface.zlength input - j) = K -> 0 <= j < ZIface.zlength input -> 0 <= g <= 3 ->
    (forall G N (y5 y6 : word), InflateSync.syncsearch_loop (skipn (Z.to_nat j) input) g j = (G, N) ->
       evt psegsS Q (ST (symaddr ((SymPS.s_inflateSync + 0x1bc)%Z)) y5 y6 (Z_to_bv 64 G) (Z_to_bv 64 N) (Z_to_bv 64 N))) ->
    evt psegsS Q (ST (symaddr ((SymPS.s_inflateSync + 0x178)%Z)) x5 x6 (Z_to_bv 64 g) (Z_to_bv 64 j) (Z_to_bv 64 j)).
  Proof.
    induction K as [K IH] using lt_wf_ind; intros j g x5 x6 Q HK Hj Hg KONT.
    assert (NL0 : 0 <= ZIface.zlength input) by (unfold ZIface.zlength; lia).
    destruct (skipn (Z.to_nat j) input) as [|b rest] eqn:ESK.
    { exfalso. apply (f_equal (@length Z)) in ESK. rewrite length_skipn in ESK. cbn in ESK. unfold ZIface.zlength in *. lia. }
    assert (RB : 0 <= b < 256).
    { rewrite Forall_forall in INR. apply INR. rewrite <- (firstn_skipn (Z.to_nat j) input). apply in_or_app. right. rewrite ESK. left. reflexivity. }
     
    assert (RJ : ro_cells psegsS m (inp + j) [C1 (Z_to_bv 8 b)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes app].
      pose proof INB as BS. unfold to_bytes in BS. rewrite <- (firstn_skipn (Z.to_nat j) input) in BS.
      rewrite map_app in BS. apply bytes_at_app in BS. destruct BS as [_ BS].
      rewrite ESK in BS. cbn [map] in BS.
      change (Z_to_bv 8 b :: map (Z_to_bv 8) rest) with ([Z_to_bv 8 b] ++ map (Z_to_bv 8) rest) in BS.
      apply bytes_at_app in BS. destruct BS as [BS _].
      rewrite length_map, length_firstn, Nat.min_l in BS by (unfold ZIface.zlength in *; lia).
      rewrite Z2Nat.id in BS by lia. exact BS. }
     
    zstep. remember (inp + j) as IJ eqn:EIJ. zstep. cbv beta.
    rewrite (unsigned_lit8 b) by lia.
     
    zstep. zstep. zstep. zstep. rewrite (expect_val g Hg).
    rewrite (ss_step b rest g j Hg) in KONT.
     
    assert (TAIL : forall g' (y5 y6 : word), ss_next g b = g' -> 0 <= g' <= 4 ->
              evt psegsS Q (ST (symaddr ((SymPS.s_inflateSync + 0x1ac)%Z)) y5 y6 (Z_to_bv 64 g') (Z_to_bv 64 j) (Z_to_bv 64 j))).
    { intros g' y5 y6 EG RG. rewrite EG in KONT. zstep. zstep. zstep.
      assert (ESK1 : skipn (Z.to_nat (j + 1)) input = rest).
      { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn, ESK. reflexivity. }
      if_cases KE; zify_cond KE.
      -  
        assert (RN : rest = []).
        { apply length_zero_iff_nil. apply (f_equal (@length Z)) in ESK1. rewrite length_skipn in ESK1.
          unfold ZIface.zlength in *. lia. }
        apply (KONT g' (j + 1) y5 y6). rewrite RN. reflexivity.
      - zstep. if_cases KG; zify_cond KG.
        +  
          rewrite <- ESK1 in KONT.
          apply (IH (Z.to_nat (ZIface.zlength input - (j + 1))) ltac:(lia) (j + 1) g' y5 y6 Q eq_refl ltac:(lia) ltac:(lia) KONT).
        +  
          assert (G4 : g' = 4) by lia. rewrite G4 in *.
          apply (KONT 4 (j + 1) y5 y6). destruct rest; reflexivity. }
     
    zstep. if_cases KB; zify_cond KB.
    -  
      zstep. rewrite (swrap32_small (g + 1)) by lia.
      apply (TAIL (g + 1)); [unfold ss_next; rewrite KB, Z.eqb_refl; reflexivity| lia].
    -  
      zstep. zstep. zstep. zstep. zstep. rewrite (uneq_val g b Hg ltac:(lia)).
      apply (TAIL (if negb (b =? 0) then 0 else 4 - g)).
      + unfold ss_next. rewrite (proj2 (Z.eqb_neq b _)) by (intros E; apply KB; symmetry; exact E). reflexivity.
      + destruct (negb (b =? 0)); lia.
  Qed.
End ILoop.



Section BLoop.
  Context {rc : runConstT}.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
  Variable m : mem.
  Variables (B : Z) (bl : list Z).
  Hypothesis MI : mem_inv psegsS m.
  Hypothesis BB : bytes_at psegsS m B (to_bytes bl).
  Hypothesis BR : Forall (fun b => 0 <= b < 256) bl.
  Hypothesis BL : ZIface.zlength bl <= 4.
  Hypothesis BH : B + ZIface.zlength bl < 2^64.

   
  Notation ST pc x5 x11 x14 x17 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 x11 (Z_to_bv 64 (ZIface.zlength bl)) x14 (Z_to_bv 64 B) (Z_to_bv 64 4) x17 x5
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegsS)).

  Lemma bsearch_loop : forall (K : nat) (j g : Z) (x5 x17 : word) (Q : machine_state -> Prop),
    Z.to_nat (ZIface.zlength bl - j) = K -> 0 <= j < ZIface.zlength bl -> 0 <= g <= 3 ->
    (forall G N (y5 y17 : word), InflateSync.syncsearch_loop (skipn (Z.to_nat j) bl) g j = (G, N) ->
       evt psegsS Q (ST (symaddr ((SymPS.s_inflateSync + 0x144)%Z)) y5 (Z_to_bv 64 G) (Z_to_bv 64 N) y17)) ->
    evt psegsS Q (ST (symaddr ((SymPS.s_inflateSync + 0xfc)%Z)) x5 (Z_to_bv 64 g) (Z_to_bv 64 j) x17).
  Proof.
    induction K as [K IH] using lt_wf_ind; intros j g x5 x17 Q HK Hj Hg KONT.
    assert (NL0 : 0 <= ZIface.zlength bl) by (unfold ZIface.zlength; lia).
    destruct (skipn (Z.to_nat j) bl) as [|b rest] eqn:ESK.
    { exfalso. apply (f_equal (@length Z)) in ESK. rewrite length_skipn in ESK. cbn in ESK. unfold ZIface.zlength in *. lia. }
    assert (RB : 0 <= b < 256).
    { rewrite Forall_forall in BR. apply BR. rewrite <- (firstn_skipn (Z.to_nat j) bl). apply in_or_app. right. rewrite ESK. left. reflexivity. }
    assert (RJ : ro_cells psegsS m (B + j) [C1 (Z_to_bv 8 b)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes app].
      pose proof BB as BS. unfold to_bytes in BS. rewrite <- (firstn_skipn (Z.to_nat j) bl) in BS.
      rewrite map_app in BS. apply bytes_at_app in BS. destruct BS as [_ BS].
      rewrite ESK in BS. cbn [map] in BS.
      change (Z_to_bv 8 b :: map (Z_to_bv 8) rest) with ([Z_to_bv 8 b] ++ map (Z_to_bv 8) rest) in BS.
      apply bytes_at_app in BS. destruct BS as [BS _].
      rewrite length_map, length_firstn, Nat.min_l in BS by (unfold ZIface.zlength in *; lia).
      rewrite Z2Nat.id in BS by lia. exact BS. }
     
    zstep. remember (B + j) as BJ eqn:EBJ. zstep. cbv beta.
    rewrite (unsigned_lit8 b) by lia.
     
    zstep. zstep. zstep. zstep. rewrite (expect_val g Hg).
    rewrite (ss_step b rest g j Hg) in KONT.
     
    assert (TAIL : forall g' (y5 y17 : word), ss_next g b = g' -> 0 <= g' <= 4 ->
              evt psegsS Q (ST (symaddr ((SymPS.s_inflateSync + 0x130)%Z)) y5 (Z_to_bv 64 g') (Z_to_bv 64 j) y17)).
    { intros g' y5 y17 EG RG. rewrite EG in KONT. zstep. zstep.
      assert (ESK1 : skipn (Z.to_nat (j + 1)) bl = rest).
      { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn, ESK. reflexivity. }
      if_cases KE; zify_cond KE.
      - assert (RN : rest = []).
        { apply length_zero_iff_nil. apply (f_equal (@length Z)) in ESK1. rewrite length_skipn in ESK1.
          unfold ZIface.zlength in *. lia. }
        apply (KONT g' (j + 1) y5 y17). rewrite RN. reflexivity.
      - zstep. if_cases KG; zify_cond KG.
        + rewrite <- ESK1 in KONT.
          apply (IH (Z.to_nat (ZIface.zlength bl - (j + 1))) ltac:(lia) (j + 1) g' y5 y17 Q eq_refl ltac:(lia) ltac:(lia) KONT).
        + assert (G4 : g' = 4) by lia. rewrite G4 in *. zstep.
          apply (KONT 4 (j + 1) y5 y17). destruct rest; reflexivity. }
     
    zstep. if_cases KB; zify_cond KB.
    -  
      zstep. rewrite (swrap32_small (g + 1)) by lia.
      apply (TAIL (g + 1)); [unfold ss_next; rewrite KB, Z.eqb_refl; reflexivity| lia].
    -  
      zstep. zstep. zstep. zstep. zstep. rewrite (uneq_val g b Hg ltac:(lia)).
      apply (TAIL (if negb (b =? 0) then 0 else 4 - g)).
      + unfold ss_next. rewrite (proj2 (Z.eqb_neq b _)) by (intros E; apply KB; symmetry; exact E). reflexivity.
      + destruct (negb (b =? 0)); lia.
  Qed.
End BLoop.

 
Lemma sync_tail_err : forall iv s1 inb z G N, InflateSync.syncsearch (is_have s1) inb = (G, N) -> G <> 4 ->
  sync_tail iv s1 (mkZCall inb 0 z)
  = (iset_have s1 G, ZIface.mkZRet N [] (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) Z_DATA_ERROR).
Proof.
  intros iv s1 inb z G N ES G4. unfold sync_tail. cbv beta zeta. cbn [zc_input zc_strm]. rewrite ES.
  cbn [is_have iset_have]. rewrite (proj2 (Z.eqb_neq G 4) G4). reflexivity.
Qed.

 
Lemma pre_sync_keep : forall s,
  is_mode (pre_sync s) = (if negb (is_mode s =? SYNC) then SYNC else is_mode s)
  /\ is_flags (pre_sync s) = is_flags s /\ is_wrap (pre_sync s) = is_wrap s /\ is_check (pre_sync s) = is_check s
  /\ is_head (pre_sync s) = is_head s /\ is_wbits (pre_sync s) = is_wbits s
  /\ is_self_blk (pre_sync s) = is_self_blk s /\ is_window_blk (pre_sync s) = is_window_blk s.
Proof.
  intros s. unfold pre_sync. destruct (negb (is_mode s =? SYNC)); [| repeat split].
  cbv zeta. rewrite ZSeqSync.sync_drain_sd.
  cbn [is_hold is_bits iset_hold iset_bits iset_mode is_mode].
  destruct (ZSeqSync.sync_sd _ _ _ _) as [[h b] buf]. cbn [fst snd].
  destruct (InflateSync.syncsearch _ buf) as [got x]. destruct s; repeat split.
Qed.



Lemma pre_sync_have : forall s1 s2, InflateIeq.SEQ s1 s2 -> is_have (pre_sync s2) = is_have (pre_sync s1).
Proof.
  intros s1 s2 SQ. pose proof SQ as (CORE & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HV).
  unfold InflateIeq.icoreq in CORE.
  injection CORE as Emode _ _ _ _ _ _ _ _ _ _ _ _ Ehold Ebits _ _ _ _ _ _.
  unfold pre_sync. rewrite Emode. destruct (is_mode s1 =? SYNC) eqn:MS; cbn [negb].
  - apply HV. apply Z.eqb_eq. exact MS.
  - cbv zeta. rewrite !ZSeqSync.sync_drain_sd. cbn [is_hold is_bits iset_hold iset_bits iset_mode].
    rewrite Ehold, Ebits.
    destruct (ZSeqSync.sync_sd _ _ _ _) as [[h b] buf]. cbn [is_have iset_have].
    destruct (InflateSync.syncsearch 0 buf) as [got x]. reflexivity.
Qed.



Lemma sync_err_seq : forall ist st' inb z G N,
  InflateIeq.SEQ ist st' -> InflateInvW.WCL ist ->
  Inflate.inflateStateCheck ist = false -> (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false ->
  InflateSync.syncsearch_loop inb (is_have (pre_sync st')) 0 = (G, N) -> G <> 4 ->
  InflateSync.inflateSync_m ivar_16 ist (mkZCall inb 0 z)
    = (iset_have (pre_sync ist) G, ZIface.mkZRet N [] (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) Z_DATA_ERROR)
  /\ InflateIeq.SEQ (iset_have (pre_sync ist) G) (iset_have (pre_sync st') G).
Proof.
  intros ist st' inb z G N SQ WC CKF NBUF ESS G4.
  pose proof SQ as (CORE & _). unfold InflateIeq.icoreq in CORE.
  injection CORE as Emode _ _ _ _ _ _ _ _ _ _ _ _ _ Ebits _ _ _ _ _ _.
  assert (EH : is_have (pre_sync st') = is_have (pre_sync ist)) by (apply pre_sync_have; assumption).
  assert (ES1 : InflateSync.syncsearch (is_have (pre_sync ist)) inb = (G, N)) by (unfold InflateSync.syncsearch; rewrite <- EH; exact ESS).
  assert (ES2 : InflateSync.syncsearch (is_have (pre_sync st')) inb = (G, N)) by (unfold InflateSync.syncsearch; exact ESS).
  assert (CK2 : Inflate.inflateStateCheck st' = false) by (unfold Inflate.inflateStateCheck in *; rewrite Emode; exact CKF).
  assert (NB2 : (ZIface.zlength inb =? 0) && (is_bits st' <? 8) = false) by (rewrite Ebits; exact NBUF).
  assert (M1 : InflateSync.inflateSync_m ivar_16 ist (mkZCall inb 0 z)
               = (iset_have (pre_sync ist) G, ZIface.mkZRet N [] (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) Z_DATA_ERROR)).
  { rewrite (sync_m_split ivar_16 ist (mkZCall inb 0 z) CKF NBUF). exact (sync_tail_err ivar_16 (pre_sync ist) inb z G N ES1 G4). }
  assert (M2 : InflateSync.inflateSync_m ivar_16 st' (mkZCall inb 0 z)
               = (iset_have (pre_sync st') G, ZIface.mkZRet N [] (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) Z_DATA_ERROR)).
  { rewrite (sync_m_split ivar_16 st' (mkZCall inb 0 z) CK2 NB2). exact (sync_tail_err ivar_16 (pre_sync st') inb z G N ES2 G4). }
  destruct (ZSeqSync.SEQ_inflateSync ivar_16 ist st' (mkZCall inb 0 z) SQ (fun _ W0 => proj2 (proj2 (WC W0)))) as (_ & SQ2).
  rewrite M1, M2 in SQ2. cbn [fst] in SQ2. split; [exact M1| exact SQ2].
Qed.

 
Lemma got_eq4 : forall g, 0 <= g < 2^32 ->
  Z.land (bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 g)) + 0)) 18446744073709551615 = 4 -> g = 4.
Proof.
  intros g Hg. rewrite Z.add_0_r. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648. change (2 ^ 64) with 18446744073709551616.
  rewrite (Z.mod_small g) by lia. destruct (Z_lt_le_dec g 2147483648) as [Hs|Hs]; intros H; Z.div_mod_to_equations; lia.
Qed.

 
Lemma pre_sync_ck : forall s, Inflate.inflateStateCheck (pre_sync s) = false.
Proof.
  intros s. unfold Inflate.inflateStateCheck. destruct (pre_sync_keep s) as (EM & _). rewrite EM.
  destruct (is_mode s =? SYNC) eqn:E; cbn [negb]; [apply Z.eqb_eq in E; rewrite E|]; reflexivity.
Qed.

 
Definition wr_sync (s : inflate_state) : Z := if is_flags s =? -1 then 0 else Z.land (is_wrap s) (Z.lnot 4).
Definition w15 (w : Z) : Z := if w =? 0 then 15 else w.
Definition sync_ok_st (s : inflate_state) : inflate_state :=
  iset_mode (iset_flags (ZiReset2Rep.ir2_post s (wr_sync s) (w15 (is_wbits s))) (is_flags s)) TYPE.
Definition sync_ok_zz (s : inflate_state) (z1 : zstrm) : zstrm :=
  ZIface.zs_set_total_in (zs_total_in z1) (ZIface.zs_set_total_out (zs_total_out z1) (ZiResetU.zrk (iset_wrap s (wr_sync s)) z1)).
Definition sync_ok_z (s : inflate_state) (z : zstrm) (N : Z) : zstrm :=
  sync_ok_zz s (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z).

 



Lemma flags_m1 : forall f, -2^31 <= f < 2^31 -> Z.land f 18446744073709551615 = 18446744073709551615 -> f = -1.
Proof.
  intros f Hf H. assert (E : Z.land f 18446744073709551615 = f mod 2^64) by (change 18446744073709551615 with (Z.ones 64); apply Z.land_ones; lia).
  rewrite E in H. Z.div_mod_to_equations. lia.
Qed.

Lemma and5_mod : forall w,
  bv_unsigned (Z_to_bv 64 (Z.land (Z.land w 18446744073709551615) 18446744073709551611)) mod 2^32 = Z.land w (Z.lnot 4) mod 2^32.
Proof.
  intros w. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  replace 18446744073709551611 with (Z.lnot 4 mod 2^64) by reflexivity.
  change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_ones w 64) by lia.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 32) as [Lt|Ge].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.land_spec. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma wr_sync_range : forall s, -2^31 <= is_wrap s < 2^31 -> -2^31 <= wr_sync s < 2^31.
Proof.
  intros s Hw. unfold wr_sync. destruct (is_flags s =? -1); [lia|].
  apply ZiUpdU.land_signed32; [exact Hw| reflexivity].
Qed.

 
Lemma low32_zero : forall (a : word) v, bv_unsigned a mod 2^32 = v mod 2^32 -> -2^31 <= v < 2^31 ->
  (bv_unsigned a mod 2^32 = 0 <-> v = 0).
Proof. intros a v E Hv. rewrite E. split; intros H; [Z.div_mod_to_equations; lia| subst v; reflexivity]. Qed.

Lemma reset16 : forall s z, Inflate.inflateStateCheck s = false ->
  Inflate.inflateReset ivar_16 s z = (ZiResetU.rk_upd (ZiResetU.rw_upd s), ZiResetU.zrk s z, Z_OK).
Proof.
  intros s z CK. assert (CK' : Inflate.inflateStateCheck (ZiResetU.rw_upd s) = false) by exact CK.
  unfold ZiResetU.rw_upd in CK'. unfold Inflate.inflateReset. rewrite CK. cbv zeta.
  unfold Inflate.inflateResetKeep. rewrite CK'. unfold Inflate.auxp. change (iv_aux ivar_16) with true. cbv beta iota zeta.
  unfold ZiResetU.rk_upd, ZiResetU.zrk, ZiResetU.rw_upd. reflexivity.
Qed.




 
Lemma isk_ranges_have : forall s g, ZiRepP.isk_ranges s -> 0 <= g < 2^32 -> ZiRepP.isk_ranges (iset_have s g).
Proof. intros s g R Hg. destruct s. unfold ZiRepP.isk_ranges in *. cbn in *. intuition. Qed.

 
Lemma cell4_recast : forall (m : mem) a (x : word) v, rw_cells psegsS m a [C4 x] -> bv_unsigned x mod 2^32 = v mod 2^32 ->
  MemRel.cell psegsS m a 4 v.
Proof.
  intros m a x v H E. apply CellBridge.rw_cells_C4_cell in H. apply CellBridge.cell_ov in H. apply CellBridge.cell_ov.
  rewrite H. f_equal.
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.Z_to_le_bytes_mod 4 (bv_unsigned x) 32) by (change (Z.of_nat 4) with 4; lia).
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.Z_to_le_bytes_mod 4 v 32) by (change (Z.of_nat 4) with 4; lia).
  rewrite E. reflexivity.
Qed.

Lemma rw_C4_recast : forall (m : mem) a (x : word) v, rw_cells psegsS m a [C4 x] -> bv_unsigned x mod 2^32 = v mod 2^32 ->
  0 <= a -> a + 4 <= 2^64 -> rw_cells psegsS m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a x v H E A0 A1. pose proof H as (_ & HW). split; [| exact HW].
  apply (CellBridge.cell_ro_cells_C4 psegsS); [exact (cell4_recast m a x v H E)| lia| lia].
Qed.



Lemma avail_sub_mod : forall n N, 0 <= N <= n -> n < 2^32 ->
  bv_unsigned (Z_to_bv 64 (bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 n)) - N))) mod 2^32 = (n - N) mod 2^32.
Proof.
  intros n N HN Hn. unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296.
  rewrite (Z.mod_small n) by lia. rewrite (Z.mod_small (n - N)) by lia.
  destruct (Z_lt_le_dec n 2147483648) as [Hs|Hs]; Z.div_mod_to_equations; lia.
Qed.

Lemma land32_small : forall N, 0 <= N < 2^32 -> Z.land N 4294967295 = N.
Proof. intros N HN. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. exact HN. Qed.

Lemma tin_wrap : forall t N, 0 <= N < 2^32 -> bv_unsigned (Z_to_bv 64 (t + Z.land N 4294967295)) = ZIface.wrap64 (t + N).
Proof.
  intros t N HN. rewrite (land32_small N HN). rewrite Z_to_bv_unsigned. unfold ZIface.wrap64, bv_wrap, bv_modulus.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.



Lemma sync_old_cells : forall (m : mem) S p s,
  IS6P.is6_scalars m S p s -> wr_at psegsS m S 7176 ->
  (exists v, rw_cells psegsS m (S + 8) [C4 v]) /\ (exists v, rw_cells psegsS m (S + 12) [C4 v])
  /\ (exists v, rw_cells psegsS m (S + 24) [C4 v]) /\ (exists v, rw_cells psegsS m (S + 32) [C4 v])
  /\ (exists v, rw_cells psegsS m (S + 48) [C8 v]) /\ (exists v, rw_cells psegsS m (S + 56) [C8 v])
  /\ (exists v, rw_cells psegsS m (S + 72) [C4 v]) /\ (exists v, rw_cells psegsS m (S + 76) [C8 v])
  /\ (exists v, rw_cells psegsS m (S + 96) [C8 v]) /\ (exists v, rw_cells psegsS m (S + 104) [C4 v])
  /\ (exists v, rw_cells psegsS m (S + 120) [C8 v]) /\ (exists v, rw_cells psegsS m (S + 128) [C8 v])
  /\ (exists v, rw_cells psegsS m (S + 160) [C8 v]) /\ (exists v, rw_cells psegsS m (S + 7160) [C8 v]).
Proof.
  intros m S p s SC WS.
  assert (C4of : forall A v, MemRel.cell psegsS m A 4 v -> S <= A -> A + 4 <= S + 7176 -> exists x, rw_cells psegsS m A [C4 x])
    by (intros A v C A1 A2; eexists; eapply ZiKillP.cell_rw_C4; [exact C| exact WS| lia| lia]).
  assert (C8of : forall A v, MemRel.cell psegsS m A 8 v -> S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegsS m A [C8 x])
    by (intros A v C A1 A2; eexists; eapply ZiKillP.cell_rw_C8; [exact C| exact WS| lia| lia]).
  assert (C44of : forall A A' v1 v2, MemRel.cell psegsS m A 4 v1 -> MemRel.cell psegsS m A' 4 v2 -> A' = A + 4 ->
                    S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegsS m A [C8 x]).
  { intros A A' v1 v2 C1 C2 EA A1 A2. subst A'. eexists. apply ZiReset2KitP.rw_cells_join44P.
    apply (proj2 (ZiReset2KitP.rw_cells_cons2P _ _ _ _ _)). split; [eapply ZiKillP.cell_rw_C4; [exact C1| exact WS| lia| lia]|].
    cbn [csize]. replace (A + Z.of_nat 4) with (A + 4) by lia. eapply ZiKillP.cell_rw_C4; [exact C2| exact WS| lia| lia]. }
  split; [eapply C4of; [exact (IS6P.is6_mode _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (IS6P.is6_last _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (IS6P.is6_havedict _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (ZiReset2KitP.is6_dmaxP _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_total _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_head _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (IS6P.is6_wsize _ _ _ _ SC)| lia| lia]|].
  split; [eapply C44of; [exact (IS6P.is6_whave _ _ _ _ SC)| exact (IS6P.is6_wnext _ _ _ _ SC)| lia| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_hold _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (IS6P.is6_bits _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_lencode _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_distcode _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_next _ _ _ _ SC)| lia| lia]|].
  eapply C44of; [exact (IS6P.is6_sane _ _ _ _ SC)| exact (IS6P.is6_back _ _ _ _ SC)| lia| lia| lia].
Qed.

 
Lemma bits_u : forall b, 0 <= b < 2^32 -> bv_unsigned (zx32 (Z_to_bv 64 b)) = b.
Proof.
  intros b Hb. unfold zx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite (Z.mod_small b (2^64)) by lia. rewrite (Z.mod_small b (2^32)) by lia. apply Z.mod_small. lia.
Qed.

Lemma land_m8 : forall b, 0 <= b < 2^64 -> Z.land b 18446744073709551608 = 8 * (b / 8).
Proof.
  intros b Hb.
  replace 18446744073709551608 with (Z.shiftl (Z.ones 61) 3) by reflexivity.
  replace (8 * (b / 8)) with (Z.shiftl (Z.shiftr b 3) 3) by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, !Z.shiftl_spec by lia.
  rewrite Z.testbit_ones by lia.
  destruct (Z.lt_ge_cases i 3) as [L3|G3].
  - rewrite (Z.testbit_neg_r (Z.shiftr b 3) (i - 3)) by lia.
    replace (0 <=? i - 3) with false by (symmetry; apply Z.leb_gt; lia). apply andb_false_r.
  - rewrite Z.shiftr_spec by lia. replace (i - 3 + 3) with i by lia.
    replace (0 <=? i - 3) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
    destruct (Z.lt_ge_cases i 64) as [L64|G64].
    + replace (i - 3 <? 61) with true by (symmetry; apply Z.ltb_lt; lia). apply andb_true_r.
    + replace (i - 3 <? 61) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r.
      rewrite <- (Z.mod_small b (2^64)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

 
Lemma munch_add_sync : forall (m m' : mem) a b S, munch [(a, b)] m m' ->
  munch [(a, b); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m'.
Proof. intros m m' a b S H. eapply munch_weaken; [| exact H]. intros x Hx. cbn [outside] in *. tauto. Qed.

Lemma frame_split4 : forall (m : mem) A j rest, rw_cells psegsS m A (CB 8 j :: rest) ->
  exists p b4 b5 b6 b7, length p = 4%nat /\ rw_cells psegsS m A (CB 4 p :: C1 b4 :: C1 b5 :: C1 b6 :: C1 b7 :: rest).
Proof.
  intros m A j rest H. pose proof H as ((WF & _) & _). cbn [cells_wf cell_wf] in WF. destruct WF as (LJ & WFR).
  destruct j as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 j]]]]]]]]]; cbn [length] in LJ; try discriminate LJ.
  exists [x0; x1; x2; x3], x4, x5, x6, x7. split; [reflexivity|].
  eapply rw_cells_recast; [exact H| cbn [cells_wf cell_wf length]; repeat split; first [exact WFR| exact I| reflexivity]| reflexivity| reflexivity].
Qed.

Lemma frame_join4 : forall (m : mem) A p b4 b5 b6 b7 rest, length p = 4%nat ->
  rw_cells psegsS m A (CB 4 p :: C1 b4 :: C1 b5 :: C1 b6 :: C1 b7 :: rest) ->
  rw_cells psegsS m A (CB 8 (p ++ [b4; b5; b6; b7]) :: rest).
Proof.
  intros m A p b4 b5 b6 b7 rest LP H. pose proof H as ((WF & _) & _). cbn [cells_wf cell_wf] in WF.
  eapply rw_cells_recast; [exact H| | | ].
  - cbn [cells_wf cell_wf]. rewrite length_app, LP. split; [reflexivity| tauto].
  - cbn [cells_bytes cbytes]. rewrite <- app_assoc. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma zx32_u : forall v, bv_unsigned (zx32 v) = bv_unsigned v mod 2^32.
Proof.
  intros v. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  apply Z.mod_small. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^32) ltac:(lia)). lia.
Qed.

Lemma land1_mod32 : forall x, Z.land (x mod 2^32) 1 = Z.land x 1.
Proof. intros x. change 1 with (Z.ones 1). rewrite !Z.land_ones by lia. Z.div_mod_to_equations. lia. Qed.

Lemma tin_bv : forall t N, 0 <= N < 2^32 -> Z_to_bv 64 (t + Z.land N 4294967295) = Z_to_bv 64 (ZIface.wrap64 (t + N)).
Proof. intros t N HN. rewrite <- (tin_wrap t N HN). rewrite Z_to_bv_bv_unsigned. reflexivity. Qed.

 
Lemma sync_ok_z_wr : forall a b z N, wr_sync a = wr_sync b -> sync_ok_z a z N = sync_ok_z b z N.
Proof. intros a b z N E. unfold sync_ok_z, sync_ok_zz, ZiResetU.zrk. cbn [is_wrap iset_wrap]. rewrite E. reflexivity. Qed.

 
Lemma srep_at_have_tin : forall (mX m2 : mem) L HA pv z s S W h0 G N (ni ai : word),
  ZiRepP.srep_inf_at mX L HA pv z s S W h0 ->
  munch [(S + 156, S + 160); (pv, pv + 24)] mX m2 -> wmono psegsS mX m2 ->
  0 <= G < 2^32 -> 0 <= N < 2^32 ->
  rw_cells psegsS m2 (S + 156) [C4 (sx32 (Z_to_bv 64 G))] ->
  rw_cells psegsS m2 (pv + 0) [C8 ni] -> rw_cells psegsS m2 (pv + 8) [C4 ai] ->
  rw_cells psegsS m2 (pv + 16) [C8 (Z_to_bv 64 (zs_total_in z + Z.land N 4294967295))] ->
  ZiRepP.srep_inf_at m2 L HA pv (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) (iset_have s G) S W h0.
Proof.
  intros mX m2 L HA pv z s S W h0 G N ni ai SAt MU WM RG RN HV N0 N8 T16.
  pose proof SAt as (ZS & GZ & SC & _ & _ & RG0 & _ & _ & APt & IV).
  pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SHI.
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _ & PVH).
  destruct APt as (APS & APW). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
  pose proof (munch_agP _ mX m2 MU) as AGm.
  assert (HC4 : MemRel.cell psegsS m2 (S + 156) 4 G).
  { apply (cell4_recast m2 _ _ G HV). pose proof (zext_sx32 G RG) as E. change 4294967295 with (Z.ones 32) in E.
    rewrite Z.land_ones in E by lia. rewrite E. symmetry. apply Z.mod_small. exact RG. }
  eapply srep_inf_at_updWP with (Wr := [(S + 156, S + 160); (pv, pv + 24)]);
    [exact SAt| exact AGm| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
    | reflexivity| | exact IV].
  - intros x Hx. cbn [outside]. split; [lia| split; [lia| exact I]].
  - intros WNZ x Hx. destruct (APW WNZ) as (APWP & APWS). cbn [outside]. split; [lia| split; [lia| exact I]].
  - rewrite <- (tin_wrap (zs_total_in z) N RN).
    eapply zsrep_tin_cur; [exact ZS| | rewrite Z.add_0_r in N0; exact N0| exact N8| exact T16].
    intros x Hx. apply AGm; [lia| cbn [outside]; split; [lia| split; [lia| exact I]]].
  - exact GZ.
  - eapply is6_fupdWP; [exact SC| lia| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia| exact AGm|].
    unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdWP].
    fupdWP_go ltac:(exact HC4).
  - apply isk_ranges_have; [exact RG0| exact RG].
Qed.

 
Lemma sync_ok_proj : forall a, is_mode (sync_ok_st a) = TYPE /\ is_wrap (sync_ok_st a) = wr_sync a
  /\ is_flags (sync_ok_st a) = is_flags a /\ is_wbits (sync_ok_st a) = w15 (is_wbits a).
Proof. intros a. repeat split; reflexivity. Qed.

Lemma isk_ranges_sync : forall s, ZiRepP.isk_ranges s -> ZiRepP.isk_ranges (sync_ok_st s).
Proof.
  intros s RG. pose proof RG as RG0. unfold ZiRepP.isk_ranges in RG0.
  destruct RG0 as (_ & _ & RW & _ & _ & _ & _ & _ & RB & _).
  pose proof (wr_sync_range s RW) as WRR.
  assert (W15 : 0 <= w15 (is_wbits s) < 2^32) by (unfold w15; destruct (is_wbits s =? 0); lia).
  unfold ZiRepP.isk_ranges in *. unfold sync_ok_st, ZiReset2Rep.ir2_post. ZiReset2Rep.ir2p.
  unfold HEAD, SYNC, TYPE. ZiResetU.conj_map2 RG.
Qed.

Lemma isk_inv_sync : forall s S W, ZiRepP.isk_inv s S W -> (W <> 0 -> is_wbits s <> 0) -> ZiRepP.isk_inv (sync_ok_st s) S W.
Proof.
  intros s S W (I1 & I2 & I3 & I4 & I5 & _) KW. unfold ZiRepP.isk_inv. unfold sync_ok_st, ZiReset2Rep.ir2_post. ZiReset2Rep.ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
  split; [intros WNZ; unfold w15; rewrite (proj2 (Z.eqb_neq _ _) (KW WNZ)); exact (I5 WNZ)|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.



 
Fixpoint drain_bytes (h : Z) (n : nat) : list Z :=
  match n with O => [] | S n' => Z.land h 255 :: drain_bytes (Z.shiftr h 8) n' end.

Lemma sync_sd_drain : forall n h acc,
  ZSeqSync.sync_sd (S n) h (8 * Z.of_nat n) acc = (Z.shiftr h (8 * Z.of_nat n), 0, acc ++ drain_bytes h n).
Proof.
  assert (STEP : forall f h b acc, ZSeqSync.sync_sd (S f) h b acc
                   = if Z.leb 8 b then ZSeqSync.sync_sd f (Z.shiftr h 8) (b - 8) (acc ++ [Z.land h 255]) else (h, b, acc))
    by reflexivity.
  induction n as [|n IH]; intros h acc.
  - rewrite STEP. change (8 * Z.of_nat 0) with 0. change (8 <=? 0) with false. cbv iota.
    rewrite Z.shiftr_0_r, app_nil_r. reflexivity.
  - rewrite STEP. rewrite (proj2 (Z.leb_le 8 (8 * Z.of_nat (S n)))) by lia. cbv iota.
    replace (8 * Z.of_nat (S n) - 8) with (8 * Z.of_nat n) by lia. rewrite IH.
    rewrite Z.shiftr_shiftr by lia. replace (8 + 8 * Z.of_nat n) with (8 * Z.of_nat (S n)) by lia.
    cbn [drain_bytes]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma drain_bytes_len : forall n h, ZIface.zlength (drain_bytes h n) = Z.of_nat n.
Proof. unfold ZIface.zlength. induction n as [|n IH]; intros h; [reflexivity|]. cbn [drain_bytes length]. rewrite Nat2Z.inj_succ, IH. lia. Qed.

Lemma drain_bytes_range : forall n h, Forall (fun b => 0 <= b < 256) (drain_bytes h n).
Proof.
  induction n as [|n IH]; intros h; cbn [drain_bytes]; constructor; [| apply IH].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

 
Lemma land64_id : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx. Qed.

Lemma shr_range : forall x k, 0 <= x < 2^64 -> 0 <= k -> 0 <= Z.shiftr x k < 2^64.
Proof.
  intros x k Hx Hk. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; [lia| apply Z.pow_pos_nonneg; lia]|].
  apply (Z.le_lt_trans _ x); [apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|]; pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk); nia| lia].
Qed.

Lemma byte_of : forall x, 0 <= x < 2^64 -> Z_to_bv 8 (bv_unsigned (Z_to_bv 64 x)) = Z_to_bv 8 (Z.land x 255).
Proof.
  intros x Hx. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). change (2 ^ Z.of_N 8) with 256. rewrite (Z.mod_small x) by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2^8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma hold_drain0 : forall h b, 0 <= h < 2^b -> 0 <= b -> Z.shiftr (Z.shiftr h (b mod 8)) (8 * (b / 8)) = 0.
Proof.
  intros h b Hh Hb. rewrite Z.shiftr_shiftr by (pose proof (Z.mod_pos_bound b 8 ltac:(lia)); lia).
  replace (b mod 8 + 8 * (b / 8)) with b by (Z.div_mod_to_equations; lia).
  rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. exact Hh.
Qed.

Lemma bytes_at_firstn : forall (m : mem) A l k, bytes_at psegsS m A l -> bytes_at psegsS m A (firstn k l).
Proof. intros m A l k H. rewrite <- (firstn_skipn k l) in H. apply bytes_at_app in H. destruct H as [H _]. exact H. Qed.

Lemma frame_buf : forall (m : mem) A p c4 c5 c6 c7 rest, length p = 4%nat ->
  rw_cells psegsS m A (CB 4 p :: C1 c4 :: C1 c5 :: C1 c6 :: C1 c7 :: rest) -> bytes_at psegsS m (A + 4) [c4; c5; c6; c7].
Proof.
  intros m A p c4 c5 c6 c7 rest LP ((_ & HB) & _). cbn [cells_bytes cbytes app] in HB.
  change (p ++ c4 :: c5 :: c6 :: c7 :: cells_bytes rest) with (p ++ ([c4; c5; c6; c7] ++ cells_bytes rest)) in HB.
  apply bytes_at_app in HB. destruct HB as [_ HB]. rewrite LP in HB. change (Z.of_nat 4) with 4 in HB.
  apply bytes_at_app in HB. destruct HB as [HB _]. exact HB.
Qed.

 
Lemma pre_sync_drain : forall s, is_mode s <> SYNC -> 0 <= is_bits s < 2^32 -> 0 <= is_hold s ->
  pre_sync s = iset_have (iset_bits (iset_hold (iset_mode s SYNC) (Z.shiftr (is_hold s) (is_bits s))) 0)
                 (fst (InflateSync.syncsearch 0 (drain_bytes (Z.shiftr (is_hold s) (is_bits s mod 8)) (Z.to_nat (is_bits s / 8))))).
Proof.
  intros s MS B H. unfold pre_sync. rewrite (proj2 (Z.eqb_neq _ _) MS). cbn [negb]. cbv zeta.
  rewrite ZSeqSync.sync_drain_sd. cbn [is_hold is_bits iset_hold iset_bits iset_mode is_mode].
  replace (Z.land (is_bits s) 7) with (is_bits s mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (E8 : is_bits s - is_bits s mod 8 = 8 * Z.of_nat (Z.to_nat (is_bits s / 8)))
    by (rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
  rewrite E8.
  replace (Z.shiftr (8 * Z.of_nat (Z.to_nat (is_bits s / 8))) 3) with (Z.of_nat (Z.to_nat (is_bits s / 8)))
    by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
  rewrite Nat2Z.id, sync_sd_drain. cbn [app].
  rewrite Z.shiftr_shiftr by (pose proof (Z.mod_pos_bound (is_bits s) 8 ltac:(lia)); lia). rewrite <- E8.
  replace (is_bits s mod 8 + (is_bits s - is_bits s mod 8)) with (is_bits s) by lia.
  destruct (InflateSync.syncsearch _ _) as [got x]. cbn [fst]. reflexivity.
Qed.

 
Lemma srep_at_drain : forall (m mX : mem) L HA pv z s S W h0 SPz G,
  ZiRepP.srep_inf_at m L HA pv z s S W h0 ->
  munch [(SPz + -64, SPz); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegsS m mX ->
  S + 7176 <= SPz + -64 -> (pv + 112 <= SPz + -64 \/ SPz <= pv) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> ~ (SPz + -64 <= x < SPz)) ->
  0 <= G < 2^32 ->
  rw_cells psegsS mX (S + 8) [C4 (Z_to_bv 64 16211)] -> rw_cells psegsS mX (S + 96) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegsS mX (S + 104) [C4 (Z_to_bv 64 0)] -> rw_cells psegsS mX (S + 156) [C4 (Z_to_bv 64 G)] ->
  ZiRepP.srep_inf_at mX L HA pv z (iset_have (iset_bits (iset_hold (iset_mode s SYNC) 0) 0) G) S W h0.
Proof.
  intros m mX L HA pv z s S W h0 SPz G SAt MU WM SF PVF WAP RG C8 C80 C88 C140.
  pose proof SAt as (ZS & GZ & SC & _ & _ & RG0 & _ & _ & APt & IV).
  pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SHI.
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _ & PVH).
  destruct APt as (APS & APW). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
  pose proof (munch_agP _ m mX MU) as AGm.
  pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ C8) as K8. pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ C80) as K80.
  pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ C88) as K88. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ C140) as K140.
  rewrite !unsigned_lit in K8, K80, K88 by lia. rewrite unsigned_lit in K140 by lia.
  eapply srep_inf_at_updWP with (Wr := [(SPz + -64, SPz); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)]);
    [exact SAt| exact AGm| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
    | reflexivity| | exact IV].
  - intros x Hx. cbn [outside]. repeat split; lia.
  - intros WNZ x Hx. destruct (APW WNZ) as (APWP & APWS). pose proof (WAP WNZ x Hx) as NF. cbn [outside]. repeat split; lia.
  - apply (ZRepLawsP.zsrep_agree m mX pv S z ZS). intros x Hx. apply AGm; [lia| cbn [outside]; repeat split; lia].
  - exact GZ.
  - eapply is6_fupdWP; [exact SC| lia| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia| exact AGm|].
    unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdWP].
    

    try clear - K8 K80 K88 K140 S0 SHI APS PV0 PVH SF PVF.
    fupdWP_go ltac:(first [exact K8| exact K80| exact K88| exact K140]).
  - unfold ZiRepP.isk_ranges in *. cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits
      is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode
      is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was
      is_self_blk is_reqwrap is_reqbits iset_have iset_bits iset_hold iset_mode]. unfold HEAD, SYNC. ZiResetU.conj_map2 RG0.
Qed.
