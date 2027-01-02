(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes DslState.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag A_u32 A_u16f A_hgetA A_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_fill H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA AMemcpyW AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_keepWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA.    
Module CW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AMemcpyW.
Module MS6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanMemset6a.
Module CBr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.
Module SHA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.
Module AIm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_STAGE_W : Z := AddrAS.f_stage_bytes.
Definition A_STAGE_BAND : Z := 2304.    

 
 
 
Definition fill_srcA (vc : vmc) (payload : list BvBase.byte) (cap : Z) : list BvBase.byte * vmc :=
  let n := (u16_val vc payload) mod (cap + 1) in
  let vc' := set_pc vc (u16_pc vc payload) in
  if n =? 0 then ([], vc')
  else (map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc')),
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc'))).

Definition take_srcA (vc : vmc) (payload : list BvBase.byte) (cap : Z) : list BvBase.byte * vmc :=
  (firstn (Z.to_nat (take_w vc payload cap)) (skipn (Z.to_nat (u16_pc vc payload)) payload), take_vmc vc payload cap).

Definition stage_resA (v : vmc) (payload : list BvBase.byte) (cap kind : Z) (hsrc : list BvBase.byte) : list BvBase.byte * vmc :=
  let pick := (u8_val v payload) mod 3 in
  let v1 := set_pc v (u8_pc v) in
  if pick =? 1 then take_srcA v1 payload cap
  else if pick =? 2 then fill_srcA v1 payload cap
  else
    let v2 := set_pc v1 (u8_pc v1) in
    match hget_res v1 payload kind with
    | Some (_, p, n) => if p =? 0 then fill_srcA v2 payload cap else (firstn (Z.to_nat (Z.min n cap)) hsrc, v2)
    | None => fill_srcA v2 payload cap
    end.



Local Lemma shz_rdL : forall (mm : word -> option BvBase.byte) P len x,
  0 <= P -> 0 < len -> shz psegsAS mm P len -> P <= x < P + len ->
  exists k, ov_read_bytes psegsAS mm (wa (Z.shiftr x 3 + SHB)) 1 = Some [Z_to_bv 8 k] /\ addr_ok x k.
Proof.
  intros mm P len x HP Hl (r & Hr & Hu) Hx.
  pose proof (nshz_pos P len HP Hl) as Hn.
  pose proof (shr3_mono P x HP ltac:(lia)) as M1.
  pose proof (shr3_mono x (P + len - 1) ltac:(lia) ltac:(lia)) as M2.
  set (i := Z.shiftr x 3 - Z.shiftr P 3).
  assert (EA : wa (Z.shiftr x 3 + SHB) = wa (shadow_of P + i)) by (unfold shadow_of; subst i; f_equal; lia).
  destruct (Nat.lt_ge_cases (Z.to_nat i) (Nat.pred (nshz P len))) as [Hlt | Hge].
  - exists 0. split; [| left; reflexivity].
    apply (u8ro_read psegsAS mm (shadow_of P) (shz_bytes P len r) i (Z_to_bv 8 0) _ Hu); [| subst i; lia | exact EA].
    unfold shz_bytes. rewrite nth_error_app1 by (rewrite repeat_length; exact Hlt). apply nth_error_repeat. exact Hlt.
  - exists r. split.
    + apply (u8ro_read psegsAS mm (shadow_of P) (shz_bytes P len r) i (Z_to_bv 8 r) _ Hu); [| subst i; lia | exact EA].
      unfold shz_bytes. rewrite nth_error_app2 by (rewrite repeat_length; exact Hge). rewrite repeat_length.
      replace (Z.to_nat i - Nat.pred (nshz P len))%nat with 0%nat by (unfold nshz in *; subst i; lia). reflexivity.
    + destruct Hr as [-> | (R1 & R2)]; [left; reflexivity | right; split; [exact R1 |]].
      assert (Hg : Z.shiftr x 3 = Z.shiftr (P + len - 1) 3) by (unfold nshz in *; subst i; lia).
      rewrite !Z.shiftr_div_pow2 in Hg by lia. change (2 ^ 3) with 8 in Hg. Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma split_cells_appL : forall (mm : word -> option BvBase.byte) A (l1 l2 : list BvBase.byte),
  rw_cells psegsAS mm A [CB (length (l1 ++ l2)) (l1 ++ l2)] -> rw_cells psegsAS mm A [CB (length l1) l1; CB (length l2) l2].
Proof.
  intros mm A l1 l2 H.
  pose proof (rw_cells_split_CB psegsAS mm A [] (length (l1 ++ l2)) (l1 ++ l2) [] [length l1; length l2] H
                ltac:(cbn [sum_nat]; rewrite length_app; lia)) as H2.
  cbn [mk_CB_cells app] in H2.
  rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all in H2.
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O, app_nil_l, firstn_all in H2.
  exact H2.
Qed.

 
Local Ltac hideH H := let T := type of H in change T with (id T) in H.

 
Local Lemma remu_litA : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

Local Lemma land16_smallA : forall x, 0 <= x < 65536 -> Z.land x 65535 = x.
Proof. intros x Hx. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Local Lemma fb_list_lengthA : forall k x, length (fb_list k x) = k.
Proof. induction k as [|k IH]; intros x; cbn [fb_list length]; [reflexivity | rewrite IH; reflexivity]. Qed.

Local Lemma set_rng_sameA : forall vc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_rng vc (mv_rng vc) = vc.
Proof. intros vc. destruct vc; reflexivity. Qed.
Local Lemma set_pc_sameA : forall vc, set_pc vc (mv_pc vc) = vc.
Proof. intros vc. destruct vc; reflexivity. Qed.



Local Fixpoint checkNA (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNA k' f end.
Local Lemma checkN_soundA : forall k f, checkNA k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNA] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.
Local Definition mod3_exprA (b : Z) : Z :=
  Z.land (bv_swrap 32 (bv_swrap 32 (b - ((b * 171) mod 18446744073709551616) ≫ 9) mod 18446744073709551616
                       - (((b * 171) mod 18446744073709551616) ≫ 9) ≪ 1 mod 18446744073709551616)
            mod 18446744073709551616) 255.
Local Lemma mod3_exprA_eq : forall b, 0 <= b < 256 -> mod3_exprA b = b mod 3.
Proof.
  intros b Hb. apply Z.eqb_eq. apply (checkN_soundA 256 (fun x => mod3_exprA x =? x mod 3)); [vm_compute; reflexivity| exact Hb].
Qed.

 
Local Lemma Z_to_le_bytes_of_leA : forall bs : list BvBase.byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. change (bv_modulus 8) with 256 in Hb.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2^8).
    apply Z.bits_inj'. intros k Hk. rewrite <- Z.land_ones by lia. rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec by lia.
    destruct (Z.ltb_spec k 8).
    + rewrite Z.ones_spec_low by lia. rewrite (Z.testbit_neg_r _ (k - 8)) by lia. rewrite orb_false_r, andb_true_r. reflexivity.
    + rewrite (Z.ones_spec_high 8 k) by lia. rewrite andb_false_r.
      rewrite <- (Z.mod_small (bv_unsigned b) (2^8)) by lia. rewrite <- Z.land_ones by lia. rewrite Z.land_spec, (Z.ones_spec_high 8 k) by lia.
      rewrite andb_false_r. reflexivity.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) 8) with (bytes_le_to_Z bs); [exact IH|].
    rewrite Z.shiftr_lor. rewrite Z.shiftr_shiftl_l by lia. rewrite Z.sub_diag, Z.shiftl_0_r.
    rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by lia. rewrite Z.lor_0_l. reflexivity.
Qed.

Local Lemma rw_cells_CB8_C8A : forall (mm : word -> option BvBase.byte) A bs,
  rw_cells psegsAS mm A [CB 8 bs] -> rw_cells psegsAS mm A [C8 (le_bytes_to_word bs)].
Proof.
  intros mm A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold le8, word_to_le_bytes, le_bytes_to_word.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z_to_le_bytes_mod by lia. rewrite <- HL at 1. apply Z_to_le_bytes_of_leA.
Qed.

 
Local Lemma hget_scan_wfA : forall hs t c kind e, Forall h_wf hs -> hget_scan hs t c kind = Some e -> h_wf e.
Proof.
  intros hs t c kind e WF. revert t. induction c as [|c IH]; intros t H; cbn [hget_scan] in H; [discriminate|].
  destruct (nth_error hs (Z.to_nat (t mod 16))) as [[[k p] n]|] eqn:E; [|discriminate].
  destruct (k =? kind). { inversion H; subst. eapply (Forall_forall (A := Z * Z * Z)); [exact WF | eapply nth_error_In; exact E]. }
  eapply IH. exact H.
Qed.

Local Lemma dsl_hget_wfA : forall vc payload kind e, vmc_wf vc -> hget_res vc payload kind = Some e -> h_wf e.
Proof. intros vc payload kind e WF H. eapply hget_scan_wfA; [exact (wf_h vc WF) | exact H]. Qed.

 
Local Lemma take_w_rangeA : forall vc payload cap, 0 <= cap -> mv_pc vc <= mv_frame_end vc ->
  0 <= take_w vc payload cap /\ u16_pc vc payload + take_w vc payload cap <= mv_frame_end vc /\ take_w vc payload cap <= cap.
Proof.
  intros vc payload cap Hc LE. pose proof (u16_bounds (mv_frame_end vc) payload (mv_pc vc) LE) as [R B].
  unfold take_w, u16_val, u16_pc in *. pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end vc) payload (mv_pc vc))) (cap + 1) ltac:(lia)).
  destruct (Z.ltb_spec (snd (u16_fun (mv_frame_end vc) payload (mv_pc vc))) (mv_frame_end vc)); lia.
Qed.

Local Lemma take_ptrA_pos : forall vc payload cap, 0 < take_w vc payload cap ->
  take_ptrA vc payload = mv_prog vc + u16_pc vc payload.
Proof.
  intros vc payload cap H. unfold take_w, take_ptrA in *. cbv zeta in *.
  destruct (u16_pc vc payload <? mv_frame_end vc); [reflexivity| lia].
Qed.

Local Lemma bytes_at_firstnA : forall (mm : word -> option BvBase.byte) A bs n,
  bytes_at psegsAS mm A bs -> bytes_at psegsAS mm A (firstn n bs).
Proof.
  intros mm A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [H _]. exact H.
Qed.

Local Lemma bytes_at_skipnA : forall (mm : word -> option BvBase.byte) A bs n,
  bytes_at psegsAS mm A bs -> bytes_at psegsAS mm (A + Z.of_nat (Nat.min n (length bs))) (skipn n bs).
Proof.
  intros mm A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [_ H].
  rewrite length_firstn in H. exact H.
Qed.

 
Local Lemma shz_subL : forall (mm : word -> option BvBase.byte) P len P' len', shz psegsAS mm P len -> 0 <= P -> P <= P' ->
  0 < len' -> P' + len' <= P + len -> shz psegsAS mm P' len'.
Proof.
  intros mm P len P' len' (r & RL & U) P0 L1 L2 L3.
  set (g0 := Z.shiftr P 3). set (gl := Z.shiftr (P + len - 1) 3).
  set (g0' := Z.shiftr P' 3). set (gl' := Z.shiftr (P' + len' - 1) 3).
  assert (EQ : g0 = P / 8 /\ gl = (P + len - 1) / 8 /\ g0' = P' / 8 /\ gl' = (P' + len' - 1) / 8).
  { subst g0 gl g0' gl'. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. repeat split. }
  destruct EQ as (E0 & El & E0' & El').
  assert (M1 : g0 <= g0') by (rewrite E0, E0'; apply Z.div_le_mono; lia).
  assert (M2 : gl' <= gl) by (rewrite El, El'; apply Z.div_le_mono; lia).
  assert (M3 : g0' <= gl') by (rewrite E0', El'; apply Z.div_le_mono; lia).
  assert (NL : Z.of_nat (nshz P len) = gl - g0 + 1) by (unfold nshz; fold g0 gl; rewrite Z2Nat.id; lia).
  assert (NL' : Z.of_nat (nshz P' len') = gl' - g0' + 1) by (unfold nshz; fold g0' gl'; rewrite Z2Nat.id; lia).
  exists (if gl' =? gl then r else 0). split.
  - destruct (Z.eqb_spec gl' gl) as [Eg|Eg]; [| left; reflexivity].
    destruct RL as [R0|(R1 & R2)]; [left; exact R0| right; split; [exact R1|]].
    rewrite El, El' in Eg. Z.div_mod_to_equations. lia.
  - unfold u8ro, shadow_of in *. destruct U as (UA & UL & UB).
    unfold shz_bytes in *. rewrite length_app, repeat_length in UL. cbn [length] in UL.
    split; [lia|]. split.
    { rewrite length_app, repeat_length. cbn [length]. lia. }
    intros i Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
    replace (Z.shiftr P' 3 + SHB + Z.of_nat i) with (Z.shiftr P 3 + SHB + Z.of_nat (Z.to_nat (g0' - g0) + i)) by (fold g0 g0'; lia).
    rewrite (UB (Z.to_nat (g0' - g0) + i)%nat) by (rewrite length_app, repeat_length; cbn [length]; lia).
    assert (HN : (Nat.pred (nshz P len) = Z.to_nat (gl - g0))%nat) by lia.
    assert (HN' : (Nat.pred (nshz P' len') = Z.to_nat (gl' - g0'))%nat) by lia.
    rewrite HN, HN'.
    destruct (Nat.lt_ge_cases i (Z.to_nat (gl' - g0'))) as [Li|Li].
    + rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite !nth_error_repeat by lia. reflexivity.
    + assert (Ei : i = Z.to_nat (gl' - g0')) by lia. subst i.
      rewrite (nth_error_app2 (repeat (Z_to_bv 8 0) (Z.to_nat (gl' - g0')))) by (rewrite repeat_length; lia).
      rewrite repeat_length, Nat.sub_diag. cbn [nth_error].
      destruct (Z.eqb_spec gl' gl) as [Eg|Eg].
      * rewrite nth_error_app2 by (rewrite repeat_length; lia). rewrite repeat_length.
        replace (Z.to_nat (g0' - g0) + Z.to_nat (gl' - g0') - Z.to_nat (gl - g0))%nat with 0%nat by lia. reflexivity.
      * assert (Lt : gl' < gl) by (clear - Eg M2; lia).
        rewrite nth_error_app1 by (rewrite repeat_length; clear - Lt M1 M3; lia).
        rewrite nth_error_repeat by (clear - Lt M1 M3; lia). reflexivity.
Qed.

Local Lemma asan_win_subL : forall (mm : word -> option BvBase.byte) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mm P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mm P' n'.
Proof.
  intros mm P n P' n' (AM & NS & RLO & RHI & R1 & R2 & R3 & R4 & W) L1 L2 L3.
  split; [unfold amem_rng in *; lia|]. split; [lia|].
   
  exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia|]. exact W.
Qed.

Local Lemma asan_win_wmonoL : forall (mm mm' : word -> option BvBase.byte) P n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mm P n -> wmono psegsAS mm mm' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mm' P n.
Proof.
  intros mm mm' P n (AM & NS & RLO & RHI & R1 & R2 & R3 & R4 & W) WM.
  split; [exact AM|]. split; [exact NS|].
  exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw, wr_at in *.
  destruct W as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. apply WM. apply W2. exact Hi.
Qed.

Local Lemma win_shad_rng_subL : forall (RNG' : footprint) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG' P n -> 0 <= P -> P <= P' -> 0 <= n' ->
  P' + n' <= P + n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG' P' n'.
Proof.
  intros RNG' P n P' n' H HP L1 L2 L3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng in *.
  eapply rng_sub; [exact H | |];
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
    rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Section ProofA.
  Context {rc : runConstT}.
  Variables (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (RNG : footprint) (sp vA D : Z) (v : vmc) (payload : list BvBase.byte)
            (cap kind lo : Z) (junk hsrc : list BvBase.byte) (m : word -> option BvBase.byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis HC : 1 <= cap <= 65535.
  Hypothesis SP16 : sp mod 16 = 0.
  Hypothesis SP47 : sp <= 2 ^ 47.
  Hypothesis LO : lo + A_STAGE_BAND <= sp.
  Hypothesis LOA : ATOP <= lo.
  Hypothesis SEPV : sp <= vA \/ vA + VSIZE <= sp - A_STAGE_BAND.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.
  Hypothesis D0 : 0 < D.
  Hypothesis DHI : D + cap < 2^64.
  Hypothesis DSV : D + cap <= vA \/ vA + VSIZE <= D.
  Hypothesis DSS : D + cap <= sp - A_STAGE_BAND \/ sp <= D.
  Hypothesis DSP : D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D.
  Definition A_stageW : list (Z * Z) := [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 2304, sp)].

   
  Definition A_stage_post (staged : list BvBase.byte) (vf : vmc) : machine_state -> Prop :=
    fun ms' => exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (junk' : list BvBase.byte)
                      (m' : word -> option BvBase.byte),
      ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (Z.of_nat (length staged))) y11 y12 y13 y14 y15 y16 y17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
               F (ret_pc x1) fc None m' (seg_rom psegsAS)
      /\ munch A_stageW m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m'
      /\ VAT psegsAS m' vA vf /\ u8ro psegsAS m' (mv_prog v) payload /\ stk psegsAS m' lo sp
      /\ rw_cells psegsAS m' D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'].

  

  Lemma stageA_epilogue : forall (staged junk' : list BvBase.byte) (vf : vmc) (mc : word -> option BvBase.byte)
      (c0 : list BvBase.byte) (o : word)
      (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word),
    VAT psegsAS mc vA vf -> u8ro psegsAS mc (mv_prog v) payload -> mem_inv psegsAS mc -> stk psegsAS mc lo (sp + -64) ->
    rw_cells psegsAS mc (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsAS mc D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'] ->
    munch A_stageW m mc -> wmono psegsAS m mc ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG (A_stage_post staged vf)
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 (Z.of_nat (length staged))) y20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrAS.f_stage_bytes + 0x1cc))) fc None mc (seg_rom psegsAS)).
  Proof.
    intros until y31. intros V PB MI ST FR DCf MU WM FSTK FIMG. unfold A_stageW, A_STAGE_BAND in *.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : sp + -64 <= 2^64) by (destruct ST as (? & ? & _); assumption).
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evtF_done. unfold A_stage_post. do 16 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [exact V|]. split; [exact PB|]. split; [exact ST| exact DCf].
  Qed.

  

  Lemma stageA_copy : forall (src junkc : list BvBase.byte) (k S : Z) (vf : vmc) (mc : word -> option BvBase.byte)
      (c0 : list BvBase.byte) (o : word)
      (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word),
    VAT psegsAS mc vA vf -> u8ro psegsAS mc (mv_prog v) payload -> mem_inv psegsAS mc -> stk psegsAS mc lo (sp + -64) ->
    rw_cells psegsAS mc (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsAS mc D [CB (Z.to_nat cap) junkc] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn psegsAS mc (Z_to_bv 64 S) (Z.to_nat k) = Some src ->
    0 < k <= cap -> 0 < S -> S + k < 2 ^ 64 -> (S + k <= D \/ D + k <= S) ->
    (S + k <= sp + -64 - 2240 \/ sp + -64 <= S) -> (D + cap <= lo \/ sp <= D) ->
    shz psegsAS mc S k -> shz psegsAS mc D k ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mc S k ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mc D k ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mc ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG S k -> rng RNG D k ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG S k ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG D k ->
    rng RNG lo (sp - lo) ->
    munch A_stageW m mc -> wmono psegsAS m mc ->
    evtF psegsAS RNG (A_stage_post src vf)
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) y9 y10 (Z_to_bv 64 S) y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 k) y20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrAS.f_stage_bytes + 0x1c0))) fc None mc (seg_rom psegsAS)).
  Proof.
    intros until y31. intros V PB MI ST FR DC RDS KR S0 SK SEP SSEP DSL SHS SHD AWS AWD RTC RIMG RS RDr WS WD FSTK MU WM.
    unfold A_stageW, A_STAGE_BAND in *.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEPq). unfold VSIZE in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : sp + -64 <= 2^64) by (destruct ST as (? & ? & _); assumption).
    destruct RTC as ((_ & SB2) & _ & _ & (RM1 & RM2 & RM3 & _) & (LG1 & LG2)).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn_length _ _ _ _ _ RDS) as Hlen.
    assert (SRC : bytes_at psegsAS mc S src).
    { apply CBr.ov_bytes_at; [lia | rewrite Hlen; lia |].
      rewrite Hlen, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.ov_rdn. exact RDS. }
    pose proof (CBr.cell_ro_cells_C8 AIm.asegs mc _ _ RM1 ltac:(lia) ltac:(lia)) as FG1.
    pose proof (MS6.am_cell_ro_C1 mc _ _ RM2 ltac:(lia) ltac:(lia) ltac:(lia)) as FG2.
    pose proof (CBr.cell_ro_cells_C8 AIm.asegs mc _ _ RM3 ltac:(lia) ltac:(lia)) as REAL.
    destruct AWS as (AMS & NSZ & WINS). destruct AWD as (AMD & NSZD & WIND).
    destruct (MS6.am_win mc S k ltac:(lia) ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia) WINS) as (R1W & WR1).
    destruct (MS6.am_win mc D k ltac:(lia) ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia) WIND) as (R2W & WR2).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng in WS, WD.
     
    pose proof (rw_cells_split_CB psegsAS mc D [] (Z.to_nat cap) junkc [] [Z.to_nat k; (Z.to_nat cap - Z.to_nat k)%nat] DC
                  ltac:(cbn [sum_nat]; clear - KR; lia)) as DC2.
    cbn [mk_CB_cells app] in DC2. clear DC.
    pose proof (proj1 (rw_cells_app psegsAS _ _ [_] _) DC2) as [DClo DChi]. cbn [cells_size csize Nat.add] in DChi. clear DC2.
    replace (D + Z.of_nat (Z.to_nat k + 0)) with (D + k) in DChi by (clear - KR; lia).
     
    assert (BD : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; clear - D0 DHI HC; lia).
    assert (BS : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; clear - S0 SK KR; lia).
    assert (BN : bv_unsigned (Z_to_bv 64 k) = k) by (apply unsigned_lit; clear - KR HC; lia).
    assert (BSP : bv_unsigned (Z_to_bv 64 (sp + -64)) = sp + -64) by (apply unsigned_lit; clear - LO LO0 SP47; lia).
    assert (LOSP : lo <= sp + -64 - 2240) by (clear - LO; lia).
    assert (KHL : SHA.KHIGH <= lo) by (clear - LOA ALO; unfold SHA.KHIGH; lia).
    assert (DSL2 : D + k <= lo \/ sp + -64 <= D) by (clear - DSL KR; lia).
    assert (K0 : 0 <= k) by (clear - KR; lia).
    assert (KP : 0 < k) by (clear - KR; lia).
    assert (SZ0 : 0 <= S) by (clear - S0; lia).
    assert (DZ0 : 0 <= D) by (clear - D0; lia).
    assert (SH60 : S + k <= 2 ^ 60) by (clear - AMS KR; unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia).
    assert (DH60 : D + k <= 2 ^ 60) by (clear - AMD KR; unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia).
    assert (FSTK2 : rng RNG lo (sp + -64 - lo)) by (eapply rng_sub; [exact FSTK | clear - LO LO0; lia | clear - LO LO0; lia]).
    zstep. zstep. zstep.
    eapply evtF_cut.
    { eapply (CW.amemcpy_spec RNG) with (lo := lo) (src := src)
        (RLO1 := 64 * (S / 64)) (RHI1 := 64 * ((S + k + 63) / 64)) (RLO2 := 64 * (D / 64)) (RHI2 := 64 * ((D + k + 63) / 64)).
      all: rewrite ?BD, ?BS, ?BN, ?BSP.
      all: try first [ exact MI | exact ST | exact LG1 | exact SB2 | exact LG2 | exact FG1 | exact FG2 | exact REAL
                     | exact SRC | exact DClo | exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
                     | exact RIMG | exact RS | exact RDr | exact WS | exact WD
                     | exact SEP | exact SSEP | exact DSL2 | exact NSZ | exact LOSP | exact KHL | exact FSTK2 ].
       
      all: try (lazymatch goal with |- SHA.app_blk ?P _ => apply MS6.am_app_blk; [exact K0 | first [exact AMS | exact AMD]] end).
      all: try (lazymatch goal with |- SHA.unpoisoned _ ?P _ =>
                  apply MS6.am_unpoisoned_of_shz; [| | | first [exact SHS | exact SHD]];
                  [first [exact SZ0 | exact DZ0] | exact KP | first [exact SH60 | exact DH60]] end). }
    intros ms' POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & EMS & MU3 & WM3 & MI3
                      & ST3 & DC3 & SC3).
    subst ms'.
    change (seg_rom AIm.asegs) with (seg_rom psegsAS).
    

    assert (MU3' : munch [(sp + -64 - 2240, sp + -64); (D, D + k)] mc m3) by (rewrite <- BSP, <- BD, <- BN; exact MU3).
    assert (ST3' : stk psegsAS m3 lo (sp + -64)) by (rewrite <- BSP; exact ST3).
    assert (DC3' : rw_cells psegsAS m3 D [CB (Z.to_nat k) src]) by (rewrite <- BD, <- BN; exact DC3).
    clear MU3 ST3 DC3 SC3. rename MU3' into MU3. rename ST3' into ST3. rename DC3' into DC3.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    assert (V3 : VAT psegsAS m3 vA vf).
    { unfold VAT in *. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact V| exact MU3|].
      intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx. cbn [outside]. repeat split; try exact I; clear - Hx SEPV DSV KR; lia. }
    assert (PB3 : u8ro psegsAS m3 (mv_prog v) payload).
    { eapply u8ro_transport; [exact PB| exact MU3|]. cbn [disjoint_from]. repeat split; try exact I; clear - SEPP LO LO0 DSP KR PL; lia. }
    assert (FR3 : rw_cells psegsAS m3 (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact FR| exact MU3|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. repeat split; try exact I; clear - Hx DSS KR; lia. }
    assert (DChi3 : rw_cells psegsAS m3 (D + k) [CB (Z.to_nat cap - Z.to_nat k) (firstn (Z.to_nat cap - Z.to_nat k)
                      (skipn (Z.to_nat k) junkc))]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact DChi| exact MU3|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. repeat split; try exact I; clear - Hx DSS KR HC; lia. }
    assert (DCf : rw_cells psegsAS m3 D [CB (length src) src; CB (Z.to_nat cap - length src)
                    (firstn (Z.to_nat cap - Z.to_nat k) (skipn (Z.to_nat k) junkc))]).
    { apply (proj2 (rw_cells_app psegsAS _ _ [_] _)). split; [rewrite Hlen; exact DC3|].
      cbn [cells_size csize Nat.add]. replace (D + Z.of_nat (length src + 0)) with (D + k) by (rewrite Hlen; clear - KR; lia).
      replace (Z.to_nat cap - length src)%nat with (Z.to_nat cap - Z.to_nat k)%nat by (rewrite Hlen; clear - KR; lia). exact DChi3. }
    assert (MUf : munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 2304, sp)] m m3).
    { eapply munch_trans; [exact MU|]. eapply munch_weaken; [|exact MU3].
      intros x Hx. cbn [outside] in Hx |- *. repeat split; try exact I; clear - Hx KR; lia. }
    replace (Z_to_bv 64 k) with (Z_to_bv 64 (Z.of_nat (length src))) by (f_equal; rewrite Hlen; clear - KR; lia).
    eapply stageA_epilogue; try eassumption. eapply wmono_trans; [exact WM| exact WM3].
  Qed.

  

  

  Lemma stageA_fill_iter : forall (n j r : Z) (vb : vmc) (bs : list BvBase.byte) (mc : word -> option BvBase.byte)
      (c0 : list BvBase.byte) (o : word) (y1 y5 y6 y7 y15 y16 y17 y28 y29 y30 y31 : word),
    0 <= j < n -> n <= cap -> length bs = Z.to_nat cap -> 0 <= r < 2 ^ 64 ->
    VAT psegsAS mc vA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_rng vb r) -> u8arr psegsAS mc D bs ->
    u8ro psegsAS mc (mv_prog v) payload -> mem_inv psegsAS mc -> stk psegsAS mc lo (sp + -64) ->
    rw_cells psegsAS mc (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    shz0 psegsAS mc vA 648 -> shz psegsAS mc D cap ->
    amem_rng D cap -> amem_rng vA 648 -> (D + cap <= lo \/ sp <= D) ->
    rng RNG vA 648 -> rng RNG (Z.shiftr vA 3 + SHB) 81 -> rng RNG D cap ->
    (forall x, D <= x < D + cap -> rng RNG (Z.shiftr x 3 + SHB) 1) ->
    evtF psegsAS RNG
      (fun ms' => exists (a5' a6' a7' : word) (m' : word -> option BvBase.byte),
         ms' = MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 (D + j + 1)) (Z_to_bv 64 (cap + 1))
                    (Z_to_bv 64 (vA + 168)) (Z_to_bv 64 (D + j + 1)) (Z_to_bv 64 (Z.shiftr vA 3 + SHB + 21))
                    (Z_to_bv 64 1332534557) (Z_to_bv 64 (n - j + -1)) a5' a6' a7'
                    (Z_to_bv 64 vA) (Z_to_bv 64 n) (Z_to_bv 64 SHB) x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                 F (Z_to_bv 64 (addr! (AddrAS.f_stage_bytes + 0x184))) fc None m' (seg_rom psegsAS)
         /\ VAT psegsAS m' vA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_rng vb (xorshift_next r))
         /\ u8arr psegsAS m' D (upd bs (Z.to_nat j) (Z_to_bv 8 (fill_byte (xorshift_next r))))
         /\ u8ro psegsAS m' (mv_prog v) payload /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (sp + -64)
         /\ rw_cells psegsAS m' (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
         /\ shz0 psegsAS m' vA 648 /\ shz psegsAS m' D cap
         /\ munch [(vA + 168, vA + 176); (D, D + cap)] mc m' /\ wmono psegsAS mc m')
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 (D + j)) (Z_to_bv 64 (cap + 1))
               (Z_to_bv 64 (vA + 168)) (Z_to_bv 64 (D + j)) (Z_to_bv 64 (Z.shiftr vA 3 + SHB + 21))
               (Z_to_bv 64 1332534557) (Z_to_bv 64 (n - j)) y15 y16 y17
               (Z_to_bv 64 vA) (Z_to_bv 64 n) (Z_to_bv 64 SHB) x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrAS.f_stage_bytes + 0x134))) fc None mc (seg_rom psegsAS)).
  Proof.
    intros n j r vb bs mc c0 o y1 y5 y6 y7 y15 y16 y17 y28 y29 y30 y31 Hj HnC LB Hr V QA PB MI ST FR SZV SZD RDA RVA DSL
      FV FSV FD FSD.
    

    unfold A_STAGE_BAND in *.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEPq). unfold VSIZE in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (xorshift_next_range r Hr) as Hr'.
    pose proof (u8arr_bound psegsAS mc D bs QA) as QB.
    assert (RDA' : 0 <= D /\ D + cap <= 2 ^ 47) by (clear - RDA; unfold amem_rng, SHB, HIGHMEM_LO in RDA; lia).
    assert (RVA' : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (clear - RVA; unfold amem_rng, SHB, HIGHMEM_LO in RVA; lia).
    assert (FV168 : rng RNG (vA + 168) 8) by (eapply rng_sub; [exact FV | clear - RVA'; lia | clear - RVA'; lia]).
    assert (FSV21 : rng RNG (Z.shiftr vA 3 + SHB + 21) 1) by (eapply rng_sub; [exact FSV | lia | lia]).
    assert (FDJ : rng RNG (D + j) 1) by (eapply rng_sub; [exact FD | clear - Hj HnC; lia | clear - Hj HnC; lia]).
    pose proof (FSD (D + j) ltac:(clear - Hj HnC; lia)) as FSDJ.
    pose proof (munch_refl [(vA + 168, vA + 176); (D, D + cap)] mc) as MU0.
    pose proof (wmono_refl psegsAS mc) as WM0.
    assert (BOUT : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 168, vA + 176); (D, D + cap)] x).
    { clear - RDA RVA. intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZVu : u8ro psegsAS mc (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81)).
    { pose proof SZV as SZ1. unfold shz0, shadow_of in SZ1. replace 648 with (8 * 81) in SZ1 by reflexivity.
      rewrite nshz_alA in SZ1 by lia. exact SZ1. }
    hideH SZV. hideH SZD.
    vat_open V.
     
    shz_rd SZVu 21. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite (xs_eq r) by lia.
    zstep. zstep. zstep.
    idtac "FILL-CP1".
     
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (SZD' : shz psegsAS mx D cap)
        by (unfold id in SZD; eapply (shz_munch psegsAS _ mc mx D cap); [lia | lia | lia | exact BOUT | exact SZD | exact MU0]);
      destruct (shz_rdL mx D cap (D + j) ltac:(lia) ltac:(lia) SZD' ltac:(lia)) as (kd & RDd & OKd) end.
    zstep.
    destruct OKd as [K0 | (K1 & K2)]; [subst kd; zstep; if_false |].
    2: rewrite (sxb_small kd) by lia.
    2: zstep.
    2: brF_t BR.
    2: zstep.
    2: zstep.
    2: lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_land7; lia); cbv iota end.
     
    2: clear K1 K2 BR.
    all: clear RDd SZD'.
    all: idtac "FILL-CP2".
    

    all: remember (xorshift_next r) as xr eqn:Exr.
    all: zstep. all: zstep. all: zstep.
    1: zstep. 2: zstep.
    all: pose proof (u8arr_store_ok psegsAS _ _ _ j (Z_to_bv 64 (D + j)) QA ltac:(lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    all: zstep.
    all: rewrite (le1_fill xr) by lia.
    all: pose proof (u8arr_write psegsAS _ _ _ j (Z_to_bv 8 (fill_byte xr)) QA ltac:(lia)) as QA2.
    all: clear QA.
    1: store_done. 2: store_done.
    all: try clear SOK.
    all: subst xr.
    all: idtac "FILL-CP3".
     
    all: zstep.
    all: apply evtF_done.
    all: do 4 eexists.
    all: split; [reflexivity|].
    all: idtac "FILL-CP4".
    all: split; [vat_close; match goal with H : rw_cells _ _ vA _ |- _ => exact H end |].
    all: split; [exact QA2 |].
    all: split; [assumption |]. all: split; [assumption |]. all: split; [assumption |]. all: split; [assumption |].
    all: idtac "FILL-CP5".
    all: unfold id in SZV, SZD.
    all: split; [eapply (shz0_munch psegsAS _ mc); [lia | lia | lia | exact BOUT | exact SZV | exact MU0] |].
    all: split; [eapply (shz_munch psegsAS _ mc); [lia | lia | lia | exact BOUT | exact SZD | exact MU0] |].
    all: split; [exact MU0 | exact WM0].
  Qed.

  

  Lemma stageA_fill_loop : forall (k : nat) (n j r : Z) (vb : vmc) (done rest : list BvBase.byte)
      (mc : word -> option BvBase.byte) (c0 : list BvBase.byte) (o : word)
      (y1 y5 y6 y7 y15 y16 y17 y28 y29 y30 y31 : word),
    Z.to_nat (n - j) = S k -> 0 <= j -> n <= cap ->
    length done = Z.to_nat j -> length (done ++ rest) = Z.to_nat cap -> 0 <= r < 2 ^ 64 ->
    VAT psegsAS mc vA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_rng vb r) -> u8arr psegsAS mc D (done ++ rest) ->
    u8ro psegsAS mc (mv_prog v) payload -> mem_inv psegsAS mc -> stk psegsAS mc lo (sp + -64) ->
    rw_cells psegsAS mc (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    shz0 psegsAS mc vA 648 -> shz psegsAS mc D cap ->
    amem_rng D cap -> amem_rng vA 648 -> (D + cap <= lo \/ sp <= D) ->
    munch A_stageW m mc -> wmono psegsAS m mc ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA 648 -> rng RNG (Z.shiftr vA 3 + SHB) 81 -> rng RNG D cap ->
    (forall x, D <= x < D + cap -> rng RNG (Z.shiftr x 3 + SHB) 1) ->
    evtF psegsAS RNG
      (A_stage_post (done ++ map (Z_to_bv 8) (fb_list (S k) r))
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_rng vb (fb_last (S k) r)))
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 (D + j)) (Z_to_bv 64 (cap + 1))
               (Z_to_bv 64 (vA + 168)) (Z_to_bv 64 (D + j)) (Z_to_bv 64 (Z.shiftr vA 3 + SHB + 21))
               (Z_to_bv 64 1332534557) (Z_to_bv 64 (n - j)) y15 y16 y17
               (Z_to_bv 64 vA) (Z_to_bv 64 n) (Z_to_bv 64 SHB) x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrAS.f_stage_bytes + 0x134))) fc None mc (seg_rom psegsAS)).
  Proof.
    induction k as [|k IH]; intros n j r vb done rest mc c0 o y1 y5 y6 y7 y15 y16 y17 y28 y29 y30 y31
      Hk Hj HnC LD LDR Hr V QA PB MI ST FR SZV SZD RDA RVA DSL MU WM FSTK FIMG FV FSV FD FSD;
      (eapply evtF_cut;
       [ apply (stageA_fill_iter n j r vb (done ++ rest) mc c0 o y1 y5 y6 y7 y15 y16 y17 y28 y29 y30 y31);
         try assumption; clear - Hk Hj HnC LDR; lia
       | ]);
      intros ms' (a5' & a6' & a7' & m' & -> & V' & QA' & PB' & MI' & ST' & FR' & SZV' & SZD' & MU' & WM');
      unfold A_stageW in MU;
      (assert (MUf : munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 2304, sp)] m m')
         by (eapply munch_trans; [exact MU|]; eapply munch_weaken; [|exact MU'];
             intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; clear - Hx; lia));
      pose proof (wmono_trans psegsAS _ _ _ WM WM') as WMf;
      rewrite length_app in LDR;
      (destruct rest as [|x0 rest']; [cbn [length] in LDR; exfalso; clear - Hk LD LDR HnC Hj HC; lia |]);
      replace (Z.to_nat j) with (length done) in QA' by lia;
      rewrite upd_at_app in QA'.
    -  
      idtac "LOOP-CP-LAST".
      cbn [fb_list fb_last map].
      zstep. brF_f K1. clear K1. zstep.
      pose proof (rw_cells_of_u8arr psegsAS _ _ _ QA') as DC.
      replace (done ++ Z_to_bv 8 (fill_byte (xorshift_next r)) :: rest')
        with ((done ++ [Z_to_bv 8 (fill_byte (xorshift_next r))]) ++ rest') in DC by (rewrite <- app_assoc; reflexivity).
      apply split_cells_appL in DC.
      replace (length rest') with (Z.to_nat cap - length (done ++ [Z_to_bv 8 (fill_byte (xorshift_next r))]))%nat in DC
        by (rewrite length_app; cbn [length] in LDR |- *; lia).
      replace (Z_to_bv 64 n) with (Z_to_bv 64 (Z.of_nat (length (done ++ [Z_to_bv 8 (fill_byte (xorshift_next r))]))))
        by (f_equal; rewrite length_app; cbn [length]; lia).
      eapply stageA_epilogue; eassumption.
    -  
      idtac "LOOP-CP-MORE".
      zstep. brF_t K1. clear K1.
      replace (D + j + 1) with (D + (j + 1)) by lia. replace (n - j + -1) with (n - (j + 1)) by lia.
      replace (done ++ map (Z_to_bv 8) (fb_list (S (S k)) r))
        with ((done ++ [Z_to_bv 8 (fill_byte (xorshift_next r))]) ++ map (Z_to_bv 8) (fb_list (S k) (xorshift_next r)))
        by (cbn [fb_list map]; rewrite <- app_assoc; reflexivity).
      replace (fb_last (S (S k)) r) with (fb_last (S k) (xorshift_next r)) by reflexivity.
      eapply (IH n (j + 1) (xorshift_next r) vb (done ++ [Z_to_bv 8 (fill_byte (xorshift_next r))]) rest' m' c0 o);
        try eassumption.
      

      all: try (apply xorshift_next_range; exact Hr).
      all: try (rewrite <- app_assoc; cbn [app]; exact QA').
      all: try (rewrite <- app_assoc; cbn [app]; rewrite length_app; cbn [length] in LDR |- *; clear - LDR; lia).
      all: try (rewrite length_app; cbn [length]; clear - LD Hj; lia).
      all: clear - Hk Hj; lia.
  Qed.

  

  Lemma stageA_fill_path : forall (vc : vmc) (mc : word -> option BvBase.byte) (junkc c0 : list BvBase.byte) (o : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v -> 0 < mv_prog_len v ->
    VAT psegsAS mc vA vc -> u8ro psegsAS mc (mv_prog v) payload -> mem_inv psegsAS mc -> stk psegsAS mc lo (sp + -64) ->
    rw_cells psegsAS mc (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsAS mc D [CB (Z.to_nat cap) junkc] ->
    shbase_ok psegsAS mc -> shz0 psegsAS mc vA VSIZE -> shz psegsAS mc (mv_prog v) (mv_prog_len v) -> shz psegsAS mc D cap ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> amem_rng D cap -> AddrAS.img_hi <= vA ->
    (D + cap <= lo \/ sp <= D) ->
    munch A_stageW m mc -> wmono psegsAS m mc ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG D cap -> (forall x, D <= x < D + cap -> rng RNG (Z.shiftr x 3 + SHB) 1) ->
    evtF psegsAS RNG (A_stage_post (fst (fill_srcA vc payload cap)) (snd (fill_srcA vc payload cap)))
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 cap) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 vA) y19 (Z_to_bv 64 SHB) x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrAS.f_stage_bytes + 0xfc))) fc None mc (seg_rom psegsAS)).
  Proof.
    intros until y31.
    intros PREc EPG EPL PLP V PB MI ST FR DC SHB0 SZV SZP SZD RV RP RD VIM DSL MU WM FSTK FIMG FV FVS FP FPS FD FSD.
    unfold A_stageW, A_STAGE_BAND in *.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEPc).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    assert (RD' : 0 <= D /\ D + cap <= 2 ^ 47) by (clear - RD; unfold amem_rng, SHB, HIGHMEM_LO in RD; lia).
    assert (RV' : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (clear - RV; unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in RV; lia).
    rewrite <- EPG in PB. rewrite <- EPG, <- EPL in SZP, RP, FP, FPS.
     
    zstep. zstep.
    idtac "PATH-CP1".
    eapply evtF_cut.
    { eapply (dsl_u16_specA RNG (sp + -64) vA vc payload lo mc F fc); try eassumption.
      all: try (unfold VSIZE in *; rewrite ?EPG, ?EPL; lia).
      all: eapply rng_sub; [exact FSTK | clear - LO LO0; lia | clear - LO LO0; lia]. }
    intros ms' (y1' & y11' & y12' & y13' & y14' & y15' & y16' & y17' & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1 & SHB1 & SZV1 & SZP1).
    idtac "PATH-CP2".
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
     
    assert (BOUT1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (sp + -64 - 16, sp + -64)] x).
    { clear - RV LO LOA ALO. intros x Hx. cbn [outside]. unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (FR1 : rw_cells psegsAS m1 (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact FR| exact MU1|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside].
      repeat split; try exact I; clear - Hx SEPV; unfold VSIZE in SEPV; lia. }
    assert (DC1 : rw_cells psegsAS m1 D [CB (Z.to_nat cap) junkc]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact DC| exact MU1|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside].
      repeat split; try exact I; clear - Hx DSV DSL LO HC; unfold VSIZE in DSV; lia. }
    assert (SZD1 : shz psegsAS m1 D cap)
      by (eapply (shz_munch psegsAS _ mc m1 D cap); [lia | lia | lia | exact BOUT1 | exact SZD | exact MU1]).
    clear FR DC SZD.
    pose proof (u16_bounds (mv_frame_end vc) payload (mv_pc vc) PCFE) as [U16R PC1R].
    change (fst (u16_fun (mv_frame_end vc) payload (mv_pc vc))) with (u16_val vc payload) in U16R.
    change (snd (u16_fun (mv_frame_end vc) payload (mv_pc vc))) with (u16_pc vc payload) in PC1R.
     
    zstep. zstep. zstep.
     
    rewrite (Z.mod_small (u16_val vc payload) 65536) by lia.
    zstep. rewrite remu_litA by lia.
    pose proof (Z.mod_pos_bound (u16_val vc payload) (cap + 1) ltac:(lia)) as NB.
    remember (u16_val vc payload mod (cap + 1)) as n eqn:En.
    set (vc' := set_pc vc (u16_pc vc payload)) in *.
    assert (MUc : munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 2304, sp)] m m1).
    { eapply munch_trans; [exact MU|]. eapply munch_weaken; [|exact MU1].
      intros x Hx. cbn [outside] in Hx |- *. repeat split; try exact I; clear - Hx LO; lia. }
    pose proof (wmono_trans psegsAS _ _ _ WM WM1) as WMc.
    idtac "PATH-CP3".
     
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    -  
      idtac "PATH-CP3a".
      assert (FS : fill_srcA vc payload cap = ([], vc')) by (unfold fill_srcA; fold vc'; rewrite <- En, N0; reflexivity).
      rewrite N0. brF_t K0. clear K0.
      rewrite FS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegsAS _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC1
                    ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app firstn skipn] in DC2.
      change (Z_to_bv 64 0) with (Z_to_bv 64 (Z.of_nat (@length BvBase.byte []))).
      rewrite EPG in PB1.
      eapply stageA_epilogue; try eassumption. cbn [length]. rewrite Nat.sub_0_r. exact DC2.
    -  
      brF_f K0. clear K0.
      idtac "PATH-CP4".
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      idtac "PATH-CP5".
      assert (ESV : Z.shiftr (vA + 168) 3 + SHB = Z.shiftr vA 3 + SHB + 21).
      { replace (vA + 168) with (vA + 8 * 21) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESV.
      assert (FS : fill_srcA vc payload cap
                   = (map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc')),
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc')))).
      { unfold fill_srcA. fold vc'. rewrite <- En. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact NP).
        reflexivity. }
      rewrite FS. cbn [fst snd].
      assert (WFc : vmc_wf vc') by (subst vc'; apply u16_wf; assumption).
      pose proof (wf_rng vc' WFc) as Rr. unfold zu64 in Rr.
      assert (LJ : length junkc = Z.to_nat cap) by (destruct DC1 as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
      assert (FSV81 : rng RNG (Z.shiftr vA 3 + SHB) 81).
      { unfold shadow_of, VSIZE in FVS. replace 648 with (8 * 81) in FVS by reflexivity. rewrite nshz_alA in FVS by lia.
        exact FVS. }
      rewrite EPG in PB1.
      pose proof (stageA_fill_loop (Z.to_nat n - 1) n 0 (mv_rng vc') vc' [] junkc m1 c0 o y1' y5 y6 y7 y15' y16' y17'
                    y28 y29 y30 y31) as L.
      rewrite !Z.add_0_r, !Z.sub_0_r in L.
      replace (S (Z.to_nat n - 1)) with (Z.to_nat n) in L by (clear - NP NB; lia).
      cbn [app] in L. rewrite set_rng_sameA in L.
      idtac "PATH-CP6".
      eapply L; try eassumption.
      all: first [ reflexivity | (clear - NB; lia) | exact (u8arr_of_rw_cells psegsAS _ _ _ _ DC1) ].
  Qed.

  

  Lemma stageA_copy_blk : forall (src junkc : list BvBase.byte) (k Sa SB SN : Z) (vf : vmc) (mc : word -> option BvBase.byte)
      (c0 : list BvBase.byte) (o : word)
      (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word),
    VAT psegsAS mc vA vf -> u8ro psegsAS mc (mv_prog v) payload -> mem_inv psegsAS mc -> stk psegsAS mc lo (sp + -64) ->
    rw_cells psegsAS mc (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsAS mc D [CB (Z.to_nat cap) junkc] ->
    bytes_at psegsAS mc Sa src -> Z.of_nat (length src) = k ->
    0 < k <= cap -> SB <= Sa -> Sa + k <= SB + SN -> 0 < SB ->
    (Sa + k <= D \/ D + k <= Sa) -> (Sa + k <= sp + -64 - 2240 \/ sp + -64 <= Sa) -> (D + cap <= lo \/ sp <= D) ->
    shz psegsAS mc SB SN -> shz psegsAS mc D cap ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mc SB SN ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mc D cap ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mc ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG SB SN -> rng RNG D cap ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG SB SN ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG D cap ->
    rng RNG lo (sp - lo) ->
    munch A_stageW m mc -> wmono psegsAS m mc ->
    evtF psegsAS RNG (A_stage_post src vf)
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) y9 y10 (Z_to_bv 64 Sa) y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 k) y20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrAS.f_stage_bytes + 0x1c0))) fc None mc (seg_rom psegsAS)).
  Proof.
    intros until y31.
    intros V PB MI ST FR DC SB0 LS KR SB1 SB2 SBP SEP SSEP DSL SZS SZD AWS AWD RT FIMG FS FD WS WD FSTK MU WM.
    assert (S0 : 0 < Sa) by (clear - SB1 SBP; lia).
    assert (SK : Sa + k < 2 ^ 64)
      by (clear - AWS SB1 SB2 KR; destruct AWS as (AM & _); unfold amem_rng, SHB, HIGHMEM_LO in AM; lia).
    assert (RDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.rdn psegsAS mc (Z_to_bv 64 Sa) (Z.to_nat k) = Some src).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_rdn psegsAS mc Sa src 0 (length src) SB0 ltac:(lia)) as R.
      rewrite Z.add_0_r, skipn_O, firstn_all in R. replace (Z.to_nat k) with (length src) by lia. exact R. }
    idtac "BLK-CP1".
    eapply stageA_copy; try eassumption.
    

    all: lazymatch goal with
         | |- shz _ _ _ _ =>
             first [ eapply shz_subL; [exact SZS | clear - SB1 SB2 SBP KR; lia ..]
                   | eapply shz_subL; [exact SZD | clear - KR D0; lia ..] ]
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win _ _ _ =>
             first [ eapply asan_win_subL; [exact AWS | clear - SB1 SB2 SBP KR; lia ..]
                   | eapply asan_win_subL; [exact AWD | clear - KR D0; lia ..] ]
         | |- rng _ _ _ =>
             first [ eapply rng_sub; [exact FS | clear - SB1 SB2 SBP KR; lia ..]
                   | eapply rng_sub; [exact FD | clear - KR D0; lia ..] ]
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng _ _ _ =>
             first [ eapply win_shad_rng_subL; [exact WS | clear - SB1 SB2 SBP KR; lia ..]
                   | eapply win_shad_rng_subL; [exact WD | clear - KR D0; lia ..] ]
         | |- ?G => idtac "BLK-LEFT:" G; fail
         end.
  Qed.

  

  Lemma stageA_take_path : forall (vc : vmc) (mc : word -> option BvBase.byte) (junkc c0 : list BvBase.byte) (o : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v -> 0 < mv_prog_len v ->
    VAT psegsAS mc vA vc -> u8ro psegsAS mc (mv_prog v) payload -> mem_inv psegsAS mc -> stk psegsAS mc lo (sp + -64) ->
    rw_cells psegsAS mc (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsAS mc D [CB (Z.to_nat cap) junkc] ->
    shbase_ok psegsAS mc -> shz0 psegsAS mc vA VSIZE -> shz psegsAS mc (mv_prog v) (mv_prog_len v) -> shz psegsAS mc D cap ->
    shz0 psegsAS mc (sp + -56) 8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mc (mv_prog v) (mv_prog_len v) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mc D cap ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mc ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> amem_rng D cap -> AddrAS.img_hi <= vA ->
    (D + cap <= lo \/ sp <= D) ->
    munch A_stageW m mc -> wmono psegsAS m mc ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG D cap -> rng RNG (shadow_of (sp + -56)) 1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG (mv_prog v) (mv_prog_len v) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG D cap ->
    evtF psegsAS RNG (A_stage_post (fst (take_srcA vc payload cap)) (snd (take_srcA vc payload cap)))
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 cap) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 vA) y19 (Z_to_bv 64 SHB) x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrAS.f_stage_bytes + 0x1a4))) fc None mc (seg_rom psegsAS)).
  Proof.
    intros until y31.
    intros PREc EPG EPL PLP V PB MI ST FR DC SHB0 SZV SZP SZD SZO AWP AWD RT RV RP RD VIM DSL MU WM FSTK FIMG FV FVS FP FPS
      FD FSO WSP WSD.
    unfold A_stageW, A_STAGE_BAND in *.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEPc).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    rewrite <- EPG in PB. rewrite <- EPG, <- EPL in SZP, RP, FP, FPS.
     
    change [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
      with ([CB 8 c0] ++ ([C8 o] ++ [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])) in FR.
    apply (proj1 (rw_cells_app _ _ _ _ _)) in FR. destruct FR as [F0 FR1]. cbn [cells_size csize Nat.add] in FR1.
    replace (sp + -64 + Z.of_nat 8) with (sp + -56) in FR1 by lia.
    apply (proj1 (rw_cells_app _ _ _ _ _)) in FR1. destruct FR1 as [FO FS]. cbn [cells_size csize Nat.add] in FS.
    replace (sp + -56 + Z.of_nat 8) with (sp + -48) in FS by lia.
    assert (SP8 : (sp + -56) mod 8 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
     
    hideH SEPc. hideH DSP.
     
    zstep. zstep. zstep. zstep.
    idtac "TAKE-CP1".
    eapply evtF_cut.
    { eapply (dsl_take_specA RNG (sp + -64) vA (sp + -56) vc payload cap lo o mc F fc); try eassumption.
      all: try (unfold VSIZE in *; rewrite ?EPG, ?EPL; lia).
      all: try (eapply rng_sub; [exact FSTK | clear - LO LO0; lia | clear - LO LO0; lia]).
      all: try (unfold amem_rng, HIGHMEM_LO, SHB; clear - LO LOA ALO SP47; lia).
      all: try (clear - LO LOA ALO; lia). }
    idtac "TAKE-CP2".
    intros ms' (y1' & y11' & y12' & y13' & y14' & y15' & y16' & y17' & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1 & OC1
                & SHB1 & SZV1 & SZP1 & SZO1).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
     
    assert (BOUT1 : forall x, SHB <= x < HIGHMEM_LO ->
                      outside [(vA + 16, vA + 24); (sp + -56, sp + -56 + 8); (sp + -64 - 64, sp + -64)] x).
    { clear - RV LO LOA ALO. intros x Hx. cbn [outside]. unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (F0' : rw_cells psegsAS m1 (sp + -64) [CB 8 c0]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact F0| exact MU1|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside].
      repeat split; try exact I; clear - Hx SEPV; unfold VSIZE in SEPV; lia. }
    assert (FS' : rw_cells psegsAS m1 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact FS| exact MU1|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside].
      repeat split; try exact I; clear - Hx SEPV; unfold VSIZE in SEPV; lia. }
    assert (DC1 : rw_cells psegsAS m1 D [CB (Z.to_nat cap) junkc]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact DC| exact MU1|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside].
      repeat split; try exact I; clear - Hx DSV DSL LO HC; unfold VSIZE in DSV; lia. }
    assert (SZD1 : shz psegsAS m1 D cap).
    { eapply (shz_munch psegsAS _ mc m1 D cap); [| | | exact BOUT1 | exact SZD | exact MU1];
        clear - RD HC; unfold amem_rng, SHB, HIGHMEM_LO in RD; lia. }
    pose proof (asan_win_wmonoL mc m1 _ _ AWP WM1) as AWP1.
    pose proof (asan_win_wmonoL mc m1 _ _ AWD WM1) as AWD1.
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU1| exact WM1|].
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx. cbn [outside].
      repeat split; try exact I; clear - Hx VIM LO LOA ALO; lia. }
    clear F0 FS DC SZD AWP AWD RT.
    pose proof (take_w_rangeA vc payload cap ltac:(lia) PCFE) as (W0 & W1 & W2).
    pose proof (u16_bounds (mv_frame_end vc) payload (mv_pc vc) PCFE) as [_ U16R]. fold (u16_pc vc payload) in U16R.
    set (w := take_w vc payload cap) in *.
    assert (MUc : munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 2304, sp)] m m1).
    { eapply munch_trans; [exact MU|]. eapply munch_weaken; [|exact MU1].
      intros x Hx. cbn [outside] in Hx |- *. repeat split; try exact I; clear - Hx LO; lia. }
    pose proof (wmono_trans psegsAS _ _ _ WM WM1) as WMc.
     
    assert (FRw : rw_cells psegsAS m1 (sp + -64) [CB 8 c0; C8 (Z_to_bv 64 w); C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { change [CB 8 c0; C8 (Z_to_bv 64 w); C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
        with ([CB 8 c0] ++ ([C8 (Z_to_bv 64 w)] ++ [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])).
      apply (proj2 (rw_cells_app _ _ _ _ _)). split; [exact F0'|]. cbn [cells_size csize Nat.add].
      replace (sp + -64 + Z.of_nat 8) with (sp + -56) by lia.
      apply (proj2 (rw_cells_app _ _ _ _ _)). split; [exact OC1|]. cbn [cells_size csize Nat.add].
      replace (sp + -56 + Z.of_nat 8) with (sp + -48) by lia. exact FS'. }
    idtac "TAKE-CP3".
     
    zstep. zstep.
    destruct (Z.eq_dec w 0) as [W00|WP].
    -  
      assert (TS : take_srcA vc payload cap = ([], take_vmc vc payload cap))
        by (unfold take_srcA; fold w; rewrite W00; reflexivity).
      rewrite W00 in *. brF_t K0. clear K0.
      rewrite TS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegsAS _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC1
                    ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app firstn skipn] in DC2.
      change (Z_to_bv 64 0) with (Z_to_bv 64 (Z.of_nat (@length BvBase.byte []))).
      rewrite EPG in PB1.
      idtac "TAKE-CP4".
      eapply stageA_epilogue; try eassumption. cbn [length]. rewrite Nat.sub_0_r. exact DC2.
    -  
      brF_f K0. clear K0. zstep.
      rewrite (take_ptrA_pos vc payload cap) by lia. rewrite EPG.
      set (src := firstn (Z.to_nat w) (skipn (Z.to_nat (u16_pc vc payload)) payload)).
      assert (TS : take_srcA vc payload cap = (src, take_vmc vc payload cap)) by reflexivity.
      rewrite TS. cbn [fst snd].
      rewrite EPG in PB1.
      pose proof (wf_pc vc WF) as Rpc. unfold zu64 in Rpc.
      pose proof (bytes_at_skipnA _ _ _ (Z.to_nat (u16_pc vc payload)) PB1) as S1.
      replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc vc payload)) (length payload))) with (u16_pc vc payload) in S1
        by (clear - U16R FEPL PL Rpc; lia).
      pose proof (bytes_at_firstnA _ _ _ (Z.to_nat w) S1) as SRC. fold src in SRC.
      assert (LEN : Z.of_nat (length src) = w)
        by (subst src; rewrite length_firstn, length_skipn; clear - W0 W1 U16R FEPL PL Rpc; lia).
      idtac "TAKE-CP5".
      unfold id in SEPc, DSP.
      eapply (stageA_copy_blk src junkc w (mv_prog v + u16_pc vc payload) (mv_prog v) (mv_prog_len v)
                (take_vmc vc payload cap) m1 c0 (Z_to_bv 64 w)); try eassumption.
      all: first [ (rewrite <- EPG, <- EPL; exact SZP1) | (rewrite <- EPG, <- EPL; exact FP)
                 | (clear - WP W0 W2; lia) | (clear - Rpc U16R; lia) | (clear - W1 FEPL EPL; lia) | (clear - PP EPG; lia)
                 | (clear - DSP W0 W1 W2 FEPL EPL Rpc U16R; lia) | (clear - SEPP LO W1 FEPL EPL; lia) ].
  Qed.

   
  Local Lemma frame_mergeA : forall (mx : word -> option BvBase.byte) (c0 : list BvBase.byte) (w0 : word),
    rw_cells psegsAS mx (sp + -64) [CB 8 c0] -> rw_cells psegsAS mx (sp + -56) [C8 w0] ->
    rw_cells psegsAS mx (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsAS mx (sp + -64) [CB 8 c0; C8 w0; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].
  Proof.
    intros mx c0 w0 A B C.
    change [CB 8 c0; C8 w0; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
      with ([CB 8 c0] ++ ([C8 w0] ++ [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])).
    apply (proj2 (rw_cells_app _ _ _ _ _)). split; [exact A|]. cbn [cells_size csize Nat.add].
    replace (sp + -64 + Z.of_nat 8) with (sp + -56) by lia.
    apply (proj2 (rw_cells_app _ _ _ _ _)). split; [exact B|]. cbn [cells_size csize Nat.add].
    replace (sp + -56 + Z.of_nat 8) with (sp + -48) by lia. exact C.
  Qed.

  

  Lemma stageA_hget_path : forall (vc : vmc) (mc : word -> option BvBase.byte) (junkc c0 : list BvBase.byte) (o : word)
      (y1 y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v -> 0 < mv_prog_len v ->
    (forall k p n, hget_res vc payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegsAS mc p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)
       /\ (0 < n -> shz psegsAS mc p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mc p n
                   /\ rng RNG p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG p n)) ->
    VAT psegsAS mc vA vc -> u8ro psegsAS mc (mv_prog v) payload -> mem_inv psegsAS mc -> stk psegsAS mc lo (sp + -64) ->
    rw_cells psegsAS mc (sp + -64) [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsAS mc D [CB (Z.to_nat cap) junkc] ->
    shbase_ok psegsAS mc -> shz0 psegsAS mc vA VSIZE -> shz psegsAS mc (mv_prog v) (mv_prog_len v) -> shz psegsAS mc D cap ->
    shz0 psegsAS mc (sp + -56) 8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mc D cap ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mc ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> amem_rng D cap -> AddrAS.img_hi <= vA ->
    (D + cap <= lo \/ sp <= D) ->
    munch A_stageW m mc -> wmono psegsAS m mc ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG D cap -> rng RNG (shadow_of (sp + -56)) 1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG D cap ->
    (forall x, D <= x < D + cap -> rng RNG (Z.shiftr x 3 + SHB) 1) ->
    let v2 := set_pc vc (u8_pc vc) in
    let res := match hget_res vc payload kind with
               | Some (_, p, n) => if p =? 0 then fill_srcA v2 payload cap else (firstn (Z.to_nat (Z.min n cap)) hsrc, v2)
               | None => fill_srcA v2 payload cap
               end in
    evtF psegsAS RNG (A_stage_post (fst res) (snd res))
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 cap) y10 y11 y12 (Z_to_bv 64 kind) y14
               y15 y16 y17 (Z_to_bv 64 vA) y19 (Z_to_bv 64 SHB) x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrAS.f_stage_bytes + 0xcc))) fc None mc (seg_rom psegsAS)).
  Proof.
    intros until y31.
    intros PREc EPG EPL PLP HSc V PB MI ST FR DC SHB0 SZV SZP SZD SZO AWD RT RV RP RD VIM DSL MU WM FSTK FIMG FV FVS FP FPS
      FD FSO WSD FSD.
    cbv zeta.
    unfold A_stageW, A_STAGE_BAND in *.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEPc).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (u8_pre_next _ _ _ PREc) as PRE2.
    rewrite <- EPG in PB. rewrite <- EPG, <- EPL in SZP, RP, FP, FPS.
    change [CB 8 c0; C8 o; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
      with ([CB 8 c0] ++ ([C8 o] ++ [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])) in FR.
    apply (proj1 (rw_cells_app _ _ _ _ _)) in FR. destruct FR as [F0 FR1]. cbn [cells_size csize Nat.add] in FR1.
    replace (sp + -64 + Z.of_nat 8) with (sp + -56) in FR1 by lia.
    apply (proj1 (rw_cells_app _ _ _ _ _)) in FR1. destruct FR1 as [FO FS]. cbn [cells_size csize Nat.add] in FS.
    replace (sp + -56 + Z.of_nat 8) with (sp + -48) in FS by lia.
    assert (SP8 : (sp + -56) mod 8 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
    idtac "HGET-CP1".
     
    unfold VSIZE in SEPV, DSV.
     
    pose proof (munch_refl [(sp + -56, sp + -48)] mc) as MU0. pose proof (wmono_refl psegsAS mc) as WM0.
    vat_open V.
     
    hideH SEPc. hideH DSP.
     
    zstep. zstep. zstep. zstep. zstep.
    idtac "HGET-CP2".
     
    assert (V0 : VAT psegsAS m0 vA vc) by (vat_close; assumption).
    assert (BOUT0 : forall x, SHB <= x < HIGHMEM_LO -> outside [(sp + -56, sp + -48)] x).
    { clear - LO LOA ALO. intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SHB0' : shbase_ok psegsAS m0).
    { destruct SHB0 as [G1 G2]. split.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact G1| exact MU0|].
        intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. unfold A_SHGOT in Hx.
        repeat split; try exact I; clear - Hx LO LOA ALO; lia.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact G2| exact MU0|].
        intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. unfold A_SHVAR in Hx.
        repeat split; try exact I; clear - Hx LO LOA ALO; lia. }
    assert (SZV0 : shz0 psegsAS m0 vA VSIZE)
      by (eapply (shz0_munch psegsAS _ mc m0); [| | | exact BOUT0 | exact SZV | exact MU0];
          clear - RV; unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in *; lia).
    assert (SZP0 : shz psegsAS m0 (mv_prog vc) (mv_prog_len vc))
      by (eapply (shz_munch psegsAS _ mc m0); [| | | exact BOUT0 | exact SZP | exact MU0];
          clear - RP PLP EPL; unfold amem_rng, SHB, HIGHMEM_LO in *; lia).
    assert (SZD0 : shz psegsAS m0 D cap)
      by (eapply (shz_munch psegsAS _ mc m0); [| | | exact BOUT0 | exact SZD | exact MU0];
          clear - RD HC; unfold amem_rng, SHB, HIGHMEM_LO in *; lia).
    assert (SZO0 : shz0 psegsAS m0 (sp + -56) 8)
      by (eapply (shz0_munch psegsAS _ mc m0); [| | | exact BOUT0 | exact SZO | exact MU0];
          clear - LO LOA ALO SP47; lia).
    assert (RT0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m0).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU0| exact WM0|].
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx. cbn [outside].
      repeat split; try exact I; clear - Hx LO LOA ALO; lia. }
    pose proof (asan_win_wmonoL mc m0 _ _ AWD WM0) as AWD0.
    clear SHB0 SZV SZP SZD SZO RT AWD.
    idtac "HGET-CP3".
    eapply evtF_cut.
    { eapply (dsl_hget_specA RNG (sp + -64) vA (sp + -56) z64 vc payload kind lo m0 F fc); try eassumption.
      all: try (unfold VSIZE in *; rewrite ?EPG, ?EPL; lia).
      all: try (eapply rng_sub; [exact FSTK | clear - LO LO0; lia | clear - LO LO0; lia]).
      all: try (unfold amem_rng, HIGHMEM_LO, SHB; clear - LO LOA ALO SP47; lia).
      all: try (clear - LO LOA ALO; lia). }
    idtac "HGET-CP4".
     
    intros ms' (y11' & y12' & y13' & y14' & y15' & y16' & y17' & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1 & OC1
                & SHB1 & SZV1 & SZP1 & SZO1).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    assert (BOUT1 : forall x, SHB <= x < HIGHMEM_LO ->
                      outside [(vA + 16, vA + 24); (sp + -56, sp + -56 + 8); (sp + -64 - 16, sp + -64)] x).
    { clear - RV LO LOA ALO. intros x Hx. cbn [outside]. unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (F01 : rw_cells psegsAS m1 (sp + -64) [CB 8 c0]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact F0| exact MU1|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. repeat split; try exact I; clear - Hx SEPV; lia. }
    assert (FS1 : rw_cells psegsAS m1 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact FS| exact MU1|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. repeat split; try exact I; clear - Hx SEPV; lia. }
    assert (DC1 : rw_cells psegsAS m1 D [CB (Z.to_nat cap) junkc]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact DC| exact MU1|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. repeat split; try exact I; clear - Hx DSV DSL LO HC; lia. }
    assert (SZD1 : shz psegsAS m1 D cap)
      by (eapply (shz_munch psegsAS _ m0 m1 D cap); [| | | exact BOUT1 | exact SZD0 | exact MU1];
          clear - RD HC; unfold amem_rng, SHB, HIGHMEM_LO in *; lia).
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT0| exact MU1| exact WM1|].
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx. cbn [outside].
      repeat split; try exact I; clear - Hx VIM LO LOA ALO; lia. }
    pose proof (asan_win_wmonoL m0 m1 _ _ AWD0 WM1) as AWD1.
    assert (MUc : munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 2304, sp)] m m1).
    { eapply munch_trans; [exact MU|]. eapply munch_weaken; [|exact MU1].
      intros x Hx. cbn [outside] in Hx |- *. repeat split; try exact I; clear - Hx LO; lia. }
    pose proof (wmono_trans psegsAS _ _ _ WM WM1) as WMc.
    assert (MU01 : munch [(sp + -56, sp + -48); (vA + 16, vA + 24); (sp + -56, sp + -56 + 8); (sp + -64 - 16, sp + -64)] mc m1).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU0] | eapply munch_weaken; [| exact MU1]];
        intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; clear - Hx; lia. }
    rewrite EPG in PB1. rewrite EPG, EPL in SZP1. rewrite EPG, EPL in RP, FP, FPS.
    clear F0 FS DC SZD0 RT0 AWD0.
    idtac "HGET-CP5".
    destruct (hget_res vc payload kind) as [[[hk hp] hn]|] eqn:HR; rewrite ?HR in OC1; cbn [hget_p hget_n] in *.
    2: {  
      idtac "HGET-NONE".
      zstep. brF_t K0. clear K0.
      eapply (stageA_fill_path (set_pc vc (u8_pc vc))); try eassumption.
      all: first [ (cbn; assumption) | (eapply frame_mergeA; eassumption) ]. }
    pose proof (dsl_hget_wfA vc payload kind (hk, hp, hn) WF HR) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    destruct (Z.eq_dec hp 0) as [P0|PNZ].
    {  
      idtac "HGET-NULL".
      subst hp. rewrite Z.eqb_refl.
      zstep. brF_t K0. clear K0.
      eapply (stageA_fill_path (set_pc vc (u8_pc vc))); try eassumption.
      all: first [ (cbn; assumption) | (eapply frame_mergeA; eassumption) ]. }
    replace (hp =? 0) with false by (symmetry; apply Z.eqb_neq; exact PNZ).
    destruct (HSc hk hp hn eq_refl PNZ) as (HB & HLn & HD1 & HV1 & HS1 & HAS).
    unfold VSIZE in HV1.
    idtac "HGET-FOUND".
     
    zstep. brF_f K0. clear K0.
    assert (HB1 : bytes_at psegsAS m1 hp hsrc).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch psegsAS); [exact HB| exact MU01|].
      intros i Hi. cbn [outside]. repeat split; try exact I; clear - Hi HLn HV1 HS1 LO; lia. }
     
    hideH HD1. hideH HV1. hideH HS1.
     
    zstep. zstep. zstep.
    idtac "HGET-CMP".
    destruct (Z_le_gt_dec hn cap) as [LE|GT].
    -  
      brF_t K1. clear K1. rewrite Z.min_l by lia.
      zstep.
      destruct (Z.eq_dec hn 0) as [N0|NNZ].
      +  
        idtac "HGET-N0".
         
        rewrite N0 in *. brF_f K2. clear K2. cbn [Z.to_nat firstn fst snd].
        zstep.
        pose proof (rw_cells_split_CB psegsAS _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC1
                      ltac:(cbn [sum_nat]; lia)) as DC2.
        cbn [mk_CB_cells app firstn skipn] in DC2.
        change (Z_to_bv 64 0) with (Z_to_bv 64 (Z.of_nat (@length BvBase.byte []))).
        eapply stageA_epilogue; try eassumption.
        all: first [ (eapply frame_mergeA; eassumption) | (cbn [length]; rewrite Nat.sub_0_r; exact DC2) ].
      +  
        idtac "HGET-COPYN".
        brF_t K2. clear K2.
        destruct (HAS ltac:(lia)) as (SZH & AWH & FH & WSH).
        assert (BOUTa : forall x, SHB <= x < HIGHMEM_LO ->
                  outside [(sp + -56, sp + -48); (vA + 16, vA + 24); (sp + -56, sp + -56 + 8); (sp + -64 - 16, sp + -64)] x).
        { clear - RV LO LOA ALO. intros x Hx. cbn [outside]. unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
        assert (SZH1 : shz psegsAS m1 hp hn).
        { eapply (shz_munch psegsAS _ mc m1 hp hn); [| | | exact BOUTa | exact SZH | exact MU01];
            clear - AWH NNZ EWF; destruct AWH as (AM & _); unfold amem_rng, SHB, HIGHMEM_LO in AM; lia. }
        pose proof (asan_win_wmonoL mc m1 _ _ AWH (wmono_trans psegsAS _ _ _ WM0 WM1)) as AWH1.
        idtac "HGET-COPYN-2".
        unfold id in HD1, HV1, HS1.
        eapply (stageA_copy_blk (firstn (Z.to_nat hn) hsrc) junkc hn hp hp hn (set_pc vc (u8_pc vc)) m1 c0 (Z_to_bv 64 hn));
          try eassumption.
        all: first [ (eapply frame_mergeA; eassumption) | (apply bytes_at_firstnA; exact HB1)
                   | (rewrite length_firstn; clear - HLn EWF NNZ LE; lia) | (clear - EWF PNZ NNZ LE HC; lia)
                   | (clear - HD1 LE HC; lia) | (clear - HS1 LO; lia) ].
    -  
      idtac "HGET-GT".
      brF_f K1. clear K1. rewrite Z.min_r by lia.
      destruct (HAS ltac:(lia)) as (SZH & AWH & FH & WSH).
      assert (BOUTa : forall x, SHB <= x < HIGHMEM_LO ->
                outside [(sp + -56, sp + -48); (vA + 16, vA + 24); (sp + -56, sp + -56 + 8); (sp + -64 - 16, sp + -64)] x).
      { clear - RV LO LOA ALO. intros x Hx. cbn [outside]. unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
      assert (SZH1 : shz psegsAS m1 hp hn).
      { eapply (shz_munch psegsAS _ mc m1 hp hn); [| | | exact BOUTa | exact SZH | exact MU01];
          clear - AWH GT HC EWF; destruct AWH as (AM & _); unfold amem_rng, SHB, HIGHMEM_LO in AM; lia. }
      pose proof (asan_win_wmonoL mc m1 _ _ AWH (wmono_trans psegsAS _ _ _ WM0 WM1)) as AWH1.
      pose proof (munch_refl [(sp + -56, sp + -48)] m1) as MU12. pose proof (wmono_refl psegsAS m1) as WM12.
      hideH SZH1. hideH SZD1. hideH HB1.
      vat_open V1.
      zstep. zstep. zstep.
      idtac "HGET-GT-2".
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => let mm := fresh "mS" in rename mx into mm end.
      assert (V2 : VAT psegsAS mS vA (set_pc vc (u8_pc vc))) by (vat_close; assumption).
      unfold id in SZH1, SZD1, HB1, HD1, HV1, HS1.
      assert (HB2 : bytes_at psegsAS mS hp hsrc).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch psegsAS); [exact HB1| exact MU12|].
        intros i Hi. cbn [outside]. repeat split; try exact I; clear - Hi HLn HS1 LO; lia. }
      assert (SZH2 : shz psegsAS mS hp hn).
      { eapply (shz_munch psegsAS _ m1 mS hp hn); [| | | exact BOUT0 | exact SZH1 | exact MU12];
          clear - AWH GT HC EWF; destruct AWH as (AM & _); unfold amem_rng, SHB, HIGHMEM_LO in AM; lia. }
      assert (SZD2 : shz psegsAS mS D cap)
        by (eapply (shz_munch psegsAS _ m1 mS D cap); [| | | exact BOUT0 | exact SZD1 | exact MU12];
            clear - RD HC; unfold amem_rng, SHB, HIGHMEM_LO in *; lia).
      pose proof (asan_win_wmonoL m1 mS _ _ AWH1 WM12) as AWH2.
      pose proof (asan_win_wmonoL m1 mS _ _ AWD1 WM12) as AWD2.
      assert (RT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mS).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT1| exact MU12| exact WM12|].
        intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx. cbn [outside].
        repeat split; try exact I; clear - Hx LO LOA ALO; lia. }
       
      clear SZH1 SZD1 HB1 AWH1 AWD1 RT1.
      idtac "HGET-GT-3".
      eapply (stageA_copy_blk (firstn (Z.to_nat cap) hsrc) junkc cap hp hp hn (set_pc vc (u8_pc vc)) mS c0 (Z_to_bv 64 cap));
        try eassumption.
      all: first [ (eapply frame_mergeA; eassumption) | (apply bytes_at_firstnA; exact HB2)
                 | (rewrite length_firstn; clear - HLn GT HC; lia) | (clear - EWF PNZ GT HC; lia)
                 | (clear - HD1 GT HC; lia) | (clear - HS1 LO GT HC; lia) ].
  Qed.

   
  Lemma stageA_hs_munch : forall (vc : vmc) (mc mc' : word -> option BvBase.byte),
    (forall x, SHB <= x < HIGHMEM_LO -> outside [(sp + -64, sp); (vA + 16, vA + 24)] x) ->
    munch [(sp + -64, sp); (vA + 16, vA + 24)] mc mc' -> wmono psegsAS mc mc' ->
    (forall k p n, hget_res vc payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegsAS mc p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)
       /\ (0 < n -> shz psegsAS mc p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mc p n
                   /\ rng RNG p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG p n)) ->
    (forall k p n, hget_res vc payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegsAS mc' p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)
       /\ (0 < n -> shz psegsAS mc' p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mc' p n
                   /\ rng RNG p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG p n)).
  Proof.
    intros vc mc mc' BOUTx MUx WMx HSx k p n HR PN.
    destruct (HSx k p n HR PN) as (HB & HL & H1 & H2 & H3 & H4).
    pose proof H2 as H2u. unfold VSIZE in H2u.
    pose proof LO as LOu. unfold A_STAGE_BAND in LOu.
    refine (conj _ (conj HL (conj H1 (conj H2 (conj H3 _))))).
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch psegsAS); [exact HB| exact MUx|].
      intros i Hi. cbn [outside]. repeat split; try exact I; clear - Hi HL H2u H3 LOu; lia.
    - intros NP. destruct (H4 NP) as (S1 & A1 & R1 & W1).
      refine (conj _ (conj (asan_win_wmonoL mc mc' _ _ A1 WMx) (conj R1 W1))).
      eapply (shz_munch psegsAS _ mc mc' p n); [| | | exact BOUTx | exact S1 | exact MUx];
        clear - A1 NP; destruct A1 as (AM & _); unfold amem_rng, SHB, HIGHMEM_LO in AM; lia.
  Qed.

  

  Lemma A_dsl_stage_specA_ : forall (x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) payload -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
    rw_cells psegsAS m D [CB (Z.to_nat cap) junk] ->
    (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegsAS m p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)
       /\ (0 < n -> shz psegsAS m p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m p n
                   /\ rng RNG p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG p n)) ->
    0 < mv_prog_len v -> (D + cap <= lo \/ sp <= D) ->
    shbase_ok psegsAS m -> shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) -> shz psegsAS m D cap ->
    shz0 psegsAS m (sp + -56) 8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m (mv_prog v) (mv_prog_len v) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m D cap ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> amem_rng D cap -> AddrAS.img_hi <= vA ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG D cap -> rng RNG (shadow_of (sp + -56)) 1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG (mv_prog v) (mv_prog_len v) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG D cap ->
    (forall x, D <= x < D + cap -> rng RNG (Z.shiftr x 3 + SHB) 1) ->
    evtF psegsAS RNG (A_stage_post (fst (stage_resA v payload cap kind hsrc)) (snd (stage_resA v payload cap kind hsrc)))
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_STAGE_W) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros V PB MI ST DC HS PLP DSL SHB0 SZV SZP SZD SZO AWP AWD RT RV RP RD VIM FSTK FIMG FV FVS FP FPS FD FSO WSP WSD FSD.
    unfold A_STAGE_W, A_stageW, A_STAGE_BAND in *.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEPq).
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. pose proof (wf_prog v WF) as Rpg.
    unfold zu64 in Rpc, Rfe, Rpg.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 2304, sp)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (munch_refl [(sp - 64, sp); (vA + 16, vA + 24)] m) as MUp. pose proof (wmono_refl psegsAS m) as WMp.
    unfold VSIZE in SEPV, DSV.
    hideH SEPq. hideH DSP. hideH HS.
    hideH SHB0. hideH SZV. hideH SZP. hideH SZD. hideH SZO. hideH AWP. hideH AWD. hideH RT.
    vat_open V.
    idtac "MAIN-CP0".
     
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    idtac "MAIN-CP1".
     
    pose proof (rw_cells_split_CB psegsAS _ (sp + -64) [] 16 _ _ [8%nat; 8%nat] FR eq_refl) as FR2.
    cbn [mk_CB_cells app] in FR2. clear FR.
    change (?a :: ?b :: ?rest) with ([a] ++ ([b] ++ rest)) in FR2.
    apply (proj1 (rw_cells_app _ _ _ _ _)) in FR2. destruct FR2 as [F0 FR3]. cbn [cells_size csize Nat.add] in FR3.
    replace (sp + -64 + Z.of_nat 8) with (sp + -56) in FR3 by lia.
    apply (proj1 (rw_cells_app _ _ _ _ _)) in FR3. destruct FR3 as [FOb FS]. cbn [cells_size csize Nat.add] in FS.
    replace (sp + -56 + Z.of_nat 8) with (sp + -48) in FS by lia.
    pose proof (rw_cells_CB8_C8A _ _ _ FOb) as FO. clear FOb.
     
    assert (BOUTp : forall x, SHB <= x < HIGHMEM_LO -> outside [(sp + -64, sp); (vA + 16, vA + 24)] x).
    { clear - RV LO LOA ALO. intros x Hx. cbn [outside]. unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    unfold id in SHB0, SZV, SZP, SZD, SZO, AWP, AWD, RT.
    assert (SHB1 : shbase_ok psegsAS m1).
    { destruct SHB0 as [G1 G2]. split.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact G1| exact MUp|].
        intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. unfold A_SHGOT in Hx.
        repeat split; try exact I; clear - Hx LO LOA ALO VIM; lia.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch psegsAS); [exact G2| exact MUp|].
        intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. unfold A_SHVAR in Hx.
        repeat split; try exact I; clear - Hx LO LOA ALO VIM; lia. }
    assert (SZV1 : shz0 psegsAS m1 vA VSIZE)
      by (eapply (shz0_munch psegsAS _ m m1); [| | | exact BOUTp | exact SZV | exact MUp];
          clear - RV; unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in *; lia).
    assert (SZP1 : shz psegsAS m1 (mv_prog v) (mv_prog_len v))
      by (eapply (shz_munch psegsAS _ m m1); [| | | exact BOUTp | exact SZP | exact MUp];
          clear - RP PLP; unfold amem_rng, SHB, HIGHMEM_LO in *; lia).
    assert (SZD1 : shz psegsAS m1 D cap)
      by (eapply (shz_munch psegsAS _ m m1); [| | | exact BOUTp | exact SZD | exact MUp];
          clear - RD HC; unfold amem_rng, SHB, HIGHMEM_LO in *; lia).
    assert (SZO1 : shz0 psegsAS m1 (sp + -56) 8)
      by (eapply (shz0_munch psegsAS _ m m1); [| | | exact BOUTp | exact SZO | exact MUp];
          clear - LO LOA ALO SP47; lia).
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MUp| exact WMp|].
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx. cbn [outside].
      repeat split; try exact I; clear - Hx VIM LO LOA ALO; lia. }
    pose proof (asan_win_wmonoL m m1 _ _ AWP WMp) as AWP1.
    pose proof (asan_win_wmonoL m m1 _ _ AWD WMp) as AWD1.
    assert (SZVu : u8ro psegsAS m1 (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81)).
    { pose proof SZV1 as SZ1. unfold shz0, shadow_of, VSIZE in SZ1. replace 648 with (8 * 81) in SZ1 by reflexivity.
      rewrite nshz_alA in SZ1 by lia. exact SZ1. }
    clear SHB0 SZV SZP SZD SZO RT AWP AWD.
    idtac "MAIN-CP2".
    

    pose proof SHB1 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
     
    unfold VSIZE in VB.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    idtac "MAIN-CP3".
     
    assert (FSV81 : rng RNG (Z.shiftr vA 3 + SHB) 81).
    { pose proof FVS as FV1. unfold shadow_of, VSIZE in FV1. replace 648 with (8 * 81) in FV1 by reflexivity.
      rewrite nshz_alA in FV1 by lia. exact FV1. }
    assert (FSV2 : rng RNG (Z.shiftr vA 3 + SHB + 2) 1) by (eapply rng_sub; [exact FSV81 | lia | lia]).
    assert (FSV4 : rng RNG (Z.shiftr vA 3 + SHB + 4) 1) by (eapply rng_sub; [exact FSV81 | lia | lia]).
     
    assert (FV16 : rng RNG (vA + 16) 8) by (eapply rng_sub; [exact FV | unfold VSIZE; lia | unfold VSIZE; lia]).
    assert (FV32 : rng RNG (vA + 32) 8) by (eapply rng_sub; [exact FV | unfold VSIZE; lia | unfold VSIZE; lia]).
    assert (FV0 : rng RNG vA 8) by (eapply rng_sub; [exact FV | unfold VSIZE; lia | unfold VSIZE; lia]).
    vsh2 vA 16. shz_rd SZVu 2. zstep. zstep. if_false.
    idtac "MAIN-CP3b".
     
    zstep. zstep. zstep. zstep. vsh2 vA 32. shz_rd SZVu 4. zstep. zstep. if_false.
     
    zstep. zstep. zstep.
    idtac "MAIN-CP4".
    unfold stage_resA. cbv zeta.
    unfold id in HS.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    2: {  
      idtac "MAIN-GE".
      brF_t K0. clear K0.
      assert (UV : u8_val v payload = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      assert (UP : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      pose proof (stageA_hs_munch _ m m1 BOUTp MUp WMp HS) as HS1.
      rewrite UV, Zmod_0_l. cbn [Z.eqb Pos.eqb].
      rewrite UP, set_pc_sameA. rewrite UP, set_pc_sameA in HS1.
      assert (V1 : VAT psegsAS m1 vA v) by (vat_close; assumption).
      idtac "MAIN-GE2".
      eapply (stageA_hget_path v m1 junk); try eassumption.
      all: first [ reflexivity | (eapply frame_mergeA; eassumption) ]. }
    idtac "MAIN-LT".
    brF_f K0. clear K0.
    assert (FSV0 : rng RNG (Z.shiftr vA 3 + SHB) 1) by (eapply rng_sub; [exact FSV81 | lia | lia]).
    zstep. zstep.
    idtac "MAIN-LT1".
     
    shz_rd SZVu 0. fix0. zstep. zstep. if_false.
    zstep. zstep. if_false.
    idtac "MAIN-LT2".
     
    unfold id in SEPq. unfold VSIZE in SEPq.
    pose proof (munch_refl [(vA + 16, vA + 24)] m1) as MU2. pose proof (wmono_refl psegsAS m1) as WM2.
    zstep. zstep. zstep.
    idtac "MAIN-LT3".
     
    assert (V2 : VAT psegsAS m0 vA (set_pc v (mv_pc v + 1))) by (vat_close; assumption).
    clear V.
    assert (BOUT2 : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24)] x).
    { clear - RV LO LOA ALO. intros x Hx. cbn [outside]. unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SHB2 : shbase_ok psegsAS m0) by (split; [exact GOT | exact SHV]).
    assert (SZV2 : shz0 psegsAS m0 vA VSIZE)
      by (eapply (shz0_munch psegsAS _ m1 m0); [| | | exact BOUT2 | exact SZV1 | exact MU2];
          clear - RV; unfold VSIZE, amem_rng, SHB, HIGHMEM_LO in *; lia).
    assert (SZP2 : shz psegsAS m0 (mv_prog v) (mv_prog_len v))
      by (eapply (shz_munch psegsAS _ m1 m0); [| | | exact BOUT2 | exact SZP1 | exact MU2];
          clear - RP PLP; unfold amem_rng, SHB, HIGHMEM_LO in *; lia).
    assert (SZD2 : shz psegsAS m0 D cap)
      by (eapply (shz_munch psegsAS _ m1 m0); [| | | exact BOUT2 | exact SZD1 | exact MU2];
          clear - RD HC; unfold amem_rng, SHB, HIGHMEM_LO in *; lia).
    assert (SZO2 : shz0 psegsAS m0 (sp + -56) 8)
      by (eapply (shz0_munch psegsAS _ m1 m0); [| | | exact BOUT2 | exact SZO1 | exact MU2];
          clear - LO LOA ALO SP47; lia).
    assert (RT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m0).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT1| exact MU2| exact WM2|].
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx. cbn [outside].
      repeat split; try exact I; clear - Hx VIM LO LOA ALO; lia. }
    pose proof (asan_win_wmonoL m1 m0 _ _ AWP1 WM2) as AWP2.
    pose proof (asan_win_wmonoL m1 m0 _ _ AWD1 WM2) as AWD2.
    pose proof (stageA_hs_munch _ m m0 BOUTp MUp WMp HS) as HS2.
    clear SHB1 SZV1 SZP1 SZD1 SZO1 RT1 AWP1 AWD1 RD0 RD1 RD2 GOT SHV HS.
     
    assert (FPC : rng RNG (Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) 1).
    { pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M1.
      pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2.
      pose proof FPS as FPS1. unfold shadow_of, nshz in FPS1. eapply rng_sub; [exact FPS1 | lia | lia]. }
    assert (FPB : rng RNG (mv_prog v + mv_pc v) 1) by (eapply rng_sub; [exact FP | lia | lia]).
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bc & NBc & ZBc).
    pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v) bc (wa (mv_prog v + mv_pc v)) PB NBc ltac:(lia) eq_refl) as RBc.
    destruct (shz_rdL m0 (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) SZP2 ltac:(lia))
      as (kp & RDp & OKp).
    idtac "MAIN-LT3b".
    

    zstep. zstep. zstep. zstep.
    destruct OKp as [K0 | (K1 & K2)]; [subst kp; zstep; if_false |].
    2: rewrite (sxb_small kp) by lia.
    2: zstep.
    2: brF_t BR.
    2: zstep.
    2: zstep.
    2: lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_land7; lia); cbv iota end.
    2: clear K1 K2 BR.
    all: clear RDp.
    all: idtac "MAIN-LT4".
     
    all: zstep.
    all: zstep.
    all: zstep.
    all: zstep.
    all: zstep.
    all: zstep.
    all: zstep.
    all: zstep.
    all: idtac "MAIN-LT5".
    all: lazymatch goal with |- context [Z.land ?ee 255] =>
           lazymatch ee with context [bv_unsigned ?bt * 171] => change (Z.land ee 255) with (mod3_exprA (bv_unsigned bt)) end end.
    all: pose proof (bv_unsigned_in_range 8 bc) as BCR; unfold bv_modulus in BCR; change (2 ^ Z.of_N 8) with 256 in BCR.
    all: rewrite (mod3_exprA_eq (bv_unsigned bc)) by lia.
    all: assert (UV : u8_val v payload = bv_unsigned bc)
           by (rewrite <- ZBc; unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    all: assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    all: rewrite UV, UP; rewrite UP in HS2.
    all: pose proof (u8_pre_next vA v payload PRE) as PRE1; rewrite UP in PRE1.
    all: pose proof (Z.mod_pos_bound (bv_unsigned bc) 3 ltac:(lia)) as M3.
    all: idtac "MAIN-LT6".
     
    all: zstep.
    all: zstep.
    all: destruct (Z.eq_dec (bv_unsigned bc mod 3) 1) as [PK1|NK1].
    1, 3: brF_t K0; clear K0; rewrite PK1; cbn [Z.eqb Pos.eqb];
          eapply (stageA_take_path (set_pc v (mv_pc v + 1)) m0 junk); try eassumption;
          first [ reflexivity | (eapply frame_mergeA; eassumption) ].
    all: idtac "MAIN-LT7".
     
    all: brF_f K0; clear K0.
    all: zstep.
    all: destruct (Z.eq_dec (bv_unsigned bc mod 3) 0) as [PK0|NK0].
    1, 3: brF_f K1; clear K1; rewrite PK0; cbn [Z.eqb Pos.eqb];
          eapply (stageA_hget_path (set_pc v (mv_pc v + 1)) m0 junk); try eassumption;
          first [ reflexivity | (eapply frame_mergeA; eassumption) ].
    all: idtac "MAIN-LT8".
    all: brF_t K1; clear K1; replace (bv_unsigned bc mod 3) with 2 by lia; cbn [Z.eqb Pos.eqb];
         eapply (stageA_fill_path (set_pc v (mv_pc v + 1)) m0 junk); try eassumption;
         first [ reflexivity | (eapply frame_mergeA; eassumption) ].
  Qed.
End ProofA.

 
Lemma A_dsl_stage_specA {rc : runConstT} :
  forall (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (F : bvmap 5 word) (fc : bv 32) (RNG : footprint) (sp vA D : Z) (v : vmc) (payload : list BvBase.byte)
         (cap kind lo : Z) (junk hsrc : list BvBase.byte) (m : word -> option BvBase.byte)
         (x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    u8_pre vA v payload -> 0 <= kind < 2^31 -> 1 <= cap <= 65535 -> sp mod 16 = 0 -> sp <= 2 ^ 47 ->
    lo + A_STAGE_BAND <= sp -> ATOP <= lo -> (sp <= vA \/ vA + VSIZE <= sp - A_STAGE_BAND) -> mv_prog v + mv_prog_len v <= lo ->
    0 < D -> D + cap < 2^64 -> (D + cap <= vA \/ vA + VSIZE <= D) -> (D + cap <= sp - A_STAGE_BAND \/ sp <= D) ->
    (D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D) ->
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) payload -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
    rw_cells psegsAS m D [CB (Z.to_nat cap) junk] ->
    (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegsAS m p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)
       /\ (0 < n -> shz psegsAS m p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m p n
                   /\ rng RNG p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG p n)) ->
    0 < mv_prog_len v -> (D + cap <= lo \/ sp <= D) ->
    shbase_ok psegsAS m -> shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) -> shz psegsAS m D cap ->
    shz0 psegsAS m (sp + -56) 8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m (mv_prog v) (mv_prog_len v) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m D cap ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> amem_rng D cap -> AddrAS.img_hi <= vA ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG D cap -> rng RNG (shadow_of (sp + -56)) 1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG (mv_prog v) (mv_prog_len v) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG D cap ->
    (forall x, D <= x < D + cap -> rng RNG (Z.shiftr x 3 + SHB) 1) ->
    evtF psegsAS RNG
      (A_stage_post x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA D v payload cap lo m
         (fst (stage_resA v payload cap kind hsrc)) (snd (stage_resA v payload cap kind hsrc)))
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_STAGE_W) fc None m (seg_rom psegsAS)).
Proof. intros. eapply A_dsl_stage_specA_; eassumption. Qed.
