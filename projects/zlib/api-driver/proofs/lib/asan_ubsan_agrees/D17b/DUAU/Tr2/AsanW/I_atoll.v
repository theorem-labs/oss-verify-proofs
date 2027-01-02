(*                      (                     , owner;                    /       ; VSN gap walk from DUA CalleeSnp6aP, 47 AU twins missing; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/I_atoll.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0; word sweep of its d_ words on both ELFs (                    ;                   ): 0 EQUAL, 0 RELOC (same-named symbol + offset), 0 DIFFERENT, 0 BSS, 0 without size. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                        (                 ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/I_atoll.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/I_atoll.v (0 replay lines),
   unchanged: its code address at an offset is __sanitizer::internal_atoll + 0x80; the 11-15 offset holds in r2
   (                     that function "equal", 59/59); the big literals are 64-bit word bounds. One proof change: iatoll_body's
   step-until-loop-head test matches the loop head evaluated by vm_compute (the relabelled sum never matched the stepped pc
   literal, so the 11-15 loop ran past it). Same names. *)
(* reloc14 e55a4839bab46376c7bca730952295f8 *)
(* mmap-port ((d), printf_common on ASan): __sanitizer::internal_atoll ([a1115], a leaf) on a run of decimal digits
   followed by a non-digit, whose value is at most INT_MAX: it returns that value, reads only the digits and the byte
   after them, and writes nothing. printf_common calls it on a width or a precision. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_guarded | solve_load_image ].

(** the value of a run of decimal digit characters, after [acc] *)
Fixpoint dval (acc : Z) (ds : list Z) : Z :=
  match ds with [] => acc | d :: ds' => dval (10 * acc + (d - 48)) ds' end.

Lemma dval_app : forall ds1 ds2 acc, dval acc (ds1 ++ ds2) = dval (dval acc ds1) ds2.
Proof. induction ds1 as [|d ds1 IH]; intros ds2 acc; cbn [dval app]; [reflexivity | apply IH]. Qed.

Lemma dval_mono : forall ds acc, Forall (fun d => 48 <= d <= 57) ds -> 0 <= acc -> acc <= dval acc ds.
Proof.
  induction ds as [|d ds IH]; intros acc HF H0; cbn [dval]; [lia|].
  inversion HF as [|? ? Hd HF']; subst. specialize (IH (10 * acc + (d - 48)) HF' ltac:(lia)). lia.
Qed.

Lemma u8_lit : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
Proof. intros. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. Qed.

Lemma Forall_firstnZ : forall (P : Z -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof. intros P n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. tauto. Qed.
Lemma Forall_skipnZ : forall (P : Z -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof. intros P n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. tauto. Qed.

Lemma firstn_S_nth : forall n (l : list Z), (n < length l)%nat -> firstn (S n) l = firstn n l ++ [nth n l 0].
Proof. induction n as [|n IH]; intros [|x l] H; cbn in *; try lia; [reflexivity|]. rewrite IH by lia. reflexivity. Qed.

Lemma firstn_add_nthZ : forall (i : Z) (l : list Z), 0 <= i -> (Z.to_nat i < length l)%nat ->
  firstn (Z.to_nat (i + 1)) l = firstn (Z.to_nat i) l ++ [nth (Z.to_nat i) l 0].
Proof. intros i l H0 H. replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. apply firstn_S_nth. exact H. Qed.

(** one round of the digit loop, as the step function leaves it: no saturation below INT_MAX *)
Lemma atoll_arith : forall v d, 0 <= v <= 2147483647 -> 48 <= d <= 57 ->
  Z.lor
    (Z.land (0 - Z.b2z (Z.land (47 - Z.land d 18446744073709551615) 18446744073709551615 <?
                        Z.lor (Z.land (Z.b2z (Z.land v 18446744073709551615 <? 1844674407370955162) + -1) 18446744073709551615)
                              (Z.land (Z.land v 18446744073709551615 * 10) 18446744073709551615)))
            18446744073709551615)
    (Z.land (d + Z.lor (Z.land (Z.b2z (Z.land v 18446744073709551615 <? 1844674407370955162) + -1) 18446744073709551615)
                       (Z.land (Z.land v 18446744073709551615 * 10) 18446744073709551615) + -48)
            18446744073709551615)
  = 10 * v + (d - 48).
Proof.
  intros v d Hv Hd. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  rewrite (Z.mod_small v) by lia. rewrite (Z.mod_small d) by lia.
  replace (v <? 1844674407370955162) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  change ((1 + -1) mod 2 ^ 64) with 0. rewrite Z.lor_0_l.
  rewrite (Z.mod_small (v * 10)) by lia.
  replace ((47 - d) mod 2 ^ 64 <? v * 10) with false
    by (symmetry; apply Z.ltb_ge; change (2 ^ 64) with 18446744073709551616; Z.div_mod_to_equations; lia).
  cbn [Z.b2z]. change ((0 - 0) mod 2 ^ 64) with 0. rewrite Z.lor_0_l.
  rewrite Z.mod_small by lia. lia.
Qed.

(** the same round once the step function knows 0 <= v and 48 <= d (its masks of v and d dropped) *)
Lemma atoll_arith2 : forall v d, 0 <= v <= 2147483647 -> 48 <= d <= 57 ->
  Z.lor
    (Z.land (0 - Z.b2z (Z.land (47 - d) 18446744073709551615 <?
                        Z.lor (Z.land (Z.b2z (v <? 1844674407370955162) + -1) 18446744073709551615) (v * 10)))
            18446744073709551615)
    (Z.land (d + Z.lor (Z.land (Z.b2z (v <? 1844674407370955162) + -1) 18446744073709551615) (v * 10) + -48)
            18446744073709551615)
  = 10 * v + (d - 48).
Proof.
  intros v d Hv Hd.
  replace (v <? 1844674407370955162) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  replace (Z.land (1 + -1) 18446744073709551615) with 0 by reflexivity. rewrite Z.lor_0_l.
  replace (Z.land (47 - d) 18446744073709551615 <? v * 10) with false.
  2:{ symmetry. apply Z.ltb_ge. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
  cbn [Z.b2z]. replace (Z.land (0 - 0) 18446744073709551615) with 0 by reflexivity. rewrite Z.lor_0_l.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma nth_zb_app : forall ds c rest k d, nth_error (ds ++ [c]) k = Some d ->
  nth_error (zb ds ++ Z_to_bv 8 c :: rest) k = Some (Z_to_bv 8 d).
Proof.
  intros ds c rest k d H. destruct (Nat.lt_ge_cases k (length ds)) as [L|G].
  - rewrite nth_error_app1 in H by lia. rewrite nth_error_app1 by (rewrite zb_length; lia).
    unfold zb. rewrite nth_error_map, H. reflexivity.
  - rewrite nth_error_app2 in H by lia. rewrite nth_error_app2 by (rewrite zb_length; lia). rewrite zb_length.
    destruct (k - length ds)%nat as [|n]; cbn in H |- *; [congruence|]. destruct n; discriminate.
Qed.

(** a branch whose untaken side contradicts [H] (and the context's bounds) *)
Ltac brk H :=
  let K := fresh "K" in
  if_cases K; zify_cond K;
  try (exfalso; clear - K H; try change 18446744073709551615 with (Z.ones 64) in K; rewrite ?Z.land_ones in K by lia;
       try change (2 ^ 64) with 18446744073709551616 in K; Z.div_mod_to_equations; lia).

Section CANSEC1. Context {rc : runConstT}.

Definition iatoll_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 t3 t4 t5 t6 : word) (v : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3 a4 a5 a6 a7,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 v) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom asegs)
    /\ munch [] m m /\ wmono asegs m m /\ mem_inv asegs m.

Section Atoll.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (ds : list Z) (c : Z) (rest : list byte).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis STR : bytes_at asegs m (bv_unsigned a0) (zb ds ++ Z_to_bv 8 c :: rest).
  Hypothesis NE : ds <> [].
  Hypothesis DG : Forall (fun d => 48 <= d <= 57) ds.
  Hypothesis CR : 0 <= c < 256.
  Hypothesis ND : ~ (48 <= c <= 57).
  Hypothesis VB : dval 0 ds <= 2147483647.
  Hypothesis RR : rng RNG (bv_unsigned a0) (zlength ds + 1).
  Hypothesis RI : rng_aimg RNG.
  Notation A := (bv_unsigned a0).
  Notation POST := (iatoll_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 t3 t4 t5 t6 (dval 0 ds) m).

  Notation CST := 1844674407370955162.

  Lemma iatoll_loop : forall (k : nat) (i : Z) (x17 : word),
    Z.to_nat (zlength ds - i) = k -> 0 <= i < zlength ds ->
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (A + i + 1)) (Z_to_bv 64 (dval 0 (firstn (Z.to_nat i) ds)))
               (Z_to_bv 64 1) (Z_to_bv 64 (nth (Z.to_nat i) ds 0)) (Z_to_bv 64 CST) (Z_to_bv 64 10) (Z_to_bv 64 47) x17
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer14internal_atollEPKc + 0x80)) fc None m (seg_rom asegs)).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app, zb_length in AB. cbn [length] in AB.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    unfold zlength in RR |- *.
    induction k as [|k IH]; intros i x17 Hk Hi; [exfalso; lia|].
    destruct (nth_error (ds ++ [c]) (Z.to_nat (i + 1))) as [d1|] eqn:E1.
    2:{ apply nth_error_None in E1. rewrite length_app in E1. cbn [length] in E1. lia. }
    assert (RD1 : ov_read_bytes asegs m (wa (A + (i + 1))) 1 = Some [Z_to_bv 8 d1]).
    { eapply (u8ro_read asegs m A _ (i + 1)); [exact STR | | lia | reflexivity]. apply nth_zb_app. exact E1. }
    assert (Hd : 48 <= nth (Z.to_nat i) ds 0 <= 57) by (eapply (proj1 (Forall_forall _ _) DG); apply nth_In; lia).
    assert (Hv : 0 <= dval 0 (firstn (Z.to_nat i) ds) <= 2147483647).
    { split; [apply dval_mono; [apply Forall_firstnZ; exact DG | lia] |].
      rewrite <- (firstn_skipn (Z.to_nat i) ds), dval_app in VB.
      pose proof (dval_mono (skipn (Z.to_nat i) ds) (dval 0 (firstn (Z.to_nat i) ds)) ltac:(apply Forall_skipnZ; exact DG)
                    ltac:(apply dval_mono; [apply Forall_firstnZ; exact DG | lia])). lia. }
    assert (Hd1 : 0 <= d1 < 256).
    { destruct (Nat.lt_ge_cases (Z.to_nat (i + 1)) (length ds)) as [L|G].
      - rewrite nth_error_app1 in E1 by lia. pose proof (nth_error_In _ _ E1) as I1.
        pose proof (proj1 (Forall_forall _ _) DG _ I1) as HH. cbv beta in HH. lia.
      - rewrite nth_error_app2 in E1 by lia. destruct (Z.to_nat (i + 1) - length ds)%nat as [|n]; cbn in E1; [|destruct n; discriminate].
        injection E1 as <-. exact CR. }
    do 14 zstep.
    rewrite ?u8_lit by lia.
    match goal with |- context [Z_to_bv 64 (Z.lor ?x ?y)] =>
      replace (Z.lor x y) with (10 * dval 0 (firstn (Z.to_nat i) ds) + (nth (Z.to_nat i) ds 0 - 48))
        by (symmetry; first [apply atoll_arith2 | apply atoll_arith]; assumption) end.
    if_cases K; zify_cond K; rewrite ?u8_lit in K by lia.
    - (* the next byte is a digit: one more round *)

      assert (L1 : (Z.to_nat (i + 1) < length ds)%nat).
      { destruct (Nat.lt_ge_cases (Z.to_nat (i + 1)) (length ds)) as [L|G]; [exact L|]. exfalso.
        rewrite nth_error_app2 in E1 by lia. destruct (Z.to_nat (i + 1) - length ds)%nat as [|n]; cbn in E1; [|destruct n; discriminate].
        injection E1 as <-. clear - K ND CR. change 18446744073709551615 with (Z.ones 64) in K.
        rewrite ?Z.land_ones in K by lia. change (2 ^ 64) with 18446744073709551616 in K. Z.div_mod_to_equations. lia. }
      rewrite nth_error_app1 in E1 by lia. apply (nth_error_nth _ _ 0) in E1.
      rewrite ?unsigned_lit by lia.
      try replace (A + i + 1 + 1) with (A + (i + 1) + 1) by lia. try replace (A + i + 2) with (A + (i + 1) + 1) by lia.
      replace (10 * dval 0 (firstn (Z.to_nat i) ds) + (nth (Z.to_nat i) ds 0 - 48)) with (dval 0 (firstn (Z.to_nat (i + 1)) ds))
        by (rewrite firstn_add_nthZ by lia; rewrite dval_app; cbn [dval]; lia).
      rewrite <- E1. apply IH; lia.
    - (* the byte after the digits: return the value *)
      assert (L1 : Z.to_nat (i + 1) = length ds).
      { destruct (Nat.lt_ge_cases (Z.to_nat (i + 1)) (length ds)) as [L|G]; [|lia]. exfalso.
        rewrite nth_error_app1 in E1 by lia. pose proof (nth_error_In _ _ E1) as I1.
        pose proof (proj1 (Forall_forall _ _) DG _ I1) as H. cbv beta in H. clear - K H. change 18446744073709551615 with (Z.ones 64) in K.
        rewrite ?Z.land_ones in K by lia. change (2 ^ 64) with 18446744073709551616 in K. Z.div_mod_to_equations. lia. }
      replace (10 * dval 0 (firstn (Z.to_nat i) ds) + (nth (Z.to_nat i) ds 0 - 48)) with (dval 0 ds)
        by (rewrite <- (firstn_all ds) at 1; rewrite <- L1, firstn_add_nthZ by lia; rewrite dval_app; cbn [dval]; lia).
      assert (VB' : 0 <= dval 0 ds <= 2147483647) by (split; [apply dval_mono; [exact DG | lia] | exact VB]).
      zstep. if_cases K2; zify_cond K2; [exfalso; clear - K2; lia|].
      zstep. zstep. zstep. if_cases K3; zify_cond K3.
      2:{ exfalso. clear - K3 VB'. change 18446744073709551615 with (Z.ones 64) in K3. rewrite ?Z.land_ones in K3 by lia.
          rewrite ?Z.shiftr_div_pow2 in K3 by lia. Z.div_mod_to_equations. lia. }
      zstep. zstep. unfold iatoll_post. finish.
  Qed.

  Lemma iatoll_body :
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer14internal_atollEPKc) fc None m (seg_rom asegs)).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app, zb_length in AB. cbn [length] in AB.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    unfold zlength in RR.
    assert (L0 : (0 < length ds)%nat) by (destruct ds; [congruence | cbn; lia]).
    set (d0 := nth 0 ds 0).
    assert (Hd0 : 48 <= d0 <= 57) by (eapply (proj1 (Forall_forall _ _) DG); apply nth_In; lia).
    pose proof (u8ro_read asegs m A _ 0 (Z_to_bv 8 d0) _ STR
                  ltac:(apply nth_zb_app; rewrite nth_error_app1 by (cbn; lia); apply nth_error_nth'; lia) ltac:(lia) eq_refl) as RD0.
    rewrite Z.add_0_r in RD0.
    assert (RDa : ov_read_bytes asegs m a0 1 = Some [Z_to_bv 8 d0]).
    { rewrite <- RD0. f_equal. unfold wa. rewrite Z_to_bv_bv_unsigned. reflexivity. }
    (* the blank / sign tests fail on a digit; the digit loop starts with 0 *)
    (* r2: the loop head is a symbol + offset sum; evaluate it once so the stop test below matches the stepped pc literal *)
    let hd := eval vm_compute in (AddrAU.f__ZN11__sanitizer14internal_atollEPKc + 0x80) in
    repeat (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 hd) _ _ _ _) => fail | _ => zstep; cbv beta; rewrite ?u8_lit by lia; try (brk Hd0) end).
    replace (Z_to_bv 64 0) with (Z_to_bv 64 (dval 0 (firstn (Z.to_nat 0) ds))) by reflexivity.
    unfold d0. rewrite ?unsigned_lit by lia.
    try replace (bv_unsigned a0 + 1) with (A + 0 + 1) by lia.
    eapply (iatoll_loop (Z.to_nat (zlength ds - 0)) 0); [reflexivity | unfold zlength; lia].
  Qed.
End Atoll.

(** internal_atoll(a0) on the digits [ds] (value at most INT_MAX) and the non-digit [c] after them *)
Lemma iatoll_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (ds : list Z) (c : Z) (rest : list byte),
  mem_inv asegs m ->
  bytes_at asegs m (bv_unsigned a0) (zb ds ++ Z_to_bv 8 c :: rest) ->
  ds <> [] -> Forall (fun d => 48 <= d <= 57) ds -> 0 <= c < 256 -> ~ (48 <= c <= 57) -> dval 0 ds <= 2147483647 ->
  rng RNG (bv_unsigned a0) (zlength ds + 1) -> rng_aimg RNG ->
  evtF asegs RNG (iatoll_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 t3 t4 t5 t6 (dval 0 ds) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer14internal_atollEPKc) fc None m (seg_rom asegs)).
Proof. intros. eapply iatoll_body; eassumption. Qed.

End CANSEC1.
