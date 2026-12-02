(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_rawz_raw_S.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_seru32.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma fnv_fold_nilL : forall h, fnv_fold h [] = h.
Proof. reflexivity. Qed.
Lemma fnv_fold_consL : forall h b l, fnv_fold h (b :: l) = fnv_fold (fnv_step h b) l.
Proof. reflexivity. Qed.
Lemma fnv_fold_app1L : forall h l b, fnv_fold h (l ++ [b]) = fnv_step (fnv_fold h l) b.
Proof. intros h l b. unfold fnv_fold. rewrite fold_left_app. reflexivity. Qed.
Lemma fnv_step_rangeL : forall h b, 0 <= fnv_step h b < 2^64.
Proof. intros h b. rewrite fnv_step_spec. unfold two64. apply Z.mod_pos_bound. lia. Qed.
Lemma fnv_fold_rangeL : forall l h, 0 <= h < 2^64 -> 0 <= fnv_fold h l < 2^64.
Proof. induction l as [|b l IH]; intros h Hh; [rewrite fnv_fold_nilL; exact Hh|]. rewrite fnv_fold_consL. apply IH. apply fnv_step_rangeL. Qed.
Lemma firstn_S_snocL : forall {A} (l : list A) n x, nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof.
  induction l as [|y l IH]; intros [|n] x H; cbn in H; try discriminate.
  - inversion H. reflexivity.
  - cbn [firstn]. rewrite (IH n x H). reflexivity.
Qed.
Lemma fnv64_snocL : forall l b, fnv64 (l ++ [b]) = fnv_step (fnv64 l) b.
Proof. intros l b. unfold fnv64. apply fnv_fold_app1L. Qed.
Lemma fnv64_rangeL : forall l, 0 <= fnv64 l < 2^64.
Proof. intros l. unfold fnv64. apply fnv_fold_rangeL. unfold fnv_basis. lia. Qed.

 
Definition pwin_postL (x1 x2 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x9 x10 x11 x12 x13 x14 x18 : word) (m' : mem),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x608))) fc None m' (seg_rom psegsS)
    /\ munch [(A, A + 20)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
    /\ ((zlength acc + n <= 4194304
         /\ rw_cells psegsS m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ bz))); C8 (Z_to_bv 64 (zlength acc + n)); C4 (Z_to_bv 64 tr)])
        \/ (exists j, 0 <= j < n /\ zlength acc + j = 4194304
            /\ rw_cells psegsS m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat j) bz))); C8 (Z_to_bv 64 (zlength acc + j));
                                    C4 (Z_to_bv 64 1)])).

 
Definition pwin_post (x1 x2 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (s out : list Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x9 x10 x11 x12 x13 x14 x18 : word) (m' : mem),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x608))) fc None m' (seg_rom psegsS)
    /\ munch [(A, A + 20)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ pscellsS m' A (s ++ out).

Lemma pwin_conv : forall (x1 x2 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (s bz : list Z) (m : mem) (ms' : machine_state),
  0 < zlength bz ->
  pwin_postL x1 x2 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A
    (firstn (Z.to_nat 4194304) s) (if zlength s <=? 4194304 then 0 else 1) bz (zlength bz) m ms' ->
  pwin_post x1 x2 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A s bz m ms'.
Proof.
  intros until ms'. intros N0 (y9 & y10 & y11 & y12 & y13 & y14 & y18 & m' & E & MU' & WM' & MI' & CASES).
  exists y9, y10, y11, y12, y13, y14, y18, m'. split; [exact E|].
  split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|].
  unfold pscellsS. eapply (p_cells_convS (Z.to_nat 4194304) m' A s bz (zlength bz));
    [rewrite Z2Nat.id by lia; reflexivity| reflexivity| exact N0| exact CASES].
Qed.

 
 
 
Section PWinI.
  Variables (x1 x2 x3 x4 x5 x6 x7 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (A W n : Z) (acc : list Z) (tr : Z) (bs : list byte) (m : mem) (lo : Z).
  Hypothesis AP : 0 < A.
  Hypothesis AB : A + 24 <= 2^64.
  Hypothesis WP : 0 < W.
  Hypothesis LEN : Z.of_nat (length bs) = n.
  Hypothesis NB : n <= 32768.
  Hypothesis WLO : W + n <= lo.
  Hypothesis ALO : lo <= A.
  Hypothesis ACL : 0 <= zlength acc <= 4194304.

  Let POST := pwin_postL x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27
                x28 x29 x30 x31 F fc A acc tr (map bv_unsigned bs) n m.

   
  Lemma pwin_loopI : forall (k : nat) (i : Z) (mi : mem) (x13 x14 : word),
    Z.to_nat (n - i) = k -> 0 <= i < n -> zlength acc + i <= 4194304 ->
    munch [(A, A + 20)] m mi -> wmono psegsS m mi -> mem_inv psegsS mi -> bytes_at psegsS mi W bs ->
    rw_cells psegsS mi A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                         C8 (Z_to_bv 64 (zlength acc + i)); C4 (Z_to_bv 64 tr)] ->
    evt psegsS POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (n - i)) (Z_to_bv 64 1099511628211)
               (Z_to_bv 64 (zlength acc + 1 + i)) (Z_to_bv 64 (zlength acc + i - 4194304)) x13 x14 x15 x16 x17
               (Z_to_bv 64 (W + i)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x2b4))) fc None mi (seg_rom psegsS)).
  Proof using AP AB WP LEN NB WLO ALO ACL.
    induction k as [|k IH]; intros i mi x13 x14 Hk Hi Hc MU WM MIi PBi SC; [lia|].
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PBi) as PBB.
    pose proof (fnv64_rangeL (acc ++ firstn (Z.to_nat i) bz)) as Rh.
     
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    -  
      br_t K0. clear K0.
      zstep. zstep. zstep.
      apply evt_done. unfold POST, pwin_postL. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|].
      right. exists i. split; [lia|]. split; [exact CAP| exact SC].
    - br_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia). clear K0.
      destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NBb & ZB).
      pose proof (u8ro_read psegsS _ W bs i b (wa (W + i)) PBi NBb ltac:(lia) eq_refl) as RD.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      fold (acc ++ firstn (Z.to_nat i) bz).
      replace (Z_to_bv 64 (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
        with (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
        by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
            rewrite (firstn_S_snocL _ _ (bv_unsigned b)) by (rewrite nth_error_map, NBb; reflexivity);
            rewrite app_assoc, fnv64_snocL; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
       
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      +  
        br_f_by K1 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia).
        clear K1.
        zstep.
        apply evt_done. unfold POST, pwin_postL. do 8 eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|].
        left. split; [lia|].
        rewrite firstn_all2 in SC by (rewrite LBZ; lia).
        replace (zlength acc + n) with (c + 1 + i) by (subst c; lia). exact SC.
      + br_t_by K1 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia).
        clear K1.
        replace (W + i + 1) with (W + (i + 1)) by lia. replace (n - i + -1) with (n - (i + 1)) by lia.
        replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia. replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
        apply (IH (i + 1)); [lia| lia| lia| exact MU| exact WM| exact MIi| exact PBi|].
        replace (c + (i + 1)) with (c + 1 + i) by lia. exact SC.
  Qed.

  Lemma pwin_loopI0 : forall (x13 x14 : word),
    0 < n -> mem_inv psegsS m -> bytes_at psegsS m W bs ->
    rw_cells psegsS m A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 tr)] ->
    evt psegsS POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 n) (Z_to_bv 64 1099511628211) (Z_to_bv 64 (zlength acc + 1))
               (Z_to_bv 64 (zlength acc - 4194304)) x13 x14 x15 x16 x17
               (Z_to_bv 64 W) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x2b4))) fc None m (seg_rom psegsS)).
  Proof using AP AB WP LEN NB WLO ALO ACL.
    intros x13 x14 N0 MI PB SC.
    pose proof (pwin_loopI (Z.to_nat n) 0 m x13 x14) as L.
    rewrite !Z.add_0_r, Z.sub_0_r in L. change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L. rewrite app_nil_r in L.
    apply L; [reflexivity| lia| lia| apply munch_refl| apply wmono_refl| exact MI| exact PB| exact SC].
  Qed.
End PWinI.

 
Lemma pwin_I : forall (A W : Z) (s : list Z) (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> lo <= A -> 0 < W -> W + Z.of_nat (length bs) <= lo -> 0 < Z.of_nat (length bs) <= 32768 ->
  mem_inv psegsS m -> pscellsS m A s -> bytes_at psegsS m W bs ->
  evt psegsS (pwin_post x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31 F fc A s (map bv_unsigned bs) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (Z.of_nat (length bs))) x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 W) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x288))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros A8 A0 AB ALO W0 WLO NR MI SC PB.
  unfold pscellsS in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  first [rewrite (p32_counter0 (zlength acc) ACL)| rewrite (p32_counter (zlength acc) ACL)].
  eapply evt_mono.
  { eapply (pwin_loopI0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc A W (Z.of_nat (length bs)) acc
              (if zlength s <=? 4194304 then 0 else 1) bs m lo); first [ exact MI| exact PB| exact SC| exact ACL| reflexivity| lia ]. }
  intros ms' PO. rewrite EACC in PO. eapply pwin_conv; [unfold zlength; rewrite length_map; lia|].
  replace (zlength (map bv_unsigned bs)) with (Z.of_nat (length bs)) by (unfold zlength; rewrite length_map; reflexivity). exact PO.
Qed.

 
 
 
Section PWinD.
  Variables (x1 x2 x3 x4 x5 x6 x7 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (A W n : Z) (acc : list Z) (tr : Z) (bs : list byte) (m : mem) (lo : Z).
  Hypothesis AP : 0 < A.
  Hypothesis AB : A + 24 <= 2^64.
  Hypothesis WP : 0 < W.
  Hypothesis LEN : Z.of_nat (length bs) = n.
  Hypothesis NB : n <= 32768.
  Hypothesis WLO : W + n <= lo.
  Hypothesis ALO : lo <= A.
  Hypothesis ACL : 0 <= zlength acc <= 4194304.

  Let POST := pwin_postL x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27
                x28 x29 x30 x31 F fc A acc tr (map bv_unsigned bs) n m.

   
  Lemma pwin_loopD : forall (k : nat) (i : Z) (mi : mem) (x13 x14 : word),
    Z.to_nat (n - i) = k -> 0 <= i < n -> zlength acc + i <= 4194304 ->
    munch [(A, A + 20)] m mi -> wmono psegsS m mi -> mem_inv psegsS mi -> bytes_at psegsS mi W bs ->
    rw_cells psegsS mi A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                         C8 (Z_to_bv 64 (zlength acc + i)); C4 (Z_to_bv 64 tr)] ->
    evt psegsS POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (n - i)) (Z_to_bv 64 1099511628211)
               (Z_to_bv 64 (zlength acc + 1 + i)) (Z_to_bv 64 (zlength acc + i - 4194304)) x13 x14 x15 x16 x17
               (Z_to_bv 64 (W + i)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x474))) fc None mi (seg_rom psegsS)).
  Proof using AP AB WP LEN NB WLO ALO ACL.
    induction k as [|k IH]; intros i mi x13 x14 Hk Hi Hc MU WM MIi PBi SC; [lia|].
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PBi) as PBB.
    pose proof (fnv64_rangeL (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - br_t K0. clear K0.
      zstep. zstep. zstep.
      apply evt_done. unfold POST, pwin_postL. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|].
      right. exists i. split; [lia|]. split; [exact CAP| exact SC].
    - br_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia). clear K0.
      destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NBb & ZB).
      pose proof (u8ro_read psegsS _ W bs i b (wa (W + i)) PBi NBb ltac:(lia) eq_refl) as RD.
      zstep. zstep. zstep. zstep. zstep. zstep.
      fold (acc ++ firstn (Z.to_nat i) bz).
      replace (Z_to_bv 64 (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
        with (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
        by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
            rewrite (firstn_S_snocL _ _ (bv_unsigned b)) by (rewrite nth_error_map, NBb; reflexivity);
            rewrite app_assoc, fnv64_snocL; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      + br_f_by K1 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia).
        clear K1.
        zstep.
        apply evt_done. unfold POST, pwin_postL. do 8 eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|].
        left. split; [lia|].
        rewrite firstn_all2 in SC by (rewrite LBZ; lia).
        replace (zlength acc + n) with (c + 1 + i) by (subst c; lia). exact SC.
      + br_t_by K1 ltac:(change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia; Z.div_mod_to_equations; lia).
        clear K1.
        replace (W + i + 1) with (W + (i + 1)) by lia. replace (n - i + -1) with (n - (i + 1)) by lia.
        replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia. replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
        apply (IH (i + 1)); [lia| lia| lia| exact MU| exact WM| exact MIi| exact PBi|].
        replace (c + (i + 1)) with (c + 1 + i) by lia. exact SC.
  Qed.

  Lemma pwin_loopD0 : forall (x13 x14 : word),
    0 < n -> mem_inv psegsS m -> bytes_at psegsS m W bs ->
    rw_cells psegsS m A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 tr)] ->
    evt psegsS POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 n) (Z_to_bv 64 1099511628211) (Z_to_bv 64 (zlength acc + 1))
               (Z_to_bv 64 (zlength acc - 4194304)) x13 x14 x15 x16 x17
               (Z_to_bv 64 W) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x474))) fc None m (seg_rom psegsS)).
  Proof using AP AB WP LEN NB WLO ALO ACL.
    intros x13 x14 N0 MI PB SC.
    pose proof (pwin_loopD (Z.to_nat n) 0 m x13 x14) as L.
    rewrite !Z.add_0_r, Z.sub_0_r in L. change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L. rewrite app_nil_r in L.
    apply L; [reflexivity| lia| lia| apply munch_refl| apply wmono_refl| exact MI| exact PB| exact SC].
  Qed.
End PWinD.

 
Lemma pwin_D : forall (A W : Z) (s : list Z) (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> lo <= A -> 0 < W -> W + Z.of_nat (length bs) <= lo -> 0 < Z.of_nat (length bs) <= 32768 ->
  mem_inv psegsS m -> pscellsS m A s -> bytes_at psegsS m W bs ->
  evt psegsS (pwin_post x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31 F fc A s (map bv_unsigned bs) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (Z.of_nat (length bs))) x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 W) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x448))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros A8 A0 AB ALO W0 WLO NR MI SC PB.
  unfold pscellsS in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  first [rewrite (p32_counter0 (zlength acc) ACL)| rewrite (p32_counter (zlength acc) ACL)].
  eapply evt_mono.
  { eapply (pwin_loopD0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc A W (Z.of_nat (length bs)) acc
              (if zlength s <=? 4194304 then 0 else 1) bs m lo); first [ exact MI| exact PB| exact SC| exact ACL| reflexivity| lia ]. }
  intros ms' PO. rewrite EACC in PO. eapply pwin_conv; [unfold zlength; rewrite length_map; lia|].
  replace (zlength (map bv_unsigned bs)) with (Z.of_nat (length bs)) by (unfold zlength; rewrite length_map; reflexivity). exact PO.
Qed.
