(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require tr_hget_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require tr_hget_S_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Fixpoint fscan (k : nat) (i kind p : Z) (hs : list (Z * Z * Z)) : option Z :=
  match k with
  | O => None
  | S k' => let e := nth (Z.to_nat i) hs hzero in
            if (hkd e =? kind) && (hpp e =? p) then Some i else fscan k' (i + 1) kind p hs
  end.

Lemma fscan_range : forall k i kind p hs j, 0 <= i -> fscan k i kind p hs = Some j ->
  i <= j < i + Z.of_nat k /\ hkd (nth (Z.to_nat j) hs hzero) = kind /\ hpp (nth (Z.to_nat j) hs hzero) = p.
Proof.
  induction k as [|k IH]; intros i kind p hs j I0 H; cbn [fscan] in H; [discriminate|].
  destruct ((hkd (nth (Z.to_nat i) hs hzero) =? kind) && (hpp (nth (Z.to_nat i) hs hzero) =? p))%bool eqn:E.
  - injection H as <-. apply andb_prop in E. destruct E as [A1 A2].
    apply Z.eqb_eq in A1. apply Z.eqb_eq in A2. split; [lia| tauto].
  - destruct (IH (i + 1) kind p hs j ltac:(lia) H) as (R & K & Pp). split; [lia| tauto].
Qed.



Lemma choice3_q : forall x, 0 <= x < 256 -> (x * 6148914691236517206) / 2 ^ 64 = x / 3.
Proof.
  intros x X.
  pose proof (Z.div_mod (x * 6148914691236517206) (2 ^ 64) ltac:(lia)) as D1.
  pose proof (Z.mod_pos_bound (x * 6148914691236517206) (2 ^ 64) ltac:(lia)) as M1.
  pose proof (Z.div_mod x 3 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound x 3 ltac:(lia)) as M2.
  set (q := (x * 6148914691236517206) / 2 ^ 64) in *. set (r1 := (x * 6148914691236517206) mod 2 ^ 64) in *.
  set (d := x / 3) in *. set (r := x mod 3) in *.
  lia.
Qed.

Lemma choice3_val : forall x, 0 <= x < 256 ->
  Z.land (x - Z.land (Z.shiftr (x * 6148914691236517206) 64) 18446744073709551615) 18446744073709551615
  - Z.land (Z.shiftl (Z.land (Z.shiftr (x * 6148914691236517206) 64) 18446744073709551615) 1) 18446744073709551615
  = x mod 3.
Proof.
  intros x X.
  change 18446744073709551615 with (Z.ones 64).
  rewrite !Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia. rewrite (choice3_q x X).
  pose proof (Z.div_mod x 3 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound x 3 ltac:(lia)) as M2.
  assert (QR : 0 <= x / 3 <= 85) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  rewrite (Z.mod_small (x / 3) (2 ^ 64)) by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite (Z.mod_small (x - x / 3) (2 ^ 64)) by lia.
  rewrite (Z.mod_small (x / 3 * 2 ^ 1) (2 ^ 64)) by lia.
  lia.
Qed.


Definition P58_LOOP : Z := (addr! (AddrPS.f_dsl_step + 0x214c)).
Definition P58_NOTFOUND : Z := (addr! (AddrPS.f_dsl_step + 0x2168)).
Definition P58_FOUND : Z := (addr! (AddrPS.f_dsl_step + 0x2ca0)).
Definition P58_FORGET : Z := (addr! (AddrPS.f_dsl_step + 0x2140)).
Definition P58_TAIL : Z := (addr! (AddrPS.f_dsl_step + 0x2cb0)).
Definition P58_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x818)).

Definition h58_f (v : vmc) (payload : list byte) : Z :=
  match mscan 16 0 (chb v payload) 5 (mv_h v) with Some s => hpp (nth (Z.to_nat s) (mv_h v) hzero) | None => 0 end.
Definition h58_n (v : vmc) (payload : list byte) : Z :=
  match mscan 16 0 (chb v payload) 5 (mv_h v) with Some s => hnn (nth (Z.to_nat s) (mv_h v) hzero) | None => 0 end.
Definition P58_CHOICE : Z := (addr! (AddrPS.f_dsl_step + 0x82c)).
Definition P58_V0 : Z := (addr! (AddrPS.f_dsl_step + 0x2130)).
Definition P58_V1R : Z := (addr! (AddrPS.f_dsl_step + 0x890)).
Definition P58_V12 : Z := (addr! (AddrPS.f_dsl_step + 0x3194)).
Definition S_DEPI58 : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).


Definition hclear_list (hs : list (Z * Z * Z)) (i : nat) : list (Z * Z * Z) := firstn i hs ++ hzero :: skipn (S i) hs.
Lemma hclear_list_length : forall hs i, (i < length hs)%nat -> length (hclear_list hs i) = length hs.
Proof. intros hs i H. unfold hclear_list. rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn. lia. Qed.

Section Walks.
  Context {rc : runConstT}.

  Lemma tr58_floop : forall (k : nat) (Q : machine_state -> Prop) (VA i f : Z) (hs : list (Z * Z * Z))
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrPS.img_hi <= VA -> VA + 648 <= 2^64 ->
    rw_cells psegsS m (VA + 192) (hcells hs) -> length hs = 16%nat -> Forall h_wf hs ->
    0 <= i -> i + Z.of_nat k = 16 -> (0 < k)%nat -> 0 <= f < 2^64 ->
    (fscan k i 5 f hs = None -> forall (y10 y11 y13 : word),
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 f) y10 y11 (Z_to_bv 64 5) y13 x14 x15 x16 x17 x18 x19 x20
                           x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P58_NOTFOUND) fc None m (seg_rom psegsS))) ->
    (forall (j : Z) (y11 y13 : word), fscan k i 5 f hs = Some j ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 f) (Z_to_bv 64 (VA + 200 + 24 * j)) y11 (Z_to_bv 64 5) y13
                           x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P58_FOUND) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 f) (Z_to_bv 64 (VA + 200 + 24 * i)) (Z_to_bv 64 (Z.of_nat k))
                        (Z_to_bv 64 5) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_LOOP) fc None m (seg_rom psegsS)).
  Proof.
    induction k as [|k IH]; intros until x31; intros VLO VHI RW HL HWF I0 IK KP FR KN KF; [lia|].
    unfold P58_LOOP, P58_NOTFOUND, P58_FOUND in *.
    destruct (nth_error_split hs (Z.to_nat i) (nth (Z.to_nat i) hs hzero) ltac:(apply nth_error_nth'; lia))
      as (pre & post & EHS & LPRE).
    assert (KEEP : rw_cells psegsS m (VA + 192) (hcells hs)) by exact RW.
    rewrite EHS in RW. apply (proj1 (hcells_split3 psegsS m (VA + 192) pre _ post)) in RW. destruct RW as (_ & VE & _).
    rewrite LPRE, Z2Nat.id in VE by lia.
    destruct (nth (Z.to_nat i) hs hzero) as [[kd p] n] eqn:EE. unfold hcell in VE.
    assert (EWF : 0 <= kd < 2^31 /\ 0 <= p < 2^64 /\ 0 <= n < 2^64).
    { pose proof (proj1 (Forall_forall _ _) HWF (kd, p, n) ltac:(rewrite <- EE; apply nth_In; lia)) as W.
      cbn in W. unfold zi31, zu64 in W. exact W. }

    replace (VA + 200 + 24 * i) with (VA + 192 + 24 * i + 8) by lia.
    remember (VA + 192 + 24 * i) as eA eqn:EeA.

    zstep. rewrite (sx32_small kd) by lia.

    zstep. destruct (Z.eq_dec kd 5) as [K5|NK].
    - br_f Br. clear Br. subst kd.

      zstep. zstep. destruct (Z.eq_dec p f) as [PF|NP].
      + br_t Br. clear Br. subst p. subst eA.
        match goal with |- context [Z_to_bv 64 (VA + 192 + 24 * i + ?c)] =>
          replace (VA + 192 + 24 * i + c) with (VA + 200 + 24 * i) by lia end.
        eapply (KF i). cbn [fscan]. rewrite EE. unfold hkd, hpp. cbn [fst snd]. rewrite !Z.eqb_refl. reflexivity.
      + br_f Br. clear Br. clear VE.

        zstep. zstep. zstep.
        destruct k as [|k'].
        * br_f Br. clear Br. eapply KN. cbn [fscan]. rewrite EE. unfold hkd, hpp. cbn [fst snd].
          rewrite Z.eqb_refl, (proj2 (Z.eqb_neq p f) NP). reflexivity.
        * br_t Br. clear Br. subst eA.
          match goal with |- context [Z_to_bv 64 (VA + 192 + 24 * i + ?c)] =>
            replace (VA + 192 + 24 * i + c) with (VA + 200 + 24 * (i + 1)) by lia end.
          match goal with |- context [Z_to_bv 64 (Z.of_nat (S (S k')) + ?c)] =>
            replace (Z.of_nat (S (S k')) + c) with (Z.of_nat (S k')) by lia end.
          eapply (IH Q VA (i + 1) f hs m F fc); try first [exact KEEP| exact HL| exact HWF| lia].
          -- intros NF y10 y11 y13. apply KN. cbn [fscan]. rewrite EE. unfold hkd at 1, hpp at 1. cbn [fst snd].
             rewrite Z.eqb_refl, (proj2 (Z.eqb_neq p f) NP). exact NF.
          -- intros j y11 y13 FD. apply KF. cbn [fscan]. rewrite EE. unfold hkd at 1, hpp at 1. cbn [fst snd].
             rewrite Z.eqb_refl, (proj2 (Z.eqb_neq p f) NP). exact FD.
    - br_t Br. clear Br. clear VE.
      zstep. zstep. zstep.
      destruct k as [|k'].
      + br_f Br. clear Br. eapply KN. cbn [fscan]. rewrite EE. unfold hkd. cbn [fst snd].
        rewrite (proj2 (Z.eqb_neq kd 5) NK). reflexivity.
      + br_t Br. clear Br. subst eA.
        match goal with |- context [Z_to_bv 64 (VA + 192 + 24 * i + ?c)] =>
          replace (VA + 192 + 24 * i + c) with (VA + 200 + 24 * (i + 1)) by lia end.
        match goal with |- context [Z_to_bv 64 (Z.of_nat (S (S k')) + ?c)] =>
          replace (Z.of_nat (S (S k')) + c) with (Z.of_nat (S k')) by lia end.
        eapply (IH Q VA (i + 1) f hs m F fc); try first [exact KEEP| exact HL| exact HWF| lia].
        * intros NF y10 y11 y13. apply KN. cbn [fscan]. rewrite EE. unfold hkd at 1. cbn [fst snd].
          rewrite (proj2 (Z.eqb_neq kd 5) NK). exact NF.
        * intros j y11 y13 FD. apply KF. cbn [fscan]. rewrite EE. unfold hkd at 1. cbn [fst snd].
          rewrite (proj2 (Z.eqb_neq kd 5) NK). exact FD.
  Qed.




  Lemma tr58_forget : forall (Q : machine_state -> Prop) (VA f : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsS m VA v -> vmc_wf v -> mem_inv psegsS m -> AddrPS.img_hi <= VA -> VA + 648 <= 2^64 -> 0 <= f < 2^64 ->
    (fscan 16 0 5 f (mv_h v) = None -> forall (y10 y11 y13 : word),
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 1) y10 y11 (Z_to_bv 64 5) y13 x14 x15 x16 x17
                           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P58_TAIL) fc None m (seg_rom psegsS))) ->
    (forall (j : Z) (m' : word -> option byte) (y11 y13 : word), fscan 16 0 5 f (mv_h v) = Some j ->
       VAT psegsS m' VA (set_h v (hclear_list (mv_h v) (Z.to_nat j))) ->
       munch [(VA + 192 + 24 * j, VA + 192 + 24 * j + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 1) (Z_to_bv 64 (VA + 200 + 24 * j)) y11
                           (Z_to_bv 64 5) y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P58_TAIL) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 f) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_FORGET) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros V WF MI VLO VHI FR KN KF.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    assert (HL16 : length (mv_h v) = 16%nat) by (rewrite HL; reflexivity).
    apply (proj1 (VAT_hsplit psegsS m VA v HL)) in V. destruct V as (VCL & VH & VCH).
    unfold P58_FORGET.

    zstep. zstep. zstep.
    match goal with |- context [Z_to_bv 64 (VA + ?c)] =>
      replace (VA + c) with (VA + 200 + 24 * 0) by lia end.
    eapply (tr58_floop 16 Q VA 0 f (mv_h v) m F fc); try first [exact VH| exact HL| exact HWF| lia].
    -
      intros NF y10 y11 y13. unfold P58_NOTFOUND. zstep. zstep. unfold P58_TAIL in KN. exact (KN NF y10 y11 y13).
    -
      intros j y11 y13 FD. unfold P58_FOUND.
      pose proof (fscan_range 16 0 5 f (mv_h v) j ltac:(lia) FD) as (JR & JK & JP). cbn [Z.of_nat] in JR.
      pose proof (munch_refl [(VA + 192 + 24 * j, VA + 192 + 24 * j + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
      destruct (nth_error_split (mv_h v) (Z.to_nat j) (nth (Z.to_nat j) (mv_h v) hzero) ltac:(apply nth_error_nth'; lia))
        as (pre & post & EHS & LPRE).
      rewrite EHS in VH. apply (proj1 (hcells_split3 psegsS m (VA + 192) pre _ post)) in VH. destruct VH as (VH1 & VE & VH2).
      rewrite LPRE, Z2Nat.id in VE, VH2 by lia.
      destruct (nth (Z.to_nat j) (mv_h v) hzero) as [[kd p] n] eqn:EE. unfold hcell in VE.
      remember (VA + 24 * j) as hB eqn:EhB.
      replace (VA + 192 + 24 * j) with (hB + 192) in VE, MU by lia.
      replace (VA + 192 + 24 * j + 24) with (hB + 192 + 24) in MU, VH2 by lia.
      replace (VA + 200 + 24 * j) with (hB + 200) by lia.

      pose proof (conj VCL (conj VH1 (conj VH2 VCH))) as KEEP. clear VCL VH1 VH2 VCH.
      zstep. zstep. zstep.
      destruct KEEP as (VCL & VH1 & VH2 & VCH).
      assert (HC : hclear_list (mv_h v) (Z.to_nat j) = pre ++ hzero :: post).
      { unfold hclear_list. rewrite EHS. rewrite firstn_app, LPRE, firstn_all2, Nat.sub_diag by lia. cbn [firstn].
        rewrite app_nil_r. rewrite skipn_app, LPRE. replace (S (Z.to_nat j) - Z.to_nat j)%nat with 1%nat by lia.
        rewrite (skipn_all2 pre) by lia. reflexivity. }
      assert (HCL : length (hclear_list (mv_h v) (Z.to_nat j)) = NHANDLES).
      { rewrite hclear_list_length; [exact HL|]. rewrite HL. unfold NHANDLES. lia. }
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V' : VAT psegsS mx VA (set_h v (hclear_list (mv_h v) (Z.to_nat j)))) end.
      { apply (proj2 (VAT_hsplit psegsS _ VA (set_h v (hclear_list (mv_h v) (Z.to_nat j))) HCL)).
        cbn [mv_h set_h]. rewrite HC.
        split; [| split].
        - eapply rw_cells_transport; [exact VCL| exact MU| exact WM| cbn; lia].
        - apply (proj2 (hcells_split3 psegsS _ (VA + 192) pre hzero post)). rewrite LPRE, Z2Nat.id by lia.
          split; [| split].
          + eapply rw_cells_transport; [exact VH1| exact MU| exact WM|
              cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia].
          + unfold hcell, hzero. replace (VA + 192 + 24 * j) with (hB + 192) by lia. exact VE.
          + eapply rw_cells_transport; [exact VH2| exact MU| exact WM| cbn; lia].
        - eapply rw_cells_transport; [exact VCH| exact MU| exact WM| cbn; lia]. }
      clear VCL VH1 VE VH2 VCH.
      replace (hB + 192) with (VA + 192 + 24 * j) in MU by lia.
      replace (hB + 192 + 24) with (VA + 192 + 24 * j + 24) in MU by lia.

      zstep.
      replace (hB + 200) with (VA + 200 + 24 * j) by lia.
      unfold P58_TAIL in KF. eapply (KF j); [exact FD| exact V'| exact MU| exact WM| exact MI].
  Qed.





  Lemma tr58_choice : forall (Q : machine_state -> Prop) (VA SPD f hn : Z) (v : vmc) (payload : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsS m VA v -> vmc_wf v -> mem_inv psegsS m -> AddrPS.img_hi <= VA -> VA + 648 <= 2^64 ->
    u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= VA ->
    mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
    rw_cells psegsS m (SPD + 112) [C8 (Z_to_bv 64 hn)] -> AddrPS.img_hi <= SPD -> SPD + 120 <= VA ->
    0 <= hn < 2^64 -> 0 <= f < 2^64 ->
    (forall (m1 : word -> option byte) (y10 y11 y12 : word), f = 0 ->
       VAT psegsS m1 VA (set_pc v (chpc v)) -> munch [(VA + 16, VA + 24)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
       rw_cells psegsS m1 (SPD + 112) [C8 (Z_to_bv 64 hn)] ->
       evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SPD) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 2) y10 y11 y12 x13 x14 x15 x16
                           x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DEPI58) fc None m1 (seg_rom psegsS))) ->
    (forall (m1 : word -> option byte) (y10 y11 y12 : word), f <> 0 -> chb v payload mod 3 = 0 ->
       VAT psegsS m1 VA (set_pc v (chpc v)) -> munch [(VA + 16, VA + 24)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
       rw_cells psegsS m1 (SPD + 112) [C8 (Z_to_bv 64 hn)] ->
       evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SPD) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 f) y10 y11 y12 x13 x14 x15 x16
                           x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P58_V0) fc None m1 (seg_rom psegsS))) ->
    (forall (m1 : word -> option byte) (y11 y12 : word), f <> 0 -> chb v payload mod 3 = 1 -> hn = 1 ->
       VAT psegsS m1 VA (set_pc v (chpc v)) -> munch [(VA + 16, VA + 24)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
       rw_cells psegsS m1 (SPD + 112) [C8 (Z_to_bv 64 hn)] ->
       evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SPD) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 f) (Z_to_bv 64 1) y11 y12 x13
                           x14 x15 x16 x17 x18 x19 (Z_to_bv 64 hn) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P58_V1R) fc None m1 (seg_rom psegsS))) ->
    (forall (m1 : word -> option byte) (y12 : word), f <> 0 -> chb v payload mod 3 <> 0 ->
       ~ (chb v payload mod 3 = 1 /\ hn = 1) ->
       VAT psegsS m1 VA (set_pc v (chpc v)) -> munch [(VA + 16, VA + 24)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
       rw_cells psegsS m1 (SPD + 112) [C8 (Z_to_bv 64 hn)] ->
       evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SPD) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 f)
                           (Z_to_bv 64 (chb v payload mod 3)) (Z_to_bv 64 1) y12 x13 x14 x15 x16 x17 x18 x19
                           (Z_to_bv 64 hn) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P58_V12) fc None m1 (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SPD) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_CHOICE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros V WF MI VLO VHI PB PL PV PCFE FEPL HN SLO SV HNR FR KNULL K0 K1 K3.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5.
    unfold zu64 in R1, R2, R5.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (munch_refl [(VA + 16, VA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    unfold P58_CHOICE, P58_V0, P58_V1R, P58_V12, S_DEPI58 in *.
    vat_open V.

    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - br_t Br. clear Br.

      assert (KEEP : True /\ rw_cells psegsS m (SPD + 112) [C8 (Z_to_bv 64 hn)]) by (split; [exact I| exact HN]). clear HN.
      zstep. zstep. zstep.
      destruct KEEP as [_ HN0].
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
        assert (HN1 : rw_cells psegsS m1 (SPD + 112) [C8 (Z_to_bv 64 hn)])
          by (eapply rw_cells_transport; [exact HN0| exact MU| exact WM| cbn; lia]) end.
      clear HN0.
      assert (CHB : chb v payload = zbyte_at payload (mv_pc v)) by (unfold chb; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      assert (CHP : chpc v = mv_pc v + 1) by (unfold chpc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).

      zstep. destruct (Z.eq_dec f 0) as [F0|NF].
      + br_t Br. clear Br. subst f.

        zstep. zstep.
        eapply KNULL; [reflexivity| | exact MU| exact WM| exact MI| exact HN1].
        rewrite CHP. unfold set_pc. vat_close. exact V.
      + br_f Br. clear Br.

        zstep. zstep.
        destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
        pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
        zstep. cbn beta.
        pose proof (bv_unsigned_in_range 8 bb) as BBR. unfold bv_modulus in BBR. cbn in BBR.

        zstep. zstep. zstep. zstep. zstep.
        rewrite (choice3_val (bv_unsigned bb)) by lia. rewrite <- ZB, <- CHB.
        pose proof (Z.mod_pos_bound (chb v payload) 3 ltac:(lia)) as VR.

        zstep. destruct (Z.eq_dec (chb v payload mod 3) 0) as [V0|NV0].
        * br_f Br. clear Br.  zstep.
          eapply K0; [exact NF| exact V0| | exact MU| exact WM| exact MI| exact HN1].
          rewrite CHP. unfold set_pc. vat_close. exact V.
        * br_t Br. clear Br.

          zstep. zstep. zstep.
          destruct (Z.eq_dec (chb v payload mod 3) 1) as [V1|NV1].
          -- br_t Br. clear Br.

             zstep. destruct (Z.eq_dec hn 1) as [H1|NH1].
             ++ br_t Br. clear Br. rewrite V1.
                eapply K1; [exact NF| exact V1| exact H1| | exact MU| exact WM| exact MI| exact HN1].
                rewrite CHP. unfold set_pc. vat_close. exact V.
             ++ br_f Br. clear Br.  zstep.
                eapply K3; [exact NF| exact NV0| intros [_ H]; exact (NH1 H)| | exact MU| exact WM| exact MI| exact HN1].
                rewrite CHP. unfold set_pc. vat_close. exact V.
          -- br_f Br. clear Br.  zstep.
             eapply K3; [exact NF| exact NV0| intros [H _]; exact (NV1 H)| | exact MU| exact WM| exact MI| exact HN1].
             rewrite CHP. unfold set_pc. vat_close. exact V.
    - br_f Br. clear Br.
      assert (CHB : chb v payload = 0) by (unfold chb; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      assert (CHP : chpc v = mv_pc v) by (unfold chpc; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      assert (VS : set_pc v (chpc v) = v) by (rewrite CHP; destruct v; reflexivity).

      zstep. zstep. destruct (Z.eq_dec f 0) as [F0|NF].
      + br_f Br. clear Br. subst f.

        zstep. zstep. zstep.
        eapply KNULL; [reflexivity| | exact MU| exact WM| exact MI| exact HN].
        rewrite VS. vat_close. exact V.
      + br_t Br. clear Br.
        eapply K0; [exact NF| rewrite CHB; reflexivity| | exact MU| exact WM| exact MI| exact HN].
        rewrite VS. vat_close. exact V.
  Qed.




  Lemma tr58_hget : forall (Q : machine_state -> Prop) (VA SPD : Z) (v : vmc) (payload : list byte) (sold : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsS m VA v -> vmc_wf v -> mem_inv psegsS m -> AddrPS.img_hi <= VA -> VA + 648 <= 2^64 ->
    u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPD + 112 ->
    mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
    rw_cells psegsS m (SPD + 112) [C8 sold] -> AddrPS.img_hi <= SPD -> SPD + 120 <= VA ->
    (forall (m1 : word -> option byte) (y13 y14 y15 y16 : word),
       VAT psegsS m1 VA (set_pc v (chpc v)) -> rw_cells psegsS m1 (SPD + 112) [C8 (Z_to_bv 64 (h58_n v payload))] ->
       u8ro psegsS m1 (mv_prog v) payload ->
       munch [(VA + 16, VA + 24); (SPD + 112, SPD + 120)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
       evt psegsS Q (MS (mkR (Z_to_bv 64 P58_CHOICE) (Z_to_bv 64 SPD) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9
                           (Z_to_bv 64 (h58_f v payload)) (Z_to_bv 64 5) (Z_to_bv 64 (SPD + 112)) y13 y14 y15 y16 x17 x18
                           x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P58_CHOICE) fc None m1 (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SPD) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                        x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_HGET) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros V WF MI VLO VHI PB PL PV PCFE FEPL HN SLO SV K.
    pose proof (wf_prog v WF) as R5. pose proof (wf_prog_len v WF) as R6. unfold zu64 in R5, R6.
    pose proof (munch_refl [(SPD + 112, SPD + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (KEEP : True /\ VAT psegsS m VA v /\ u8ro psegsS m (mv_prog v) payload) by tauto. clear V PB.
    unfold P58_HGET.

    zstep.
    destruct KEEP as (_ & V0 & PB0).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (V1 : VAT psegsS m1 VA v)
        by (unfold VAT in *; eapply rw_cells_transport;
              [exact V0| exact MU| exact WM| rewrite vcells_size; unfold VSIZE; cbn [disjoint_from]; lia]);
      assert (PB1 : u8ro psegsS m1 (mv_prog v) payload)
        by (eapply u8ro_transport; [exact PB0| exact MU| cbn [disjoint_from]; lia]) end.
    clear V0 PB0.

    zstep. zstep. zstep. zstep.
    pose proof tr_hget_S_proof.tr_hget_S_proof as HGET. unfold tr_hget_S.tr_hget_S_stmt in HGET.
    eapply (HGET Q VA (SPD + 112) 5 v payload); [exact V1| exact WF| exact MI| exact VLO| exact VHI| exact PB1| exact PL| exact PV|
      exact PCFE| exact FEPL| eassumption| lia| lia| lia| | ].
    - cbv zeta. intros m' y13 y14 y15 y16 MS0 V' C' MU' WM' MI'.
      replace (SPD + 112 + 8) with (SPD + 120) in MU' by lia.
      assert (EF : h58_f v payload = 0) by (unfold h58_f; rewrite MS0; reflexivity).
      assert (EN : h58_n v payload = 0) by (unfold h58_n; rewrite MS0; reflexivity).
      rewrite EF, EN in K. unfold P58_CHOICE in K.
      lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
        replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity) end.
      eapply K; [exact V'| | | | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
      + exact C'.
      + eapply u8ro_transport; [exact PB1| exact MU'| cbn [disjoint_from]; lia].
      + eapply munch_trans; [| exact MU'].
        apply (munch_weaken [(SPD + 112, SPD + 120)]); [unfold sub_fp; cbn [outside]; intros; tauto| exact MU].
    - cbv zeta. intros slot m' y13 y14 y15 y16 MS0 V' C' MU' WM' MI'.
      replace (SPD + 112 + 8) with (SPD + 120) in MU' by lia.
      assert (EF : h58_f v payload = hpp (nth (Z.to_nat slot) (mv_h v) hzero)) by (unfold h58_f; rewrite MS0; reflexivity).
      assert (EN : h58_n v payload = hnn (nth (Z.to_nat slot) (mv_h v) hzero)) by (unfold h58_n; rewrite MS0; reflexivity).
      rewrite EF, EN in K. unfold P58_CHOICE in K.
      lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
        replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity) end.
      eapply K; [exact V'| exact C'| | | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
      + eapply u8ro_transport; [exact PB1| exact MU'| cbn [disjoint_from]; lia].
      + eapply munch_trans; [| exact MU'].
        apply (munch_weaken [(SPD + 112, SPD + 120)]); [unfold sub_fp; cbn [outside]; intros; tauto| exact MU].
  Qed.


  Lemma tr58_v0call : forall (Q : machine_state -> Prop) (f : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (Z_to_bv 64 (P58_V0 + 8)) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 f) (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16
                        x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_gzclose) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 f) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_V0) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold P58_V0 in *. zstep. zstep. exact K. Qed.


  Lemma tr58_v0ret : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 r) (Z_to_bv 64 0)
                        x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_FORGET) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 (P58_V0 + 8)) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold P58_V0, P58_FORGET in *. zstep. zstep. exact K. Qed.


  Lemma tr58_tail_nfds : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (Z_to_bv 64 (P58_TAIL + 4)) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                        x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_tramp_sysm_nfds) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_TAIL) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold P58_TAIL in *. zstep. exact K. Qed.



  Lemma tr58_tail_note : forall (Q : machine_state -> Prop) (VA n vv r cl : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (Z_to_bv 64 (P58_TAIL + 36)) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 cl) (Z_to_bv 64 VA)
                        (Z_to_bv 64 AddrPS.a_dsl_step_73) (Z_to_bv 64 vv) (Z_to_bv 64 r) (Z_to_bv 64 cl) (Z_to_bv 64 n) x16
                        x17 (Z_to_bv 64 r) (Z_to_bv 64 vv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 cl) (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 r) (Z_to_bv 64 vv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 (P58_TAIL + 4)) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold P58_TAIL in *. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K. Qed.


  Lemma tr58_tail_exit : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^63 <= r < 2^63 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 r) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DEPI58) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 r) x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 (P58_TAIL + 36)) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR K. unfold P58_TAIL, S_DEPI58 in *. zstep. zstep.
    assert (SN : Z.b2z (0 <? Z.land r 18446744073709551615) = (if r =? 0 then 0 else 1)).
    { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|].
      assert (P : 0 < r mod 2^64).
      { destruct (Z.lt_ge_cases r 0) as [Hn|Hp].
        - rewrite <- (Z.mod_unique r (2^64) (-1) (r + 2^64)) by lia. lia.
        - rewrite Z.mod_small by lia. lia. }
      rewrite (proj2 (Z.ltb_lt _ _) P). reflexivity. }
    rewrite SN. exact K.
  Qed.


  Lemma tr58_v1call : forall (Q : machine_state -> Prop) (f : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (Z_to_bv 64 (P58_V1R + 8)) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 f) (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16
                        x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_gzclose_r) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 f) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_V1R) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold P58_V1R in *. zstep. zstep. exact K. Qed.


  Lemma tr58_v1ret : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 r) (Z_to_bv 64 1)
                        x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_FORGET) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 (P58_V1R + 8)) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold P58_V1R, P58_FORGET in *. zstep. zstep. zstep. exact K. Qed.



  Definition P58_V12R_RET : Z := (addr! (AddrPS.f_dsl_step + 0x31a0)).
  Definition P58_V2W_RET : Z := (addr! (AddrPS.f_dsl_step + 0x35f8)).
  Lemma tr58_v12 : forall (Q : machine_state -> Prop) (vv f : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= vv < 2^64 ->
    (vv = 1 -> evt psegsS Q (MS (mkR (Z_to_bv 64 P58_V12R_RET) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 f) (Z_to_bv 64 f) (Z_to_bv 64 1)
                                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrPS.f_gzclose_r) fc None m (seg_rom psegsS))) ->
    (vv <> 1 -> evt psegsS Q (MS (mkR (Z_to_bv 64 P58_V2W_RET) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 f) (Z_to_bv 64 f) (Z_to_bv 64 1)
                                    x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                               F (Z_to_bv 64 AddrPS.f_gzclose_w) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 f) (Z_to_bv 64 vv) (Z_to_bv 64 1) x12 x13 x14 x15 x16 x17 x18 x19
                        x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_V12) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros VR K1 K2. unfold P58_V12, P58_V12R_RET, P58_V2W_RET in *. zstep.
    destruct (Z.eq_dec vv 1) as [->|NE].
    - br_f Br. clear Br. zstep. zstep. exact (K1 eq_refl).
    - br_t Br. clear Br. zstep. zstep. exact (K2 NE).
  Qed.


  Lemma tr58_v12r_ret : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 r)
                        (Z_to_bv 64 1) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_TAIL) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_V12R_RET) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold P58_V12R_RET, P58_TAIL in *. zstep. zstep. zstep. zstep. exact K. Qed.



  Lemma tr58_v2_ret : forall (Q : machine_state -> Prop) (r hn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= hn < 2^64 ->
    (hn = 2 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 r)
                                   (Z_to_bv 64 2) (Z_to_bv 64 hn) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              F (Z_to_bv 64 P58_FORGET) fc None m (seg_rom psegsS))) ->
    (hn <> 2 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                                    (Z_to_bv 64 r) (Z_to_bv 64 2) (Z_to_bv 64 hn) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                               F (Z_to_bv 64 P58_TAIL) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 hn) x21 x22
                        x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P58_V2W_RET) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros HR K1 K2. unfold P58_V2W_RET, P58_FORGET, P58_TAIL in *. zstep. zstep. zstep.
    destruct (Z.eq_dec hn 2) as [->|NE].
    - br_f Br. clear Br. zstep. exact (K1 eq_refl).
    - br_t Br. clear Br. zstep. zstep. exact (K2 NE).
  Qed.
End Walks.
