(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_mut_lib P_tr_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A27_W1 S_A27_W2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S27_FILL : Z := (addr! (AddrPS.f_dsl_step + 0x3538)).      
Definition S27_NTAIL : Z := (addr! (AddrPS.f_dsl_step + 0x3570)).     
Definition S27_RA_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x35b8)).   
Definition S_FMT_MUTATE : Z := AddrPS.a_dsl_step_98.                   

 
 
 
Lemma land_ones64L : forall x, Z.land x 18446744073709551615 = x mod 18446744073709551616.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Lemma xs_eq2 : forall x,
  Z.lxor (Z.shiftr (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25 mod 18446744073709551616) (Z.lxor (Z.shiftr x 12) x)) 27)
         (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25 mod 18446744073709551616) (Z.lxor (Z.shiftr x 12) x))
  = DslState.xorshift_next x.
Proof. intros x. rewrite <- xs_eq. rewrite !land_ones64L. reflexivity. Qed.

Lemma mbyte_mod : forall x, Z.shiftr ((x * 1332534557) mod 18446744073709551616) 24 = mbyte x.
Proof. intros x. unfold mbyte. rewrite land_ones64L. reflexivity. Qed.

Lemma a6_magic_ne2 : forall mode l, 0 <= mode < 256 -> mode <> 2 -> 0 <= l < 2^64 ->
  Z.land ((Z.b2z (0 <? (mode + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) l = 0.
Proof. intros mode l HM NE HL. rewrite <- !land_ones64L. apply a6_magic_ne; assumption. Qed.
Lemma a6_magic_eq2 : forall l, 0 <= l < 2^64 ->
  Z.land ((Z.b2z (0 <? (2 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) l = l.
Proof. intros l HL. rewrite <- !land_ones64L. apply a6_magic_eq; assumption. Qed.

Lemma lxor_byte' : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 256.
Proof.
  intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NE]; [lia|].
  assert (Hl : Z.log2 (Z.lxor a b) <= Z.max (Z.log2 a) (Z.log2 b)) by (apply Z.log2_lxor; lia).
  assert (Z.log2 a < 8) by (destruct (Z.eq_dec a 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  assert (Z.log2 b < 8) by (destruct (Z.eq_dec b 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  change 256 with (2^8). apply Z.log2_lt_pow2; [pose proof (Z.lxor_nonneg a b); lia| lia].
Qed.

 
 
 
Lemma s27_fill_loop : forall (k : nat) (Q : machine_state -> Prop) (vA P D j n : Z) (bs : list byte) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (P + Z.of_nat (length bs) <= AddrPS.img_lo \/ AddrPS.img_hi <= P) -> vA + 648 <= 2^64 -> VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m ->
  rw_cells psegsS m P [CB (length bs) bs] -> 0 < P -> P + zlength bs <= vA -> P <= D -> D + n <= P + zlength bs ->
  0 <= j < n -> Z.of_nat k = n - j ->
  (forall (m' : word -> option byte) (y13 y14 : word),
     let '(bs', x') := fillw k (D - P + j) (mv_rng v) bs in
     VAT psegsS m' vA (set_rng v x') -> rw_cells psegsS m' P [CB (length bs) bs'] ->
     munch [(P, P + zlength bs); (vA + 168, vA + 176)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 n) (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 1332534557)
                          y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S27_NTAIL) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 n) (Z_to_bv 64 j) (Z_to_bv 64 D) (Z_to_bv 64 1332534557)
                        x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S27_FILL) fc None m (seg_rom psegsS)).
Proof.
  induction k as [|k IH]; intros until x31; intros SP0 VB V WF MI BS P0 PV PD DN JR KE K; [lia|].
  pose proof (wf_rng v WF) as RR. unfold zu64 in RR. unfold S27_FILL, S27_NTAIL in *.
  pose proof (munch_refl [(P, P + zlength bs); (vA + 168, vA + 176)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold zlength in *.
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [rewrite xs_eq| rewrite xs_eq2].
  pose proof (xorshift_next_range (mv_rng v) RR) as XR. set (x' := DslState.xorshift_next (mv_rng v)) in *.
   
  zstep. zstep. zstep. zstep. zstep.
  first [change (Z.shiftr (Z.land (x' * 1332534557) 18446744073709551615) 24) with (mbyte x')| rewrite mbyte_mod].
  assert (MBR : 0 <= mbyte x' < 2^64).
  { unfold mbyte. rewrite land_ones64'. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.mod_pos_bound (x' * 1332534557) (2^64) ltac:(lia)).
    split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
   
  pose proof (u8arr_of_rw_cells _ _ _ _ _ BS) as DA.
  pose proof (u8arr_store_ok psegsS _ _ _ (D - P + j) (wa (D + j)) DA ltac:(lia) ltac:(f_equal; lia)) as SOK.
  zstep. rewrite le1_lit by lia. replace (D + j) with (P + (D - P + j)) by lia.
  pose proof (u8arr_write psegsS _ _ _ (D - P + j) (Z_to_bv 8 (mbyte x')) DA ltac:(lia)) as DA2. clear DA BS. store_done.
  pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as BS. rewrite upd_length in BS. clear DA2.
   
  zstep. destruct (Z.eq_dec (j + 1) n) as [EJ|NJ].
  - br_f Br. clear Br. assert (k = 0%nat) by lia. subst k. cbn [fillw] in K. rewrite EJ.
    eapply K; [unfold set_rng; vat_close; exact V| exact BS| exact MU| exact WM| exact MI].
  - br_t Br. clear Br.
    pose proof (upd_length bs (Z.to_nat (D - P + j)) (Z_to_bv 8 (mbyte x'))) as UL.
    eapply (IH Q vA P D (j + 1) n (upd bs (Z.to_nat (D - P + j)) (Z_to_bv 8 (mbyte x'))) (set_rng v x')); try first [exact MI| lia].
    + unfold set_rng. vat_close. exact V.
    + destruct WF; split; cbn; try assumption; unfold zu64; lia.
    + rewrite upd_length. exact BS.
    + intros m' y13 y14. rewrite upd_length. cbn [fillw] in K. fold x' in K. specialize (K m' y13 y14). cbn [mv_rng set_rng].
      replace (D - P + (j + 1)) with (D - P + j + 1) by lia.
      destruct (fillw k (D - P + j + 1) x' (upd bs (Z.to_nat (D - P + j)) (Z_to_bv 8 (mbyte x')))) as [bs' x''] eqn:EF.
      intros V' BS' MU' WM' MI'. eapply K; [| exact BS'| | | exact MI'].
      * unfold set_rng in V' |- *. vmcbn_in V'. exact V'.
      * eapply munch_trans; [exact MU| exact MU'].
      * eapply wmono_trans; [exact WM| exact WM'].
Qed.

 
 
 
Lemma s27_w6 : forall (Q : machine_state -> Prop) (sp vA fv kind p sn mode mask off newn len q : Z) (v : vmc) (cp : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 120 <= vA -> vA + 648 <= 2^64 -> VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m ->
  rw_cells psegsS m (sp + 112) [C8 (Z_to_bv 64 sn)] ->
  rw_cells psegsS m q [CB (length cp) cp] -> Z.of_nat (length cp) = newn -> 0 < q -> (q + newn <= AddrPS.img_lo \/ AddrPS.img_hi <= q) -> q + newn <= sp ->
  0 <= fv < 2 -> 0 <= kind < 256 -> 0 <= p < 2^64 -> 0 < sn <= 65536 -> 0 <= mode < 3 -> 1 <= mask < 256 -> 0 <= off < sn ->
  0 <= newn <= 65536 -> 1 <= len <= sn -> (mode <> 1 -> newn = sn) ->
  (forall (m' : word -> option byte),
     let '(cp', x', lenr) := m5_out mode off mask len sn (mv_rng v) cp in
     VAT psegsS m' vA (set_rng v x') -> rw_cells psegsS m' q [CB (length cp) cp'] -> rw_cells psegsS m' (sp + 112) [C8 (Z_to_bv 64 sn)] ->
     munch [(q, q + newn); (vA + 168, vA + 176)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 lenr)
                          (Z_to_bv 64 vA) (Z_to_bv 64 S_FMT_MUTATE) (Z_to_bv 64 (str_of_kf fv)) (Z_to_bv 64 mode) (Z_to_bv 64 sn)
                          (Z_to_bv 64 off) (Z_to_bv 64 (if mode =? 2 then lenr else 0)) (Z_to_bv 64 mask)
                          (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 newn) (Z_to_bv 64 mask) (Z_to_bv 64 off)
                          (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 (len - 1)) (Z_to_bv 64 sn) x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 len) (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 newn) (Z_to_bv 64 mask) (Z_to_bv 64 off)
                        (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 (len - 1)) (Z_to_bv 64 sn) x28 x29 x30 x31)
                   F (Z_to_bv 64 S27_RA_MEMCPY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SVA VB V WF MI SN CP CL Q0 QI QS FVR KIR PR SNR MR MKR OFR NR LR NSN K.
  unfold S27_RA_MEMCPY, S27_RA_NOTE in *.
  pose proof (wf_rng v WF) as RR. unfold zu64 in RR.
  pose proof (munch_refl [(q, q + newn); (vA + 168, vA + 176)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold m5_out in K.
   
  assert (TAIL : forall (m' : word -> option byte) (cp' : list byte) (x' lenr : Z) (y10 y11 y12 y13 y14 : word),
    (VAT psegsS m' vA (set_rng v x') -> rw_cells psegsS m' q [CB (length cp) cp'] -> rw_cells psegsS m' (sp + 112) [C8 (Z_to_bv 64 sn)] ->
     munch [(q, q + newn); (vA + 168, vA + 176)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x35b8))) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 lenr)
                          (Z_to_bv 64 vA) (Z_to_bv 64 S_FMT_MUTATE) (Z_to_bv 64 (str_of_kf fv)) (Z_to_bv 64 mode) (Z_to_bv 64 sn)
                          (Z_to_bv 64 off) (Z_to_bv 64 (if mode =? 2 then lenr else 0)) (Z_to_bv 64 mask)
                          (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 newn) (Z_to_bv 64 mask) (Z_to_bv 64 off)
                          (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 (len - 1)) (Z_to_bv 64 sn) x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m' (seg_rom psegsS))) ->
    0 <= lenr < 2^64 ->
    VAT psegsS m' vA (set_rng v x') -> rw_cells psegsS m' q [CB (length cp) cp'] -> rw_cells psegsS m' (sp + 112) [C8 (Z_to_bv 64 sn)] ->
    munch [(q, q + newn); (vA + 168, vA + 176)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 lenr) y10 y11 y12 y13 y14 x15 x16 x17
                         (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 newn) (Z_to_bv 64 mask) (Z_to_bv 64 off)
                         (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 (len - 1)) (Z_to_bv 64 sn) x28 x29 x30 x31)
                     F (Z_to_bv 64 S27_NTAIL) fc None m' (seg_rom psegsS))).
  { intros m' cp' x' lenr y10 y11 y12 y13 y14 KK LRR V' CP' SN' MU' WM' MI'.
    unfold S27_NTAIL, S_FMT_MUTATE, str_of_kf, P_STR_RAW, P_STR_ZBUF in *.
     
    zstep. destruct (Z.eq_dec fv 0) as [K0|K1].
    - br_t Br. clear Br.   zstep. zstep. subst fv. rewrite Z.eqb_refl in KK.
       
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec mode 2) as [M2|MN2].
      + subst mode. first [rewrite a6_magic_eq by lia| rewrite a6_magic_eq2 by lia]. rewrite Z.eqb_refl in KK.
         
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KK; [exact V'| exact CP'| exact SN'| exact MU'| exact WM'| exact MI'].
      + first [rewrite a6_magic_ne by lia| rewrite a6_magic_ne2 by lia]. rewrite (proj2 (Z.eqb_neq mode 2) MN2) in KK.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KK; [exact V'| exact CP'| exact SN'| exact MU'| exact WM'| exact MI'].
    - br_f Br. clear Br.   zstep. zstep. zstep. rewrite (proj2 (Z.eqb_neq fv 0) K1) in KK.
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec mode 2) as [M2|MN2].
      + subst mode. first [rewrite a6_magic_eq by lia| rewrite a6_magic_eq2 by lia]. rewrite Z.eqb_refl in KK.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KK; [exact V'| exact CP'| exact SN'| exact MU'| exact WM'| exact MI'].
      + first [rewrite a6_magic_ne by lia| rewrite a6_magic_ne2 by lia]. rewrite (proj2 (Z.eqb_neq mode 2) MN2) in KK.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KK; [exact V'| exact CP'| exact SN'| exact MU'| exact WM'| exact MI']. }
   
  zstep. zstep.
  destruct (Z.eq_dec mode 2) as [M2|MN2].
  - br_t Br. clear Br. subst mode. rewrite Z.eqb_refl in K, TAIL. specialize (NSN ltac:(lia)). symmetry in NSN. subst sn.
     
    zstep. zstep.
    assert (JC : forall l', l' = clamp_len len newn off ->
      evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 l') (Z_to_bv 64 (newn + - off)) x11 x12 x13 x14 x15 x16 x17
                           (Z_to_bv 64 kind) (Z_to_bv 64 2) (Z_to_bv 64 fv) (Z_to_bv 64 newn) (Z_to_bv 64 mask) (Z_to_bv 64 off)
                           (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 (len - 1)) (Z_to_bv 64 newn) x28 x29 x30 x31)
                       F (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x3524))) fc None m (seg_rom psegsS))).
    2:{ unfold clamp_len in JC. destruct (Z.ltb_spec (len - 1) (newn - off)) as [LT|GE].
        - br_t Br. clear Br. apply JC. lia.
        - br_f Br. clear Br.   zstep. apply JC. lia. }
    intros l' EL'. assert (LB : 0 <= l' /\ off + l' <= newn /\ l' <= len) by (rewrite EL'; unfold clamp_len; destruct (Z.ltb_spec (len - 1) (newn - off)); lia).
    rewrite <- EL' in K.
     
    zstep. destruct (Z.eq_dec l' 0) as [L0|LN0].
    + br_t Br. clear Br. rewrite L0 in K. rewrite L0. rewrite Z.eqb_refl in K.
      eapply (TAIL m cp (mv_rng v) 0); [intros; eapply K; eassumption| lia| | exact CP| exact SN| exact MU| exact WM| exact MI].
      replace (set_rng v (mv_rng v)) with v by (destruct v; reflexivity). exact V.
    + br_f Br. clear Br. rewrite (proj2 (Z.eqb_neq l' 0) LN0) in K.
       
      zstep. zstep. zstep. zstep.
      eapply (s27_fill_loop (Z.to_nat l') Q vA q (q + off) 0 l' cp v m F fc); try first [exact V| exact WF| exact MI| exact CP| lia].
      { unfold zlength. lia. } { unfold zlength. lia. }
      intros m' y13 y14. replace (q + off - q + 0) with off by lia.
      destruct (fillw (Z.to_nat l') off (mv_rng v) cp) as [cp' x'] eqn:EF.
      intros V' CP' MU' WM' MI'.
      eapply (TAIL m' cp' x' l'); [intros; eapply K; eassumption| lia| exact V'| exact CP'| | | exact WM'| exact MI'].
      * eapply rw_cells_transport; [exact SN| exact MU'| exact WM'| cbn; unfold zlength; lia].
      * eapply munch_weaken; [| exact MU']. unfold sub_fp, zlength. cbn. intros a Ha. lia.
  - br_f Br. clear Br. rewrite (proj2 (Z.eqb_neq mode 2) MN2) in K, TAIL.
     
    zstep. destruct (Z.eq_dec mode 0) as [M0|M1].
    + br_f Br. clear Br. subst mode. cbn [Z.eqb] in K. specialize (NSN ltac:(lia)). symmetry in NSN. subst sn.
       
      zstep.
      pose proof (u8arr_of_rw_cells _ _ _ _ _ CP) as DA.
      destruct (nth_error_in cp off ltac:(lia) ltac:(unfold zlength; lia)) as (bb & NB & ZB).
      pose proof (u8arr_read psegsS _ q cp off bb (wa (q + off)) DA NB ltac:(lia) eq_refl) as RD.
      zstep. cbn beta.
      zstep.
      pose proof (u8arr_store_ok psegsS _ _ _ off (wa (q + off)) DA ltac:(lia) eq_refl) as SOK.
      pose proof (bv_unsigned_in_range 8 bb) as BBR. unfold bv_modulus in BBR. cbn in BBR.
      pose proof (lxor_byte' (bv_unsigned bb) mask ltac:(lia) ltac:(lia)) as XR.
      vat_open V. zstep. rewrite le1_lit by lia.
      pose proof (u8arr_write psegsS _ _ _ off (Z_to_bv 8 (Z.lxor (bv_unsigned bb) mask)) DA ltac:(lia)) as DA2. clear DA CP RD. store_done.
      pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as CP. rewrite upd_length in CP. clear DA2.
        zstep.
      eapply (TAIL _ (flip_at cp off mask) (mv_rng v) len); [intros; eapply K; eassumption| lia| | | exact SN| exact MU| exact WM| exact MI].
      * replace (set_rng v (mv_rng v)) with v by (destruct v; reflexivity). vat_close. exact V.
      * unfold flip_at. rewrite (nth_error_nth _ _ _ NB). exact CP.
    + br_t Br. clear Br. assert (M1' : mode = 1) by lia. subst mode. cbn [Z.eqb] in K.
      eapply (TAIL m cp (mv_rng v) len); [intros; eapply K; eassumption| lia| | exact CP| exact SN| exact MU| exact WM| exact MI].
      replace (set_rng v (mv_rng v)) with v by (destruct v; reflexivity). exact V.
Qed.
