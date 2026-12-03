(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.
#[local] Abbreviation mem := (word -> option byte).
Local Ltac bf K := first [br_f K; try clear K | idtac].
Local Ltac bt K := first [br_t K; try clear K | idtac].
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.

 
Local Ltac vac_brf tac n :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : c = false) by tac; rewrite K; cbv iota; clear K
            | idtac "COND" n c; fail 2 "the trap branch is not discharged" ]
  end.

 
Lemma vac_lxor_ones : forall x, 0 <= x < 2^64 -> Z.lxor x 18446744073709551615 = 18446744073709551615 - x.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64).
  assert (L : Z.land x (Z.lxor x (Z.ones 64)) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.lxor_spec, Z.bits_0.
    destruct (Z_lt_le_dec n 64) as [Lt | Ge].
    - rewrite Z.ones_spec_low by lia. destruct (Z.testbit x n); reflexivity.
    - rewrite <- (Z.mod_small x (2^64)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
  pose proof (Z.add_nocarry_lxor _ _ L) as A.
  rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l in A. lia.
Qed.

 
Lemma vac_ret0_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> 0 < p -> Z.land p 7 = 0 -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_avail_in g < 2^31 -> 0 <= gz_size g < 2^31 ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= p ->
  mem_inv psegsUS m ->
  (let nv := (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in
   nv = 0 \/ (0 < nv /\ nv + gz_avail_in g < 2^47 /\ 0 < ia /\ ia + gz_size g < 2^47 /\ nv + gz_avail_in g <= ia + gz_size g)) ->
  (forall (a1' a2' a3' a4' : word) (m' : mem), munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gz_vacate) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 Hp AL Hp2 Hc L1 L2 L3 L4 RA RS ST LO0 LOSP SPHI SP16 PSP MI Hnv HP.
  unfold gz_cells, c4, c8, pick in Hc. cbv zeta in Hnv.
  set (nv := if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in Hc, Hnv. clearbody nv.
  subst p.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep. carve_frame 16%nat ST. zstep. zstep. zstep.
   
  zstep. zstep. br_f BA. try clear BA.
  zstep.
  destruct Hnv as [Z0 | (NZ & NA & IA0 & IAS & ROOM)].
  - subst nv. zstep. brc.
    zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp).
    zstep. apply evt_done. apply HP; assumption.
  - zstep. bf B0.
     
    zstep. zstep. zstep.
    rewrite ?(Z.mod_small (gz_avail_in g) 4294967296) by lia.
    vac_brf ltac:(unfold bv_ltu, zx32; try unfold z64; rewrite (vac_lxor_ones nv) by lia; rewrite (unsigned_lit (gz_avail_in g)) by lia; rewrite (Z.mod_small (gz_avail_in g)) by lia; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia) 1.
     
    zstep. zstep. zstep. zstep.
    rewrite ?(Z.mod_small (gz_size g) 4294967296) by lia.
    vac_brf ltac:(unfold bv_ltu, zx32; try unfold z64; rewrite ?(unsigned_lit (gz_size g)) by lia; rewrite ?(Z.mod_small (gz_size g)) by lia; rewrite ?unsigned_lit by lia; apply Z.ltb_ge; lia) 2.
     
    zstep. zstep. zstep. zstep.
    vac_brf ltac:(replace (0 <? ia) with true by (symmetry; apply Z.ltb_lt; lia); replace (gz_size g + ia <? 1) with false by (symmetry; apply Z.ltb_ge; lia); vm_compute; reflexivity) 3.
     
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_ltu ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_ltu x y = false)
        by (unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia);
      rewrite K; cbn [negb]; clear K
    end.
    zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp).
    zstep. apply evt_done. apply HP; assumption.
Qed.

 
Lemma vac_to_comp_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> 0 < p -> Z.land p 7 = 0 -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_avail_in g < 2^31 -> 0 <= gz_size g < 2^31 ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= p ->
  mem_inv psegsUS m ->
  (let nv := (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in
   0 < nv /\ nv + gz_avail_in g < 2^47 /\ 0 < ia /\ ia + gz_size g < 2^47 /\ ia + gz_size g < nv + gz_avail_in g) ->
  (forall (a2' a3' a4' : word) (m1 : mem), munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
     mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp - 16) ->
     rw_cells psegsUS m1 (bv_unsigned sp - 16) [C8 s0; C8 ra] ->
     rw_cells psegsUS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60)) (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 a0 s1
                a0 (Z_to_bv 64 0) a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m1 (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gz_vacate) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 Hp AL Hp2 Hc L1 L2 L3 L4 RA RS ST LO0 LOSP SPHI SP16 PSP MI Hnv HP.
  unfold gz_cells, c4, c8, pick in Hc. cbv zeta in Hnv.
  set (nv := if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in Hc, Hnv.
  destruct Hnv as (NZ & NA & IA0 & IAS & NOROOM).
  subst p.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep. carve_frame 16%nat ST. zstep. zstep. zstep.
   
  zstep. zstep. br_f BA. try clear BA.
  zstep. zstep. bf B0.
   
  zstep. zstep. zstep.
  rewrite ?(Z.mod_small (gz_avail_in g) 4294967296) by lia.
  vac_brf ltac:(unfold bv_ltu, zx32; try unfold z64; rewrite (vac_lxor_ones nv) by lia; rewrite (unsigned_lit (gz_avail_in g)) by lia; rewrite (Z.mod_small (gz_avail_in g)) by lia; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia) 1.
   
  zstep. zstep. zstep. zstep.
  rewrite ?(Z.mod_small (gz_size g) 4294967296) by lia.
  vac_brf ltac:(unfold bv_ltu, zx32; try unfold z64; rewrite ?(unsigned_lit (gz_size g)) by lia; rewrite ?(Z.mod_small (gz_size g)) by lia; rewrite ?unsigned_lit by lia; apply Z.ltb_ge; lia) 2.
   
  zstep. zstep. zstep. zstep.
  vac_brf ltac:(replace (0 <? ia) with true by (symmetry; apply Z.ltb_lt; lia); replace (gz_size g + ia <? 1) with false by (symmetry; apply Z.ltb_ge; lia); vm_compute; reflexivity) 3.
   
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_ltu ?x ?y) then _ else _) _ _ _ _) =>
    let K := fresh "K" in
    assert (K : bv_ltu x y = true)
      by (unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_lt; lia);
    rewrite K; cbn [negb]; clear K
  end.
  zstep. zstep. zstep.
  apply evt_done. eapply HP; [exact MU | exact WM | exact MI | exact ST | exact FR | exact Hc].
Qed.

 
Lemma vac_avail0_machine : forall (rac sp gp tp t0 t1 t2 s0c s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_avail_in g = 0 -> 0 <= ia < 2^64 ->
  rw_cells psegsUS m (bv_unsigned sp - 16) [C8 s0c; C8 rac] ->
  stk psegsUS m lo (bv_unsigned sp - 16) -> 0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= p ->
  mem_inv psegsUS m ->
  (forall (a1' a2' a3' : word) (m' : mem),
     munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ia no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR rac sp gp tp t0 t1 t2 s0c s1 (Z_to_bv 64 0) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc rac) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60)) (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60))) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 A0 IA FR ST LO0 LOSP SPHI SP16 PSP MI HP.
  unfold gz_cells, c4, c8, pick in Hc. rewrite A0 in Hc. cbn [Z.eqb] in Hc.
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60))) with (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (munch_refl [(bv_unsigned s0 + 136, bv_unsigned s0 + 144)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. brc.
  zstep. zstep.
  zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep. apply evt_done.
  replace (Z_to_bv 64 (bv_unsigned sp - 16 + 16)) with sp
    by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
        unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
  eapply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8, pick; rewrite A0; cbn [Z.eqb]; exact Hc].
Qed.



Lemma vac_to_memmove_machine : forall (rac sp gp tp t0 t1 t2 s0c s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 < gz_avail_in g < 2^31 -> 0 <= ia < 2^64 -> 0 <= gz_ptr_val ia (gz_next_in g) < 2^64 ->
  rw_cells psegsUS m (bv_unsigned sp - 16) [C8 s0c; C8 rac] ->
  stk psegsUS m lo (bv_unsigned sp - 16) -> 0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  mem_inv psegsUS m ->
  (forall (a0' a1' a2' a3' : word),
     bv_unsigned a0' = ia -> bv_unsigned a1' = gz_ptr_val ia (gz_next_in g) -> bv_unsigned a2' = gz_avail_in g ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x78)) (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1
                a0' a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_memmove) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60)) (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60))) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 A0 IA NV FR ST LO0 LOSP SPHI MI HP.
  unfold gz_cells, c4, c8, pick in Hc.
  replace (gz_avail_in g =? 0) with false in Hc by (symmetry; apply Z.eqb_neq; lia).
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60))) with (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
    let K := fresh "K" in
    assert (K : bv_eqb x y = false)
      by (unfold bv_eqb, zx32; try unfold z64; rewrite (unsigned_lit (gz_avail_in g)) by lia;
          rewrite (Z.mod_small (gz_avail_in g)) by lia; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia);
    rewrite K; cbv iota; clear K
  end.
  zstep. zstep. zstep.
  apply evt_done. eapply HP.
  - rewrite unsigned_lit by lia. reflexivity.
  - rewrite unsigned_lit by lia. reflexivity.
  - unfold zx32. rewrite (unsigned_lit (gz_avail_in g)) by lia. rewrite (Z.mod_small (gz_avail_in g)) by lia.
    rewrite unsigned_lit by lia. reflexivity.
Qed.



Lemma vac_after_memmove_machine : forall (rac sp gp tp t0 t1 t2 s0c s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 < gz_avail_in g < 2^31 -> 0 <= gz_size g < 2^31 -> 0 <= ia < 2^64 -> 0 <= gz_ptr_val ia (gz_next_in g) < 2^64 ->
  rw_cells psegsUS m (bv_unsigned sp - 16) [C8 s0c; C8 rac] ->
  stk psegsUS m lo (bv_unsigned sp - 16) -> 0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= p ->
  mem_inv psegsUS m ->
  (forall (a0' a1' a2' : word) (m' : mem),
     bv_unsigned a0' = (if gz_size g <? gz_avail_in g then 1 else 0) ->
     munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
     rw_cells psegsUS m' p (gz_cells (gz_set_next_in (GpBuf 0) g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR rac sp gp tp t0 t1 t2 s0c s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc rac) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x78)) (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x78))) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 A0 SZ IA NV FR ST LO0 LOSP SPHI PSP MI HP.
  unfold gz_cells, c4, c8, pick in Hc.
  replace (gz_avail_in g =? 0) with false in Hc by (symmetry; apply Z.eqb_neq; lia).
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x78))) with (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x78))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (munch_refl [(bv_unsigned s0 + 136, bv_unsigned s0 + 144)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep. apply evt_done.
  replace (Z_to_bv 64 (bv_unsigned sp - 16 + 16)) with sp
    by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
        unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
  eapply HP; [ | exact MU | exact WM | exact MI | exact ST | ].
  - rewrite (sx32_small (gz_size g)), (sx32_small (gz_avail_in g)) by lia.
    rewrite (unsigned_lit (gz_size g)), (unsigned_lit (gz_avail_in g)) by lia.
    destruct (gz_size g <? gz_avail_in g); first [reflexivity | vm_compute; reflexivity].
  - unfold gz_cells, c4, c8, pick.
    change (gz_avail_in (gz_set_next_in (GpBuf 0) g)) with (gz_avail_in g).
    change (gz_next_in (gz_set_next_in (GpBuf 0) g)) with (GpBuf 0).
    replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    cbn [gz_ptr_val]. rewrite Z.add_0_r.
    exact Hc.
Qed.
