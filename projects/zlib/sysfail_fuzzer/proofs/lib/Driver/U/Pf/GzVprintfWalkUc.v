(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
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
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.


Local Ltac ltb_dec :=
  repeat match goal with
  | |- context [(?a <? ?b)%Z] =>
      first [ replace (a <? b)%Z with false by (symmetry; apply Z.ltb_ge; lia)
            | replace (a <? b)%Z with true by (symmetry; apply Z.ltb_lt; lia) ]
  end.
 
Lemma sgn_diff_ltb : forall x y, 0 <= x < 2^63 -> 0 <= y < 2^63 ->
  (Z.lxor ((x - y) mod 18446744073709551616) 9223372036854775808 <? 9223372036854775808) = (x <? y).
Proof.
  intros x y Hx Hy.
  change 18446744073709551616 with (2^64). change 9223372036854775808 with (2^63).
  rewrite zb_lxor_sign by (apply Z.mod_pos_bound; lia).
  destruct (Z_lt_le_dec x y) as [L | L].
  - rewrite <- (Z.mod_unique (x - y) (2^64) (-1) (x - y + 2^64)) by lia.
    rewrite <- (Z.mod_unique (x - y + 2^64 + 2^63) (2^64) 1 (x - y + 2^63)) by lia.
    rewrite (proj2 (Z.ltb_lt (x - y + 2^63) (2^63))) by lia.
    symmetry. apply Z.ltb_lt. exact L.
  - rewrite (Z.mod_small (x - y) (2^64)) by lia.
    rewrite (Z.mod_small (x - y + 2^63) (2^64)) by lia.
    rewrite (proj2 (Z.ltb_ge (x - y + 2^63) (2^63))) by lia.
    symmetry. apply Z.ltb_ge. exact L.
Qed.
Local Ltac zfix :=
  repeat match goal with
  | |- context [(Z.lxor ((?x - ?y) mod 18446744073709551616) 9223372036854775808 <? 9223372036854775808)%Z] =>
      rewrite (sgn_diff_ltb x y) by lia
  end;
  rewrite ?unsigned_lit_wrap;
  change 9223372036854775808 with (2^63);
  repeat match goal with |- context [Z.lxor ?x (2^63)] => rewrite (zb_lxor_pow2_small x 63) by lia end;
  repeat match goal with |- context [Z.lxor ?x 18446744073709551615] => rewrite (zb_lxor_ones x) by lia end;
  rewrite ?Z.mod_small by lia.
Local Ltac bsolve :=
  lazymatch goal with
  | |- negb _ = false => apply negb_false_iff
  | |- negb _ = true => apply negb_true_iff
  | |- _ => idtac
  end;
  unfold bv_eqb, bv_ltu; try unfold z64; try unfold zx32;
  repeat match goal with H : bv_unsigned ?w = _ |- context [bv_unsigned ?w] => rewrite H end;
  zfix; ltb_dec; cbn [Z.b2z];
  repeat first [ rewrite Z.lxor_nilpotent | rewrite Z.lxor_0_l | rewrite Z.lxor_0_r ];
  rewrite ?unsigned_lit_wrap; rewrite ?Z.mod_small by lia;
  first [ apply Z.eqb_eq; lia | apply Z.eqb_neq; lia | apply Z.ltb_lt; lia | apply Z.ltb_ge; lia
        | lazymatch goal with |- true = true => reflexivity | |- false = false => reflexivity end ].
Local Ltac bdec :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : c = false) by bsolve | assert (K : c = true) by bsolve ];
      rewrite K; cbv iota; clear K
  end.
 
Local Ltac bdec0 x :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : c = false) by (destruct (Z.eq_dec x 0); bsolve)
            | assert (K : c = true) by (destruct (Z.eq_dec x 0); bsolve) ];
      rewrite K; cbv iota; clear K
  end.



Lemma gzv_tail_to_vacate_machineU : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (r : Z) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  bv_unsigned a0 = r -> 0 < r -> 0 <= gz_avail_in g -> gz_avail_in g + r < 2^31 ->
  0 <= gz_pos g -> gz_pos g + r < 2^63 ->
  (gz_avail_in g = 0 -> ni = gz_ptr_val ia (gz_next_in g)) ->
  mem_inv psegsUS m ->
  (forall (a1' a2' a3' s1' : word) (m' : mem), bv_unsigned s1' = r ->
     munch [(p + 16, p + 24); (p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (gz_set_pos (gz_pos g + r) (gz_set_avail_in (gz_avail_in g + r) g))
                                    pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 604)) sp gp tp t0 t1 t2 s0 s1' s0 a1' a2' a3' a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_vacate) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzvprintf + 556)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 Ha0 R0 AV0 AVR PS0 PSR NI MI HP.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  pose proof (munch_refl [(bv_unsigned s0 + 16, bv_unsigned s0 + 24); (bv_unsigned s0 + 144, bv_unsigned s0 + 148)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep. try rewrite (sx32_small (gz_avail_in g)) by lia.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. bdec.
  zstep. zstep. zstep.
  apply evt_done. eapply HP; [ first [exact Ha0 | rewrite unsigned_lit by lia; lia] | exact MU | exact WM | exact MI | ].
  unfold gz_cells, c4, c8, pick.
  change (gz_avail_in (gz_set_pos (gz_pos g + r) (gz_set_avail_in (gz_avail_in g + r) g))) with (gz_avail_in g + r).
  change (gz_pos (gz_set_pos (gz_pos g + r) (gz_set_avail_in (gz_avail_in g + r) g))) with (gz_pos g + r).
  rewrite Ha0 in Hc.
  assert (ENI : (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) = gz_ptr_val ia (gz_next_in g)).
  { destruct (Z.eq_dec (gz_avail_in g) 0) as [A | A].
    - rewrite A. cbn [Z.eqb]. apply NI. exact A.
    - replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact A). reflexivity. }
  rewrite ENI in Hc.
  cbn [gz_set_pos gz_set_avail_in gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want
       gz_in gz_out gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish
       gz_skip gz_err gz_msg gz_next_in gz_avail_in gz_next_out gz_avail_out gz_strm].
  replace (gz_avail_in g + r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  exact Hc.
Qed.



Lemma gzv_after_vsnprintf_machineU : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (r nxt : Z) (b : byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  1 <= gz_size g < 2^31 -> bv_unsigned a0 = r -> 0 <= r < 2^31 ->
  bv_unsigned s1 = nxt -> 0 < nxt -> nxt + gz_size g <= 2^47 ->
  rw_cells psegsUS m (nxt + gz_size g - 1) [C1 b] ->
  mem_inv psegsUS m ->
  ((r = 0 \/ gz_size g <= r \/ bv_unsigned b <> 0) -> forall (a1' a2' a3' : word), bv_unsigned a3' = 0 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 676)) fc None m (seg_rom psegsUS))) ->
  (0 < r -> r < gz_size g -> bv_unsigned b = 0 -> forall (a1' a2' : word),
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 556)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 480))) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 SZ Ha0 Hr Hs1 NX0 NXS BC MI HZ HT.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 480))) with (Z_to_bv 64 (AddrUS.f_gzvprintf + 480))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep.
  destruct (Z.eq_dec r 0) as [R0 | R1].
  - bdec. zstep. zstep.
    apply evt_done. apply HZ; [left; exact R0 | rewrite unsigned_lit by lia; reflexivity].
  - bdec.
    zstep. rewrite (sx32_small (gz_size g)) by lia.
    zstep.
    destruct (Z_lt_le_dec r (gz_size g)) as [RL | RG].
    + bdec.
      zstep. zstep. zstep. zstep.
      rewrite ?(Z.mod_small (gz_size g + -1) 18446744073709551616) by lia.
      rewrite ?(Z.mod_small (gz_size g + -1) 4294967296) by lia.
      zstep. bdec.
      zstep.
      rewrite ?Hs1.
      replace (nxt + (gz_size g + -1)) with (nxt + gz_size g - 1) by lia.
      zstep.
      zstep.
      pose proof (bv_unsigned_in_range 8 b) as RB. unfold bv_modulus in RB.
      change (2 ^ Z.of_N 8)%Z with 256%Z in RB.
      destruct (Z.eq_dec (bv_unsigned b) 0) as [B0 | B1].
      * bdec. apply evt_done. apply HT; [lia | exact RL | exact B0].
      * bdec. zstep. zstep.
        apply evt_done. apply HZ; [right; right; exact B1 | rewrite unsigned_lit by lia; reflexivity].
    + bdec. zstep. zstep.
      apply evt_done. apply HZ; [right; left; exact RG | rewrite unsigned_lit by lia; reflexivity].
Qed.



Lemma gzv_to_vsnprintf_machineU : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (b0 : byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_avail_in g < 2^31 -> 1 <= gz_size g < 2^31 -> 0 < ia < 2^47 ->
  (gz_avail_in g <> 0 -> bv_unsigned a0 = gz_ptr_val ia (gz_next_in g)) ->
  let nin := (if gz_avail_in g =? 0 then ia else gz_ptr_val ia (gz_next_in g)) in
  let nxt := nin + gz_avail_in g in
  0 < nin -> nxt + gz_size g <= 2^47 ->
  rw_cells psegsUS m (nxt + gz_size g - 1) [CB 1 [b0]] ->
  (p + 248 <= nxt + gz_size g - 1 \/ nxt + gz_size g <= p) ->
  mem_inv psegsUS m ->
  (forall (a0' a1' a5' a6' a7' s1' : word) (m' : mem),
     bv_unsigned a0' = nxt -> bv_unsigned a1' = gz_size g -> bv_unsigned s1' = nxt ->
     munch [(p + 136, p + 144); (nxt + gz_size g - 1, nxt + gz_size g)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g)
                                    pa ma ia oa nx st0 jk hw ef rs fn (if gz_avail_in g =? 0 then ia else ni) no ao
                                    pad1 pad2 zr1 zr2) ->
     rw_cells psegsUS m' (nxt + gz_size g - 1) [C1 (Z_to_bv 8 0)] ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 480)) sp gp tp t0 t1 t2 s0 s1' a0' a1' a2 a4 a4 a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_vsnprintf) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzvprintf + 332)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 AV SZ IA HA0 nin nxt NIN NXS BC BSEP MI HP.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  pose proof (munch_refl [(bv_unsigned s0 + 136, bv_unsigned s0 + 144); (nxt + gz_size g - 1, nxt + gz_size g)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep.
  destruct (Z.eq_dec (gz_avail_in g) 0) as [A0 | A1].
  - rewrite A0 in Hc. cbn [Z.eqb] in Hc.
    assert (NXE : nxt = ia) by (unfold nxt, nin; rewrite A0; cbn [Z.eqb]; lia).
    rewrite NXE in BC, BSEP, HP, MU, NXS.
     
    zstep. bdec.
    zstep. zstep.
     
    zstep. zstep. zstep. zstep. bdec.
     
    zstep. zstep. zstep. zstep. zstep. zstep. bdec.
     
    zstep. zstep. bdec.
     
    zstep. zstep. zstep. zstep. bdec.
     
    zstep. try rewrite (sx32_small (gz_size g)) by lia.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. bdec.
     
    zstep. zstep. zstep. bdec.
     
    zstep. bdec.
     
    lazymatch goal with |- context [Z_to_bv 64 (?e + (gz_size g + -1) mod 4294967296)] =>
      replace (e + (gz_size g + -1) mod 4294967296) with (ia + gz_size g - 1)
        by (rewrite ?A0; rewrite ?Z.mod_small by lia; lia);
      replace e with ia by (rewrite ?A0; rewrite ?Z.mod_small by lia; lia)
    end.
    zstep.
     
    zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP.
    + rewrite unsigned_lit by lia. lia.
    + unfold zx32. rewrite ?unsigned_lit by lia. rewrite ?Z.mod_small by lia. rewrite ?unsigned_lit by lia. lia.
    + rewrite unsigned_lit by lia. lia.
    + eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. intros. lia.
    + exact WM.
    + exact MI.
    + rewrite A0. cbn [Z.eqb]. unfold gz_cells, c4, c8, pick.
      change (gz_avail_in (gz_set_next_in (GpBuf 0) g)) with (gz_avail_in g). rewrite A0. cbn [Z.eqb].
      exact Hc.
    + exact BC.
  - specialize (HA0 A1).
    assert (NIE : nin = gz_ptr_val ia (gz_next_in g))
      by (unfold nin; replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    assert (NXE : nxt = gz_ptr_val ia (gz_next_in g) + gz_avail_in g) by (unfold nxt; rewrite NIE; reflexivity).
    rewrite NIE in NIN. rewrite NXE in BC, BSEP, HP, MU, NXS.
     
    zstep. bdec.
     
    zstep. zstep. zstep. zstep. bdec.
     
    zstep. zstep. zstep. zstep. zstep. zstep. bdec.
     
    zstep. zstep. bdec.
     
    zstep. zstep. zstep. zstep. bdec.
     
    zstep. try rewrite (sx32_small (gz_size g)) by lia.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. bdec.
     
    zstep. zstep. zstep. bdec.
     
    zstep. bdec.
     
    lazymatch goal with |- context [Z_to_bv 64 (?e + (gz_size g + -1) mod 4294967296)] =>
      replace (e + (gz_size g + -1) mod 4294967296)
        with (gz_ptr_val ia (gz_next_in g) + gz_avail_in g + gz_size g - 1)
        by (rewrite ?HA0; rewrite ?Z.mod_small by lia; lia);
      replace e with (gz_ptr_val ia (gz_next_in g) + gz_avail_in g)
        by (rewrite ?HA0; rewrite ?Z.mod_small by lia; lia)
    end.
    zstep.
     
    zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP.
    + rewrite unsigned_lit by lia. lia.
    + unfold zx32. rewrite ?unsigned_lit by lia. rewrite ?Z.mod_small by lia. rewrite ?unsigned_lit by lia. lia.
    + rewrite unsigned_lit by lia. lia.
    + eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. intros. lia.
    + exact WM.
    + exact MI.
    + replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      unfold gz_cells, c4, c8, pick. replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (gz_avail_in g =? 0) with false in Hc by (symmetry; apply Z.eqb_neq; lia).
      exact Hc.
    + exact BC.
Qed.



Lemma gzv_after_vacate0_machineU : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_err g) -> gz_s32 (gz_again g) -> bv_unsigned a0 = 0 ->
  ((gz_err g = 0 \/ gz_again g <> 0) -> forall a0' : word,
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 676)) fc None m (seg_rom psegsUS))) ->
  (gz_err g <> 0 -> gz_again g = 0 -> forall (a0' a3' : word), bv_unsigned a3' = gz_err g mod 2^64 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 676)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 604))) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RE RA Ha0 HR HE.
  unfold gz_s32 in RE, RA.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 604))) with (Z_to_bv 64 (AddrUS.f_gzvprintf + 604))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
   
  zstep. bdec.
   
  zstep. rewrite (sx32_small (gz_err g)) by lia.
  zstep.
  destruct (Z.eq_dec (gz_err g) 0) as [E0 | N0].
  - bdec. zstep. zstep. apply evt_done. apply HR. left; exact E0.
  - bdec.
     
    zstep. rewrite (sx32_small (gz_again g)) by lia.
    zstep.
    destruct (Z.eq_dec (gz_again g) 0) as [A0 | A1].
    + bdec. apply evt_done. apply (HE N0 A0). rewrite ?unsigned_lit_wrap. reflexivity.
    + bdec. zstep. zstep. apply evt_done. apply HR. right; exact A1.
Qed.



Lemma gzv_after_vacate1_machineU : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (r : Z) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  bv_unsigned a0 = 1 -> bv_unsigned s1 = r -> 0 <= r -> r <= gz_avail_in g -> 0 < gz_avail_in g < 2^31 ->
  r <= gz_pos g -> gz_pos g < 2^63 -> gz_s32 (gz_again g) ->
  mem_inv psegsUS m ->
  (gz_again g = 0 -> forall (a0' a1' a2' a3' : word) (m' : mem),
     munch [(p + 16, p + 24); (p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (gz_set_pos (gz_pos g - r) (gz_set_avail_in (gz_avail_in g - r) g))
                                    pa ma ia oa nx st0 jk hw ef rs fn (gz_ptr_val ia (gz_next_in g)) no ao
                                    pad1 pad2 zr1 zr2) ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 672)) fc None m' (seg_rom psegsUS))) ->
  (gz_again g <> 0 -> forall (a1' a2' a3' : word) (m' : mem),
     bv_unsigned a1' = (-5) mod 2^64 -> bv_unsigned a2' = AddrUS.a_gzvprintf_1 ->
     munch [(p + 16, p + 24); (p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (gz_set_pos (gz_pos g - r) (gz_set_avail_in (gz_avail_in g - r) g))
                                    pa ma ia oa nx st0 jk hw ef rs fn (gz_ptr_val ia (gz_next_in g)) no ao
                                    pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 672)) sp gp tp t0 t1 t2 s0 s1 s0 a1' a2' a3' a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_error) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 604))) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 Ha0 Hs1 R0 RA AV RP PS RAG MI HZ HN.
  unfold gz_s32 in RAG.
  unfold gz_cells, c4, c8, pick in Hc.
  replace (gz_avail_in g =? 0) with false in Hc by (symmetry; apply Z.eqb_neq; lia).
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 604))) with (Z_to_bv 64 (AddrUS.f_gzvprintf + 604))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (munch_refl [(bv_unsigned s0 + 16, bv_unsigned s0 + 24); (bv_unsigned s0 + 144, bv_unsigned s0 + 148)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. bdec.
   
  zstep. try rewrite (sx32_small (gz_avail_in g)) by lia.
  zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. bdec0 r.
   
  zstep. try rewrite (sx32_small (gz_again g)) by lia.
  zstep. zstep.
  rewrite ?Hs1 in Hc.
  replace (gz_pos g + - r) with (gz_pos g - r) in Hc by lia.
  rewrite (swrap32_small (gz_avail_in g - r)) in Hc by lia.
  destruct (Z.eq_dec (gz_again g) 0) as [A0 | A1].
  - bdec. apply evt_done.
    eapply (HZ A0); [ eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia
                    | exact WM | exact MI | ].
    unfold gz_cells, c4, c8, pick.
    cbn [gz_set_pos gz_set_avail_in gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want
         gz_in gz_out gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish
         gz_skip gz_err gz_msg gz_next_in gz_avail_in gz_next_out gz_avail_out gz_strm].
    destruct (gz_avail_in g - r =? 0); exact Hc.
  - bdec.
     
    zstep. zstep. zstep. zstep. zstep. apply evt_done.
    eapply (HN A1); [ rewrite ?unsigned_lit_wrap; first [reflexivity | rewrite unsigned_lit by lia; reflexivity]
                    | vm_compute; reflexivity
                    | eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia
                    | exact WM | exact MI | ].
    unfold gz_cells, c4, c8, pick.
    cbn [gz_set_pos gz_set_avail_in gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want
         gz_in gz_out gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish
         gz_skip gz_err gz_msg gz_next_in gz_avail_in gz_next_out gz_avail_out gz_strm].
    destruct (gz_avail_in g - r =? 0); exact Hc.
Qed.
