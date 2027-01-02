(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzGetcWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg DUSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzUngetcWalkU GzAvailPfU.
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

 
Lemma sl_nth_o : forall {A} (o : list A) (j i : nat) (d : A), (i < j)%nat -> nth i (firstn j o) d = nth i o d.
Proof.
  intros A o j i d Hi. destruct (Nat.le_gt_cases j (length o)) as [L|L].
  - rewrite <- (firstn_skipn j o) at 2. rewrite app_nth1 by (rewrite length_firstn; lia). reflexivity.
  - rewrite firstn_all2 by lia. reflexivity.
Qed.

Lemma sl_nth : forall {A} (o : list A) (w n k : nat) (d : A), length o = w -> (k < n)%nat -> (n < w)%nat ->
  nth (n - k - 1) (firstn (w - k) o ++ skipn (n - k) (firstn n o)) d = nth (n - k - 1) o d.
Proof.
  intros A o w n k d Hl Hk Hn. rewrite app_nth1 by (rewrite length_firstn; lia). apply sl_nth_o. lia.
Qed.

Lemma sl_step : forall {A} (o : list A) (w n k : nat) (d : A), length o = w -> (k < n)%nat -> (n < w)%nat ->
  firstn (w - k - 1) (firstn (w - k) o ++ skipn (n - k) (firstn n o)) ++ nth (n - k - 1) o d
    :: skipn (S (w - k - 1)) (firstn (w - k) o ++ skipn (n - k) (firstn n o))
  = firstn (w - S k) o ++ skipn (n - S k) (firstn n o).
Proof.
  intros A o w n k d Hl Hk Hn.
  assert (L1 : length (firstn (w - k) o) = (w - k)%nat) by (rewrite length_firstn; lia).
  rewrite firstn_app, L1. replace (w - k - 1 - (w - k))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
  rewrite firstn_firstn. replace (Nat.min (w - k - 1) (w - k)) with (w - S k)%nat by lia.
  rewrite skipn_app, L1. replace (S (w - k - 1) - (w - k))%nat with 0%nat by lia. rewrite skipn_O.
  rewrite skipn_all2 by lia. cbn [app]. f_equal.
  replace (n - S k)%nat with (n - k - 1)%nat by lia.
  rewrite (GzAvailPfU.skipn_nth_cons (firstn n o) (n - k - 1) d) by (rewrite length_firstn; lia).
  rewrite sl_nth_o by lia. replace (S (n - k - 1)) with (n - k)%nat by lia. reflexivity.
Qed.

Lemma sl_fin : forall {A} (o : list A) (w n : nat) (b : A), length o = w -> (n < w)%nat ->
  firstn (w - n - 1) (firstn (w - n) o ++ firstn n o) ++ b :: skipn (S (w - n - 1)) (firstn (w - n) o ++ firstn n o)
  = firstn (w - n - 1) o ++ [b] ++ firstn n o.
Proof.
  intros A o w n b Hl Hn.
  assert (L1 : length (firstn (w - n) o) = (w - n)%nat) by (rewrite length_firstn; lia).
  rewrite firstn_app, L1. replace (w - n - 1 - (w - n))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
  rewrite firstn_firstn. replace (Nat.min (w - n - 1) (w - n)) with (w - n - 1)%nat by lia.
  rewrite skipn_app, L1. replace (S (w - n - 1) - (w - n))%nat with 0%nat by lia. rewrite skipn_O.
  rewrite skipn_all2 by lia. reflexivity.
Qed.

Lemma ug_ltu_true : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> a < b ->
  bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = true.
Proof. intros a b Ha Hb Hab. rewrite bv_ltu_Z, !unsigned_lit by lia. apply Z.ltb_lt. exact Hab. Qed.



Lemma ug_slide_loop : forall (j : nat) (ra sp gp tp t0 t1 t2 s1 a0 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m mI : mem) (q lo p : Z) (g : gzst) (s0c s1c s2c rac : word)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (o : list byte) (w n k : nat)
    (P : machine_state -> Prop),
  j = (n - k)%nat -> (k < n)%nat -> (n < w)%nat -> length o = w ->
  gz_mode g = GZ_READ -> gz_next_live g = true ->
  0 < oa -> oa + Z.of_nat w <= lo -> GzHandleSU.gz_ptrU p -> p + 248 <= lo -> lo <= q - 32 -> 0 <= q < 2^64 ->
  (oa + Z.of_nat w <= p \/ p + 248 <= oa) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m oa [CB w (firstn (w - k) o ++ skipn (n - k) (firstn n o))] ->
  rw_cells psegsUS m (q - 32) [C8 s2c; C8 s1c; C8 s0c; C8 rac] -> stk psegsUS m lo (q - 32) ->
  mem_inv psegsUS m ->
  munch [(p, p + 4); (p + 8, p + 24); (p + 92, p + 96); (oa, oa + Z.of_nat w)] mI m -> wmono psegsUS mI m ->
  (forall (m' : mem) (a3' a4' : word),
     munch [(p, p + 4); (p + 8, p + 24); (p + 92, p + 96); (oa, oa + Z.of_nat w)] mI m' ->
     wmono psegsUS mI m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (q - 32) ->
     rw_cells psegsUS m' (q - 32) [C8 s2c; C8 s1c; C8 s0c; C8 rac] ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     rw_cells psegsUS m' oa [CB w (firstn (w - n) o ++ firstn n o)] ->
     evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 (oa + Z.of_nat w - Z.of_nat n)) (Z_to_bv 64 1)
                          (Z_to_bv 64 (oa + Z.of_nat w - Z.of_nat n)) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrUS.f_gzungetc + 400)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 (Z_to_bv 64 1) (Z_to_bv 64 (oa + Z.of_nat w - Z.of_nat k))
                       (Z_to_bv 64 (oa + Z.of_nat n - Z.of_nat k)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 364)) fc None m (seg_rom psegsUS)).
Proof.
  intros j. induction j as [|j IH];
    intros ra sp gp tp t0 t1 t2 s1 a0 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m mI q lo p g
      s0c s1c s2c rac pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 o w n k P
      Hj Hk Hnw Hlo Hmode NL Hoa Hoa2 HPU HAP LOq Q64 Hdj Hc L1 L2 L3 L4 C FR ST MI MU WM HK; [lia|].
  pose proof HPU as (Hp0 & _).
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode, NL in Hc. unfold GZ_READ in Hc. cbv iota in Hc.
   
  zstep. rewrite (GzUngetcWalkU.eqb_lit_ne_u (oa + Z.of_nat n - Z.of_nat k) 1) by lia. cbv iota.
  zstep. rewrite (GzUngetcWalkU.eqb_lit_ne_u (oa + Z.of_nat w - Z.of_nat k) 1) by lia. cbv iota.
   
  zstep.
  destruct (GzAvailPfU.rw_cells_three m oa w _ (n - k - 1) C ltac:(lia)) as (_ & LD & _).
  remember (nth (n - k - 1) (firstn (w - k) o ++ skipn (n - k) (firstn n o)) (Z_to_bv 8 0)) as bt eqn:Ebt.
  replace (oa + Z.of_nat n - Z.of_nat k + -1) with (oa + Z.of_nat (n - k - 1)) by lia.
  remember (oa + Z.of_nat (n - k - 1)) as sk eqn:Esk.
  zstep.
   
  destruct (GzAvailPfU.rw_cells_three m oa w _ (w - k - 1) C ltac:(lia)) as (P1 & P2 & P3).
  clear C LD.
  replace (oa + Z.of_nat w - Z.of_nat k) with (oa + Z.of_nat (w - k - 1) + 1) by lia.
  remember (oa + Z.of_nat (w - k - 1)) as dk eqn:Edk.
  zstep.
  match goal with |- context [le1 (Z_to_bv 64 (bv_unsigned ?B))] =>
    pose proof (le1_zxb B) as EB; unfold zxb in EB; rewrite EB; clear EB end.
  mem_after_store.
   
  zstep. zstep. zstep. zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) => rename m1 into mS end.
  assert (C1 : rw_cells psegsUS mS oa [CB w (firstn (w - S k) o ++ skipn (n - S k) (firstn n o))]).
  { rewrite <- (sl_step o w n k (Z_to_bv 8 0)) by lia. rewrite <- (sl_nth o w n k (Z_to_bv 8 0)) by lia.
    rewrite <- Ebt.
    apply (GzAvailPfU.rw_cells_glue3 mS oa w _ _ _ (w - k - 1)); [lia | exact P1 | subst dk; exact P2 | subst dk; exact P3]. }
  clear P1 P2 P3.
  assert (Hcf : rw_cells psegsUS mS p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
  { unfold gz_cells, c4, c8. rewrite Hmode, NL. unfold GZ_READ. cbv iota. exact Hc. }
  clear Hc.
  destruct (Nat.eq_dec j 0) as [J0|J0].
  -  
    rewrite (GzUngetcWalkU.ltu_lit_false oa sk) by lia. cbv iota.
    replace (firstn (w - S k) o ++ skipn (n - S k) (firstn n o)) with (firstn (w - n) o ++ firstn n o) in C1
      by (replace (S k) with n by lia; rewrite Nat.sub_diag; reflexivity).
    replace dk with (oa + Z.of_nat w - Z.of_nat n) by lia.
    eapply HK; [exact MU | exact WM | exact MI | exact ST | exact FR | exact Hcf | exact C1].
  -  
    rewrite (ug_ltu_true oa sk) by lia. cbv iota.
    replace dk with (oa + Z.of_nat w - Z.of_nat (S k)) by lia.
    replace sk with (oa + Z.of_nat n - Z.of_nat (S k)) by lia.
    eapply (IH ra sp gp tp t0 t1 t2 s1 _ _ a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc mS mI q lo p g
              s0c s1c s2c rac pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 o w n (S k) P);
      try eassumption; lia.
Qed.



Lemma gzungetc_slide_U : forall (ra sp gp tp t0 t1 t2 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p c : Z) (g : gzst) (s0c s1c s2c rac : word)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (o : list byte) (w n : nat)
    (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> gz_have g = Z.of_nat n -> 2 * gz_size g = Z.of_nat w -> (0 < n)%nat -> (n < w)%nat ->
  gz_size g <= 65536 -> gz_next g = 0 -> length o = w ->
  0 < oa -> oa + Z.of_nat w <= lo ->
  - 2^32 <= gz_pos g < 2^63 -> 0 <= c < 2^31 -> GzHandleSU.gz_ptrU p -> p + 248 <= lo -> lo <= q - 32 -> 0 <= q < 2^64 ->
  (oa + Z.of_nat w <= p \/ p + 248 <= oa) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m oa [CB w o] ->
  rw_cells psegsUS m (q - 32) [C8 s2c; C8 s1c; C8 s0c; C8 rac] -> stk psegsUS m lo (q - 32) ->
  mem_inv psegsUS m ->
  (forall (m' : mem) (a0' a1' a2' a3' a4' : word),
     munch [(p, p + 4); (p + 8, p + 24); (p + 92, p + 96); (oa, oa + Z.of_nat w)] m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (q - 32) ->
     rw_cells psegsUS m' (q - 32) [C8 s2c; C8 s1c; C8 s0c; C8 rac] ->
     rw_cells psegsUS m' p (gz_cells (gz_set_past 0 (gz_set_x (gz_have g + 1) (Z.of_nat (w - n) - 1) (gz_pos g - 1) g))
                              pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     rw_cells psegsUS m' oa [CB w (firstn (w - n - 1) o ++ [Z_to_bv 8 c] ++ firstn n o)] ->
     evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0' a1' a2' a3' a4' a5 a6 a7 (Z_to_bv 64 c)
                          s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrUS.f_gzungetc + 468)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 (Z_to_bv 64 (gz_have g)) a2
                       (Z_to_bv 64 (2 * gz_size g)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 304)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P.
  intros Hmode Hhv Hw Hn0 Hnw Hsz Hnx Hlo Hoa Hoa2 Hpos Hcr HPU HAP LOq Q64 Hdj Hc L1 L2 L3 L4 C FR ST MI HK.
  pose proof HPU as (Hp0 & _).
  assert (NL : gz_next_live g = true).
  { unfold gz_next_live, gz_rd. rewrite Hmode, Z.eqb_refl. apply Z.ltb_lt. lia. }
  pose proof Hc as Hcu.
  unfold gz_cells, c4, c8 in Hcu. rewrite Hmode, NL in Hcu. unfold GZ_READ in Hcu. cbv iota in Hcu.
  rewrite Hnx, Z.add_0_r in Hcu.
  rewrite Hhv, Hw.
   
  zstep. zstep. zstep. rewrite bv_eqb_Z, Z.eqb_refl. cbn [negb]. cbv iota.
   
  zstep. rewrite (GzGetcWalkU.eqb0_lit oa) by lia. cbv iota.
  zstep. zstep. rewrite (GzGetcWalkU.eqb0_lit (oa + Z.of_nat n)) by lia. cbv iota.
  zstep. rewrite (GzUngetcWalkU.ltu_lit_false (oa + Z.of_nat n) oa) by lia. cbv iota.
   
  zstep. zstep. zstep. zstep.
  rewrite (Z.mod_small (Z.of_nat w) 4294967296) by lia. rewrite (zb_lxor_ones oa) by lia.
  rewrite (GzUngetcWalkU.ltu_lit_false (18446744073709551615 - oa) (Z.of_nat w)) by lia. cbv iota.
   
  zstep. zstep. zstep. rewrite (ug_ltu_true oa (oa + Z.of_nat n)) by lia. cbn [negb]. cbv iota.
  zstep.
   
  clear Hcu.
  assert (C0 : rw_cells psegsUS m oa [CB w (firstn (w - 0) o ++ skipn (n - 0) (firstn n o))]).
  { rewrite !Nat.sub_0_r, (firstn_all2 o) by lia. rewrite skipn_all2 by (rewrite length_firstn; lia).
    rewrite app_nil_r. exact C. }
  clear C.
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 24); (p + 92, p + 96); (oa, oa + Z.of_nat w)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  replace (oa + Z.of_nat w) with (oa + Z.of_nat w - Z.of_nat 0) by lia.
  replace (oa + Z.of_nat n) with (oa + Z.of_nat n - Z.of_nat 0) by lia.
  eapply (ug_slide_loop (n - 0)%nat ra sp gp tp t0 t1 t2 (Z_to_bv 64 c) _ _ a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
            t3 t4 t5 t6 F fc m m q lo p g s0c s1c s2c rac pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
            o w n 0%nat P eq_refl Hn0 Hnw Hlo Hmode NL Hoa Hoa2 HPU HAP LOq Q64 Hdj Hc L1 L2 L3 L4 C0 FR ST MI MU WM).
  clear Hc C0 FR ST MI MU WM.
  intros m1 a3' a4' MU WM MI ST FR Hc C.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode, NL in Hc. unfold GZ_READ in Hc. cbv iota in Hc.
  rewrite Hnx, Z.add_0_r in Hc.
   
  zstep. zstep. rewrite (sx32_small (gz_have g)) by lia.
   
  destruct (GzAvailPfU.rw_cells_three m1 oa w _ (w - n - 1) C ltac:(lia)) as (P1 & P2 & P3).
  clear C.
  replace (oa + Z.of_nat w - Z.of_nat n) with (oa + Z.of_nat (w - n - 1) + 1) by lia.
  remember (oa + Z.of_nat (w - n - 1)) as bb eqn:Ebb.
   
  zstep.
   
  zstep. zstep. zstep. zstep. rewrite (GzUngetcWalkU.ltu_lit_false (bb + 1) 2) by lia. cbv iota.
   
  zstep. zstep. zstep.
  rewrite GzUngetcWalkU.ungetc_le1_Z. mem_after_store.
   
  zstep. zstep. zstep.
  rewrite (GzUngetcWalkU.lts_lit (gz_pos g + -1) (gz_pos g)) by lia.
  replace (gz_pos g + -1 <? gz_pos g) with true by (symmetry; apply Z.ltb_lt; lia). cbn [negb]. cbv iota.
   
  zstep. zstep. zstep.
  eapply HK; [exact MU | exact WM | exact MI | exact ST | exact FR | |].
  - assert (Hm' : gz_mode (gz_set_past 0 (gz_set_x (gz_have g + 1) (Z.of_nat (w - n) - 1) (gz_pos g - 1) g)) = GZ_READ)
      by exact Hmode.
    assert (Hnl : gz_next_live (gz_set_past 0 (gz_set_x (gz_have g + 1) (Z.of_nat (w - n) - 1) (gz_pos g - 1) g)) = true).
    { unfold gz_next_live, gz_rd. rewrite Hm', Z.eqb_refl. cbv iota.
      change (gz_have (gz_set_past 0 (gz_set_x (gz_have g + 1) (Z.of_nat (w - n) - 1) (gz_pos g - 1) g)))
        with (gz_have g + 1).
      apply Z.ltb_lt. lia. }
    unfold gz_cells, c4, c8. rewrite Hnl, Hm'. unfold GZ_READ.
    change (gz_next (gz_set_past 0 (gz_set_x (gz_have g + 1) (Z.of_nat (w - n) - 1) (gz_pos g - 1) g)))
      with (Z.of_nat (w - n) - 1).
    replace (oa + (Z.of_nat (w - n) - 1)) with bb by lia.
    exact Hc.
  - rewrite <- (sl_fin o w n (Z_to_bv 8 c)) by lia.
    apply (GzAvailPfU.rw_cells_glue3 _ oa w _ _ _ (w - n - 1)); [lia | exact P1 | subst bb; exact P2 | subst bb; exact P3].
Qed.
