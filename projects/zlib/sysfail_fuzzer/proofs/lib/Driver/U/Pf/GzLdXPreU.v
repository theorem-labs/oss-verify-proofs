(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
Import ListNotations.
Open Scope Z_scope.



Definition gz_cells_t (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    : list cell :=
  [CB 4 pad1
   ; c8 (if gz_next_live g then oa + gz_next g else nx); c8 (gz_pos g)
   ; c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g); c4 (gz_want g)
   ; c8 ia; c8 oa; c4 (gz_direct g)
   ; c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g)
   ; c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g)
   ; c4 (gz_level g); c4 (gz_strategy g)
   ; c4 (pick (negb (gz_rd g)) (gz_reset g) rs); c4 (pick (negb (gz_rd g)) (gz_finish g) fn)
   ; c8 (gz_skip g); c4 (gz_err g); CB 4 pad2; c8 ma
   ; c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)); c4 (gz_avail_in g)
   ; CB 12 zr1
   ; c8 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no)
   ; c4 (pick (gz_has_def g) (gz_avail_out g) ao); CB 76 zr2].
Lemma gz_cells_split : forall g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = c4 (gz_have g) :: gz_cells_t g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2.
Proof. reflexivity. Qed.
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

Local Lemma land7_mod8L : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.
Local Lemma land3_mod4L : forall p, 0 <= p -> p mod 4 = 0 -> Z.land p 3 = 0.
Proof. intros p H0 H4. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact H4. Qed.
 
Local Lemma swrap32_zextL : forall h, 0 <= h < 2 ^ 32 -> (bv_swrap 32 h mod 18446744073709551616) mod 4294967296 = h.
Proof.
  intros h Hh. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Local Lemma swrap32_congL : forall x y, x mod 4294967296 = y mod 4294967296 -> bv_swrap 32 x = bv_swrap 32 y.
Proof.
  intros x y E. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648.
  rewrite (Z.add_mod x), (Z.add_mod y) by lia. rewrite E. reflexivity.
Qed.
Local Lemma swrap32_smallL : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  rewrite Z.mod_small; [lia|]. split; [|]; Z.div_mod_to_equations; lia.
Qed.
Local Lemma swrap32_rangeL : forall x, - 2 ^ 31 <= bv_swrap 32 x < 2 ^ 31.
Proof.
  intros x. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648.
  pose proof (Z.mod_pos_bound (x + 2147483648) 4294967296 ltac:(lia)). lia.
Qed.
Local Lemma swrap32_bigL : forall x, 2 ^ 31 <= x < 2 ^ 32 -> bv_swrap 32 x = x - 2 ^ 32.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648 in *.
  rewrite <- (Z.mod_unique (x + 2147483648) 4294967296 1 (x - 2147483648)); [lia | left; lia | lia].
Qed.
 
Local Lemma sext_ltuL : forall (a len : Z) (w : word), 0 <= a < 2 ^ 32 -> 0 <= len < 2 ^ 32 ->
  bv_unsigned w mod 4294967296 = len -> w = Mem.sx32 w ->
  bv_ltu (Z_to_bv 64 (bv_swrap 32 a)) w = (a <? len).
Proof.
  intros a len w Ha Hl Hw Hx.
  assert (UW : bv_unsigned w = bv_swrap 32 len mod 18446744073709551616).
  { rewrite Hx at 1. unfold Mem.sx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
    f_equal. apply swrap32_congL. rewrite Hw. symmetry. apply Z.mod_small. lia. }
  unfold bv_ltu. rewrite UW, Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  change (2 ^ 64) with 18446744073709551616.
  destruct (Z.lt_ge_cases a (2 ^ 31)) as [A1 | A1]; destruct (Z.lt_ge_cases len (2 ^ 31)) as [L1 | L1].
  - rewrite (swrap32_smallL a), (swrap32_smallL len) by lia. rewrite !Z.mod_small by lia. reflexivity.
  - rewrite (swrap32_smallL a), (swrap32_bigL len) by lia.
    rewrite (Z.mod_small a) by lia.
    rewrite <- (Z.mod_unique (len - 2 ^ 32) 18446744073709551616 (-1) (len - 2 ^ 32 + 18446744073709551616))
      by (try left; lia).
    destruct (Z.ltb_spec a (len - 2 ^ 32 + 18446744073709551616)), (Z.ltb_spec a len); lia.
  - rewrite (swrap32_bigL a), (swrap32_smallL len) by lia.
    rewrite (Z.mod_small len) by lia.
    rewrite <- (Z.mod_unique (a - 2 ^ 32) 18446744073709551616 (-1) (a - 2 ^ 32 + 18446744073709551616))
      by (try left; lia).
    destruct (Z.ltb_spec (a - 2 ^ 32 + 18446744073709551616) len), (Z.ltb_spec a len); lia.
  - rewrite (swrap32_bigL a), (swrap32_bigL len) by lia.
    rewrite <- (Z.mod_unique (a - 2 ^ 32) 18446744073709551616 (-1) (a - 2 ^ 32 + 18446744073709551616))
      by (try left; lia).
    rewrite <- (Z.mod_unique (len - 2 ^ 32) 18446744073709551616 (-1) (len - 2 ^ 32 + 18446744073709551616))
      by (try left; lia).
    destruct (Z.ltb_spec (a - 2 ^ 32 + 18446744073709551616) (len - 2 ^ 32 + 18446744073709551616)),
      (Z.ltb_spec a len); lia.
Qed.



Lemma gz_load_entry : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p lo hv : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (ev hw0 : word),
  stk psegsUS m lo (bv_unsigned x2) -> lo <= bv_unsigned x2 - 64 -> mem_inv psegsUS m ->
  0 < p -> p mod 8 = 0 -> p + 248 <= lo ->
  rw_cells psegsUS m (p + 4) (gz_cells_t g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  164 <= bv_unsigned x4 -> 0 < errno_addr x4 -> errno_addr x4 mod 4 = 0 ->
  rw_cells psegsUS m (errno_addr x4) [C4 ev] ->
  (errno_addr x4 + 4 <= p \/ p + 248 <= errno_addr x4) ->
  (errno_addr x4 + 4 <= bv_unsigned x2 - 64 \/ bv_unsigned x2 <= errno_addr x4) ->
  bv_unsigned x13 = hv -> hv mod 4 = 0 -> rw_cells psegsUS m hv [C4 hw0] ->
  (hv + 4 <= p + 4 \/ p + 248 <= hv) -> (hv + 4 <= bv_unsigned x2 - 64 \/ bv_unsigned x2 <= hv) ->
  (hv + 4 <= errno_addr x4 \/ errno_addr x4 + 4 <= hv) ->
  (forall (m' : word -> option byte) (y5 y6 y7 y12 y13 y14 y15 y16 y17 : word),
     munch [(bv_unsigned x2 - 64, bv_unsigned x2); (p + 76, p + 80); (errno_addr x4, errno_addr x4 + 4); (hv, hv + 4)]
       m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned x2 + -64) ->
     (exists j1, rw_cells psegsUS m' (bv_unsigned x2 + -64) [CB 8 j1; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) ->
     rw_cells psegsUS m' (p + 4) (gz_cells_t (gz_set_again 0 g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     rw_cells psegsUS m' (errno_addr x4) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegsUS m' hv [C4 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x40))) (Z_to_bv 64 (bv_unsigned x2 + -64)) x3 x4
                          y5 y6 y7 (Z_to_bv 64 p) x13 (Z_to_bv 64 0) x11 y12 y13 y14 y15 y16 y17
                          (Z_to_bv 64 (errno_addr x4)) x12 x11 (Z_to_bv 64 (Z.b2z (0 <? bv_unsigned x11)))
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x64))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                       x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! AddrUS.f_gz_load)) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 p lo hv g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 ev hw0 ST LO MI P0 P8 PLO HC TP E0 E4
    EC EP ES H13 H4 HH HP HS HE K.
  pose proof (rw_cells_bound psegsUS _ _ _ HC) as [B0 B1]. unfold gz_cells_t in B1. cbn [cells_size csize c4 c8] in B1.
  unfold gz_cells_t, c4, c8 in HC.
  assert (L7 : Z.land p 7 = 0) by (apply land7_mod8L; lia).
   
  pose proof (bv_unsigned_in_range _ x13) as R13. unfold bv_modulus in R13. cbn [Z.of_N] in R13.
  assert (X13 : x13 = Z_to_bv 64 hv) by (apply bv_eq; rewrite unsigned_lit by lia; exact H13).
  assert (L3h : Z.land hv 3 = 0) by (apply land3_mod4L; lia).
  subst x13.
  assert (C64 : lo <= bv_unsigned x2 - Z.of_nat 64) by (change (Z.of_nat 64) with 64; lia).
  destruct (stk_carve psegsUS m lo (bv_unsigned x2) 64 ST C64) as [ST64 (junk & FRJ)].
  change (Z.of_nat 64) with 64 in ST64, FRJ.
  replace (bv_unsigned x2 - 64) with (bv_unsigned x2 + -64) in ST64, FRJ by lia.
  pose proof (rw_cells_split_CB psegsUS m (bv_unsigned x2 + -64) [] 64 junk [] [8; 8; 8; 8; 8; 8; 8; 8]%nat FRJ
                ltac:(reflexivity)) as FR.
  cbn [mk_CB_cells app] in FR. clear FRJ.
  pose proof (munch_refl [(bv_unsigned x2 - 64, bv_unsigned x2); (p + 76, p + 80); (errno_addr x4, errno_addr x4 + 4);
                          (hv, hv + 4)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_f_by B0' ltac:(lia).
   
  zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep.
  replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x40)))) with (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x40)))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
   
  pose proof (bv_unsigned_in_range _ x4) as R4. unfold bv_modulus in R4. cbn [Z.of_N] in R4.
  assert (EU : bv_unsigned (Z_to_bv 64 (bv_unsigned x4 + -164)) = bv_unsigned x4 + -164).
  { rewrite unsigned_lit; [reflexivity|]. lia. }
  zstep.
  br_f_by B2' ltac:(match type of B2' with ?T => idtac "B2" T end; lia).
   
  zstep. zstep.
  assert (L3e : Z.land (errno_addr x4) 3 = 0) by (apply land3_mod4L; lia).
  zstep. br_f_by B3' ltac:(exact (B3' L3e)).
  

  zstep. zstep.
  zstep. br_f_by B4' ltac:(match type of B4' with ?T => idtac "B4" T end; exact (B4' L3h)).
  rewrite L3h.
  zstep. zstep.
  eapply K; [exact MU | exact WM | exact MI | exact ST64 | eexists; exact FR | | exact EC | exact HH].
  unfold gz_cells_t, c4, c8. exact HC.
Qed.



Lemma gz_load_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p h len b : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  rw_cells psegsUS m (p + 4) (gz_cells_t g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  - 2 ^ 31 <= gz_fd g < 2 ^ 31 ->
  bv_unsigned x19 mod 4294967296 = len -> x19 = Mem.sx32 x19 -> bv_unsigned x20 = b -> 0 < b ->
  0 <= h <= len -> b + h < 2 ^ 64 ->
  (forall (y11 y12 : word),
     bv_unsigned y11 = b + h -> bv_unsigned y12 = Z.min (len - h) GzReadM.GZ_LOAD_MAX ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x98))) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) x9
                          (Z_to_bv 64 (gz_fd g)) y11 y12 x13 x14 x15 x16 x17 x18 x19 x20
                          (Z_to_bv 64 (Z.b2z (0 <? b))) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! AddrUS.f_tramp_sys_read)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) x9 (Z_to_bv 64 (bv_swrap 32 h)) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 (Z_to_bv 64 (Z.b2z (0 <? b))) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x64))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m F fc x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    p h len b g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC HF HL HX HB B0 HH HW K.
  pose proof (rw_cells_bound psegsUS _ _ _ HC) as [C0 C1]. unfold gz_cells_t in C1. cbn [cells_size csize c4 c8] in C1.
  unfold gz_cells_t, c4, c8 in HC.
  pose proof (bv_unsigned_in_range _ x19) as R19. unfold bv_modulus in R19. cbn [Z.of_N] in R19.
  assert (X20 : x20 = Z_to_bv 64 b) by (apply bv_eq; rewrite unsigned_lit; [exact HB | ]; subst b;
    pose proof (bv_unsigned_in_range _ x20) as R; unfold bv_modulus in R; cbn [Z.of_N] in R; lia).
  subst x20.
   
  assert (LEN32 : 0 <= len < 2 ^ 32) by (rewrite <- HL; apply Z.mod_pos_bound; lia).
  assert (HZ : (bv_swrap 32 h mod 18446744073709551616) mod 4294967296 = h) by (apply swrap32_zextL; lia).
  zstep. zstep. zstep. rewrite HZ. zstep.
  br_f_by B1' ltac:(lia).
   
  zstep. zstep. zstep.
  assert (E1 : (0 <? b) = true) by (apply Z.ltb_lt; lia).
  assert (E2 : (h + b <? 1) = false) by (apply Z.ltb_ge; lia).
  replace (Z.lxor (Z.b2z (0 <? b)) (Z.b2z (h + b <? 1))) with 1 by (rewrite E1, E2; reflexivity).
  br_f_by B5' ltac:(lia).
   
  zstep. zstep. zstep.
  assert (SW : bv_swrap 32 (bv_unsigned x19 - bv_swrap 32 h mod 18446744073709551616) = bv_swrap 32 (len - h)).
  { apply swrap32_congL. rewrite Zminus_mod, HZ, HL. rewrite (Zminus_mod len h).
    rewrite (Z.mod_small len), (Z.mod_small h) by lia. reflexivity. }
  rewrite SW.
  assert (FIN : forall a2v : Z, 0 <= a2v < 2 ^ 64 -> a2v = Z.min (len - h) GzReadM.GZ_LOAD_MAX ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) x9 (Z_to_bv 64 1073741824) (Z_to_bv 64 (h + b))
                          (Z_to_bv 64 a2v) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 b) (Z_to_bv 64 (Z.b2z (0 <? b)))
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x90))) fc None m (seg_rom psegsUS))).
  { intros a2v A2 A2E.
     
    zstep. rewrite (sx32_small (gz_fd g)) by lia. zstep.
    apply K; rewrite unsigned_lit by lia; lia. }
  destruct (Z.lt_ge_cases (len - h) (2 ^ 31)) as [CA | CB].
  - rewrite (swrap32_smallL (len - h)) by lia.
    destruct (Z.lt_ge_cases (len - h) 1073741824) as [D1 | D1].
    + br_t_by B6' ltac:(lia). apply FIN; [lia | unfold GzReadM.GZ_LOAD_MAX; lia].
    + br_f_by B6' ltac:(lia). zstep. apply FIN; [lia | unfold GzReadM.GZ_LOAD_MAX; lia].
  - rewrite (swrap32_bigL (len - h)) by lia.
    assert (MODB : (len - h - 2 ^ 32) mod 18446744073709551616 = len - h - 2 ^ 32 + 18446744073709551616).
    { symmetry. apply (Z.mod_unique _ _ (-1)); [left; lia | lia]. }
    br_f_by B6' ltac:(lia).
    zstep. apply FIN; [lia | unfold GzReadM.GZ_LOAD_MAX; lia].
Qed.



Lemma gz_load_epi : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x2 x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17 y18 y19 y20 y21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     r1 r8 r9 r18 r19 r20 r21 : word) (j1 : list byte),
  rw_cells psegsUS m (bv_unsigned x2) [CB 8 j1; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
  Q (MS (mkR r1 (Z_to_bv 64 (bv_unsigned x2 + 64)) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 r18 r19 r20 r21
           x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (ret_pc r1) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17 y18 y19 y20 y21 x22 x23 x24 x25
                       x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x104))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m F fc y1 x2 x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17 y18 y19 y20 y21 x22 x23 x24 x25 x26 x27 x28
    x29 x30 x31 r1 r8 r9 r18 r19 r20 r21 j1 FR HQ.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. exact HQ.
Qed.



Lemma gz_load_after : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p hv r h len : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  rw_cells psegsUS m (p + 4) (gz_cells_t g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  0 < p -> p + 248 <= hv \/ hv + 4 <= p + 4 ->
  rw_cells psegsUS m hv [C4 (Z_to_bv 64 (bv_swrap 32 h))] -> 0 <= hv -> hv + 4 < 2 ^ 64 ->
  bv_unsigned x19 mod 4294967296 = len -> x19 = Mem.sx32 x19 ->
  - 1 <= r -> r <= GzReadM.GZ_LOAD_MAX -> 0 <= h -> h + r <= len -> len < 2 ^ 32 -> mem_inv psegsUS m ->
  (forall m' : word -> option byte, 0 < r -> h + r < len ->
     munch [(hv, hv + 4)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' hv [C4 (Z_to_bv 64 (bv_swrap 32 (h + r)))] ->
     rw_cells psegsUS m' (p + 4) (gz_cells_t g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     forall y11, evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 hv) (Z_to_bv 64 (bv_swrap 32 (h + r))) y11 x12
                          x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x64))) fc None m' (seg_rom psegsUS))) ->
  (forall m' : word -> option byte, 0 < r -> len <= h + r ->
     munch [(hv, hv + 4)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' hv [C4 (Z_to_bv 64 (bv_swrap 32 (h + r)))] ->
     rw_cells psegsUS m' (p + 4) (gz_cells_t g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     forall y11, evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 hv) (Z_to_bv 64 0) y11 x12
                          x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x104))) fc None m' (seg_rom psegsUS))) ->
  (forall m' : word -> option byte, r = 0 ->
     munch [(p + 88, p + 92)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' hv [C4 (Z_to_bv 64 (bv_swrap 32 h))] ->
     rw_cells psegsUS m' (p + 4) (gz_cells_t (gz_set_eof 1 g) pa ma ia oa nx st jk hw (if gz_rd g then ef else 1) rs fn ni no ao
                              pad1 pad2 zr1 zr2) ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 hv) (Z_to_bv 64 0) (Z_to_bv 64 1) x12
                          x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x104))) fc None m' (seg_rom psegsUS))) ->
  (r < 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 hv) (Z_to_bv 64 r) (Z_to_bv 64 r) x12
                          x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0xcc))) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 hv) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x98))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m F fc x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 p hv r h len g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC P0 AP HH H0 H64 HL HX R1 RM
    HN HR LEN MI KL KF KE KN.
  unfold GzReadM.GZ_LOAD_MAX in RM.
  pose proof (rw_cells_bound psegsUS _ _ _ HC) as [C0 C1]. unfold gz_cells_t in C1. cbn [cells_size csize c4 c8] in C1.
  unfold gz_cells_t, c4, c8 in HC.
  assert (SR : bv_swrap 32 (r mod 18446744073709551616 + 0) = r).
  { rewrite (swrap32_congL _ r); [apply swrap32_smallL; lia |].
    rewrite Z.add_0_r. apply Z.mod_mod_divide. exists 4294967296. reflexivity. }
  pose proof (munch_refl [(hv, hv + 4)] m) as MU. pose proof (munch_refl [(p + 88, p + 92)] m) as MUe.
  pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. rewrite SR. zstep.
  destruct (Z.le_gt_cases r 0) as [RN | RP].
  - br_t_by B1' ltac:(lia).
     
    zstep.
    destruct (Z.lt_ge_cases r 0) as [RL | RZ].
    + br_t_by B2' ltac:(lia). apply KN. exact RL.
    + br_f_by B2' ltac:(lia).
       
      clear MU KL KF KN.
      zstep. zstep. zstep. zstep.
      eapply KE; [lia | exact MUe | exact WM | exact MI | exact HH |].
      unfold gz_cells_t, c4, c8 in *. change (gz_rd (gz_set_eof 1 g)) with (gz_rd g).
      revert HC. destruct (gz_rd g); cbn [pick]; intros HC; exact HC.
  - br_f_by B1' ltac:(lia).
    clear MUe KE KN.
     
    zstep. rewrite (sx32_small (bv_swrap 32 h)) by (pose proof (swrap32_rangeL h); lia).
    zstep.
    assert (SA : bv_swrap 32 (bv_swrap 32 h mod 18446744073709551616 + r) = bv_swrap 32 (h + r)).
    { apply swrap32_congL. rewrite Z.add_mod by lia. rewrite swrap32_zextL by lia.
      rewrite (Z.add_mod h r) by lia. rewrite (Z.mod_small h) by lia. reflexivity. }
    rewrite SA. zstep. zstep.
    rewrite (sext_ltuL (h + r) len x19) by first [exact HX | exact HL | lia].
    destruct (Z.lt_ge_cases (h + r) len) as [LT | GE].
    + br_t_by B3' ltac:(lia).
      eapply KL; [lia | lia | exact MU | exact WM | exact MI | exact HH | exact HC].
    + br_f_by B3' ltac:(lia).
       
      zstep. zstep.
      eapply KF; [lia | lia | exact MU | exact WM | exact MI | exact HH | exact HC].
Qed.



Lemma gz_load_errno : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p hv h e : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  rw_cells psegsUS m (p + 4) (gz_cells_t g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) -> 0 < p ->
  rw_cells psegsUS m hv [C4 (Z_to_bv 64 (bv_swrap 32 h))] -> 0 <= h < 2 ^ 32 -> (p + 248 <= hv \/ hv + 4 <= p + 4) ->
  164 <= bv_unsigned x4 -> rw_cells psegsUS m (errno_addr x4) [C4 (Z_to_bv 64 e)] -> - 2 ^ 31 <= e < 2 ^ 31 ->
  (errno_addr x4 + 4 <= p \/ p + 248 <= errno_addr x4) -> mem_inv psegsUS m ->
  (e <> 11 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 hv) (Z_to_bv 64 e) (Z_to_bv 64 11) x12
                          x13 x14 x15 x16 x17 (Z_to_bv 64 (errno_addr x4)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
                          x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0xec))) fc None m (seg_rom psegsUS))) ->
  (forall m' : word -> option byte, e = 11 -> h <> 0 ->
     munch [(p + 76, p + 80)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 4) (gz_cells_t (gz_set_again 1 g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 hv) (Z_to_bv 64 0) (Z_to_bv 64 11)
                          x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (errno_addr x4)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                          x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x104))) fc None m' (seg_rom psegsUS))) ->
  (forall m' : word -> option byte, e = 11 -> h = 0 ->
     munch [(p + 76, p + 80)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 4) (gz_cells_t (gz_set_again 1 g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 hv) (Z_to_bv 64 11) (Z_to_bv 64 11) x12
                          x13 x14 x15 x16 x17 (Z_to_bv 64 (errno_addr x4)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
                          x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0xec))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 hv) x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 (errno_addr x4)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0xcc))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m F fc x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    x31 p hv h e g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC P0 HH HR AP TP EC ER EP MI KS0 KR KS1.
  pose proof (rw_cells_bound psegsUS _ _ _ HC) as [C0 C1]. unfold gz_cells_t in C1. cbn [cells_size csize c4 c8] in C1.
  unfold gz_cells_t, c4, c8 in HC.
  pose proof (bv_unsigned_in_range _ x4) as R4. unfold bv_modulus in R4. cbn [Z.of_N] in R4.
  assert (EU : bv_unsigned (Z_to_bv 64 (bv_unsigned x4 + -164)) = bv_unsigned x4 + -164)
    by (rewrite unsigned_lit; [reflexivity | lia]).
  pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. rewrite (sx32_small e) by lia. zstep. zstep.
  destruct (Z.eq_dec e 11) as [E11 | N11].
  - br_f_by B1' ltac:(match type of B1' with ?T => idtac "B1" T end; lia).
    subst e.
     
    zstep. zstep. zstep. rewrite (sx32_small (bv_swrap 32 h)) by (pose proof (swrap32_rangeL h); lia). zstep.
    destruct (Z.eq_dec h 0) as [H0 | H0].
    + subst h. change (bv_swrap 32 0) with 0 in *.
      br_f_by B2' ltac:(lia).
       
      zstep. rewrite (sx32_small 11) by lia.
      eapply KS1; [reflexivity | reflexivity | exact MU | exact WM | exact MI |].
      unfold gz_cells_t, c4, c8. exact HC.
    + assert (SH : bv_swrap 32 h mod 18446744073709551616 <> 0).
      { destruct (Z.lt_ge_cases h (2 ^ 31)).
        - rewrite swrap32_smallL by lia. rewrite Z.mod_small by lia. exact H0.
        - rewrite swrap32_bigL by lia.
          rewrite <- (Z.mod_unique (h - 2 ^ 32) 18446744073709551616 (-1) (h - 2 ^ 32 + 18446744073709551616))
            by (try left; lia). lia. }
      br_t_by B2' ltac:(match type of B2' with ?T => idtac "B2" T end; lia).
       
      zstep. zstep.
      eapply KR; [reflexivity | exact H0 | exact MU | exact WM | exact MI |].
      unfold gz_cells_t, c4, c8. exact HC.
  - br_t_by B1' ltac:(lia).
    apply KS0. exact N11.
Qed.
