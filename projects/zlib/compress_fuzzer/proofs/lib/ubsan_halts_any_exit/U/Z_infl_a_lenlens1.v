                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Z_infl_pure Z_infl_pure2 Zh_kit Z_ukit Z_infl_iface Z_infl_c_pure Z_infl_c_tab Z_infl_t_iface Z_itab_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeT ZProg ZIface InflateState InflateArms Inflate Inftrees ItableModel RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_LENLENS1 RefInflateA_LENLENS2 RefInflateSafeOK RefInflateSafeOK2 RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import SysStep StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview.
From Stdlib Require Import ZArith.Zbitwise.
(* kr_t_Z_infl_a_lenlens1: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Lemma order_rd : forall m i a, mem_inv usegs m -> 0 <= i < 19 -> a = wa (Z_ORDER + 2 * i) ->
  ov_read_bytes usegs m a 2 = Some (le2 (wz (arr_get order_a i))).
Proof.
  intros m i a Hm Hi Ha.
  assert (HB : bytes_at usegs m Z_ORDER (u16s (av16 order_a 19))).
  { apply ro_bytes_at; [exact Hm | unfold Z_ORDER; lia | unfold Z_ORDER; rewrite u16s_length, av16_length; cbn; lia | apply ro_bytes_b_sound; vm_compute; reflexivity]. }
  assert (Hl : length (u16s (av16 order_a 19)) = 38%nat) by (rewrite u16s_length, av16_length; reflexivity).
  pose proof (av16_nth order_a 19 i ltac:(lia)) as Hn.
  rewrite Ha.
  rewrite (bytes_at_read usegs m Z_ORDER (u16s (av16 order_a 19)) (2 * i) 2 HB ltac:(lia) ltac:(rewrite Hl; lia)).
  replace (Z.to_nat (2 * i)) with (2 * Z.to_nat i)%nat by lia.
  destruct (u16s_split _ _ _ Hn) as (pre & post & E & Hpre & Eu & Hlu).
  rewrite Eu, <- Hlu, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
  replace 2%nat with (length (le2 (wz (arr_get order_a i)))) by (rewrite length_le2; reflexivity).
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. reflexivity.
Qed.

Lemma wz_m19 : wz (-19) = wz 18446744073709551597.
Proof. apply Z_to_bv_eqm. reflexivity. Qed.

Lemma sx32_ll : forall b : Z, 0 <= b <= 19 -> sx32 (wz b) = wz b.
Proof. intros b Hb. unfold sx32. rewrite (unsigned_lit b) by lia. rewrite swrap32_small by lia. reflexivity. Qed.

Lemma wz_negn : forall b : Z, 0 <= b <= 19 ->
  wz (bv_swrap 32 (0 - bv_unsigned (sx32 (wz b)))) = wz (18446744073709551616 - b).
Proof.
  intros b Hb. rewrite (sx32_ll b Hb), (unsigned_lit b) by lia. rewrite swrap32_small by lia.
  apply Z_to_bv_eqm. lia.
Qed.

Lemma wz_h17 : forall a : Z, 0 <= a < 2^31 ->
  wz (Z.shiftr (Z.land (Z.shiftl a 32) 18446744073709551615) 31) = wz (2 * a).
Proof.
  intros a Ha. f_equal. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  replace 18446744073709551615 with (Z.ones 64) by (rewrite Z.ones_equiv; reflexivity). rewrite Z.land_ones by lia.
  rewrite Z.mod_small by (split; lia). lia.
Qed.

Lemma ll_cond : forall a b : Z, 0 <= a < b -> b <= 19 -> bv_ltu (wz a) (sx32 (wz b)) = true.
Proof.
  intros a b Ha Hb.
  assert (Hs : sx32 (wz b) = wz b) by (unfold sx32; rewrite (unsigned_lit b) by lia; rewrite swrap32_small by lia; reflexivity).
  rewrite Hs. unfold bv_ltu. rewrite (unsigned_lit a) by lia. rewrite (unsigned_lit b) by lia. apply Z.ltb_lt. lia.
Qed.

Lemma ll_cond3 : forall a : Z, 0 <= a <= 19 -> bv_ltu (wz 19) (wz a) = false.
Proof.
  intros a Ha. unfold bv_ltu. rewrite (unsigned_lit 19) by lia. rewrite (unsigned_lit a) by lia.
  apply Bool.not_true_is_false. intro H. apply Z.ltb_lt in H. lia.
Qed.

Lemma ll_arm_entry : forall X s c r x26 x12 ms,
  ILOOP X (mkW s c r) PC_LENLENS x26 x12 ms -> 0 <= is_have s <= 19 ->
  evt usegs (fun ms' => exists q, ILOOPh X (mkW s c r) PC_LENLENS_E q ms' /\ h17 q = wz (is_have s) /\ h14 q = wz (il_NI (ix_L X) + ir_next r)
                                  /\ h12 q = wz (ir_have r) /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h11 q = wz (ix_flush X) /\ h13 q = wz (il_S (ix_L X))
                                  /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)) ms.
Proof.
  intros X s c r x26 x12 ms HI Hh.
  unfold ILOOP in HI. destruct HI as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HM).
  pose proof HM as HM2.
  unfold IMEM, IMEMg in HM2. destruct HM2 as (HF & HSTK & HREP & HIN & HOUT & HMI & HMU & HWM).
  destruct HREP as (_ & HST).
  pose proof (ist_A _ _ _ HST) as HA.
  unfold isA, isA_cells in HA.
  repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 129556) _ _ _ _) => fail | _ => zstep end).
  apply evt_done. eexists. split.
  - eapply ILOOPh_intro.
    all: try reflexivity.
    all: try exact HM.
    all: try reflexivity.
  - cbn [h17 h14 h12 h9 h11 h13 h18 h22 w_s w_r w_c].
    repeat split.
    all: first [apply sx32_ll; exact Hh | reflexivity].
Qed.

Definition PC_LL1_H : Z := 0x1fa48.
Definition PC_LL1_B : Z := 0x1fa80.
Definition PC_LL2 : Z := 0x1fae8.

Definition ll1_Q (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  h10 q = wz Z_ORDER /\ h11 q = wz (is_ncode s) /\ h13 q = wz 18446744073709551597 /\ h15 q = wz (is_have s + 1) /\ h16 q = wz (18446744073709551616 - is_ncode s)
  /\ h17 q = wz (2 * is_have s) /\ h14 q = wz (il_NI (ix_L X) + ir_next r) /\ h12 q = wz (ir_have r)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r).



Lemma ll_entry : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_LENLENS_E q ms ->
  h17 q = wz (is_have s) -> h14 q = wz (il_NI (ix_L X) + ir_next r) -> h12 q = wz (ir_have r) ->
  h9 q = wz (il_NO (ix_L X) + ir_put r) -> h18 q = wz (ir_bits r) -> h22 q = wz (ir_hold r) ->
  0 <= is_have s < is_ncode s -> is_ncode s <= 19 ->
  evt usegs (fun ms' => exists q', ILOOPh X (mkW s c r) PC_LL1_H q' ms' /\ ll1_Q X s r q') ms.
Proof.
  intros X s c r q ms HI E17 E14 E12 E9 E18 E22 Hlo Hhi.
  unfold ILOOPh in HI. destruct HI as (m & -> & HM).
  pose proof HM as HM2.
  unfold IMEM, IMEMg in HM2. destruct HM2 as (HF & HSTK & HREP & HIN & HOUT & HMI & HMU & HWM).
  destruct HREP as (_ & HST).
  pose proof (ist_A _ _ _ HST) as HA.
  unfold isA, isA_cells in HA.
  repeat zstep.
  rewrite E17, (ll_cond (is_have s) (is_ncode s) Hlo Hhi).
  cbn [negb].
  repeat zstep.
  rewrite (ll_cond3 (is_have s) ltac:(lia)).
  repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 129608) _ _ _ _) => fail | _ => zstep end).
  apply evt_done. eexists. split.
  - eapply ILOOPh_intro.
    all: try reflexivity.
    all: try exact HM.
    all: exact I.
  - unfold ll1_Q. cbn. repeat split; try reflexivity.
    all: try (apply sx32_ll; lia).
    all: try (apply wz_m19; reflexivity).
    all: try (apply wz_negn; lia).
    all: try (apply wz_h17; lia).
    all: try assumption.
    all: exact I.
Qed.

Definition PC_LL1_DRY : Z := 0x216b8.



Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok usegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.





Definition LL2Q (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  h17 q = wz (is_have s) /\ h14 q = wz (il_NI (ix_L X) + ir_next r) /\ h12 q = wz (ir_have r) /\ h10 q = wz Z_ORDER
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r).

Local Ltac close_ll j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM EV :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK | exact ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| unfold ilens, u16arr; inorm; rewrite ?EV; exact Gl| exact Gw| exact Gc| exact Gwin
                        | unfold iarrs in *; inorm; rewrite ?arr_len_set; exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].



Definition LL1POST (X : ictx) (res : ares unit) : machine_state -> Prop :=
  match res with
  | ARun _ w1 => fun ms' => (exists q, ILOOPh X w1 PC_LL2 q ms' /\ LL2Q X (w_s w1) (w_r w1) q)
                            /\ PATI X w1 /\ 0 <= is_have (w_s w1) <= 19 /\ is_mode (w_s w1) = LENLENS
  | ALeave w' => fun ms' => ILEAVE X w' ms' /\ PATI X w'
  | ARet _ _ => fun _ => False
  end.

Lemma ll_swrap_neg : forall h, 0 <= h < 19 -> bv_swrap 32 (18446744073709551597 + (h + 1)) = h - 18.
Proof.
  intros h Hh. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. lia.
Qed.

Lemma ll_lb_neq : forall h, 0 <= h < 19 ->
  bv_eqb (wz (bv_swrap 32 (bv_unsigned (wz 18446744073709551597) + bv_unsigned (wz (h + 1))))) (wz 1) = false.
Proof.
  intros h Hh. rewrite (unsigned_lit 18446744073709551597) by lia. rewrite (unsigned_lit (h + 1)) by lia.
  rewrite ll_swrap_neg by lia. unfold bv_eqb. rewrite (unsigned_lit 1) by lia.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply Z.eqb_neq. lia.
Qed.

Lemma ll_ord_bound : forall h, 0 <= h < 19 ->
  bv_ltu (wz (Z.lxor (bv_unsigned (wz Z_ORDER)) 18446744073709551615)) (wz (2 * h)) = false.
Proof.
  intros h Hh. unfold Z_ORDER. rewrite (unsigned_lit 75164) by lia.
  replace (Z.lxor 75164 18446744073709551615) with 18446744073709476451 by reflexivity.
  unfold bv_ltu. rewrite (unsigned_lit 18446744073709476451) by lia. rewrite (unsigned_lit (2 * h)) by lia.
  apply Bool.not_true_is_false. intro H. apply Z.ltb_lt in H. lia.
Qed.

Lemma u16arr_frame' : forall m A ws a bs, u16arr usegs m A ws -> 0 <= a ->
  a + Z.of_nat (length bs) <= A -> a + Z.of_nat (length bs) <= 2^64 ->
  u16arr usegs (write_to_mem m (wa a) bs) A ws.
Proof.
  intros m A ws a bs H Ha Hd Hl. unfold u16arr in *.
  exact (u8arr_frame usegs m A (u16s ws) a bs H Ha Hl (or_intror Hd)).
Qed.

Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  let tgt := zh_tgt in
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ lazymatch tgt with (?A, ?sT, ?kz) =>
                zh_ins Wq A sT
                  ltac:(fun I => apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU;
                                 [ | exact (zins_store Wq A sT kz n I (@eq_refl bool true)) ])
                  ltac:(fail)
              end
            | zh_munch_sc Wq mq m a bs Ha Hl MU
            | apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; tslia ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk fact" STq ]
  | HLq : u16arr usegs m ?A ?ws |- _ =>
      apply (u16arr_frame' m A ws a bs HLq) in HLq; [ | first [lia | fail 100 "HLa1" a] | first [ lia | (try rewrite ?length_le4 in *; lia) | fail 100 "HLa2" a A bs] | first [lia | fail 100 "HLa3" a]]
  end.

Ltac footprint_after_store segs m a bs ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write Wq mq m a bs) in MU; [ | lia | simpl_sizes; slia | cbn [inside]; first [ k1_inside | simpl_sizes; slia ] ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write segs m loq hiq a bs) in STq; [ | lia | simpl_sizes; slia ]
            | fail 100 "cannot transport stk fact" STq ]
  | HLq : u16arr usegs m ?A ?ws |- _ =>
      apply (u16arr_frame' m A ws a bs HLq) in HLq; [ | first [(rewrite ?length_le4; lia)|fail 100 "HLs1" a A] | first [(rewrite ?length_le4; lia)|fail 100 "HLs2" a A] | first [(rewrite ?length_le4; lia)|fail 100 "HLs3" a A bs]  ]
  | FRh : rw_cells usegs m ?A ?cs |- _ =>
      apply (rw_cells_frame m A cs a bs) in FRh; [ | lia | lia | first [ left; lia | right; lia ] ]
  end.

Lemma ll_frame120 : forall X r retw j0 j m,
  rw_cells usegs m (bv_unsigned (ix_sp X) + -256) (iframe_cells X r retw j0 j) ->
  ov_read_bytes usegs m (wz (bv_unsigned (ix_sp X) + -136)) 8 = Some (le8 (wz (Z.lxor (il_As (ix_L X) + 168) 18446744073709551615))).
Proof.
  intros X r retw j0 j m H.
  pose proof (rw_cells_read_at usegs m _ _ 120%nat (C8 (wz (Z.lxor (il_As (ix_L X) + 168) 18446744073709551615))) 8 (wz (bv_unsigned (ix_sp X) + -136)) H ltac:(cbn [iframe_cells cell_at]; reflexivity) ltac:(reflexivity) ltac:(unfold wa; f_equal; lia)) as R.
  cbn [cbytes] in R. exact R.
Qed.

Lemma lxor_M : forall a, 0 <= a < 2^64 -> Z.lxor a 18446744073709551615 = 18446744073709551615 - a.
Proof.
  intros a Ha.
  pose proof (Z.add_lxor_2land a 18446744073709551615) as E.
  assert (H : Z.land a 18446744073709551615 = a).
  { replace 18446744073709551615 with (Z.ones 64) by (rewrite Z.ones_equiv; reflexivity). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite H in E. lia.
Qed.

Lemma zx16_rng : forall x, 0 <= bv_unsigned (zx16 x) < 65536.
Proof.
  intro x. unfold zx16. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. lia.
Qed.

Lemma ll_lens_bnd : forall a x, 0 <= a < 2^63 ->
  bv_ltu (wz (Z.lxor a 18446744073709551615)) (wz (Z.shiftl (bv_unsigned (zx16 x)) 1)) = false.
Proof.
  intros a x Ha. pose proof (zx16_rng x) as Hv. rewrite lxor_M by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  unfold bv_ltu. rewrite (unsigned_lit (18446744073709551615 - a)) by lia.
  rewrite (unsigned_lit (bv_unsigned (zx16 x) * 2 ^ 1)) by lia.
  apply Bool.not_true_is_false. intro H. apply Z.ltb_lt in H. lia.
Qed.

Lemma ll_frame_wz : forall X r retw j0 j m (e : Z) (k : nat) (c : cell) (n : nat),
  rw_cells usegs m (bv_unsigned (ix_sp X) + -256) (iframe_cells X r retw j0 j) ->
  e = bv_unsigned (ix_sp X) + -256 + Z.of_nat k -> cell_at (iframe_cells X r retw j0 j) k = Some c ->
  n = csize c -> ov_read_bytes usegs m (wz e) n = Some (cbytes c).
Proof.
  intros X r retw j0 j m e k c n H He Hc Hn. subst e n.
  exact (rw_cells_read_at usegs m _ _ k c (csize c) (wz (bv_unsigned (ix_sp X) + -256 + Z.of_nat k)) H Hc eq_refl ltac:(unfold wa; f_equal; lia)).
Qed.

Lemma zx16_ord : forall o, 0 <= o < 65536 -> bv_unsigned (zx16 (wz o)) = o.
Proof.
  intros o Ho. rewrite zx16_small by lia. rewrite (unsigned_lit o) by lia. reflexivity.
Qed.

Lemma store_lens_ok : forall m L x ws, u16arr usegs m (L + 168) ws -> length ws = 320%nat -> 0 <= x < 320 ->
  store_ok usegs m (wz (L + 168 + Z.shiftl (bv_unsigned (zx16 (wz x))) 1)) 2 = true.
Proof.
  intros m L x ws H Hl Hx. rewrite zx16_ord by lia. rewrite Z.shiftl_mul_pow2 by lia.
  replace (L + 168 + x * 2 ^ 1) with (L + 168 + 2 * x) by lia.
  pose proof (u16arr_store_ok usegs m (L + 168) ws x (wa (L + 168 + 2 * x)) H ltac:(rewrite Hl; lia) eq_refl) as SO.
  assert (E : wz (L + 168 + 2 * x) = wa (L + 168 + 2 * x)) by (unfold wa; reflexivity).
  rewrite E. exact SO.
Qed.

Lemma ll_exit_cond : forall n h, 0 <= h < n -> n <= 19 ->
  bv_eqb (wz (bv_swrap 32 (bv_unsigned (wz (18446744073709551616 - n)) + (h + 2)))) (wz 1) = (h + 1 =? n).
Proof.
  intros n h Hh Hn.
  rewrite (unsigned_lit (18446744073709551616 - n)) by lia.
  assert (E : bv_swrap 32 (18446744073709551616 - n + (h + 2)) = h + 2 - n)
    by (unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; lia).
  rewrite E. unfold bv_eqb. rewrite (unsigned_lit 1) by lia.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  destruct (Z.eqb_spec (h + 1) n) as [H|H].
  - apply Z.eqb_eq. lia.
  - apply Z.eqb_neq. lia.
Qed.

Lemma ll_model : forall k s c r, is_have s < is_ncode s -> 3 <= ir_bits r ->
  lenlens_while1 (S k) (mkW s c r) = lenlens_while1 k (mkW (ll_s s (ir_hold r)) c (ll_r r)).
Proof.
  intros k s c r H1 H2. rewrite lenlens_while1_S. replace (is_have s <? is_ncode s) with true by (symmetry; apply Z.ltb_lt; lia).
  unfold NEEDBITS. rewrite NEEDBITS_k_done by lia. reflexivity.
Qed.

Lemma ll_model_end : forall k s c r, is_ncode s <= is_have s -> lenlens_while1 k (mkW s c r) = ARun tt (mkW s c r).
Proof.
  intros k s c r H. destruct k as [|k]; [reflexivity|].
  rewrite lenlens_while1_S. replace (is_have s <? is_ncode s) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma ll_pati : forall X s c r h, PATI X (mkW s c r) -> is_mode s = LENLENS -> PATI X (mkW (ll_s s h) c (ll_r r)).
Proof.
  intros X s c r h HP Hm.
  pose proof HP as HP0. destruct HP0 as (P1 & P2 & P3 & P4 & _).
  eapply PATI_step with (s := s) (c := c) (r := r); [exact HP | reflexivity | reflexivity | reflexivity | | | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | | ].
  - destruct P4 as [P4|(P4 & P5 & _)]; [exact P4|]. rewrite Hm in P5. exfalso. destruct P5 as [P5|P5]; discriminate P5.
  - cbn [ll_s]. unfold iset_have, iset_lens. cbn. rewrite Hm. unfold LENLENS, FLAGS, HCRC. lia.
  - cbn. rewrite Hm. reflexivity.
  - unfold ISR in *. cbn. destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HI & _). exact HI.
  - intros HB. exact HB.
Qed.

Lemma ll1_head : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_LL1_H q ms -> ll1_Q X s r q -> ix_ok X -> DREGS c r -> (forall i, 0 <= arr_get (ic_input c) i < 256) -> PATI X (mkW s c r) ->
  evt usegs (NBJq X s c r 3 PC_LL1_B (fun r1 q1 => ll1_Q X s r1 q1)) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS Rin HP.
  unfold ll1_Q in HQ. cbn [h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30 h31] in HQ.
  destruct HQ as (E10 & E11 & E13 & E15 & E16 & E17 & E14 & E12 & E9 & E18 & E22).
  subst x10 x11 x13 x15 x16 x17 x14 x12 x9 x18 x22.
  destruct HL as (m & -> & HMEM).
  pose proof HMEM as HM2. unfold IMEM, IMEMg in HM2. destruct HM2 as (HF & _ & _ & IN & _ & MI & _).
  unfold iframe in HF. destruct HF as (j0 & j & FRh). unfold iin in IN. cbn [w_s w_c w_r] in IN, FRh.
  destruct HREGS as (Rn & Rh & Rnh & RB & RH).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in Pin, Pin1.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  ix_open XO. destruct XNi as (XNi1 & XNi2 & XNi3).
  unfold PC_LL1_H.
  zstep. zstep. cbn [h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30 h31].
  destruct (bv_ltu (wz 2) (wz (ir_bits r))) eqn:Hb.
  - assert (Hb3 : 3 <= ir_bits r).
    { unfold bv_ltu in Hb. rewrite (unsigned_lit 2) in Hb by lia. rewrite (unsigned_lit (ir_bits r)) in Hb by lia. apply Z.ltb_lt in Hb. lia. }
    cbn [negb].
    repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 129664) _ _ _ _) => fail | _ => zstep end).
    apply evt_done. left. eexists r, _. split; [|split; [|split]].
    + apply nb_enough. lia.
    + left. split; [reflexivity| lia].
    + eapply ILOOPh_intro; try reflexivity. exact HMEM.
    + unfold ll1_Q. cbn [h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30 h31]. repeat split; reflexivity.
  - assert (Hb2 : ir_bits r <= 2).
    { unfold bv_ltu in Hb. rewrite (unsigned_lit 2) in Hb by lia. rewrite (unsigned_lit (ir_bits r)) in Hb by lia. apply Z.ltb_ge in Hb. lia. }
    zstep. cbn [h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30 h31].
    destruct (Z.eq_dec (ir_have r) 0) as [H0|H0].
    + replace (bv_eqb (wz (ir_have r)) (wz 0)) with true by (rewrite H0; reflexivity).
      cbn [negb].
      repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 137148) _ _ _ _) => fail | _ => zstep end).
      pose proof (ll_frame_wz _ _ _ _ _ _ (bv_unsigned (ix_sp X) + -192) 64%nat _ 8%nat FRh ltac:(lia) ltac:(cbn [iframe_cells cell_at]; reflexivity) ltac:(reflexivity)) as RD1.
      pose proof (ll_frame_wz _ _ _ _ _ _ (bv_unsigned (ix_sp X) + -120) 136%nat _ 8%nat FRh ltac:(lia) ltac:(cbn [iframe_cells cell_at]; reflexivity) ltac:(reflexivity)) as RD2.
      cbn [cbytes] in RD1, RD2.
      repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 137160) _ _ _ _) => fail | _ => zstep end).
      apply evt_done. right. exists r. split; [|split].
      * apply nb_dry; lia.
      * left. reflexivity.
      * eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
    + assert (H1 : ir_have r = 1) by lia.
      replace (bv_eqb (wz (ir_have r)) (wz 0)) with false.
      2:{ symmetry. unfold bv_eqb. rewrite (unsigned_lit (ir_have r)) by lia. rewrite (unsigned_lit 0) by lia. apply Z.eqb_neq. lia. }
      cbn [negb].
      zstep. zstep. zstep. cbn [h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30 h31].
      assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
      replace (bv_ltu (wz (il_NI (ix_L X) + ir_next r + 1)) (wz 2)) with false.
      2:{ symmetry. unfold bv_ltu.
          rewrite (unsigned_lit (il_NI (ix_L X) + ir_next r + 1)) by lia. rewrite (unsigned_lit 2) by lia. apply Z.ltb_ge. lia. }
      cbn [negb].
      pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
      repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 129664) _ _ _ _) => fail | _ => zstep end).
      apply evt_done. left. eexists (pullr c r), _. split; [|split; [|split]].
      * apply nb_pull_ok; lia.
      * right. split; [reflexivity| lia].
      * eapply ILOOPh_intro; try reflexivity. exact HMEM.
      * unfold ll1_Q. cbn [h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30 h31].
        pose proof (Rin (ir_next r)) as RBy.
        pullr_rw c r.
        rewrite ?lor8_small by lia. rewrite <- ?Pin. rewrite ?pull_shift by lia.
        repeat split; ireg.
Qed.

Lemma ll1_body : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_LL1_B q ms -> ll1_Q X s r q -> ix_ok X -> DREGS c r -> (forall i, 0 <= arr_get (ic_input c) i < 256) ->
  PATI X (mkW s c r) -> is_mode s = LENLENS ->
  arr_len (is_lens s) = 320 -> 0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> 3 <= ir_bits r ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt usegs (fun ms' => exists q',
     if is_have s + 1 =? is_ncode s
     then ILOOPh X (mkW (ll_s s (ir_hold r)) c (ll_r r)) PC_LL2 q' ms' /\ LL2Q X (ll_s s (ir_hold r)) (ll_r r) q'
     else ILOOPh X (mkW (ll_s s (ir_hold r)) c (ll_r r)) PC_LL1_H q' ms' /\ ll1_Q X (ll_s s (ir_hold r)) (ll_r r) q') ms.
Proof.
  intros X s c r q ms HI Hq Hok Hd Hin Hp Hm Hl Hlt Hnc Hb3 Hput.
  destruct Hq as (Hq10 & Hq11 & Hq13 & Hq15 & Hq16 & Hq17 & Hq14 & Hq12 & Hq9 & Hq18 & Hq22).
  unfold DREGS in Hd. destruct Hd as (Hd1 & Hd2 & Hd3 & Hd4 & Hd5).
  destruct (xo_stack X Hok) as (XS1 & XS2 & XS3 & XS4 & XS5).
  destruct (xo_state X Hok) as (XT1 & XT2).
  ix_open Hok. pose proof (xo_is _ Hok) as XIS. pose proof (xo_os _ Hok) as XOS. unfold apart in XIS, XOS.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof Hp as (_ & _ & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r] in Pwin.
  assert (Ev : wrap16 (BITSv (ir_hold r) 3) = BITSv (ir_hold r) 3).
  { unfold wrap16, BITSv, OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z.InflateFast.zmask, wrap32.
    change (Z.land (Z.shiftl 1 3 - 1) 4294967295) with 7.
    change 65535 with (Z.ones 16). change 7 with (Z.ones 3).
    generalize (Z.land (ir_hold r) 4294967295) as x. intros x.
    rewrite (Z.land_ones (Z.land x (Z.ones 3)) 16) by lia. rewrite (Z.land_ones x 3) by lia.
    pose proof (Z.mod_pos_bound x (2 ^ 3) ltac:(lia)).
    apply Z.mod_small. lia. }
  unfold ILOOPh in HI. destruct HI as (m & -> & HM).
  pose proof HM as HM2.
  unfold IMEM, IMEMg in HM2. destruct HM2 as (HF & HSTK & HREP & HIN & HOUT & HMI & HMU & HWM).
  unfold ix_W in HMU. unfold iframe in HF. destruct HF as (j0 & j & FRh).
  destruct HREP as (HZS & HST). open_izs HZS. unfold iin in HIN. unfold iout in HOUT. cbn [w_s w_c w_r] in HIN, HOUT.
  pose proof (ist_A _ _ _ HST) as HA.
  pose proof (ist_T _ _ _ HST) as GT0. destruct GT0 as (padT & GT). unfold isT_cells in GT.
  pose proof (ist_work _ _ _ HST) as Gw. unfold iwork, u16arr in Gw.
  pose proof (ist_codes _ _ _ HST) as Gc. unfold icodes in Gc.
  pose proof (ist_win _ _ _ HST) as Gwin.
  pose proof (ist_arrs _ _ _ HST) as ARRS. pose proof (ist_lay _ _ _ HST) as LAY. pose proof (ist_lens _ _ _ HST) as HL. unfold ilens, u16arr in HL.
  unfold isA, isA_cells in HA.
  pose proof (munch_refl (ix_W X) m) as MUf. unfold ix_W in MUf. pose proof (wmono_refl usegs m) as WMf.
  unfold PC_LL1_B.
    repeat zstep.
    rewrite Hq13, Hq15, (ll_lb_neq (is_have s) ltac:(lia)).
    cbn [negb].
    repeat zstep.
    rewrite Hq10, Hq17, (ll_ord_bound (is_have s) ltac:(lia)).
    cbn [negb].
    repeat zstep.
    pose proof (order_rd _ (is_have s) (wa (Z_ORDER + 2 * is_have s)) HMI ltac:(lia) eq_refl) as ORD.
    repeat zstep.
    pose proof (ll_frame120 _ _ _ _ _ _ FRh) as RD.
    repeat zstep.
    rewrite (ll_lens_bnd (il_As (ix_L X) + 168) _ ltac:(lia)).
    cbn [negb].
    repeat zstep.
    pose proof (ll_frame_wz _ _ _ _ _ _ (bv_unsigned (ix_sp X) + -128) 128%nat (C8 (wz (il_As (ix_L X) + 168))) 8%nat FRh ltac:(simpl; lia) ltac:(cbn [iframe_cells cell_at]; reflexivity) ltac:(reflexivity)) as RD2.
    repeat zstep.
    pose proof (order_a_range (is_have s) ltac:(lia)) as OR.
    pose proof (zx16_ord (arr_get order_a (is_have s)) ltac:(lia)) as OZ.
    pose proof (Z.shiftl_mul_pow2 (bv_unsigned (zx16 (wz (arr_get order_a (is_have s))))) 1 ltac:(lia)) as SH.
    pose proof (store_lens_ok _ (il_As (ix_L X)) (arr_get order_a (is_have s)) _ HL ltac:(rewrite av16_length; lia) ltac:(lia)) as SOK.
    zstep.
    assert (EQw : le2 (wz (Z.land (bv_unsigned (h22 q)) 7)) = le2 (wz (BITSv (ir_hold r) 3))).
    { pose proof (Z.pow_le_mono_r 2 (ir_bits r) 63 ltac:(lia) ltac:(lia)) as P63.
      assert (HK : Z.land (bv_unsigned (h22 q)) 7 = BITSv (ir_hold r) 3).
      { rewrite Hq22. rewrite unsigned_lit by lia. unfold BITSv, OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z.InflateFast.zmask.
        unfold wrap32. change (Z.land (Z.shiftl 1 3 - 1) 4294967295) with 7.
        rewrite <- Z.land_assoc. change (Z.land 4294967295 7) with 7. reflexivity. }
      rewrite HK. reflexivity. }
    lazymatch goal with
    | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av16_write m0 (il_As (ix_L X) + 168) (is_lens s) 320 (arr_get order_a (is_have s)) (wz (Z.land (bv_unsigned (h22 q)) 7)) (BITSv (ir_hold r) 3) HL ltac:(lia) ltac:(lia) EQw) as ARR';
      unfold u16arr in ARR';
      replace (il_As (ix_L X) + 168 + 2 * arr_get order_a (is_have s)) with E in ARR' by lia;
      clear HL;
      store_done; rename ARR' into HL
    end.
    repeat zstep.
    rewrite Hq16, (ll_exit_cond (is_ncode s) (is_have s) ltac:(lia) ltac:(lia)).
    destruct (is_have s + 1 =? is_ncode s) eqn:Hend.
    * cbn [negb]. repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 129768) _ _ _ _) => fail | _ => zstep end).
      apply Z.eqb_eq in Hend.
      apply evt_done.
      eexists. split.
      -- eapply ILOOPh_intro; try reflexivity.
        apply IMEM_intro; inorm.
        ++ exists j0, j. exact FRh.
        ++ exact HSTK.
        ++ unfold izs; eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; exact HZS.
        ++ constructor.
           --- unfold isA, isA_cells; inorm; close_cells HA; rewrite Hq15; cbn; rewrite wrap32_id by lia; reflexivity.
           --- exists padT. unfold isT_cells. inorm. exact GT.
           --- unfold ilens, u16arr. inorm. change (is_lens (ll_s s (ir_hold r))) with (arr_set (is_lens s) (arr_get order_a (is_have s)) (wrap16 (BITSv (ir_hold r) 3))). rewrite Ev. exact HL.
           --- unfold iwork, u16arr. inorm. exact Gw.
           --- exact Gc.
           --- eapply iwin_munch; [exact Gwin | exact MUf | exact WMf | intros NE; pose proof (Pwin NE) as HASW; cbn [disjoint_from]; slia].
           --- unfold iarrs in *. inorm. rewrite ?arr_len_set. exact ARRS.
           --- exact LAY.
        ++ unfold iin; exact HIN.
        ++ unfold iout; exact HOUT.
        ++ eassumption.
        ++ exact HMU.
        ++ exact HWM.
      -- unfold LL2Q. cbn [h17 h14 h12 h10 h9 h18 h22]. unfold ll_s, ll_r. ired.
         repeat split; try ireg.
         all: rewrite ?Hq18, ?Hq22, ?Hq11, ?Hq14, ?Hq12, ?Hq9.
         all: try reflexivity.
         all: rewrite ?(unsigned_lit (ir_bits r)), ?(unsigned_lit (ir_hold r)) by (first [lia | pose proof (Z.pow_le_mono_r 2 (ir_bits r) 64 ltac:(lia) ltac:(lia)); lia]).
         all: try ireg.
         all: try (rewrite ?bv_swrap32_id, ?wrap32_id by lia; f_equal; lia).
    * cbn [negb]. repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 129608) _ _ _ _) => fail | _ => zstep end).
      apply evt_done.
      eexists. split.
      -- eapply ILOOPh_intro; try reflexivity.
        apply IMEM_intro; inorm.
        ++ exists j0, j. exact FRh.
        ++ exact HSTK.
        ++ unfold izs; eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; exact HZS.
        ++ constructor.
           --- unfold isA, isA_cells; inorm; close_cells HA; rewrite Hq15; cbn; rewrite wrap32_id by lia; reflexivity.
           --- exists padT. unfold isT_cells. inorm. exact GT.
           --- unfold ilens, u16arr. inorm. change (is_lens (ll_s s (ir_hold r))) with (arr_set (is_lens s) (arr_get order_a (is_have s)) (wrap16 (BITSv (ir_hold r) 3))). rewrite Ev. exact HL.
           --- unfold iwork, u16arr. inorm. exact Gw.
           --- exact Gc.
           --- eapply iwin_munch; [exact Gwin | exact MUf | exact WMf | intros NE; pose proof (Pwin NE) as HASW; cbn [disjoint_from]; slia].
           --- unfold iarrs in *. inorm. rewrite ?arr_len_set. exact ARRS.
           --- exact LAY.
        ++ unfold iin; exact HIN.
        ++ unfold iout; exact HOUT.
        ++ eassumption.
        ++ exact HMU.
        ++ exact HWM.
      -- unfold ll1_Q. cbn [h10 h11 h13 h15 h16 h17 h14 h12 h9 h18 h22]. unfold ll_s, ll_r. ired.
         repeat split; try ireg.
         all: rewrite ?Hq18, ?Hq22, ?Hq11, ?Hq14, ?Hq12, ?Hq9.
         all: try reflexivity.
         all: rewrite ?(unsigned_lit (ir_bits r)), ?(unsigned_lit (ir_hold r)) by (first [lia | pose proof (Z.pow_le_mono_r 2 (ir_bits r) 64 ltac:(lia) ltac:(lia)); lia]).
         all: try ireg.
         all: try (rewrite ?bv_swrap32_id, ?wrap32_id by lia; f_equal; lia).
Qed.

Lemma ll1_loop : forall k X s c r q ms,
  ILOOPh X (mkW s c r) PC_LL1_H q ms -> ll1_Q X s r q -> ix_ok X -> DREGS c r -> (forall i, 0 <= arr_get (ic_input c) i < 256) ->
  PATI X (mkW s c r) -> is_mode s = LENLENS ->
  arr_len (is_lens s) = 320 -> 0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> is_ncode s - is_have s <= Z.of_nat k ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt usegs (LL1POST X (lenlens_while1 k (mkW s c r))) ms.
Proof.
  induction k as [|k IH]; intros X s c r q ms HL HQ XO DR Rin HP HM LL RHV RNC RK RPUT; [cbn [Z.of_nat] in RK; lia|].
  rewrite lenlens_while1_S. replace (is_have s <? is_ncode s) with true by (symmetry; apply Z.ltb_lt; lia).
  eapply evt_cut; [exact (ll1_head X s c r q ms HL HQ XO DR Rin HP)|].
  intros ms1 [(r1 & q1 & EN & HR1 & HJ & HQ1)|(r1 & EN & HR1 & HLV)].
  2:{ rewrite EN. cbn [LL1POST]. apply evt_done. split; [exact HLV|].
      destruct HR1 as [->| ->]; [exact HP| eapply PATI_regs; [exact HP| apply pullr_put| apply pullr_out| apply pullr_left]]. }
  rewrite EN.
  destruct (DREGS_nb c r r1 3 DR Rin ltac:(lia) HR1) as (DR1 & RB3 & EI & EO & ER & EP & EL).
  assert (HP1 : PATI X (mkW s c r1)) by (eapply PATI_regs; [exact HP| assumption..]).
  pose proof (ILOOPh_regs X s c r r1 PC_LL1_B q1 ms1 HJ EI EO ER EP EL) as HJ1.
  eapply evt_cut; [exact (ll1_body X s c r1 q1 ms1 HJ1 HQ1 XO DR1 Rin HP1 HM LL RHV RNC RB3 ltac:(rewrite EP; lia))|].
  intros ms2 (q2 & H2).
  assert (EH' : is_have (ll_s s (ir_hold r1)) = is_have s + 1) by (unfold ll_s; cbn; rewrite wrap32_id by lia; lia).
  assert (EN' : is_ncode (ll_s s (ir_hold r1)) = is_ncode s) by reflexivity.
  assert (HP2 : PATI X (mkW (ll_s s (ir_hold r1)) c (ll_r r1))) by (apply ll_pati; assumption).
  assert (HM2 : is_mode (ll_s s (ir_hold r1)) = LENLENS) by (unfold ll_s; cbn; exact HM).
  destruct (is_have s + 1 =? is_ncode s) eqn:E0; [apply Z.eqb_eq in E0 | apply Z.eqb_neq in E0]; destruct H2 as (H2 & HQ2).
  - rewrite (ll_model_end k (ll_s s (ir_hold r1)) c (ll_r r1)) by (rewrite EH', EN'; lia). cbn [LL1POST w_s w_r w_c].
    apply evt_done. split; [exists q2; split; [exact H2| exact HQ2]|].
    split; [exact HP2|]. split; [rewrite EH'; lia| exact HM2].
  - refine (IH X _ c _ q2 ms2 H2 HQ2 XO (DREGS_drop c r1 3 DR1 ltac:(lia)) Rin HP2 HM2 _ _ _ _ _).
    + unfold ll_s. cbn. rewrite arr_len_set. exact LL.
    + rewrite EH', EN'. lia.
    + rewrite EN'. exact RNC.
    + rewrite EH', EN'. lia.
    + unfold ll_r. cbn. lia.
Qed.
