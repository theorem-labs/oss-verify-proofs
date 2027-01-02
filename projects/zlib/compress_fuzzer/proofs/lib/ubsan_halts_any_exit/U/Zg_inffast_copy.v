                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Z_ukit Z_infl_pure Z_infl_c_pure Z_infl_c_tab Zg_infl_iface Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Zg_inffast_copy: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_FF_W3L : Z := 0x22c28.
Definition PC_FF_LPC : Z := 0x22b68.
Definition PC_FF_LPD : Z := 0x22bd4.

Definition ffrom (X : ictx) (fr : fromptr) : Z := faddr (il_Aw (ix_L X)) (il_NO (ix_L X)) fr.

Definition srcn (s : inflate_state) (out : Z) (fr : fromptr) (n : Z) : Prop :=
  match fr with FWin i => is_window_blk s <> None /\ 0 <= i /\ i + n <= 32768 | FOut j => 0 <= j /\ j < out end.



Lemma srcn_succ : forall s out fr n, srcn s out fr n -> 1 <= n -> srcn s (out + 1) (from_succ fr) (n - 1).
Proof. intros s out [i|j] n H Hn; cbn in *; [destruct H as (A & B & C); split; [exact A| lia] | lia]. Qed.
Lemma srcn_le : forall s out fr n n', srcn s out fr n -> n' <= n -> srcn s out fr n'.
Proof. intros s out [i|j] n n' H Hn; cbn in *; [destruct H as (A & B & C); split; [exact A| lia] | lia]. Qed.
Lemma ltu_lit : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.
Lemma eqm1_false : forall a, 0 <= a < 2^64 - 1 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 (-1)) = false.
Proof. intros a Ha. unfold bv_eqb. rewrite unsigned_lit by lia. rewrite unsigned_lit_wrap.
  destruct (Z.eqb_spec a (-1 mod 2^64)) as [E|N]; [exfalso; lia | first [reflexivity | (apply Z.eqb_neq; exact N) | (rewrite Z.eqb_neq; exact N)]]. Qed.
Lemma ffrom_succ : forall X fr, ffrom X (from_succ fr) = ffrom X fr + 1.
Proof. intros X [i|j]; cbn; unfold ffrom; cbn; lia. Qed.
Lemma ffrom_add : forall X fr k, ffrom X (fr_add fr k) = ffrom X fr + Z.of_nat k.
Proof. intros X fr k. unfold ffrom. apply faddr_add. Qed.

Lemma icset_outbuf_twice : forall c a b, icset_outbuf (icset_outbuf c a) b = icset_outbuf c b.
Proof. intros. reflexivity. Qed.
Lemma ic_outbuf_set : forall c a, ic_outbuf (icset_outbuf c a) = a.
Proof. intros. reflexivity. Qed.

Section CP.
Variables (X : ictx) (s : inflate_state) (c : icall).
Local Notation L := (ix_L X).

Definition CPM (ob : arr) (out : Z) (m : mem) : Prop :=
  u8arr usegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) /\ mem_inv usegs m.

Definition CPS : Prop :=
  ix_ok X /\ (is_window_blk s <> None -> ix_hasw X = true) /\ (is_window_blk s <> None -> arr_len (is_window s) = 32768)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ Z.of_nat (length (ix_rest0 X)) < 2^31.

Lemma ff_src_read : forall ob out fr n me m a,
  CPS -> u8arr usegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) -> iwin me L s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out <= Z.of_nat (length (ix_rest0 X)) ->
  (forall i, 0 <= i < out -> 0 <= arr_get ob i < 256) ->
  srcn s out fr n -> 1 <= n -> a = wa (ffrom X fr) ->
  ov_read_bytes usegs m a 1 = Some [Z_to_bv 8 (fval (is_window s) ob fr)] /\ 0 <= fval (is_window s) ob fr < 256.
Proof using.
  intros ob out fr n me m a (XO & Whas & Wlen & Bwin & R31) OUT Gwin MUf WMf Hout OBT SR Hn ->.
  destruct fr as [i|j]; cbn [fval]; cbn in SR.
  - destruct SR as (NWB & Hi & Hin). pose proof (Whas NWB) as HASW. ix_open XO. pose proof (xo_win _ XO HASW) as XW.
    apply (iwin_munch me m L s (ffW X)) in Gwin; [| exact MUf | exact WMf | intros _; unfold ffW; cbn [disjoint_from]; isep ].
    unfold iwin in Gwin. destruct (is_window_blk s) eqn:EWB; [|exfalso; apply NWB; reflexivity].
    pose proof (Wlen NWB) as WL.
    assert (RB : 0 <= arr_get (is_window s) i < 256) by (apply Bwin; lia). split; [|exact RB].
    apply (u8arr_read usegs m (il_Aw L) (av8 (is_window s) 32768) i); [exact Gwin| apply av8_nth; lia| lia| unfold ffrom; cbn; reflexivity].
  - assert (RB : 0 <= arr_get ob j < 256) by (apply OBT; lia). split; [|exact RB].
    apply (u8arr_read usegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) j); [exact OUT| | lia| unfold ffrom; cbn; reflexivity].
    rewrite (iout_bytes_nth (ix_rest0 X) (icset_outbuf c ob) out j) by lia. reflexivity.
Qed.

Lemma ff_out_store_ok : forall ob out m a,
  u8arr usegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) -> 0 <= out < Z.of_nat (length (ix_rest0 X)) ->
  a = wa (il_NO L + out) -> store_ok usegs m a 1 = true.
Proof using.
  intros ob out m a OUT Hout ->.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB.
  apply (u8arr_store_ok usegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) out); [exact OUT| rewrite LOB; lia| reflexivity].
Qed.

Definition OBT (ob : arr) (out : Z) : Prop := forall i, 0 <= i < out -> 0 <= arr_get ob i < 256.
Lemma obt_step : forall ob out v, OBT ob out -> 0 <= out < arr_len ob -> 0 <= v < 256 -> OBT (arr_set ob out v) (out + 1).
Proof using.
  intros ob out v H Ho Hv i Hi. destruct (Z.eq_dec i out) as [->|NE].
  - rewrite arr_get_set_same by lia. exact Hv.
  - rewrite arr_get_set_other by lia. apply H. lia.
Qed.


Lemma ffrom_range : forall out fr n, CPS -> srcn s out fr n -> 0 <= n -> out + n <= Z.of_nat (length (ix_rest0 X)) ->
  0 < ffrom X fr /\ ffrom X fr + n <= ix_lo X.
Proof.
  intros out fr n (XO & Whas & Wlen & Bwin & R31) SR Hn Hon. ix_open XO. destruct fr as [i|j]; cbn in SR; unfold ffrom; cbn [faddr].
  - destruct SR as (NWB & Hi & Hin). pose proof (xo_win _ XO (Whas NWB)). lia.
  - lia.
Qed.
End CP.

Ltac out_write OUT LOB ob out v :=
  let OUT2 := fresh "OUT" in
  lazymatch type of OUT with
  | u8arr _ ?mm (il_NO (ix_L ?X)) (iout_bytes _ (icset_outbuf ?c _) _) =>

      pose proof (u8arr_write usegs mm (il_NO (ix_L X)) _ out (Z_to_bv 8 v) OUT ltac:(rewrite LOB; lia)) as OUT2; clear OUT;
      try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ ?a _) _) => let E := addr_expr a in replace (wa (il_NO (ix_L X) + out)) with (wa E) in OUT2 by (f_equal; first [lia | addr_eq_tac]) end);
      store_done;
      rewrite iout_bytes_store in OUT2 by (rewrite ?ic_outbuf_set, ?arr_len_set; lia);
      rewrite icset_outbuf_twice, ic_outbuf_set in OUT2;
      clear LOB;
      pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c (arr_set ob out v)) (out + 1) ltac:(lia)) as LOB;
      apply (f_equal Z.of_nat) in LOB;
      rename OUT2 into OUT
  end.

Ltac cp_load HS OUT Gwin MUf WMf OBT SR fr ob out n ae RV :=
  let RD := fresh "RD" in
  lazymatch goal with X : ictx, s : inflate_state, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    destruct (ff_src_read X s c ob out fr n _ m (wa ae) HS OUT Gwin MUf WMf ltac:(lia) OBT SR ltac:(lia)
                ltac:(unfold wa; first [ f_equal; lia | f_equal; rewrite ?ffrom_succ, ?ffrom_add; cbn [Z.of_nat Pos.to_nat Pos.iter_op Nat.add]; lia
                                        | unfold ffrom; cbn [faddr from_succ]; word_eq_tac ])) as [RD RV];
    zs; cbv beta; rewrite (bv8_small _ RV); clear RD
  end.

Ltac cp_store OUT LOB ob out v RV :=
  let SOK := fresh "SOK" in
  lazymatch goal with X : ictx, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK;
    zs; try rewrite le1_wz_byte by exact RV;
    out_write OUT LOB ob out v; try clear SOK
  end.

Ltac chk :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?cnd then _ else _) _ _ _ _) =>
    let Kc := fresh "Kc" in destruct cnd eqn:Kc;
    [ exfalso; first [ (rewrite ltu_lit in Kc by lia; apply Z.ltb_lt in Kc; lia)
                     | (unfold bv_eqb in Kc; rewrite unsigned_lit, unsigned_lit_wrap in Kc by lia; apply Z.eqb_eq in Kc; lia) ]
    | cbv beta iota ] end.

Section W3.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs).

Definition w3_post (hold bits fin : Z) (obF : arr) (outF : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x7 x9 x13 x23 x27 x29 m',
    ms' = FFL X s c r (mkF fin outF hold bits 0 0 0 (FOut 0) obF) PC_FF_COND x1 x5 x6 x7 x9 x13 x23 x27 x29 m'
    /\ munch (ffW X) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Local Ltac w3_fin OUT OBT MUf WMf :=
  apply evt_done; unfold w3_post; do 10 eexists;
  split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg|];
  split; [exact MUf|]; split; [exact WMf|]; split; [assumption|]; split; [split; [exact OUT| assumption]| exact OBT].

Lemma ff_w3t : forall fr ob out0 out len hold bits fin obF outF (x5 x6 x7 x9 x13 x23 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> (len = 0 \/ len = 1 \/ len = 2) -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> (1 <= len -> srcn s out fr len) ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) ob) PC_FF_TAIL (wz (il_NO (ix_L X) + out)) x5 x6 x7 x9 x13 x23 (wz len) (wz (ffrom X fr)) m).
Proof using.
  intros fr ob out0 out len hold bits fin obF outF x5 x6 x7 x9 x13 x23 me m HS HM Gwin MUf WMf Ho Hol Hl Lob OBT SRl Rh Rb Rfin EobF EoutF.
  destruct HM as [OUT MI].
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits].
  unfold ffW in MUf.
  destruct Hl as [E0|[E1|E2]].
  - subst len. rewrite Z.add_0_r in EoutF. subst outF. cbn [Z.to_nat cblit] in EobF. subst obF.
    zs. change (bv_eqb (wz 0) (wz 0)) with true. cbv beta iota. do 2 zs.
    apply evt_done; unfold w3_post, PC_FF_COND; do 10 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg|].
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
    split; [split; [exact OUT| assumption]| exact OBT].
  - subst len.
    pose proof (SRl ltac:(lia)) as SR1.
    pose proof (ffrom_range X s out fr 1 HS SR1 ltac:(lia) ltac:(lia)) as RFR.
    pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB'. apply (f_equal Z.of_nat) in LOB'.
    zs. change (bv_eqb (wz 1) (wz 0)) with false. cbv beta iota.
    zs. try step.
    destruct (bv_ltu (wz (ffrom X fr + 1)) (wz 2)) eqn:K1; [exfalso; rewrite ltu_lit in K1 by lia; apply Z.ltb_lt in K1; lia | cbv beta iota].
    zs. try step.
    destruct (bv_ltu (wz (il_NO (ix_L X) + out + 1)) (wz 2)) eqn:K2; [exfalso; rewrite ltu_lit in K2 by lia; apply Z.ltb_lt in K2; lia | cbv beta iota].
    cp_load HS OUT Gwin MUf WMf OBT SR1 fr ob out 1 (ffrom X fr) RV.
    set (v0 := fval (is_window s) ob fr) in *.
    pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK.
    replace (store_ok usegs m (wz (il_NO (ix_L X) + out)) 1) with true by (symmetry; exact SOK).
    step. try rewrite le1_wz_byte by exact RV.
    out_write OUT LOB' ob out v0.
    try clear SOK.
    pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
    zs.
    apply evt_done; unfold w3_post, PC_FF_COND; do 10 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg|].
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
    subst obF outF. cbn [Z.to_nat cblit]. split; [split; [exact OUT| assumption]| exact OBT1].
  - subst len.
    pose proof (SRl ltac:(lia)) as SR2.
    pose proof (srcn_succ s out fr 2 SR2 ltac:(lia)) as SR1.
    pose proof (ffrom_range X s out fr 2 HS SR2 ltac:(lia) ltac:(lia)) as RFR.
    pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB'. apply (f_equal Z.of_nat) in LOB'.
    zs. change (bv_eqb (wz 2) (wz 0)) with false. cbv beta iota.
    zs. try step.
    destruct (bv_ltu (wz (ffrom X fr + 1)) (wz 2)) eqn:K1; [exfalso; rewrite ltu_lit in K1 by lia; apply Z.ltb_lt in K1; lia | cbv beta iota].
    zs. try step.
    destruct (bv_ltu (wz (il_NO (ix_L X) + out + 1)) (wz 2)) eqn:K2; [exfalso; rewrite ltu_lit in K2 by lia; apply Z.ltb_lt in K2; lia | cbv beta iota].
    cp_load HS OUT Gwin MUf WMf OBT SR2 fr ob out 2 (ffrom X fr) RV.
    set (v0 := fval (is_window s) ob fr) in *.
    pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK.
    replace (store_ok usegs m (wz (il_NO (ix_L X) + out)) 1) with true by (symmetry; exact SOK).
    step. try rewrite le1_wz_byte by exact RV.
    out_write OUT LOB' ob out v0.
    try clear SOK.
    pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
    zs. try step.
    change (negb (bv_eqb (wz 2) (wz 2))) with false. cbv beta iota.
    zs. try step.
    destruct (bv_eqb (wz (ffrom X fr + 1)) (wz (-1))) eqn:K3; [exfalso; unfold bv_eqb in K3; rewrite unsigned_lit, unsigned_lit_wrap in K3 by lia; apply Z.eqb_eq in K3; lia | cbv beta iota].
    zs. try step.
    destruct (bv_eqb (wz (il_NO (ix_L X) + out + 1)) (wz (-1))) eqn:K4; [exfalso; unfold bv_eqb in K4; rewrite unsigned_lit, unsigned_lit_wrap in K4 by lia; apply Z.eqb_eq in K4; lia | cbv beta iota].
    pose proof (srcn_succ s out fr 2 SR2 ltac:(lia)) as SR1b.
    cp_load HS OUT Gwin MUf WMf OBT1 SR1b (from_succ fr) (arr_set ob out v0) (out + 1) 1 (ffrom X fr + 1) RV1.
    set (v1 := fval (is_window s) (arr_set ob out v0) (from_succ fr)) in *.
    pose proof (ff_out_store_ok X c (arr_set ob out v0) (out + 1) _ (wz (il_NO (ix_L X) + (out + 1))) OUT ltac:(lia) eq_refl) as SOK2.
    zs. step. try rewrite le1_wz_byte by exact RV1.
    out_write OUT LOB' (arr_set ob out v0) (out + 1) v1.
    try clear SOK2.
    pose proof (obt_step (arr_set ob out v0) (out + 1) v1 OBT1 ltac:(rewrite arr_len_set; lia) RV1) as OBT2.
    zs.
    apply evt_done; unfold w3_post, PC_FF_COND; do 10 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg|].
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
    subst obF outF. cbn [Z.to_nat cblit]. replace (out + 2) with (out + 1 + 1) by lia.
    split; [split; [exact OUT| assumption] | exact OBT2].
Qed.

Local Ltac ffreg2 :=
  first [ ffreg
        | f_equal; rewrite ?ffrom_add, ?ffrom_succ; unfold ffrom; cbn [faddr Z.of_nat Pos.to_nat Pos.iter_op Nat.add]; lia
        | try match goal with H : win_addr _ _ = il_Aw _ |- _ => rewrite H end; unfold ffrom; cbn [faddr]; ffreg ].

Lemma ff_w3l : forall k fr ob out0 out len hold bits fin obF outF (x6 x7 x9 x23 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> len <= 3 * Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) ob) PC_FF_W3L (wz (il_NO (ix_L X) + out)) (wz (ffrom X fr)) x6 x7 x9 (wz (il_NO (ix_L X) + out)) x23 (wz len) (wz (ffrom X fr)) m).
Proof using.
  intros k; induction k as [|k IH]; [intros; lia|].
  intros fr ob out0 out len hold bits fin obF outF x6 x7 x9 x23 me m HS HM Gwin MUf WMf Ho Hol H3 Hk Lob OBT SR Rh Rb Rfin EobF EoutF.
  destruct HM as [OUT MI].
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out fr len HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  zs. try step.
  destruct (bv_ltu (wz (ffrom X fr + 1)) (wz 2)) eqn:K1; [exfalso; rewrite ltu_lit in K1 by lia; apply Z.ltb_lt in K1; lia | cbv beta iota].
  zs. try step.
  destruct (bv_ltu (wz (il_NO (ix_L X) + out + 1)) (wz 2)) eqn:K2; [exfalso; rewrite ltu_lit in K2 by lia; apply Z.ltb_lt in K2; lia | cbv beta iota].
  do 2 step.
  cp_load HS OUT Gwin MUf WMf OBT SR fr ob out len (ffrom X fr) RV.
  set (v0 := fval (is_window s) ob fr) in *.
  pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK.
  replace (store_ok usegs m (wz (il_NO (ix_L X) + out)) 1) with true by (symmetry; exact SOK).
  zs. step. try rewrite le1_wz_byte by exact RV.
  out_write OUT LOB ob out v0.
  try clear SOK.
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr len SR ltac:(lia)) as SR1.
  zs. try step.
  destruct (bv_eqb (wz (ffrom X fr + 1)) (wz (-1))) eqn:K3; [exfalso; unfold bv_eqb in K3; rewrite unsigned_lit, unsigned_lit_wrap in K3 by lia; apply Z.eqb_eq in K3; lia | cbv beta iota].
  zs. try step.
  destruct (bv_eqb (wz (il_NO (ix_L X) + out + 1)) (wz (-1))) eqn:K4; [exfalso; unfold bv_eqb in K4; rewrite unsigned_lit, unsigned_lit_wrap in K4 by lia; apply Z.eqb_eq in K4; lia | cbv beta iota].
  pose proof (srcn_succ s out fr len SR ltac:(lia)) as SR1b.
  cp_load HS OUT Gwin MUf WMf OBT1 SR1b (from_succ fr) (arr_set ob out v0) (out + 1) (len - 1) (ffrom X fr + 1) RV1.
  set (v1 := fval (is_window s) (arr_set ob out v0) (from_succ fr)) in *.
  pose proof (ff_out_store_ok X c (arr_set ob out v0) (out + 1) _ (wz (il_NO (ix_L X) + (out + 1))) OUT ltac:(lia) eq_refl) as SOK2.
  zs. step. try rewrite le1_wz_byte by exact RV1.
  out_write OUT LOB (arr_set ob out v0) (out + 1) v1.
  try clear SOK2.
  pose proof (obt_step (arr_set ob out v0) (out + 1) v1 OBT1 ltac:(rewrite arr_len_set; lia) RV1) as OBT2.
  step.
  rewrite (eqm1_false (ffrom X fr + 2)) by lia. cbv beta iota.
  zs. try step.
  rewrite (eqm1_false (il_NO (ix_L X) + out + 2)) by lia. cbv beta iota.
  pose proof (srcn_succ s (out + 1) (from_succ fr) (len - 1) SR1b ltac:(lia)) as SR2.
  pose proof (obt_step (arr_set ob out v0) (out + 1) v1 OBT1 ltac:(rewrite arr_len_set; lia) RV1) as OBT2b.
  cp_load HS OUT Gwin MUf WMf OBT2b SR2 (from_succ (from_succ fr)) (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) (len - 1 - 1) (ffrom X fr + 2) RV2.
  set (v2 := fval (is_window s) (arr_set (arr_set ob out v0) (out + 1) v1) (from_succ (from_succ fr))) in *.
  pose proof (ff_out_store_ok X c (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) _ (wz (il_NO (ix_L X) + (out + 1 + 1))) OUT ltac:(lia) eq_refl) as SOK3.
  zs. step. step. step. step. try rewrite le1_wz_byte by exact RV2.
  out_write OUT LOB (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2.
  try clear SOK3.
  pose proof (srcn_succ s (out + 1 + 1) (from_succ (from_succ fr)) (len - 1 - 1) SR2 ltac:(lia)) as SR3.
  pose proof (srcn_le s (out + 1 + 1 + 1) (from_succ (from_succ (from_succ fr))) (len - 1 - 1 - 1) (len - 3) SR3 ltac:(lia)) as SR3'.
  pose proof (obt_step (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2 OBT2b ltac:(rewrite !arr_len_set; lia) RV2) as OBT3.
  assert (Lob3 : arr_len (arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) = Z.of_nat (length (ix_rest0 X))) by (rewrite !arr_len_set; exact Lob).
  assert (EobF3 : obF = cblit (is_window s) (from_succ (from_succ (from_succ fr))) (arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) (out + 1 + 1 + 1) (Z.to_nat (len - 3))).
  { rewrite EobF. replace (Z.to_nat len) with (S (S (S (Z.to_nat (len - 3))))) by lia. cbn [cblit]. reflexivity. }
  assert (EoutF3 : outF = out + 1 + 1 + 1 + (len - 3)) by lia.
  zs. try step.
  rewrite ltu_lit by lia.
  destruct (2 <? len + -3) eqn:KB.
  - apply Z.ltb_lt in KB.
    eapply evt_eq; [| eapply (IH (from_succ (from_succ (from_succ fr))) (arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) out0 (out + 1 + 1 + 1) (len - 3) hold bits fin obF outF _ _ _ _ me _)].
    all: try exact HS.
    all: try (split; [exact OUT| assumption]).
    all: try exact Gwin.
    all: try exact MUf.
    all: try exact WMf.
    all: try (split; lia).
    all: try lia.
    all: try exact Lob3.
    all: try exact OBT3.
    all: try exact SR3'.
    all: try assumption.
    all: try exact EobF3.
    all: try exact EoutF3.
    all: try (unfold CPM; split; [exact OUT| idtac]).
    unfold PC_FF_W3L; eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - apply Z.ltb_ge in KB.
    zs.
    step.
    eapply evt_eq; [| eapply (ff_w3t (from_succ (from_succ (from_succ fr))) (arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) out0 (out + 1 + 1 + 1) (len - 3) hold bits fin obF outF _ _ _ _ _ _ me _)].
    all: try exact HS.
    all: try (split; [exact OUT| assumption]).
    all: try exact Gwin.
    all: try exact MUf.
    all: try exact WMf.
    all: try (split; lia).
    all: try lia.
    all: try exact Lob3.
    all: try exact OBT3.
    all: try (intros _; exact SR3').
    all: try assumption.
    all: try exact EobF3.
    all: try exact EoutF3.
    all: try (right; lia).
    all: try (left; lia).
    all: try (right; right; lia).
    all: try (right; left; lia).
    unfold PC_FF_TAIL; eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
Qed.

Lemma ff_w3 : forall fr ob out len hold bits fin obF outF (x1 x5 x6 x7 x9 x13 x23 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> (1 <= len -> srcn s out fr len) ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) PC_FF_W3E x1 x5 x6 x7 x9 x13 x23 (wz len) (wz (ffrom X fr)) m).
Proof using.
  intros fr ob out len hold bits fin obF outF x1 x5 x6 x7 x9 x13 x23 me m HS HM Gwin MUf WMf Ho Hol Hl Lob OBT SRl Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits].
  zs. try step. zs. try step.
  destruct (bv_ltu (wz len) (wz 3)) eqn:K; rewrite ltu_lit in K by (try lia; try (split; [lia|]; pose proof (Zpow_facts.Zpower_gt_0 ); lia)); cbv beta iota.
  - apply Z.ltb_lt in K.
    eapply evt_eq; [| eapply (ff_w3t fr ob out out len hold bits fin obF outF _ _ _ _ _ _ me m)].
    all: try assumption.
    all: try lia.
    all: try (intros; apply srcn_le with (n := len); [apply SRl; lia| lia]).
    all: try (assert (len = 0 \/ len = 1 \/ len = 2) by lia; assumption).
    all: try (unfold PC_FF_TAIL; eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2).
  - apply Z.ltb_ge in K.
    do 2 step.
    eapply evt_eq; [| eapply (ff_w3l (Z.to_nat len) fr ob out out len hold bits fin obF outF _ _ _ _ me m)].
    all: try assumption.
    all: try lia.
    all: try (apply SRl; lia).
    all: try (unfold PC_FF_W3L; eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2).
Qed.

Definition opc_post (pc' : Z) (hold bits fin : Z) (frF : fromptr) (obF : arr) (outF : Z) (x9 x23 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x7 m',
    ms' = FFL X s c r (mkF fin outF hold bits 0 0 0 (FOut 0) obF) pc' (wz (il_NO (ix_L X) + outF)) (wz 0) (wz (ffrom X frF)) x7 x9 (wz (il_NO (ix_L X) + outF)) x23 x27 (wz (ffrom X frF)) m'
    /\ munch (ffW X) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Lemma ff_opcd : forall pce pcx k fr ob out cnt hold bits fin frF obF outF (x1 x7 x9 x23 x27 : word) me m,
  (pce = PC_FF_LPC /\ pcx = 0x22b94 \/ pce = PC_FF_LPD /\ pcx = 0x22c00) ->
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt usegs (opc_post pcx hold bits fin frF obF outF x9 x23 x27 me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) pce x1 (wz cnt) (wz (ffrom X fr)) x7 x9 (wz (il_NO (ix_L X) + out)) x23 x27 (wz (ffrom X fr)) m).
Proof using.
  intros pce pcx k; revert pce pcx; induction k as [|k IH]; intros pce pcx fr ob out cnt hold bits fin frF obF outF x1 x7 x9 x23 x27 me m Hpc HS HM Gwin MUf WMf Ho Hol Hc Hk Lob OBT SR Rh Rb Rfin EfrF EobF EoutF; [intros; lia|].
  destruct HM as [OUT MI].
  destruct Hpc as [[E1 E2] | [E1 E2]].
  { unfold PC_FF_LPC in E1; subst pce pcx.
      pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits].
      pose proof (ffrom_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
      pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
      unfold ffW in MUf.
      zs.
      step.
      destruct (bv_ltu (wz (ffrom X fr + 1)) (wz 2)) eqn:K1; [exfalso; rewrite ltu_lit in K1 by lia; apply Z.ltb_lt in K1; lia | cbv beta iota].
      zs.
      step.
      destruct (bv_ltu (wz (il_NO (ix_L X) + out + 1)) (wz 2)) eqn:K2; [exfalso; rewrite ltu_lit in K2 by lia; apply Z.ltb_lt in K2; lia | cbv beta iota].
      cp_load HS OUT Gwin MUf WMf OBT SR fr ob out cnt (ffrom X fr) RV.
      set (v0 := fval (is_window s) ob fr) in *.
      zs.
      pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK.
      zs.
      step.
      step.
      try rewrite le1_wz_byte by exact RV.
      out_write OUT LOB ob out v0.
      try clear SOK.
      pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
      pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
      assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
      assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
        by (subst obF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; cbn [cblit]; reflexivity).
      assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
        by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; cbn [fr_add]; reflexivity).
      do 2 zs. try step. br_cases K.
      - eapply evt_eq; [| eapply (IH 0x22b68 0x22b94 (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
          first [ (left; split; reflexivity) | (right; split; reflexivity) | exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | lia] ].
        eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
      - assert (E1 : cnt = 1) by lia.
        apply evt_done; unfold opc_post; do 2 eexists.
        split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits];
                first [ffreg2 | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffreg2 ] |].
        split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
        rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit].
        split; [split; [exact OUT| assumption]| exact OBT1].
  }
  { unfold PC_FF_LPD in E1; subst pce pcx.
      pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits].
      pose proof (ffrom_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
      pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
      unfold ffW in MUf.
      zs.
      step.
      destruct (bv_ltu (wz (ffrom X fr + 1)) (wz 2)) eqn:K1; [exfalso; rewrite ltu_lit in K1 by lia; apply Z.ltb_lt in K1; lia | cbv beta iota].
      zs.
      step.
      destruct (bv_ltu (wz (il_NO (ix_L X) + out + 1)) (wz 2)) eqn:K2; [exfalso; rewrite ltu_lit in K2 by lia; apply Z.ltb_lt in K2; lia | cbv beta iota].
      cp_load HS OUT Gwin MUf WMf OBT SR fr ob out cnt (ffrom X fr) RV.
      set (v0 := fval (is_window s) ob fr) in *.
      zs.
      pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK.
      zs.
      step.
      step.
      try rewrite le1_wz_byte by exact RV.
      out_write OUT LOB ob out v0.
      try clear SOK.
      pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
      pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
      assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
      assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
        by (subst obF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; cbn [cblit]; reflexivity).
      assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
        by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; cbn [fr_add]; reflexivity).
      do 2 zs. try step. br_cases K.
      - eapply evt_eq; [| eapply (IH 0x22bd4 0x22c00 (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
          first [ (left; split; reflexivity) | (right; split; reflexivity) | exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | lia] ].
        eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
      - assert (E1 : cnt = 1) by lia.
        apply evt_done; unfold opc_post; do 2 eexists.
        split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits];
                first [ffreg2 | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffreg2 ] |].
        split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
        rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit].
        split; [split; [exact OUT| assumption]| exact OBT1].
  }
Qed.
Definition opa_post (hold bits fin : Z) (frF : fromptr) (obF : arr) (outF : Z) (x23 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists m',
    ms' = FFL X s c r (mkF fin outF hold bits 0 0 0 (FOut 0) obF) 0x22a28 (wz 0) (wz (il_NO (ix_L X) + outF + 1)) (wz (ffrom X frF)) (wz (il_NO (ix_L X) + outF))
            (wz (il_NO (ix_L X) + outF)) (wz (il_NO (ix_L X) + outF)) x23 x27 (wz (ffrom X frF)) m'
    /\ munch (ffW X) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Lemma ff_opa : forall k fr ob out cnt hold bits fin frF obF outF (x9 x13 x23 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt usegs (opa_post hold bits fin frF obF outF x23 x27 me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) 0x229f4 (wz cnt) (wz (il_NO (ix_L X) + out + 1)) (wz (ffrom X fr)) (wz (il_NO (ix_L X) + out))
         x9 x13 x23 x27 (wz (ffrom X fr)) m).
Proof using.
  intros k; induction k as [|k IH]; [intros; lia|].
  intros fr ob out cnt hold bits fin frF obF outF x9 x13 x23 x27 me m HS HM Gwin MUf WMf Ho Hol Hc Hk Lob OBT SR Rh Rb Rfin EfrF EobF EoutF.
  destruct HM as [OUT MI].
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  zs.
  step.
  destruct (bv_ltu (wz (ffrom X fr + 1)) (wz 2)) eqn:K1; [exfalso; rewrite ltu_lit in K1 by lia; apply Z.ltb_lt in K1; lia | cbv beta iota].
  zs.
  step.
  destruct (bv_ltu (wz (il_NO (ix_L X) + out + 1)) (wz 2)) eqn:K2; [exfalso; rewrite ltu_lit in K2 by lia; apply Z.ltb_lt in K2; lia | cbv beta iota].
  zs.
  cp_load HS OUT Gwin MUf WMf OBT SR fr ob out cnt (ffrom X fr) RV.
  set (v0 := fval (is_window s) ob fr) in *.
  zs.
  pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK.
  zs.
  step.
  step.
  try rewrite le1_wz_byte by exact RV.
  out_write OUT LOB ob out v0.
  try clear SOK.
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
  assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; cbn [cblit]; reflexivity).
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; cbn [fr_add]; reflexivity).
  do 2 zs. try step. br_cases K.
  - eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - assert (E1 : cnt = 1) by lia.
    apply evt_done; unfold opa_post; do 1 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits];
            first [ffreg2 | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffreg2 ] |].
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
    rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit].
    split; [split; [exact OUT| assumption]| exact OBT1].
Qed.

Definition opb_post (out0 hold bits fin : Z) (frF : fromptr) (obF : arr) (outF : Z) (x23 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x6 m',
    ms' = FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) obF) 0x22a68 (wz (il_NO (ix_L X) + outF)) (wz (ffrom X frF)) x6 (wz (ffrom X frF)) (wz (il_NO (ix_L X) + outF))
            (wz (il_NO (ix_L X) + outF)) x23 x27 (wz 0) m'
    /\ munch (ffW X) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Lemma ff_opb : forall k fr ob out0 out cnt hold bits fin frF obF outF (x1 x6 x23 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt usegs (opb_post out0 hold bits fin frF obF outF x23 x27 me)
    (FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) ob) 0x22a3c x1 (wz (ffrom X fr)) x6 (wz (ffrom X fr)) (wz (il_NO (ix_L X) + out))
         (wz (il_NO (ix_L X) + out)) x23 x27 (wz cnt) m).
Proof using.
  intros k; induction k as [|k IH]; [intros; lia|].
  intros fr ob out0 out cnt hold bits fin frF obF outF x1 x6 x23 x27 me m HS HM Gwin MUf WMf Ho Hol Hc Hk Lob OBT SR Rh Rb Rfin EfrF EobF EoutF.
  destruct HM as [OUT MI].
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  zs.
  step.
  destruct (bv_ltu (wz (ffrom X fr + 1)) (wz 2)) eqn:K1; [exfalso; rewrite ltu_lit in K1 by lia; apply Z.ltb_lt in K1; lia | cbv beta iota].
  zs.
  destruct (bv_eqb (wz (il_NO (ix_L X) + out)) (wz (-1))) eqn:K2; [exfalso; unfold bv_eqb in K2; rewrite unsigned_lit, unsigned_lit_wrap in K2 by lia; apply Z.eqb_eq in K2; lia | cbv beta iota].
  cp_load HS OUT Gwin MUf WMf OBT SR fr ob out cnt (ffrom X fr) RV.
  set (v0 := fval (is_window s) ob fr) in *.
  zs.
  pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK.
  zs.
  step.
  step.
  try rewrite le1_wz_byte by exact RV.
  out_write OUT LOB ob out v0.
  try clear SOK.
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
  assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; cbn [cblit]; reflexivity).
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; cbn [fr_add]; reflexivity).
  do 2 zs. try step. br_cases K.
  - eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) out0 (out + 1) (cnt - 1));
      first [ (split; lia) | exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - assert (E1 : cnt = 1) by lia.
    apply evt_done; unfold opb_post; do 2 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits];
            first [ffreg2 | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffreg2 ] |].
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
    rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit].
    split; [split; [exact OUT| assumption]| exact OBT1].
Qed.





Lemma ff_do3t : forall ob out0 out len dist hold bits fin obF outF (x1 x6 x7 x9 x13 x23 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> (len = 0 \/ len = 1 \/ len = 2) -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out0 -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) ob) 0x22ae4 x1 (wz (out - out0)) x6 x7 x9 x13 x23 (wz len) (wz (il_NO (ix_L X) + out0 - dist)) m).
Proof using.
  intros ob out0 out len dist hold bits fin obF outF x1 x6 x7 x9 x13 x23 me m HS HM Gwin MUf WMf Ho Hol Hl Lob OBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  destruct HM as [OUT MI].
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits].
  unfold ffW in MUf.
  destruct Hl as [E0|[E1|E2]].
  - subst len. rewrite Z.add_0_r in EoutF. subst outF. cbn [Z.to_nat cblit] in EobF. subst obF.
    zs. step.
    change (bv_eqb (wz 0) (wz 0)) with true. cbv beta iota.
    apply evt_done; unfold w3_post, PC_FF_COND; do 10 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
    split; [split; [exact OUT| assumption]| exact OBT].
  - subst len.
    zs. step.
    change (bv_eqb (wz 1) (wz 0)) with false. cbv beta iota.
    assert (SR : srcn s out (FOut (out - dist)) 1) by (cbn; lia).
    pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
    step. step. chk. step. chk.
    cp_load HS OUT Gwin MUf WMf OBT SR (FOut (out - dist)) ob out 1 (il_NO (ix_L X) + out - dist) RV.
    set (v0 := fval (is_window s) ob (FOut (out - dist))) in *.
    pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK.
    zs.
    step. try rewrite le1_wz_byte by exact RV.
    out_write OUT LOB ob out v0.
    try clear SOK.
    pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
    step.
    change (negb (bv_eqb (wz 1) (wz 2))) with true. cbv beta iota.
    step.
    apply evt_done; unfold w3_post, PC_FF_COND; do 10 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
    subst obF outF. cbn [Z.to_nat cblit]. split; [split; [exact OUT| assumption]| exact OBT1].
  - subst len.
    zs. step.
    change (bv_eqb (wz 2) (wz 0)) with false. cbv beta iota.
    assert (SR : srcn s out (FOut (out - dist)) 2) by (cbn; lia).
    pose proof (srcn_succ s out (FOut (out - dist)) 2 SR ltac:(lia)) as SR1. cbn [from_succ] in SR1.
    pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
    step. step. chk. step. chk.
    cp_load HS OUT Gwin MUf WMf OBT SR (FOut (out - dist)) ob out 2 (il_NO (ix_L X) + out - dist) RV.
    set (v0 := fval (is_window s) ob (FOut (out - dist))) in *.
    pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK.
    zs. step. try rewrite le1_wz_byte by exact RV.
    out_write OUT LOB ob out v0.
    try clear SOK.
    pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
    step.
    change (negb (bv_eqb (wz 2) (wz 2))) with false. cbv beta iota.
    step. step. chk. step. chk.
    cp_load HS OUT Gwin MUf WMf OBT1 SR1 (FOut (out - dist + 1)) (arr_set ob out v0) (out + 1) 1 (il_NO (ix_L X) + out - dist + 1) RV1.
    set (v1 := fval (is_window s) (arr_set ob out v0) (FOut (out - dist + 1))) in *.
    pose proof (ff_out_store_ok X c (arr_set ob out v0) (out + 1) _ (wz (il_NO (ix_L X) + (out + 1))) OUT ltac:(lia) eq_refl) as SOK2.
    zs.
    step. try rewrite le1_wz_byte by exact RV1.
    out_write OUT LOB (arr_set ob out v0) (out + 1) v1.
    try clear SOK2.
    pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV1) as OBT2.
    zs. step.
    apply evt_done; unfold w3_post, PC_FF_COND; do 10 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
    subst obF outF. cbn [Z.to_nat cblit from_succ]. replace (out + 2) with (out + 1 + 1) by lia.
    split; [split; [exact OUT| assumption]| exact OBT2].
Qed.

Lemma ff_do3l : forall k ob out0 out len dist hold bits fin obF outF (x1 x6 x7 x9 x13 x23 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> len <= 3 * Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out0 -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) ob) 0x22a90 x1 (wz (out - out0)) x6 x7 x9 x13 x23 (wz len) (wz (il_NO (ix_L X) + out0 - dist)) m).
Proof using.
  intros k; induction k as [|k IH]; [intros; lia|].
  intros ob out0 out len dist hold bits fin obF outF x1 x6 x7 x9 x13 x23 me m HS HM Gwin MUf WMf Ho Hol H3 Hk Lob OBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  destruct HM as [OUT MI].
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits].
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (SR : srcn s out (FOut (out - dist)) len) by (cbn; lia).
  unfold ffW in MUf.
  zs. step. step. chk.
  zs. step. step. chk.
  cp_load HS OUT Gwin MUf WMf OBT SR (FOut (out - dist)) ob out len (il_NO (ix_L X) + out - dist) RV.
  set (v0 := fval (is_window s) ob (FOut (out - dist))) in *.
  pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK.
  zs.
  try rewrite le1_wz_byte by exact RV.
  out_write OUT LOB ob out v0.
  try clear SOK.
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out (FOut (out - dist)) len SR ltac:(lia)) as SR1. cbn [from_succ] in SR1.
  step. chk.
  step. chk.
  cp_load HS OUT Gwin MUf WMf OBT1 SR1 (FOut (out - dist + 1)) (arr_set ob out v0) (out + 1) (len - 1) (il_NO (ix_L X) + out - dist + 1) RV0.
  set (v1 := fval (is_window s) (arr_set ob out v0) (FOut (out - dist + 1))) in *.
  pose proof (ff_out_store_ok X c (arr_set ob out v0) (out + 1) _ (wz (il_NO (ix_L X) + (out + 1))) OUT ltac:(lia) eq_refl) as SOK2.
  zs. step. try rewrite le1_wz_byte by exact RV0.
  out_write OUT LOB (arr_set ob out v0) (out + 1) v1.
  try clear SOK2.
  pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
  pose proof (srcn_succ s (out + 1) (FOut (out - dist + 1)) (len - 1) SR1 ltac:(lia)) as SR2. cbn [from_succ] in SR2.
  replace (out - dist + 1 + 1) with (out - dist + 2) in SR2 by lia.
  step. chk.
  step. step. chk.
  cp_load HS OUT Gwin MUf WMf OBT2 SR2 (FOut (out - dist + 2)) (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) (len - 1 - 1) (il_NO (ix_L X) + out - dist + 2) RV1.
  set (v2 := fval (is_window s) (arr_set (arr_set ob out v0) (out + 1) v1) (FOut (out - dist + 2))) in *.
  pose proof (ff_out_store_ok X c (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) _ (wz (il_NO (ix_L X) + (out + 1 + 1))) OUT ltac:(lia) eq_refl) as SOK3.
  zs. step. try rewrite le1_wz_byte by exact RV1.
  out_write OUT LOB (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2.
  try clear SOK3.
  pose proof (obt_step _ _ v2 OBT2 ltac:(rewrite !arr_len_set; lia) RV1) as OBT3.
  pose proof (srcn_succ s (out + 1 + 1) (FOut (out - dist + 2)) (len - 1 - 1) SR2 ltac:(lia)) as SR3. cbn [from_succ] in SR3.
  assert (Lob3 : arr_len (arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) = Z.of_nat (length (ix_rest0 X))) by (rewrite !arr_len_set; exact Lob).
  assert (EobF3 : obF = cblit (is_window s) (FOut (out + 1 + 1 + 1 - dist)) (arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) (out + 1 + 1 + 1) (Z.to_nat (len - 3))).
  { rewrite EobF. replace (Z.to_nat len) with (S (S (S (Z.to_nat (len - 3))))) by lia. cbn [cblit from_succ].
    replace (out - dist + 1 + 1 + 1) with (out + 1 + 1 + 1 - dist) by lia. replace (out - dist + 1 + 1) with (out - dist + 2) by lia. reflexivity. }
  step. step.
  rewrite ltu_lit by lia.
  destruct (2 <? len + -3) eqn:KB.
  - apply Z.ltb_lt in KB.
    eapply evt_eq; [| eapply (IH (arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) out0 (out + 1 + 1 + 1) (len - 3) dist hold bits fin obF outF _ _ _ _ _ _ me _)].
    all: try exact HS.
    all: try (split; [exact OUT| assumption]).
    all: try exact Gwin.
    all: try exact MUf.
    all: try exact WMf.
    all: try (split; lia).
    all: try lia.
    all: try exact Lob3.
    all: try exact OBT3.
    all: try assumption.
    all: try exact EobF3.
    all: try exact EoutF.
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]. all: try ffreg2.
    all: match goal with |- ?G => fail 0 "REMG" G end.
  - apply Z.ltb_ge in KB.
    eapply evt_eq; [| eapply (ff_do3t (arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) out0 (out + 1 + 1 + 1) (len - 3) dist hold bits fin obF outF _ _ _ _ _ _ me _)].
    all: try exact HS.
    all: try (split; [exact OUT| assumption]).
    all: try exact Gwin.
    all: try exact MUf.
    all: try exact WMf.
    all: try (split; lia).
    all: try lia.
    all: try exact Lob3.
    all: try exact OBT3.
    all: try assumption.
    all: try exact EobF3.
    all: try exact EoutF.
    all: try (right; right; lia).
    all: try (right; left; lia).
    all: try (left; lia).
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]. all: try ffreg2.
    all: match goal with |- ?G => fail 0 "REMG" G end.
Qed.

Lemma ff_do3 : forall ob out len dist hold bits fin obF outF (x1 x5 x6 x7 x9 x13 x29 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) PC_FF_OUT x1 x5 x6 x7 x9 x13 (wz dist) (wz len) x29 m).
Proof using.
  intros ob out len dist hold bits fin obF outF x1 x5 x6 x7 x9 x13 x29 me m HS HM Gwin MUf WMf Ho Hol H3 Lob OBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  pose proof HM as [OUT MI].
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits].
  unfold ffW in MUf.
  zs.
  destruct (bv_ltu (wz (il_NO (ix_L X) + out)) (wz dist)) eqn:K0; [exfalso; rewrite ltu_lit in K0 by lia; apply Z.ltb_lt in K0; lia | cbv beta iota].
  zs. step. step. try zs. step.
  assert (NE : (Z.lxor (il_NO (ix_L X) + out) dist <? 1) = false).
  { apply Z.ltb_ge. pose proof (Z.lxor_nonneg (il_NO (ix_L X) + out) dist) as N0.
    assert (Z.lxor (il_NO (ix_L X) + out) dist <> 0) as N1.
    { intro H. pose proof (f_equal (fun z => Z.lxor z dist) H) as H2; cbv beta in H2. rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r, Z.lxor_0_l in H2. lia. }
    lia. }
  rewrite NE, (proj2 (Z.ltb_lt 0 (il_NO (ix_L X) + out)) ltac:(lia)). cbn [Z.b2z].
  change (Z.lxor 1 0) with 1. change (bv_eqb (wz 1) (wz 0)) with false. cbv beta iota.
  zs. step.
  eapply evt_eq; [| eapply (ff_do3l (Z.to_nat len) ob out out len dist hold bits fin obF outF _ _ _ _ _ _ me m)].
  all: try assumption.
  all: try lia.
  all: try (split; lia).
  all: try (unfold PC_FF_OUT; reflexivity).
  eapply FFL_intro2; cbn [f_hold f_in f_out f_bits].
  all: try ffreg2.
  all: try (f_equal; rewrite unsigned_lit by lia; lia).
Qed.
End W3.
