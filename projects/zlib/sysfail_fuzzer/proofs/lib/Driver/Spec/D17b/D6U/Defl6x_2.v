(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6w_4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6x_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_4_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
Import ListNotations.

Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Unset Lia Cache. Unset Nia Cache.

Section FXG.

Section Walk.

Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).

Local Abbreviation PBL := (ds_lit_bufsize ds * 4).

Definition HI (X : deflate_state) : Prop :=
  0 <= ds_bi_valid X < 8 /\ 0 <= ds_bi_buf X < 2 ^ 16 /\ ds_pending_out X = 0
  /\ 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm X) < 2 ^ 64.

Lemma tfb_id : forall X, 0 <= ds_bi_valid X < 8 -> tr_flush_bits X = X.
Proof.
  intros X H. unfold tr_flush_bits, bi_flush.
  rewrite (proj2 (Z.eqb_neq (ds_bi_valid X) 16) ltac:(lia)), (proj2 (Z.leb_gt 8 (ds_bi_valid X)) ltac:(lia)).
  reflexivity.
Qed.

Lemma HI_put_byte : forall X c, HI X -> HI (put_byte X c).
Proof.
  intros X c (B1 & B2 & Po & Av & Tt). unfold HI.
  rewrite DeflateSetters.bi_valid_put_byte, DeflateSetters.bi_buf_put_byte, DeflateSetters.pending_out_put_byte,
          DeflateSetters.strm_put_byte. repeat split; lia.
Qed.

Lemma HI_adler : forall X v, HI X -> HI (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros X v (B1 & B2 & Po & Av & Tt). unfold HI.
  rewrite DeflateSetters.bi_valid_set_strm, DeflateSetters.bi_buf_set_strm, DeflateSetters.pending_out_set_strm,
          DeflateSetters.strm_set_strm. revert Av Tt. destruct (ds_strm X). cbn. intros. repeat split; lia.
Qed.

Lemma HI_status : forall X v, HI X -> HI (set_status X v).
Proof. intros X v H. destruct X. exact H. Qed.

Lemma HI_gzindex : forall X v, HI X -> HI (set_gzindex X v).
Proof. intros X v H. destruct X. exact H. Qed.

Lemma HI_flush : forall X, HI X -> 0 <= ds_pending X < 2 ^ 31 -> ds_pending (flush_pending X) = 0 -> HI (flush_pending X).
Proof.
  intros X HX Hp. pose proof HX as (B1 & B2 & Po & Av & Tt).
  unfold flush_pending. rewrite (tfb_id X B1). cbv zeta. rewrite wrap32_mod, (Z.mod_small (ds_pending X)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [L|L];
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [Z0|Z0] end;
     [intros _; exact HX|]);
    dsred;
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [P0|P0] end;
     intros H0; [| dsred in H0; lia]);
    unfold HI; dsred; cbn [cs_avail_out cs_total_out cset_avail_out cset_total_out];
    rewrite ?DeflateSetters.cs_avail_out_cs_emit, ?DeflateSetters.cs_total_out_cs_emit; repeat split;
    rewrite ?wrap64_mod; try lia;
    apply Z.mod_pos_bound; lia.
Qed.

Definition hc_bytes (X : deflate_state) : deflate_state :=
  let a := cs_adler (ds_strm X) in
  let s := put_byte (put_byte X (Z.land a 255)) (Z.land (Z.shiftr a 8) 255) in
  set_strm s (cset_adler (ds_strm s) crc32_init).

Definition hc_fin (s : deflate_state) : deflate_state * bool :=
  let x := flush_pending (set_status s BUSY_STATE) in (x, negb (ds_pending x =? 0)).

Definition gzx_hcrc (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  if negb (gzh_hcrc h =? 0) then
    if ds_pending_buf_size X <? ds_pending X + 2 then
      let x := flush_pending X in
      if negb (ds_pending x =? 0) then (x, true) else hc_fin (hc_bytes x)
    else hc_fin (hc_bytes X)
  else hc_fin X.

Lemma gzx_hcrc_eq : forall h X, ds_status X = HCRC_STATE ->
  deflate_hcrc_state h X = let '(st, b) := gzx_hcrc h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof.
  intros h X Hs. unfold deflate_hcrc_state. rewrite Hs, Z.eqb_refl.
  unfold gzx_hcrc, hc_fin, hc_bytes, need_room.
  destruct (gzh_hcrc h =? 0); cbn [negb];
    [ | destruct (ds_pending_buf_size X <? ds_pending X + 2); [destruct (ds_pending (flush_pending X) =? 0) |]];
    cbv beta iota zeta; cbn [negb];
    repeat match goal with |- context [if (?a =? 0) then _ else _] => destruct (a =? 0) end; reflexivity.
Qed.

Lemma fp_counts : forall X, HI X -> 0 <= ds_pending X < 2 ^ 31 ->
  0 <= ds_pending (flush_pending X) <= ds_pending X /\ cs_adler (ds_strm (flush_pending X)) = cs_adler (ds_strm X).
Proof.
  intros X HX Hp. pose proof HX as (B1 & B2 & Po & Av & Tt).
  unfold flush_pending. rewrite (tfb_id X B1). cbv zeta. rewrite wrap32_mod, (Z.mod_small (ds_pending X)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [L|L];
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [Z0|Z0] end;
     [split; [lia | reflexivity]|]);
    dsred;
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [P0|P0] end);
    dsred; cbn [cs_adler cset_avail_out cset_total_out]; rewrite ?DeflateSetters.cs_adler_cs_emit; split; lia.
Qed.

Definition SI (Y : deflate_state) (beg : Z) : Prop :=
  HI Y /\ 0 <= beg <= ds_pending Y /\ ds_pending Y <= PBL /\ ds_pending_buf_size Y = PBL
  /\ 0 <= cs_adler (ds_strm Y) < 2 ^ 64
  /\ (forall i, 0 <= i < ds_pending Y -> 0 <= arr_get (ds_pending_buf Y) i < 256)
  /\ arr_len (ds_pending_buf Y) = PBL.

Lemma SI_copy : forall Y beg g v, SI Y beg -> ds_pending Y < PBL -> SI (put_byte (set_gzindex Y g) v) beg.
Proof.
  intros Y beg g v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Hlt.
  assert (E1 : ds_pending (set_gzindex Y g) = ds_pending Y) by (dsred; reflexivity).
  assert (E2 : ds_pending_buf (set_gzindex Y g) = ds_pending_buf Y) by (dsred; reflexivity).
  unfold SI. split; [apply HI_put_byte, HI_gzindex; exact HY|].
  rewrite DeflateSetters.pending_put_byte, E1. split; [lia|]. split; [lia|].
  split; [unfold put_byte; dsred; exact Hpbs|].
  split; [rewrite DeflateSetters.strm_put_byte; dsred; exact Had|].
  split; [| rewrite Defl6x_1.pblen_put, E2; exact Hlen].
  intros i Hi. apply Defl6x_1.pb_put; [rewrite E1, E2; exact Hby | rewrite E1, E2; lia |].
  rewrite DeflateSetters.pending_put_byte, E1. lia.
Qed.

Lemma SI_adler : forall Y beg v, SI Y beg -> 0 <= v < 2 ^ 64 -> SI (set_strm Y (cset_adler (ds_strm Y) v)) beg.
Proof.
  intros Y beg v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Hv. unfold SI.
  assert (Ea : cs_adler (cset_adler (ds_strm Y) v) = v) by (destruct (ds_strm Y); reflexivity).
  split; [apply HI_adler; exact HY|]. dsred. try rewrite Ea.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption; intros i Hi; apply Hby; lia.
Qed.

Lemma SI_sg : forall Y beg v w, SI Y beg -> SI (set_status (set_gzindex Y w) v) (ds_pending (set_status (set_gzindex Y w) v)).
Proof.
  intros Y beg v w (HY & Hb & Hp & Hpbs & Had & Hby & Hlen). unfold SI.
  split; [apply HI_status, HI_gzindex; exact HY|]. dsred.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
Qed.

End Walk.

End FXG.
