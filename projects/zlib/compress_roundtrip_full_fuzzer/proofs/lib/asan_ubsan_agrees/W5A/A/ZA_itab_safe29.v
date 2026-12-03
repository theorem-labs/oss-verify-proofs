(* g-residue            (ASan 1.4,           s1        (B)): the bounds 1.4's inflate_table needs on the symbols its
   table loop reads.
   - LENS: 1.4's inflate_table.lext ends 16, 71, 77 where the model (Z/Inftrees) says 16, 203, 77.  The code never
     reads entries 29 / 30, because inflate rejects nlen > 286 and the loop reads only symbols below codes.
   - CODES: 1.4 sets base = extra = 0 for CODES ("dummy value--not used"), so the loop's extra / base read must be
     unreachable there: every symbol read is below codes <= 19 < match = 20.
   This text proves both facts about the model run.  Its section T1 is the infrastructure part of
   W5P/Z/RefInflateSafeIT.v (w5-carry r2, source md5                                 ), with the type hypothesis
   weakened to the one fact used (CODES -> codes <= 19), plus it_w29 / it_loop29 / it_safe29 and their proofs.
   No model text is changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItMath.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItSort.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItSimPre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItSim1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItSim2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItCover.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItTable.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItableModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Ltac bsplit := repeat (apply andb_true_intro; split).
Local Ltac blia := first [apply Z.leb_le | apply Z.ltb_lt | apply Z.eqb_eq]; lia.

(* the bound of one loop step: for LENS a symbol w >= 257 has w - 257 < 29; for CODES every symbol is below 19 *)
Definition it_w29 (x : ItCtx) (st : ItSt) : bool :=
  if codetype_eqb (x_ty x) LENS then
    let w := arr_get (t_work st) (t_sym st) in (w + 1 <? 257) || (w - 257 <? 29)
  else if codetype_eqb (x_ty x) CODES then
    let w := arr_get (t_work st) (t_sym st) in w + 1 <? 20
  else true.

Fixpoint it_loop29 (k : nat) (x : ItCtx) (st : ItSt) : bool :=
  match k with
  | O => true
  | S k' => it_w29 x st && match it_step x st with ItCont st' => it_loop29 k' x st' | _ => true end
  end.

Lemma it_loop29_S : forall k x st,
  it_loop29 (S k) x st = it_w29 x st && match it_step x st with ItCont st' => it_loop29 k x st' | _ => true end.
Proof. reflexivity. Qed.

Lemma it_loop29_dists : forall k x st, x_ty x = DISTS -> it_loop29 k x st = true.
Proof.
  induction k as [|k IH]; intros x st H; [reflexivity|].
  rewrite it_loop29_S. unfold it_w29. rewrite H. cbn [codetype_eqb andb].
  destruct (it_step x st); [apply IH; exact H| reflexivity| reflexivity].
Qed.

(* the shape of it_safe, keeping only what reaches the loop, with it_loop29 in place of it_loop_ok *)
Definition it_safe29 (ty : codetype) (lens : arr) (lens_ofs codes : Z)
           (tbl : arr) (table bits : Z) (work : arr) : bool :=
  if codetype_eqb ty DISTS then true else
  let count := itm_count lens lens_ofs codes in
  let max := itm_max count in
  if max =? 0 then true
  else
  let min := itm_min count max in
  let root := itm_root bits max min in
  if itm_reject ty max (it_left_check count) then true
  else if it_not_enough ty (itm_used root) then true
  else it_loop29 (Z.to_nat (codes + 1)) (itm_ctx ty lens lens_ofs table root max)
                 (itm_st0 min table root count tbl (itm_work lens lens_ofs codes (itm_offs count) work)).

Section T1.
  Variable ty : codetype.
  Variable lens : arr.
  Variable lens_ofs : Z.
  Variable codes : Z.
  Variable ll : list Z.
  Variable wl : list Z.
  Variable table : Z.
  Variable bits : Z.
  Variable tbl : arr.
  Variable work : arr.
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens i <= 15.
  Hypothesis Ell : ll = lens_list lens lens_ofs codes.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hty19 : ty = CODES -> codes <= 19.
  Hypothesis Hbits : 1 <= bits <= 15.
  Hypothesis HWN : codes <= arr_len work.

  Let HW := HW lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.
  Let HL := HL lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.
  Let Hll' := ItSimPre.Hll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.

  Local Notation NZ := (NZ wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation MINL := (MINL wl).
  Local Notation wsym := (wsym wl ll).

  Lemma NC_ll' : NC ll = codes.
  Proof. exact (NC_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl). Qed.

  Section Loop.
    Variable root : Z.
    Hypothesis Hroot : MINL <= root <= MAXL.
    Hypothesis HM1 : 1 <= MAXL.
    Hypothesis HK : TM wl MAXL <= 2 ^ MAXL.

    Local Notation XX := (X ty lens lens_ofs wl table root).
    Local Notation SM := (StM ll wl table root).

    (* the table loop reads work[k] = wsym k, a symbol below codes *)
    Lemma loop29 : forall n k st, 0 <= k < NZ -> SM k st -> (ty = LENS -> codes <= 286) ->
      it_loop29 n XX st = true.
    Proof.
      induction n as [|n IH]; intros k st Hk SMk H286; [reflexivity|].
      rewrite it_loop29_S.
      assert (W29 : it_w29 XX st = true).
      { pose proof (wsym_facts ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty19 k Hk) as [WR _].
        destruct st as [huff sym len next cur drp lw usd mn cnt tb wk].
        pose proof SMk as (Eh & Es & El & En & Ec & Ed & Elw & Eu & Lc & Hc & Hw).
        cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work] in *.
        unfold it_w29. cbv beta iota delta [x_ty ItSim2.X]. cbn [t_work t_sym].
        subst sym. rewrite (Hw k Hk).
        destruct (codetype_eqb ty LENS) eqn:EL.
        - assert (ETy : ty = LENS) by (destruct ty; cbn in EL; congruence). specialize (H286 ETy).
          destruct (Z.ltb_spec (wsym k + 1) 257) as [_|_]; [reflexivity|]. cbn [orb]. apply Z.ltb_lt. lia.
        - destruct (codetype_eqb ty CODES) eqn:EC; [| reflexivity].
          assert (ETy : ty = CODES) by (destruct ty; cbn in EC; congruence). pose proof (Hty19 ETy).
          apply Z.ltb_lt. lia. }
      rewrite W29. cbn [andb].
      pose proof (trip_spec ty lens lens_ofs codes ll wl table root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty19 k st Hk SMk) as TS.
      destruct (it_step XX st) as [st'|st'|st']; [| reflexivity | reflexivity].
      destruct TS as (Hk1 & _ & SM' & _ & _).
      exact (IH (k + 1) st' ltac:(lia) SM' H286).
    Qed.
  End Loop.

  Hypothesis H286 : ty = LENS -> codes <= 286.

  (* RefInflateSafeIT.it_safe_main's path to the loop, ending in loop29 *)
  Theorem it_safe29_main : it_safe29 ty lens lens_ofs codes tbl table bits work = true.
  Proof.
    unfold it_safe29. destruct (codetype_eqb ty DISTS); [reflexivity|].
    all: pose proof (count_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) as [CL CC].
    all: set (C := CNT lens lens_ofs codes) in CL, CC.
    all: pose proof (MAXL_spec wl HW HL) as [M1 [M2 M3]].
    all: pose proof (NZ_le_codes lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) as NZC0.
    all: unfold itm_count; change (it_count lens lens_ofs codes (it_zero_count (arr_make 16 0))) with C.
    all: cbv zeta; unfold itm_max; rewrite (find_max_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC).
    all: destruct (Z.eqb_spec MAXL 0) as [HM0|HM0]; [reflexivity|].
    all: assert (HM1 : 1 <= MAXL) by lia.
    all: unfold itm_min; rewrite (find_min_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC HM1).
    all: unfold itm_reject; rewrite (left_check_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC).
    all: pose proof (LEFT_sign wl HW HL) as [LS1 [LS2 LS3]].
    all: destruct (Z.ltb_spec (LEFT wl) 0) as [HL0|HL0]; [reflexivity|].
    all: assert (HK : TM wl MAXL <= 2 ^ MAXL) by lia.
    all: destruct ((0 <? LEFT wl) && (codetype_eqb ty CODES || negb (MAXL =? 1))) eqn:Hrej; [reflexivity|].
    all: pose proof (offs_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC) as [OL OC].
    all: unfold itm_offs; change (it_offs C (arr_make 16 0)) with (OFS C); set (O := OFS C) in OL, OC |- *.
    all: assert (ER : itm_root bits MAXL MINL = ROOT wl bits) by
           (pose proof (MINL_spec wl HW HL HM1) as [A _]; unfold itm_root, ROOT;
            destruct (Z.ltb_spec MAXL bits); [destruct (Z.ltb_spec MAXL MINL) | destruct (Z.ltb_spec bits MINL)]; lia).
    all: rewrite ER; pose proof (ROOT_range ty lens lens_ofs codes ll wl bits Hcodes Hlens Ell Ewl Hty19 Hbits HM1) as RR.
    all: set (root := ROOT wl bits) in *.
    all: pose proof (root_range wl HW HL root RR HM1) as RR2.
    all: destruct (it_not_enough ty (itm_used root)) eqn:NE0; [reflexivity|].
    all: unfold itm_ctx, itm_used; rewrite shl32_pow2 by (pose proof (root_range wl HW HL root RR HM1); lia).
    all: change (mkItCtx ty lens lens_ofs table root MAXL (2 ^ root - 1)) with (X ty lens lens_ofs wl table root).
    all: unfold itm_work, itm_st0, itm_used; rewrite (sort_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl O work OL OC).
    all: rewrite shl32_pow2 by (pose proof (root_range wl HW HL root RR HM1); lia).
    all: pose proof (NZ_pos wl HW HL HM1) as NP.
    all: apply (loop29 root RR HM1 HK (Z.to_nat (codes + 1)) 0); [lia | | exact H286].
    all: unfold StM; cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_count t_work].
    all: pose proof (lay_inv wl HW HL root RR HM1 0 ltac:(lia)) as [LI _].
    all: assert (HS : islong wl root 0 = false) by (unfold islong; rewrite (len_at_0 wl HW HL HM1); apply Z.ltb_ge; lia).
    all: destruct (LI HS) as [N0 [C0 U0]]; rewrite N0, C0, U0; unfold ItDefs.drop, ItDefs.low; rewrite HS.
    all: rewrite (len_at_0 wl HW HL HM1).
    all: repeat split; try reflexivity; try lia.
    all: first
      [ intros l Hl; rewrite CC by lia; unfold REM; rewrite (len_at_0 wl HW HL HM1);
        pose proof (MINL_spec wl HW HL HM1) as [A [B D]]; unfold rank_at; rewrite (len_at_0 wl HW HL HM1);
        rewrite (OFF_below_MINL wl HW HL MINL) by lia;
        destruct (Z.ltb_spec l MINL); [apply D; lia|]; destruct (Z.eqb_spec l MINL); [subst; lia | reflexivity]
      | intros j Hj; rewrite Ewl in Hj |- *; apply (sorted_work ll Hll'); [|exact Hj];
        pose proof (NZ_le_NC ll Hll') as NN; rewrite NC_ll' in NN; lia ].
  Qed.
End T1.

(* the facts it_safe29_main needs, in the terms of lens / codes *)
Theorem it_safe29_intro : forall (ty : codetype) (lens : arr) (lens_ofs codes : Z) (tbl : arr) (table bits : Z) (work : arr),
    0 <= codes <= 288 -> (forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens i <= 15) ->
    (ty = CODES -> codes <= 19) -> 1 <= bits <= 15 -> codes <= arr_len work -> (ty = LENS -> codes <= 286) ->
    it_safe29 ty lens lens_ofs codes tbl table bits work = true.
Proof.
  intros ty lens lens_ofs codes tbl table bits work Hcodes Hlens H19 Hbits HWN H286.
  exact (it_safe29_main ty lens lens_ofs codes (lens_list lens lens_ofs codes) (wl_of (lens_list lens lens_ofs codes))
           table bits tbl work Hcodes Hlens eq_refl eq_refl H19 Hbits HWN H286).
Qed.

(* it_safe29 from what the inflate_table call contract holds plus the caller's bound *)
Lemma it_safe29_of_contract : forall ty lens lens_ofs codes tbl table bits work,
  0 <= lens_ofs -> 0 <= codes -> 288 <= arr_len work ->
  (forall i, 0 <= arr_get lens i) -> (forall i, 0 <= i < codes -> arr_get lens (lens_ofs + i) <= 15) ->
  ((ty = LENS -> codes <= 286) /\ (ty = CODES -> codes <= 19) /\ (ty <> DISTS -> 1 <= bits <= 15)) ->
  it_safe29 ty lens lens_ofs codes tbl table bits work = true.
Proof.
  intros ty lens lens_ofs codes tbl table bits work Hofs Hc HW288 TY L15 (H286 & H19 & HB).
  destruct ty; [| | reflexivity].
  all: assert (Hcb : codes <= 288) by first [ pose proof (H19 eq_refl); lia | pose proof (H286 eq_refl); lia ].
  all: apply it_safe29_intro;
    [ lia
    | intros i Hi; split; [exact (TY i)|]; replace i with (lens_ofs + (i - lens_ofs)) by lia; apply L15; lia
    | exact H19
    | apply HB; discriminate
    | lia
    | exact H286 ].
Qed.

(* the loop part of it_safe29, in the shape of ItableModel.it_safe_sort, for the walk *)
Lemma it_safe29_loop : forall ty lens lens_ofs codes tbl table bits work,
  it_safe29 ty lens lens_ofs codes tbl table bits work = true -> ty <> DISTS ->
  let count := itm_count lens lens_ofs codes in let max := itm_max count in
  let min := itm_min count max in let root := itm_root bits max min in
  max <> 0 -> itm_reject ty max (it_left_check count) = false -> it_not_enough ty (itm_used root) = false ->
  it_loop29 (Z.to_nat (codes + 1)) (itm_ctx ty lens lens_ofs table root max)
            (itm_st0 min table root count tbl (itm_work lens lens_ofs codes (itm_offs count) work)) = true.
Proof.
  intros ty lens lens_ofs codes tbl table bits work S ND count max min root NZ RJ NE.
  assert (ED : codetype_eqb ty DISTS = false) by (destruct ty; try reflexivity; exfalso; apply ND; reflexivity).
  unfold it_safe29 in S. rewrite ED in S. cbv zeta in S. fold count max min root in S.
  rewrite (proj2 (Z.eqb_neq max 0) NZ), RJ, NE in S. cbn iota in S. exact S.
Qed.
