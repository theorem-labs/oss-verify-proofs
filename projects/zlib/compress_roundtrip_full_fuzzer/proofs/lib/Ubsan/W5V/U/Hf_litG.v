(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Hf_litG — deflate_huff's literal at every deflateInit2 geometry, on the UBSan round-trip image
      (                  , the roots pilot,           s1; the U twin of plain              ).

    UBSan code         ..         (w5u/startup-dis/all.dis): match_length = 0 ([sw zero,160(s0)]); window[strstart]
    behind the UBSan pointer checks (window + strstart: no wrap, non-null); _tr_tally_lit: the three sym_buf bytes
    (0, 0, c) at sym_buf + sym_next, each behind the same checks (sym_buf = s->sym_buf at s + 5888, sym_next at
    s + 5900); dyn_ltree[c].Freq + 1 (index bound against s5); lookahead - 1 and strstart + 1; then sym_next = sym_end
    (s + 5904) goes to the flush site         with a0 = the new strstart, anything else back to the head        .
    The state is [tlit1 (set_match_length X 0)], as plain's.  Every UBSan branch goes to the trap at         and is not
    taken under the invariant.  The statement is plain's [huff_litG] over this U kit (frame padding [fj], [flush] in
    the kit's shapes).
    Guides: plain ZL2D3/Hf_litG.v (the same step at G on the plain code); W5V/U/Zg_fast_litG.v (deflate_fast's
    literal at G on this image, accepted: the same _tr_tally_lit pattern and UBSan checks).  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma hl_ltu_addG : forall a b, 0 <= a -> 0 <= b -> a + b < 2^64 -> bv_ltu (wz (a + b)) (wz a) = false.
Proof.
  intros a b Ha Hb Hab. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.

Ltac hl_gAdd := zstep; lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota | symmetry; apply hl_ltu_addG; lia] end.

Ltac hl_brF := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota | symmetry; unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?signed_wz, ?unsigned_lit by lia; solve_cond_rec] end.

Ltac hl_adv := lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      lazymatch c with
      | bv_eqb (wz (Z.lxor _ _)) _ => first [ gX | (rewrite xor_guard by lia; replace (bv_eqb (wz 1) (wz 0)) with false by reflexivity; cbv iota) ]
      | bv_ltu (wz (18446744073709551615 - _)) (wz (_ ≪ 2)) => (replace c with false; [cbv iota | symmetry; unfold bv_ltu; rewrite !unsigned_lit by (rewrite ?Z.shiftl_mul_pow2 by lia; lia); apply Z.ltb_ge; rewrite ?Z.shiftl_mul_pow2 by lia; lia])
      | bv_ltu _ _ => (replace c with false; [cbv iota | symmetry; apply hl_ltu_addG; lia])
      | bv_eqb (wz 1) (wz 0) => (replace c with false by reflexivity; cbv iota)
      | _ => first [ hl_brF | gF ]
      end
  | _ => zs
  end.

Ltac hl_fin := repeat (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => hl_adv end).

Section HLIT.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
  (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Lemma huff_litG : forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv (set_match_length X 0) -> 1 <= ds_lookahead X -> ds_w_size X = WS -> ds_lit_bufsize X = LB ->
  (ds_sym_next X + 3 <> ds_sym_end X ->
     HKG L WS HS LB flush rest0 lo r fj F fc me Q Z_HUFF_HEAD (tlit1 (set_match_length X 0))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> HKAG L WS HS LB flush rest0 lo r fj F fc me Q (tlit1 (set_match_length X 0))) ->
  HKG L WS HS LB flush rest0 lo r fj F fc me Q Z_HUFF_LIT X.
Proof using All.
  intros Q X SV LA1 Ews LBS K1 K2. unfold HKG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  dsred in Rstr. dsred in Rsl. dsred in Rlook. dsred in Rih. dsred in Rhm. dsred in Rwm. dsred in Rhs. dsred in Rms.
  dsred in Rlazy. dsred in Rsn. dsred in Rse. dsred in Rwb. dsred in Rhb. dsred in Rpb. dsred in Rlfc. dsred in Rdfc. clear Rml.
  rewrite Ews in *.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_D GD. open_pendG Gpend. open_ct Glt. open_winG Gwin.
  pose proof (lng_pend _ LENS) as Lpend. pose proof (lng_ltf _ LENS) as Lltf.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold hufR. unfold huff_frame in FR. unfold slow_WG in MU. unfold Z_HUFF_LIT.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  do 4 zs. hl_gAdd. do 2 zs. zstep. gX. rewrite ?Z.mod_small by lia.
  pose proof (u8arr_read usegs _ (dl_Aw L) (av8 (ds_window X) (2 * ds_w_size X)) (ds_strstart X) (Z_to_bv 8 (arr_get (ds_window X) (ds_strstart X))) (wa (dl_Aw L + ds_strstart X)) Gwin (av8_nth (ds_window X) (2 * ds_w_size X) (ds_strstart X) ltac:(lia)) ltac:(lia) eq_refl) as RD.
  gF.
  do 3 zs.
  cbv beta.
  rewrite (bv8_small (arr_get (ds_window X) (ds_strstart X))) by (apply Rwb; lia). clear RD.
  pose proof (Rwb (ds_strstart X) ltac:(lia)) as Rc.
  do 3 zs. hl_gAdd. do 2 zs. zstep. gX. gF.
  pb_store Gpend (ds_pending_buf X) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0) ltac:(reflexivity).
  do 14 hl_adv.
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0)) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0) ltac:(reflexivity).
  repeat hl_adv.
  remember (arr_get (ds_window X) (ds_strstart X)) as c eqn:Ec.
  assert (Ewc : wrap8 c = c) by (apply wrap8_id; lia).
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0)) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0))
    (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 c)) ltac:(rewrite unsigned_lit by lia; rewrite !Ewc; reflexivity).
  pose proof (u16arr_read usegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * wrap8 c)
                (wz (arr_get (ds_dyn_ltree_fc X) (wrap8 c))) (wa (dl_As L + 212 + 4 * c)) Glt
                (avct_nth_fc _ _ 573 (wrap8 c) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  do 3 hl_adv. replace (wz (dl_As L + 212 + c ≪ 2)) with (wz (dl_As L + 212 + 4 * c)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  zs. clear RD.
  do 3 hl_adv.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).
  do 6 zs.
  name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : HINVG L WS HS LB flush rest0 lo r fj me (tlit1 (set_match_length X 0)) mB).
  { subst c. unfold tlit1. cbv zeta.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1 | exact GEO].
    - split; [unfold tlit1; cbv zeta; exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - unfold Z_HUFF_HEAD, HKG, hufR in K1. eapply (K1 ltac:(lia)). exact SI'.
  - specialize (K2 ltac:(lia)). unfold Z_HUFF_FBA, HKAG, hufR in K2.
    replace (ds_strstart (tlit1 (set_match_length X 0))) with (ds_strstart X + 1) in K2 by reflexivity.
    eapply K2. exact SI'.
Qed.
End HLIT.
