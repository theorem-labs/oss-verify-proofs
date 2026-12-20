
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_Hf_lit — deflate_huff's literal on gzio_fuzzer's patched UBSan link (0x214f4 .. 0x215e8)
    (U-B2 row 15, port-design, 2026-10-22)

    The U twin of the plain lineage's GzDA.Hf_lit: match_length = 0, then _tr_tally_lit on window[strstart] (the
    three sym_buf bytes and the dyn_ltree count), lookahead - 1 and strstart + 1; the state is
    [tlit1 (set_match_length X 0)].  Every pointer step carries UBSan's overflow check (to the trap 0x217ec), which
    [uwalk] discharges.  sym_next == sym_end goes to the flush site 0x215ec, anything else back to the head. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit
  Z_ukit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_Hf_defs UW_Hf_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** UBSan's pointer-overflow bound [~p < q] (p + q below 2^64) is false *)
Lemma ltu_notb_false : forall a b, 0 <= a -> 0 <= b -> a + b < 2 ^ 64 ->
  bv_ltu (wz (18446744073709551615 - a)) (wz b) = false.
Proof.
  intros a b Ha Hb Hab. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.

Section HLIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma huffU_lit : forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv (set_match_length X 0) -> 1 <= ds_lookahead X -> ds_w_size X = 32768 -> ds_lit_bufsize X = 16384 ->
  (ds_sym_next X + 3 <> ds_sym_end X -> HKU L flush rest0 lo r fj F fc me Q UH_HEAD (tlit1 (set_match_length X 0))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> HKAU L flush rest0 lo r fj F fc me Q (tlit1 (set_match_length X 0))) ->
  HKU L flush rest0 lo r fj F fc me Q UH_LIT X.
Proof using CTX inp.
  intros Q X SV LA1 WS LBS K1 K2. unfold HKU. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  rename m' into m.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  dsred in Rstr. dsred in Rsl. dsred in Rlook. dsred in Rih. dsred in Rhm. dsred in Rwm. dsred in Rhs. dsred in Rms.
  dsred in Rlazy. dsred in Rsn. dsred in Rse. dsred in Rwb. dsred in Rhb. dsred in Rpb. dsred in Rlfc. dsred in Rdfc.
  clear Rml.
  rewrite WS in *.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD. open_pend Gpend. open_ct Glt. open_win Gwin.
  pose proof (ln_pend _ LENS) as Lpend. pose proof (ln_ltf _ LENS) as Lltf.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold hufRU. unfold huffU_frame in FR. unfold slow_W in MU. unfold UH_LIT.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968);
    (dl_Ab L, dl_Ab L + 65536)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x94)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x94)%Z). rewrite ?Z.mod_small by lia.
  ld8 Gwin (ds_window X) 65536 (dl_Aw L) (ds_strstart X) ltac:(apply Rwb; lia).
  pose proof (Rwb (ds_strstart X) ltac:(lia)) as Rc.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0xbc)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0xbc)%Z).
  pb_store Gpend (ds_pending_buf X) 65536 (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0) ltac:(reflexivity).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0xec)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0xec)%Z).
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0)) 65536 (dl_Ab L)
    (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0) ltac:(reflexivity).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x120)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x120)%Z).
  remember (arr_get (ds_window X) (ds_strstart X)) as c eqn:Ec.
  assert (Ewc : wrap8 c = c) by (apply wrap8_id; lia).
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0))
    (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0))
    65536 (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 c))
    ltac:(rewrite unsigned_lit by lia; rewrite !Ewc; reflexivity).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x12c)%Z) UH_TRAP.
  (* UBSan's bound on dyn_ltree + 4c: ~(s + 212) < 4c never holds *)
  replace (bv_ltu (wz (18446744073709551615 - (dl_As L + 212))) (wz (c ≪ 2))) with false
    by (symmetry; apply ltu_notb_false; rewrite ?Z.shiftl_mul_pow2 by lia; lia).
  cbv iota.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x12c)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x12c)%Z).
  replace (wz (dl_As L + 212 + c ≪ 2)) with (wz (dl_As L + 212 + 4 * c)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read usegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * wrap8 c)
                (wz (arr_get (ds_dyn_ltree_fc X) (wrap8 c))) (wa (dl_As L + 212 + 4 * c)) Glt
                (avct_nth_fc _ _ 573 (wrap8 c) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x13c)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x13c)%Z).
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (wrap8 c)
    (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x158)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x158)%Z).
  name_mem mB.
  tr_groups MUf WMf.
  assert (SI' : HINVU L rest0 lo r fj me (tlit1 (set_match_length X 0)) mB).
  { subst c. unfold tlit1. cbv zeta.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists;
        unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - unfold UH_HEAD, HKU, hufRU in K1. eapply (K1 ltac:(lia)). exact SI'.
  - specialize (K2 ltac:(lia)). unfold UH_FBA, HKAU, hufRU in K2.
    replace (ds_strstart (tlit1 (set_match_length X 0))) with (ds_strstart X + 1) in K2 by reflexivity.
    eapply K2. exact SI'.
Qed.
End HLIT.
