(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W at 1.4 (pc-inflate           , DEV, route Z): my route Z W5U/U/Z_itab_defs.v md5                                  with its W5U.U module paths moved to the W layer (W5W where the world has a W5W copy, else W5V),                            *)
(* w5u-carry (pc-inflate copy of        's tool, DEV 1.4):                , source md5                                 , mover md5                                  *)
                                                  
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_itab_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.Inftrees ubsan_halts.Z.ItableModel ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].
Definition PC_IT_TRAP : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x8f8)%Z).
Definition PC_IT_CNT : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x74)%Z).
Definition PC_IT_CNTX : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0xa8)%Z).
Definition PC_IT_MAXJ : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x194)%Z).
Definition PC_IT_MINL : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x1a8)%Z).
Definition PC_IT_MINJ : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x1c4)%Z).
Definition PC_IT_ROOT2 : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x1d0)%Z).
Definition PC_IT_KRAFT : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x1dc)%Z).
Definition PC_IT_MAX1 : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x898)%Z).
Definition PC_IT_OFFS : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x2d4)%Z).
Definition PC_IT_SORT : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x384)%Z).
Definition PC_IT_SORTN : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x37c)%Z).
Definition PC_IT_TYPE : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x3e4)%Z).
Definition PC_IT_TBL : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x468)%Z).
Definition PC_IT_INIT : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x4a4)%Z).
Definition PC_IT_SUBJ : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x4e0)%Z).
Definition PC_IT_SUBJ2 : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x4e8)%Z).
Definition PC_IT_TRIP : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x504)%Z).
Definition PC_IT_HERE : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x588)%Z).
Definition PC_IT_FILL : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x5c8)%Z).
Definition PC_IT_INCR0 : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x604)%Z).
Definition PC_IT_INCR : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x618)%Z).
Definition PC_IT_HUFF : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x62c)%Z).
Definition PC_IT_NEXT : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x6cc)%Z).
Definition PC_IT_SUB : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x6e0)%Z).
Definition PC_IT_LEFT : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x724)%Z).
Definition PC_IT_LEFTX : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x758)%Z).
Definition PC_IT_USED : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x760)%Z).
Definition PC_IT_DONE : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x7e4)%Z).
Definition PC_IT_TAIL : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x81c)%Z).
Definition PC_IT_TAIL2 : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x850)%Z).
Definition PC_IT_EPI : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x858)%Z).
Definition PC_IT_NOSYM : Z := (symaddr (Symbols.Ubsan.s_inflate_table + 0x8b8)%Z).
Record itx : Type := mkITX {
  tx_L : ilay; tx_s : inflate_state; tx_ty : codetype; tx_dsel : bool; tx_lofs : Z; tx_codes : Z; tx_lo : Z; tx_m0 : mem;
  tx_sp : word; tx_ra : word; tx_gp : word; tx_tp : word;
  tx_s0 : word; tx_s1 : word; tx_s2 : word; tx_s3 : word; tx_s4 : word; tx_s5 : word;
  tx_s6 : word; tx_s7 : word; tx_s8 : word; tx_s9 : word; tx_s10 : word; tx_s11 : word;
  tx_F : bvmap 5 word; tx_fc : bv 32
}.
Definition tx_W (X : itx) : list ivl :=
  [(tx_lo X, bv_unsigned (tx_sp X)); (il_As (tx_L X), il_As (tx_L X) + ZI_SIZE)].
Definition tx_W1 (X : itx) : list ivl :=
  [(tx_lo X, bv_unsigned (tx_sp X)); (il_As (tx_L X) + 808, il_As (tx_L X) + 7160)].
Lemma tx_W1_sub : forall X, sub_fp (tx_W1 X) (tx_W X).
Proof.
  intros X x. unfold tx_W1, tx_W. cbn [outside inside fst snd]. intros H. lia.
Qed.
Definition it_saved (X : itx) : list cell :=
  [C8 (tx_s11 X); C8 (tx_s10 X); C8 (tx_s9 X); C8 (tx_s8 X); C8 (tx_s7 X); C8 (tx_s6 X); C8 (tx_s5 X); C8 (tx_s4 X);
   C8 (tx_s3 X); C8 (tx_s2 X); C8 (tx_s1 X); C8 (tx_s0 X); C8 (tx_ra X)].
Definition tx_lens (X : itx) : arr := is_lens (tx_s X).
Definition tx_bits (X : itx) : Z := it_bits_get (tx_dsel X) (tx_s X).
Definition tx_table (X : itx) : Z := is_next (tx_s X).
Definition tx_lensA (X : itx) : Z := il_As (tx_L X) + 168 + 2 * tx_lofs X.
Definition tx_bitsA (X : itx) : Z := il_As (tx_L X) + (if tx_dsel X then 140 else 136).
Record itx_ok (X : itx) : Prop := mkITXok {
  xo_lo : tx_lo X <= bv_unsigned (tx_sp X) - Z_ITABLE_STACK;
  xo_As : 0 < il_As (tx_L X) /\ il_As (tx_L X) + ZI_SIZE <= tx_lo X /\ il_As (tx_L X) + ZI_SIZE < 2^62;
  xo_win : is_window_blk (tx_s X) <> None -> il_Aw (tx_L X) + iwsz (tx_s X) <= tx_lo X;   (* [N4] was ZI_WIN (W5W's own field, restored by pc-inflate 11-11 over the route Z rename) *)
  xo_codes : 0 <= tx_lofs X /\ 0 <= tx_codes X /\ tx_lofs X + tx_codes X <= 320;
  xo_arrs : iarrs (tx_s X);
  xo_lay : ilay_ok (tx_L X) (tx_s X);
  xo_al : il_As (tx_L X) mod 16 = 0
}.
Definition itab_post (X : itx) : machine_state -> Prop :=
  inflate_table_post (tx_ra X) (tx_sp X) (tx_gp X) (tx_tp X) (tx_s0 X) (tx_s1 X) (tx_s2 X) (tx_s3 X) (tx_s4 X) (tx_s5 X) (tx_s6 X)
    (tx_s7 X) (tx_s8 X) (tx_s9 X) (tx_s10 X) (tx_s11 X) (tx_F X) (tx_fc X) (tx_L X) (tx_s X) (tx_ty X) (tx_dsel X) (tx_lofs X)
    (tx_codes X) (tx_lo X) (tx_m0 X).
Definition it_res_state (s : inflate_state) (dsel : bool) (tb : arr) (nxt bts : Z) (wk : arr) : inflate_state :=
  iset_work (it_bits_set dsel (iset_next (iset_codes s tb) nxt) bts) wk.
Definition tx_call (X : itx) : Z * arr * Z * Z * arr :=
  inflate_table (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)).
Lemma it_result_eq : forall X ret tb nxt bts wk, tx_call X = (ret, tb, nxt, bts, wk) ->
  it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk).
Proof. intros X ret tb nxt bts wk H. unfold it_result. unfold tx_call, tx_lens, tx_table, tx_bits in H. rewrite H. reflexivity. Qed.
Record ITM (X : itx) (low : list cell) (cnt ofs wk tb : arr) (m : mem) : Prop := mkITM {
  tm_low : rw_cells usegs m (bv_unsigned (tx_sp X) + -208) low;
  tm_ofs : u8arr usegs m (bv_unsigned (tx_sp X) + -166) (u16s (av16s ofs 1 15));
  tm_cnt : u8arr usegs m (bv_unsigned (tx_sp X) + -136) (u16s (av16 cnt 16));
  tm_sav : rw_cells usegs m (bv_unsigned (tx_sp X) + -104) (it_saved X);
  tm_stk : stk usegs m (tx_lo X) (bv_unsigned (tx_sp X) + -208);
  tm_work : u16arr usegs m (il_As (tx_L X) + 808) (av16 wk 288);
  tm_codes : u32arr usegs m (il_As (tx_L X) + 1384) (av32 tb 1444);
  tm_mi : mem_inv usegs m;
  tm_mu : munch (tx_W1 X) (tx_m0 X) m;
  tm_wm : wmono usegs (tx_m0 X) m
}.
Lemma IST_result : forall X m tb nxt bts wk,
  itx_ok X -> isA m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk) ->
  isT m (tx_L X) (tx_s X) -> ilens m (tx_L X) (tx_s X) ->
  u16arr usegs m (il_As (tx_L X) + 808) (av16 wk 288) -> u32arr usegs m (il_As (tx_L X) + 1384) (av32 tb 1444) ->
  iwin m (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 ->
  IST m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk).
Proof.
  intros X m tb nxt bts wk XO GA GT Gl Gw Gc Gwin LW LT. destruct XO as [_ _ _ _ ARRS LAY _].
  unfold it_res_state, it_bits_set in *. destruct (tx_dsel X).
  - constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| | exact LAY].
    unfold iarrs in *. ired. tauto.
  - constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| | exact LAY].
    unfold iarrs in *. ired. tauto.
Qed.
Lemma isA_result_same : forall X m tb wk, isA m (tx_L X) (tx_s X) ->
  isA m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb (tx_table X) (tx_bits X) wk).
Proof.
  intros X m tb wk GA. unfold it_res_state, it_bits_set, tx_bits, tx_table, it_bits_get. destruct (tx_dsel X); exact GA.
Qed.
Lemma itab_epilogue : forall X ret s' (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (m : mem) (j : list byte),
  itx_ok X ->
  rw_cells usegs m (bv_unsigned (tx_sp X) + -208) (CB 104 j :: it_saved X) ->
  stk usegs m (tx_lo X) (bv_unsigned (tx_sp X) + -208) ->
  IST m (tx_L X) s' -> mem_inv usegs m -> munch (tx_W X) (tx_m0 X) m -> wmono usegs (tx_m0 X) m ->
  it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, s') ->
  evt usegs (itab_post X)
    (MS (mkR x1 (wz (bv_unsigned (tx_sp X) + -208)) (tx_gp X) (tx_tp X) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 (wz ret) x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom usegs)).
Proof.
  intros until j. intros XO FR ST HIST MI MU WM ER.
  destruct XO as [XLO _ _ _ _ _ _]. unfold Z_ITABLE_STACK in XLO. unfold it_saved in FR. unfold tx_W in MU.
  unfold PC_IT_EPI. do 15 zs.
  release_frame FR ST (bv_unsigned (tx_sp X)). zs.
  apply evt_done. unfold itab_post, inflate_table_post. rewrite ER. cbn [fst snd].
  do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|]. split; [|exact HIST].
  symmetry. apply Z_to_bv_mod64.
Qed.
