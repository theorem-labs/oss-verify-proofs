(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_itab_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 113 of its 176 lines of code are new or changed and 80 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState Inftrees ItableModel RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Z_bkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_iimgA ZA_itab_kit Z_infl_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Definition PC_IT_CNT0 : Z := 0xa5058.
Definition PC_IT_CNT : Z := 0xa5084.
Definition PC_IT_MAX0 : Z := 0xa5104.
Definition PC_IT_MAXJ : Z := 0xa5200.
Definition PC_IT_MINL : Z := 0xa5214.
Definition PC_IT_KRAFT : Z := 0xa5244.
Definition PC_IT_MAX1 : Z := 0xa5d10.
Definition PC_IT_OFFS : Z := 0xa534c.
Definition PC_IT_SORT0 : Z := 0xa5400.
Definition PC_IT_SORTS : Z := 0xa542c.
Definition PC_IT_SORTN : Z := 0xa5430.
Definition PC_IT_SORT : Z := 0xa5438.
Definition PC_IT_TYPE : Z := 0xa54f4.  (* the return of the call before the switch (jal 0x5b8a0 at 0xa51fc); 0xa5500 is its beq, the pcmap's alignment pick *)
Definition PC_IT_DISTS : Z := 0xa5548   (* b-series 0xa69d8 at the inftrees shift 0x1488 (the recipe left it unmapped) *).  (* 1.4's DISTS case (0xa5500 beq s7,2 -> 0xa4e70); 1.3.1's 0xa4ddc is a GONE row *)
Definition PC_IT_COMMON : Z := 0xa5580.
Definition PC_IT_INIT : Z := 0xa55e0.
Definition PC_IT_REENT : Z := 0xa5624.
Definition PC_IT_SUBJ : Z := 0xa562c.
Definition PC_IT_TRIP : Z := 0xa5648.
Definition PC_IT_JOIN : Z := 0xa5700.
Definition PC_IT_FILL : Z := 0xa5744.
Definition PC_IT_INCR0 : Z := 0xa57c4.
Definition PC_IT_INCR : Z := 0xa57d8.
Definition PC_IT_HUFF : Z := 0xa57ec.
Definition PC_IT_NEXT : Z := 0xa58c8.
Definition PC_IT_SUB : Z := 0xa58e0.
Definition PC_IT_LEFT : Z := 0xa592c.
Definition PC_IT_USED : Z := 0xa5990.
Definition PC_IT_DONE : Z := 0xa5af4.
Definition PC_IT_TAIL : Z := 0xa5b54.
Definition PC_IT_RET0 : Z := 0xa5bb4.
Definition PC_IT_EPI : Z := 0xa5bbc.
Definition PC_IT_NOSYM : Z := 0xa5d44.
Definition PC_IT_TRAP : Z := 0xa5e20.

Record itxA : Type := mkITX {
  tx_L : ilay; tx_s : inflate_state; tx_ty : codetype; tx_dsel : bool; tx_lofs : Z; tx_codes : Z; tx_lo : Z; tx_m0 : mem;
  tx_usp : Z; tx_spa : Z; tx_Fr : Z; tx_gp : word; tx_tp : word; tx_F : bvmap 5 word; tx_fc : bv 32
}.

Definition tx_W1 (X : itxA) : list ivl :=
  [(tx_spa X + 16, tx_spa X + 128); (tx_Fr X + 32, tx_Fr X + 64); (tx_Fr X + 96, tx_Fr X + 128); (il_As (tx_L X) + 808, il_As (tx_L X) + 7160)].

Definition tx_W (X : itxA) : list ivl :=
  [(tx_spa X + 16, tx_spa X + 128); (tx_Fr X + 32, tx_Fr X + 64); (tx_Fr X + 96, tx_Fr X + 128); (il_As (tx_L X), il_As (tx_L X) + ZI_SIZE)].

Lemma tx_W1_sub : forall X, sub_fp (tx_W1 X) (tx_W X).
Proof.
  intros X x. unfold tx_W1, tx_W. cbn [outside inside fst snd]. intros H. lia.
Qed.

Definition tx_lens (X : itxA) : arr := is_lens (tx_s X).
Definition tx_bits (X : itxA) : Z := it_bits_get (tx_dsel X) (tx_s X).
Definition tx_table (X : itxA) : Z := is_next (tx_s X).

Definition tx_lensA (X : itxA) : Z := il_As (tx_L X) + 168 + 2 * tx_lofs X.
Definition tx_bitsA (X : itxA) : Z := il_As (tx_L X) + (if tx_dsel X then 140 else 136).
Definition tx_cnt (X : itxA) : Z := tx_Fr X + 32.
Definition tx_ofs (X : itxA) : Z := tx_Fr X + 96.

Definition tx_bitsSh (X : itxA) : Z := Z.shiftr (tx_bitsA X) 3 + SHB.

Definition tx_tabSh (X : itxA) : Z := Z.shiftr (il_As (tx_L X) + 160) 3 + SHB.

Record itx_okA (X : itxA) : Prop := mkITXok {
  xo_spa : 0x7fff7f800000 <= tx_spa X /\ tx_spa X + 272 <= 2^47;
  xo_lo : tx_lo X <= tx_spa X;
  xo_Fr : 0x5f99c0 <= tx_Fr X /\ tx_Fr X mod 64 = 0 /\ tx_Fr X + 256 <= tx_lo X;
  xo_As : 0 < il_As (tx_L X) /\ il_As (tx_L X) mod 16 = 0 /\ il_As (tx_L X) + ZI_SIZE <= tx_lo X /\ il_As (tx_L X) + ZI_SIZE <= 2^47;
  xo_win : is_window_blk (tx_s X) <> None -> il_Aw (tx_L X) + ZI_WIN <= tx_lo X /\ (tx_Fr X + 256 <= il_Aw (tx_L X) \/ il_Aw (tx_L X) + ZI_WIN <= tx_Fr X);
  xo_sh : SHB <= shad (tx_Fr X) /\ shad (tx_Fr X) + 32 <= 17594333495296 /\ shad (tx_Fr X + 32) = shad (tx_Fr X) + 4 /\ shad (tx_Fr X + 96) = shad (tx_Fr X) + 12;
  xo_sepF : tx_Fr X + 256 <= il_As (tx_L X) \/ il_As (tx_L X) + ZI_SIZE <= tx_Fr X;
  xo_sepH : tx_Fr X + 256 <= shad (tx_Fr X) \/ shad (tx_Fr X) + 32 <= tx_Fr X;
  xo_sepA : il_As (tx_L X) + ZI_SIZE <= shad (tx_Fr X) \/ shad (tx_Fr X) + 32 <= il_As (tx_L X);
  xo_codes : 0 <= tx_lofs X /\ 0 <= tx_codes X /\ tx_lofs X + tx_codes X <= 320;
  xo_arrs : iarrs (tx_s X);
  xo_lay : ilay_okA haII (tx_L X) (tx_s X)
}.

Section RTS.
Variable RT : rt_sig.
Record itx_rtA (Σ : rts RT) (X : itxA) : Prop := mkITXrt {
  xr_art : ART RT Σ (tx_m0 X);
  xr_low : rt_sp0 RT Σ - STACK_WIN <= tx_lo X;
  xr_in : In (il_As (tx_L X), ZI_SIZE) (rt_live RT Σ);
  xr_wc1 : wclient (tx_W1 X) (rt_live RT Σ) (rt_frames RT Σ) (tx_lo X);
  xr_wc : wclient (tx_W X) (rt_live RT Σ) (rt_frames RT Σ) (tx_lo X)
}.
Hypothesis AF : art_facts RT.
Lemma itx_AM1 : forall Σ X, itx_rtA Σ X -> forall m', munch (tx_W1 X) (tx_m0 X) m' -> wmono bsegs (tx_m0 X) m' -> ART RT Σ m'.
Proof. intros Σ X [HA LOW _ WC1 _] m' MU WM. exact (ART_of_munch RT AF Σ (tx_m0 X) m' (tx_W1 X) (tx_lo X) HA LOW MU WM WC1). Qed.
Lemma itx_AM : forall Σ X, itx_rtA Σ X -> forall m', munch (tx_W X) (tx_m0 X) m' -> wmono bsegs (tx_m0 X) m' -> ART RT Σ m'.
Proof. intros Σ X [HA LOW _ _ WC] m' MU WM. exact (ART_of_munch RT AF Σ (tx_m0 X) m' (tx_W X) (tx_lo X) HA LOW MU WM WC). Qed.
End RTS.

Ltac itx_am AF XR :=
  let AM := fresh "AM" in let IN := fresh "IN" in
  pose proof (itx_AM1 _ AF _ _ XR) as AM; pose proof (xr_in _ _ _ XR) as IN; unfold tx_W1 in AM.
Ltac itx_amW AF XR :=
  let AM := fresh "AM" in let IN := fresh "IN" in
  pose proof (itx_AM _ AF _ _ XR) as AM; pose proof (xr_in _ _ _ XR) as IN; unfold tx_W in AM.

Definition it_res_state (s : inflate_state) (dsel : bool) (tb : arr) (nxt bts : Z) (wk : arr) : inflate_state :=
  iset_work (it_bits_set dsel (iset_next (iset_codes s tb) nxt) bts) wk.

Definition tx_call (X : itxA) : Z * arr * Z * Z * arr :=
  inflate_table (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)).

Lemma it_result_eq : forall X ret tb nxt bts wk, tx_call X = (ret, tb, nxt, bts, wk) ->
  it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk).
Proof. intros X ret tb nxt bts wk H. unfold P.Z_infl_iface.it_result. unfold tx_call, tx_lens, tx_table, tx_bits in H. rewrite H. reflexivity. Qed.

Definition itab_postA (X : itxA) : machine_state -> Prop :=
  fun ms => exists (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) (m : mem) ret s',
    ms = MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) (wz ret) x11 x12 x13 x14 x15 x16 x17
                 (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
            (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom bsegs)
    /\ it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, s')
    /\ IST haII bsegs m (tx_L X) s' /\ mem_inv bsegs m /\ munch (tx_W X) (tx_m0 X) m /\ wmono bsegs (tx_m0 X) m.

(* 1.4 B's inflate_table keeps extra in frame slot 16 (0xa5520 / 0xa5248 / 0xa526c /
   0xa5580 sd, 0xa569c ld), below 1.3.1's frame start 24, so the frame record starts at 16 (c16). *)
Definition it_loc (c16 c24 c32 c40 c48 c56 c64 c72 c80 c88 c96 c104 c112 : cell) (X : itxA) : list cell :=
  [c16; c24; c32; c40; c48; c56; c64; c72; c80; c88; c96; c104; c112; C8 (wz (il_As (tx_L X) + 160))].

Record ITM (X : itxA) (loc : list cell) (cnt ofs wk tb : arr) (m : mem) : Prop := mkITM {
  tm_loc : rw_cells bsegs m (tx_spa X + 16) loc;
  tm_ofs : u8arr bsegs m (tx_Fr X + 98) (u16s (av16s ofs 1 15));
  tm_cnt : u8arr bsegs m (tx_Fr X + 32) (u16s (av16 cnt 16));
  tm_work : u16arr bsegs m (il_As (tx_L X) + 808) (av16 wk 288);
  tm_codes : u32arr bsegs m (il_As (tx_L X) + 1384) (av32 tb 1444);
  tm_zc : zsh bsegs m (tx_Fr X + 32) 4;
  tm_zo : zsh bsegs m (tx_Fr X + 96) 4;
  tm_mi : mem_inv bsegs m;
  tm_mu : munch (tx_W1 X) (tx_m0 X) m;
  tm_wm : wmono bsegs (tx_m0 X) m
}.

Lemma W1_apart_A : forall X, itx_okA X -> disjoint_from (tx_W1 X) (il_As (tx_L X)) 168.
Proof. intros X XO. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO). pose proof (xo_sepF X XO). unfold tx_W1 in *. cbn [disjoint_from]. lia. Qed.
Lemma W1_apart_T : forall X, itx_okA X -> disjoint_from (tx_W1 X) (il_As (tx_L X) + 7160) 16.
Proof. intros X XO. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO). pose proof (xo_sepF X XO). unfold tx_W1 in *. cbn [disjoint_from]. lia. Qed.
Lemma W1_apart_lens : forall X, itx_okA X -> disjoint_from (tx_W1 X) (il_As (tx_L X) + 168) 640.
Proof. intros X XO. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO). pose proof (xo_sepF X XO). unfold tx_W1 in *. cbn [disjoint_from]. lia. Qed.

Lemma IST_result : forall X m tb nxt bts wk,
  itx_okA X -> isA haII bsegs m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk) ->
  isT bsegs m (tx_L X) (tx_s X) -> ilens bsegs m (tx_L X) (tx_s X) ->
  u16arr bsegs m (il_As (tx_L X) + 808) (av16 wk 288) -> u32arr bsegs m (il_As (tx_L X) + 1384) (av32 tb 1444) ->
  iwin bsegs m (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 ->
  IST haII bsegs m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk).
Proof.
  intros X m tb nxt bts wk XO GA GT Gl Gw Gc Gwin LW LT. pose proof (xo_arrs X XO) as ARRS. pose proof (xo_lay X XO) as LAY.
  unfold it_res_state, P.Z_infl_iface.it_bits_set in *. destruct (tx_dsel X).
  - constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| | apply (ilay_okA_wb haII _ (tx_s X)); [reflexivity| exact LAY]].
    unfold iarrs in *. ired. tauto.
  - constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| | apply (ilay_okA_wb haII _ (tx_s X)); [reflexivity| exact LAY]].
    unfold iarrs in *. ired. tauto.
Qed.

Lemma isA_result_same : forall X m tb wk, isA haII bsegs m (tx_L X) (tx_s X) ->
  isA haII bsegs m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb (tx_table X) (tx_bits X) wk).
Proof.
  intros X m tb wk GA. unfold it_res_state, P.Z_infl_iface.it_bits_set, tx_bits, tx_table, P.Z_infl_iface.it_bits_get. destruct (tx_dsel X); exact GA.
Qed.

Lemma itab_postA_intro : forall X (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) (m : mem) ret s',
  x10 = wz ret ->
  it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, s') ->
  IST haII bsegs m (tx_L X) s' -> mem_inv bsegs m -> munch (tx_W X) (tx_m0 X) m -> wmono bsegs (tx_m0 X) m ->
  itab_postA X (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
                  (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom bsegs)).
Proof.
  intros until s'. intros -> ER ST MI MU WM. unfold itab_postA. do 25 eexists. split; [reflexivity|].
  split; [exact ER|]. split; [exact ST|]. split; [exact MI|]. split; [exact MU| exact WM].
Qed.
