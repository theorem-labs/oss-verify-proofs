(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, NO register permutation (inflate_fast frames), the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_itabA_defs.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_itabA_defs.v,
  source md5                                 , mover md5                                  *)
(* reloc-w5rta 00be7bd35e55742c4ac41bce16c253bc *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.Inftrees ubsan_halts.Z.ItableModel ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_itab_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Definition PC_IT_CNT0 : Z := 0xa5500.
Definition PC_IT_CNT : Z := 0xa5514.
Definition PC_IT_MAX0 : Z := 0xa5584.
Definition PC_IT_MAXJ : Z := 0xa5674.
Definition PC_IT_MINL : Z := 0xa5688.
Definition PC_IT_KRAFT : Z := 0xa56b8.
Definition PC_IT_MAX1 : Z := 0xa5fbc.
Definition PC_IT_OFFS : Z := 0xa57bc.
Definition PC_IT_SORT0 : Z := 0xa5868.
Definition PC_IT_SORTS : Z := 0xa5884.
Definition PC_IT_SORTN : Z := 0xa5888.
Definition PC_IT_SORT : Z := 0xa5898.
Definition PC_IT_TYPE : Z := 0xa5920.
Definition PC_IT_DISTS : Z := 0xa5da0.
Definition PC_IT_INIT : Z := 0xa59d4.
Definition PC_IT_SUBJ : Z := 0xa5a18.
Definition PC_IT_TRIP : Z := 0xa5a28.
Definition PC_IT_FILL : Z := 0xa5acc.
Definition PC_IT_INCR0 : Z := 0xa5b54.
Definition PC_IT_INCR : Z := 0xa5b60.
Definition PC_IT_HUFF : Z := 0xa5b74.
Definition PC_IT_NEXT : Z := 0xa5c10.
Definition PC_IT_SUB : Z := 0xa5c88.
Definition PC_IT_LEFT : Z := 0xa5ca8.
Definition PC_IT_USED : Z := 0xa5cf8.
Definition PC_IT_DONE : Z := 0xa5dd8.
Definition PC_IT_TAIL : Z := 0xa5e34.
Definition PC_IT_EPI : Z := 0xa5e68.
Definition PC_IT_NOSYM : Z := 0xa5ff0.

Record itxA : Type := mkITX {
  tx_L : ilay; tx_s : inflate_state; tx_ty : codetype; tx_dsel : bool; tx_lofs : Z; tx_codes : Z; tx_lo : Z; tx_m0 : mem;
  tx_usp : Z; tx_spa : Z; tx_Fr : Z; tx_gp : word; tx_tp : word; tx_F : bvmap 5 word; tx_fc : fcsr0
}.

Definition tx_W1 (X : itxA) : list ivl :=
  [(tx_spa X + 8, tx_spa X + 96); (tx_Fr X + 32, tx_Fr X + 64); (tx_Fr X + 96, tx_Fr X + 128); (il_As (tx_L X) + 808, il_As (tx_L X) + 7160)].

Definition tx_W (X : itxA) : list ivl :=
  [(tx_spa X + 8, tx_spa X + 96); (tx_Fr X + 32, tx_Fr X + 64); (tx_Fr X + 96, tx_Fr X + 128); (il_As (tx_L X), il_As (tx_L X) + ZI_SIZE)].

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

Record itx_okA {ALLOC : allocator} (X : itxA) : Prop := mkITXok {
  xo_spa : 0x7fff7f800000 <= tx_spa X /\ tx_spa X + 240 <= 2^47;
  xo_lo : tx_lo X <= tx_spa X;
  xo_Fr : 0x5fc000 <= tx_Fr X /\ tx_Fr X mod 64 = 0 /\ tx_Fr X + 256 <= tx_lo X;
  xo_As : 0 < il_As (tx_L X) /\ il_As (tx_L X) mod 16 = 0 /\ il_As (tx_L X) + ZI_SIZE <= tx_lo X /\ il_As (tx_L X) + ZI_SIZE <= 2^47;
  xo_win : is_window_blk (tx_s X) <> None -> il_Aw (tx_L X) + iwsz (tx_s X) <= tx_lo X /\ (tx_Fr X + 256 <= il_Aw (tx_L X) \/ il_Aw (tx_L X) + iwsz (tx_s X) <= tx_Fr X);   (* [N4a] was ZI_WIN *)
  xo_sh : SHB <= shad (tx_Fr X) /\ shad (tx_Fr X) + 32 <= 17594333495296 /\ shad (tx_Fr X + 32) = shad (tx_Fr X) + 4 /\ shad (tx_Fr X + 96) = shad (tx_Fr X) + 12;
  xo_sepF : tx_Fr X + 256 <= il_As (tx_L X) \/ il_As (tx_L X) + ZI_SIZE <= tx_Fr X;
  xo_sepH : tx_Fr X + 256 <= shad (tx_Fr X) \/ shad (tx_Fr X) + 32 <= tx_Fr X;
  xo_sepA : il_As (tx_L X) + ZI_SIZE <= shad (tx_Fr X) \/ shad (tx_Fr X) + 32 <= il_As (tx_L X);
  xo_codes : 0 <= tx_lofs X /\ 0 <= tx_codes X /\ tx_lofs X + tx_codes X <= 320;
  xo_arrs : iarrs (tx_s X);
  xo_lay : ilay_okA haII (tx_L X) (tx_s X)
}.
Arguments mkITXok {ALLOC}.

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
Lemma itx_AM1 : forall Σ X, itx_rtA Σ X -> forall m', munch (tx_W1 X) (tx_m0 X) m' -> wmono asegs (tx_m0 X) m' -> ART RT Σ m'.
Proof. intros Σ X [HA LOW _ WC1 _] m' MU WM. exact (ART_of_munch RT AF Σ (tx_m0 X) m' (tx_W1 X) (tx_lo X) HA LOW MU WM WC1). Qed.
Lemma itx_AM : forall Σ X, itx_rtA Σ X -> forall m', munch (tx_W X) (tx_m0 X) m' -> wmono asegs (tx_m0 X) m' -> ART RT Σ m'.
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

Definition itab_postA {ALLOC : allocator} (X : itxA) : machine_state -> Prop :=
  fun ms => exists (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) (m : mem) ret s',
    ms = MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) (wz ret) x11 x12 x13 x14 x15 x16 x17
                 (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
            (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom asegs)
    /\ it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, s')
    /\ IST haII asegs m (tx_L X) s' /\ mem_inv asegs m /\ munch (tx_W X) (tx_m0 X) m /\ wmono asegs (tx_m0 X) m.

Definition it_loc (c8 c16 c24 c32 c40 c48 c56 c64 c72 c80 : cell) (X : itxA) : list cell :=
  [c8; c16; c24; c32; c40; c48; c56; c64; c72; c80; C8 (wz (il_As (tx_L X) + 160))].

Record ITM (X : itxA) (loc : list cell) (cnt ofs wk tb : arr) (m : mem) : Prop := mkITM {
  tm_loc : rw_cells asegs m (tx_spa X + 8) loc;
  tm_ofs : u8arr asegs m (tx_Fr X + 98) (u16s (av16s ofs 1 15));
  tm_cnt : u8arr asegs m (tx_Fr X + 32) (u16s (av16 cnt 16));
  tm_work : u16arr asegs m (il_As (tx_L X) + 808) (av16 wk 288);
  tm_codes : u32arr asegs m (il_As (tx_L X) + 1384) (av32 tb 1444);
  tm_zc : zsh asegs m (tx_Fr X + 32) 4;
  tm_zo : zsh asegs m (tx_Fr X + 96) 4;
  tm_mi : mem_inv asegs m;
  tm_mu : munch (tx_W1 X) (tx_m0 X) m;
  tm_wm : wmono asegs (tx_m0 X) m
}.

Lemma W1_apart_A {ALLOC : allocator} : forall X, itx_okA X -> disjoint_from (tx_W1 X) (il_As (tx_L X)) 168.
Proof. intros X XO. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO). pose proof (xo_sepF X XO). unfold tx_W1 in *. cbn [disjoint_from]. lia. Qed.
Lemma W1_apart_T {ALLOC : allocator} : forall X, itx_okA X -> disjoint_from (tx_W1 X) (il_As (tx_L X) + 7160) 16.
Proof. intros X XO. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO). pose proof (xo_sepF X XO). unfold tx_W1 in *. cbn [disjoint_from]. lia. Qed.
Lemma W1_apart_lens {ALLOC : allocator} : forall X, itx_okA X -> disjoint_from (tx_W1 X) (il_As (tx_L X) + 168) 640.
Proof. intros X XO. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO). pose proof (xo_sepF X XO). unfold tx_W1 in *. cbn [disjoint_from]. lia. Qed.

Lemma IST_result {ALLOC : allocator} : forall X m tb nxt bts wk,
  itx_okA X -> isA haII asegs m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk) ->
  isT asegs m (tx_L X) (tx_s X) -> ilens asegs m (tx_L X) (tx_s X) ->
  u16arr asegs m (il_As (tx_L X) + 808) (av16 wk 288) -> u32arr asegs m (il_As (tx_L X) + 1384) (av32 tb 1444) ->
  iwin asegs m (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 ->
  IST haII asegs m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk).
Proof.
  intros X m tb nxt bts wk XO GA GT Gl Gw Gc Gwin LW LT. pose proof (xo_arrs X XO) as ARRS. pose proof (xo_lay X XO) as LAY.
  unfold it_res_state, P.Z_infl_iface.it_bits_set in *. destruct (tx_dsel X).
  - constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| | apply (ilay_okA_wb haII _ (tx_s X)); [reflexivity| reflexivity| exact LAY]].   (* [N4a] wbits kept *)
    unfold iarrs in *. ired. tauto.
  - constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| | apply (ilay_okA_wb haII _ (tx_s X)); [reflexivity| reflexivity| exact LAY]].   (* [N4a] wbits kept *)
    unfold iarrs in *. ired. tauto.
Qed.

Lemma isA_result_same {ALLOC : allocator} : forall X m tb wk, isA haII asegs m (tx_L X) (tx_s X) ->
  isA haII asegs m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb (tx_table X) (tx_bits X) wk).
Proof.
  intros X m tb wk GA. unfold it_res_state, P.Z_infl_iface.it_bits_set, tx_bits, tx_table, P.Z_infl_iface.it_bits_get. destruct (tx_dsel X); exact GA.
Qed.

Lemma itab_postA_intro {ALLOC : allocator} : forall X (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23
  x24 x25 x28 x29 x30 x31 : word) (m : mem) ret s',
  x10 = wz ret ->
  it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, s') ->
  IST haII asegs m (tx_L X) s' -> mem_inv asegs m -> munch (tx_W X) (tx_m0 X) m -> wmono asegs (tx_m0 X) m ->
  itab_postA X (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
                  (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom asegs)).
Proof.
  intros until s'. intros -> ER ST MI MU WM. unfold itab_postA. do 25 eexists. split; [reflexivity|].
  split; [exact ER|]. split; [exact ST|]. split; [exact MI|]. split; [exact MU| exact WM].
Qed.
