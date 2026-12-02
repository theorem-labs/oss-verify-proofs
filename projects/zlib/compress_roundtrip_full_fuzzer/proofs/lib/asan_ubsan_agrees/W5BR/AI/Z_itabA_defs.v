(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                        md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                      md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_defs.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_defs.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_defs.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_defs.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb c0d2f69bf4cd4c969e6916cda2f92408 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_itab_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Definition PC_IT_CNT0 : Z := 0xa7d94.
Definition PC_IT_CNT : Z := 0xa7dc0.
Definition PC_IT_MAX0 : Z := 0xa7e40.
Definition PC_IT_MAXJ : Z := 0xa7f3c.
Definition PC_IT_MINL : Z := 0xa7f50.
Definition PC_IT_KRAFT : Z := 0xa7f80.
Definition PC_IT_MAX1 : Z := 0xa8a4c.
Definition PC_IT_OFFS : Z := 0xa8088.
Definition PC_IT_SORT0 : Z := 0xa813c.
Definition PC_IT_SORTS : Z := 0xa8168.
Definition PC_IT_SORTN : Z := 0xa816c.
Definition PC_IT_SORT : Z := 0xa8174.
Definition PC_IT_TYPE : Z := 0xa8230.  (* [B14]             the return of the call before the switch (            at        );         is its beq, the pcmap's alignment pick *)
Definition PC_IT_DISTS : Z := 0xa8284.  (* [B14]             1.4's DISTS case (                           ); 1.3.1's         is a GONE row *)
Definition PC_IT_COMMON : Z := 0xa82bc.
Definition PC_IT_INIT : Z := 0xa831c.
Definition PC_IT_REENT : Z := 0xa8360.
Definition PC_IT_SUBJ : Z := 0xa8368.
Definition PC_IT_TRIP : Z := 0xa8384.
Definition PC_IT_JOIN : Z := 0xa843c.
Definition PC_IT_FILL : Z := 0xa8480.
Definition PC_IT_INCR0 : Z := 0xa8500.
Definition PC_IT_INCR : Z := 0xa8514.
Definition PC_IT_HUFF : Z := 0xa8528.
Definition PC_IT_NEXT : Z := 0xa8604.
Definition PC_IT_SUB : Z := 0xa861c.
Definition PC_IT_LEFT : Z := 0xa8668.
Definition PC_IT_USED : Z := 0xa86cc.
Definition PC_IT_DONE : Z := 0xa8830.
Definition PC_IT_TAIL : Z := 0xa8890.
Definition PC_IT_RET0 : Z := 0xa88f0.
Definition PC_IT_EPI : Z := 0xa88f8.
Definition PC_IT_NOSYM : Z := 0xa8a80.
Definition PC_IT_TRAP : Z := 0xa8b5c.

Record itxA : Type := mkITX {
  tx_L : ilay; tx_s : inflate_state; tx_ty : codetype; tx_dsel : bool; tx_lofs : Z; tx_codes : Z; tx_lo : Z; tx_m0 : mem;
  tx_usp : Z; tx_spa : Z; tx_Fr : Z; tx_gp : word; tx_tp : word; tx_F : bvmap 5 word; tx_fc : fcsr0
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
  xo_Fr : 0x5fc840 <= tx_Fr X /\ tx_Fr X mod 64 = 0 /\ tx_Fr X + 256 <= tx_lo X;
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
Proof. intros X ret tb nxt bts wk H. unfold W5N.P.Z_infl_iface.it_result. unfold tx_call, tx_lens, tx_table, tx_bits in H. rewrite H. reflexivity. Qed.

Definition itab_postA (X : itxA) : machine_state -> Prop :=
  fun ms => exists (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) (m : mem) ret s',
    ms = MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) (wz ret) x11 x12 x13 x14 x15 x16 x17
                 (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
            (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom bsegs)
    /\ it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, s')
    /\ IST haII bsegs m (tx_L X) s' /\ mem_inv bsegs m /\ munch (tx_W X) (tx_m0 X) m /\ wmono bsegs (tx_m0 X) m.

(* [B14]                        1.4 B's inflate_table keeps extra in frame slot 16 (        /         /         /
           sd,         ld), below 1.3.1's frame start 24, so the frame record starts at 16 (c16). *)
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
  unfold it_res_state, W5N.P.Z_infl_iface.it_bits_set in *. destruct (tx_dsel X).
  - constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| | apply (ilay_okA_wb haII _ (tx_s X)); [reflexivity| reflexivity| exact LAY]].   (* [N4a] wbits kept *)
    unfold iarrs in *. ired. tauto.
  - constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| | apply (ilay_okA_wb haII _ (tx_s X)); [reflexivity| reflexivity| exact LAY]].   (* [N4a] wbits kept *)
    unfold iarrs in *. ired. tauto.
Qed.

Lemma isA_result_same : forall X m tb wk, isA haII bsegs m (tx_L X) (tx_s X) ->
  isA haII bsegs m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb (tx_table X) (tx_bits X) wk).
Proof.
  intros X m tb wk GA. unfold it_res_state, W5N.P.Z_infl_iface.it_bits_set, tx_bits, tx_table, W5N.P.Z_infl_iface.it_bits_get. destruct (tx_dsel X); exact GA.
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
