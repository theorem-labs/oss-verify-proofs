(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 _tr_flush_block 1.4: registers permuted (                        8<-18,9<-8,18<-9); source md5                                  (                     ) *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trfbA7.v md5                                  *)
(* w5a-carry (            ): A/Z_trfbA7.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 13406076ebe188e666056e96f9f06053 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_tr_fbpure Asan.P.Z_tr_fb9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.TreeModel ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefFlushBlk13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation ddt_binary := P.Z_tr_fbpure.ddt_binary.
Notation ddt_text1 := P.Z_tr_fbpure.ddt_text1.
Notation ddt_rest := P.Z_tr_fbpure.ddt_rest.
Notation dl2_some := P.Z_tr_fbpure.dl2_some.
Notation dl2_none := P.Z_tr_fbpure.dl2_none.
Notation DD_MASK := P.Z_tr_fbpure.DD_MASK.

Section DET.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Definition ddR (x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 sp gp tp x5 x6 x7 x18 (wz (dl_As L)) (wz (dl_S L + 88)) x11 (wz (Z.shiftr (dl_S L + 88) 3 + SHB)) x13 x14 x15 x16 x17 x9 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31.

Definition tfb_detA_post (X : deflate_state)
    (x1 sp gp tp x5 x6 x7 x9 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x11 x12 x13 x14 x15 m',
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 x18 (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17 x9 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz (symaddr (Symbols.Asan.s__tr_flush_block + 0x3ac)%Z)) fc None m' (seg_rom asegs)
    /\ munch [(dl_S L + 88, dl_S L + 92)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ dzs haG asegs m' L (ds_strm (tfb_X0 X)).

Lemma tfb_X0_strm : forall s, 0 < ds_level s -> cs_data_type (ds_strm s) = Z_UNKNOWN ->
  ds_strm (tfb_X0 s) = cset_data_type (ds_strm s) (detect_data_type s).
Proof. intros s Hl Hd. unfold tfb_X0. rewrite (proj2 (Z.ltb_lt _ _) Hl), Hd. reflexivity. Qed.

Lemma tfb_ddA_store : forall (X : deflate_state) (v : Z) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dzs haG asegs m L (ds_strm X) -> zsh asegs m (dl_S L) 14 -> mem_inv asegs m ->
  munch [(dl_S L + 88, dl_S L + 92)] m0 m -> wmono asegs m0 m ->
  0 < ds_level X -> cs_data_type (ds_strm X) = Z_UNKNOWN -> detect_data_type X = v ->
  evt asegs (tfb_detA_post X x1 sp gp tp x5 x6 x7 x9 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (ddR x1 sp gp tp x5 x6 x7 x9 x11 (wz v) x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s__tr_flush_block + 0x3a0)%Z)) fc None m (seg_rom asegs)).
Proof using LAY.
  intros until m. intros DZ ZS MI MU WM Hl Hd Ev. unfold ddR.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct DZ as (p1 & p2 & p3 & resv & ZC). unfold zs_call_cells, zs_priv_cells in ZC. cbn [app] in ZC.
  zstep. sl. zs.
  apply evt_done. unfold tfb_detA_post. do 7 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  rewrite (tfb_X0_strm X Hl Hd), Ev. exists p1, p2, p3, resv. unfold zs_call_cells, zs_priv_cells. cbn [app].
  close_cells ZC.
Qed.

Lemma tfb_ddA_bin : forall (X : deflate_state) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dzs haG asegs m L (ds_strm X) -> zsh asegs m (dl_S L) 14 -> mem_inv asegs m ->
  munch [(dl_S L + 88, dl_S L + 92)] m0 m -> wmono asegs m0 m ->
  0 < ds_level X -> cs_data_type (ds_strm X) = Z_UNKNOWN -> detect_data_type X = Z_BINARY ->
  evt asegs (tfb_detA_post X x1 sp gp tp x5 x6 x7 x9 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (ddR x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s__tr_flush_block + 0x39c)%Z)) fc None m (seg_rom asegs)).
Proof using LAY.
  intros until m. intros DZ ZS MI MU WM Hl Hd Ev. unfold ddR. zstep.
  eapply (tfb_ddA_store X 0 m0); eassumption.
Qed.
Lemma tfb_ddA_text : forall (X : deflate_state) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dzs haG asegs m L (ds_strm X) -> zsh asegs m (dl_S L) 14 -> mem_inv asegs m ->
  munch [(dl_S L + 88, dl_S L + 92)] m0 m -> wmono asegs m0 m ->
  0 < ds_level X -> cs_data_type (ds_strm X) = Z_UNKNOWN -> detect_data_type X = Z_TEXT ->
  evt asegs (tfb_detA_post X x1 sp gp tp x5 x6 x7 x9 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (ddR x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s__tr_flush_block + 0x1ae4)%Z)) fc None m (seg_rom asegs)).
Proof using LAY.
  intros until m. intros DZ ZS MI MU WM Hl Hd Ev. unfold ddR. zstep. zstep.
  eapply (tfb_ddA_store X 1 m0); eassumption.
Qed.

Lemma tfb_ddA_loop : forall (j : nat) (X : deflate_state) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x13 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dzs haG asegs m L (ds_strm X) -> zsh asegs m (dl_S L) 14 -> mem_inv asegs m ->
  munch [(dl_S L + 88, dl_S L + 92)] m0 m -> wmono asegs m0 m ->
  (forall m', munch [(dl_S L + 88, dl_S L + 92)] m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 < ds_level X -> cs_data_type (ds_strm X) = Z_UNKNOWN ->
  ct_readable [(dl_S L + 88, dl_S L + 92)] m0 (dl_As L + 212) (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (Z.of_nat (S j) <= 224) ->
  ((exists k, 256 - Z.of_nat (S j) <= k < 256 /\ Freq X TL k <> 0) -> detect_data_type X = Z_TEXT) ->
  ((forall k, 256 - Z.of_nat (S j) <= k < 256 -> Freq X TL k = 0) -> detect_data_type X = Z_BINARY) ->
  evt asegs (tfb_detA_post X x1 sp gp tp x5 x6 x7 x9 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (ddR x1 sp gp tp x5 x6 x7 x9 (wz (dl_As L + 212 + 4 * (256 - Z.of_nat (S j)))) x13 (wz (dl_As L + 212 + 4 * (256 - Z.of_nat (S j)))) (wz (Z.of_nat (S j)))
               x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s__tr_flush_block + 0x1b7c)%Z)) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY.
  induction j as [|j IH]; intros until m; intros DZ ZS MI MU WM AM Hl Hd RDT RF Rj HT HB.
  all: pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _ & _ & _ & _ & RS).
  all: match goal with |- evt _ _ (MS (ddR _ _ _ _ _ _ _ _ _ _ _ (Z_to_bv 64 ?jj) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) =>
         destruct (RDT m MU WM MI (256 - jj) ltac:(lia)) as [RDf _]; pose proof (RF (256 - jj) ltac:(lia)) as Rf end.
  all: unfold ddR; ck3; sl; zs2; rewrite zx16_small by lia; zstep; br_cases_s K.
  - eapply (tfb_ddA_text X m0); try eassumption. apply HT. exists (256 - Z.of_nat 1). split; [lia| exact K].
  - rewrite K. zstep. zstep. zstep. zstep. br_false. zstep.
    eapply (tfb_ddA_store X 0 m0); try eassumption. apply HB. intros k Hk. replace k with (256 - Z.of_nat 1) by lia. exact K.
  - eapply (tfb_ddA_text X m0); try eassumption. apply HT. exists (256 - Z.of_nat (S (S j))). split; [lia| exact K].
  - rewrite K. zstep. zstep. zstep. zstep. br_true.
    replace (Z.of_nat (S (S j)) + -1) with (Z.of_nat (S j)) by lia.
    replace (dl_As L + 212 + 4 * (256 - Z.of_nat (S (S j))) + 4) with (dl_As L + 212 + 4 * (256 - Z.of_nat (S j))) by lia.
    eapply (IH X m0); try eassumption; try lia.
    + intros (k & Hk & Hf). apply HT. exists k. split; [lia| exact Hf].
    + intros H. apply HB. intros k Hk. destruct (Z.eq_dec k (256 - Z.of_nat (S (S j)))) as [->|NE]; [exact K| apply H; lia].
Qed.

Lemma tfb_detA_w : forall (X : deflate_state)
    (x1 sp gp tp x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dsA asegs m L X -> dzs haG asegs m L (ds_strm X) -> zsh asegs m (dl_S L) 14 -> mem_inv asegs m ->
  (forall m', munch [(dl_S L + 88, dl_S L + 92)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  0 < ds_level X -> - 2^31 <= cs_data_type (ds_strm X) < 2^31 ->
  ct_readable [(dl_S L + 88, dl_S L + 92)] m (dl_As L + 212) (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  evt asegs (tfb_detA_post X x1 sp gp tp x5 x6 x7 x9 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 F fc m)
      (MS (mkR x1 sp gp tp x5 x6 x7 x18 (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17 x9 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz TFB_DET) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY.
  intros until m. intros GA DZ ZS MI AM Hl Rdt RDT RF. unfold TFB_DET.
  pose proof (munch_refl [(dl_S L + 88, dl_S L + 92)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _ & _ & _ & _ & RS).
  open_A GA.
  pose proof DZ as (p1 & p2 & p3 & resv & ZC). unfold zs_call_cells, zs_priv_cells in ZC. cbn [app] in ZC.
  ck3. slT. zs. zstep. ck3. sl. zs. zstep. clear GA ZC.
  zstep. br_cases_s KDT.
  {
    apply evt_done. unfold tfb_detA_post. do 7 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    unfold tfb_X0. unfold Z_UNKNOWN. rewrite (proj2 (Z.eqb_neq _ _) KDT), Bool.andb_false_r. exact DZ. }
  assert (Hd : cs_data_type (ds_strm X) = Z_UNKNOWN) by exact KDT.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 0 ltac:(lia)) as [RDb0 _]. replace (dl_As L + 212 + 4 * 0) with (dl_As L + 212) in RDb0 by lia.
  pose proof (RF 0 ltac:(lia)) as Rb0.
  zstep. ck3. sl. zs2. rewrite zx16_small by lia. zstep. br_cases_s K0.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 0); [lia| reflexivity| exact K0]. }
  clear RDb0 Rb0.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 1 ltac:(lia)) as [RDb1 _]. replace (dl_As L + 212 + 4 * 1) with (dl_As L + 216) in RDb1 by lia.
  pose proof (RF 1 ltac:(lia)) as Rb1.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K1.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 1); [lia| reflexivity| exact K1]. }
  clear RDb1 Rb1.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 2 ltac:(lia)) as [RDb2 _]. replace (dl_As L + 212 + 4 * 2) with (dl_As L + 220) in RDb2 by lia.
  pose proof (RF 2 ltac:(lia)) as Rb2.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K2.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 2); [lia| reflexivity| exact K2]. }
  clear RDb2 Rb2.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 3 ltac:(lia)) as [RDb3 _]. replace (dl_As L + 212 + 4 * 3) with (dl_As L + 224) in RDb3 by lia.
  pose proof (RF 3 ltac:(lia)) as Rb3.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K3.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 3); [lia| reflexivity| exact K3]. }
  clear RDb3 Rb3.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 4 ltac:(lia)) as [RDb4 _]. replace (dl_As L + 212 + 4 * 4) with (dl_As L + 228) in RDb4 by lia.
  pose proof (RF 4 ltac:(lia)) as Rb4.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K4.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 4); [lia| reflexivity| exact K4]. }
  clear RDb4 Rb4.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 5 ltac:(lia)) as [RDb5 _]. replace (dl_As L + 212 + 4 * 5) with (dl_As L + 232) in RDb5 by lia.
  pose proof (RF 5 ltac:(lia)) as Rb5.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K5.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 5); [lia| reflexivity| exact K5]. }
  clear RDb5 Rb5.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 6 ltac:(lia)) as [RDb6 _]. replace (dl_As L + 212 + 4 * 6) with (dl_As L + 236) in RDb6 by lia.
  pose proof (RF 6 ltac:(lia)) as Rb6.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K6.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 6); [lia| reflexivity| exact K6]. }
  clear RDb6 Rb6.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 14 ltac:(lia)) as [RDb14 _]. replace (dl_As L + 212 + 4 * 14) with (dl_As L + 268) in RDb14 by lia.
  pose proof (RF 14 ltac:(lia)) as Rb14.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K14.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 14); [lia| reflexivity| exact K14]. }
  clear RDb14 Rb14.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 15 ltac:(lia)) as [RDb15 _]. replace (dl_As L + 212 + 4 * 15) with (dl_As L + 272) in RDb15 by lia.
  pose proof (RF 15 ltac:(lia)) as Rb15.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K15.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 15); [lia| reflexivity| exact K15]. }
  clear RDb15 Rb15.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 16 ltac:(lia)) as [RDb16 _]. replace (dl_As L + 212 + 4 * 16) with (dl_As L + 276) in RDb16 by lia.
  pose proof (RF 16 ltac:(lia)) as Rb16.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K16.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 16); [lia| reflexivity| exact K16]. }
  clear RDb16 Rb16.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 17 ltac:(lia)) as [RDb17 _]. replace (dl_As L + 212 + 4 * 17) with (dl_As L + 280) in RDb17 by lia.
  pose proof (RF 17 ltac:(lia)) as Rb17.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K17.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 17); [lia| reflexivity| exact K17]. }
  clear RDb17 Rb17.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 18 ltac:(lia)) as [RDb18 _]. replace (dl_As L + 212 + 4 * 18) with (dl_As L + 284) in RDb18 by lia.
  pose proof (RF 18 ltac:(lia)) as Rb18.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K18.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 18); [lia| reflexivity| exact K18]. }
  clear RDb18 Rb18.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 19 ltac:(lia)) as [RDb19 _]. replace (dl_As L + 212 + 4 * 19) with (dl_As L + 288) in RDb19 by lia.
  pose proof (RF 19 ltac:(lia)) as Rb19.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K19.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 19); [lia| reflexivity| exact K19]. }
  clear RDb19 Rb19.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 20 ltac:(lia)) as [RDb20 _]. replace (dl_As L + 212 + 4 * 20) with (dl_As L + 292) in RDb20 by lia.
  pose proof (RF 20 ltac:(lia)) as Rb20.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K20.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 20); [lia| reflexivity| exact K20]. }
  clear RDb20 Rb20.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 21 ltac:(lia)) as [RDb21 _]. replace (dl_As L + 212 + 4 * 21) with (dl_As L + 296) in RDb21 by lia.
  pose proof (RF 21 ltac:(lia)) as Rb21.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K21.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 21); [lia| reflexivity| exact K21]. }
  clear RDb21 Rb21.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 22 ltac:(lia)) as [RDb22 _]. replace (dl_As L + 212 + 4 * 22) with (dl_As L + 300) in RDb22 by lia.
  pose proof (RF 22 ltac:(lia)) as Rb22.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K22.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 22); [lia| reflexivity| exact K22]. }
  clear RDb22 Rb22.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 23 ltac:(lia)) as [RDb23 _]. replace (dl_As L + 212 + 4 * 23) with (dl_As L + 304) in RDb23 by lia.
  pose proof (RF 23 ltac:(lia)) as Rb23.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K23.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 23); [lia| reflexivity| exact K23]. }
  clear RDb23 Rb23.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 24 ltac:(lia)) as [RDb24 _]. replace (dl_As L + 212 + 4 * 24) with (dl_As L + 308) in RDb24 by lia.
  pose proof (RF 24 ltac:(lia)) as Rb24.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K24.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 24); [lia| reflexivity| exact K24]. }
  clear RDb24 Rb24.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 25 ltac:(lia)) as [RDb25 _]. replace (dl_As L + 212 + 4 * 25) with (dl_As L + 312) in RDb25 by lia.
  pose proof (RF 25 ltac:(lia)) as Rb25.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K25.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 25); [lia| reflexivity| exact K25]. }
  clear RDb25 Rb25.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 28 ltac:(lia)) as [RDb28 _]. replace (dl_As L + 212 + 4 * 28) with (dl_As L + 324) in RDb28 by lia.
  pose proof (RF 28 ltac:(lia)) as Rb28.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K28.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 28); [lia| reflexivity| exact K28]. }
  clear RDb28 Rb28.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 29 ltac:(lia)) as [RDb29 _]. replace (dl_As L + 212 + 4 * 29) with (dl_As L + 328) in RDb29 by lia.
  pose proof (RF 29 ltac:(lia)) as Rb29.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K29.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 29); [lia| reflexivity| exact K29]. }
  clear RDb29 Rb29.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 30 ltac:(lia)) as [RDb30 _]. replace (dl_As L + 212 + 4 * 30) with (dl_As L + 332) in RDb30 by lia.
  pose proof (RF 30 ltac:(lia)) as Rb30.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K30.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 30); [lia| reflexivity| exact K30]. }
  clear RDb30 Rb30.

  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 31 ltac:(lia)) as [RDb31 _]. replace (dl_As L + 212 + 4 * 31) with (dl_As L + 336) in RDb31 by lia.
  pose proof (RF 31 ltac:(lia)) as Rb31.
  zstep. ck3. slT. zs2. rewrite zx16_small by lia. zstep. br_cases_s K31.
  { eapply (tfb_ddA_bin X m); try eassumption. apply (ddt_binary X 31); [lia| reflexivity| exact K31]. }
  clear RDb31 Rb31.
  assert (H0 : forall k, 0 <= k <= 31 -> Z.testbit DD_MASK k = true -> Freq X TL k = 0).
  { intros k Hk Hb. assert (C : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30 \/ k = 31) by lia.
    repeat (destruct C as [C|C]; [subst k; first [assumption | discriminate Hb]|]). subst k. first [assumption | discriminate Hb]. }

  zstep.
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 9 ltac:(lia)) as [RDw9 _]. replace (dl_As L + 212 + 4 * 9) with (dl_As L + 248) in RDw9 by lia.
  pose proof (RF 9 ltac:(lia)) as Rw9.
  zstep. ck3. sl. zs2. rewrite zx16_small by lia. zstep. br_cases_s W9.
  { eapply (tfb_ddA_text X m); try eassumption. apply (ddt_text1 X H0). left. exact W9. }
  clear RDw9 Rw9.
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 10 ltac:(lia)) as [RDw10 _]. replace (dl_As L + 212 + 4 * 10) with (dl_As L + 252) in RDw10 by lia.
  pose proof (RF 10 ltac:(lia)) as Rw10.
  zstep. ck3. sl. zs2. rewrite zx16_small by lia. zstep. br_cases_s W10.
  { eapply (tfb_ddA_text X m); try eassumption. apply (ddt_text1 X H0). right; left. exact W10. }
  clear RDw10 Rw10.
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 13 ltac:(lia)) as [RDw13 _]. replace (dl_As L + 212 + 4 * 13) with (dl_As L + 264) in RDw13 by lia.
  pose proof (RF 13 ltac:(lia)) as Rw13.
  zstep. ck3. sl. zs2. rewrite zx16_small by lia. zstep. br_cases_s W13.
  2:{ eapply (tfb_ddA_text X m); try eassumption. apply (ddt_text1 X H0). right; right. exact W13. }
  clear RDw13 Rw13.
  pose proof (ddt_rest X H0 W9 W10 W13) as ER.
  zstep. zstep. zstep.
  replace (wz (dl_As L + 340)) with (wz (dl_As L + 212 + 4 * (256 - Z.of_nat 224))) by (f_equal; lia).
  change (wz 224) with (wz (Z.of_nat 224)).
  eapply (tfb_ddA_loop 223 X m); try eassumption; try lia.
  - intros HE. rewrite ER, (dl2_some 224 X 32); [reflexivity| | lia]. destruct HE as (k & Hk & Hf). exists k. split; [lia| exact Hf].
  - intros HZ. rewrite ER, (dl2_none 224 X 32); [reflexivity|]. intros k Hk. apply HZ. lia.
Qed.
End DET.

Section STAGE.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L wsG hsG lbG buf len last lo r me.

Lemma tfb_detA : forall Σ c Q X X0,
  0 < ds_level X -> - 2^31 <= cs_data_type (ds_strm X) < 2^31 -> (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  X0 = tfb_X0 X ->
  TK_BT RT Σ0 L wsG hsG lbG buf len last lo r me TL TFB_R1 Σ c Q X0 -> TK_DET RT Σ0 L wsG hsG lbG buf len last lo r me Σ c Q X.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X X0 Hlev Rdt RF E0 K. unfold TK_DET. intros F fc. intros until j. intros m TI0.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ _ _ _ _ BEL' _ _ LV _ _ _ _ BOK RL RLA]. below_openAG BEL'.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (rewrite LVe; apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (rewrite LVe; apply LV; left; reflexivity).
  destruct DR as [DZ ST]. lay_openAG LAY. pose proof (lag_Ss _ _ _ _ _ LAY) as SPs. unfold apart in SPs.
  open_DSTAGs ST.
  assert (SUB : sub_fp [(dl_S L + 88, dl_S L + 92)] (tfW L wsG hsG lbG lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (AM : forall m', munch [(dl_S L + 88, dl_S L + 92)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m' (munch_weaken _ _ _ _ SUB MU') WM'). }
  assert (RDT : ct_readable [(dl_S L + 88, dl_S L + 92)] m (dl_As L + 212) (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573)
    by (eapply ct_readable_rw; [exact Glt| lia| lia| cbn [disjoint_from]; lia]).
  eapply evt_cut; [eapply (tfb_detA_w RT AF Σ L LAY0 INs INb X); [exact GA| exact DZ| exact (deg_zsh _ _ _ _ _ _ _ _ _ ENV)| exact (deg_mi _ _ _ _ _ _ _ _ _ ENV)| exact AM
                                                                  | exact Hlev| exact Rdt| exact RDT| exact RF]|].
  intros ms' (y10 & y11 & y12 & y13 & y14 & y15 & m' & -> & MU & WM & MI' & DZ'). clear RDT.
  zstep. zstep. zstep.
  change (wz (dl_As L + 2904)) with (wz (dl_As L + bt_desc TL)). unfold TFB_R1 in K. eapply K.
  apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X j m m' X0 j TI0 (munch_weaken _ _ _ _ SUB MU) WM MI').
  - exact (stk_wmono' m m' _ _ (deg_stk _ _ _ _ _ _ _ _ _ ENV) WM).
  - tr_groupsAGs MU. rewrite E0. split; [exact DZ'|].
    unfold tfb_X0. destruct (_ && _);
      (constructor; [exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY0| assumption| assumption]);
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]; constructor; assumption.
  - exact (rw_cells_transport asegs _ m m' _ _ FR MU WM ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)).
Qed.
End STAGE.

