(* W5BD clone (                         ,                       ): W5BR/G/Z_trfbA7.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trfbA7.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trfbA7.v from live:BOBB/Z_trfbA7.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 3ecde8c68d8e21a7ecf7db7c13a18205 *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_fbpure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreesTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BitsModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BitsModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TrSmallModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FlushBlockModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefFlushBlk13.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trfbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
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

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.

Ltac gB := zstep; lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with true; [cbv iota| symmetry; apply (proj2 (Bool.negb_true_iff _)); apply ltu_neg_false; lia] end.

Section DET.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Definition ddR (x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L)) x9 (wz (dl_S L + 88)) x11 (wz (Z.shiftr (dl_S L + 88) 3 + SHB)) x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 x26 x27 x28 x29 x30 x31.

Definition tfb_detA_post (X : deflate_state)
    (x1 sp gp tp x6 x7 x9 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x10 x11 x12 x13 x14 x15 x16 x17 m',
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz 0x98bcc) fc None m' (seg_rom bosegs)
    /\ munch [(dl_S L + 88, dl_S L + 92)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ dzs haI bosegs m' L (ds_strm (tfb_X0 X)).

Lemma tfb_X0_strm : forall s, 0 < ds_level s -> cs_data_type (ds_strm s) = Z_UNKNOWN ->
  ds_strm (tfb_X0 s) = cset_data_type (ds_strm s) (detect_data_type s).
Proof. intros s Hl Hd. unfold tfb_X0. rewrite (proj2 (Z.ltb_lt _ _) Hl), Hd. reflexivity. Qed.

Lemma tfb_ddA_store : forall (X : deflate_state) (v : Z) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dzs haI bosegs m L (ds_strm X) -> zsh bosegs m (dl_S L) 14 -> mem_inv bosegs m ->
  munch [(dl_S L + 88, dl_S L + 92)] m0 m -> wmono bosegs m0 m ->
  0 < ds_level X -> cs_data_type (ds_strm X) = Z_UNKNOWN -> detect_data_type X = v ->
  evt bosegs (tfb_detA_post X x1 sp gp tp x6 x7 x9 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (ddR x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 (wz v) x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x98bc0) fc None m (seg_rom bosegs)).
Proof using LAY.
  intros until m. intros DZ ZS MI MU WM Hl Hd Ev. unfold ddR.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct DZ as (p1 & p2 & p3 & resv & ZC). unfold zs_call_cells, zs_priv_cells in ZC. cbn [app] in ZC.
  zstep. sl. zs.
  apply evt_done. unfold tfb_detA_post. exn_10.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  rewrite (tfb_X0_strm X Hl Hd), Ev. exists p1, p2, p3, resv. unfold zs_call_cells, zs_priv_cells. cbn [app].
  close_cells ZC.
Qed.

Lemma tfb_ddA_bin : forall (X : deflate_state) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dzs haI bosegs m L (ds_strm X) -> zsh bosegs m (dl_S L) 14 -> mem_inv bosegs m ->
  munch [(dl_S L + 88, dl_S L + 92)] m0 m -> wmono bosegs m0 m ->
  0 < ds_level X -> cs_data_type (ds_strm X) = Z_UNKNOWN -> detect_data_type X = Z_BINARY ->
  evt bosegs (tfb_detA_post X x1 sp gp tp x6 x7 x9 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (ddR x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x98bbc) fc None m (seg_rom bosegs)).
Proof using LAY.
  intros until m. intros DZ ZS MI MU WM Hl Hd Ev. unfold ddR. zstep.
  eapply (tfb_ddA_store X 0 m0); eassumption.
Qed.
Lemma tfb_ddA_text : forall (X : deflate_state) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dzs haI bosegs m L (ds_strm X) -> zsh bosegs m (dl_S L) 14 -> mem_inv bosegs m ->
  munch [(dl_S L + 88, dl_S L + 92)] m0 m -> wmono bosegs m0 m ->
  0 < ds_level X -> cs_data_type (ds_strm X) = Z_UNKNOWN -> detect_data_type X = Z_TEXT ->
  evt bosegs (tfb_detA_post X x1 sp gp tp x6 x7 x9 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (ddR x1 sp gp tp x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x98bb4) fc None m (seg_rom bosegs)).
Proof using LAY.
  intros until m. intros DZ ZS MI MU WM Hl Hd Ev. unfold ddR. zstep. zstep.
  eapply (tfb_ddA_store X 1 m0); eassumption.
Qed.

Lemma tfb_ddA_loop : forall (j : nat) (X : deflate_state) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dzs haI bosegs m L (ds_strm X) -> zsh bosegs m (dl_S L) 14 -> mem_inv bosegs m ->
  munch [(dl_S L + 88, dl_S L + 92)] m0 m -> wmono bosegs m0 m ->
  (forall m', munch [(dl_S L + 88, dl_S L + 92)] m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  0 < ds_level X -> cs_data_type (ds_strm X) = Z_UNKNOWN ->
  ct_readable [(dl_S L + 88, dl_S L + 92)] m0 (dl_As L + 212) (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (Z.of_nat (S j) <= 224) ->
  ((exists k, 256 - Z.of_nat (S j) <= k < 256 /\ Freq X TL k <> 0) -> detect_data_type X = Z_TEXT) ->
  ((forall k, 256 - Z.of_nat (S j) <= k < 256 -> Freq X TL k = 0) -> detect_data_type X = Z_BINARY) ->
  evt bosegs (tfb_detA_post X x1 sp gp tp x6 x7 x9 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (ddR x1 sp gp tp x5 x6 x7 x9 (wz (dl_As L + 212 + 4 * (256 - Z.of_nat (S j)))) (wz (18446744073709551615 - (dl_As L + 212)))
               (wz (dl_As L + 212 + 4 * (256 - Z.of_nat (S j)))) (wz (Z.of_nat (S j))) (wz (4 * (256 - Z.of_nat (S j)))) x17
               x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x98d40) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY.
  induction j as [|j IH]; intros until m; intros DZ ZS MI MU WM AM Hl Hd RDT RF Rj HT HB.
  all: pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & _ & _ & _ & _ & RS).
  all: match goal with |- evt _ _ (MS (ddR _ _ _ _ _ _ _ _ _ _ _ (Z_to_bv 64 ?jj) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) =>
         destruct (RDT m MU WM MI (256 - jj) ltac:(lia)) as [RDf _]; pose proof (RF (256 - jj) ltac:(lia)) as Rf end.
  all: unfold ddR; ustep TFB_TRAP; ck3; sl; zs2; rewrite zx16_small by lia; zstep; br_cases_s K.
  - eapply (tfb_ddA_text X m0); try eassumption. apply HT. exists (256 - Z.of_nat 1). split; [lia| exact K].
  - rewrite K. zstep. zstep. zstep. zstep. zstep. br_false. zstep.
    eapply (tfb_ddA_store X 0 m0); try eassumption. apply HB. intros k Hk. replace k with (256 - Z.of_nat 1) by lia. exact K.
  - eapply (tfb_ddA_text X m0); try eassumption. apply HT. exists (256 - Z.of_nat (S (S j))). split; [lia| exact K].
  - rewrite K. zstep. zstep. zstep. zstep. zstep. br_true.
    replace (Z.of_nat (S (S j)) + -1) with (Z.of_nat (S j)) by lia.
    replace (dl_As L + 212 + 4 * (256 - Z.of_nat (S (S j))) + 4) with (dl_As L + 212 + 4 * (256 - Z.of_nat (S j))) by lia.
    replace (4 * (256 - Z.of_nat (S (S j))) + 4) with (4 * (256 - Z.of_nat (S j))) by lia.
    eapply (IH X m0); try eassumption; try lia.
    + intros (k & Hk & Hf). apply HT. exists k. split; [lia| exact Hf].
    + intros H. apply HB. intros k Hk. destruct (Z.eq_dec k (256 - Z.of_nat (S (S j)))) as [->|NE]; [exact K| apply H; lia].
Qed.

Ltac dd_bits n RDT RF :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 625456) _ _ _ _) => idtac
  | |- evt _ _ (MS _ _ (Z_to_bv 64 625376) _ _ _ _) =>
      zs2; zstep; first [br_true | br_false];
      lazymatch goal with
      | |- evt _ _ (MS _ _ (Z_to_bv 64 625364) _ _ _ _) => zs2; zs2; zstep; first [br_true | br_false]; let n' := eval vm_compute in (n + 1) in dd_bits n' RDT RF
      | |- evt _ _ (MS _ _ (Z_to_bv 64 625384) _ _ ?mc _) =>
          gTi; zs2;
          let RD := fresh "RDb" in let Rb := fresh "Rb" in let K := fresh "Kb" in
          (lazymatch goal with MI : mem_inv bosegs ?mc' |- evt _ _ (MS _ _ _ _ _ ?mc' _) =>
             destruct (RDT mc' (munch_refl _ _) (wmono_refl _ _) MI n ltac:(lia)) as [RD _] end);
          pose proof (RF n ltac:(lia)) as Rb;
          ck3; sl; zs2; rewrite (zx16_small (arr_get _ n)) by lia; zstep; br_cases_s K;
          [ rewrite ?K; zs2; zs2; zstep; first [br_true | br_false]; clear RD Rb; let n' := eval vm_compute in (n + 1) in dd_bits n' RDT RF
          | zstep; eapply tfb_ddA_bin; try eassumption; apply (ddt_binary _ n); [lia| reflexivity| exact K] ]
      end
  end.

Lemma tfb_detA_w : forall (X : deflate_state)
    (x1 sp gp tp x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dsA bosegs m L X -> dzs haI bosegs m L (ds_strm X) -> zsh bosegs m (dl_S L) 14 -> mem_inv bosegs m ->
  (forall m', munch [(dl_S L + 88, dl_S L + 92)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  0 < ds_level X -> - 2^31 <= cs_data_type (ds_strm X) < 2^31 ->
  ct_readable [(dl_S L + 88, dl_S L + 92)] m (dl_As L + 212) (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  evt bosegs (tfb_detA_post X x1 sp gp tp x6 x7 x9 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m)
      (MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz TFB_DET) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY.
  intros until m. intros GA DZ ZS MI AM Hl Rdt RDT RF. unfold TFB_DET.
  pose proof (munch_refl [(dl_S L + 88, dl_S L + 92)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & _ & _ & _ & _ & RS).
  open_A GA.
  pose proof DZ as (p1 & p2 & p3 & resv & ZC). unfold zs_call_cells, zs_priv_cells in ZC. cbn [app] in ZC.

  ck3. slT. zs. gTi. zs2. al8 (dl_S L). gTi.
  zstep. ck3. sl. zs. zstep. clear GA ZC.
  zstep. br_cases_s KDT.
  {
    apply evt_done. unfold tfb_detA_post. exn_10.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    unfold tfb_X0. unfold Z_UNKNOWN. rewrite (proj2 (Z.eqb_neq _ _) KDT), Bool.andb_false_r. exact DZ. }
  assert (Hd : cs_data_type (ds_strm X) = Z_UNKNOWN) by exact KDT.

  zstep. zstep. zstep. zs2. rewrite zb_lxor_ones by lia. zstep. zstep. zstep. zstep.
  dd_bits 0 RDT RF.
  assert (H0 : forall k, 0 <= k <= 31 -> Z.testbit DD_MASK k = true -> Freq X TL k = 0).
  { intros k Hk Hb. assert (C : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30 \/ k = 31) by lia.
    repeat (destruct C as [C|C]; [subst k; first [assumption | discriminate Hb]|]). subst k. first [assumption | discriminate Hb]. }

  zstep. gB. zstep.
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 9 ltac:(lia)) as [RDw9 _]. replace (dl_As L + 212 + 4 * 9) with (dl_As L + 248) in RDw9 by lia.
  pose proof (RF 9 ltac:(lia)) as Rw9.
  ck3. slT. zs2. rewrite (zx16_small (arr_get _ 9)) by lia. zstep. br_cases_s W9.
  { eapply (tfb_ddA_text X m); try eassumption. apply (ddt_text1 X H0). left. exact W9. }
  clear RDw9 Rw9.
  zstep. gB. zstep.
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 10 ltac:(lia)) as [RDw10 _]. replace (dl_As L + 212 + 4 * 10) with (dl_As L + 252) in RDw10 by lia.
  pose proof (RF 10 ltac:(lia)) as Rw10.
  ck3. slT. zs2. rewrite (zx16_small (arr_get _ 10)) by lia. zstep. br_cases_s W10.
  { eapply (tfb_ddA_text X m); try eassumption. apply (ddt_text1 X H0). right; left. exact W10. }
  clear RDw10 Rw10.
  zstep. gB. zstep.
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI 13 ltac:(lia)) as [RDw13 _]. replace (dl_As L + 212 + 4 * 13) with (dl_As L + 264) in RDw13 by lia.
  pose proof (RF 13 ltac:(lia)) as Rw13.
  ck3. slT. zs2. rewrite (zx16_small (arr_get _ 13)) by lia. zstep. br_cases_s W13.
  2:{ eapply (tfb_ddA_text X m); try eassumption. apply (ddt_text1 X H0). right; right. exact W13. }
  clear RDw13 Rw13.
  pose proof (ddt_rest X H0 W9 W10 W13) as ER.

  zstep. zstep. zstep. zstep. try reg_as (dl_As L + 340 + 0) (dl_As L + 340).
  replace (wz (dl_As L + 340)) with (wz (dl_As L + 212 + 4 * (256 - Z.of_nat 224))) by (f_equal; lia).
  change (wz 224) with (wz (Z.of_nat 224)). change (wz 128) with (wz (4 * (256 - Z.of_nat 224))).
  eapply (tfb_ddA_loop 223 X m); try eassumption; try lia.
  - intros HE. rewrite ER, (dl2_some 224 X 32); [reflexivity| | lia]. destruct HE as (k & Hk & Hf). exists k. split; [lia| exact Hf].
  - intros HZ. rewrite ER, (dl2_none 224 X 32); [reflexivity|]. intros k Hk. apply HZ. lia.
Qed.
End DET.

Section STAGE.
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
  assert (AM : forall m', munch [(dl_S L + 88, dl_S L + 92)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m' (munch_weaken _ _ _ _ SUB MU') WM'). }
  assert (RDT : ct_readable [(dl_S L + 88, dl_S L + 92)] m (dl_As L + 212) (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573)
    by (eapply ct_readable_rw; [exact Glt| lia| lia| cbn [disjoint_from]; lia]).
  eapply evt_cut; [eapply (tfb_detA_w RT AF Σ L LAY0 INs INb X); [exact GA| exact DZ| exact (deg_zsh _ _ _ _ _ _ _ _ _ ENV)| exact (deg_mi _ _ _ _ _ _ _ _ _ ENV)| exact AM
                                                                  | exact Hlev| exact Rdt| exact RDT| exact RF]|].
  intros ms' (y5 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & -> & MU & WM & MI' & DZ'). clear RDT.
  zstep. reg_as (dl_As L + 2047 + 857) (dl_As L + 2904). zstep. zstep.
  change (wz (dl_As L + 2904)) with (wz (dl_As L + bt_desc TL)). unfold TFB_R1 in K. eapply K.
  apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X j m m' X0 j TI0 (munch_weaken _ _ _ _ SUB MU) WM MI').
  - exact (stk_wmono' m m' _ _ (deg_stk _ _ _ _ _ _ _ _ _ ENV) WM).
  - tr_groupsAGs MU. rewrite E0. split; [exact DZ'|].
    unfold tfb_X0. destruct (_ && _);
      (constructor; [exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY0| assumption| assumption]);
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]; constructor; assumption.
  - exact (rw_cells_transport bosegs _ m m' _ _ FR MU WM ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)).
Qed.
End STAGE.
