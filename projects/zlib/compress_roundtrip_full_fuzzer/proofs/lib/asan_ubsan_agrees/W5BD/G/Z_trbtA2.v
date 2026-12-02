(* W5BD clone (                  ,                     , the W5BR -> W5BD rule of b7's pairs): W5BR/G/Z_trbtA2.v md5                                 , its W5BR.G Requires to W5BD.G and haR to haI *)
(*                   , combined (B) 1.4 DEV prep (                         +                        ) of        's
   d5 stage copy: the build_tree bD_cells family's 1.4 model edits, as my ASan        twin: deflate_state 5968,
   dsD tail with bi_used h3 + pad and slid h4 + pad, five junk lists h0 .. h4. Hand items follow the build. *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA2.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA2.v from live:BOBB/Z_trbtA2.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb c21fc7a8297e6c509665aa5c52cdc787 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BuildTreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenBitlenModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA1.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Definition BT_L2 : Z := (symaddr (Symbols.Asan.s_build_tree + 0x138)%Z).
Definition BT_L2J : Z := (symaddr (Symbols.Asan.s_build_tree + 0x2f0)%Z).

Definition bD_cells (L : dlay) (s : deflate_state) (OL SL : Z) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize s)); C4 (wz (ds_lit_bufsize s)); C4 (wz (ds_sym_next s)); C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz OL); C8 (wz SL); C4 (wz (ds_matches s)); C4 (wz (ds_insert s)); C2 (wz (ds_bi_buf s)); CB 2 h2; C4 (wz (ds_bi_valid s)); CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water s)); CB 4 h4; C4 (wz 0)].

Lemma lxor_sign : forall a, 0 <= a < 2^63 -> Z.lxor a (2^63) = a + 2^63.
Proof.
  intros a H. symmetry. apply Z.add_nocarry_lxor. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia. destruct (Z.eqb_spec 63 n) as [<-|]; [|apply andb_false_r].
  rewrite andb_true_r. rewrite Z.testbit_false by lia. rewrite Z.div_small by lia. reflexivity.
Qed.
Lemma l2node_maskA : forall mc, -1 <= mc < 2^31 - 1 ->
  Z.land ((0 + - Z.b2z (Z.lxor (mc mod 18446744073709551616) 9223372036854775808 <? 9223372036854775810)) mod 18446744073709551616) (mc + 1)
  = (if mc <? 2 then mc + 1 else 0).
Proof.
  intros mc H. destruct (Z.eq_dec mc (-1)) as [->|N1]; [reflexivity|]. destruct (Z.eq_dec mc 0) as [->|N0]; [reflexivity|]. destruct (Z.eq_dec mc 1) as [->|N2]; [reflexivity|].
  rewrite (Z.mod_small mc) by lia. change 9223372036854775808 with (2^63). rewrite lxor_sign by lia.
  rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.ltb_ge mc 2)) by lia. reflexivity.
Qed.
Lemma l2node_maskA_ge : forall mc, 2 <= mc < 2^31 - 1 ->
  Z.land ((0 + - Z.b2z (Z.lxor mc 9223372036854775808 <? 9223372036854775810)) mod 18446744073709551616) (mc + 1) = 0.
Proof.
  intros mc H. change 9223372036854775808 with (2^63). rewrite lxor_sign by lia. rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Lemma l2node_maskU : forall mc, -1 <= mc < 2^31 - 1 ->
  Z.land ((0 - Z.b2z (Z.lxor (mc mod 18446744073709551616) 9223372036854775808 <? 9223372036854775810)) mod 18446744073709551616) (mc + 1)
  = (if mc <? 2 then mc + 1 else 0).
Proof.
  intros mc H. destruct (Z.eq_dec mc (-1)) as [->|N1]; [reflexivity|]. destruct (Z.eq_dec mc 0) as [->|N0]; [reflexivity|]. destruct (Z.eq_dec mc 1) as [->|N2]; [reflexivity|].
  rewrite (Z.mod_small mc) by lia. change 9223372036854775808 with (2^63). rewrite lxor_sign by lia.
  rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.ltb_ge mc 2)) by lia. reflexivity.
Qed.
Lemma l2node_maskU_ge : forall mc, 2 <= mc < 2^31 - 1 ->
  Z.land ((0 - Z.b2z (Z.lxor mc 9223372036854775808 <? 9223372036854775810)) mod 18446744073709551616) (mc + 1) = 0.
Proof.
  intros mc H. change 9223372036854775808 with (2^63). rewrite lxor_sign by lia. rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Lemma swrap32_succ_m1 : forall mc, -1 <= mc < 2^31 - 1 -> bv_swrap 32 (mc mod 18446744073709551616 + 1) = mc + 1.
Proof.
  intros mc H. destruct (Z.eq_dec mc (-1)) as [->|NE]; [reflexivity|].
  rewrite Z.mod_small by lia. apply ZG_dkit.bv_swrap32_id. lia.
Qed.

Lemma AM_shift0 : forall (RT : rt_sig) (Σ : rts RT) (W W' : list ivl) (M0 m : mem), sub_fp W' W -> munch W M0 m -> wmono bosegs M0 m ->
  (forall m', munch W M0 m' -> wmono bosegs M0 m' -> ART RT Σ m') -> forall m', munch W' m m' -> wmono bosegs m m' -> ART RT Σ m'.
Proof.
  intros RT Σ W W' M0 m SUB MU WM AM m' MU' WM'. apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']].
Qed.

Section BT2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition stree_viewA (t : tree_id) (stp : Z) : Prop :=
  (stp = 0 /\ stree_has t = false)
  \/ (0 < stp < 2^32 /\ stree_has t = true /\ shz_or RT Σ stp 12
      /\ forall mm node, mem_inv bosegs mm -> 0 <= node < 3 ->
           ov_read_bytes bosegs mm (wa (stp + node * 4 + 2)) 2 = Some (le2 (wz (stree_Len t node))) /\ 0 <= stree_Len t node < 16).

Definition abt2R (L : dlay) (T HL mc stp : Z) (x6 x8 x9 x12 x19 x20 x22 x23 x24 x25 x26 : word) (sp gp tp : word) :=
  mkR (wz T) sp gp tp (wz 2) x6 (wz 572) x8 x9 (wz (dl_As L + 5920)) (wz HL) x12 (wz stp) (wz mc) (wz (dl_As L + 3008)) (wz (ONES - (dl_As L + 3008))) (wz (ONES - stp))
      (wz (Z.shiftr (dl_As L + 5920) 3 + SHB)) x19 x20 (wz (dl_As L + 5300)) x22 x23 x24 x25 x26 (wz SHB) (wz 1) (wz (Z.shiftr (dl_As L + 5912) 3 + SHB))
      (wz (dl_As L + 5308)) (wz (ONES - (dl_As L + 5308))).

Notation Wbt2 L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5968)] (only parsing).

Notation Wbt2F L T N x9 := [(T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5968); (bv_unsigned x9 + 280, bv_unsigned x9 + 312)] (only parsing).

Definition bt2_slotsP (L : dlay) (T : Z) (j296 : list byte) : list cell := [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5912)); CB 8 j296; C8 (wz T)].

Definition bt_l2A_post (L : dlay) (s : deflate_state) (T N stp : Z) (FC DL HP : arr) (HL HM : Z) (DP : arr) (OL SL mc node : Z)
    (x6 x8 x9 x20 x24 x25 x26 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x12 h0 h1 h2 h3 h4 pcx m',
    ms' = MS (abt2R L T HL mc stp x6 x8 x9 x12 (wz node) x20 (wz mc) (wz mc) x24 x25 x26 sp gp tp) F (wz pcx) fc None m' (seg_rom bosegs)
    /\ munch (Wbt2 L T N) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' T (u16s (avct FC DL N)) /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP 573) /\ u8arr bosegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] /\ rw_cells bosegs m' (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4)
    /\ ((pcx = BT_L2 /\ HL < 2) \/ (pcx = BT_L2J /\ 2 <= HL)).

Ltac ul2_closeA ARR HPA DPA GC GD :=
  let K3 := fresh "K3" in
  zstep; zstep; sl; zs2; zstep;
  try (lazymatch goal with |- evt _ _ (MS (mkR _ _ _ _ _ _ _ _ _ _ _ _ _ (Z_to_bv 64 (?a + 0)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) => reg_as (a + 0) a end);
  zstep; br_cases K3; [|zstep];
  (apply evt_done; unfold bt_l2A_post, abt2R, bD_cells, BT_L2, BT_L2J; exn_8;
   split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [exact ARR|]; split; [exact HPA|]; split; [exact DPA|];
   split; [exact GC|]; split; [close_cells GD|];
   first [left; split; [reflexivity| lia] | right; split; [reflexivity| lia]]).

Lemma bt_l2A_iter : forall (s : deflate_state) (t : tree_id) (T N HL mc stp HM OL SL node mc' : Z) (FC DL HP DP : arr) (h0 h1 h2 h3 h4 j296 j328 : list byte) (m0 : mem)
    (x6 x8 x9 x12 x19 x20 x22 x23 x24 x25 x26 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bosegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] -> rw_cells bosegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells bosegs m0 (bv_unsigned x9 + 280) (bt2_slotsP L T j296) -> rw_cells bosegs m0 (bv_unsigned x9 + 320) (bt1_slotsB L j328) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 ->
  mem_inv bosegs m -> munch (Wbt2 L T N) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wbt2 L T N) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 3 <= N -> arr_len FC = N -> arr_len HP = 573 -> arr_len DP = 573 ->
  stree_viewA t stp -> stp mod 4 = 0 -> 0 <= HL < 2 -> -1 <= mc < 286 -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  (node, mc') = l2node mc ->
  evt bosegs (bt_l2A_post L s T N stp (arr_set FC node (wrap16 1)) DL (arr_set HP (HL + 1) node) (HL + 1) HM (arr_set DP node (wrap8 0))
               (wrap64 (OL - 1)) (if stree_has t then wrap64 (SL - stree_Len t node) else SL) mc' node
               x6 x8 x9 x20 x24 x25 x26 sp gp tp F fc m0)
      (MS (abt2R L T HL mc stp x6 x8 x9 x12 x19 x20 x22 x23 x24 x25 x26 sp gp tp) F (wz BT_L2) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR HPA DPA GC GD FRP FRB SP9 SPH MI MU WM AM AL4 RT1 RT2 RN LFC LHP LDP SV ALS RHL Rmc ROL RSL ENODE.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  unfold abt2R, BT_L2, bD_cells in *.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  assert (En : node = (if mc <? 2 then mc + 1 else 0) /\ mc' = (if mc <? 2 then mc + 1 else mc)).
  { unfold l2node in ENODE. destruct (mc <? 2); inversion ENODE; auto. }
  destruct En as [En Emc']. assert (Rnode : 0 <= node < 3) by (rewrite En; destruct (Z.ltb_spec mc 2); lia).
  assert (Rstp : 0 <= stp < 2^32) by (destruct SV as [[-> _]|(R & _)]; lia).
  apply (rw_cells_transport bosegs _ _ _ _ _ FRP) in MU as FP; [| exact WM| cbn [disjoint_from cells_size csize Nat.add bt2_slotsP]; lia]; unfold bt2_slotsP in FP.
  apply (rw_cells_transport bosegs _ _ _ _ _ FRB) in MU as FB; [| exact WM| cbn [disjoint_from cells_size csize Nat.add bt1_slotsB]; lia]; unfold bt1_slotsB in FB.

  zs2. rewrite swrap32_succ_m1 by lia. zstep. try reg_as (mc + 1 + 0) (mc + 1).
  zstep. br_cases K.
  -
    rewrite (proj2 (Z.ltb_lt _ _) K) in En, Emc'. subst node mc'.
    zstep. try reg_as (mc + 1 + 0) (mc + 1).

    zstep. zstep. sl. zs2. zs. gTi. zstep. shl_norm. gTi. zstep.
    ck3. sl.
    zstep. zstep. zstep.
    first [rewrite l2node_maskA by lia | rewrite l2node_maskU by lia]. rewrite (proj2 (Z.ltb_lt _ _) K).
    zstep. shl_norm. zstep.
    h32_store HPA HP 573 (dl_As L + 3008) (HL + 1) (mc + 1) ltac:(reflexivity).

    gTi. zstep. zstep. zstep. zstep. gTi. zstep. gTi.
    ck3. sl.
    ct_store_fc ARR FC DL N T (mc + 1) (wrap16 1) ltac:(reflexivity).

    gTi. gTi. zstep. ck3. sl.
    pb_store DPA DP 573 (dl_As L + 5308) (mc + 1) (wrap8 0) ltac:(reflexivity).

    zstep. zstep. gTi. zstep. try reg_as (mc + 1 + 0) (mc + 1). zstep. zs. zstep. zs.

    zstep. destruct SV as [[Es Eh]|(Rs0 & Eh & ORst & RDS)]; rewrite Eh.
    + subst stp. br_true. ul2_closeA ARR HPA DPA GC GD.
    + br_false. lazymatch goal with H : mem_inv bosegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (RDS mm (mc + 1) H ltac:(lia)) as [RDl Rsl] end.
      gTi. zstep. zstep. gTi. zstep. ck3. sl.
      zstep. zstep. gTi. zstep. try reg_as (mc + 1 + 0) (mc + 1).
      zs. rewrite zx16_small by lia. zs. zstep. zs.
      ul2_closeA ARR HPA DPA GC GD.
  -
    rewrite (proj2 (Z.ltb_ge _ _)) in En, Emc' by lia. subst node mc'.
    zstep. try reg_as (mc + 0) mc.
    zstep. try reg_as (mc + 0) mc.
    zstep. zstep. sl. zs2. zs. gTi. zstep. shl_norm. gTi. zstep.
    ck3. sl.
    zstep. zstep. zstep.
    first [rewrite l2node_maskA_ge by lia | rewrite l2node_maskU_ge by lia].
    zstep. shl_norm. zstep.
    h32_store HPA HP 573 (dl_As L + 3008) (HL + 1) 0 ltac:(reflexivity).
    gTi. zstep. zstep. zstep. zstep. gTi. zstep. gTi.
    ck3. sl.
    ct_store_fc ARR FC DL N T 0 (wrap16 1) ltac:(reflexivity).
    gTi. gTi. zstep. ck3. sl.
    pb_store DPA DP 573 (dl_As L + 5308) 0 (wrap8 0) ltac:(reflexivity).
    zstep. zstep. gTi. zstep. try reg_as (mc + 0) mc. zstep. zs. zstep. zs.
    zstep. destruct SV as [[Es Eh]|(Rs0 & Eh & ORst & RDS)]; rewrite Eh.
    + subst stp. br_true. ul2_closeA ARR HPA DPA GC GD.
    + br_false. lazymatch goal with H : mem_inv bosegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (RDS mm 0 H ltac:(lia)) as [RDl Rsl] end.
      change (0 * 4) with 0 in RDl. replace (stp + 0 + 2) with (stp + 2) in RDl by lia.
      gTi. zstep. try reg_as (stp + 0 * 4) stp. try reg_as (stp + 0) stp. zstep. gTi. zstep. try reg_as (stp + 0 + 2) (stp + 2). ck3. sl.
      zstep. zstep. gTi. zstep. try reg_as (mc + 0) mc.
      zs. rewrite zx16_small by lia. zs. zstep. zs.
      ul2_closeA ARR HPA DPA GC GD.
Qed.

Definition bt_loop2A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL mc stp : Z) (DL BC : arr) (HM MC : Z) (R : deflate_state * Z) (j296 : list byte)
    (x8 x9 x20 x24 x25 x26 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x12 x14 x15 x16 x17 x18 x19 x22 x28 x29 x30 x31 h0 h1 h2 h3 h4 FC' HP' HL' DP' OL' SL' mc' m',
    ms' = MS (mkR (wz T) sp gp tp x5 x6 x7 x8 x9 x10 (wz HL') x12 (wz stp) x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 5300)) x22 (wz mc') x24 x25 x26
                  (wz SHB) x28 x29 x30 x31) F (wz BT_L2J) fc None m' (seg_rom bosegs)
    /\ munch (Wbt2F L T N x9) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' T (u16s (avct FC' DL N)) /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr bosegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz HL'); C4 (wz HM)] /\ rw_cells bosegs m' (dl_As L + 5881) (bD_cells L s OL' SL' h0 h1 h2 h3 h4)
    /\ rw_cells bosegs m' (bv_unsigned x9 + 280) (bt2_slotsP L T j296)
    /\ R = (bt_upd s t FC' DL HP' HL' HM DP' BC OL' SL' MC, mc')
    /\ arr_len FC' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573 /\ HL' = Z.max HL 2 /\ -1 <= mc' <= Z.max mc 2 /\ 0 <= OL' < 2^64 /\ 0 <= SL' < 2^64.

Lemma bt_loop2A : forall (s : deflate_state) (t : tree_id) (T N HL mc stp HM OL SL MC : Z) (FC DL HP DP BC : arr) (h0 h1 h2 h3 h4 j288 j296 j304 j328 : list byte)
    (R : deflate_state * Z) (m0 : mem)
    (x8 x9 x11 x21 x22 x23 x24 x25 x26 x28 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bosegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] -> rw_cells bosegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells bosegs m (bv_unsigned x9 + 280) [C8 (wz (dl_As L)); CB 8 j288; CB 8 j296; CB 8 j304] -> rw_cells bosegs m0 (bv_unsigned x9 + 320) (bt1_slotsB L j328) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 ->
  mem_inv bosegs m -> munch (Wbt2F L T N x9) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wbt2F L T N x9) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 3 <= N -> arr_len FC = N -> arr_len HP = 573 -> arr_len DP = 573 ->
  stree_viewA t stp -> stp mod 4 = 0 -> 0 <= HL < 2^31 -> -1 <= mc < 286 -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  R = build_tree_loop2 2 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t mc ->
  evt bosegs (bt_loop2A_post L s t T N HL mc stp DL BC HM MC R j296 x8 x9 (wz (dl_As L + 2047)) x24 x25 x26 sp gp tp F fc m0)
      (MS (abt1R L T (sd_elems t) (sd_elems t) mc (wz T) x8 x9 x11 (wz 4096) (wz stp) (wz (dl_As L + 2047)) x21 x22 x23 x24 x25 x26 x28 sp gp tp) F (wz BT_L1X) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR HPA DPA GC GD FP FRB SP9 SPH MI MU WM AM AL4 RT1 RT2 RN LFC LHP LDP SV ALS RHL Rmc ROL RSL ER.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  assert (Rstp : 0 <= stp < 2^32) by (destruct SV as [[-> _]|(R0 & _)]; lia).
  assert (SUB : sub_fp (Wbt2 L T N) (Wbt2F L T N x9)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
  apply (rw_cells_transport bosegs _ _ _ _ _ FRB) in MU as FB; [| exact WM| cbn [disjoint_from cells_size csize Nat.add bt1_slotsB]; lia]; unfold bt1_slotsB in FB.
  unfold abt1R, BT_L1X. unfold bD_cells in GD.

  zstep. zstep. gTi. zstep. zs2. zs2. try reg_as (4096 + 1816) 5912. zstep. zstep. zstep. try reg_as (dl_As L + (4096 + 1816)) (dl_As L + 5912).
  zs. zs.
  zstep. br_cases K.
  -
    rewrite RefBuildTree2.L2_out in ER by lia.
    zstep. try reg_as (mc + 0) mc.
    apply evt_done. unfold bt_loop2A_post. exn_29.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR|]. split; [exact HPA|]. split; [exact DPA|].
    split; [exact GC|]. split; [exact GD|]. split; [unfold bt2_slotsP; close_cells FP|]. split; [exact ER|].
    split; [exact LFC|]. split; [exact LHP|]. split; [exact LDP|]. split; [lia|]. split; [lia|]. split; [exact ROL| exact RSL].
  -
    zstep. reg_as (dl_As L + 2047 + 961) (dl_As L + 3008).
    zstep. rewrite (zb_lxor_ones (dl_As L + 3008)) by lia.
    gTi.
    zstep. zstep. reg_as (dl_As L + 5912 + 8) (dl_As L + 5920).
    zstep. rewrite (zb_lxor_ones stp) by lia.
    zstep. zstep. zstep. zstep.
    zstep. zs2. try reg_as (4096 + 1212) 5308. zstep. zstep. zstep. try reg_as (dl_As L + (4096 + 1212)) (dl_As L + 5308).
    zstep. rewrite (zb_lxor_ones (dl_As L + 5308)) by lia.
    zstep.
    clear FB.
    rewrite RefBuildTree2.L2_step in ER by lia. destruct (RefBuildTree2.l2node mc) as [node mc1] eqn:E1. symmetry in E1.
    assert (Rn1 : -1 <= mc1 <= Z.max mc 2) by (unfold RefBuildTree2.l2node in E1; destruct (Z.ltb_spec mc 2); inversion E1; lia).
    assert (ROL1 : 0 <= wrap64 (OL - 1) < 2^64) by apply wrap64_range.
    assert (RSL1 : 0 <= (if stree_has t then wrap64 (SL - stree_Len t node) else SL) < 2^64) by (destruct (stree_has t); [apply wrap64_range| exact RSL]).

    lazymatch goal with HF : rw_cells bosegs ?mm1 (bv_unsigned x9 + 280) _ |- evt _ _ (MS _ _ _ _ _ ?mm1 _) =>
      rename HF into FP1;
      apply (rw_cells_transport bosegs _ _ _ _ _ FRB) in MU as FB1; [| exact WM| cbn [disjoint_from cells_size csize Nat.add bt1_slotsB]; lia];
      assert (AM1 : forall m', munch (Wbt2 L T N) mm1 m' -> wmono bosegs mm1 m' -> ART RT Σ m') by exact (AM_shift0 RT Σ _ _ _ _ SUB MU WM AM);
      pose proof MU as MU0; pose proof WM as WM0;
      callA (bt_l2A_iter s t T N HL mc stp HM OL SL node mc1 FC DL HP DP h0 h1 h2 h3 h4 j296 j328 mm1)
    end.
    1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact GD. } 1:{ unfold bt2_slotsP; close_cells FP1. } 1:{ exact FB1. } 1:{ exact SP9. } 1:{ exact SPH. }
    1:{ exact MI. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM1. } 1:{ exact AL4. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. }
    1:{ exact LFC. } 1:{ exact LHP. } 1:{ exact LDP. } 1:{ exact SV. } 1:{ exact ALS. } 1:{ lia. } 1:{ exact Rmc. } 1:{ exact ROL. } 1:{ exact RSL. } 1:{ exact E1. }
    clear MU WM MI ARR HPA DPA GC GD.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> K1]|[-> K1]] end.
    +
      rewrite RefBuildTree2.L2_step in ER by lia. destruct (RefBuildTree2.l2node mc1) as [node2 mc2] eqn:E2. symmetry in E2.
      assert (Rn2 : -1 <= mc2 <= Z.max mc 2) by (unfold RefBuildTree2.l2node in E2; destruct (Z.ltb_spec mc1 2); inversion E2; lia).
      unfold BT_L2.
      match goal with HT : u8arr bosegs ?mm T _, HA : u32arr bosegs ?mm _ _, HD : u8arr bosegs ?mm (dl_As L + 5308) _, HG : rw_cells bosegs ?mm (dl_As L + 5300) _,
                       HGD : rw_cells bosegs ?mm (dl_As L + 5881) (bD_cells _ _ _ _ ?g0 ?g1 ?g2 ?g3 ?g4), MUr : munch _ ?mb ?mm, WMr : wmono bosegs ?mb ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        callA (bt_l2A_iter s t T N (HL + 1) mc1 stp HM (wrap64 (OL - 1)) (if stree_has t then wrap64 (SL - stree_Len t node) else SL) node2 mc2
                (arr_set FC node (wrap16 1)) DL (arr_set HP (HL + 1) node) (arr_set DP node (wrap8 0)) g0 g1 g2 g3 g4 j296 j328 mb);
        [exact HT| exact HA| exact HD| exact HG| exact HGD| unfold bt2_slotsP; close_cells FP1| exact FB1| exact SP9| exact SPH| eassumption| exact MUr| exact WMr| exact AM1| exact AL4| exact RT1| exact RT2| exact RN
        | rewrite arr_len_set; exact LFC| rewrite arr_len_set; exact LHP| rewrite arr_len_set; exact LDP| exact SV| exact ALS| lia| lia| exact ROL1| exact RSL1| exact E2|];
        clear HT HA HD HG HGD MUr WMr end.
      match goal with H : _ \/ _ |- _ => destruct H as [[-> K2]|[-> K2]] end; [exfalso; lia|].
      cbn [build_tree_loop2] in ER.
      match goal with MUc : munch _ ?mb ?mm, WMc : wmono bosegs ?mb ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        apply (rw_cells_transport bosegs _ _ _ _ _ FP1) in MUc as FP2; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
        pose proof (munch_trans _ _ _ _ MU0 (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM0 WMc) as WMF end.
      apply evt_done. unfold bt_loop2A_post, abt2R. exn_29.
      split; [reflexivity|]. split; [exact MUF|]. split; [exact WMF|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. split; [eassumption|]. split; [unfold bt2_slotsP; close_cells FP2|]. split; [exact ER|].
      split; [rewrite !arr_len_set; exact LFC|]. split; [rewrite !arr_len_set; exact LHP|]. split; [rewrite !arr_len_set; exact LDP|].
      split; [lia|]. split; [lia|]. split; [apply wrap64_range|]. destruct (stree_has t); [apply wrap64_range| exact RSL].
    + rewrite RefBuildTree2.L2_out in ER by lia.
      match goal with MUc : munch _ ?mb ?mm, WMc : wmono bosegs ?mb ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        apply (rw_cells_transport bosegs _ _ _ _ _ FP1) in MUc as FP2; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
        pose proof (munch_trans _ _ _ _ MU0 (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM0 WMc) as WMF end.
      apply evt_done. unfold bt_loop2A_post, abt2R. exn_29.
      split; [reflexivity|]. split; [exact MUF|]. split; [exact WMF|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. split; [eassumption|]. split; [unfold bt2_slotsP; close_cells FP2|]. split; [exact ER|].
      split; [rewrite !arr_len_set; exact LFC|]. split; [rewrite !arr_len_set; exact LHP|]. split; [rewrite !arr_len_set; exact LDP|].
      split; [lia|]. split; [lia|]. split; [exact ROL1| exact RSL1].
Qed.
End BT2.
