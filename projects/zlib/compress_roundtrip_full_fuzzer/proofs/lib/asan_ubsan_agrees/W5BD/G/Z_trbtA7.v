(* W5BD clone (                         ,                       ): W5BR/G/Z_trbtA7.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA7.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA7.v from live:BOBB/Z_trbtA7.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 12d6c23da72322df59dc9865a42c7de1 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree4.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA4.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Definition BT_L4 : Z := 0x9a908.
Definition L4_NODE : Z := 0x9a980.
Definition L4_DOWN : Z := 0x9ac04.

Definition bt4_slots (L : dlay) (T E : Z) : list cell :=
  [C8 (wz 0); C8 (wz E); C8 (wz (ONES - T)); C8 (wz (dl_As L)); C8 (wz (dl_As L + 5912)); C8 (wz (ONES - (dl_As L + 5308))); C8 (wz T);
   C8 (wz (dl_As L + 5304)); C8 (wz (dl_As L + 5300)); C8 (wz (ONES - (dl_As L + 3008))); C8 (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)); C8 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB))].

Definition al4R (L : dlay) (T HL node : Z) (x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 x17 x23 x28 x29 x30 x31 : word) (gp tp : word) :=
  mkR (wz T) x9 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 (wz HL) (wz 572) x16 x17 (wz (dl_As L + 3012)) (wz (T + node * 4)) (wz (dl_As L + 3008)) (wz (dl_As L + 5308))
      (wz node) x23 (wz (Z.shiftr (dl_As L + 3012) 3 + SHB)) (wz (T + node * 4)) (wz node) (wz SHB) x28 x29 x30 x31.

Notation W4h lo x9 L := [(lo%Z, bv_unsigned x9); (dl_As L + 3008, dl_As L + 5308)] (only parsing).
Notation W5m L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5881)] (only parsing).

Lemma le2_add_swrap16 : forall a b, le2 (wz (bv_swrap 16 a + b)) = le2 (wz (wrap16 (b + a))).
Proof.
  intros a b. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem.
  rewrite Z.add_mod by lia. rewrite (swrap_mod 16 a 16) by (cbn; lia). rewrite <- Z.add_mod by lia. f_equal. lia.
Qed.
Lemma le2_add_swrap16r : forall a b, le2 (wz (b + bv_swrap 16 a)) = le2 (wz (wrap16 (a + b))).
Proof.
  intros a b. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem.
  rewrite Z.add_mod by lia. rewrite (swrap_mod 16 a 16) by (cbn; lia). rewrite <- Z.add_mod by lia. f_equal. lia.
Qed.

Definition l4A_remove_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM node lo : Z) (FC DL HP DP BC : arr) (OL SL MC : Z)
    (x6 x7 x8 x9 x16 x17 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 y6 y7 x10 x11 x12 x13 x14 x15 y16 y17 y28 y29 y30 y31 HP2 m',
    ms' = MS (mkR x1 x9 gp tp x5 y6 y7 x8 x9 x10 x11 x12 x13 x14 x15 y16 y17 (wz (dl_As L + 3012)) (wz (T + node * 4)) (wz (dl_As L + 3008)) (wz (dl_As L + 5308))
                  (wz node) (wz (arr_get HP 1)) (wz (Z.shiftr (dl_As L + 3012) 3 + SHB)) (wz (T + node * 4)) (wz node) (wz SHB) y28 y29 y30 y31) F (wz L4_NODE) fc None m' (seg_rom bosegs)
    /\ munch (W4h lo x9 L) m m' /\ wmono bosegs m m' /\ mem_inv bosegs m' /\ stk bosegs m' lo (bv_unsigned x9)
    /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP2 573) /\ u8arr bosegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz (HL - 1)); C4 (wz HM)]
    /\ pqdownheap (bt_upd s t FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP BC OL SL MC) t 1 = bt_upd s t FC DL HP2 (HL - 1) HM DP BC OL SL MC
    /\ arr_len HP2 = 573 /\ (forall i, 1 <= i <= HL - 1 -> 0 <= arr_get HP2 i < N).

Section L4A.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma l4A_remove : forall (s : deflate_state) (t : tree_id) (T N HL HM node lo E : Z) (FC DL HP DP BC : arr) (OL SL MC : Z)
    (x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bosegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  rw_cells bosegs m (bv_unsigned x9 + 256) (bt4_slots L T E) ->
  mem_inv bosegs m -> (forall m', munch (W4h lo x9 L) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  stk bosegs m lo (bv_unsigned x9) -> lo + Z_PQ_STACK <= bv_unsigned x9 -> dl_As L + 5968 <= lo -> SEGTOP_A <= lo -> bv_unsigned x9 + 480 <= 2^47 ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  2 <= HL < 573 ->
  evt bosegs (l4A_remove_post L s t T N HL HM node lo FC DL HP DP BC OL SL MC x6 x7 x8 x9 x16 x17 x28 x29 x30 x31 gp tp F fc m)
      (MS (al4R L T HL node x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp) F (wz BT_L4) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR HPA DPA GC FR MI AM STK LO LOs LOt SPH AL4 RT1 RT2 RN LFC LHP PQ RFC RDP RHL.
  pose proof (munch_refl (W4h lo x9 L) m) as MU. pose proof (wmono_refl bosegs m) as WM.
  unfold Z_PQ_STACK in LO. unfold SEGTOP_A in LOt.
  pose proof (PQ HL ltac:(lia)) as Rv. pose proof (PQ 1 ltac:(lia)) as Rn1. pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  pose proof (u32arr_read bosegs m _ (av32 HP 573) 1 _ (wa (dl_As L + 3012)) HPA (av32_nth HP 573 1 ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDn.
  assert (SUB : sub_fp (WpqS lo x9 L) (W4h lo x9 L)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
  unfold bt4_slots in FR. unfold al4R, BT_L4.

  zstep. sl.
  zs2. reg_as (HL + -1) (HL - 1). gTi.
  zstep. zstep. zs2. sl.
  zstep. zs.
  gTi. zstep. shl_norm. zstep. gTi. zstep.
  ck3. sl.
  zstep.
  lazymatch goal with H : u32arr bosegs ?mm _ (av32 HP 573) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u32arr_read bosegs mm _ (av32 HP 573) HL _ (wa (dl_As L + 3008 + HL * 4)) H (av32_nth HP 573 HL ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDv end.
  zs2. sl.
  h32_store HPA HP 573 (dl_As L + 3008) 1 (arr_get HP HL) ltac:(reflexivity).

  zstep. zstep. zstep. try reg_as (T + 0) T.
  zstep.
  set (HP1 := arr_set HP 1 (arr_get HP HL)) in *.
  assert (PQ1 : forall i, 1 <= i <= HL - 1 -> 0 <= arr_get HP1 i < N).
  { intros i Hi. subst HP1. destruct (Z.eq_dec 1 i) as [<-|NE]; [rewrite arr_get_set_same by lia; exact Rv| rewrite arr_get_set_other by exact NE; apply PQ; lia]. }
  lazymatch goal with H : u8arr bosegs ?mm T _, MUc : munch _ m ?mm, WMc : wmono bosegs m ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDT : ct_readable (WpqS lo x9 L) mm T FC DL N) by (eapply ct_readable_rw; [exact H| lia| lia| cbn [disjoint_from]; lia]);
    assert (AM1 : forall m', munch (WpqS lo x9 L) mm m' -> wmono bosegs mm m' -> ART RT Σ m') by exact (AM_shift0 RT Σ _ _ _ _ SUB MUc WMc AM) end.
  call (pqdownheap_specA RT AF Σ L LAY INs s t T N (HL - 1) HM 1 lo FC DL HP1 DP BC OL SL MC).
  1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ exact RDT. } 1:{ eassumption. } 1:{ exact AM1. }
  1:{ eassumption. } 1:{ unfold Z_PQ_STACK; lia. } 1:{ exact LOs. } 1:{ unfold SEGTOP_A; exact LOt. } 1:{ lia. }
  1:{ exact AL4. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ subst HP1; rewrite arr_len_set; exact LHP. } 1:{ exact PQ1. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  match goal with E : pqdownheap _ _ _ = bt_upd _ _ _ _ ?hp _ _ _ _ _ _ _, HA : u32arr bosegs ?mm _ (av32 ?hp 573), HD : u8arr bosegs ?mm (dl_As L + 5308) _, HG : rw_cells bosegs ?mm (dl_As L + 5300) _,
                   HS : stk bosegs ?mm _ _, HL' : arr_len ?hp = 573, HQ : forall i, 1 <= i <= HL - 1 -> 0 <= arr_get ?hp i < N |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    apply evt_done; unfold l4A_remove_post, L4_NODE; exn_18;
    split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact HS|];
    split; [exact HA|]; split; [exact HD|]; split; [exact HG|]; split; [exact E|]; split; [exact HL'| exact HQ] end.
Qed.

Definition l4A_node_post (L : dlay) (T N HL HM node n : Z) (FC' DL' HP3 DP' : arr)
    (x1 x6 x7 x8 x9 x16 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x13 x14 x15 m',
    ms' = MS (mkR x1 x9 gp tp (wz 572) x6 x7 x8 x9 (wz (dl_As L)) (wz T) (wz 1) x13 x14 x15 x16 (wz T) (wz (dl_As L + 3012)) (wz (T + node * 4)) (wz (dl_As L + 3008)) (wz (dl_As L + 5308))
                  (wz node) (wz n) (wz (Z.shiftr (dl_As L + 3012) 3 + SHB)) (wz (T + node * 4)) (wz node) (wz SHB) x28 x29 x30 x31) F (wz L4_DOWN) fc None m' (seg_rom bosegs)
    /\ munch (W5m L T N) m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' T (u16s (avct FC' DL' N)) /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP3 573) /\ u8arr bosegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz (HM - 2))].

Lemma l4A_node : forall (T N HL HM node n m_ E : Z) (FC DL HP2 DP : arr)
    (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> u32arr bosegs m (dl_As L + 3008) (av32 HP2 573) -> u8arr bosegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  rw_cells bosegs m (bv_unsigned x9 + 256) (bt4_slots L T E) ->
  mem_inv bosegs m -> (forall m', munch (W5m L T N) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP2 = 573 -> arr_len DP = 573 ->
  (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  m_ = arr_get HP2 1 -> 0 <= n < N -> 0 <= m_ < N -> 0 <= node < N -> 1 <= HL < 573 -> 3 <= HM <= 573 -> 0 <= E < 2^32 ->
  evt bosegs (l4A_node_post L T N HL HM node n (arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)))
               (arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node)) (arr_set (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node)
               (arr_set DP node (wrap8 (dmax DP n m_ + 1))) x1 x6 x7 x8 x9 x16 x28 x29 x30 x31 gp tp F fc m)
      (MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_As L + 3012)) (wz (T + node * 4)) (wz (dl_As L + 3008)) (wz (dl_As L + 5308))
               (wz node) (wz n) (wz (Z.shiftr (dl_As L + 3012) 3 + SHB)) (wz (T + node * 4)) (wz node) (wz SHB) x28 x29 x30 x31) F (wz L4_NODE) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR HPA DPA GC FR MI AM SP9 SPH AL4 RT1 RT2 RN LFC LDL LHP LDP RFC RDP Em Rn Rm Rnode RHL RHM RE.
  pose proof (munch_refl (W5m L T N) m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP2 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  pose proof (u32arr_read bosegs m _ (av32 HP2 573) 1 _ (wa (dl_As L + 3012)) HPA (av32_nth HP2 573 1 ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDm. rewrite <- Em in RDm.
  unfold bt4_slots in FR. unfold L4_NODE.

  zstep. sl.
  zstep. zstep. zs2. zstep. zstep. sl.
  zs2. zs2. reg_as (HM + -1) (HM - 1). zstep. gTi.
  zstep. zstep. sl. zs.
  gTi. zstep. shl_norm. zstep. gTi. zstep. shl_norm. zstep.
  ck3. sl.
  h32_store HPA HP2 573 (dl_As L + 3008) (HM - 1) n ltac:(reflexivity).

  zstep. zstep. zstep. sl.
  zs2. zs2. reg_as (HM - 1 + -1) (HM - 2). gTi.
  zstep. zstep. sl. zs.
  gTi. zstep. shl_norm. zstep. gTi. zstep. shl_norm. zstep.
  ck3. sl.
  zstep. zstep. shl_norm. zstep. zstep.
  h32_store HPA (arr_set HP2 (HM - 1) n) 573 (dl_As L + 3008) (HM - 2) m_ ltac:(reflexivity).

  gTi. zstep. zstep. zstep. zstep. gTi. gTi. zstep. gTi.
  zstep. shl_norm. zstep. gTi. zstep. zstep. zstep. zstep. gTi.
  gTi. zstep. zstep. zstep. zstep. zstep. gTi.

  ck3. sl.
  match goal with H : u8arr bosegs ?mm T _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u16arr_read bosegs mm T (avct FC DL N) (2 * n) _ (wa (T + n * 4)) H (avct_nth_fc FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDfn;
    pose proof (u16arr_read bosegs mm T (avct FC DL N) (2 * m_) _ (wa (T + m_ * 4)) H (avct_nth_fc FC DL N m_ ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDfm end.
  pose proof (RFC n ltac:(lia)) as Rfn. pose proof (RFC m_ ltac:(lia)) as Rfm.
  ck3. zs. rewrite (zx16_small (arr_get FC m_)) by lia. sl.
  ck3. zs. sl.
  zstep.
  ct_store_fc ARR FC DL N T node (wrap16 (arr_get FC n + arr_get FC m_)) ltac:(first [apply le2_add_swrap16r | apply le2_add_swrap16]).

  gTi. zstep. gTi. zstep. ck3. sl.
  gTi. zstep. gTi. zstep.
  pose proof (RDP n ltac:(lia)) as Rdn. pose proof (RDP m_ ltac:(lia)) as Rdm.
  match goal with H : u8arr bosegs ?mm (dl_As L + 5308) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u8arr_read bosegs mm _ (av8 DP 573) n _ (wa (dl_As L + 5308 + n)) H (av8_nth DP 573 n ltac:(lia)) ltac:(lia) eq_refl) as RDdn;
    pose proof (u8arr_read bosegs mm _ (av8 DP 573) m_ _ (wa (dl_As L + 5308 + m_)) H (av8_nth DP 573 m_ ltac:(lia)) ltac:(lia) eq_refl) as RDdm end.
  ck3. zsb. rewrite (bv8_small (arr_get DP n)) by lia. sl. zsb. rewrite (bv8_small (arr_get DP m_)) by lia.
  zstep. br_cases K; [|zstep; try reg_as (arr_get DP m_ + 0) (arr_get DP m_)].
  1: replace (dmax DP n m_) with (arr_get DP n) by (unfold dmax; destruct (Z.leb_spec (arr_get DP m_) (arr_get DP n)); lia).
  2: replace (dmax DP n m_) with (arr_get DP m_) by (unfold dmax; destruct (Z.leb_spec (arr_get DP m_) (arr_get DP n)); lia).
  all: gTi; zstep; gTi; zstep; ck3; sl.
  all: zstep; zstep.
  all: match goal with |- context [wz (?d + 1)] => pb_store DPA DP 573 (dl_As L + 5308) node (wrap8 (d + 1)) ltac:(apply lo8_wz_wrap8; lia) end.

  all: ck3; sl.
  all: ct_store_dl ARR (arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_))) DL N T m_ (wrap16 node) ltac:(rewrite (wrap16_id node) by lia; reflexivity).
  all: zstep; ck3; sl.
  all: ct_store_dl ARR (arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_))) (arr_set DL m_ (wrap16 node)) N T n (wrap16 node) ltac:(rewrite (wrap16_id node) by lia; reflexivity).
  all: zstep; sl.
  all: h32_store HPA (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 573 (dl_As L + 3008) 1 node ltac:(reflexivity).
  all: zstep; zstep; zstep; try reg_as (T + 0) T.
  all: apply evt_done; unfold l4A_node_post, L4_DOWN; exn_4;
       split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [exact HPA|]; split; [exact DPA| exact GC].
Qed.
End L4A.
