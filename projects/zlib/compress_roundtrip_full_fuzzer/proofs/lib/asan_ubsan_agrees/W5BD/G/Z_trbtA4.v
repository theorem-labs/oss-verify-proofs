(* W5BD clone (                         ,                       ): W5BR/G/Z_trbtA4.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA4.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA4.v from live:BOBB/Z_trbtA4.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 99bc573e1b1879470a2f5719991d2007 *)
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

Definition BT_L3 : Z := 0x9a858.
Definition BT_L3X : Z := 0x9a878.
Definition BT_RET3 : Z := 0x9a86c.

Definition al3R (L : dlay) (T n : Z) (x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 : word) (gp tp : word) :=
  mkR (wz T) x9 gp tp x5 x6 x7 x8 x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 (wz 1) x20 x21 (wz (dl_As L)) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31.

Lemma loop3_S : forall f X t n, 1 <= n -> build_tree_loop3 (S f) X t n = build_tree_loop3 f (pqdownheap X t n) t (n - 1).
Proof. intros. cbn [build_tree_loop3]. rewrite (proj2 (Z.leb_le 1 n)) by lia. reflexivity. Qed.

Definition l3A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM n1 lo : Z) (FC DL DP BC : arr) (OL SL MC : Z) (f : nat) (R : deflate_state)
    (x8 x9 x20 x21 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 HP' pcx m',
    ms' = MS (al3R L T n1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 (wz (n1 + 1)) x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 gp tp) F (wz pcx) fc None m' (seg_rom bosegs)
    /\ munch (WpqS lo x9 L) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m' /\ stk bosegs m' lo (bv_unsigned x9)
    /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr bosegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)]
    /\ R = build_tree_loop3 f (bt_upd s t FC DL HP' HL HM DP BC OL SL MC) t n1
    /\ arr_len HP' = 573 /\ (forall i, 1 <= i <= HL -> 0 <= arr_get HP' i < N)
    /\ ((pcx = BT_L3 /\ 1 <= n1) \/ (pcx = BT_L3X /\ n1 = 0)).

Section BT3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma al3_trip : forall (s : deflate_state) (t : tree_id) (T N HL HM n lo : Z) (FC DL HP DP BC : arr) (OL SL MC : Z) (f : nat) (R : deflate_state) (j296 : list byte) (m0 : mem)
    (x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bosegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  ct_readable (WpqS lo x9 L) m0 T FC DL N -> mem_inv bosegs m -> munch (WpqS lo x9 L) m0 m -> wmono bosegs m0 m ->
  (forall m', munch (WpqS lo x9 L) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  stk bosegs m lo (bv_unsigned x9) -> rw_cells bosegs m0 (bv_unsigned x9 + 280) (bt2_slotsP L T j296) ->
  lo + Z_PQ_STACK <= bv_unsigned x9 -> dl_As L + 5968 <= lo -> SEGTOP_A <= lo -> bv_unsigned x9 + 480 <= 2^47 ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  1 <= n <= HL -> HL < 573 ->
  R = build_tree_loop3 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t n ->
  evt bosegs (l3A_post L s t T N HL HM (n - 1) lo FC DL DP BC OL SL MC f R x8 x9 x20 x21 x23 x24 x25 x26 gp tp F fc m0)
      (MS (al3R L T n x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 gp tp) F (wz BT_L3) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros HPA DPA GC RDT MI MU WM AM STK FRP LO LOs LOt SPH AL4 RT1 RT2 RN LHP PQ RFC RDP Rn RHL ER.
  rewrite loop3_S in ER by lia. unfold Z_PQ_STACK in LO.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (av32_zlength HP 573 ltac:(lia)) as L32. pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  unfold al3R, BT_L3.
  zstep. try reg_as (n + 0) n. zstep. try reg_as (dl_As L + 0) (dl_As L). zstep. try reg_as (T + 0) T. zstep. try reg_as (n + 0) n.
  zstep.
  call (pqdownheap_specA RT AF Σ L LAY INs s t T N HL HM n lo FC DL HP DP BC OL SL MC).
  1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| intros xx Hxx; exact Hxx]. } 1:{ exact MI. }
  1:{ exact (AM_shift0 RT Σ _ _ _ _ (fun xx Hxx => Hxx) MU WM AM). }
  1:{ exact STK. } 1:{ unfold Z_PQ_STACK; lia. } 1:{ exact LOs. } 1:{ exact LOt. } 1:{ lia. }
  1:{ exact AL4. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LHP. } 1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ exact Rn. } 1:{ exact RHL. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  match goal with E : pqdownheap _ _ _ = bt_upd _ _ _ _ ?hp _ _ _ _ _ _ _ |- _ => rewrite E in ER end.

  match goal with MUc : munch _ m0 ?mm, WMc : wmono bosegs m0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    apply (rw_cells_transport bosegs _ _ _ _ _ FRP) in MUc as FP; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add bt2_slotsP]; lia]; unfold bt2_slotsP in FP end.
  zstep. zs2. reg_as (n + -1) (n - 1). clear FP.
  zstep. br_cases K;
    replace (wz n) with (wz (n - 1 + 1)) by (f_equal; lia);
    match goal with HA : u32arr bosegs ?mm _ (av32 ?hp 573), HD : u8arr bosegs ?mm (dl_As L + 5308) _, HG : rw_cells bosegs ?mm (dl_As L + 5300) _,
                     HS : stk bosegs ?mm _ _, HL' : arr_len ?hp = 573, HQ : forall i, 1 <= i <= HL -> 0 <= arr_get ?hp i < N |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      apply evt_done; unfold l3A_post, al3R, BT_L3, BT_L3X; exn_17;
      split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [exact HS|];
      split; [exact HA|]; split; [exact HD|]; split; [exact HG|]; split; [exact ER|]; split; [exact HL'|]; split; [exact HQ|] end;
    [left; split; [reflexivity| lia] | right; split; [reflexivity| lia]].
Qed.

Definition bt_loop3A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM lo : Z) (FC DL DP BC : arr) (OL SL MC : Z) (R : deflate_state)
    (x8 x9 x20 x21 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 HP' m',
    ms' = MS (al3R L T 0 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 (wz 1) x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 gp tp) F (wz BT_L3X) fc None m' (seg_rom bosegs)
    /\ munch (WpqS lo x9 L) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m' /\ stk bosegs m' lo (bv_unsigned x9)
    /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr bosegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)]
    /\ R = bt_upd s t FC DL HP' HL HM DP BC OL SL MC
    /\ arr_len HP' = 573 /\ (forall i, 1 <= i <= HL -> 0 <= arr_get HP' i < N).

Lemma bt_loop3A : forall (f : nat) (s : deflate_state) (t : tree_id) (T N HL HM n lo : Z) (FC DL HP DP BC : arr) (OL SL MC : Z) (R : deflate_state) (j296 : list byte) (m0 : mem)
    (x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bosegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  ct_readable (WpqS lo x9 L) m0 T FC DL N -> mem_inv bosegs m -> munch (WpqS lo x9 L) m0 m -> wmono bosegs m0 m ->
  (forall m', munch (WpqS lo x9 L) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  stk bosegs m lo (bv_unsigned x9) -> rw_cells bosegs m0 (bv_unsigned x9 + 280) (bt2_slotsP L T j296) ->
  lo + Z_PQ_STACK <= bv_unsigned x9 -> dl_As L + 5968 <= lo -> SEGTOP_A <= lo -> bv_unsigned x9 + 480 <= 2^47 ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  Z.of_nat (S f) = n -> n <= HL -> HL < 573 ->
  R = build_tree_loop3 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t n ->
  evt bosegs (bt_loop3A_post L s t T N HL HM lo FC DL DP BC OL SL MC R x8 x9 x20 x21 x23 x24 x25 x26 gp tp F fc m0)
      (MS (al3R L T n x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 gp tp) F (wz BT_L3) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  induction f as [|f IH]; intros until m; intros HPA DPA GC RDT MI MU WM AM STK FRP LO LOs LOt SPH AL4 RT1 RT2 RN LHP PQ RFC RDP Ef Rn RHL ER.
  - callA (al3_trip s t T N HL HM n lo FC DL HP DP BC OL SL MC 0%nat R j296 m0).
    1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact RDT. }
    1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact STK. } 1:{ exact FRP. } 1:{ exact LO. } 1:{ exact LOs. } 1:{ exact LOt. } 1:{ exact SPH. }
    1:{ exact AL4. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LHP. }
    1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ exact RHL. } 1:{ exact ER. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [exfalso; lia|].
    match goal with E : R = build_tree_loop3 0 _ _ _ |- _ => cbn [build_tree_loop3] in E; rename E into ER' end.
    replace (n - 1) with 0 by lia. unfold al3R. replace (0 + 1) with 1 by lia.
    apply evt_done. unfold bt_loop3A_post, al3R. exn_16.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [exact ER'|]. split; assumption.
  - callA (al3_trip s t T N HL HM n lo FC DL HP DP BC OL SL MC (S f) R j296 m0).
    1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact RDT. }
    1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact STK. } 1:{ exact FRP. } 1:{ exact LO. } 1:{ exact LOs. } 1:{ exact LOt. } 1:{ exact SPH. }
    1:{ exact AL4. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LHP. }
    1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ exact RHL. } 1:{ exact ER. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [|exfalso; lia].
    clear MU WM MI HPA STK.
    unfold al3R.
    match goal with E : R = build_tree_loop3 (S f) _ _ _, HA : u32arr bosegs ?mm _ (av32 ?hp 573), HD : u8arr bosegs ?mm (dl_As L + 5308) _, HG : rw_cells bosegs ?mm (dl_As L + 5300) _,
                     HS : stk bosegs ?mm _ _, MUr : munch _ m0 ?mm, WMr : wmono bosegs m0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (IH s t T N HL HM (n - 1) lo FC DL hp DP BC OL SL MC R j296 m0);
        [exact HA| exact HD| exact HG| exact RDT| eassumption| exact MUr| exact WMr| exact AM| exact HS| exact FRP| exact LO| exact LOs| exact LOt| exact SPH
        | exact AL4| exact RT1| exact RT2| exact RN| assumption| assumption| exact RFC| exact RDP| lia| lia| exact RHL| exact E] end.
Qed.
End BT3.
