(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA7.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA7.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 63ebaf6e844ab28f4dc470435f844ed6 *)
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
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreeModel ubsan_halts.Z.BuildTreeModel
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.RefBuildTree3 ubsan_halts.Z.RefBuildTree4 ubsan_halts.Z.GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA5.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).

Definition BT_L4 : Z := (symaddr (Symbols.Asan.s_build_tree + 0x6d4)%Z).
Definition L4_NODE : Z := (symaddr (Symbols.Asan.s_build_tree + 0x9b0)%Z).

Definition al4R (L : dlay) (T HL node : Z) (x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x30 x31 : word) (gp tp : word) :=
  mkR x1 sp gp tp x5 (wz (Z.shiftr (dl_As L + 3012) 3 + SHB)) (wz (dl_As L + 5308)) x8 x9 x10 (wz (dl_As L + 5300)) (wz 1) (wz (dl_As L + 3012)) x14 (wz HL) x16 x17
      (wz T) x19 x20 x21 x22 x23 x24 x25 (wz SHB) (wz (dl_As L + 3008)) (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) (wz node) x30 x31.

Lemma pqdownheap_heap : forall s t FC DL HP HL HM DP BC OL SL MC HP' k',
  pqdownheap_loop 32 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t (arr_get HP 1) 1 2 = (bt_upd s t FC DL HP' HL HM DP BC OL SL MC, k') ->
  ds_heap (pqdownheap (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t 1) = arr_set HP' k' (arr_get HP 1).
Proof.
  intros until k'. intros E. rewrite pqdownheap_flat. change (1 * 2) with 2. rewrite E. cbn [fst snd]. rewrite bt_heap_set, bt_heap. reflexivity.
Qed.

Notation W4 L := [(dl_As L + 3008, dl_As L + 5308)] (only parsing).

Definition l4A_remove_post (L : dlay) (T N HL HM node n : Z) (HP2 DP : arr)
    (sp x8 x9 x20 x24 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x10 x14 x15 x16 x17 x19 x21 x22 x23 x25 m',
    ms' = MS (mkR x1 sp gp tp (wz n) (wz (Z.shiftr (dl_As L + 3012) 3 + SHB)) (wz (dl_As L + 5308)) x8 x9 x10 (wz (dl_As L + 5300)) (wz 1) (wz (dl_As L + 3012)) x14 x15 x16 x17
                  (wz T) x19 x20 x21 x22 x23 x24 x25 (wz SHB) (wz (dl_As L + 3008)) (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) (wz node) x30 x31) F (wz L4_NODE) fc None m' (seg_rom asegs)
    /\ munch (W4 L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u32arr asegs m' (dl_As L + 3008) (av32 HP2 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz (HL - 1)); C4 (wz HM)]
    /\ arr_len HP2 = 573 /\ (forall i, 1 <= i <= HL - 1 -> 0 <= arr_get HP2 i < N).

Section L4A.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma l4A_remove : forall (s : deflate_state) (t : tree_id) (T N HL HM node : Z) (FC DL HP DP BC : arr) (OL SL MC : Z) (m0 : mem)
    (x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  ct_readable (W4 L) m0 T FC DL N -> mem_inv asegs m -> munch (W4 L) m0 m -> wmono asegs m0 m ->
  (forall m', munch (W4 L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  2 <= HL < 573 ->
  evt asegs (l4A_remove_post L T N HL HM node (arr_get HP 1)
               (ds_heap (pqdownheap (bt_upd s t FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP BC OL SL MC) t 1)) DP sp x8 x9 x20 x24 x30 x31 gp tp F fc m0)
      (MS (al4R L T HL node x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x30 x31 gp tp) F (wz BT_L4) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros HPA DPA GC RDT MI MU WM AM RT1 RT2 RN LHP PQ RFC RDP RHL.
  pose proof (PQ HL ltac:(lia)) as Rv. pose proof (PQ 1 ltac:(lia)) as Rn1. pose proof (dlayAG_ranges haG L _ _ _ LAY)
    as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  pose proof (u32arr_read asegs m _ (av32 HP 573) HL _ (wa (dl_As L + 3008 + HL * 4)) HPA (av32_nth HP 573 HL ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDv.
  pose proof (u32arr_read asegs m _ (av32 HP 573) 1 _ (wa (dl_As L + 3012)) HPA (av32_nth HP 573 1 ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDn.
  unfold al4R, BT_L4.
  zstep. sl. zstep. zs2. sl.
  zs2. zstep. shl_norm. zs. zstep. ck3. sl.
  match goal with H : u32arr asegs ?mm _ (av32 HP 573) |- _ =>
    pose proof (u32arr_read asegs mm _ (av32 HP 573) HL _ (wa (dl_As L + 3008 + HL * 4)) H (av32_nth HP 573 HL ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDv2 end.
  zs2.
  h32_store HPA HP 573 (dl_As L + 3008) 1 (arr_get HP HL) ltac:(reflexivity).
  zstep. zstep. br_cases K.
  -
    set (HP1 := arr_set HP 1 (arr_get HP HL)) in *.
    assert (E1 : arr_get HP1 1 = arr_get HP HL) by (subst HP1; apply arr_get_set_same; lia).
    assert (PQ1 : forall i, 1 <= i <= HL - 1 -> 0 <= arr_get HP1 i < N).
    { intros i Hi. subst HP1. destruct (Z.eq_dec 1 i) as [<-|NE]; [rewrite arr_get_set_same by lia; exact Rv| rewrite arr_get_set_other by exact NE; apply PQ; lia]. }
    zstep. zstep. shl_norm. zstep. zstep. zstep.
    reg_as (HL + -1) (HL - 1).
    assert (SUB : sub_fp (Wpq L) (W4 L)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (AM2 : forall m', munch (Wpq L) mc m' -> wmono asegs mc m' -> ART RT Σ m')
        by (intros m' MU' WM'; apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']]);
      callA (apq2_loop RT AF Σ L LAY INs 32 s t T N (HL - 1) HM (arr_get HP HL) FC DL DP BC OL SL MC
              (pqdownheap_loop 32 (bt_upd s t FC DL HP1 (HL - 1) HM DP BC OL SL MC) t (arr_get HP HL) 1 2) mc HP1 1 2 1 _)
    end.
    1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| exact SUB]. }
    1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM2. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. }
    1:{ subst HP1. rewrite arr_len_set. exact LHP. } 1:{ exact PQ1. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact Rv. }
    1:{ unfold fuel_ok. change (2 ^ Z.of_nat 32) with 4294967296. lia. } 1:{ reflexivity. }
    match goal with MUc : munch _ ?ma ?mb, WMc : wmono asegs ?ma ?mb |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      lazymatch ma with m0 => fail | _ =>
        pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM WMc) as WMF; clear MUc WMc AM2 end end.
    clear MU WM MI HPA.
    rename MUF into MU. rename WMF into WM.
    match goal with E : pqdownheap_loop _ _ _ _ _ _ = (bt_upd _ _ _ _ ?hp _ _ _ _ _ _ _, ?kk), H : u32arr asegs ?mm _ (av32 ?hp 573), HD : u8arr asegs ?mm _ (av8 DP 573),
                     HG : rw_cells asegs ?mm (dl_As L + 5300) _, HL' : arr_len ?hp = 573, HQ : forall i, 1 <= i <= HL - 1 -> 0 <= arr_get ?hp i < N |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (EH : ds_heap (pqdownheap (bt_upd s t FC DL HP1 (HL - 1) HM DP BC OL SL MC) t 1) = arr_set hp kk (arr_get HP HL))
        by (rewrite <- E1; apply pqdownheap_heap; rewrite E1; exact E);
      rename H into HPB; rename HD into DPB; rename HG into GCB; rename HL' into LHPB; rename HQ into PQB; pose proof (av32_zlength hp 573 ltac:(lia)) as L32b;
      set (HPb := hp) in *; set (kf := kk) in * end.
    unfold apqR2, PQ2_STORE.
    h32_store HPB HPb 573 (dl_As L + 3008) kf (arr_get HP HL) ltac:(reflexivity).
    apply evt_done. unfold l4A_remove_post, L4_NODE. rewrite EH. do 12 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [exact HPB|]. split; [exact DPB|]. split; [exact GCB|].
    split; [rewrite arr_len_set; exact LHPB|].
    intros i Hi. destruct (Z.eq_dec kf i) as [<-|NE]; [rewrite arr_get_set_same by lia; exact Rv| rewrite arr_get_set_other by exact NE; apply PQB; exact Hi].
  -
    set (HP1 := arr_set HP 1 (arr_get HP HL)) in *.
    assert (E1 : arr_get HP1 1 = arr_get HP HL) by (subst HP1; apply arr_get_set_same; lia).
    assert (EH : ds_heap (pqdownheap (bt_upd s t FC DL HP1 (HL - 1) HM DP BC OL SL MC) t 1) = arr_set HP1 1 (arr_get HP HL)).
    { rewrite <- E1. apply pqdownheap_heap. apply pq_out. rewrite bt_heap_len. lia. }
    zstep. zstep. shl_norm. zstep. ck3. zstep. if_true.
    h32_store HPA HP1 573 (dl_As L + 3008) 1 (arr_get HP HL) ltac:(reflexivity).
    reg_as (HL + -1) (HL - 1).
    apply evt_done. unfold l4A_remove_post, L4_NODE. rewrite EH. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact HPA|]. split; [exact DPA|]. split; [exact GC|].
    split; [subst HP1; rewrite !arr_len_set; exact LHP|].
    intros i Hi. replace i with 1 by lia. rewrite arr_get_set_same by (subst HP1; rewrite arr_len_set; lia). exact Rv.
Qed.

Definition L4_TEST : Z := (symaddr (Symbols.Asan.s_build_tree + 0xb0c)%Z).
Notation W5 L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5881)] (only parsing).

Lemma le2_add_swrap16 : forall a b, le2 (wz (bv_swrap 16 a + b)) = le2 (wz (wrap16 (b + a))).
Proof.
  intros a b. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem.
  rewrite Z.add_mod by lia. rewrite (swrap_mod 16 a 16) by (cbn; lia). rewrite <- Z.add_mod by lia. f_equal. lia.
Qed.

Definition l4A_node_post (L : dlay) (T N HL HM node : Z) (FC' DL' HP3 DP' : arr)
    (x1 sp x8 x9 x20 x23 x24 x25 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x16 x17 x19 x21 m',
    ms' = MS (mkR x1 sp gp tp (wz (Z.shiftr (dl_As L + 5308 + node) 3 + SHB)) (wz (Z.shiftr (dl_As L + 3012) 3 + SHB)) (wz (dl_As L + 5308)) x8 x9 x10 (wz (dl_As L + 5300)) (wz 1) (wz (dl_As L + 3012))
                  (wz (T + node * 4)) (wz (dl_As L + 5308 + node)) x16 x17 (wz T) x19 x20 x21 (wz (Z.shiftr (T + node * 4) 3 + SHB)) x23 x24 x25
                  (wz SHB) (wz (dl_As L + 3008)) (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) (wz node) x30 x31) F (wz L4_TEST) fc None m' (seg_rom asegs)
    /\ munch (W5 L T N) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC' DL' N)) /\ u32arr asegs m' (dl_As L + 3008) (av32 HP3 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz (HM - 2))].

Lemma l4A_node : forall (T N HL HM node n m_ : Z) (FC DL HP2 DP : arr) (m0 : mem)
    (x1 sp x8 x9 x10 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP2 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] -> mem_inv asegs m ->
  munch (W5 L T N) m0 m -> wmono asegs m0 m -> (forall m', munch (W5 L T N) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP2 = 573 -> arr_len DP = 573 ->
  (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  m_ = arr_get HP2 1 -> 0 <= n < N -> 0 <= m_ < N -> 0 <= node < N -> 1 <= HL < 573 -> 3 <= HM <= 573 ->
  evt asegs (l4A_node_post L T N HL HM node (arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)))
               (arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node)) (arr_set (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node)
               (arr_set DP node (wrap8 (dmax DP n m_ + 1))) x1 sp x8 x9 x20 x23 (wz (dl_As L + 5304)) x25 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31 gp tp F fc m0)
      (MS (mkR x1 sp gp tp (wz n) (wz (Z.shiftr (dl_As L + 3012) 3 + SHB)) (wz (dl_As L + 5308)) x8 x9 x10 (wz (dl_As L + 5300)) (wz 1) (wz (dl_As L + 3012)) x14 x15 x16 x17
               (wz T) x19 x20 x21 x22 x23 (wz (dl_As L + 5304)) x25 (wz SHB) (wz (dl_As L + 3008)) (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) (wz node) (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31) F (wz L4_NODE) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR HPA DPA GC MI MU WM AM RT1 RT2 RN LFC LDL LHP LDP RFC RDP Em Rn Rm Rnode RHL RHM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP2 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  pose proof (u32arr_read asegs m _ (av32 HP2 573) 1 _ (wa (dl_As L + 3012)) HPA (av32_nth HP2 573 1 ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDm. rewrite <- Em in RDm.
  unfold L4_NODE.
  zstep. sl. zstep. zs2. sl.
  zs2. zstep. zstep. shl_norm. zs. zstep. zstep. ck3. sl.
  h32_store HPA HP2 573 (dl_As L + 3008) (HM - 1) n ltac:(reflexivity).
  zs2. zstep. zstep. shl_norm. zs. zstep. zstep. ck3. sl.
  h32_store HPA (arr_set HP2 (HM - 1) n) 573 (dl_As L + 3008) (HM - 2) m_ ltac:(reflexivity).
  match goal with H : u8arr asegs ?mm T _ |- _ =>
    pose proof (u16arr_read asegs mm T (avct FC DL N) (2 * n) _ (wa (T + n * 4)) H (avct_nth_fc FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDfn;
    pose proof (u16arr_read asegs mm T (avct FC DL N) (2 * m_) _ (wa (T + m_ * 4)) H (avct_nth_fc FC DL N m_ ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDfm end.
  pose proof (RFC n ltac:(lia)) as Rfn. pose proof (RFC m_ ltac:(lia)) as Rfm.
  zstep. shl_norm. zstep. ck3. sl.
  zstep. shl_norm. zstep. ck3. zs. rewrite (zx16_small (arr_get FC n)) by lia. sl.
  zstep. shl_norm. zstep. zstep. zstep. zstep. zs. sl.
  zstep. zstep.
  ct_store_fc ARR FC DL N T node (wrap16 (arr_get FC n + arr_get FC m_)) ltac:(apply le2_add_swrap16).
  ck3. sl. zstep. ck3.
  pose proof (RDP n ltac:(lia)) as Rdn. pose proof (RDP m_ ltac:(lia)) as Rdm.
  match goal with H : u8arr asegs ?mm (dl_As L + 5308) _ |- _ =>
    pose proof (u8arr_read asegs mm _ (av8 DP 573) n _ (wa (dl_As L + 5308 + n)) H (av8_nth DP 573 n ltac:(lia)) ltac:(lia) eq_refl) as RDdn;
    pose proof (u8arr_read asegs mm _ (av8 DP 573) m_ _ (wa (dl_As L + 5308 + m_)) H (av8_nth DP 573 m_ ltac:(lia)) ltac:(lia) eq_refl) as RDdm end.
  zsb. rewrite (bv8_small (arr_get DP n)) by lia. sl. zsb. rewrite (bv8_small (arr_get DP m_)) by lia.
  zstep. br_cases K; [|zstep].
  1: replace (dmax DP n m_) with (arr_get DP n) by (unfold dmax; destruct (Z.leb_spec (arr_get DP m_) (arr_get DP n)); lia).
  2: replace (dmax DP n m_) with (arr_get DP m_) by (unfold dmax; destruct (Z.leb_spec (arr_get DP m_) (arr_get DP n)); lia).
  all: zstep; zstep; zstep; zstep; sl; zstep; zstep.
  all: match goal with |- context [wz (?d + 1)] => pb_store DPA DP 573 (dl_As L + 5308) node (wrap8 (d + 1)) ltac:(apply lo8_wz_wrap8; lia) end.
  all: ck3; sl.
  all: ct_store_dl ARR (arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_))) DL N T m_ (wrap16 node) ltac:(rewrite (wrap16_id node) by lia; reflexivity).
  all: zstep; ck3; sl.
  all: ct_store_dl ARR (arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_))) (arr_set DL m_ (wrap16 node)) N T n (wrap16 node) ltac:(rewrite (wrap16_id node) by lia; reflexivity).
  all: zstep; sl.
  all: h32_store HPA (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 573 (dl_As L + 3008) 1 node ltac:(reflexivity).
  all: zstep; sl.
  all: apply evt_done; unfold l4A_node_post; do 6 eexists;
       split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [exact HPA|]; split; [exact DPA| reg_as (HM + -1 + -1) (HM - 2); exact GC].
Qed.
End L4A.
