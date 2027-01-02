(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA9.v md5                                  *)
(* w5a-carry (            ): A/Z_trbtA9.v, source md5                                  *)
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
  Core.P.Z_drep ubsan_halts.P.Z_tr_bt9.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA8.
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
Notation W5 L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5881)] (only parsing).

Ltac name_term X EX t :=
  let H := fresh in
  assert (H : exists X0, X0 = t) by (eexists; reflexivity);
  destruct H as [X EX]; rewrite <- ?EX in *.

Definition l4A_iter_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM node : Z) (BC : arr) (OL SL MC : Z) (f : nat) (R : deflate_state)
    (sp x8 x9 x20 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x10 x14 x16 x17 x19 x21 x22 x23 x25 x31 FC' DL' HP' DP' pcx m',
    ms' = MS (al4R L T (HL - 1) (node + 1) x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 (wz (dl_As L + 5304)) x25 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31 gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (W5 L T N) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC' DL' N)) /\ u32arr asegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz (HL - 1)); C4 (wz (HM - 2))]
    /\ arr_len FC' = N /\ arr_len DL' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573
    /\ (forall i, 1 <= i <= HL - 1 -> 0 <= arr_get HP' i < N) /\ (forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP' i < 256)
    /\ ((pcx = BT_L4 /\ 2 <= HL - 1 /\ R = build_tree_loop4 f (bt_upd s t FC' DL' HP' (HL - 1) (HM - 2) DP' BC OL SL MC) t (node + 1))
        \/ (pcx = ZA_BT_PARTB /\ HL - 1 < 2 /\ R = bt_upd s t FC' DL' HP' (HL - 1) (HM - 2) DP' BC OL SL MC)).

Section L4I.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma AM_shift : forall (W W' : list ivl) (M0 m : mem), sub_fp W' W -> munch W M0 m -> wmono asegs M0 m ->
  (forall m', munch W M0 m' -> wmono asegs M0 m' -> ART RT Σ m') -> forall m', munch W' m m' -> wmono asegs m m' -> ART RT Σ m'.
Proof.
  intros W W' M0 m SUB MU WM AM m' MU' WM'. apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']].
Qed.

Lemma l4A_iter : forall (s : deflate_state) (t : tree_id) (T N HL HM node : Z) (FC DL HP DP BC : arr) (OL SL MC : Z) (f : nat) (R : deflate_state) (M0 : mem)
    (x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 x25 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] -> mem_inv asegs m ->
  munch (W5 L T N) M0 m -> wmono asegs M0 m -> (forall m', munch (W5 L T N) M0 m' -> wmono asegs M0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len DP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  2 <= HL < 573 -> 0 <= node < N -> 3 <= HM <= 573 -> node + 1 < 2^31 ->
  R = build_tree_loop4 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t node ->
  evt asegs (l4A_iter_post L s t T N HL HM node BC OL SL MC f R sp x8 x9 x20 gp tp F fc M0)
      (MS (al4R L T HL node x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 (wz (dl_As L + 5304)) x25 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31 gp tp) F (wz BT_L4) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR HPA DPA GC MI MU WM AM RT1 RT2 RN LFC LDL LHP LDP PQ RFC RDP RHL Rnode RHM Rn1 ER.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (SUB45 : sub_fp (W4 L) (W5 L T N)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
  assert (SUB55 : sub_fp (W5 L T N) (W5 L T N)) by (intros xx Hxx; exact Hxx).
  assert (RDT : ct_readable (W4 L) m T FC DL N) by (eapply ct_readable_rw; [exact ARR| lia| lia| cbn [disjoint_from]; lia]).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT.
  pose proof (AM_shift _ _ _ _ SUB45 MU WM AM) as AM4.
  call (l4A_remove RT AF Σ L LAY INs s t T N HL HM node FC DL HP DP BC OL SL MC m x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 (wz (dl_As L + 5304)) x25 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31 gp tp).
  1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact RDT. } 1:{ exact MI. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM4. }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LHP. } 1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ exact RHL. }
  clear RDT AM4.
  match goal with H : u32arr asegs _ _ (av32 ?hp2 573) |- _ => name_term HP2 EHP2 hp2 end.
  pose proof (PQ 1 ltac:(lia)) as Rn.
  match goal with HQ : forall i, 1 <= i <= HL - 1 -> 0 <= arr_get HP2 i < N |- _ => pose proof (HQ 1 ltac:(lia)) as Rm; rename HQ into PQ2 end.
  match goal with H : u32arr asegs ?mm _ (av32 HP2 573), HD : u8arr asegs ?mm (dl_As L + 5308) _, HG : rw_cells asegs ?mm (dl_As L + 5300) _,
                   HLn : arr_len HP2 = 573, MUr : munch _ M0 ?mm, WMr : wmono asegs M0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    rename HLn into LHP2;
    pose proof (AM_shift _ _ _ _ SUB55 MUr WMr AM) as AM5;
    call (l4A_node RT AF Σ L LAY INs T N (HL - 1) HM node (arr_get HP 1) (arr_get HP2 1) FC DL HP2 DP mm);
    [exact ARR| exact H| exact HD| exact HG| eassumption| apply munch_refl| apply wmono_refl| exact AM5| exact RT1| exact RT2| exact RN| exact LFC| exact LDL| exact LHP2| exact LDP| exact RFC| exact RDP
    | reflexivity| exact Rn| exact Rm| exact Rnode| lia| exact RHM|]; clear AM5 end.
  match goal with H : u8arr asegs _ T (u16s (avct ?fc' ?dl' N)) |- _ => name_term FC' EFC fc'; name_term DL' EDL dl'; rename H into ARR' end.
  match goal with H : u32arr asegs _ _ (av32 ?hp3 573) |- _ => name_term HP3 EHP3 hp3; rename H into HPA3 end.
  match goal with H : u8arr asegs _ (dl_As L + 5308) (av8 ?dp' 573) |- _ => name_term DP' EDP dp'; rename H into DPA' end.
  assert (LFC' : arr_len FC' = N) by (rewrite EFC, arr_len_set; exact LFC).
  assert (LDL' : arr_len DL' = N) by (rewrite EDL, !arr_len_set; exact LDL).
  assert (LHP3 : arr_len HP3 = 573) by (rewrite EHP3, !arr_len_set; exact LHP2).
  assert (LDP' : arr_len DP' = 573) by (rewrite EDP, arr_len_set; exact LDP).
  assert (RFC' : forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536).
  { intros i Hi. rewrite EFC. destruct (Z.eq_dec node i) as [<-|NE]; [rewrite arr_get_set_same by lia; apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RFC; exact Hi]. }
  assert (RDP' : forall i, 0 <= i < 573 -> 0 <= arr_get DP' i < 256).
  { intros i Hi. rewrite EDP. destruct (Z.eq_dec node i) as [<-|NE]; [rewrite arr_get_set_same by lia; apply wrap8_range| rewrite arr_get_set_other by exact NE; apply RDP; exact Hi]. }
  assert (E31 : arr_get HP3 1 = node) by (rewrite EHP3; apply arr_get_set_same; rewrite !arr_len_set; lia).
  assert (PQ3 : forall i, 1 <= i <= HL - 1 -> 0 <= arr_get HP3 i < N).
  { intros i Hi. rewrite EHP3. destruct (Z.eq_dec 1 i) as [<-|NE1]; [rewrite arr_get_set_same by (rewrite !arr_len_set; lia); exact Rnode|].
    rewrite arr_get_set_other by exact NE1. destruct (Z.eq_dec (HM - 2) i) as [<-|NE2]; [rewrite arr_get_set_same by (rewrite !arr_len_set; lia); exact Rm|].
    rewrite arr_get_set_other by exact NE2. destruct (Z.eq_dec (HM - 1) i) as [<-|NE3]; [rewrite arr_get_set_same by lia; exact Rn|].
    rewrite arr_get_set_other by exact NE3. apply PQ2. exact Hi. }
  pose proof (avct_zlength FC' DL' N ltac:(lia)) as LCT'.
  match goal with MUr : munch _ M0 ?mm, WMr : wmono asegs M0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDT' : ct_readable (W4 L) mm T FC' DL' N) by (eapply ct_readable_rw; [exact ARR'| lia| lia| cbn [disjoint_from]; lia]);
    pose proof (AM_shift _ _ _ _ SUB45 MUr WMr AM) as AM4;
    call (l4A_down RT AF Σ L LAY INs s t T N (HL - 1) (HM - 2) node FC' DL' HP3 DP' BC OL SL MC mm);
    [exact HPA3| exact DPA'| eassumption| exact RDT'| eassumption| apply munch_refl| apply wmono_refl| exact AM4| exact RT1| exact RT2| exact RN| exact LHP3
    | exact PQ3| exact RFC'| exact RDP'| lia| exact Rnode| exact E31| lia|]; clear AM4 RDT' end.
  match goal with H : u32arr asegs _ _ (av32 ?hpf 573) |- _ => name_term HPf EHPf hpf; rename H into HPAf end.
  pose proof (l4_model s t BC OL SL MC FC DL HP HL HM DP node f R HP2 (arr_get HP2 1) FC' DL' HP3 DP' HPf ER EHP2 eq_refl EFC EDL EHP3 EDP EHPf) as EM.
  apply evt_done. unfold l4A_iter_post. do 12 eexists. exists FC', DL', HPf, DP'. do 2 eexists.
  split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [exact ARR'|]. split; [exact HPAf|]. split; [eassumption|]. split; [eassumption|].
  split; [exact LFC'|]. split; [exact LDL'|]. split; [eassumption|]. split; [exact LDP'|]. split; [eassumption|]. split; [exact RFC'|]. split; [exact RDP'|].
  match goal with H : _ /\ _ \/ _ /\ _ |- _ => destruct H as [[-> K]|[-> K]] end.
  - left. split; [reflexivity|]. split; [exact K|]. rewrite (proj2 (Z.leb_le 2 (HL - 1)) K) in EM. exact EM.
  - right. split; [reflexivity|]. split; [exact K|]. rewrite (proj2 (Z.leb_gt 2 (HL - 1)) K) in EM. exact EM.
Qed.

Definition bt_loop4A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N : Z) (BC : arr) (OL SL MC : Z) (R : deflate_state)
    (sp x8 x9 x20 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x10 x14 x16 x17 x19 x21 x22 x23 x25 x31 FC' DL' HP' DP' HM' node' m',
    ms' = MS (al4R L T 1 node' x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 (wz (dl_As L + 5304)) x25 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31 gp tp) F (wz ZA_BT_PARTB) fc None m' (seg_rom asegs)
    /\ munch (W5 L T N) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC' DL' N)) /\ u32arr asegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz HM')]
    /\ arr_len FC' = N /\ arr_len DL' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573
    /\ 0 <= arr_get HP' 1 < N /\ (forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP' i < 256)
    /\ 1 <= HM' <= 571
    /\ R = bt_upd s t FC' DL' HP' 1 HM' DP' BC OL SL MC.

Lemma bt_loop4A : forall (f : nat) (s : deflate_state) (t : tree_id) (T N HL HM node : Z) (FC DL HP DP BC : arr) (OL SL MC : Z) (R : deflate_state) (M0 : mem)
    (x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 x25 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] -> mem_inv asegs m ->
  munch (W5 L T N) M0 m -> wmono asegs M0 m -> (forall m', munch (W5 L T N) M0 m' -> wmono asegs M0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len DP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  2 <= HL -> HL <= Z.of_nat f -> 0 <= node -> node + HL <= N -> 2 * HL <= HM + 1 -> HM <= 573 ->
  R = build_tree_loop4 f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t node ->
  evt asegs (bt_loop4A_post L s t T N BC OL SL MC R sp x8 x9 x20 gp tp F fc M0)
      (MS (al4R L T HL node x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 (wz (dl_As L + 5304)) x25 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31 gp tp) F (wz BT_L4) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  induction f as [|f IH]; intros until m; intros ARR HPA DPA GC MI MU WM AM RT1 RT2 RN LFC LDL LHP LDP PQ RFC RDP RHL Hf Rnode RC RK RHM ER.
  { exfalso. lia. }
  callA (l4A_iter s t T N HL HM node FC DL HP DP BC OL SL MC f R M0).
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. }
  1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP. } 1:{ exact LDP. } 1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact ER. }
  clear ARR HPA DPA GC MI MU WM.
  match goal with H : _ \/ _ |- _ => destruct H as [(-> & K & ER')|(-> & K & ER')] end.
  - match goal with HT : u8arr asegs ?mm T (u16s (avct ?fc' ?dl' N)), HA : u32arr asegs ?mm _ (av32 ?hp' 573), HD : u8arr asegs ?mm (dl_As L + 5308) (av8 ?dp' 573),
                     HG : rw_cells asegs ?mm _ _, MUr : munch _ M0 ?mm, WMr : wmono asegs M0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (IH s t T N (HL - 1) (HM - 2) (node + 1) fc' dl' hp' dp' BC OL SL MC R M0);
        [exact HT| exact HA| exact HD| exact HG| eassumption| exact MUr| exact WMr| exact AM| exact RT1| exact RT2| exact RN| assumption| assumption| assumption| assumption
        | assumption| assumption| assumption| exact K| lia| lia| lia| lia| lia| exact ER'] end.
  - replace (HL - 1) with 1 in * by lia.
    apply evt_done. unfold bt_loop4A_post. do 12 eexists.
    match goal with HT : u8arr asegs ?mm T (u16s (avct ?fc' ?dl' N)), HA : u32arr asegs ?mm _ (av32 ?hp' 573), HD : u8arr asegs ?mm (dl_As L + 5308) (av8 ?dp' 573),
                     HQ : forall i, 1 <= i <= 1 -> _ |- _ =>
      exists fc', dl', hp', dp', (HM - 2), (node + 1); eexists;
      split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [exact HT|]; split; [exact HA|]; split; [exact HD|]; split; [eassumption|];
      split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [apply HQ; lia|]; split; [assumption|]; split; [assumption|];
      split; [lia| exact ER'] end.
Qed.
End L4I.
