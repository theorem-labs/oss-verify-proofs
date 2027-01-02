(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (       ,           ,           s3: the build_tree bD_cells family): bD_cells takes 1.4's dsD tail
   (P/Z_drep.dsD_cells: bi_valid, then bi_used h3 + a zero pad, high_water at 5952, slid h4 + a zero pad; the state is
   5968 bytes), so its junk lists are five (h0 .. h4), as         cured ZA_tremit's eD_cells; every binder, exists and
   match over them takes the two new ones. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA15.v md5                                  *)
(* w5a-carry (            ): A/Z_trbtA15.v, source md5                                  *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.P.Z_tr_bt12.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreeModel ubsan_halts.Z.BuildTreeModel
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.SendModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_mid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_trbtA_pbk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA14.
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
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_bt segs m m' MU WM.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | tlia].
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Notation Wgl L := [(dl_As L + 5881, dl_As L + 5968)] (only parsing).

Definition gbA_iter_post (L : dlay) (s : deflate_state) (t : tree_id) (T N h ovf mc stp xp Fr : Z) (FC HP : arr) (HL HM : Z) (DP : arr) (f : nat) (R : deflate_state * Z)
    (sp x8 x9 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x7 x11 x12 x13 x28 x29 x30 h0 h1 h2 h3 h4 DL' BC' OL' SL' ovf' pcx m',
    ms' = MS (agbR L T (h + 1) ovf' (sd_extra_base t) mc (sd_max_length t) stp xp Fr sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (Wgb L T N) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC DL' N)) /\ u8arr asegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL' h0 h1 h2 h3 h4)
    /\ R = gen_bitlen_loop1 f (bt_upd s t FC DL' HP HL HM DP BC' OL' SL' mc) t mc (sd_extra_base t) (sd_max_length t) (h + 1) ovf'
    /\ gb1_ok t mc f (bt_upd s t FC DL' HP HL HM DP BC' OL' SL' mc) (h + 1) ovf'
    /\ arr_len DL' = N /\ arr_len BC' = 16 /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536) /\ (forall i, 0 <= i < N -> 0 <= arr_get DL' i < 65536) /\ 0 <= OL' < 2^64 /\ 0 <= SL' < 2^64 /\ ovf <= ovf' <= ovf + 1
    /\ ((pcx = GB_HEAD /\ h + 1 < 573) \/ (pcx = GB_EXIT /\ h + 1 = 573)).

Section GBI.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma gbA_iter : forall (s : deflate_state) (t : tree_id) (T N h ovf mc stp xp Fr OL SL : Z) (FC DL HP : arr) (HL HM : Z) (DP BC : arr) (h0 h1 h2 h3 h4 : list byte)
    (f : nat) (R : deflate_state * Z)
    (sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 2976) (u16s (av16 BC 16)) ->
  rw_cells asegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells asegs m (bv_unsigned x9 + 144) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] -> mem_inv asegs m ->
  (forall m', munch (Wgb L T N) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N = tsize t -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len BC = 16 ->
  xbits_viewA RT Σ t xp -> stree_viewnA RT Σ t stp ->
  0 <= h < 573 -> 0 <= ovf <= h -> -1 <= mc < sd_elems t -> 0 <= arr_get HP h < N ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 ->
  R = gen_bitlen_loop1 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL mc) t mc (sd_extra_base t) (sd_max_length t) h ovf ->
  gb1_ok t mc (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL mc) h ovf ->
  evt asegs (gbA_iter_post L s t T N h ovf mc stp xp Fr FC HP HL HM DP f R sp x8 x9 x31 gp tp F fc m)
      (MS (agbR L T h ovf (sd_extra_base t) mc (sd_max_length t) stp xp Fr sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp) F (wz GB_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR HPA BLC GD S144 MI AM RT1 RT2 EN LFC LDL LHP LBC XV SV Rh Ro Rmc Rn RBC RDL RFC ROL RSL SP9 SPH ER OK.
  pose proof (munch_refl (Wgb L T N) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  assert (RML : 7 <= sd_max_length t <= 15) by (destruct t; cbv; split; discriminate).
  assert (RBASE : 0 <= sd_extra_base t < 300) by (destruct t; cbv; split; congruence).
  assert (RE : 19 <= sd_elems t <= 286 /\ tsize t = 2 * sd_elems t + 1) by (destruct t; cbv; repeat split; congruence).
  set (n := arr_get HP h) in *. set (dlen := arr_get DL (arr_get DL n)).
  set (bits := if sd_max_length t <=? dlen then sd_max_length t else dlen + 1). set (ovf' := if sd_max_length t <=? dlen then ovf + 1 else ovf).
  destruct (Z_tr_bt12.gb1_ok_step s t FC DL HP HL HM DP BC OL SL mc f h ovf n dlen bits ovf' OK ltac:(lia) eq_refl eq_refl eq_refl eq_refl) as [RD OK'].
  pose proof (Z_tr_bt12.gb1_model s t FC DL HP HL HM DP BC OL SL mc f h ovf R n dlen bits ovf' ER ltac:(lia) eq_refl eq_refl eq_refl eq_refl) as ER'.
  clear ER OK. rewrite <- EN in RD.
  assert (Rdl : 0 <= dlen < 65536) by (apply RDL; exact RD).
  assert (Rb : 1 <= bits <= 15) by (subst bits; destruct (Z.leb_spec (sd_max_length t) dlen); lia).
  assert (Ro' : ovf <= ovf' <= ovf + 1) by (subst ovf'; destruct (sd_max_length t <=? dlen); lia).
  pose proof XV as XV'. destruct XV' as (X1 & X2 & X8 & X4 & ORx & XPART & XRD).
  assert (Rx0 : n <= mc -> 0 <= xbits t n < 16).
  { intros Hn. unfold xbits. destruct (Z.leb_spec (sd_extra_base t) n); [|lia]. destruct (XRD m n MI ltac:(lia)) as [_ X]. exact X. }
  assert (SUBh : sub_fp [(T, T + 4 * N)] (Wgb L T N)) by sub_fp_tac.
  assert (SUBc : sub_fp [(dl_As L + 2976, dl_As L + 3008)] (Wgb L T N)) by sub_fp_tac.
  assert (SUBl : sub_fp (Wgl L) (Wgb L T N)) by sub_fp_tac.
  assert (SUB0 : sub_fp [] (Wgb L T N)) by (intros xx Hxx; exact I).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP 573 ltac:(lia)) as L32. pose proof (av16_zlength BC 16 ltac:(lia)) as L16.
  unfold bD_cells in GD.
  callx (gbA_head RT AF Σ L LAY INs T N h ovf (sd_extra_base t) mc (sd_max_length t) stp xp Fr n dlen bits FC DL HP) drop ARR HPA.
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBh MU WM AM). }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ qlia. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP. }
  1:{ exact Rh. } 1:{ reflexivity. } 1:{ exact Rn. } 1:{ exact RD. } 1:{ reflexivity. } 1:{ exact Rdl. } 1:{ qlia. } 1:{ qlia. } 1:{ reflexivity. }
  pose proof (avct_zlength FC (arr_set DL n (wrap16 bits)) N ltac:(lia)) as LCT'.
  pose proof (av16_zlength (arr_set BC bits (wrap16 (arr_get BC bits + 1))) 16 ltac:(lia)) as L16'.
  unfold agbR. destruct (Z.ltb_spec mc n) as [K|K].
  - try rewrite (proj2 (Z.ltb_lt mc n) K) in ER', OK'. unfold GB_LATCH.
    callx (gbA_latch L T h ovf (sd_extra_base t) mc (sd_max_length t) stp xp Fr dlen) drop Rdl.
    1:{ eassumption. } 1:{ exact Rh. } 1:{ qlia. } 1:{ subst dlen; apply RDL; exact RD. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. }
    fold ovf'.
    apply evt_done. unfold gbA_iter_post, bD_cells. do 12 eexists. exists (arr_set DL n (wrap16 bits)), BC, OL, SL, ovf'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [exact BLC|]. split; [exact GD|].
    split; [exact ER'|]. split; [exact OK'|]. split; [rewrite arr_len_set; exact LDL|]. split; [exact LBC|]. split; [exact RBC|].
    split; [intros i Hi; destruct (Z.eq_dec n i) as [<-|NE]; [rewrite arr_get_set_same by lia; apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RDL; exact Hi]|].
    split; [exact ROL|]. split; [exact RSL|]. split; [exact Ro'|]. assumption.
  - try rewrite (proj2 (Z.ltb_ge mc n)) in ER', OK' by lia. unfold GB_LEAF.
    pose proof (Rx0 ltac:(lia)) as Rx.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callx (gbA_cnt RT AF Σ L LAY INs t T h ovf mc stp xp Fr n dlen bits BC) drop BLC end.
    1:{ exact BLC. } 1:{ eassumption. }
    1:{ match goal with MUx : munch _ m ?mm, WMx : wmono asegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUBc MUx WMx AM) end. }
    1:{ exact LBC. } 1:{ exact XV. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ exact Rb. } 1:{ qlia. } 1:{ qlia. } 1:{ exact RBC. }
    match goal with HT : u8arr asegs ?mm T _, HS : rw_cells asegs ?mm (bv_unsigned x9 + 144) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callx (gbA_len RT AF Σ L LAY INs s t T N h ovf (sd_extra_base t) mc (sd_max_length t) stp xp Fr n dlen bits (xbits t n) OL SL FC (arr_set DL n (wrap16 bits)) h0 h1 h2 h3 h4) drop GD end.
    1:{ eassumption. } 1:{ unfold bD_cells; exact GD. } 1:{ eassumption. } 1:{ eassumption. }
    1:{ match goal with MUx : munch _ m ?mm, WMx : wmono asegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUBl MUx WMx AM) end. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ qlia. } 1:{ exact LFC. } 1:{ rewrite arr_len_set; exact LDL. } 1:{ exact SV. } 1:{ exact Rn. } 1:{ qlia. } 1:{ apply RFC; exact Rn. }
    1:{ exact Rb. } 1:{ exact Rx. } 1:{ exact ROL. } 1:{ exact RSL. } 1:{ exact SP9. } 1:{ exact SPH. }
    match goal with HG : rw_cells asegs ?mm (dl_As L + 5881) (bD_cells _ _ _ _ _ _ _ _ _) |- _ => unfold bD_cells in HG end.
    callx (gbA_latch L T h ovf (sd_extra_base t) mc (sd_max_length t) stp xp Fr dlen) drop Rdl.
    1:{ eassumption. } 1:{ exact Rh. } 1:{ qlia. } 1:{ subst dlen; apply RDL; exact RD. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. }
    fold ovf'.
    apply evt_done. unfold gbA_iter_post, bD_cells. do 12 eexists. exists (arr_set DL n (wrap16 bits)), (arr_set BC bits (wrap16 (arr_get BC bits + 1))).
    exists (wrap64 (OL + arr_get FC n * (bits + xbits t n))), (if stree_has t then wrap64 (SL + arr_get FC n * (stree_Len t n + xbits t n)) else SL), ovf'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [exact ER'|]. split; [exact OK'|]. split; [rewrite arr_len_set; exact LDL|]. split; [rewrite arr_len_set; exact LBC|].
    split; [intros i Hi; destruct (Z.eq_dec bits i) as [<-|NE]; [rewrite arr_get_set_same by lia; apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RBC; exact Hi]|].
    split; [intros i Hi; destruct (Z.eq_dec n i) as [<-|NE]; [rewrite arr_get_set_same by lia; apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RDL; exact Hi]|].
    split; [apply wrap64_range|]. split; [destruct (stree_has t); [apply wrap64_range| exact RSL]|]. split; [exact Ro'|]. assumption.
Qed.

Definition gbA_loop_post (L : dlay) (s : deflate_state) (t : tree_id) (T N mc stp xp Fr : Z) (FC HP : arr) (HL HM : Z) (DP : arr) (R : deflate_state * Z)
    (sp x8 x9 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x7 x11 x12 x13 x28 x29 x30 h0 h1 h2 h3 h4 DL' BC' OL' SL' ovf' m',
    ms' = MS (agbR L T 573 ovf' (sd_extra_base t) mc (sd_max_length t) stp xp Fr sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp) F (wz GB_EXIT) fc None m' (seg_rom asegs)
    /\ munch (Wgb L T N) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC DL' N)) /\ u8arr asegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL' h0 h1 h2 h3 h4)
    /\ rw_cells asegs m' (bv_unsigned x9 + 144) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))]
    /\ R = (bt_upd s t FC DL' HP HL HM DP BC' OL' SL' mc, ovf')
    /\ arr_len DL' = N /\ arr_len BC' = 16 /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536) /\ (forall i, 0 <= i < N -> 0 <= arr_get DL' i < 65536) /\ 0 <= OL' < 2^64 /\ 0 <= SL' < 2^64 /\ 0 <= ovf' <= 573.

Lemma gbA_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (T N h ovf mc stp xp Fr OL SL : Z) (FC DL HP : arr) (HL HM : Z) (DP BC : arr) (h0 h1 h2 h3 h4 : list byte)
    (R : deflate_state * Z) (m0 : mem)
    (sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 2976) (u16s (av16 BC 16)) ->
  rw_cells asegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells asegs m (bv_unsigned x9 + 144) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] -> mem_inv asegs m ->
  munch (Wgb L T N) m0 m -> wmono asegs m0 m -> (forall m', munch (Wgb L T N) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N = tsize t -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len BC = 16 ->
  xbits_viewA RT Σ t xp -> stree_viewnA RT Σ t stp ->
  0 <= h < 573 -> 573 - h <= Z.of_nat f -> 0 <= ovf <= h -> -1 <= mc < sd_elems t -> (forall k, h <= k < 573 -> 0 <= arr_get HP k < N) ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 ->
  R = gen_bitlen_loop1 f (bt_upd s t FC DL HP HL HM DP BC OL SL mc) t mc (sd_extra_base t) (sd_max_length t) h ovf ->
  gb1_ok t mc f (bt_upd s t FC DL HP HL HM DP BC OL SL mc) h ovf ->
  evt asegs (gbA_loop_post L s t T N mc stp xp Fr FC HP HL HM DP R sp x8 x9 x31 gp tp F fc m0)
      (MS (agbR L T h ovf (sd_extra_base t) mc (sd_max_length t) stp xp Fr sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp) F (wz GB_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  induction f as [|f IH]; intros until m; intros ARR HPA BLC GD S144 MI MU WM AM RT1 RT2 EN LFC LDL LHP LBC XV SV Rh Hf Ro Rmc RHP RBC RDL RFC ROL RSL SP9 SPH ER OK.
  { exfalso. lia. }
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  assert (RE : 19 <= sd_elems t <= 286 /\ tsize t = 2 * sd_elems t + 1) by (destruct t; cbv; repeat split; congruence).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP 573 ltac:(lia)) as L32. pose proof (av16_zlength BC 16 ltac:(lia)) as L16.
  pose proof (bt_sub_fp_refl (Wgb L T N)) as SUBr.
  unfold bD_cells in GD.
  callx (gbA_iter s t T N h ovf mc stp xp Fr OL SL FC DL HP HL HM DP BC h0 h1 h2 h3 h4 f R) drop ARR BLC GD.
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact BLC. } 1:{ unfold bD_cells; exact GD. } 1:{ exact S144. } 1:{ exact MI. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUBr MU WM AM). }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact EN. } 1:{ exact LFC. } 1:{ exact LDL. }
  1:{ exact LHP. } 1:{ exact LBC. } 1:{ exact XV. } 1:{ exact SV. } 1:{ exact Rh. } 1:{ exact Ro. } 1:{ exact Rmc. } 1:{ apply RHP; lia. } 1:{ exact RBC. } 1:{ exact RDL. } 1:{ exact RFC. }
  1:{ exact ROL. } 1:{ exact RSL. } 1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact ER. } 1:{ exact OK. }
  match goal with H : _ \/ _ |- _ => destruct H as [[-> K]|[-> K]] end.
  - match goal with HT : u8arr asegs ?mm T (u16s (avct FC ?dl' N)), HB : u8arr asegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)),
                     HG : rw_cells asegs ?mm (dl_As L + 5881) (bD_cells L s ?ol' ?sl' ?g0 ?g1 ?g2 ?g3 ?g4), HS : rw_cells asegs ?mm (bv_unsigned x9 + 144) _,
                     ER' : R = gen_bitlen_loop1 f _ _ _ _ _ _ ?o', OK' : gb1_ok t mc f _ _ _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (IH s t T N (h + 1) o' mc stp xp Fr ol' sl' FC dl' HP HL HM DP bc' g0 g1 g2 g3 g4 R m0);
        [exact HT| exact HPA| exact HB| exact HG| exact HS| eassumption| exact MU| exact WM| exact AM| exact RT1| exact RT2| exact EN| exact LFC| assumption| exact LHP| assumption
        | exact XV| exact SV| lia| lia| lia| exact Rmc| intros k Hk; apply RHP; lia| assumption| assumption| exact RFC| assumption| assumption| exact SP9| exact SPH| exact ER'| exact OK'] end.
  - match goal with ER' : R = gen_bitlen_loop1 f _ _ _ _ _ _ _ |- _ => rewrite Z_tr_bt12.gb1_done in ER' by lia end.
    replace (h + 1) with 573 by lia.
    apply evt_done. unfold gbA_loop_post. do 12 eexists.
    match goal with HT : u8arr asegs ?mm T (u16s (avct FC ?dl' N)), HB : u8arr asegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)),
                     HG : rw_cells asegs ?mm (dl_As L + 5881) (bD_cells L s ?ol' ?sl' ?g0 ?g1 ?g2 ?g3 ?g4), HS : rw_cells asegs ?mm (bv_unsigned x9 + 144) _, ER' : R = (_, ?o') |- _ =>
      exists dl', bc', ol', sl', o'; eexists;
      split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact HT|]; split; [exact HB|]; split; [exact HG|]; split; [exact HS|];
      split; [exact ER'|]; split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [assumption|]; lia end.
Qed.
End GBI.
