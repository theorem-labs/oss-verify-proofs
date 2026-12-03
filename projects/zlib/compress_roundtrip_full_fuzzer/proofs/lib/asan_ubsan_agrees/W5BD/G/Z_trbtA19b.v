(* W5BD clone (                         ,                       ): W5BR/G/Z_trbtA19b.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Z_trbtA19b.v md5                                  *)
(* w5b-carry P4 (          ): W5B/BOBB/Z_trbtA19b.v from live:BOBB/Z_trbtA19b.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb dcd10c709344440d3eb9b4ef0644cf62 *)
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_bt16.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BuildTreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenBitlenModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenCodesModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA9.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA11.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_mid.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_trbtA_pbk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA16.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA17.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA18.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA19.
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
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_bt segs m m' MU WM.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | tlia].
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.
Import Z_tr_bt16 (ncl, ncl_length, ncl_zlength, gc2_model', gc2_out).

Ltac join2 H1 H2 :=
  let J := fresh "J" in
  lazymatch type of H1 with rw_cells _ ?m ?A ?l1 => lazymatch type of H2 with rw_cells _ _ ?B ?l2 =>
    assert (J : rw_cells bosegs m A (l1 ++ l2))
      by (apply (proj2 (rw_cells_app m A l1 l2)); split; [exact H1| replace (A + Z.of_nat (cells_size l1)) with B by (cbn [cells_size csize Nat.add]; lia); exact H2]);
    clear H1 H2; cbn [app] in J; rename J into H1 end end.
Ltac split_at H k H2 :=
  lazymatch type of H with rw_cells _ ?m ?A ?l =>
    let l1 := eval cbn [firstn skipn] in (firstn k l) in let l2 := eval cbn [firstn skipn] in (skipn k l) in
    let J := fresh "J" in
    pose proof (proj1 (rw_cells_app m A l1 l2) H) as [J H2]; clear H; rename J into H; cbn [cells_size csize Nat.add] in H2 end.

Definition gcsA_post (s : deflate_state) (t : tree_id) (L : dlay) (T N mc Fr stp : Z) (DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state) (js j352 : list byte)
    (x1 x8 x9 x18 x19 x20 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 FC' junk' m',
    ms' = MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) (wz T) (wz mc) (wz (Fr + 32)))
             F (wz GC_EXIT) fc None m' (seg_rom bosegs)
    /\ munch [(T, T + 4 * N); (Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' T (u16s (avct FC' DL N)) /\ rw_cells bosegs m' (Fr + 32) [CB 32 junk'] /\ rw_cells bosegs m' (Z.shiftr Fr 3 + SHB) (btF_sh1 js)
    /\ rw_cells bosegs m' (bv_unsigned x9) (btB_slots L T Fr stp mc j352)
    /\ R = bt_upd s t FC' DL HP HL HM DP BC OL SL MC /\ arr_len FC' = N /\ (forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536).

Notation WgcsA T N Fr := [(T%Z, (T + 4 * N)%Z); ((Z.shiftr Fr 3 + SHB + 4)%Z, (Z.shiftr Fr 3 + SHB + 8)%Z); ((Fr + 32)%Z, (Fr + 64)%Z)] (only parsing).

Section GCS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma gcsA_phase : forall (s : deflate_state) (t : tree_id) (T N mc Fr stp : Z) (FC DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state)
    (js junk j352 : list byte) (x10 x11 x28 x29 x30 x31 : word)
    (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> u8arr bosegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> rw_cells bosegs m (Fr + 32) [CB 32 junk] ->
  rw_cells bosegs m (Z.shiftr Fr 3 + SHB) (btF_sh0 js) ->
  rw_cells bosegs m (bv_unsigned x9) (btB_slots L T Fr stp mc j352) ->
  mem_inv bosegs m ->
  (forall m', munch (WgcsA T N Fr) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N ->
  arr_len BC = 16 -> (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> 0xc3928 <= Z.shiftr Fr 3 + SHB ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 -> T mod 4 = 0 ->
  -1 <= mc < N -> (forall i, 0 <= i <= mc -> 0 <= arr_get DL i <= 15) ->
  R = gen_codes (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t mc ->
  evt bosegs (gcsA_post s t L T N mc Fr stp DL HP HL HM DP BC OL SL MC R js j352 x1 x8 x9 x18 x19 x20 x22 x23 x24 x25 x26 gp tp F fc m)
      (MS (ancR L x10 x11 x28 x29 x30 x31 x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp) F (wz NC_ENTRY) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR BLC NCJ SHF FRS MI AM RT1 RT2 RN LFC LDL LBC RBC RFC F0 F64 FH SH0 SEPfs SEPsA SEPfA SP9 SPH SEPf9 SEPs9 AL4 Rmc RDL ER.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av16_zlength BC 16 ltac:(lia)) as L16.
  unfold gen_codes in ER. rewrite bt_bl_count in ER. change (gen_codes_loop1 16 BC (arr_make (MAX_BITS + 1) 0) 0 1) with (NC BC) in ER.
  pose proof (munch_refl (WgcsA T N Fr) m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (SUBn : sub_fp [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] (WgcsA T N Fr)) by sub_fp_tac.
  assert (SUBg : sub_fp (WgcA T N Fr) (WgcsA T N Fr)) by sub_fp_tac.
  pose proof (munch_refl [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m) as MUa.
  pose proof (conj ARR I) as ARRp. clear ARR.
  callx (ncA_phase RT AF Σ L LAY INs T Fr mc stp BC js junk j352 x10 x11 x28 x29 x30 x31) drop NCJ SHF.
  1:{ exact BLC. } 1:{ exact NCJ. } 1:{ exact SHF. } 1:{ exact FRS. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBn MU WM AM). }
  1:{ exact LBC. } 1:{ exact RBC. } 1:{ exact F0. } 1:{ exact F64. } 1:{ exact FH. } 1:{ exact SH0. } 1:{ exact SEPfs. } 1:{ exact SEPsA. } 1:{ exact SEPfA. }
  1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SEPf9. } 1:{ exact SEPs9. }
  destruct ARRp as [ARR _].
  lazymatch type of MUa with munch ?W ?ma ?mb =>
    apply (u8arr_transport bosegs W ma mb) in ARR; [| exact MUa| exact WM| cbn [disjoint_from]; clear - LCT SEPsA SEPfA RT1 RT2 RN Rs; lia] end.
  clear MUa.
  match goal with H : rw_cells bosegs ?mm (bv_unsigned x9) (btB_slots _ _ _ _ _ _) |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H into FRS1; unfold btB_slots, shl in FRS1; cbv zeta in FRS1 end.
  unfold ancR. zstep. br_cases K.
  -
    replace (mc + 1) with 0 in ER by lia. cbn [Z.to_nat] in ER. rewrite loop2_0 in ER.
    apply evt_done. unfold gcsA_post, GC_EXIT. exn_11. exists FC. exn_2.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [exact ARR|]. split; [apply ancl_cb32; eassumption|]. split; [eassumption|]. split; [unfold btB_slots, shl; cbv zeta; exact FRS1|]. split; [exact ER|]. split; [exact LFC| exact RFC].
  - zstep. ustep GB_TRAP. zstep. zstep. rewrite (zb_lxor_ones (Fr + 32)) by lia. zstep. zstep. zs2. zstep.
    destruct (NC_spec BC RBC) as [LNC _].
    split_at FRS1 32%nat FRq. split_at FRq 3%nat FRr.
    replace (bv_unsigned x9 + 256 + 24) with (bv_unsigned x9 + 280) in FRr by lia.
    lazymatch goal with H1 : rw_cells bosegs ?mm (Z.shiftr Fr 3 + SHB) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (conj H1 (conj FRS1 FRr)) as PK; clear H1 FRS1 FRr; pose proof (munch_refl (WgcA T N Fr) mm) as MUg; pose proof (wmono_refl bosegs mm) as WMg end.
    lazymatch goal with HN : u8arr bosegs ?mm (Fr + 32) (u16s (ncl ?w0 (NC BC))), HZ : zsh bosegs ?mm (Fr + 32) 4 |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      lazymatch type of FRq with rw_cells _ _ _ [_; C8 ?w264; _] =>
      callx (gcA_loop RT AF Σ L LAY INs (Z.to_nat (mc + 1)) s t T N 0 mc Fr w0 w264 FC DL (NC BC) HP HL HM DP BC OL SL MC R mm) drop HN HZ ARR end end.
    1:{ exact ARR. } 1:{ eassumption. } 1:{ eassumption. } 1:{ unfold gc_slots; exact FRq. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
    1:{ match goal with MUx : munch _ m ?mm, WMx : wmono bosegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUBg MUx WMx AM) end. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LNC. }
    1:{ exact F0. } 1:{ exact F64. } 1:{ exact FH. } 1:{ exact SEPfs. } 1:{ exact SEPsA. } 1:{ exact SEPfA. }
    1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SEPf9. } 1:{ exact AL4. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact RDL. } 1:{ intros k Hk. apply NC_range; [exact RBC| exact Hk]. } 1:{ exact RFC. }
    1:{ exact ER. }
    destruct PK as (SHF1 & FRS1 & FRr).
    lazymatch type of MUg with munch ?W ?ma ?mb =>
      apply (rw_cells_transport bosegs W ma mb) in SHF1; [| exact MUg| exact WMg| cbn [btF_sh1 disjoint_from cells_size csize Nat.add length]; clear - SEPsA SEPfs RT1 RT2 RN F0 Rs; lia];
      apply (rw_cells_transport bosegs W ma mb) in FRS1; [| exact MUg| exact WMg| cbn [disjoint_from cells_size csize Nat.add length]; clear - SP9 SEPf9 RT1 RT2 RN Rs; lia];
      apply (rw_cells_transport bosegs W ma mb) in FRr; [| exact MUg| exact WMg| cbn [disjoint_from cells_size csize Nat.add length]; clear - SP9 SEPf9 RT1 RT2 RN Rs; lia] end.
    clear MUg WMg.
    match goal with H : rw_cells bosegs _ (bv_unsigned x9 + 256) (gc_slots _ _) |- _ => rename H into FRq2; unfold gc_slots in FRq2 end.
    join2 FRS1 FRq2. join2 FRS1 FRr.
    unfold agcR. apply evt_done. unfold gcsA_post. exn_11.
    match goal with HT : u8arr bosegs ?mm T (u16s (avct ?fc' DL N)) |- _ => exists fc' end. exn_2.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [eassumption|]. split; [apply ancl_cb32; eassumption|]. split; [eassumption|]. split; [unfold btB_slots, shl; cbv zeta; exact FRS1|]. split; [assumption|]. split; assumption.
Qed.
End GCS.
