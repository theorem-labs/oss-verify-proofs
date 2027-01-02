(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (       ,           ,           s3: the build_tree bD_cells family): bD_cells takes 1.4's dsD tail
   (P/Z_drep.dsD_cells: bi_valid, then bi_used h3 + a zero pad, high_water at 5952, slid h4 + a zero pad; the state is
   5968 bytes), so its junk lists are five (h0 .. h4), as         cured ZA_tremit's eD_cells; every binder, exists and
   match over them takes the two new ones. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA14.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA14.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 569dd4801d6ccd4b783dd3563a2fc5bf *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_mid.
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
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).

Definition GB_HEAD : Z := (symaddr (Symbols.Asan.s_build_tree + 0x10a4)%Z).
Definition GB_LATCH : Z := (symaddr (Symbols.Asan.s_build_tree + 0x1084)%Z).
Definition GB_LEAF : Z := (symaddr (Symbols.Asan.s_build_tree + 0x110c)%Z).
Definition GB_XJ : Z := (symaddr (Symbols.Asan.s_build_tree + 0x115c)%Z).
Definition GB_EXIT : Z := (symaddr (Symbols.Asan.s_build_tree + 0x1264)%Z).

Definition xfull (t : tree_id) : Z := match t with TL => 14 | TD => 15 | TB => 9 end.

Section Oracles.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Definition xbits_viewA (t : tree_id) (xp : Z) : Prop :=
  0 < xp /\ xp + 120 < 2^32 /\ xp mod 8 = 0 /\ 4 * (sd_elems t - sd_extra_base t) <= 8 * xfull t + 4
  /\ shz_or RT Σ xp (8 * xfull t)
  /\ (forall (mm : mem) (E : Z) (a : word), ART RT Σ mm -> xp + 8 * xfull t <= E < xp + 4 * (sd_elems t - sd_extra_base t) -> a = wz (Z.shiftr E 3 + SHB) ->
        exists b : byte, ov_read_bytes asegs mm a 1 = Some [b] /\ (bv_unsigned b = 0 \/ 4 <= bv_unsigned b < 8))
  /\ (forall (mm : mem) n, mem_inv asegs mm -> sd_extra_base t <= n < sd_elems t ->
        ov_read_bytes asegs mm (wa (xp + (n - sd_extra_base t) * 4)) 4 = Some (le4 (wz (arr_get (sd_extra_bits t) (n - sd_extra_base t))))
        /\ 0 <= arr_get (sd_extra_bits t) (n - sd_extra_base t) < 16).

Definition stree_viewnA (t : tree_id) (stp : Z) : Prop :=
  (stp = 0 /\ stree_has t = false)
  \/ (0 < stp /\ stp + 1152 < 2^32 /\ stp mod 8 = 0 /\ stree_has t = true /\ shz_or RT Σ stp (4 * sd_elems t)
      /\ forall (mm : mem) n, mem_inv asegs mm -> 0 <= n < sd_elems t ->
           ov_read_bytes asegs mm (wa (stp + n * 4 + 2)) 2 = Some (le2 (wz (stree_Len t n))) /\ 0 <= stree_Len t n < 16).

Lemma xbits_viewA_of : forall t, xbits_viewA t (XP_A t).
Proof using AF.
  intros t. unfold xbits_viewA.
  assert (RG : 0 < XP_A t /\ XP_A t + 120 < 2^32 /\ XP_A t mod 8 = 0 /\ 4 * (sd_elems t - sd_extra_base t) <= 8 * xfull t + 4).
  { destruct t; cbn [XP_A xfull sd_elems sd_extra_base]; unfold Z_EXTRA_LBITS, Z_EXTRA_DBITS, Z_EXTRA_BLBITS, LITERALS, L_CODES, D_CODES, BL_CODES; repeat split; try reflexivity; lia. }
  destruct RG as (R1 & R2 & R3 & R4). split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [| split].
  - destruct t; cbn [XP_A xfull].
    + apply (shz_or_lits RT AF Σ Z_EXTRA_LBITS 116 (8 * 14) acc_lits_extra_lbits); first [reflexivity| unfold Z_EXTRA_LBITS; lia].
    + apply (shz_or_lits RT AF Σ Z_EXTRA_DBITS 120 (8 * 15) acc_lits_extra_dbits); first [reflexivity| unfold Z_EXTRA_DBITS; lia].
    + apply (shz_or_lits RT AF Σ Z_EXTRA_BLBITS 76 (8 * 9) acc_lits_extra_blbits); first [reflexivity| unfold Z_EXTRA_BLBITS; lia].
  - intros mm E a HA HE ->.
    assert (HIN : exists sz, In (XP_A t, sz) ACC_LITS /\ 8 * xfull t + 4 = sz /\ E < XP_A t + sz).
    { destruct t; cbn [XP_A xfull sd_elems sd_extra_base] in *; unfold LITERALS, L_CODES, D_CODES, BL_CODES in *.
      - exists 116. split; [exact acc_lits_extra_lbits| lia].
      - exfalso. lia.
      - exists 76. split; [exact acc_lits_extra_blbits| lia]. }
    destruct HIN as (sz & HIN & Esz & HE2). assert (RXF : 9 <= xfull t <= 15) by (destruct t; cbn; lia).
    pose proof (proj1 (List.Forall_forall _ _) (af_acc_lits RT AF Σ mm HA) _ HIN) as ACC. cbn [fst snd] in ACC.
    destruct (ACC (sz - 1) ltac:(lia)) as (b & HB & OK). clear ACC.
    assert (EG : shad (XP_A t + (sz - 1)) = shad E) by (unfold shad; clear - R3 Esz HE HE2; Z.div_mod_to_equations; lia).
    rewrite EG in HB.
    exists b. split.
    + apply (u8ro_read asegs mm (shad E) [b] 0 b); [exact HB| reflexivity| lia| unfold wa, shad; rewrite Z.shiftr_div_pow2 by lia; f_equal; change (2 ^ 3) with 8; lia].
    + destruct OK as [H0|(H1 & H2)]; [left; rewrite H0; reflexivity| right].
      replace ((XP_A t + (sz - 1)) mod 8) with 3 in H2 by (clear - R3 Esz; Z.div_mod_to_equations; lia).
      pose proof (bv_unsigned_in_range 8 b). lia.
  - destruct t; cbn [XP_A sd_extra_base sd_elems sd_extra_bits]; unfold LITERALS, L_CODES, D_CODES, BL_CODES; intros mm n MI Hn; split.
    + apply (u32ro_read mm Z_EXTRA_LBITS (av32 extra_lbits_a 29) (n - (256 + 1))); [apply rod_extra_lbits; exact MI| apply av32_nth; lia| lia| f_equal; lia].
    + pose proof (extra_lbits_facts (n - (256 + 1)) ltac:(lia)). lia.
    + apply (u32ro_read mm Z_EXTRA_DBITS (av32 extra_dbits_a 30) (n - 0)); [apply rod_extra_dbits; exact MI| apply av32_nth; lia| lia| f_equal; lia].
    + pose proof (extra_dbits_facts (n - 0) ltac:(lia)). lia.
    + apply (u32ro_read mm Z_EXTRA_BLBITS (av32 extra_blbits_a 19) (n - 0)); [apply rod_extra_blbits; exact MI| apply av32_nth; lia| lia| f_equal; lia].
    + apply extra_blbits_range. lia.
Qed.

Lemma stree_viewnA_of : forall t, stree_viewnA t (STP_A t).
Proof using AF.
  intros [| |]; unfold stree_viewnA; cbn [STP_A sd_elems stree_has stree_Len]; unfold L_CODES, D_CODES.
  - right. split; [unfold Z_STATIC_LTREE; lia|]. split; [unfold Z_STATIC_LTREE; lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply (shz_or_sub RT Σ Z_STATIC_LTREE 1152); [exact (shz_or_sltree RT AF Σ)| lia| unfold LITERALS, LENGTH_CODES; lia]|].
    intros mm n MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_LTREE (avct static_ltree_fc static_ltree_dl 288) (2 * n + 1)); [apply rod_static_ltree; exact MI| apply avct_nth_dl; unfold LITERALS, LENGTH_CODES in Hn; lia| lia| f_equal; lia].
    + apply static_ltree_dl_range. unfold LITERALS, LENGTH_CODES in Hn. lia.
  - right. split; [unfold Z_STATIC_DTREE; lia|]. split; [unfold Z_STATIC_DTREE; lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (shz_or_sdtree RT AF Σ)|].
    intros mm n MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_DTREE (avct static_dtree_fc static_dtree_dl 30) (2 * n + 1)); [apply rod_static_dtree; exact MI| apply avct_nth_dl; lia| lia| f_equal; lia].
    + apply static_dtree_dl_range. lia.
  - left. split; reflexivity.
Qed.
End Oracles.

Definition agbR (L : dlay) (T h ovf base mc ML stp xp Fr : Z) (sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp : word) :=
  mkR (wz xp) sp gp tp (wz (dl_As L + 3008 + 4 * h)) (wz 573) x7 x8 x9 (wz (dl_As L + 3008 + 4 * h)) x11 x12 x13 (wz 2976) (wz ovf) (wz 4294967295) (wz (h + 1))
      (wz T) (wz base) (wz (dl_As L + 5912)) (wz stp) (wz ML) (wz T) (wz (dl_As L + 2976)) (wz mc) (wz SHB) (wz Fr) x28 x29 x30 x31.

Notation Wgb L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 2976, dl_As L + 3008); (dl_As L + 5881, dl_As L + 5968)] (only parsing).

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok asegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write asegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

Section GB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition gbA_head_post (L : dlay) (T N h ovf base mc ML stp xp Fr n dlen bits : Z) (FC DL' HP : arr)
    (sp x8 x9 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists m',
    ms' = MS (agbR L T h ovf base mc ML stp xp Fr sp (wz (n * 4)) x8 x9 (wz (T + n * 4)) (wz (T + n * 4 + 2)) (wz dlen) (wz bits) (wz n) x30 x31 gp tp) F
             (wz (if mc <? n then GB_LATCH else GB_LEAF)) fc None m' (seg_rom asegs)
    /\ munch [(T, T + 4 * N)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC DL' N)) /\ u32arr asegs m' (dl_As L + 3008) (av32 HP 573).

Lemma gbA_head : forall (T N h ovf base mc ML stp xp Fr n dlen bits : Z) (FC DL HP : arr)
    (sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> mem_inv asegs m ->
  (forall m', munch [(T, T + 4 * N)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 ->
  0 <= h < 573 -> n = arr_get HP h -> 0 <= n < N -> 0 <= arr_get DL n < N -> dlen = arr_get DL (arr_get DL n) -> 0 <= dlen < 65536 -> 1 <= ML <= 15 ->
  -1 <= mc < 2^31 ->
  bits = (if ML <=? dlen then ML else dlen + 1) ->
  evt asegs (gbA_head_post L T N h ovf base mc ML stp xp Fr n dlen bits FC (arr_set DL n (wrap16 bits)) HP sp x8 x9 x30 x31 gp tp F fc m)
      (MS (agbR L T h ovf base mc ML stp xp Fr sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp) F (wz GB_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR HPA MI AM RT1 RT2 RN LFC LDL LHP Rh En Rn Rd Ed Rdl RML Rmc Eb.
  pose proof (munch_refl [(T, T + 4 * N)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP 573 ltac:(lia)) as L32.
  pose proof (u32arr_read asegs m _ (av32 HP 573) h _ (wa (dl_As L + 3008 + 4 * h)) HPA (av32_nth HP 573 h ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDn. rewrite <- En in RDn.
  pose proof (u16arr_read asegs m T (avct FC DL N) (2 * n + 1) _ (wa (T + n * 4 + 2)) ARR (avct_nth_dl FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDd.
  pose proof (u16arr_read asegs m T (avct FC DL N) (2 * arr_get DL n + 1) _ (wa (T + arr_get DL n * 4 + 2)) ARR (avct_nth_dl FC DL N (arr_get DL n) ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDl.
  rewrite <- Ed in RDl.
  unfold agbR, GB_HEAD.
  ck3. sl.
  zs2. zs2. shl_norm. zs2. zs2.
  ck3. sl.
  zs2. rewrite zx16_small by lia. zs2. shl_norm. zs2. zs2.
  ck3. sl.
  zs2. rewrite zx16_small by lia. zs2.
  zstep. br_cases K.
  -
    rewrite (proj2 (Z.leb_le ML dlen)) in Eb by lia. subst bits.
    ct_store_dl ARR FC DL N T n (wrap16 ML) ltac:(rewrite (wrap16_id ML) by lia; reflexivity).
    zstep. br_cases K2.
    + apply evt_done. unfold gbA_head_post, agbR, GB_LATCH, GB_LEAF. rewrite (proj2 (Z.ltb_lt mc n)) by lia.
      eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR| exact HPA].
    + apply evt_done. unfold gbA_head_post, agbR, GB_LATCH, GB_LEAF. rewrite (proj2 (Z.ltb_ge mc n)) by lia.
      eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR| exact HPA].
  - rewrite (proj2 (Z.leb_gt ML dlen)) in Eb by lia. subst bits.
    zs2.
    ct_store_dl ARR FC DL N T n (wrap16 (dlen + 1)) ltac:(rewrite (wrap16_id (dlen + 1)) by lia; reflexivity).
    zstep. br_cases K2.
    + apply evt_done. unfold gbA_head_post, agbR, GB_LATCH, GB_LEAF. rewrite (proj2 (Z.ltb_lt mc n)) by lia.
      eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR| exact HPA].
    + apply evt_done. unfold gbA_head_post, agbR, GB_LATCH, GB_LEAF. rewrite (proj2 (Z.ltb_ge mc n)) by lia.
      eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR| exact HPA].
Qed.

Lemma le2_add_swrap16' : forall a b, le2 (wz (bv_swrap 16 a + b)) = le2 (wz (wrap16 (a + b))).
Proof. intros a b. rewrite le2_add_swrap16. rewrite Z.add_comm. reflexivity. Qed.

Definition gbA_cnt_post (L : dlay) (T h ovf base mc ML stp xp Fr n dlen bits xb : Z) (BC' : arr)
    (sp x8 x9 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x29 x30 m',
    ms' = MS (agbR L T h ovf base mc ML stp xp Fr sp (wz (n * 4)) x8 x9 (wz (T + n * 4)) (wz xb) (wz dlen) (wz bits) x29 x30 x31 gp tp) F (wz GB_XJ) fc None m' (seg_rom asegs)
    /\ munch [(dl_As L + 2976, dl_As L + 3008)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' (dl_As L + 2976) (u16s (av16 BC' 16)).

Lemma gbA_cnt : forall (t : tree_id) (T h ovf mc stp xp Fr n dlen bits : Z) (BC : arr)
    (sp x8 x9 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> mem_inv asegs m ->
  (forall m', munch [(dl_As L + 2976, dl_As L + 3008)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  arr_len BC = 16 -> xbits_viewA RT Σ t xp -> 0 <= n -> n <= mc -> mc < sd_elems t -> 1 <= bits <= 15 -> 0 <= sd_extra_base t < 2^31 -> sd_elems t < 2^31 ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  evt asegs (gbA_cnt_post L T h ovf (sd_extra_base t) mc (sd_max_length t) stp xp Fr n dlen bits (xbits t n) (arr_set BC bits (wrap16 (arr_get BC bits + 1)))
               sp x8 x9 x31 gp tp F fc m)
      (MS (agbR L T h ovf (sd_extra_base t) mc (sd_max_length t) stp xp Fr sp (wz (n * 4)) x8 x9 (wz (T + n * 4)) (wz (T + n * 4 + 2)) (wz dlen) (wz bits) (wz n) x30 x31 gp tp)
          F (wz GB_LEAF) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros BLC MI AM LBC XV Rn0 Rn Rmc Rb Rbase RE RBC.
  pose proof (munch_refl [(dl_As L + 2976, dl_As L + 3008)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (av16_zlength BC 16 ltac:(lia)) as L16. pose proof (RBC bits ltac:(lia)) as Rcb.
  destruct XV as (X1 & X2 & X8 & X4 & ORx & XPART & XRD).
  pose proof (u16arr_read asegs m _ (av16 BC 16) bits _ (wa (dl_As L + 2976 + bits * 2)) BLC (av16_nth BC 16 bits ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDb.
  unfold agbR, GB_LEAF.
  zs2. shl_norm. zs2. ck3. sl.
  zs2. zs2.
  st16 BLC BC 16 (dl_As L + 2976) bits (wrap16 (arr_get BC bits + 1)) ltac:(apply le2_add_swrap16').
  zstep. br_cases K.
  -
    assert (EX : xbits t n = arr_get (sd_extra_bits t) (n - sd_extra_base t)) by (unfold xbits; rewrite (proj2 (Z.leb_le _ _) K); reflexivity).
    match goal with MI' : mem_inv asegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (XRD mm n MI' ltac:(lia)) as [RDx Rx] end.
    rewrite <- EX in RDx, Rx.
    zs2. zs2. shl_norm. zs2.
    destruct (Z_lt_le_dec ((n - sd_extra_base t) * 4 + 4) (8 * xfull t + 1)) as [FULL|PART].
    +
      ck3. sl. zs2.
      apply evt_done. unfold gbA_cnt_post, agbR, GB_XJ. do 3 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact BLC].
    +
      assert (E8 : (n - sd_extra_base t) * 4 = 8 * xfull t) by lia.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        destruct (XPART mm (xp + (n - sd_extra_base t) * 4) _ (AM mm MU WM) ltac:(lia) eq_refl) as (b & HR & OK) end.
      pose proof (bv_unsigned_in_range 8 b) as Rb8. unfold bv_modulus in Rb8.
      zstep. zstep. zstep. rewrite (sxb_small b) by lia.
      zstep. destruct OK as [H0|H47].
      * rewrite H0. if_false. zs2.
        apply evt_done. unfold gbA_cnt_post, agbR, GB_XJ. do 3 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact BLC].
      * replace (negb (bv_eqb (wz (bv_unsigned b)) (wz 0))) with true by (symmetry; apply Bool.negb_true_iff; unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
        cbv iota.
        zstep. rewrite land7 by lia. replace ((xp + (n - sd_extra_base t) * 4) mod 8) with 0 by (rewrite E8; clear - X8; Z.div_mod_to_equations; lia).
        zstep. zstep. ifT_s. zs2.
        apply evt_done. unfold gbA_cnt_post, agbR, GB_XJ. do 3 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact BLC].
  -
    assert (EX : xbits t n = 0) by (unfold xbits; rewrite (proj2 (Z.leb_gt _ _)) by lia; reflexivity). rewrite EX.
    zstep. zstep.
    apply evt_done. unfold gbA_cnt_post, agbR, GB_XJ. do 3 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact BLC].
Qed.

Lemma wz_wrap64 : forall x, wz (wrap64 x) = wz x.
Proof. intros. apply Z_to_bv_eqm. rewrite wrap64_mod, Z.mod_mod by lia. reflexivity. Qed.

Notation Wgl L := [(dl_As L + 5881, dl_As L + 5968)] (only parsing).

Definition gbA_len_post (L : dlay) (s : deflate_state) (T h ovf base mc ML stp xp Fr dlen : Z) (OL' SL' : Z)
    (sp x8 x9 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x7 x11 x12 x28 x29 h0 h1 h2 h3 h4 m',
    ms' = MS (agbR L T h ovf base mc ML stp xp Fr sp x7 x8 x9 x11 x12 (wz dlen) x28 x29 x30 x31 gp tp) F (wz GB_LATCH) fc None m' (seg_rom asegs)
    /\ munch (Wgl L) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL' h0 h1 h2 h3 h4).

Lemma gbA_len : forall (s : deflate_state) (t : tree_id) (T N h ovf base mc ML stp xp Fr n dlen bits xb OL SL : Z) (FC DL : arr) (h0 h1 h2 h3 h4 : list byte)
    (sp x8 x9 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> rw_cells asegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells asegs m (bv_unsigned x9 + 144) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] -> mem_inv asegs m ->
  (forall m', munch (Wgl L) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N ->
  stree_viewnA RT Σ t stp -> 0 <= n < N -> n < sd_elems t -> 0 <= arr_get FC n < 65536 -> 1 <= bits <= 15 -> 0 <= xb < 16 -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 ->
  evt asegs (gbA_len_post L s T h ovf base mc ML stp xp Fr dlen (wrap64 (OL + arr_get FC n * (bits + xb)))
               (if stree_has t then wrap64 (SL + arr_get FC n * (stree_Len t n + xb)) else SL) sp x8 x9 x30 x31 gp tp F fc m)
      (MS (agbR L T h ovf base mc ML stp xp Fr sp (wz (n * 4)) x8 x9 (wz (T + n * 4)) (wz xb) (wz dlen) (wz bits) x29 x30 x31 gp tp)
          F (wz GB_XJ) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR GD S144 MI AM RT1 RT2 RN LFC LDL SV Rn RnE Rf Rb Rx ROL RSL SP9 SPH.
  pose proof (munch_refl (Wgl L) m) as MU. pose proof (wmono_refl asegs m) as WM. unfold bD_cells in GD.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT.
  pose proof (u16arr_read asegs m T (avct FC DL N) (2 * n) _ (wa (T + n * 4)) ARR (avct_nth_fc FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDf.
  unfold agbR, GB_XJ.
  ck3. sl. ck3. sl.
  zs2. rewrite zx16_small by lia. zs2. zs2. zs2. zs2.
  rewrite (Z.mod_small (xb + bits) 4294967296) by lia. zs2. zs2. zstep.
  zstep. destruct SV as [[Es Eh]|(Rs0 & Rs1 & Rs8 & Eh & ORs & RDS)]; rewrite Eh.
  - subst stp. br_true.
    apply evt_done. unfold gbA_len_post, agbR, GB_LATCH, bD_cells. do 11 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    rewrite wz_wrap64. replace (OL + arr_get FC n * (bits + xb)) with (arr_get FC n * (xb + bits) + OL) by lia. exact GD.
  - br_false. match goal with MI' : mem_inv asegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (RDS mm n MI' ltac:(lia)) as [RDl Rsl] end.
    zs2. zs2. ck3. sl.
    zstep. ck3. sl.
    zs2. rewrite zx16_small by lia. zs2. zstep. zs2. zs2. rewrite (Z.mod_small (xb + stree_Len t n) 4294967296) by lia. zs2. zs2. zstep. zstep.
    apply evt_done. unfold gbA_len_post, agbR, GB_LATCH, bD_cells. do 11 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    rewrite !wz_wrap64. replace (OL + arr_get FC n * (bits + xb)) with (arr_get FC n * (xb + bits) + OL) by lia.
    replace (SL + arr_get FC n * (stree_Len t n + xb)) with ((xb + stree_Len t n) * arr_get FC n + SL) by lia. exact GD.
Qed.

Lemma slt_lxor : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> (Z.lxor a 9223372036854775808 <? Z.lxor b 9223372036854775808) = (a <? b).
Proof.
  intros a b Ha Hb. change 9223372036854775808 with (2^63). rewrite !lxor_sign by lia.
  destruct (Z.ltb_spec (a + 2^63) (b + 2^63)); destruct (Z.ltb_spec a b); try reflexivity; lia.
Qed.
Lemma ovf_incr : forall ML dlen, Z.lxor (Z.b2z (dlen <? ML)) 1 = (if ML <=? dlen then 1 else 0).
Proof. intros. destruct (Z.ltb_spec dlen ML); destruct (Z.leb_spec ML dlen); try reflexivity; lia. Qed.

Definition gbA_latch_post (L : dlay) (T h ovf' base mc ML stp xp Fr : Z)
    (sp x7 x8 x9 x12 x13 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x11 pcx m',
    ms' = MS (agbR L T (h + 1) ovf' base mc ML stp xp Fr sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch [] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ ((pcx = GB_HEAD /\ h + 1 < 573) \/ (pcx = GB_EXIT /\ h + 1 = 573)).

Lemma gbA_latch : forall (T h ovf base mc ML stp xp Fr dlen : Z)
    (sp x7 x8 x9 x11 x12 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  mem_inv asegs m -> 0 <= h < 573 -> 0 <= ovf < 2^30 -> 0 <= dlen < 65536 -> 1 <= ML <= 15 -> dl_As L + 5968 <= 2^47 -> 0 < dl_As L ->
  evt asegs (gbA_latch_post L T h (if ML <=? dlen then ovf + 1 else ovf) base mc ML stp xp Fr sp x7 x8 x9 x12 (wz dlen) x28 x29 x30 x31 gp tp F fc m)
      (MS (agbR L T h ovf base mc ML stp xp Fr sp x7 x8 x9 x11 x12 (wz dlen) x28 x29 x30 x31 gp tp) F (wz GB_LATCH) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros MI Rh Ro Rd RML RsH Rs0.
  unfold agbR, GB_LATCH. zs2. zs2. zs2.
  rewrite slt_lxor, ovf_incr by lia.
  rewrite bv_swrap32_id by (destruct (ML <=? dlen); lia).
  replace (ovf + (if ML <=? dlen then 1 else 0)) with (if ML <=? dlen then ovf + 1 else ovf) by (destruct (ML <=? dlen); lia).
  zs2.
  replace (Z.land (h + 1) 4294967295) with (h + 1) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small; lia).
  zs2. zs2. zs2.
  zstep. br_cases K; reg_as (h + 2) (h + 1 + 1); reg_as (dl_As L + 3008 + 4 * h + 4) (dl_As L + 3008 + 4 * (h + 1)).
  - apply evt_done. unfold gbA_latch_post, agbR. do 3 eexists. split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI|]. right. split; [reflexivity| lia].
  - apply evt_done. unfold gbA_latch_post, agbR. do 3 eexists. split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI|]. left. split; [reflexivity| lia].
Qed.

End GB.
