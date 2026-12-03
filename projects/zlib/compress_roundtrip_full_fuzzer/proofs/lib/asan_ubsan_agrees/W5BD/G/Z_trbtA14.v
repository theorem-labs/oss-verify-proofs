(* W5BD clone (                  ,                     , the W5BR -> W5BD rule of b7's pairs): W5BR/G/Z_trbtA14.v md5                                 , its W5BR.G Requires to W5BD.G and haR to haI *)
(*                   , combined (B) 1.4 DEV prep (                         +                        ) of        's
   d5 stage copy: the build_tree bD_cells family's 1.4 model edits, as my ASan        twin: deflate_state 5968,
   dsD tail with bi_used h3 + pad and slid h4 + pad, five junk lists h0 .. h4. Hand items follow the build. *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA14.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA14.v from live:BOBB/Z_trbtA14.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 715bb3cf8acb98aa82abc23db395e186 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenCodesModel.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_mid.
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

Definition GB_TRAP : Z := (symaddr (Symbols.Asan.s_build_tree + 0x1b80)%Z).
Definition GB_HEAD : Z := (symaddr (Symbols.Asan.s_build_tree + 0xd10)%Z).
Definition GB_LATCH : Z := (symaddr (Symbols.Asan.s_build_tree + 0xd04)%Z).
Definition GB_LEAF : Z := (symaddr (Symbols.Asan.s_build_tree + 0xdc0)%Z).
Definition GB_XJ : Z := (symaddr (Symbols.Asan.s_build_tree + 0xe54)%Z).
Definition GB_EXIT : Z := (symaddr (Symbols.Asan.s_build_tree + 0xfa0)%Z).

Definition xfull (t : tree_id) : Z := match t with TL => 14 | TD => 15 | TB => 9 end.

Section Oracles.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Definition xbits_viewA (t : tree_id) (xp : Z) : Prop :=
  0 < xp /\ xp + 120 < 2^32 /\ xp mod 8 = 0 /\ 4 * (sd_elems t - sd_extra_base t) <= 8 * xfull t + 4
  /\ shz_or RT Σ xp (8 * xfull t)
  /\ (forall (mm : mem) (E : Z) (a : word), ART RT Σ mm -> xp + 8 * xfull t <= E < xp + 4 * (sd_elems t - sd_extra_base t) -> a = wz (Z.shiftr E 3 + SHB) ->
        exists b : byte, ov_read_bytes bosegs mm a 1 = Some [b] /\ (bv_unsigned b = 0 \/ 4 <= bv_unsigned b < 8))
  /\ (forall (mm : mem) n, mem_inv bosegs mm -> sd_extra_base t <= n < sd_elems t ->
        ov_read_bytes bosegs mm (wa (xp + (n - sd_extra_base t) * 4)) 4 = Some (le4 (wz (arr_get (sd_extra_bits t) (n - sd_extra_base t))))
        /\ 0 <= arr_get (sd_extra_bits t) (n - sd_extra_base t) < 16).

Definition stree_viewnA (t : tree_id) (stp : Z) : Prop :=
  (stp = 0 /\ stree_has t = false)
  \/ (0 < stp /\ stp + 1152 < 2^32 /\ stp mod 8 = 0 /\ stree_has t = true /\ shz_or RT Σ stp (4 * sd_elems t)
      /\ forall (mm : mem) n, mem_inv bosegs mm -> 0 <= n < sd_elems t ->
           ov_read_bytes bosegs mm (wa (stp + n * 4 + 2)) 2 = Some (le2 (wz (stree_Len t n))) /\ 0 <= stree_Len t n < 16).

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
    + apply (u8ro_read bosegs mm (shad E) [b] 0 b); [exact HB| reflexivity| lia| unfold wa, shad; rewrite Z.shiftr_div_pow2 by lia; f_equal; change (2 ^ 3) with 8; lia].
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

Definition agbR (L : dlay) (T h ovf base mc ML xp : Z) (x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 : word) (gp tp : word) :=
  mkR (wz (ONES - (dl_As L + 2976))) x9 gp tp (wz base) (wz 573) (wz (ONES - T)) x8 x9 x10 x11 (wz xp) (wz 573) (wz ML) (wz (573 - h)) x16 x17 x18 x19
      (wz (dl_As L + 3008)) (wz (dl_As L + 2976)) x22 x23 (wz T) (wz mc) (wz ovf) (wz SHB) (wz (4 * h)) x29 x30 (wz (dl_As L + 5920)).

Definition gb_slots (L : dlay) (stp : Z) (w296 w304 w312 w320 : word) : list cell :=
  [C8 (wz (dl_As L + 5912)); C8 w296; C8 w304; C8 w312; C8 w320; C8 (wz (ONES - (dl_As L + 3008))); C8 (wz stp)].

Notation Wgb L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 2976, dl_As L + 3008); (dl_As L + 5881, dl_As L + 5968)] (only parsing).

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bosegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bosegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

Lemma le2_add_swrap16' : forall a b, le2 (wz (bv_swrap 16 a + b)) = le2 (wz (wrap16 (a + b))).
Proof. intros a b. rewrite le2_add_swrap16. rewrite Z.add_comm. reflexivity. Qed.
Lemma wz_wrap64 : forall x, wz (wrap64 x) = wz x.
Proof. intros. apply Z_to_bv_eqm. rewrite wrap64_mod, Z.mod_mod by lia. reflexivity. Qed.

Section GB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition gbA_head_post (L : dlay) (T N h ovf base mc ML xp n dlen bits : Z) (FC DL' HP : arr)
    (x8 x9 x11 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x16 x19 m',
    ms' = MS (agbR L T h (if ML <=? dlen then ovf + 1 else ovf) base mc ML xp x8 x9 x10 x11 x16 (wz 0) (wz (T + n * 4)) x19 (wz (T + n * 4 + 2)) (wz bits) (wz n) (wz (n * 4)) gp tp) F
             (wz (if mc <? n then GB_LATCH else GB_LEAF)) fc None m' (seg_rom bosegs)
    /\ munch [(T, T + 4 * N)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' T (u16s (avct FC DL' N)) /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP 573).

Lemma gbA_head : forall (T N h ovf base mc ML xp stp n dlen bits : Z) (FC DL HP : arr) (w296 w304 w312 w320 : word)
    (x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> rw_cells bosegs m (bv_unsigned x9 + 288) (gb_slots L stp w296 w304 w312 w320) ->
  mem_inv bosegs m -> (forall m', munch [(T, T + 4 * N)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 ->
  0 <= h < 573 -> n = arr_get HP h -> 0 <= n < N -> 0 <= arr_get DL n < N -> dlen = arr_get DL (arr_get DL n) -> 0 <= dlen < 65536 -> 1 <= ML <= 15 ->
  -1 <= mc < 2^31 -> 0 <= ovf < 2^30 -> dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> T mod 4 = 0 ->
  bits = (if ML <=? dlen then ML else dlen + 1) ->
  evt bosegs (gbA_head_post L T N h ovf base mc ML xp n dlen bits FC (arr_set DL n (wrap16 bits)) HP x8 x9 x11 gp tp F fc m)
      (MS (agbR L T h ovf base mc ML xp x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp) F (wz GB_HEAD) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR HPA FR MI AM RT1 RT2 RN LFC LDL LHP Rh En Rn Rd Ed Rdl RML Rmc Ro SP9 SPH AL4 Eb.
  pose proof (munch_refl [(T, T + 4 * N)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP 573 ltac:(lia)) as L32.
  pose proof (u32arr_read bosegs m _ (av32 HP 573) h _ (wa (dl_As L + 3008 + 4 * h)) HPA (av32_nth HP 573 h ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDn. rewrite <- En in RDn.
  pose proof (u16arr_read bosegs m T (avct FC DL N) (2 * n + 1) _ (wa (T + n * 4 + 2)) ARR (avct_nth_dl FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDd.
  pose proof (u16arr_read bosegs m T (avct FC DL N) (2 * arr_get DL n + 1) _ (wa (T + arr_get DL n * 4 + 2)) ARR (avct_nth_dl FC DL N (arr_get DL n) ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDl.
  rewrite <- Ed in RDl.
  unfold gb_slots in FR. unfold agbR, GB_HEAD.

  zstep. ustep GB_TRAP.
  zstep. ustep GB_TRAP.
  zstep. ck3. sl.
  zs2. zstep. shl_norm. zstep.
  ustep GB_TRAP.
  zstep. replace (Z.b2z (n <? 0)) with 0 by (rewrite (proj2 (Z.ltb_ge n 0)) by lia; reflexivity).
  zstep. zstep. zstep. ustep GB_TRAP.
  zstep. zstep. zstep. zstep. sl.
  zs. rewrite zx16_small by lia. zstep. shl_norm. ustep GB_TRAP.
  zstep. zstep. ck3. sl.
  zs. rewrite zx16_small by lia.

  zstep. br_cases K.
  -
    rewrite (proj2 (Z.leb_le ML dlen)) in Eb by lia. subst bits.
    zs2. ustep GB_TRAP. zstep. try reg_as (ML + 0) ML. zstep. try reg_as (ovf + 1 + 0) (ovf + 1).
    zstep. sl.
    ct_store_dl ARR FC DL N T n (wrap16 ML) ltac:(rewrite (wrap16_id ML) by lia; reflexivity).
    zstep. br_cases K2.
    + apply evt_done. unfold gbA_head_post, agbR, GB_LATCH, GB_LEAF. rewrite (proj2 (Z.ltb_lt mc n)) by lia. rewrite (proj2 (Z.leb_le ML dlen)) by lia.
      exn_4. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR| exact HPA].
    + apply evt_done. unfold gbA_head_post, agbR, GB_LATCH, GB_LEAF. rewrite (proj2 (Z.ltb_ge mc n)) by lia. rewrite (proj2 (Z.leb_le ML dlen)) by lia.
      exn_4. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR| exact HPA].
  - rewrite (proj2 (Z.leb_gt ML dlen)) in Eb by lia. subst bits.
    zs2. zstep.
    zstep. sl.
    ct_store_dl ARR FC DL N T n (wrap16 (dlen + 1)) ltac:(rewrite (wrap16_id (dlen + 1)) by lia; reflexivity).
    zstep. br_cases K2.
    + apply evt_done. unfold gbA_head_post, agbR, GB_LATCH, GB_LEAF. rewrite (proj2 (Z.ltb_lt mc n)) by lia. rewrite (proj2 (Z.leb_gt ML dlen)) by lia.
      exn_4. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR| exact HPA].
    + apply evt_done. unfold gbA_head_post, agbR, GB_LATCH, GB_LEAF. rewrite (proj2 (Z.ltb_ge mc n)) by lia. rewrite (proj2 (Z.leb_gt ML dlen)) by lia.
      exn_4. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR| exact HPA].
Qed.

Definition gbA_cnt_post (L : dlay) (T h ovf base mc ML xp n dlen bits xb : Z) (BC' : arr)
    (x8 x9 x17 x19 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x11 x16 x22 m',
    ms' = MS (agbR L T h ovf base mc ML xp x8 x9 x10 x11 x16 x17 (wz (T + n * 4)) x19 x22 (wz bits) (wz xb) (wz (n * 4)) gp tp) F (wz GB_XJ) fc None m' (seg_rom bosegs)
    /\ munch [(dl_As L + 2976, dl_As L + 3008)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' (dl_As L + 2976) (u16s (av16 BC' 16)).

Lemma gbA_cnt : forall (t : tree_id) (T h ovf mc xp n dlen bits : Z) (BC : arr)
    (x8 x9 x10 x11 x16 x17 x19 x22 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> mem_inv bosegs m ->
  (forall m', munch [(dl_As L + 2976, dl_As L + 3008)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  arr_len BC = 16 -> xbits_viewA RT Σ t xp -> 0 <= n -> n <= mc -> mc < sd_elems t -> 1 <= bits <= 15 -> 0 <= sd_extra_base t < 2^31 -> sd_elems t < 2^31 ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  evt bosegs (gbA_cnt_post L T h ovf (sd_extra_base t) mc (sd_max_length t) xp n dlen bits (xbits t n) (arr_set BC bits (wrap16 (arr_get BC bits + 1)))
               x8 x9 x17 x19 gp tp F fc m)
      (MS (agbR L T h ovf (sd_extra_base t) mc (sd_max_length t) xp x8 x9 x10 x11 x16 x17 (wz (T + n * 4)) x19 x22 (wz bits) (wz n) (wz (n * 4)) gp tp)
          F (wz GB_LEAF) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros BLC MI AM LBC XV Rn0 Rn Rmc Rb Rbase RE RBC.
  pose proof (munch_refl [(dl_As L + 2976, dl_As L + 3008)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (av16_zlength BC 16 ltac:(lia)) as L16. pose proof (RBC bits ltac:(lia)) as Rcb.
  destruct XV as (X1 & X2 & X8 & X4 & ORx & XPART & XRD).
  pose proof (u16arr_read bosegs m _ (av16 BC 16) bits _ (wa (dl_As L + 2976 + bits * 2)) BLC (av16_nth BC 16 bits ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDb.
  unfold agbR, GB_LEAF.

  zstep. ustep GB_TRAP. zstep. shl_norm. ustep GB_TRAP. zstep. ck3. sl.
  zs. zstep.
  st16 BLC BC 16 (dl_As L + 2976) bits (wrap16 (arr_get BC bits + 1)) ltac:(apply le2_add_swrap16').
  zstep. br_cases K.
  -
    assert (EX : xbits t n = arr_get (sd_extra_bits t) (n - sd_extra_base t)) by (unfold xbits; rewrite (proj2 (Z.leb_le _ _) K); reflexivity).
    match goal with MI' : mem_inv bosegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (XRD mm n MI' ltac:(lia)) as [RDx Rx] end.
    rewrite <- EX in RDx, Rx.
    zstep. try reg_as (n + - sd_extra_base t) (n - sd_extra_base t). zs2. try reg_as (n + - sd_extra_base t) (n - sd_extra_base t). ustep GB_TRAP.
    zstep. zs2. try reg_as (n - sd_extra_base t + 0) (n - sd_extra_base t). zstep. shl_norm. zstep. zstep. ustep GB_TRAP.
    zstep. zstep. zstep. zstep. ustep GB_TRAP. ustep GB_TRAP. zstep. ustep GB_TRAP.
    destruct (Z_lt_le_dec ((n - sd_extra_base t) * 4 + 4) (8 * xfull t + 1)) as [FULL|PART].
    +
      ck3. sl. zs2.
      apply evt_done. unfold gbA_cnt_post, agbR, GB_XJ. exn_5. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact BLC].
    +
      assert (E8 : (n - sd_extra_base t) * 4 = 8 * xfull t) by lia.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        destruct (XPART mm (xp + (n - sd_extra_base t) * 4) _ (AM mm MU WM) ltac:(lia) eq_refl) as (b & HR & OK) end.
      pose proof (bv_unsigned_in_range 8 b) as Rb8. unfold bv_modulus in Rb8.
      zstep. zstep. zstep. rewrite (sxb_small b) by lia.
      zstep. destruct OK as [H0|H47].
      * rewrite H0. if_false. zs2.
        apply evt_done. unfold gbA_cnt_post, agbR, GB_XJ. exn_5. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact BLC].
      * replace (negb (bv_eqb (wz (bv_unsigned b)) (wz 0))) with true by (symmetry; apply Bool.negb_true_iff; unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
        cbv iota.
        zstep. rewrite land7 by lia. replace ((xp + (n - sd_extra_base t) * 4) mod 8) with 0 by (rewrite E8; clear - X8; Z.div_mod_to_equations; lia).
        zstep. zstep. ifT_s. zs2.
        apply evt_done. unfold gbA_cnt_post, agbR, GB_XJ. exn_5. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact BLC].
  -
    assert (EX : xbits t n = 0) by (unfold xbits; rewrite (proj2 (Z.leb_gt _ _)) by lia; reflexivity). rewrite EX.
    zstep. zstep.
    apply evt_done. unfold gbA_cnt_post, agbR, GB_XJ. exn_5. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact BLC].
Qed.

Notation Wgl L := [(dl_As L + 5881, dl_As L + 5968)] (only parsing).

Definition gbA_len_post (L : dlay) (s : deflate_state) (T h ovf base mc ML xp bits xb n : Z) (OL' SL' : Z)
    (x8 x9 x19 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x11 x16 x18 x22 h0 h1 h2 h3 h4 m',
    ms' = MS (agbR L T h ovf base mc ML xp x8 x9 x10 x11 x16 (wz 0) x18 x19 x22 (wz bits) (wz xb) (wz (n * 4)) gp tp) F (wz GB_LATCH) fc None m' (seg_rom bosegs)
    /\ munch (Wgl L) m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ rw_cells bosegs m' (dl_As L + 5881) (bD_cells L s OL' SL' h0 h1 h2 h3 h4).

Lemma gbA_len : forall (s : deflate_state) (t : tree_id) (T N h ovf base mc ML stp xp n dlen bits xb OL SL : Z) (FC DL : arr) (h0 h1 h2 h3 h4 : list byte) (w296 w304 w312 w320 : word)
    (x8 x9 x10 x11 x16 x19 x22 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> rw_cells bosegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells bosegs m (bv_unsigned x9 + 288) (gb_slots L stp w296 w304 w312 w320) -> mem_inv bosegs m ->
  (forall m', munch (Wgl L) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N ->
  stree_viewnA RT Σ t stp -> 0 <= n < N -> n < sd_elems t -> 0 <= arr_get FC n < 65536 -> 1 <= bits <= 15 -> 0 <= xb < 16 -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 ->
  evt bosegs (gbA_len_post L s T h ovf base mc ML xp bits xb n (wrap64 (OL + arr_get FC n * (bits + xb)))
               (if stree_has t then wrap64 (SL + arr_get FC n * (stree_Len t n + xb)) else SL) x8 x9 x19 gp tp F fc m)
      (MS (agbR L T h ovf base mc ML xp x8 x9 x10 x11 x16 (wz 0) (wz (T + n * 4)) x19 x22 (wz bits) (wz xb) (wz (n * 4)) gp tp)
          F (wz GB_XJ) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR GD FR MI AM RT1 RT2 RN LFC LDL SV Rn RnE Rf Rb Rx ROL RSL SP9 SPH.
  pose proof (munch_refl (Wgl L) m) as MU. pose proof (wmono_refl bosegs m) as WM. unfold bD_cells in GD. unfold gb_slots in FR.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT.
  pose proof (u16arr_read bosegs m T (avct FC DL N) (2 * n) _ (wa (T + n * 4)) ARR (avct_nth_fc FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDf.
  assert (Rstp : 0 <= stp < 2^32) by (destruct SV as [[-> _]|(R0 & R1 & _)]; lia).
  unfold agbR, GB_XJ.

  ck3. sl.
  zstep. zs2. ustep GB_TRAP.
  zstep. zstep. zstep. zstep. sl.
  zs. rewrite zx16_small by lia. zs. zstep. zstep. rewrite (Z.mod_small (bits + xb) 4294967296) by lia. zstep. zstep. zs.

  zstep. zstep. destruct SV as [[Es Eh]|(Rs0 & Rs1 & Rs8 & Eh & ORs & RDS)]; rewrite Eh.
  - subst stp. br_true.
    apply evt_done. unfold gbA_len_post, agbR, GB_LATCH, bD_cells. exn_11. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    rewrite wz_wrap64. replace (OL + arr_get FC n * (bits + xb)) with (OL + (bits + xb) * arr_get FC n) by lia. close_cells GD.
  - br_false. match goal with MI' : mem_inv bosegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (RDS mm n MI' ltac:(lia)) as [RDl Rsl] end.
    zstep. zstep. reg_as (n * 4 + stp) (stp + n * 4). ustep GB_TRAP.
    zstep. zstep. zstep. ustep GB_TRAP. zstep. ustep GB_TRAP.
    zstep. ck3. sl.
    zs. rewrite zx16_small by lia. zstep. zs2. ustep GB_TRAP.
    zstep. zstep. zstep. sl.
    zs. zstep. zstep. rewrite (Z.mod_small (stree_Len t n + xb) 4294967296) by lia. zstep. zstep. zs. zstep.
    apply evt_done. unfold gbA_len_post, agbR, GB_LATCH, bD_cells. exn_11. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    rewrite !wz_wrap64. replace (OL + arr_get FC n * (bits + xb)) with (OL + (bits + xb) * arr_get FC n) by lia.
    replace (SL + arr_get FC n * (stree_Len t n + xb)) with (SL + (stree_Len t n + xb) * arr_get FC n) by lia. close_cells GD.
Qed.

Definition gbA_latch_post (L : dlay) (T h ovf base mc ML xp : Z)
    (x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists pcx m',
    ms' = MS (agbR L T (h + 1) ovf base mc ML xp x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp) F (wz pcx) fc None m' (seg_rom bosegs)
    /\ munch [] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ ((pcx = GB_HEAD /\ h + 1 < 573) \/ (pcx = GB_EXIT /\ h + 1 = 573)).

Lemma gbA_latch : forall (T h ovf base mc ML xp : Z)
    (x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  mem_inv bosegs m -> 0 <= h < 573 ->
  evt bosegs (gbA_latch_post L T h ovf base mc ML xp x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp F fc m)
      (MS (agbR L T h ovf base mc ML xp x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp) F (wz GB_LATCH) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros MI Rh.
  unfold agbR, GB_LATCH. zstep. reg_as (573 - h + -1) (573 - (h + 1)). zstep. reg_as (4 * h + 4) (4 * (h + 1)).
  zstep. br_cases K.
  - apply evt_done. unfold gbA_latch_post, agbR. exn_2. split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI|]. right. split; [reflexivity| lia].
  - apply evt_done. unfold gbA_latch_post, agbR. exn_2. split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI|]. left. split; [reflexivity| lia].
Qed.

End GB.
