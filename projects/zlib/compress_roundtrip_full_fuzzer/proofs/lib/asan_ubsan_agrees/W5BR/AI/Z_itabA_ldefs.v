(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                       md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_ldefs.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_ldefs.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_ldefs.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_ldefs.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_itab_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_ldefs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.ItableModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_itab_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.


(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition tx_match (X : itxA) : Z := it_match (tx_ty X).
(* [B14]                       (as g-residue's ASan 1.4 ldefs): 1.4's inflate_table stores base = extra = 0 for CODES
   (        /        ), and at B keeps extra in frame slot 16, base in slot 48, and a LENS-or-DISTS flag in slot 56
   (1.3.1 B: extra 48, base 64); 1.3.1's slot-56 variable moved to slot 64 (        sd /         ld). *)
Definition tx_extraA (X : itxA) : Z := match tx_ty X with CODES => 0 | LENS => Z_LEXT | DISTS => Z_DEXT end.
Definition tx_baseA (X : itxA) : Z := match tx_ty X with CODES => 0 | LENS => Z_LBASE | DISTS => Z_DBASE end.
Definition tx_fLD (X : itxA) : Z := match tx_ty X with CODES => 0 | _ => 1 end.
Definition tx_fD (X : itxA) : Z := match tx_ty X with DISTS => 1 | _ => 0 end.
Definition tx_fL (X : itxA) : Z := match tx_ty X with LENS => 1 | _ => 0 end.

Definition cpl (a : Z) : Z := 2 ^ 64 - 1 - a.

Definition it_locL (X : itxA) (root : Z) (s40 s56 s88 s96 s104 : word) : list cell :=
  it_loc (C8 (wz (tx_extraA X))) (C8 (wz (tx_tabSh X))) (C8 (wz (2 ^ root - 1))) (C8 s40) (C8 (wz (tx_baseA X))) (C8 (wz (tx_fLD X))) (C8 s56)
         (C8 (wz (tx_match X))) (C8 (wz (cpl (il_As (tx_L X) + 808)))) (C8 s88) (C8 s96) (C8 s104) (C8 (wz (cpl (tx_Fr X + 32)))) X.

Record lscr : Type := mkLS {
  l1 : word; l5 : word; l6 : word; l7 : word; l10 : word; l11 : word; l12 : word; l16 : word; l17 : word; l25 : word;
  l28 : word; l29 : word; l30 : word; l31 : word; u40 : word; u56 : word; u88 : word; u96 : word; u104 : word }.

Definition ITL (X : itxA) (root max : Z) (pc : Z) (q : lscr) (cnt wk tb : arr) : machine_state -> Prop :=
  fun ms => exists m ofs,
    (* [B14]                        1.4 B's loop keeps the same variables in shifted registers (my copy of g-residue's
                       over               , [       ,        ), 370 aligned rows): t1 -> t2, t2 -> t3, t3 -> t4, t4 -> t5,
       t5 -> t6, t6 -> s9, s9 -> t1, and a7 <-> t0 (drop is in t0 at 1.4). The lscr fields keep their 1.3.1 meaning;
       only their homes move: x5 l17, x6 l25, x7 l6, x17 l5, x25 l31, x28 l7, x29 l28, x30 l29, x31 l30. *)
    ms = MS (mkR (l1 q) (wz (tx_spa X)) (tx_gp X) (tx_tp X) (l17 q) (l25 q) (l6 q) (wz (tx_usp X)) (wz (tx_spa X)) (l10 q) (l11 q)
                 (l12 q) (wz (tx_bitsSh X)) (wz root) (wz max) (l16 q) (l5 q) (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB)
                 (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) (l31 q) (wz (shad (tx_Fr X))) (wz (tx_Fr X))
                 (l7 q) (l28 q) (l29 q) (l30 q))
            (tx_F X) (wz pc) (tx_fc X) None m (seg_rom bsegs)
    /\ ITM X (it_locL X root (u40 q) (u56 q) (u88 q) (u96 q) (u104 q)) cnt ofs wk tb m.

Ltac itl_open HL :=
  let m := fresh "m" in
  let LOC := fresh "LOC" in let CNT := fresh "CNT" in
  let Gw := fresh "Gw" in let Gc := fresh "Gc" in let ZC := fresh "ZC" in let ZO := fresh "ZO" in let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in
  let L16w := fresh "L16w" in let L16c := fresh "L16c" in
  let ofs := fresh "ofs" in let OFS := fresh "OFS" in let L16o := fresh "L16o" in let L32t := fresh "L32t" in
  let ELA := fresh "ELA" in let EBA := fresh "EBA" in
  destruct HL as (m & ofs & -> & [LOC OFS CNT Gw Gc ZC ZO MI MU WM]);
  unfold it_locL, it_loc in LOC; unfold tx_W1 in MU; unfold u16arr in Gw; unfold tx_tabSh, tx_bitsSh in *;
  lazymatch type of Gw with u8arr _ _ _ (u16s (av16 ?wk _)) => pose proof (av16_zlength wk 288 ltac:(lia)) as L16w end;
  lazymatch type of CNT with u8arr _ _ _ (u16s (av16 ?c _)) => pose proof (av16_zlength c 16 ltac:(lia)) as L16c end;
  pose proof (av16s_zlength ofs 1 15 ltac:(lia)) as L16o;
  lazymatch type of Gc with u32arr _ _ _ (av32 ?t _) => pose proof (av32_zlength t 1444 ltac:(lia)) as L32t end;
  lazymatch type of LOC with rw_cells _ _ (tx_spa ?X + 16) _ =>
    assert (ELA : tx_lensA X = il_As (tx_L X) + 168 + 2 * tx_lofs X) by reflexivity;
    assert (EBA : il_As (tx_L X) + 136 <= tx_bitsA X <= il_As (tx_L X) + 140) by (unfold tx_bitsA; destruct (tx_dsel X); lia) end;
  cbn [l1 l5 l6 l7 l10 l11 l12 l16 l17 l25 l28 l29 l30 l31 u40 u56 u88 u96 u104] in *.

Ltac treg :=
  first [ reflexivity | f_equal; lia
        | f_equal; rewrite ?bv_swrap32_id, ?wrap32_id, ?wrap64_id by lia; lia
        | apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?wrap32_mod, ?Z.mod_mod by lia; first [ reflexivity | Z.div_mod_to_equations; lia ] ].

Lemma extra_read : forall X (m : mem) wk i, mem_inv bsegs m -> u16arr bsegs m (il_As (tx_L X) + 808) (av16 wk 288) ->
  0 <= i < it_ext_len (tx_ty X) 288 -> (tx_ty X = LENS -> i < 29) -> tx_ty X <> CODES ->
  ov_read_bytes bsegs m (wa (tx_extraA X + 2 * i)) 1 = Some [Z_to_bv 8 (it_extra (tx_ty X) wk i)].
Proof.
  (* [B14]            (as the ASan 1.4 ldefs, lext ruling (B)): the LENS premise i < 29, since rod_lext states 29
     entries at 1.4; CODES never reads (1.4 stores extra = 0) *)
  intros X m wk i MI [Hb W] Hi H29 NC. unfold tx_extraA, it_extra. unfold it_ext_len in Hi. revert H29 NC. destruct (tx_ty X); intros H29 NC.
  - exfalso; apply NC; reflexivity.
  - specialize (H29 eq_refl). rewrite <- (Z8_of_wz (arr_get lext_a i)). eapply u16_lo_read; [exact (rod_lext m MI)| apply av16_nth; lia| lia| reflexivity].
  - rewrite <- (Z8_of_wz (arr_get dext_a i)). eapply u16_lo_read; [exact (rod_dext m MI)| apply av16_nth; lia| lia| reflexivity].
Qed.
Lemma base_read : forall X (m : mem) wk i, mem_inv bsegs m -> u16arr bsegs m (il_As (tx_L X) + 808) (av16 wk 288) ->
  0 <= i < it_ext_len (tx_ty X) 288 -> tx_ty X <> CODES ->
  ov_read_bytes bsegs m (wa (tx_baseA X + 2 * i)) 2 = Some (le2 (wz (it_base (tx_ty X) wk i))).
Proof.
  intros X m wk i MI [Hb W] Hi NC. unfold tx_baseA, it_base. unfold it_ext_len in Hi. revert NC. destruct (tx_ty X); intros NC.
  - exfalso; apply NC; reflexivity.
  - eapply u16ro_read; [exact (rod_lbase m MI)| apply av16_nth; lia| lia| reflexivity].
  - eapply u16ro_read; [exact (rod_dbase m MI)| apply av16_nth; lia| lia| reflexivity].
Qed.

Lemma u32arr_store_ok_part : forall (m : mem) A ws (i k : Z) (j : nat) a,
  u32arr bsegs m A ws -> 0 <= i < Z.of_nat (length ws) -> 0 <= k -> k + Z.of_nat j <= 4 -> a = wa (A + 4 * i + k) ->
  store_ok bsegs m a j = true.
Proof.
  intros m A ws i k j a [_ Hw] Hi Hk Hj ->.
  replace (A + 4 * i + k) with (A + (4 * i + k)) by lia. eapply wr_at_store_ok; [exact Hw| lia| lia].
Qed.

Lemma ITL_intro' : forall X root max pc (q : lscr) cnt wk tb ofs
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F (fc : fcsr0) (m : mem),
  x1 = l1 q -> x2 = wz (tx_spa X) -> x3 = tx_gp X -> x4 = tx_tp X -> x5 = l17 q -> x6 = l25 q -> x7 = l6 q ->
  x8 = wz (tx_usp X) -> x9 = wz (tx_spa X) -> x10 = l10 q -> x11 = l11 q -> x12 = l12 q -> x13 = wz (tx_bitsSh X) -> x14 = wz root ->
  x15 = wz max -> x16 = l16 q -> x17 = l5 q -> x18 = wz (tx_Fr X) -> x19 = wz (tx_bitsA X) -> x20 = wz SHB ->
  x21 = wz (il_As (tx_L X) + 808) -> x22 = wz (tx_lensA X) -> x23 = wz (ity_code (tx_ty X)) -> x24 = wz (tx_Fr X + 32) -> x25 = l31 q ->
  x26 = wz (shad (tx_Fr X)) -> x27 = wz (tx_Fr X) -> x28 = l7 q -> x29 = l28 q -> x30 = l29 q -> x31 = l30 q -> F = tx_F X -> fc = tx_fc X ->
  ITM X (it_locL X root (u40 q) (u56 q) (u88 q) (u96 q) (u104 q)) cnt ofs wk tb m ->
  ITL X root max pc q cnt wk tb
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz pc) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ITL. do 2 eexists. split; [reflexivity| eassumption]. Qed.

Ltac cells_eq := first [ reflexivity | f_equal; [ first [ reflexivity | f_equal; treg ] | cells_eq ] ].

Ltac itm_close :=
  lazymatch goal with |- ITM _ _ _ _ _ _ ?m =>
    split;
    [ unfold it_locL, it_loc; match goal with H : rw_cells _ m (tx_spa _ + 16) ?cs |- _ =>
        lazymatch goal with |- rw_cells _ _ _ ?cs' => first [ exact H | replace cs' with cs; [exact H| cells_eq] ] end end
    (*                           (c13 inflate family): the array / shadow branches match any hypothesis of the right
       predicate at m and let exact pick (match backtracks). The av16 / av16s patterns named this file's copies
       (W5P/P/Z_dview) and missed the P/Z_dview ones that ZG_irep and the store tactic produce (Z_itabA_next). *)
    | match goal with H : u8arr _ m _ _ |- _ => exact H end
    | match goal with H : u8arr _ m _ _ |- _ => exact H end
    | match goal with H : u8arr _ m _ _ |- _ => split; [exact (proj1 H)| exact (proj2 H)] | H : u16arr _ m _ _ |- _ => exact H | H : u8arr _ m _ _ |- _ => exact H end
    | match goal with H : u32arr _ m _ _ |- _ => exact H end
    | match goal with H : zsh _ m _ _ |- _ => exact H end
    | match goal with H : zsh _ m _ _ |- _ => exact H end
    | match goal with H : mem_inv _ m |- _ => exact H end
    | unfold tx_W1; match goal with H : munch _ _ m |- _ => exact H end
    | match goal with H : wmono _ _ m |- _ => exact H end ] end.
Ltac itl_close :=
  eapply ITL_intro'; [cbn [l1 l5 l6 l7 l10 l11 l12 l16 l17 l25 l28 l29 l30 l31 u40 u56 u88 u96 u104]; treg ..| itm_close].

Ltac ld16 ARR a n A idx RNG :=
  let RD := fresh "RD" in
  pose proof (u16arr_read bsegs _ A (av16 a n) idx (wz (arr_get a idx)) (wa (A + 2 * idx)) ARR (av16_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD;
  zs; rewrite (zx16_small (arr_get a idx)) by RNG; clear RD.

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bsegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      (* [N4a]         P4 (         , Z_itabA_next): av16_write gives the array at P.Z_dview.av16, while the
         av16_zlength above is W5P.P.Z_dview's (W5N Z_ikit re-exports it), so a later store's transport found no
         length for the new array and dropped it (RT-both spills sym at         right after the sh). Pose P's too. *)
      let LNp := fresh "L16" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av16_zlength (arr_set a idx v) n ltac:(lia)) as LNp;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.
