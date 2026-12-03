(** * W5V.U.Dp4_hdrG - the U twin (UBSan round-trip image RtImageU) of plain live                  (md5 of record in the unit table),
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * ZL2D3.Dp4_hdrG — deflate()'s zlib header on rt292 at strategy 0..4 and every windowBits 9..15 (D6 at every
    geometry;                        )

    Live [ZL2D3.Dp4_hdr] (md5                                 ) over mmap-port's deflate-arms kit G (DINVG / DKHG /
    DKLG3 / DKG3, flush_pending_specG), with the window bits free in 9..15 instead of pinned to 15.  The code forms the
    header as [(w_bits << 12) - 30720] (       ..       : CMF = 8 + 16 * (w_bits - 8)); the model's [zhdr_st] writes
    [putShortMSB] of [hdrG w_bits level_flags preset].  [zhdr_eqgG] states [zhdr_st] with the two header bytes as
    [Z.shiftr hdrG 8] / [Z.land hdrG 255] (no case split: it is [zhdr_st] unfolded); the walk splits on the seven
    window sizes where the code's register values must be literal, then runs live's text with the bytes computed
    from [hdrG] by [vm_compute].  NEW; live Dp4_hdr unchanged. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_arms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_putmsb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpend.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_hdr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.D6_models.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_armsG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpendG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_putmsbG.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.k1_zsepG_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.k1_zsepG_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.zsepG ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac pbsH ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

(** the zlib header word of [zhdr_st] at window bits [w], level flags [f], preset dictionary [p] *)
Definition hdrG (w f : Z) (p : bool) : Z :=
  let h := Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (w - 8) 4) 8) (Z.shiftl f 6) in
  let h := if p then Z.lor h PRESET_DICT else h in
  h + (31 - h mod 31).

Lemma zhdr_eqgG : forall s, 0 <= ds_strategy s <= 4 ->
  zhdr_st s =
  (let s2 := put_byte (put_byte s (Z.shiftr (hdrG (ds_w_bits s) (hflags4 s) (negb (ds_strstart s =? 0))) 8))
                      (Z.land (hdrG (ds_w_bits s) (hflags4 s) (negb (ds_strstart s =? 0))) 255) in
   let s3 := if ds_strstart s =? 0 then s2 else put_adler s2 in
   set_status (set_strm s3 (cset_adler (ds_strm s3) adler32_init)) BUSY_STATE).
Proof.
  intros s SG. unfold zhdr_st.
  replace (if (Z_HUFFMAN_ONLY <=? ds_strategy s) || (ds_level s <? 2) then 0 else if ds_level s <? 6 then 1 else if ds_level s =? 6 then 2 else 3)
    with (hflags4 s)
    by (unfold hflags4, hflags, Z_HUFFMAN_ONLY; destruct (Z.leb_spec 2 (ds_strategy s));
        [ replace (1 <? ds_strategy s) with true by (symmetry; apply Z.ltb_lt; lia)
        | replace (1 <? ds_strategy s) with false by (symmetry; apply Z.ltb_ge; lia) ]; reflexivity).
  cbv zeta. change (ds_strstart (putShortMSB s ?h)) with (ds_strstart s).
  destruct (ds_strstart s =? 0); cbn [negb]; cbv beta iota; reflexivity.
Qed.

Ltac hif := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) =>
  let k := fresh "KH" in
  try match goal with H : Z.land (dl_As _) 7 = 0 |- _ => rewrite H end;
  if_cases k; zify_cond k; rewrite ?unsigned_lit, ?signed_wz in k by lia;
  try match goal with H : Z.land (dl_As _) 7 = 0 |- _ => rewrite H in k end; try (exfalso; lia) end.
Ltac hb2z := match goal with |- context [Z.b2z (_ <? _)] =>
  repeat match goal with |- context [Z.b2z (?x <? ?y)] => first [ rewrite (proj2 (Z.ltb_lt x y) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)) ] end;
  cbn [Z.b2z Z.lxor Pos.lxor] end.
Ltac hwalk := repeat (first [progress hb2z | hif | zs | (zstep; first [closed_br | hif])]).
Ltac hstop pc := lazymatch pc with Z_to_bv _ ?z => let z' := eval vm_compute in z in first [constr_eq z' (symaddr Symbols.Ubsan.s_putShortMSB)%Z | constr_eq z' (symaddr Symbols.Ubsan.s_flush_pending)%Z | constr_eq z' (symaddr Symbols.Ubsan.s_adler32)%Z | constr_eq z' (symaddr (Symbols.Ubsan.s_deflate + 0xf1c)%Z)%Z | constr_eq z' (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z)%Z | constr_eq z' (symaddr (Symbols.Ubsan.s_deflate + 0x204)%Z)%Z] end.
Ltac hstopT pc := lazymatch pc with Z_to_bv _ ?z => let z' := eval vm_compute in z in first [constr_eq z' (symaddr Symbols.Ubsan.s_putShortMSB)%Z | constr_eq z' (symaddr (Symbols.Ubsan.s_deflate + 0x22c)%Z)%Z] end.
Ltac hstep1 := lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => hif
  | |- evt _ _ (MS _ _ ?pc _ _ _ _) => tryif hstop pc then fail else first [progress hb2z | zs | (zstep; first [closed_br | hif])] end.
Ltac hwalkB := do 60 (try hstep1).
Ltac hstepT := lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => hif
  | |- evt _ _ (MS _ _ ?pc _ _ _ _) => tryif hstopT pc then fail else first [progress hb2z | zs | (zstep; first [closed_br | hif])] end.
Ltac hwalkT := do 12 (try hstepT).
Ltac hwalkS := do 20 (try hstep1).

Lemma zhdr_eqgH : forall s, 0 <= ds_strategy s <= 4 ->
  zhdr_st s = hdr_fin (if ds_strstart s =? 0 then putShortMSB s (hdrG (ds_w_bits s) (hflags4 s) false)
                       else put_adler (putShortMSB s (hdrG (ds_w_bits s) (hflags4 s) true))).
Proof.
  intros s SG. unfold zhdr_st, hdr_fin.
  replace (if (Z_HUFFMAN_ONLY <=? ds_strategy s) || (ds_level s <? 2) then 0 else if ds_level s <? 6 then 1 else if ds_level s =? 6 then 2 else 3)
    with (hflags4 s)
    by (unfold hflags4, hflags, Z_HUFFMAN_ONLY; destruct (Z.leb_spec 2 (ds_strategy s));
        [ replace (1 <? ds_strategy s) with true by (symmetry; apply Z.ltb_lt; lia)
        | replace (1 <? ds_strategy s) with false by (symmetry; apply Z.ltb_ge; lia) ]; reflexivity).
  cbv zeta. change (ds_strstart (putShortMSB s ?h)) with (ds_strstart s).
  destruct (ds_strstart s =? 0); cbn [negb]; cbv beta iota; reflexivity.
Qed.

Lemma hdrG_range : forall w f p, 9 <= w <= 15 -> 0 <= f <= 3 -> 0 <= hdrG w f p < 2^32.
Proof.
  intros w f p W F.
  assert (W7 : w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15) by lia.
  assert (F4 : f = 0 \/ f = 1 \/ f = 2 \/ f = 3) by lia.
  destruct W7 as [->|[->|[->|[->|[->|[->| ->]]]]]]; destruct F4 as [->|[->|[->| ->]]]; destruct p;
    (split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity).
Qed.

Ltac hcase X W7 :=
  destruct W7 as [EW|[EW|[EW|[EW|[EW|[EW|EW]]]]]]; rewrite ?EW;
  (destruct (Z.eq_dec (ds_strstart X) 0) as [S0|S1]; [rewrite ?S0 | rewrite ?(proj2 (Z.eqb_neq _ _) S1)]);
  unfold hflags4, hflags;
  do 8 (try match goal with
    | |- context [Z.b2z (?a <? ?b)] => first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
    | |- context [?a <? ?b] => first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia | destruct (Z.ltb_spec a b)]
    | |- context [?a =? ?b] => first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia | destruct (Z.eqb_spec a b)]
    end);
  try (exfalso; lia).

Ltac hnormK := do 12 (try match goal with
  | H : context [bv_swrap 32 ?z] |- _ => rewrite (bv_swrap32_id z) in H by lia
  | H : context [bv_unsigned (Z_to_bv 64 ?z)] |- _ => rewrite (unsigned_lit z) in H by lia
  | H : context [bv_signed (Z_to_bv 64 ?z)] |- _ => rewrite (signed_wz z) in H by lia
  end).
Ltac hbbK := hnormK;
  repeat (match goal with |- context [if ?c then _ else _] => let E := fresh "EB" in
            destruct c eqn:E; first [apply Z.ltb_lt in E | apply Z.ltb_ge in E | apply Z.eqb_eq in E | apply Z.eqb_neq in E | idtac] end);
  first [ (vm_compute; reflexivity) | (exfalso; lia) ].

Ltac hbbK2 := hnormK;
  do 2 (try lazymatch goal with |- _ = hdrG _ (?h _) _ => is_const h; unfold h end);
  try unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_hdr.hflags;
  do 6 (try match goal with
    | |- context [if ?a <? ?b then _ else _] => first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia | destruct (Z.ltb_spec a b)]
    | |- context [if ?a =? ?b then _ else _] => first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia | destruct (Z.eqb_spec a b)]
    end);
  first [ (vm_compute; reflexivity) | (exfalso; lia)
        | (repeat match goal with H : context [ds_level _] |- _ => let t := type of H in idtac "LVH" t; fail | H : context [ds_strategy _] |- _ => let t := type of H in idtac "SGH" t; fail end;
           lazymatch goal with |- ?g => let g' := eval vm_compute in g in fail 100 "BBK2" g' end) ].

(*           W7 (seven cases) hidden from lia (each failing lia call split on it); WB holds the same range,
   and destruct reads through the definition *)
Definition r5hid (P : Prop) : Prop := P.
(*           hbbK2 without its debug branch, tried first on the header-byte goals *)
Ltac hbbK2s := hnormK;
  do 2 (try lazymatch goal with |- _ = hdrG _ (?h _) _ => is_const h; unfold h end);
  try unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_hdr.hflags;
  do 6 (try match goal with
    | |- context [if ?a <? ?b then _ else _] => first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia | destruct (Z.ltb_spec a b)]
    | |- context [if ?a =? ?b then _ else _] => first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia | destruct (Z.eqb_spec a b)]
    end);
  first [ (vm_compute; reflexivity) | (exfalso; lia) ].
Section HDRG4G.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma hdr_c_b4G : forall (Q : machine_state -> Prop) (XH X3 : deflate_state)
    (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z19 z28 z29 z30 z31 : word) (mm : mem),
  XH = hdr_fin X3 -> ds_lit_bufsize X3 = LB ->
  0 <= cs_avail_out (ds_strm X3) < 2^31 ->
  fp_ok XH -> ds_status (flush_pending XH) = 113 -> 0 <= ds_pending (flush_pending XH) < 2^64 ->
  Box (length (cs_out_rev (ds_strm (flush_pending XH))) <= length rest0)%nat ->
  (ds_pending (flush_pending XH) <> 0 -> DKLG3 L WS HS LB flush rest0 lo r F fc me Q (flush_pending XH)) ->
  (ds_pending (flush_pending XH) = 0 -> DKG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) (flush_pending XH)) ->
  DINVG L WS HS LB rest0 lo r me X3 mm ->
  evt usegs Q (MS (deflR3 L flush r z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z19 z28 z29 z30 z31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0x22c)%Z)) fc None mm (seg_rom usegs)).
Proof using All.
  intros Q XH X3 z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z19 z28 z29 z30 z31 mm EH3 LBS3 RAO FPOK STF RPF ROOMF KL K90
    (DR3 & SZ3 & DOUT3 & ROOM3 & FR3 & STK3 & MU3 & WM3 & MI3).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  destruct DR3 as [ZS3 ST3]. destruct ST3 as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS3 LAY3 GEO3].
  pose proof SZ3 as (SZ3w & SZ3h & SZ3l). pose proof (geoG_ranges _ GEO3) as (Rgw3 & Rgh3 & Rgl3).
  open_zs ZS3. open_A GA.
  unfold deflR3. unfold defl_frame in FR3. unfold defl_WG in MU3.
  pose proof (munch_refl [(lo, bv_unsigned (r_sp r) + -64); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] mm) as MUf. pose proof (wmono_refl usegs mm) as WMf.
  hwalkS.
  assert (ESP0 : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  (* mmap-port 1.4: deflate()'s stack fact ends at sp - 56; the calls take lo .. sp - 64, the slot rides across them *)
  pose proof (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK3 ltac:(lia))) as STKL0.
  pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK3 ltac:(lia))) as STKB0.
  clear STK3.
  call (adler32_null_spec lo).
  all: try (rewrite ?ESP0; first [lia | eassumption | (unfold ADLER32_FRAME; lia)]).
  hwalkS.
  lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ ?m _) => first [hstop pc | fail 100 "B2PC" pc m R] | |- ?g => fail 100 "B2G" g end.
  name_mem mC. tr_groupsG MUf WMf.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (DRH : DREPG mC L XH).
  { rewrite EH3. unfold hdr_fin. split.
    - dsred. do 4 eexists. unfold zs_call_cells, zs_priv_cells, adler32_init. cbn [app]. dsred. close_cells ZS3.
    - constructor; [do 5 eexists; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS3 | exact LAY3| exact GEO3]. }
  assert (SZH : dszG XH WS HS LB) by (rewrite EH3; exact SZ3).
  assert (DOH : dout mC L rest0 (ds_strm XH)).
  { rewrite EH3. unfold hdr_fin. dsred. apply (dout_munch _ mm mC L rest0 _ DOUT3 ROOM3 MUf WMf); cbn [disjoint_from]; slia. }
  clear ZS3 GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
  call (flush_pending_specG HTFB L WS HS LB XH rest0 (zlength inp) lo).
  1:{ exact DRH. } 1:{ exact SZH. } 1:{ exact DOH. } 1:{ eassumption. } 1:{ first [eassumption | rewrite ESP; eassumption | (rewrite ?ESP; match goal with H : stk _ _ _ _ |- _ => rewrite ?ESP in H; exact H end)
             | lazymatch goal with |- ?g => match goal with H : stk _ _ _ _ |- _ => let t := type of H in fail 100 "STKG" g "HYP" t end end
             | lazymatch goal with |- ?g => fail 100 "STKG0" g end ]. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
  1:{ exact IO. } 1:{ exact FPOK. } 1:{ rewrite EH3. unfold hdr_fin. dsred. exact RAO. }
  1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
  name_mem mD.
  lazymatch goal with H : stk usegs mD lo _ |- _ => rename H into STKF end. rewrite ESP in STKF.
  lazymatch goal with H : DREPG mD L _ |- _ => rename H into DRF end.
  lazymatch goal with H : dszG (flush_pending _) _ _ _ |- _ => rename H into SZF end.
  lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
  assert (DIF : DINVG L WS HS LB rest0 lo r me (flush_pending XH) mD).
  { split; [exact DRF|]. split; [exact SZF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [eassumption|].
    split; [first [exact STKF | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKF STKB0 ltac:(lia))]|]. split; [eassumption|]. split; [eassumption| eassumption]. }
  destruct DRF as [ZSF STF']. open_zs ZSF. destruct STF' as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
  assert (RSTF : - 2^31 <= ds_status (flush_pending XH) < 2^31) by lia.
  hwalkS.
  all: first [ lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => hstop pc end | lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => fail 100 "B3PC" pc R end ].
  all: first [ unfold DKLG3, DKG3, deflR3 in KL; eapply (KL ltac:(lia)); exact DIF
             | unfold DKG3, deflR3 in K90; eapply (K90 ltac:(lia)); exact DIF
             | lazymatch goal with |- ?g => fail 100 "B4TAIL" g end ].
Qed.

Lemma hdr_tailG4 : forall (Q : machine_state -> Prop) (X1 XH : deflate_state)
    (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z19 z28 z29 z30 z31 : word) (mB : mem),
  XH = hdr_fin (if ds_strstart X1 =? 0 then X1 else put_adler X1) ->
  0 <= ds_strstart X1 < 2^31 -> 0 <= ds_pending X1 -> ds_pending X1 + 4 <= 4 * LB -> ds_lit_bufsize X1 = LB ->
  0 <= cs_adler (ds_strm X1) < 2^64 -> 0 <= cs_avail_out (ds_strm X1) < 2^31 ->
  fp_ok XH -> ds_status (flush_pending XH) = 113 -> 0 <= ds_pending (flush_pending XH) < 2^64 ->
  Box (length (cs_out_rev (ds_strm (flush_pending XH))) <= length rest0)%nat ->
  (ds_pending (flush_pending XH) <> 0 -> DKLG3 L WS HS LB flush rest0 lo r F fc me Q (flush_pending XH)) ->
  (ds_pending (flush_pending XH) = 0 -> DKG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) (flush_pending XH)) ->
  DINVG L WS HS LB rest0 lo r me X1 mB ->
  evt usegs Q (MS (deflR3 L flush r z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z19 z28 z29 z30 z31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0x204)%Z)) fc None mB (seg_rom usegs)).
Proof using All.
  intros Q X1 XH z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z19 z28 z29 z30 z31 mB EXH RSS RP0 RP4 LBS RAD RAO FPOK STF RPF ROOMF KL K90 DI.
  pose proof DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  pose proof CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  pose proof DR as DR0.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_zs ZS. open_A GA. open_pendG Gpend. pose proof (lng_pend _ LENS) as Lpend.
  unfold defl_frame in FR. unfold defl_WG in MU.
  destruct (Z.eq_dec (ds_strstart X1) 0) as [SS0|SSN].
  - rewrite (proj2 (Z.eqb_eq _ _) SS0) in EXH.
    unfold deflR3. hwalkT.
      first [ eapply (hdr_c_b4G Q XH X1) | lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => fail 100 "T1PC" pc R end ]; [exact EXH| exact LBS| exact RAO| exact FPOK| exact STF| exact RPF| exact ROOMF| exact KL| exact K90| exact DI].
  - rewrite (proj2 (Z.eqb_neq _ _) SSN) in EXH.
    unfold deflR3. hwalkT.
      assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * LB)] mB) as MUf. pose proof (wmono_refl usegs mB) as WMf.
    call (putShortMSB_specG L WS HS LB X1 (wrap32 (Z.shiftr (cs_adler (ds_strm X1)) 16)) _ lo).
    all: lazymatch goal with |- _ = Z_to_bv _ _ => reflexivity | _ => idtac end.
      1:{ exact DR0. } 1:{ exact SZ. } 1:{ eassumption. } 1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ rewrite ESP. lia. }
    1:{ lia. } 1:{ lia. } 1:{ apply wrap32_range. } 1:{ first [reflexivity | (rewrite swrap32_mod32, ?Z.add_0_r; unfold wrap32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; reflexivity) | (unfold wrap32; reflexivity) | (unfold wrap32; rewrite ?Z.mod_mod by lia; reflexivity) | lazymatch goal with |- ?g => fail 100 "MODG1" g end]. }
    name_mem mP1.
    lazymatch goal with H : DREPG mP1 L _ |- _ => rename H into DRP1 end.
    lazymatch goal with H : dszG (putShortMSB _ _) _ _ _ |- _ => rename H into SZP1 end.
    rd_lo2 ZS 96%nat.
    hwalkT.
    lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ ?m _) => first [hstopT pc | fail 100 "T4PC" pc R] | |- ?g => fail 100 "T4G" g end.
      call (putShortMSB_specG L WS HS LB (putShortMSB X1 (wrap32 (Z.shiftr (cs_adler (ds_strm X1)) 16))) (Z.land (cs_adler (ds_strm X1)) 65535) _ lo).
    all: lazymatch goal with |- _ = Z_to_bv _ _ => reflexivity | _ => idtac end.
      1:{ exact DRP1. } 1:{ exact SZP1. } 1:{ eassumption. } 1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ rewrite ESP. lia. }
    1:{ unfold putShortMSB, put_byte; dsred; lia. } 1:{ unfold putShortMSB, put_byte; dsred; lia. }
    1:{ (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound (cs_adler (ds_strm X1)) (2^16) ltac:(lia)); lia). } 1:{ first [reflexivity | (rewrite unsigned_lit by lia; change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; pose proof (Z.mod_pos_bound (cs_adler (ds_strm X1)) (2^16) ltac:(lia)); lia) | (rewrite ?swrap32_mod32, ?Z.add_0_r; apply Z.mod_small; (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound (cs_adler (ds_strm X1)) (2^16) ltac:(lia)); lia)) | (apply Z.mod_small; (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound (cs_adler (ds_strm X1)) (2^16) ltac:(lia)); lia)) | lazymatch goal with |- ?g => fail 100 "MODG2" g end]. }
    name_mem mP2.
    lazymatch goal with H : DREPG mP2 L _ |- _ => rename H into DRP2 end.
    lazymatch goal with H : dszG (putShortMSB _ _) _ _ _ |- _ => rename H into SZP2 end.
    hwalkT.
      eapply (hdr_c_b4G Q XH (put_adler X1)); [exact EXH| unfold put_adler, putShortMSB, put_byte; dsred; exact LBS| unfold put_adler, putShortMSB, put_byte; dsred; exact RAO| exact FPOK| exact STF| exact RPF| exact ROOMF| exact KL| exact K90|].
    split; [exact DRP2|]. split; [exact SZP2|].
    split; [unfold put_adler, putShortMSB, put_byte; dsred; apply (dout_munch _ mB mP2 L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
    split; [unfold put_adler, putShortMSB, put_byte; dsred; exact ROOM|].
    split; [first [exact FR | eassumption]|]. split; [first [exact STK | eassumption]|]. split; [first [exact MU | eassumption]|]. split; [first [exact WM | eassumption]| first [exact MI | eassumption]].
Qed.

Lemma defl_hdrg4G : forall (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 1 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= 4 * LB -> ds_lit_bufsize X = LB ->
  0 <= cs_adler (ds_strm X) < 2^64 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (zhdr_st X) -> ds_status (flush_pending (zhdr_st X)) = 113 -> 0 <= ds_pending (flush_pending (zhdr_st X)) < 2^64 ->
  Box (length (cs_out_rev (ds_strm (flush_pending (zhdr_st X)))) <= length rest0)%nat ->
  (ds_pending (flush_pending (zhdr_st X)) <> 0 -> DKLG3 L WS HS LB flush rest0 lo r F fc me Q (flush_pending (zhdr_st X))) ->
  (ds_pending (flush_pending (zhdr_st X)) = 0 -> DKG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) (flush_pending (zhdr_st X))) ->
  DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0x174)%Z) X.
Proof using All.
  intros Q X WR WB LV SG RSS RP0 RP6 LBS RAD RAO FPOK STF RPF ROOMF KL K90.
  unfold DKSG3. intros y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 m' (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  pose proof DR as DR0.
  assert (EXH : zhdr_st X = hdr_fin (if ds_strstart (putShortMSB X (hdrG (ds_w_bits X) (hflags4 X) (negb (ds_strstart X =? 0)))) =? 0
                                     then putShortMSB X (hdrG (ds_w_bits X) (hflags4 X) (negb (ds_strstart X =? 0)))
                                     else put_adler (putShortMSB X (hdrG (ds_w_bits X) (hflags4 X) (negb (ds_strstart X =? 0)))))).
  { rewrite (zhdr_eqgH X SG). change (ds_strstart (putShortMSB X ?h)) with (ds_strstart X). destruct (ds_strstart X =? 0); reflexivity. }
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * LB)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof (zhdr_eqgG X SG) as EH. cbv zeta in EH.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_zs ZS. open_A GA. open_pendG Gpend. pose proof (lng_pend _ LENS) as Lpend.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  unfold deflR3. unfold defl_frame in FR. unfold defl_WG in MU.
  assert (AL : Z.land (dl_As L) 7 = 0) by (pose proof (lgo_s _ _ _ _ LAY) as BO; unfold blk_ok in BO; change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  assert (RW : - 2^31 <= ds_wrap X < 2^31) by lia. assert (RWB : - 2^31 <= ds_w_bits X < 2^31) by lia.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (W7 : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
               \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia.
  let T := type of W7 in change (r5hid T) in W7.
  hwalkB.
  all: lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => first [ hstop pc | lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => fail 100 "PCX" pc "REGS" R end ] end.
  all: call (putShortMSB_specG L WS HS LB X (hdrG (ds_w_bits X) (hflags4 X) (negb (ds_strstart X =? 0))) _ lo).
  all: lazymatch goal with |- _ = Z_to_bv _ _ => reflexivity | _ => idtac end.
  all: lazymatch goal with
       | |- DREPG _ _ _ => exact DR0
       | |- dszG _ _ _ _ => exact SZ
       | |- mem_inv _ _ => eassumption
       | |- dlay_belowG _ _ _ _ _ _ => rewrite ESP; unfold dlay_belowG; lia
       | |- _ <= bv_unsigned _ => rewrite ESP; lia
       | |- 0 <= ds_pending _ => lia
       | |- ds_pending _ + 2 <= _ => lia
       | |- 0 <= hdrG _ _ _ < 2^32 => apply hdrG_range; [lia| pose proof (hflags4_range X); lia]
       | |- _ mod 2^32 = hdrG _ _ _ => hcase X W7; first [ hbbK2s | vm_compute; reflexivity | (unfold hdrG, Z_DEFLATED, PRESET_DICT; rewrite ?unsigned_lit by lia; vm_compute; reflexivity) | hbbK2 | hbbK | lazymatch goal with |- ?g => fail 100 "BBMOD" g end ]
       | |- evt _ _ _ => idtac
       | |- ?g => fail 100 "SIDE" g
       end.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => lazymatch goal with H : DREPG mm L _ |- _ => rename H into DRP end end.
  all: lazymatch goal with H : dszG (putShortMSB _ _) _ _ _ |- _ => rename H into SZP end.
  all: eapply (hdr_tailG4 Q (putShortMSB X (hdrG (ds_w_bits X) (hflags4 X) (negb (ds_strstart X =? 0)))) (zhdr_st X)).
  all: first [ exact EXH | exact FPOK | exact STF | exact RPF | exact ROOMF | exact KL | exact K90
             | (unfold putShortMSB, put_byte; dsred; first [exact LBS | exact RAD | exact RAO | lia])
             | (split; [exact DRP|]; split; [exact SZP|];
                split; [unfold putShortMSB, put_byte; dsred; first [ (eapply dout_munch; [eassumption|eassumption|eassumption|eassumption|cbn [disjoint_from]; slia]) | lazymatch goal with |- ?g => fail 100 "DOUTG" g end ]|];
                split; [unfold putShortMSB, put_byte; dsred; exact ROOM|];
                split; [eassumption|]; split; [first [eassumption | rewrite ?ESP in *; eassumption]|]; split; [eassumption|]; split; [eassumption| eassumption])
             | lazymatch goal with |- ?g => fail 100 "TAILG" g end ].
  Unshelve.
  all: lazymatch goal with |- ?g => fail 100 "SHELVED" g end.
Qed.
End HDRG4G.
