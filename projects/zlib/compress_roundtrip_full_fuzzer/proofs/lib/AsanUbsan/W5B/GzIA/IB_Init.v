(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              (       , RT-both carry share): W5B/GzIA/IB_Init.v from live:BOBGzIB/IB_Init.v, source md5                                  *)
(* B14 combined 1.4 edition (            ,           , DEV;                   ; the (B) ruling, as ASan 1.4's IA_Init
   (          s8a)): not ported: ii_w1, ii_w2 (gzio's inflateInit2_ walks over the 1.3.1 code; no citer at 1.4; the
   1.3.1 text keeps them).  Their round-trip 1.4 forms are GzIA/IB_InitR's ii_w1R / ii_w2aR / ii_w2bR.  Every other
   name is kept.  IB_IINIT_RA1 is the 1.4 return of inflateInit2_'s ZALLOC call,         (1.3.1:        ).  The
   zcalloc / zcfree GOT slots (IB_GOT_ZC) are gone at 1.4, as at ASan 1.4 (pc-relative); the definition stays for
   IB_InitT's dead [ib_got_zc]. *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * GzIB.IB_Init: inflateInit2_(strm, 31, "1.3.1", 112) on gzio_fuzzer's both image, the walks (B5; GzIA.IA_Init's
    twin, lps-gzio-model           )

    gz_look zeroes zalloc / zfree / opaque and calls inflateInit2_ (       , 180 instructions).  On the both image
    inflateInit2_ is its own function and calls inflateReset2 (       ), its own function too, which tail-calls
    inflateReset (       ); the ASan image inlines inflateReset2 instead (GzIA.IA_Init).  The checks are the ASan
    build's plus UBSan's alignment checks of the stream and of the new state ([S mod 8 = 0], [A mod 8 = 0]).  The
    stream lies in a live chunk (gzio's gz_state [(Sg, ng)]): every shadow check of it reads through [ART] and that
    chunk.
    - [ii_w1]: the entry to malloc's entry (through zcalloc's tail call): the version and stream_size checks, msg,
      zalloc := zcalloc, opaque, zfree := zcfree; the call's return address        ;
    - [ii_w2]: malloc's return to inflateReset2's entry (state, state->strm, window, mode).
    IB_Reset2 walks inflateReset2, IB_Reset inflateReset; IB_InitT has the return and the theorem. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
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
  Core.P.Z_drep Asan.P.Z_dinit_kit Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview Asan.A.ZG_drep
  Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dresetA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Notation wz := (Z_to_bv 64).

Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ib_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.

(** UBSan's alignment check's branch ([andi rX, p, 7; bnez rX, trap]): B/Z_dresetA's [brF], the low bits read as a
    remainder ([IB_Kit.ib_land7]), the trap side closed from a [p mod 8 = 0] fact in the context. *)
Ltac ubrF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia;
  rewrite ?ib_land7 in K; [exfalso; lia | clear K].

(** gzio-both's addresses: inflateInit2_, the return from its zalloc call, the "1.3.1" gz_look passes (.str.7), and the
    GOT slots of zcalloc / zcfree (B/Zg_dinitGA's got_lib_cells at        , its entries 3 and 4) *)
Definition IB_INFLATE_INIT2 : Z := 0xa078c.
Definition IB_IINIT_RA1 : Z := 0xa08c8.
Definition IB_ZVERSION : Z := 0x21100.
Definition IB_GOT_ZC : Z := 0xc1680.
Definition ib_got_cells : list cell := [C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE)].

(** the stream's 112 bytes as gz_look hands them over (zalloc / zfree / opaque NULL) and after inflateInit2_'s
    first stores (msg NULL, zalloc / zfree := zcalloc / zcfree, opaque NULL) *)
Definition ib_strm0 (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest].
Definition ib_strm1 (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 24 jrest].

(** inflateInit2_'s 80-byte frame: the 10 registers it saves *)
Definition ib_saved (s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition ib_strm2 (ni ai ti no ao to : Z) (p1 p2 : list byte) (A : Z) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 24 jrest].

(** the inflate state's first 152 bytes, cut at the ASan code's stores (every int field its own cell: tier 1's
    ZG_irep isA_cells layout) *)
Definition ib_cellsA (v0 v8 v12 v16 v20 v24 v28 v32 v40 v48 v56 v60 v64 v68 v72 v80 v88 v92 v96 v100 v104 v112
    v120 v124 v128 v132 v136 v140 v144 : word) : list cell :=
  [C8 v0; C4 v8; C4 v12; C4 v16; C4 v20; C4 v24; C4 v28; C8 v32; C8 v40; C8 v48; C4 v56; C4 v60; C4 v64; C4 v68;
   C8 v72; C8 v80; C4 v88; C4 v92; C4 v96; C4 v100; C8 v104; C8 v112; C4 v120; C4 v124; C4 v128; C4 v132; C4 v136;
   C4 v140; C8 v144].

(** the state's last 16 bytes: sane, back, was, padding *)
Definition ib_tailA (v7144 v7148 vwas : word) (padT : list byte) : list cell := [C4 v7144; C4 v7148; C4 vwas; CB 4 padT].


(** GzI.GiCalls' cutting kit ([cfirstn] / [cskipn], the byte-list lemmas, [gi_cb8] / [gi_cb4] / [cb_conv]) over any
    segment list (GiCalls itself sits on plain's malloc kit) *)
Fixpoint ib_cfirstn (n : nat) (l : list cell) : list cell :=
  match n, l with O, _ => [] | S n', c :: l' => c :: ib_cfirstn n' l' | S _, [] => [] end.
Fixpoint ib_cskipn (n : nat) (l : list cell) : list cell :=
  match n, l with O, _ => l | S n', _ :: l' => ib_cskipn n' l' | S _, [] => [] end.
Lemma ib_cfirstn_cskipn : forall n l, ib_cfirstn n l ++ ib_cskipn n l = l.
Proof. induction n as [|n IH]; intros [|c l]; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Lemma ib_bytes_le_to_Z_range : forall bs : list byte, (0 <= bytes_le_to_Z bs < 2^(8 * Z.of_nat (length bs)))%Z.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z length]; [cbn; lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  assert (Hs : (0 <= Z.shiftl (bytes_le_to_Z bs) 8)%Z) by (apply Z.shiftl_nonneg; lia).
  split. { apply Z.lor_nonneg. lia. }
  pose proof (Z.add_lor_land (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as E.
  pose proof (Z.land_nonneg (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as L.
  rewrite Z.shiftl_mul_pow2 in * by lia.
  replace (2 ^ (8 * Z.of_nat (S (length bs))))%Z with (2^8 * 2 ^ (8 * Z.of_nat (length bs)))%Z.
  2:{ rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  nia.
Qed.

Lemma ib_Z_to_le_bytes_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  pose proof (ib_bytes_le_to_Z_range bs) as HR.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?z) with (z mod 2^8)%Z.
    rewrite <- Z.land_ones by lia. rewrite Z.land_lor_distr_l.
    replace (Z.land (Z.shiftl (bytes_le_to_Z bs) 8) (Z.ones 8)) with 0%Z.
    2:{ symmetry. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
        destruct (Z.ltb_spec0 i 8).
        - rewrite Z.shiftl_spec_low by lia. reflexivity.
        - rewrite Z.ones_spec_high by lia. apply andb_false_r. }
    rewrite Z.lor_0_r, Z.land_ones by lia. apply Z.mod_small. lia.
  - rewrite Z.shiftr_lor, Z.shiftr_shiftl_l, Z.sub_diag, Z.shiftl_0_r by lia.
    rewrite (Z.shiftr_div_pow2 _ 8), Z.div_small by lia.
    rewrite Z.lor_0_l. exact IH.
Qed.

Lemma ib_le8_bytes : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (ib_bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8)) with (2^64) in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply ib_Z_to_le_bytes_to_Z.
Qed.
Lemma ib_le4_bytes : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le4, le_bytes_to_word.
  pose proof (ib_bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 4)) with (2^32) in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply ib_Z_to_le_bytes_to_Z.
Qed.

Lemma ib_cb8 : forall segs (m : mem) A pre post bs, rw_cells segs m A (pre ++ CB 8 bs :: post) ->
  rw_cells segs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros segs m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite ib_le8_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
Lemma ib_cb4 : forall segs (m : mem) A pre post bs, rw_cells segs m A (pre ++ CB 4 bs :: post) ->
  rw_cells segs m A (pre ++ C4 (le_bytes_to_word bs) :: post).
Proof.
  intros segs m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite ib_le4_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Ltac ib_cb_conv H k :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbv [ib_cfirstn] in (ib_cfirstn k cs) in
    let rest := eval cbv [ib_cskipn] in (ib_cskipn k cs) in
    lazymatch rest with
    | CB 8 ?b :: ?post =>
        let E := fresh in
        assert (E : cs = pre ++ CB 8 b :: post) by reflexivity; rewrite E in H; clear E;
        apply (ib_cb8 segs m A pre post b) in H; cbn [app] in H
    | CB 4 ?b :: ?post =>
        let E := fresh in
        assert (E : cs = pre ++ CB 4 b :: post) by reflexivity; rewrite E in H; clear E;
        apply (ib_cb4 segs m A pre post b) in H; cbn [app] in H
    end
  end.

(** a fresh 7160-byte block, cut into [ib_cellsA] and [ib_tailA] *)
Lemma ib_recast : forall (m : mem) A (junk : list byte),
  rw_cells bosegs m A [CB (Z.to_nat 7160) junk] ->
  exists v0 v8 v12 v16 v20 v24 v28 v32 v40 v48 v56 v60 v64 v68 v72 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132
         v136 v140 v144 v7144 v7148 vwas padT,
    rw_cells bosegs m A (ib_cellsA v0 v8 v12 v16 v20 v24 v28 v32 v40 v48 v56 v60 v64 v68 v72 v80 v88 v92 v96 v100 v104 v112
                          v120 v124 v128 v132 v136 v140 v144)
    /\ rw_cells bosegs m (A + 7144) (ib_tailA v7144 v7148 vwas padT).
Proof.
  intros m A junk H.
  apply (rw_cells_split_CB bosegs m A [] (Z.to_nat 7160) junk []
           [8;4;4;4;4;4;4;8;8;8;4;4;4;4;8;8;4;4;4;4;8;8;4;4;4;4;4;4;8;6992;4;4;4;4]%nat) in H; [|reflexivity].
  cbn [app mk_CB_cells] in H.
  ib_cb_conv H 0%nat. ib_cb_conv H 1%nat. ib_cb_conv H 2%nat. ib_cb_conv H 3%nat. ib_cb_conv H 4%nat. ib_cb_conv H 5%nat.
  ib_cb_conv H 6%nat. ib_cb_conv H 7%nat. ib_cb_conv H 8%nat. ib_cb_conv H 9%nat. ib_cb_conv H 10%nat. ib_cb_conv H 11%nat.
  ib_cb_conv H 12%nat. ib_cb_conv H 13%nat. ib_cb_conv H 14%nat. ib_cb_conv H 15%nat. ib_cb_conv H 16%nat. ib_cb_conv H 17%nat.
  ib_cb_conv H 18%nat. ib_cb_conv H 19%nat. ib_cb_conv H 20%nat. ib_cb_conv H 21%nat. ib_cb_conv H 22%nat. ib_cb_conv H 23%nat.
  ib_cb_conv H 24%nat. ib_cb_conv H 25%nat. ib_cb_conv H 26%nat. ib_cb_conv H 27%nat. ib_cb_conv H 28%nat.
  ib_cb_conv H 30%nat. ib_cb_conv H 31%nat. ib_cb_conv H 32%nat.
  rewrite <- (ib_cfirstn_cskipn 29) in H. apply rw_cells_app in H. destruct H as [H1 H2].
  cbv [ib_cfirstn ib_cskipn] in H1, H2.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2.
  rewrite <- (ib_cfirstn_cskipn 1) in H2. apply rw_cells_app in H2. destruct H2 as [_ H3].
  cbv [ib_cfirstn ib_cskipn] in H3.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H3.
  replace (A + 152 + 6992) with (A + 7144) in H3 by lia.
  exn_33. split; [unfold ib_cellsA; exact H1| unfold ib_tailA; exact H3].
Qed.

