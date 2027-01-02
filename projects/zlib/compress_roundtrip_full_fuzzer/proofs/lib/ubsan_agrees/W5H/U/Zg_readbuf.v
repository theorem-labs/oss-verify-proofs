(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(** * W5H.U.Zg_readbuf — the wrap-2 (W5G) twin of W5V.U.Zg_readbuf on the UBSan round-trip image: only the items W5G's change reaches (               ); statements = the W5G merge onto the U base, proofs DEV STUB units (                  ,          ).  NEW. *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)

(* W5V (                  , the UBSan bridge): copy of                    md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_readbuf.v, source md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit Zg_sto_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_readbuf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel AdlerModel RefDeflStored1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_readbuf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
(* gfrz-c1 (              ): the RT image's crc32 contract, PROVED (frz-w29's GzUW port); Required, not Imported,
   so its names do not shadow this file's: call OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top.crc32_specU *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW Require UCrc_kit UCrc_top.
(*                     the G-lineage form (Z_dkitG's own slia body, fully qualified, as        's g4-sliaG): this
   text's wrap-2 walk read_buf_win_specGw needs the G separations; with the Z_dkit-only form the memcpy call's frame
   transport could not show the state block apart from the window and dropped it. *)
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

(* [14]                         (          s2): the 1.4 W5V/U/Zg_readbuf (zl14lu lineage) states the adler32 call as
   [adler32_callU] (sp as a Z, the length word as a premise, post [adler32_postU]); this text's walks call the 1.3.1
   form [adler32_call] (sp as a word, post [adler32_postS]).  The 1.3.1 form, proved here from the 1.4 one. *)
Lemma adler32_call : adler32_stmt -> forall (adler B lo : Z) (d : list byte)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at usegs m B d -> mem_inv usegs m ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
    (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
    evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_spec adler B d) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_ADLER32) fc None m (seg_rom usegs)).
Proof.
  intros HADL adler B lo d ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    H1 H2 H3 H4 HB HMI HSTK HLO HSP HSEP.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (Esp : wz (bv_unsigned sp) = sp) by apply Z_to_bv_bv_unsigned.
  pose proof (adler32_callU HADL adler B lo d ra (bv_unsigned sp) gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 F fc m (wz (Z.of_nat (length d))) eq_refl ltac:(lia)
                H1 H2 H3 H4 HB HMI HSTK HLO HSP HSEP) as E.
  rewrite Esp in E.
  eapply evt_mono; [exact E|].
  intros ms' HP. unfold adler32_postU in HP.
  destruct HP as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & mm & Ems & MU & WM & MI & ST).
  rewrite Esp in Ems. unfold adler32_postS.
  exists q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, mm.
  split; [exact Ems|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

Definition rbo_zs (L : dlay) (X : deflate_state) (l : list Z) (n : Z) (p1 p2 p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (dl_NI L + (cs_next_in (ds_strm X) + n))); C4 (wz (cs_avail_in (ds_strm X) - n)); CB 4 p1;
   C8 (wz (wrap64 (cs_total_in (ds_strm X) + n)));
   C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 p2;
   C8 (wz (cs_total_out (ds_strm X)));
   C8 (wz (msg_ptr (cs_msg (ds_strm X)))); C8 (wz (dl_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
   C4 (wz (cs_data_type (ds_strm X))); CB 4 p3; C8 (wz (rbn_adler X l)); C8 resv].

Definition read_buf_out_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (X : deflate_state) (more : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    let n := rb_len X more in
    let l := arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ (exists p1 p2 p3 resv, rw_cells usegs m' (dl_S L) (if n =? 0 then zs_call_cells L (ds_strm X) p1 p2 p3 resv else rbo_zs L X l n p1 p2 p3 resv))
    /\ DST m' L X /\ din m' L inp
    /\ dout m' L rest0 (if n =? 0 then ds_strm X else cs_emit (ds_strm X) l).

(** ** read_buf into the window at EVERY wrap (                         , batch gfrz-c1;        's G206 / G207 asks)

    W5V's [read_buf_win_spec] takes [ds_wrap X <> 2].  At wrap 2 the UBSan read_buf calls crc32(strm->adler, buf,
    len) (the RT image's crc32        , a zero-extend and a jump to crc32_z        ): that contract is PROVED,
    [W5W.GzUW.UCrc_top.crc32_specU : UCrc_kit.crc32_stmtU] (GzUW's UCrc moved to RtImageU, frz-w29), so it is
    called, not assumed.  Its [0 <= crc < 2^64] is met at [cs_adler mod 2^64]: [crc32_upd] reads the low 32 bits only
    (UCrc_kit [crc_pre_same]).  Donor for both units: old-U U/Zg_readbuf.read_buf_win_spec, a proved tactic text that
    walks the wrap-2 arm through [HCRC : crc32_stmtU] on gzio's UBSan link (read_buf code-identical up to relocation,
    delta 0x1c20;                 ).
    - [read_buf_win_specw]: W5V's statement without [ds_wrap X <> 2] (65536 window, DREP);
    - [read_buf_win_specGw]: the same at every geometry (DREPG + dszG, window [2 * WS], footprint [2 * WS]). *)

Definition read_buf_win_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (WS : Z) (X : deflate_state) (off more : Z) (inp : list Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (snd (read_buf X (RB_window off) more))) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_Aw L, dl_Aw L + 2 * WS)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ DREPG m' L (fst (read_buf X (RB_window off) more)) /\ din m' L inp.

Lemma crc32_upd_mod64 : forall c bs, crc32_upd (c mod 2^64) bs = crc32_upd c bs.
Proof.
  intros c bs. unfold crc32_upd. f_equal. unfold wrap32.
  apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.lt_ge_cases n 32) as [Hl|Hg].
  - rewrite (Z.mod_pow2_bits_low c 64 n) by lia. reflexivity.
  - assert (Z.testbit 4294967295 n = false) as ->.
    { replace 4294967295 with (Z.ones 32) by reflexivity. rewrite Z.ones_spec_high by lia. reflexivity. }
    rewrite !Bool.andb_false_r. reflexivity.
Qed.

Lemma map_unsigned_zb8' : forall l, Forall (fun b => 0 <= b < 256) l -> map (fun b : byte => bv_unsigned b) (zb8 l) = l.
Proof.
  intros l H. unfold zb8. induction H as [|c l Hc H IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia.
Qed.

Ltac din_W_sep2 IO BEL LO :=
  let JB := fresh "JB" in pose proof BEL as JB; unfold dlay_below in JB;
  let J0 := fresh "J" in pose proof (io_ni _ _ _ _ IO) as J0;
  let J1 := fresh "J" in pose proof (io_is _ _ _ _ IO) as J1; let J2 := fresh "J" in pose proof (io_iw _ _ _ _ IO) as J2;
  let J3 := fresh "J" in pose proof (io_ip _ _ _ _ IO) as J3; let J4 := fresh "J" in pose proof (io_ih _ _ _ _ IO) as J4;
  let J5 := fresh "J" in pose proof (io_ib _ _ _ _ IO) as J5; let J6 := fresh "J" in pose proof (io_io _ _ _ _ IO) as J6;
  try unfold apart in J1; try unfold apart in J2; try unfold apart in J3; try unfold apart in J4; try unfold apart in J5; try unfold apart in J6; try unfold zlength in J0; try unfold zlength in J1; try unfold zlength in J2; try unfold zlength in J3; try unfold zlength in J4; try unfold zlength in J5; try unfold zlength in J6; repeat split; try (clear - J0; lia); try (clear - J1; lia); try (clear - J2; lia); try (clear - J3; lia); try (clear - J4; lia); try (clear - J5; lia); try (clear - J6; lia); try (let LOt := type of LO in clear - J0 JB LO; lia); match goal with |- ?g => fail 1 "DSEP" g end.

Ltac din_W_sepG IO BEL LO :=
  let JB := fresh "JB" in pose proof BEL as JB; unfold dlay_belowG in JB;
  let J0 := fresh "J" in pose proof (iog_ni _ _ _ _ _ _ _ IO) as J0;
  let J1 := fresh "J" in pose proof (iog_is _ _ _ _ _ _ _ IO) as J1; let J2 := fresh "J" in pose proof (iog_iw _ _ _ _ _ _ _ IO) as J2;
  let J3 := fresh "J" in pose proof (iog_ip _ _ _ _ _ _ _ IO) as J3; let J4 := fresh "J" in pose proof (iog_ih _ _ _ _ _ _ _ IO) as J4;
  let J5 := fresh "J" in pose proof (iog_ib _ _ _ _ _ _ _ IO) as J5; let J6 := fresh "J" in pose proof (iog_io _ _ _ _ _ _ _ IO) as J6;
  try unfold apart in J1; try unfold apart in J2; try unfold apart in J3; try unfold apart in J4; try unfold apart in J5; try unfold apart in J6;
  try unfold zlength in J0; try unfold zlength in J1; try unfold zlength in J2; try unfold zlength in J3; try unfold zlength in J4; try unfold zlength in J5; try unfold zlength in J6;
  repeat split; try (clear - J0; lia); try (clear - J1; lia); try (clear - J2; lia); try (clear - J3; lia); try (clear - J4; lia); try (clear - J5; lia); try (clear - J6; lia);
  try (let LOt := type of LO in clear - J0 JB LO; lia); match goal with |- ?g => fail 1 "DSEPG" g end.

Section RBW.
Hypothesis HADL : adler32_stmt.

Lemma read_buf_win_specw : forall (L : dlay) (X : deflate_state) (inp : list Z) (nout lo more off D : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREP m L X -> din m L inp -> din_tie inp X -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_READBUF_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep L (zlength inp) nout lo ->
  arr_len (ds_window X) = 65536 -> 0 <= off -> 0 <= more < 2^31 -> off + more <= 65536 ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 <= cs_next_in (ds_strm X) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp ->
  0 <= cs_total_in (ds_strm X) < 2^64 ->
  D = dl_Aw L + off ->
  evt usegs (read_buf_win_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L X off more inp lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz D) (wz more) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_READ_BUF) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros DR DIN TIE MI STK LO SP16 BEL IO LW OFF RM OM Wwr Wad1 Wni Wai Winl Wti ED.
  unfold Z_READ_BUF, Z_READBUF_STACK in *. subst D.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY. pose proof BEL as BEL'. below_open BEL'.
  pose proof IO as IO'. io_open IO'.
  pose proof (lo_S _ LAY) as BKS. pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs.
  destruct TIE as [TIE1 TIE2].
  assert (Wib : forall i, 0 <= i < zlength inp -> 0 <= arr_get (arr_of_list inp) i < 256).
  { intros i Hi. unfold zlength in Hi. rewrite arr_get_of_list_nth by lia.
    apply (Forall_nth (fun b => 0 <= b < 256) inp); [exact TIE2| lia]. }
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_Aw L, dl_Aw L + 65536)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf.
  open_DST ST. open_A GA. open_zs ZS.
  carve_frame 48%nat STK.
  do 6 zs.
  gF. zstep. zstep. al8 (dl_S L). gF.
  zstep.
  zs.
  remember (rb_len X more) as n eqn:En.
  pose proof (rb_len_range X more ltac:(lia) ltac:(lia)) as RN. rewrite <- En in RN. destruct RN as (RN1 & RN2 & RN3).
  zs. zstep. join_x9 (wz n) (symaddr (Symbols.Ubsan.s_read_buf + 0x3c)%Z).
  { if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    - apply evt_done. replace n with (cs_avail_in (ds_strm X))
        by (rewrite En; unfold rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia). reflexivity.
    - zstep. apply evt_done. replace n with more
        by (rewrite En; unfold rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia). reflexivity. }
  intros ms' ->.
  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { (* nothing to read *)
    assert (RB0 : read_buf X (RB_window off) more = (X, 0)).
    { unfold read_buf. cbv zeta. replace ((if more <? cs_avail_in (ds_strm X) then more else cs_avail_in (ds_strm X)) =? 0) with true;
        [reflexivity|].
      symmetry. apply Z.eqb_eq. rewrite En in K2. unfold rb_len in K2. exact K2. }
    zstep. do 6 zs. release_frame FR STK (bv_unsigned sp). zs.
    name_mem mE. tr_groups MUf WM.
    apply evt_done. unfold read_buf_win_post. rewrite RB0. cbn [fst snd]. rewrite K2. do 14 eexists. exists mE.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|]. split; [split|].
    - exists zp1, zp2, zp3, zresv. exact ZS.
    - constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt
                   | exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY].
    - unfold din in *. idtac. eapply bytes_at_transport; [exact DIN| exact MUf| cbn [disjoint_from]; rewrite zb8_length; din_W_sep2 IO BEL LO]. }
  assert (Pn : 0 < n) by (destruct (Z.eq_dec n 0) as [E0|E0]; [exfalso; exact (K2 E0)| lia]).
  remember (arr_slice (arr_of_list inp) (cs_next_in (ds_strm X)) n) as l eqn:El.
  assert (Ll : length (zb8 l) = Z.to_nat n) by (rewrite zb8_length, El; apply arr_slice_length').
  assert (Bl : Forall (fun b => 0 <= b < 256) l).
  { rewrite El. apply Forall_forall. intros b Hb. eapply (arr_slice_In (arr_of_list inp) (cs_next_in (ds_strm X)) n b); [| exact Hb].
    intros i Hi. apply Wib. lia. }
  lazymatch type of DIN with din ?m1 _ _ => lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (DIN1 : din mm L inp) by (pose proof (io_iw _ _ _ _ IO) as JW; unfold apart in JW; unfold din in *; idtac; eapply bytes_at_transport;
      [exact DIN| exact MU| cbn [disjoint_from]; rewrite zb8_length; din_W_sep2 IO BEL LO]) end end.
  assert (NHI : dl_NI L + zlength inp < 2^64) by (destruct (io_ni _ _ _ _ IO) as (?&?&?); lia).
  pose proof (din_bytes _ L inp (cs_next_in (ds_strm X)) n DIN1 ltac:(lia) ltac:(lia) ltac:(lia)) as SRC. rewrite <- El in SRC. clear DIN1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    apply (dwin_munch m mm L X [(lo, bv_unsigned sp)]) in Gwin; [| exact MUf| exact WM| cbn [disjoint_from]; slia] end.
  clear MUf. open_win Gwin.
  destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat off) (Z.to_nat n) Gwin ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3). clear Gwin.
  rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
  remember (firstn (Z.to_nat off) (av8 (ds_window X) 65536)) as w1 eqn:Ew1.
  assert (LO1 : Z.of_nat (length w1) = off) by (rewrite Ew1, length_firstn, av8_length; lia).
  remember (skipn (Z.to_nat off + Z.to_nat n) (av8 (ds_window X) 65536)) as w3 eqn:Ew3.
  assert (LO3 : Z.of_nat (length w3) = 65536 - off - n) by (rewrite Ew3, length_skipn, av8_length; lia).
  zs. zs. zs. zs. zs. rewrite ?Z.mod_small by lia. zstep. zstep.
  zstep.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (memcpy_Z (dl_Aw L + off) (dl_NI L + cs_next_in (ds_strm X)) n);
                      [exact SRC| exact Ll| exact O2| zsep| eassumption| lia| lia| pose proof (bytes_at_bound _ _ _ _ SRC); lia]
                    | clear O2 SRC; post_call segs mm ] end.
  name_mem mc.
  pose proof (proj1 (u8arr_of_rw_cells usegs mc _ _ _ PC)) as BY.
  pose proof (u8arr_join3z mc (dl_Aw L) w1 (zb8 l) w3 off n LO1 ltac:(rewrite Ll; lia) O1 PC O3) as WIN.
  clear O1 PC O3 LO1 LO3 POST. subst w1 w3.
  unfold zb8 in WIN. rewrite El in WIN.
  rewrite (av8_blit' (ds_window X) (arr_of_list inp) 65536 off (cs_next_in (ds_strm X)) n) in WIN by lia.
  rewrite arr_blit_upd, <- El in WIN.
  pose proof (arr_len_blit (ds_window X) off (arr_of_list inp) (cs_next_in (ds_strm X)) n) as LNW.
  rewrite arr_blit_upd, <- El, LW in LNW.
  assert (LWF : Z.of_nat (length (av8 (arr_upd (ds_window X) off l) 65536)) = 65536) by (rewrite av8_length; lia).
  zs. gF. zstep. al8 (dl_As L). gF.
  zs. zstep.
  (* the join after strm->adler is stored (       ), from either arm or from neither *)
  assert (KJ : forall (mA : mem) (adl : Z) (v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word),
    adl = rbn_adler X l ->
    rw_cells usegs mA (dl_S L)
      [C8 (wz (dl_NI L + cs_next_in (ds_strm X))); C4 (wz (cs_avail_in (ds_strm X) - n)); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X)));
       C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 zp2;
       C8 (wz (cs_total_out (ds_strm X))); C8 (wz (msg_ptr (cs_msg (ds_strm X)))); C8 (wz (dl_As L));
       C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); C4 (wz (cs_data_type (ds_strm X))); CB 4 zp3; C8 (wz adl); C8 zresv] ->
    rw_cells usegs mA (dl_As L) (dsA_cells L X hA1 hA2 hA3 hA4 hA5) ->
    u8arr usegs mA (dl_Aw L) (av8 (arr_upd (ds_window X) off l) 65536) ->
    rw_cells usegs mA (bv_unsigned sp + -48) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 junk))))); C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk usegs mA lo (bv_unsigned sp + -48) ->
    munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_Aw L, dl_Aw L + 65536)] m mA -> wmono usegs m mA -> mem_inv usegs mA ->
    evt usegs (read_buf_win_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L X off more inp lo m)
      (MS (mkR v1 (wz (bv_unsigned sp + -48)) gp tp v5 v6 v7 (wz (dl_S L)) (wz n) v10 v11 v12 v13 v14 v15 v16 v17
               (wz n) (wz (dl_Aw L + off)) s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31)
          F (wz (symaddr (Symbols.Ubsan.s_read_buf + 0xac)%Z)) fc None mA (seg_rom usegs))).
  { clear ZS GA WIN BY FR STK MU WM LWF. try clear MI0.
    intros mA adl v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 EADL ZS GA WIN FR STK MU WM MI. unfold dsA_cells in GA.
    pose proof (av8_zlength (arr_upd (ds_window X) off l) 65536 ltac:(lia)) as LWF.
    zs. zstep. gF. gF. gF. zs. zstep. zs. zs. zstep.
    do 6 zs. release_frame FR STK (bv_unsigned sp). zs.
    name_mem mB. tr_groups MU WM.
    apply evt_done. unfold read_buf_win_post.
    rewrite (read_buf_eqn_any X off more n En Pn). cbn [fst snd]. rewrite TIE1, <- El.
    do 14 eexists. exists mB.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|]. split; [split|].
    - exists zp1, zp2, zp3, zresv. cbn [ds_strm set_strm]. rewrite rbn_cells, <- EADL. close_cells ZS.
    - constructor.
      + exists hA1, hA2, hA3, hA4, hA5. unfold dsA_cells. dsred. close_cells GA.
      + exact GB. + exact GC. + exact GD. + exact Glt. + exact Gdt. + exact Gbt. + exact Gblc. + exact Gheap. + exact Gdep.
      + unfold dwin. dsred. exact WIN.
      + exact Gprev. + exact Ghead. + exact Gpend.
      + destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
        constructor; dsred; [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9|exact LNW|exact l11|exact l12|exact l13].
      + exact LAY.
    - pose proof (io_iw _ _ _ _ IO) as JW. unfold apart in JW. unfold din in *. idtac.
      eapply bytes_at_transport; [exact DIN| exact MU| cbn [disjoint_from]; rewrite zb8_length; din_W_sep2 IO BEL LO]. }
  zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  - (* wrap 2: strm->adler = crc32(strm->adler, buf, len) *)
    zs. zstep. zstep. zstep.
    assert (E12 : wz n = wz (Z.of_nat (length (zb8 l)))) by (rewrite Ll; f_equal; lia).
    set_x12 (wz (Z.of_nat (length (zb8 l)))) E12. clear E12.
    remember (wz (bv_unsigned sp + -48)) as spw eqn:Espw.
    assert (ESP : bv_unsigned spw = bv_unsigned sp + -48) by (rewrite Espw; apply unsigned_lit; lia).
    assert (EA : wz (cs_adler (ds_strm X) mod 2^64) = wz (cs_adler (ds_strm X)))
      by (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn; rewrite Z.mod_mod by lia; reflexivity).
    rewrite <- EA.
    call (UCrc_top.crc32_specU (cs_adler (ds_strm X) mod 2^64) (dl_Aw L + off) lo (zb8 l)).
    1:{ apply Z.mod_pos_bound; lia. } 1:{ lia. } 1:{ rewrite Ll. lia. } 1:{ rewrite Ll. lia. } 1:{ exact BY. } 1:{ assumption. }
    1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite Ll. lia. }
    lazymatch goal with H : stk usegs _ lo (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK1 end.
    subst spw.
    rewrite (map_unsigned_zb8' l Bl), crc32_upd_mod64.
    zs. name_mem md.
    apply (KJ md (crc32_upd (cs_adler (ds_strm X)) l)); [unfold rbn_adler; rewrite K3; reflexivity
      | exact ZS| exact GA| exact WIN| exact FR| exact STK1| exact MU| exact WM| assumption].
  - zstep. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    + (* wrap 0: no checksum *)
      apply (KJ mc (cs_adler (ds_strm X))); [unfold rbn_adler; replace (ds_wrap X =? 1) with false by (symmetry; apply Z.eqb_neq; exact K4);
          replace (ds_wrap X =? 2) with false by (symmetry; apply Z.eqb_neq; exact K3); reflexivity
        | exact ZS| exact GA| exact WIN| exact FR| exact STK| exact MU| exact WM| assumption].
    + (* wrap 1: strm->adler = adler32(strm->adler, buf, len) *)
      zs. zstep. zstep. zstep.
      assert (E12 : wz n = wz (Z.of_nat (length (zb8 l)))) by (rewrite Ll; f_equal; lia).
      set_x12 (wz (Z.of_nat (length (zb8 l)))) E12. clear E12.
      remember (wz (bv_unsigned sp + -48)) as spw eqn:Espw.
      assert (ESP : bv_unsigned spw = bv_unsigned sp + -48) by (rewrite Espw; apply unsigned_lit; lia).
      call (adler32_call HADL (cs_adler (ds_strm X)) (dl_Aw L + off) lo (zb8 l)).
      1:{ apply Wad1; lia. } 1:{ lia. } 1:{ rewrite Ll. lia. } 1:{ rewrite Ll. lia. } 1:{ exact BY. } 1:{ assumption. }
      1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite Ll. lia. }
      lazymatch goal with H : stk usegs _ lo (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK1 end.
      subst spw.
      replace (adler32_z_spec (cs_adler (ds_strm X)) (dl_Aw L + off) (zb8 l)) with (adler32_upd (cs_adler (ds_strm X)) l)
        by (symmetry; apply adler32_upd_spec; [pose proof (Wad1 ltac:(lia)); lia | lia | exact Bl]).
      zstep. zs. name_mem md.
      apply (KJ md (adler32_upd (cs_adler (ds_strm X)) l)); [unfold rbn_adler; rewrite K4; reflexivity
        | exact ZS| exact GA| exact WIN| exact FR| exact STK1| exact MU| exact WM| assumption].
Qed. (* (donor old-U U/Zg_readbuf.read_buf_win_spec; crc32 by W5W.GzUW.UCrc_top.crc32_specU) *)

Lemma read_buf_win_specGw : forall (L : dlay) (WS HS LB : Z) (X : deflate_state) (inp : list Z) (nout lo more off D : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L X -> dszG X WS HS LB -> din m L inp -> din_tie inp X -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_READBUF_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) nout lo ->
  arr_len (ds_window X) = 2 * WS -> 0 <= off -> 0 <= more < 2^31 -> off + more <= 2 * WS ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 <= cs_next_in (ds_strm X) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp ->
  0 <= cs_total_in (ds_strm X) < 2^64 ->
  D = dl_Aw L + off ->
  evt usegs (read_buf_win_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS X off more inp lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz D) (wz more) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_READ_BUF) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros DR SZ DIN TIE MI STK LO SP16 BEL IO LW OFF RM OM Wwr Wad1 Wni Wai Winl Wti ED.
  unfold Z_READ_BUF, Z_READBUF_STACK in *. subst D.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. open_DSTG ST. destruct SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  pose proof LAY as LAYW. rewrite SZw, SZh, SZl in LAYW. lay_openG LAYW. pose proof BEL as BEL'. below_openG BEL'.
  pose proof IO as IO'. io_openG IO'.
  pose proof (lgo_S _ _ _ _ LAYW) as BKS. pose proof (lgo_s _ _ _ _ LAYW) as BKs. unfold blk_ok in BKs.
  destruct TIE as [TIE1 TIE2].
  assert (Wib : forall i, 0 <= i < zlength inp -> 0 <= arr_get (arr_of_list inp) i < 256).
  { intros i Hi. unfold zlength in Hi. rewrite arr_get_of_list_nth by lia.
    apply (Forall_nth (fun b => 0 <= b < 256) inp); [exact TIE2| lia]. }
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_Aw L, dl_Aw L + (2 * WS))] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf.
  open_A GA. open_zs ZS.
  carve_frame 48%nat STK.
  do 6 zs.
  gF. zstep. zstep. al8 (dl_S L). gF.
  zstep.
  zs.
  remember (rb_len X more) as n eqn:En.
  pose proof (rb_len_range X more ltac:(lia) ltac:(lia)) as RN. rewrite <- En in RN. destruct RN as (RN1 & RN2 & RN3).
  zs. zstep. join_x9 (wz n) (symaddr (Symbols.Ubsan.s_read_buf + 0x3c)%Z).
  { if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    - apply evt_done. replace n with (cs_avail_in (ds_strm X))
        by (rewrite En; unfold rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia). reflexivity.
    - zstep. apply evt_done. replace n with more
        by (rewrite En; unfold rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia). reflexivity. }
  intros ms' ->.
  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { (* nothing to read *)
    assert (RB0 : read_buf X (RB_window off) more = (X, 0)).
    { unfold read_buf. cbv zeta. replace ((if more <? cs_avail_in (ds_strm X) then more else cs_avail_in (ds_strm X)) =? 0) with true;
        [reflexivity|].
      symmetry. apply Z.eqb_eq. rewrite En in K2. unfold rb_len in K2. exact K2. }
    zstep. do 6 zs. release_frame FR STK (bv_unsigned sp). zs.
    name_mem mE. tr_groupsG MUf WM.
    apply evt_done. unfold read_buf_win_postG. rewrite RB0. cbn [fst snd]. rewrite K2. do 14 eexists. exists mE.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|]. split; [split|].
    - exists zp1, zp2, zp3, zresv. exact ZS.
    - constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt
                   | exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY| exact GEO].
    - unfold din in *. idtac. eapply bytes_at_transport; [exact DIN| exact MUf| cbn [disjoint_from]; rewrite zb8_length; din_W_sepG IO BEL LO]. }
  assert (Pn : 0 < n) by (destruct (Z.eq_dec n 0) as [E0|E0]; [exfalso; exact (K2 E0)| lia]).
  remember (arr_slice (arr_of_list inp) (cs_next_in (ds_strm X)) n) as l eqn:El.
  assert (Ll : length (zb8 l) = Z.to_nat n) by (rewrite zb8_length, El; apply arr_slice_length').
  assert (Bl : Forall (fun b => 0 <= b < 256) l).
  { rewrite El. apply Forall_forall. intros b Hb. eapply (arr_slice_In (arr_of_list inp) (cs_next_in (ds_strm X)) n b); [| exact Hb].
    intros i Hi. apply Wib. lia. }
  lazymatch type of DIN with din ?m1 _ _ => lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (DIN1 : din mm L inp) by (pose proof (iog_iw _ _ _ _ _ _ _ IO) as JW; unfold apart in JW; unfold din in *; idtac; eapply bytes_at_transport;
      [exact DIN| exact MU| cbn [disjoint_from]; rewrite zb8_length; din_W_sepG IO BEL LO]) end end.
  assert (NHI : dl_NI L + zlength inp < 2^64) by (destruct (iog_ni _ _ _ _ _ _ _ IO) as (?&?&?); lia).
  pose proof (din_bytes _ L inp (cs_next_in (ds_strm X)) n DIN1 ltac:(lia) ltac:(lia) ltac:(lia)) as SRC. rewrite <- El in SRC. clear DIN1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    apply (dwinG_munch m mm L X [(lo, bv_unsigned sp)]) in Gwin; [| exact MUf| exact WM| lia| cbn [disjoint_from]; slia] end.
  clear MUf. unfold dwinG in Gwin. rewrite SZw in Gwin. pose proof (av8_zlength (ds_window X) (2 * WS) ltac:(lia)) as LWZ.
  destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat off) (Z.to_nat n) Gwin ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3). clear Gwin.
  rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
  remember (firstn (Z.to_nat off) (av8 (ds_window X) (2 * WS))) as w1 eqn:Ew1.
  assert (LO1 : Z.of_nat (length w1) = off) by (rewrite Ew1, length_firstn, av8_length; lia).
  remember (skipn (Z.to_nat off + Z.to_nat n) (av8 (ds_window X) (2 * WS))) as w3 eqn:Ew3.
  assert (LO3 : Z.of_nat (length w3) = (2 * WS) - off - n) by (rewrite Ew3, length_skipn, av8_length; lia).
  zs. zs. zs. zs. zs. rewrite ?Z.mod_small by lia. zstep. zstep.
  zstep.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (memcpy_Z (dl_Aw L + off) (dl_NI L + cs_next_in (ds_strm X)) n);
                      [exact SRC| exact Ll| exact O2| zsepG| eassumption| lia| lia| pose proof (bytes_at_bound _ _ _ _ SRC); lia]
                    | clear O2 SRC; post_call segs mm ] end.
  name_mem mc.
  pose proof (proj1 (u8arr_of_rw_cells usegs mc _ _ _ PC)) as BY.
  pose proof (u8arr_join3z mc (dl_Aw L) w1 (zb8 l) w3 off n LO1 ltac:(rewrite Ll; lia) O1 PC O3) as WIN.
  clear O1 PC O3 LO1 LO3 POST. subst w1 w3.
  unfold zb8 in WIN. rewrite El in WIN.
  rewrite (av8_blit' (ds_window X) (arr_of_list inp) (2 * WS) off (cs_next_in (ds_strm X)) n) in WIN by lia.
  rewrite arr_blit_upd, <- El in WIN.
  pose proof (arr_len_blit (ds_window X) off (arr_of_list inp) (cs_next_in (ds_strm X)) n) as LNW.
  rewrite arr_blit_upd, <- El, LW in LNW.
  assert (LWF : Z.of_nat (length (av8 (arr_upd (ds_window X) off l) (2 * WS))) = (2 * WS)) by (rewrite av8_length; lia).
  zs. gF. zstep. al8 (dl_As L). gF.
  zs. zstep.
  (* the join after strm->adler is stored (       ), from either arm or from neither *)
  assert (KJ : forall (mA : mem) (adl : Z) (v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word),
    adl = rbn_adler X l ->
    rw_cells usegs mA (dl_S L)
      [C8 (wz (dl_NI L + cs_next_in (ds_strm X))); C4 (wz (cs_avail_in (ds_strm X) - n)); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X)));
       C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 zp2;
       C8 (wz (cs_total_out (ds_strm X))); C8 (wz (msg_ptr (cs_msg (ds_strm X)))); C8 (wz (dl_As L));
       C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); C4 (wz (cs_data_type (ds_strm X))); CB 4 zp3; C8 (wz adl); C8 zresv] ->
    rw_cells usegs mA (dl_As L) (dsA_cells L X hA1 hA2 hA3 hA4 hA5) ->
    u8arr usegs mA (dl_Aw L) (av8 (arr_upd (ds_window X) off l) (2 * WS)) ->
    rw_cells usegs mA (bv_unsigned sp + -48) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 junk))))); C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk usegs mA lo (bv_unsigned sp + -48) ->
    munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_Aw L, dl_Aw L + (2 * WS))] m mA -> wmono usegs m mA -> mem_inv usegs mA ->
    evt usegs (read_buf_win_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS X off more inp lo m)
      (MS (mkR v1 (wz (bv_unsigned sp + -48)) gp tp v5 v6 v7 (wz (dl_S L)) (wz n) v10 v11 v12 v13 v14 v15 v16 v17
               (wz n) (wz (dl_Aw L + off)) s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31)
          F (wz (symaddr (Symbols.Ubsan.s_read_buf + 0xac)%Z)) fc None mA (seg_rom usegs))).
  { clear ZS GA WIN BY FR STK MU WM LWF. try clear MI0.
    intros mA adl v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 EADL ZS GA WIN FR STK MU WM MI. unfold dsA_cells in GA.
    pose proof (av8_zlength (arr_upd (ds_window X) off l) (2 * WS) ltac:(lia)) as LWF.
    zs. zstep. gF. gF. gF. zs. zstep. zs. zs. zstep.
    do 6 zs. release_frame FR STK (bv_unsigned sp). zs.
    name_mem mB. tr_groupsG MU WM.
    apply evt_done. unfold read_buf_win_postG.
    rewrite (read_buf_eqn_any X off more n En Pn). cbn [fst snd]. rewrite TIE1, <- El.
    do 14 eexists. exists mB.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|]. split; [split|].
    - exists zp1, zp2, zp3, zresv. cbn [ds_strm set_strm]. rewrite rbn_cells, <- EADL. close_cells ZS.
    - constructor.
      + exists hA1, hA2, hA3, hA4, hA5. unfold dsA_cells. dsred. close_cells GA.
      + exact GB. + exact GC. + exact GD. + exact Glt. + exact Gdt. + exact Gbt. + exact Gblc. + exact Gheap. + exact Gdep.
      + unfold dwinG. dsred. rewrite SZw. exact WIN.
      + exact Gprev. + exact Ghead. + exact Gpend.
      + destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
        constructor; dsred; [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9| rewrite SZw; exact LNW|exact l11|exact l12|exact l13].
      + exact LAY.
      + exact GEO.
    - pose proof (iog_iw _ _ _ _ _ _ _ IO) as JW. unfold apart in JW. unfold din in *. idtac.
      eapply bytes_at_transport; [exact DIN| exact MU| cbn [disjoint_from]; rewrite zb8_length; din_W_sepG IO BEL LO]. }
  zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  - (* wrap 2: strm->adler = crc32(strm->adler, buf, len) *)
    zs. zstep. zstep. zstep.
    assert (E12 : wz n = wz (Z.of_nat (length (zb8 l)))) by (rewrite Ll; f_equal; lia).
    set_x12 (wz (Z.of_nat (length (zb8 l)))) E12. clear E12.
    remember (wz (bv_unsigned sp + -48)) as spw eqn:Espw.
    assert (ESP : bv_unsigned spw = bv_unsigned sp + -48) by (rewrite Espw; apply unsigned_lit; lia).
    assert (EA : wz (cs_adler (ds_strm X) mod 2^64) = wz (cs_adler (ds_strm X)))
      by (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn; rewrite Z.mod_mod by lia; reflexivity).
    rewrite <- EA.
    call (UCrc_top.crc32_specU (cs_adler (ds_strm X) mod 2^64) (dl_Aw L + off) lo (zb8 l)).
    1:{ apply Z.mod_pos_bound; lia. } 1:{ lia. } 1:{ rewrite Ll. lia. } 1:{ rewrite Ll. lia. } 1:{ exact BY. } 1:{ assumption. }
    1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite Ll. lia. }
    lazymatch goal with H : stk usegs _ lo (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK1 end.
    subst spw.
    rewrite (map_unsigned_zb8' l Bl), crc32_upd_mod64.
    zs. name_mem md.
    apply (KJ md (crc32_upd (cs_adler (ds_strm X)) l)); [unfold rbn_adler; rewrite K3; reflexivity
      | exact ZS| exact GA| exact WIN| exact FR| exact STK1| exact MU| exact WM| assumption].
  - zstep. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    + (* wrap 0: no checksum *)
      apply (KJ mc (cs_adler (ds_strm X))); [unfold rbn_adler; replace (ds_wrap X =? 1) with false by (symmetry; apply Z.eqb_neq; exact K4);
          replace (ds_wrap X =? 2) with false by (symmetry; apply Z.eqb_neq; exact K3); reflexivity
        | exact ZS| exact GA| exact WIN| exact FR| exact STK| exact MU| exact WM| assumption].
    + (* wrap 1: strm->adler = adler32(strm->adler, buf, len) *)
      zs. zstep. zstep. zstep.
      assert (E12 : wz n = wz (Z.of_nat (length (zb8 l)))) by (rewrite Ll; f_equal; lia).
      set_x12 (wz (Z.of_nat (length (zb8 l)))) E12. clear E12.
      remember (wz (bv_unsigned sp + -48)) as spw eqn:Espw.
      assert (ESP : bv_unsigned spw = bv_unsigned sp + -48) by (rewrite Espw; apply unsigned_lit; lia).
      call (adler32_call HADL (cs_adler (ds_strm X)) (dl_Aw L + off) lo (zb8 l)).
      1:{ apply Wad1; lia. } 1:{ lia. } 1:{ rewrite Ll. lia. } 1:{ rewrite Ll. lia. } 1:{ exact BY. } 1:{ assumption. }
      1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite Ll. lia. }
      lazymatch goal with H : stk usegs _ lo (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK1 end.
      subst spw.
      replace (adler32_z_spec (cs_adler (ds_strm X)) (dl_Aw L + off) (zb8 l)) with (adler32_upd (cs_adler (ds_strm X)) l)
        by (symmetry; apply adler32_upd_spec; [pose proof (Wad1 ltac:(lia)); lia | lia | exact Bl]).
      zstep. zs. name_mem md.
      apply (KJ md (adler32_upd (cs_adler (ds_strm X)) l)); [unfold rbn_adler; rewrite K4; reflexivity
        | exact ZS| exact GA| exact WIN| exact FR| exact STK1| exact MU| exact WM| assumption].
Qed.
End RBW.

(** ** read_buf into next_out at EVERY wrap: the stream after it (                         , gfrz-c1;        's G237-G241)

    W5V's [rbo_strm] updates the adler cell only at wrap 1, so with this file's wrap-aware [rbn_adler] / the W5H
    [st_rdo] it disagreed at wrap 2 (crc32).  This is old-U U/Zg_readbuf's wrap-any [rbo_strm] (crc32 at wrap 2), word
    for word; it SHADOWS W5V's for every file that imports this one after W5V.U.Zg_readbuf (the W5H stored files).
    [read_buf_eqo_any] is old-U's model lemma, proof unchanged. *)
Definition rbo_strm (s : deflate_state) (l : list Z) (n : Z) : cstrm :=
  let st := cs_emit (cset_avail_in (ds_strm s) (cs_avail_in (ds_strm s) - n)) l in
  let st2 := if ds_wrap s =? 1 then cset_adler st (adler32_upd (cs_adler (ds_strm s)) l)
             else if ds_wrap s =? 2 then cset_adler st (crc32_upd (cs_adler (ds_strm s)) l) else st in
  cset_total_in (cset_next_in st2 (cs_next_in (ds_strm s) + n)) (wrap64 (cs_total_in (ds_strm s) + n)).

Lemma read_buf_eqo_any : forall s more n, n = rb_len s more -> 0 < n ->
  read_buf s RB_next_out more = (set_strm s (rbo_strm s (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n) n), n).
Proof.
  intros s more n En Pn. unfold read_buf, rbo_strm. unfold rb_len in En. cbv zeta. rewrite <- En.
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (ds_wrap s =? 1); [reflexivity|]. destruct (ds_wrap s =? 2); reflexivity.
Qed.

Section RBO.
Hypothesis HADL : adler32_stmt.
Lemma read_buf_out_spec : forall (L : dlay) (X : deflate_state) (inp : list Z) (rest0 : list byte) (lo more D : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREP m L X -> din m L inp -> din_tie inp X -> dout m L rest0 (ds_strm X) -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_READBUF_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (Z.of_nat (length (cs_out_rev (ds_strm X))) + more <= Z.of_nat (length rest0)) -> 0 <= more < 2^31 ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 <= cs_next_in (ds_strm X) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp ->
  0 <= cs_total_in (ds_strm X) < 2^64 ->
  D = dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))) ->
  evt usegs (read_buf_out_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L X more inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz D) (wz more) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_READ_BUF) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros DR DIN TIE DOUT MI STK LO SP16 BEL IO ROOM RM Wwr Wad1 Wni Wai Winl Wti ED.
  unfold Z_READ_BUF, Z_READBUF_STACK in *. subst D.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY. pose proof BEL as BEL'. below_open BEL'.
  pose proof IO as IO'. io_open IO'.
  pose proof (lo_S _ LAY) as BKS. pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs.
  destruct TIE as [TIE1 TIE2].
  assert (Wib : forall i, 0 <= i < zlength inp -> 0 <= arr_get (arr_of_list inp) i < 256).
  { intros i Hi. unfold zlength in Hi. rewrite arr_get_of_list_nth by lia.
    apply (Forall_nth (fun b => 0 <= b < 256) inp); [exact TIE2| lia]. }
  unfold dout in DOUT.
  remember (length (cs_out_rev (ds_strm X))) as k eqn:Ek.
  assert (OL : length (outv rest0 (ds_strm X)) = length rest0) by (apply outv_length; rewrite <- Ek; lia).
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf.
  open_DST ST. open_A GA. open_zs ZS. rewrite <- Ek in ZS.
  carve_frame 48%nat STK.
  do 6 zs.
  gF. zstep. zstep. al8 (dl_S L). gF.
  zstep.
  zs.
  remember (rb_len X more) as n eqn:En.
  pose proof (rb_len_range X more ltac:(lia) ltac:(lia)) as RN. rewrite <- En in RN. destruct RN as (RN1 & RN2 & RN3).
  zs. zstep. join_x9 (wz n) (symaddr (Symbols.Ubsan.s_read_buf + 0x3c)%Z).
  { if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    - apply evt_done. replace n with (cs_avail_in (ds_strm X))
        by (rewrite En; unfold rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia). reflexivity.
    - zstep. apply evt_done. replace n with more
        by (rewrite En; unfold rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia). reflexivity. }
  intros ms' ->.
  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { (* nothing to read *)
    zstep. do 6 zs. release_frame FR STK (bv_unsigned sp). zs.
    name_mem mE. tr_groups MUf WM.
    apply evt_done. unfold read_buf_out_post. cbv zeta. rewrite <- En, K2. cbn [Z.eqb]. do 14 eexists. exists mE.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
    split; [exists zp1, zp2, zp3, zresv; unfold zs_call_cells, zs_priv_cells; cbn [app]; rewrite <- ?Ek; exact ZS|].
    split; [constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt
                         | exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY]|].
    split.
    - unfold din in *. idtac. eapply bytes_at_transport; [exact DIN| exact MUf| cbn [disjoint_from]; rewrite zb8_length; din_W_sep2 IO BEL LO].
    - unfold dout. first [exact DOUT | eapply u8arr_agree; [exact DOUT|]; apply (agree_on_of_munch _ _ _ _ _ MUf WM);
                          [lia| rewrite OL; lia| cbn [disjoint_from]; rewrite OL; lia]]. }
  assert (Pn : 0 < n) by (destruct (Z.eq_dec n 0) as [E0|E0]; [exfalso; exact (K2 E0)| lia]).
  remember (arr_slice (arr_of_list inp) (cs_next_in (ds_strm X)) n) as l eqn:El.
  assert (Ll : length l = Z.to_nat n) by (rewrite El; apply arr_slice_length').
  assert (LSRC : length (zb8 l) = Z.to_nat n) by (rewrite zb8_length; exact Ll).
  assert (Bl : Forall (fun b => 0 <= b < 256) l).
  { rewrite El. apply Forall_forall. intros b Hb. eapply (arr_slice_In (arr_of_list inp) (cs_next_in (ds_strm X)) n b); [| exact Hb].
    intros i Hi. apply Wib. lia. }
  lazymatch type of DIN with din ?m1 _ _ => lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (DIN1 : din mm L inp) by (pose proof (io_io _ _ _ _ IO) as JO; unfold apart in JO; unfold din in *; idtac; eapply bytes_at_transport;
      [exact DIN| exact MU| cbn [disjoint_from]; rewrite zb8_length; din_W_sep2 IO BEL LO]) end end.
  assert (NHI : dl_NI L + zlength inp < 2^64) by (destruct (io_ni _ _ _ _ IO) as (?&?&?); lia).
  pose proof (din_bytes _ L inp (cs_next_in (ds_strm X)) n DIN1 ltac:(lia) ltac:(lia) ltac:(lia)) as SRC. rewrite <- El in SRC. clear DIN1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (DOUT1 : u8arr usegs mm (dl_NO L) (outv rest0 (ds_strm X)))
      by (first [exact DOUT | eapply u8arr_agree; [exact DOUT|]; apply (agree_on_of_munch _ _ _ _ _ MUf WM);
                 [lia| rewrite OL; lia| cbn [disjoint_from]; rewrite OL; lia]]) end.
  clear MUf DOUT.
  destruct (u8arr_split3 _ (dl_NO L) _ k (Z.to_nat n) DOUT1 ltac:(rewrite OL; lia)) as (O1 & O2 & O3). clear DOUT1.
  assert (LO1 : length (firstn k (outv rest0 (ds_strm X))) = k) by (rewrite length_firstn, OL; lia).
  assert (LO3 : length (skipn (k + Z.to_nat n) (outv rest0 (ds_strm X))) = (length rest0 - (k + Z.to_nat n))%nat)
    by (rewrite length_skipn, OL; lia).
  zs. zs. zs. zs. zs. rewrite ?Z.mod_small by lia. zstep. zstep.
  zstep.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (memcpy_Z (dl_NO L + Z.of_nat k) (dl_NI L + cs_next_in (ds_strm X)) n);
                      [exact SRC| exact LSRC| exact O2| zsep| eassumption| lia| lia| pose proof (bytes_at_bound _ _ _ _ SRC); lia]
                    | clear O2 SRC; post_call segs mm ] end.
  name_mem mc.
  pose proof (proj1 (u8arr_of_rw_cells usegs mc _ _ _ PC)) as BY.
  pose proof (u8arr_join3k _ (dl_NO L) _ _ _ k (Z.to_nat n) LO1 O1 PC O3) as OUT. clear O1 PC O3 LO1 LO3 POST.
  rewrite <- Ll in OUT. rewrite Ek in OUT.
  rewrite <- outv_emit in OUT by (rewrite <- Ek, Ll; lia).
  assert (OL' : length (outv rest0 (cs_emit (ds_strm X) l)) = length rest0)
    by (apply outv_length; rewrite cs_emit_out_len, Ll, <- Ek; lia).
  zs. gF. zstep. al8 (dl_As L). gF.
  zs. zstep.
  (* the join after strm->adler is stored (       ) *)
  assert (KJ : forall (mA : mem) (adl : Z) (v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word),
    adl = rbn_adler X l ->
    rw_cells usegs mA (dl_S L)
      [C8 (wz (dl_NI L + cs_next_in (ds_strm X))); C4 (wz (cs_avail_in (ds_strm X) - n)); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X)));
       C8 (wz (dl_NO L + Z.of_nat k)); C4 (wz (cs_avail_out (ds_strm X))); CB 4 zp2;
       C8 (wz (cs_total_out (ds_strm X))); C8 (wz (msg_ptr (cs_msg (ds_strm X)))); C8 (wz (dl_As L));
       C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); C4 (wz (cs_data_type (ds_strm X))); CB 4 zp3; C8 (wz adl); C8 zresv] ->
    rw_cells usegs mA (dl_As L) (dsA_cells L X hA1 hA2 hA3 hA4 hA5) ->
    u8arr usegs mA (dl_NO L) (outv rest0 (cs_emit (ds_strm X) l)) ->
    rw_cells usegs mA (bv_unsigned sp + -48) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 junk))))); C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk usegs mA lo (bv_unsigned sp + -48) ->
    munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m mA -> wmono usegs m mA -> mem_inv usegs mA ->
    evt usegs (read_buf_out_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L X more inp rest0 lo m)
      (MS (mkR v1 (wz (bv_unsigned sp + -48)) gp tp v5 v6 v7 (wz (dl_S L)) (wz n) v10 v11 v12 v13 v14 v15 v16 v17
               (wz n) (wz (dl_NO L + Z.of_nat k)) s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31)
          F (wz (symaddr (Symbols.Ubsan.s_read_buf + 0xac)%Z)) fc None mA (seg_rom usegs))).
  { clear ZS GA OUT BY FR STK MU WM OL'. try clear MI0.
    intros mA adl v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 EADL ZS GA OUT FR STK MU WM MI. unfold dsA_cells in GA.
    pose proof (outv_length rest0 (cs_emit (ds_strm X) l) ltac:(rewrite cs_emit_out_len, Ll, <- Ek; lia)) as OL2.
    zs. zstep. gF. gF. gF. zs. zstep. zs. zs. zstep.
    do 6 zs. release_frame FR STK (bv_unsigned sp). zs.
    name_mem mB. tr_groups MU WM.
    apply evt_done. unfold read_buf_out_post. cbv zeta. rewrite <- En, TIE1, <- El.
    replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    do 14 eexists. exists mB.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
    split; [exists zp1, zp2, zp3, zresv; unfold rbo_zs; rewrite <- EADL, <- Ek; close_cells ZS|].
    split; [constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; close_cells GA| exact GB| exact GC| exact GD| exact Glt
                         | exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend
                         | exact LENS| exact LAY]|].
    split.
    - pose proof (io_io _ _ _ _ IO) as JO. unfold apart in JO. unfold din in *. idtac.
      eapply bytes_at_transport; [exact DIN| exact MU| cbn [disjoint_from]; rewrite zb8_length; din_W_sep2 IO BEL LO].
    - unfold dout. exact OUT. }
  zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  - (* wrap 2: strm->adler = crc32(strm->adler, buf, len) *)
    zs. zstep. zstep. zstep.
    assert (E12 : wz n = wz (Z.of_nat (length (zb8 l)))) by (rewrite LSRC; f_equal; lia).
    set_x12 (wz (Z.of_nat (length (zb8 l)))) E12. clear E12.
    remember (wz (bv_unsigned sp + -48)) as spw eqn:Espw.
    assert (ESP : bv_unsigned spw = bv_unsigned sp + -48) by (rewrite Espw; apply unsigned_lit; lia).
    assert (EA : wz (cs_adler (ds_strm X) mod 2^64) = wz (cs_adler (ds_strm X)))
      by (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn; rewrite Z.mod_mod by lia; reflexivity).
    rewrite <- EA.
    call (UCrc_top.crc32_specU (cs_adler (ds_strm X) mod 2^64) (dl_NO L + Z.of_nat k) lo (zb8 l)).
    1:{ apply Z.mod_pos_bound; lia. } 1:{ lia. } 1:{ rewrite LSRC. lia. } 1:{ rewrite LSRC. lia. } 1:{ exact BY. } 1:{ assumption. }
    1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite LSRC. lia. }
    lazymatch goal with H : stk usegs _ lo (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK1 end.
    subst spw.
    rewrite (map_unsigned_zb8' l Bl), crc32_upd_mod64.
    zs. name_mem md.
    apply (KJ md (crc32_upd (cs_adler (ds_strm X)) l)); [unfold rbn_adler; rewrite K3; reflexivity
      | exact ZS| exact GA| exact OUT| exact FR| exact STK1| exact MU| exact WM| assumption].
  - zstep. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    + (* wrap 0: no checksum *)
      apply (KJ mc (cs_adler (ds_strm X))); [unfold rbn_adler; replace (ds_wrap X =? 1) with false by (symmetry; apply Z.eqb_neq; exact K4);
          replace (ds_wrap X =? 2) with false by (symmetry; apply Z.eqb_neq; exact K3); reflexivity
        | exact ZS| exact GA| exact OUT| exact FR| exact STK| exact MU| exact WM| assumption].
    + (* wrap 1: strm->adler = adler32(strm->adler, buf, len) *)
      zs. zstep. zstep. zstep.
      assert (E12 : wz n = wz (Z.of_nat (length (zb8 l)))) by (rewrite LSRC; f_equal; lia).
      set_x12 (wz (Z.of_nat (length (zb8 l)))) E12. clear E12.
      remember (wz (bv_unsigned sp + -48)) as spw eqn:Espw.
      assert (ESP : bv_unsigned spw = bv_unsigned sp + -48) by (rewrite Espw; apply unsigned_lit; lia).
      call (adler32_call HADL (cs_adler (ds_strm X)) (dl_NO L + Z.of_nat k) lo (zb8 l)).
      1:{ apply Wad1; lia. } 1:{ lia. } 1:{ rewrite LSRC. lia. } 1:{ rewrite LSRC. lia. } 1:{ exact BY. } 1:{ assumption. }
      1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite LSRC. lia. }
      lazymatch goal with H : stk usegs _ lo (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK1 end.
      subst spw.
      replace (adler32_z_spec (cs_adler (ds_strm X)) (dl_NO L + Z.of_nat k) (zb8 l)) with (adler32_upd (cs_adler (ds_strm X)) l)
        by (symmetry; apply adler32_upd_spec; [pose proof (Wad1 ltac:(lia)); lia | lia | exact Bl]).
      zstep. zs. name_mem md.
      apply (KJ md (adler32_upd (cs_adler (ds_strm X)) l)); [unfold rbn_adler; rewrite K4; reflexivity
        | exact ZS| exact GA| exact OUT| exact FR| exact STK1| exact MU| exact WM| assumption].
Qed.

End RBO.
