(** * W5H.U.Zg_readbufGo -- [read_buf_out_specGw]: W5H/U/Zg_readbuf's [read_buf_out_spec] (read_buf into next_out at
    EVERY wrap) at every deflateInit2 geometry (                       ,                   ), made the way         made
    [read_buf_win_specGw] from [read_buf_win_specw]: the rep is DREPG + dszG, the layout premises are dlay_belowG /
    dio_sepG at (WS, HS, LB), the post carries DSTG; the walk is the base's, with its layout facts read from
    dlay_okG at the state's sizes rewritten to (WS, HS, LB).  Both trees call it (W5V's deflate_stored never has
    ds_wrap = 2, and the contract does not need it).  NEW. *)
(* base: W5H/U/Zg_readbuf.v md5                                  *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_readbuf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW Require UCrc_kit UCrc_top.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_readbuf.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition read_buf_out_postGw (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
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
    /\ DSTG m' L X /\ din m' L inp
    /\ dout m' L rest0 (if n =? 0 then ds_strm X else cs_emit (ds_strm X) l).

Section RBOGw.
Hypothesis HADL : adler32_stmt.
Lemma read_buf_out_specGw : forall (L : dlay) (WS HS LB : Z) (X : deflate_state) (inp : list Z) (rest0 : list byte) (lo more D : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L X -> dszG X WS HS LB -> din m L inp -> din_tie inp X -> dout m L rest0 (ds_strm X) -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_READBUF_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo ->
  (Z.of_nat (length (cs_out_rev (ds_strm X))) + more <= Z.of_nat (length rest0)) -> 0 <= more < 2^31 ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 <= cs_next_in (ds_strm X) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp ->
  0 <= cs_total_in (ds_strm X) < 2^64 ->
  D = dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))) ->
  evt usegs (read_buf_out_postGw ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L X more inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz D) (wz more) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_READ_BUF) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros DR SZ DIN TIE DOUT MI STK LO SP16 BEL IO ROOM RM Wwr Wad1 Wni Wai Winl Wti ED.
  unfold Z_READ_BUF, Z_READBUF_STACK in *. subst D.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. destruct SZ as (SZw & SZh & SZl).
  pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as (Rgw & Rgh & Rgl).
  pose proof LAY as LAYW. rewrite SZw, SZh, SZl in LAYW. lay_openG LAYW. pose proof BEL as BEL'. below_openG BEL'.
  pose proof IO as IO'. io_openG IO'.
  pose proof (lgo_S _ _ _ _ LAYW) as BKS. pose proof (lgo_s _ _ _ _ LAYW) as BKs. unfold blk_ok in BKs.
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
  open_DSTG ST. open_A GA. open_zs ZS. rewrite <- Ek in ZS.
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
    name_mem mE. tr_groupsG MUf WM.
    apply evt_done. unfold read_buf_out_postGw. cbv zeta. rewrite <- En, K2. cbn [Z.eqb]. do 14 eexists. exists mE.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
    split; [exists zp1, zp2, zp3, zresv; unfold zs_call_cells, zs_priv_cells; cbn [app]; rewrite <- ?Ek; exact ZS|].
    split; [constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt
                         | exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY0| exact GEO]|].
    split.
    - unfold din in *. idtac. eapply bytes_at_transport; [exact DIN| exact MUf| cbn [disjoint_from]; rewrite zb8_length; din_W_sepG IO BEL LO].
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
    assert (DIN1 : din mm L inp) by (pose proof (iog_io _ _ _ _ _ _ _ IO) as JO; unfold apart in JO; unfold din in *; idtac; eapply bytes_at_transport;
      [exact DIN| exact MU| cbn [disjoint_from]; rewrite zb8_length; din_W_sepG IO BEL LO]) end end.
  assert (NHI : dl_NI L + zlength inp < 2^64) by (destruct (iog_ni _ _ _ _ _ _ _ IO) as (?&?&?); lia).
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
                      [exact SRC| exact LSRC| exact O2| zsepG| eassumption| lia| lia| pose proof (bytes_at_bound _ _ _ _ SRC); lia]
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
    evt usegs (read_buf_out_postGw ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L X more inp rest0 lo m)
      (MS (mkR v1 (wz (bv_unsigned sp + -48)) gp tp v5 v6 v7 (wz (dl_S L)) (wz n) v10 v11 v12 v13 v14 v15 v16 v17
               (wz n) (wz (dl_NO L + Z.of_nat k)) s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31)
          F (wz (symaddr (Symbols.Ubsan.s_read_buf + 0xac)%Z)) fc None mA (seg_rom usegs))).
  { clear ZS GA OUT BY FR STK MU WM OL'. try clear MI0.
    intros mA adl v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 EADL ZS GA OUT FR STK MU WM MI. unfold dsA_cells in GA.
    pose proof (outv_length rest0 (cs_emit (ds_strm X) l) ltac:(rewrite cs_emit_out_len, Ll, <- Ek; lia)) as OL2.
    zs. zstep. gF. gF. gF. zs. zstep. zs. zs. zstep.
    do 6 zs. release_frame FR STK (bv_unsigned sp). zs.
    name_mem mB. tr_groupsG MU WM.
    apply evt_done. unfold read_buf_out_postGw. cbv zeta. rewrite <- En, TIE1, <- El.
    replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    do 14 eexists. exists mB.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
    split; [exists zp1, zp2, zp3, zresv; unfold rbo_zs; rewrite <- EADL, <- Ek; close_cells ZS|].
    split; [constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; close_cells GA| exact GB| exact GC| exact GD| exact Glt
                         | exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend
                         | exact LENS| exact LAY0| exact GEO]|].
    split.
    - pose proof (iog_io _ _ _ _ _ _ _ IO) as JO. unfold apart in JO. unfold din in *. idtac.
      eapply bytes_at_transport; [exact DIN| exact MU| cbn [disjoint_from]; rewrite zb8_length; din_W_sepG IO BEL LO].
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

End RBOGw.
