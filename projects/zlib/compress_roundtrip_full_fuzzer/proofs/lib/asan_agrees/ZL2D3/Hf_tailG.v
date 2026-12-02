(** * ZL2D3.Hf_tailG — geometry unit (mmap-port's template r2) of live ZL2D3.Hf_tail (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live Hf_tail unchanged. *)
(*              D3 port (                   ) of live GzDA/Hf_tail.v md5                                  onto rt292 *)
(** * GzDA.Hf_tail: deflate_huff's small points: the avail_out test, the tail tests and the two return codes

    As the kit's [P.Zg_fast_tail], on deflate_huff's code:
    -         [huff_aexitG]: after the loop's flush block, return need_more if avail_out == 0, else loop;
    -         [huff_tailG]: out of input: need_more if flush == Z_NO_FLUSH; else insert = 0 and, at Z_FINISH, the
      last flush block, else the sym_next test;
    -         [huff_symCG]: block_done if no symbol is pending, else a flush block;
    -         /         [huff_finBG] / [huff_finCG]: finish_started / finish_done and need_more / block_done. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2D3.Hf_kitG.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section HTAIL.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Lemma huff_aexitG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (cs_avail_out (ds_strm Z0) = 0 -> HKretG L WS HS LB rest0 lo r F fc me Q 0 Z0) ->
  (cs_avail_out (ds_strm Z0) <> 0 -> HKG L WS HS LB flush rest0 lo r F fc me Q Z_HUFF_HEAD Z0) ->
  HKG L WS HS LB flush rest0 lo r F fc me Q Z_HUFF_AOUT Z0.
Proof.
  intros Q Z0 Rao KR KH0. unfold HKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO].
  open_zs ZS. open_A GA. unfold Z_HUFF_AOUT, hufRG.
  unfold HKretG, Z_HUFF_EPI in KR. unfold HKG, hufRG, Z_HUFF_HEAD in KH0.
  zs. zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - replace (wz (cs_avail_out (ds_strm Z0))) with (wz 0) by (f_equal; lia).
    eapply (KR KB). exact SI.
  - eapply (KH0 KB). exact SI.
Qed.

Lemma huff_tailG : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= flush <= 5 ->
  (flush = 0 -> HKretG L WS HS LB rest0 lo r F fc me Q 0 Y) ->
  (flush = Z_FINISH -> HKG L WS HS LB flush rest0 lo r F fc me Q Z_HUFF_FBB (set_insert Y 0)) ->
  (flush <> 0 -> flush <> Z_FINISH -> HKG L WS HS LB flush rest0 lo r F fc me Q Z_HUFF_SYMC (set_insert Y 0)) ->
  HKG L WS HS LB flush rest0 lo r F fc me Q Z_HUFF_TAIL Y.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX.
  intros Q Y HFL K0 KB KC. unfold HKG. intros until m'. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_D GD.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold hufRG, Z_HUFF_TAIL. unfold huff_frameG in FR. unfold slow_WG in MU. unfold Z_FINISH in KB, KC.
  unfold HKretG, Z_HUFF_EPI in K0. unfold HKG, hufRG, Z_HUFF_FBB, Z_HUFF_SYMC in KB, KC.
  name_mem mA.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  zstep. if_cases KF0; zify_cond KF0; rewrite ?unsigned_lit in KF0 by lia.
  - zs. zs. eapply (K0 ltac:(lia)).
    split; [split; [exact ZS| constructor; [do 5 eexists; exact GA| exact GB| exact GC| do 5 eexists; exact GD| exact Glt| exact Gdt| exact Gbt
                                            | exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY1| exact GEO]]|].
    split; [exact SZ|]. split; [exact DOUT|]. split; [exact ROOM|]. split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| exact MI].
  - zs. zs. name_mem mB.
    assert (SI : HINVG L WS HS LB rest0 lo r me (set_insert Y 0) mB).
    { tr_groupsG MUf WMf.
      split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1| exact GEO].
      - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
        split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    + eapply (KC ltac:(lia) ltac:(lia)). exact SI.
    + eapply (KB ltac:(lia)). exact SI.
Qed.

Lemma huff_symCG : forall (Q : machine_state -> Prop) (Z1 : deflate_state),
  0 <= ds_sym_next Z1 < 2^31 ->
  (ds_sym_next Z1 = 0 -> HKretG L WS HS LB rest0 lo r F fc me Q 1 Z1) ->
  (ds_sym_next Z1 <> 0 -> HKG L WS HS LB flush rest0 lo r F fc me Q Z_HUFF_FBC Z1) ->
  HKG L WS HS LB flush rest0 lo r F fc me Q Z_HUFF_SYMC Z1.
Proof.
  intros Q Z1 Rsn K0 KC. unfold HKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [_ ST]. destruct ST as [GA _ _ GD _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO]. open_D GD. unfold hufRG, Z_HUFF_SYMC.
  unfold HKretG, Z_HUFF_EPI in K0. unfold HKG, hufRG, Z_HUFF_FBC in KC.
  zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
  - zs. eapply (K0 ltac:(lia)). exact SI.
  - eapply (KC ltac:(lia)). exact SI.
Qed.

Lemma huff_finBG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (* 1.4 (zlib 1.4 FLUSH_BLOCK(s, 1)): with no room left the finish test reads pending, then wrap; as W5R ZGS_slow's
     slow_fin_stmtG, the statement takes wrap <> 0 (the raw corner is mmap-port's 1.4 model FLUSH_BLOCK,          ) *)
  ds_wrap Z0 <> 0 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  HKretG L WS HS LB rest0 lo r F fc me Q (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3) Z0 ->
  HKsG L WS HS LB rest0 lo r F fc me Q Z_HUFF_FINB Z0.
Proof.
  intros Q Z0 Rao W0 Rw KR. unfold HKsG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO].
  open_zs ZS. open_A GA. unfold Z_HUFF_FINB.
  unfold HKretG, Z_HUFF_EPI in KR.
  (* 1.4 (       ): ld a0,0(s0); lw a0,32(a0); beqz a0 ->        ; else li a0,3; j EPI.                        (pending);
     li a0,2; bnez a1 -> EPI; lw a1,48(s0) (wrap); bnez a1 -> EPI; else 3.  Z_slow_miscG.slow_finG's walk. *)
  zs. zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
    zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + eapply KR. exact SI.
    + zs. zstep. if_cases K3; zify_cond K3.
      * eapply KR. exact SI.
      * exfalso. apply W0. Z.div_mod_to_equations. lia.
  - replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
    zs. zstep. eapply KR. exact SI.
Qed.

(** The same arm at the 1.4 MODEL (              's             Z/DeflateBlk.v           FLUSH_BLOCK(s, 1) with no
    room answers finish_started only if pending or wrap is nonzero, else falls through to finish_done; mmap-port
          ): no wrap premise; the answer code is the 1.4 one.  The walk is huff_finBG's, with the wrap = 0 branch
    stepping on to finish_done (         ; li a0, 3; j EPI) instead of exfalso. *)
Lemma huff_finB14G : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  0 <= ds_pending Z0 < 2^64 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  HKretG L WS HS LB rest0 lo r F fc me Q
    (if cs_avail_out (ds_strm Z0) =? 0 then (if negb (ds_pending Z0 =? 0) || negb (ds_wrap Z0 =? 0) then 2 else 3) else 3) Z0 ->
  HKsG L WS HS LB rest0 lo r F fc me Q Z_HUFF_FINB Z0.
Proof.
  intros Q Z0 Rao Rp Rw KR. unfold HKsG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO].
  open_zs ZS. open_A GA. unfold Z_HUFF_FINB.
  unfold HKretG, Z_HUFF_EPI in KR.
  zs. zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
    zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + replace (ds_pending Z0 =? 0) with false in KR by (symmetry; apply Z.eqb_neq; Z.div_mod_to_equations; lia).
      eapply KR. exact SI.
    + replace (ds_pending Z0 =? 0) with true in KR by (symmetry; apply Z.eqb_eq; Z.div_mod_to_equations; lia).
      zs. zstep. if_cases K3; zify_cond K3.
      * replace (ds_wrap Z0 =? 0) with false in KR by (symmetry; apply Z.eqb_neq; Z.div_mod_to_equations; lia).
        eapply KR. exact SI.
      * replace (ds_wrap Z0 =? 0) with true in KR by (symmetry; apply Z.eqb_eq; Z.div_mod_to_equations; lia).
        zs. zs. zstep. eapply KR. exact SI.
  - replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
    zs. zstep. eapply KR. exact SI.
Qed.

Lemma huff_finCG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  HKretG L WS HS LB rest0 lo r F fc me Q (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1) Z0 ->
  HKsG L WS HS LB rest0 lo r F fc me Q Z_HUFF_FINC Z0.
Proof.
  intros Q Z0 Rao KR. unfold HKsG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO].
  open_zs ZS. open_A GA. unfold Z_HUFF_FINC. unfold HKretG, Z_HUFF_EPI in KR.
  zs. zs. zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  - replace (wz (cs_avail_out (ds_strm Z0))) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1))
      by (replace (cs_avail_out (ds_strm Z0) =? 0) with true by (symmetry; apply Z.eqb_eq; lia); f_equal; lia).
    eapply KR. exact SI.
  - zs. replace (wz 1) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1))
      by (replace (cs_avail_out (ds_strm Z0) =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    eapply KR. exact SI.
Qed.
End HTAIL.
