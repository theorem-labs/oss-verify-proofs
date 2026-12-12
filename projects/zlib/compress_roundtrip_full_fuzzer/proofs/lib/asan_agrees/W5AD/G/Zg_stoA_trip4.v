(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Zg_stoA_trip4.v md5                                 ; global table               (9 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_trip4.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_trip4.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta eb665b11a1e6a2e684e3d98a2f42399f *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.P.Z_defl_iface asan_agrees.P.Z_slow_kit asan_agrees.P.Z_dkit asan_agrees.P.Zg_sto_head asan_agrees.P.Zg_sto_emit plain_halts.P.Zg_sto_model asan_agrees.P.Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS BitsModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_rlkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_flushpendA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_kit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_head.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_emit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_emit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_rdo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_trip.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_trip2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_trip3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac Lia.lia ::=
  idtac;
  lazymatch goal with
  | |- (_ \/ _) /\ _ => solve [ sp_cj ]
  | |- _ <= _ \/ _ <= _ => solve [ sp_cj ]
  | |- _ => first [ solve [ sp_cj ]
                  | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                  | Zify.zify; xlia Lia.zchecker ]
  end.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_clear_big;
  lazymatch goal with
  | |- (_ \/ _) /\ _ => first [ solve [ sp_cj ] | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
  | |- _ <= _ \/ _ <= _ => first [ solve [ sp_cj ] | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
  | |- _ =>
  first [ solve [ sp_cj ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_cj ]
                | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_neg; Zify.zify; xlia Lia.zchecker
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_plain; Zify.zify; xlia Lia.zchecker
                | Zify.zify; xlia Lia.zchecker ] ]
  end.
Local Ltac shz_sc ::=
  first [ reflexivity
        | solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ geo_facts; sp_c1; Zify.zify; xlia Lia.zchecker ] ].
Lemma din_bytesA : forall (m : mem) L inp i n, din asegs m L inp -> 0 <= i -> 0 <= n -> i + n <= zlength inp ->
  bytes_at asegs m (dl_NI L + i) (zb8 (arr_slice (arr_of_list inp) i n)).
Proof.
  intros m L inp i n D Hi Hn Hin. unfold din in D. unfold zlength in Hin.
  rewrite (P.Zg_sto_rdo.arr_slice_of_list inp i n Hi Hn ltac:(unfold zlength; lia)).
  rewrite <- (firstn_skipn (Z.to_nat i) (zb8 inp)) in D. apply bytes_at_app in D. destruct D as [_ D].
  rewrite length_firstn, zb8_length in D. replace (Z.of_nat (Nat.min (Z.to_nat i) (length inp))) with i in D by lia.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat i) (zb8 inp))) in D. apply bytes_at_app in D. destruct D as [D _].
  unfold zb8 in *. rewrite skipn_map, firstn_map in D. exact D.
Qed.

Lemma DST_unstrm : forall {wsG hsG lbG : Z} (m : mem) L s c, DSTAGs haI asegs m L (set_strm s c) wsG hsG lbG -> DSTAGs haI asegs m L s wsG hsG lbG.
Proof.
  intros wsG hsG lbG m L s c ST. open_DSTAGs ST.
  constructor; [exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
Qed.

Section TR4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TSB : tr_stored_block_cpsAg RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis ADL : adler32_specA.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_STO_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.

Local Notation SI := (SINVS RT Σ0 L wsG hsG lbG flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KRDO' := (KRDO RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KLAT' := (KLAT RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation TP := (wz TP_A).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Ltac sinv_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN);
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV; pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW;
  pose proof (SINVS_AM RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVS_refl RT Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.

Lemma glue_rdo : forall (T : TSet) (Σc : rts RT) (k : Z) (X5 : deflate_state) (n last : Z),
  P.Z_defl_iface.din_tie inp X5 -> so_inv X5 ->
  0 <= cs_avail_in (ds_strm X5) < 2^31 -> 0 <= cs_avail_out (ds_strm X5) < 2^31 ->
  cs_next_in (ds_strm X5) + cs_avail_in (ds_strm X5) <= zlength inp ->
  0 < n <= cs_avail_in (ds_strm X5) /\ n <= cs_avail_out (ds_strm X5) ->
  (length (cs_out_rev (ds_strm (st_rdo X5 n))) <= length rest0)%nat ->
  KLAT' T Σc k last (st_rdo X5 n) ->
  KRDO' T Σc k n last X5.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros T Σc k X5 n last TIE HV5 RAI RAO RINL RN RM6 HKL.
  unfold KRDO. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'. pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  set (X5a := set_strm X5 (cset_avail_in (ds_strm X5) (cs_avail_in (ds_strm X5) - n))).
  set (l := arr_slice (arr_of_list inp) (cs_next_in (ds_strm X5)) n).

  pose proof (stoA_rdo RT AF Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV m X5 n RAI RAO RN
                x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x24 x28 x29 x30 x31 F fc m j168 j192 (wz last) zp1 zp2 zp3 zresv AM W0) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & W1 & y5 & y6 & y7 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & ->) & Hc1'). clear Hc1.
  fold X5a in W1.
  pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  clear AM W0 SAME ENV PRES WMe FR ST ZS OUT ROOM DIN LV LOW W1.
  sinv_open SINV1.
  pose proof ENV as [ARTm MIm STKm _ TOP _ _ _ HOME ZSHm _ LIBm]. unfold USTACK_TOP in TOP.
  pose proof SAME as (EL & EF & _ & _).
  set (kk := length (cs_out_rev (ds_strm X5))) in *.
  assert (Ll : length l = Z.to_nat n) by (subst l; apply P.Z_dkit.arr_slice_length').
  assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; lia).
  pose proof (vi_ni _ HV5) as Vni.
  pose proof (din_bytesA m1 L inp (cs_next_in (ds_strm X5)) n DIN ltac:(lia) ltac:(lia) ltac:(lia)) as SRC. fold l in SRC.
  assert (KL : (kk + Z.to_nat n <= length rest0)%nat).
  { pose proof RM6 as R6. rewrite (st_rdo_eq X5 n) in R6 by lia. unfold st_rbfin, rb_mid in R6.
    destruct (ds_wrap X5 =? 1); [|destruct (ds_wrap X5 =? 2)]; dsred in R6; unfold cs_emit in R6; dsred in R6;
      rewrite rev_append_rev, length_app, length_rev, P.Z_dkit.arr_slice_length' in R6; lia. }
  assert (NE : rest0 <> []) by (intros E; rewrite E in KL; cbn in KL; lia).
  destruct ONO as [E|(p & pk & INp & P1 & P2)]; [exact (False_ind _ (NE E))|].
  pose proof INp as INp0. rewrite <- EL in INp.
  assert (NEI : inp <> []) by (intros E; rewrite E in RINL; unfold zlength in RINL; cbn in RINL; lia).
  (* gzio: the input is a live chunk, or on the client's stack at or above sp (the deflate input widening) *)
  assert (CHK : checked_src RT Σc m1 (wz (sp_ + -320)) lo (dl_NI L + cs_next_in (ds_strm X5)) n).
  { pose proof SAME as (_ & _ & ESp & EVs & _).
    destruct INO as [E|[(pi & ki & INi & Q1 & Q2)|(K1 & K2 & K3)]]; [exact (False_ind _ (NEI E))| |].
    - rewrite <- EL in INi.
      exact (checked_src_live RT AF Σc m1 (wz (sp_ + -320)) lo pi ki (dl_NI L + cs_next_in (ds_strm X5)) n ARTm INi ltac:(lia)
               ltac:(unfold zlength in *; lia) LOW).
    - apply checked_src_stk; [lia| unfold zlength in *; lia| rewrite EU; lia|].
      apply (acc_sub asegs m1 (dl_NI L) (zlength inp) _ n (K3 Σc m1 ARTm EVs ESp)); unfold zlength in *; lia. }
  apply (MCPY Σc PMc (wz STA_MC3_RA) (wz (sp_ + -320)) gp TP y5 y6 y7 (wz (dl_NO L + Z.of_nat kk)) (wz (gsh (dl_S L)))
           (wz (dl_NO L + Z.of_nat kk)) (wz (dl_NI L + cs_next_in (ds_strm X5))) (wz n) y13 y14 y15 y16 y17 (wz n) (wz n) (wz flush) (wz n) (wz (dl_S L))
           (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31 F fc m1
           (dl_NO L + Z.of_nat kk) (dl_NI L + cs_next_in (ds_strm X5)) (zb8 l) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - rewrite LBZ. reflexivity.
  - pose proof (iog_no _ _ _ _ _ _ _ _ _ IO). lia.
  - pose proof (iog_ni0 _ _ _ _ _ _ _ _ _ IO). lia.
  - lia.
  - exact SRC.
  - rewrite LBZ. exact CHK.
  - rewrite LBZ. exact (checked_dst_live RT AF Σc m1 (wz (sp_ + -320)) p pk (dl_NO L + Z.of_nat kk) n ARTm INp ltac:(lia) ltac:(lia) ltac:(lia)).
  - rewrite LBZ. pose proof (iog_io0 _ _ _ _ _ _ _ _ _ IO) as SEPio. unfold apart in SEPio. unfold zlength in SEPio, RINL. clear - GRw GRh GRl GRwa GRha GRla SEPio RINL RN KL Vni. lia.
  - exact ARTm.
  - exact MIm.
  - unfold call_ok. rewrite EU. split; [exact STKm|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
    replace (sp_ + -320) with (sp_ + (-20) * 16) by lia. rewrite Z_mod_plus_full. exact AL.
  - unfold STA_MC3_RA, e_asan_memcpy in Hc1' |- *. exact Hc1'.
  - intros c3 Hc3. clear Hc1'.
    destruct (ASTA_unpack RT Σc _ _ c3 Hc3) as (ms3 & (m3 & RS3 & RA3 & PRES3 & BS3) & Hc3'). clear Hc3.
    destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
    rewrite EU in RA3, PRES3. rewrite LBZ in PRES3. unfold STA_MC3_RA in Hc3'. rewrite (ret_pc_even 0x8e6b0) in Hc3' by lia.
    pose proof RA3 as (ART3 & MI3 & WM3 & STK3).
    destruct (SINVS_icpt_out RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LO LOS SPH LAY BEL IO
                INO (or_intror (ex_intro _ p (ex_intro _ pk (conj INp0 (conj P1 P2)))))
                Σc k X5a m1 m3 _ _ _ zp1 zp2 zp3 zresv (zb8 l) n SINV1 RA3 PRES3 BS3 LBZ ltac:(lia) KL)
      as (ENV3 & PR3 & WMe3 & FR3 & DST3 & ZS3 & OUT3 & DIN3 & AM3).
    pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart in SEPos, SEPob, SEPoS. unfold sh_apart in SEPzo.
    pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold sh_apart, apart in Qzs, QzS, QSs.
    pose proof (lag_Sw _ _ _ _ _ LAY) as QSw. pose proof (lag_Sp _ _ _ _ _ LAY) as QSp. pose proof (lag_Sh _ _ _ _ _ LAY) as QSh. pose proof (lag_Sb _ _ _ _ _ LAY) as QSb. unfold apart in QSw, QSp, QSh, QSb.
    pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
    assert (AM3' : forall m', munch [(lo, sp_ + -320); (dl_S L, dl_S L + 112)] m3 m' -> wmono asegs m3 m' -> ART RT Σc m').
    { intros m' MU WM. apply AM3; [| exact WM]. eapply munch_weaken; [| exact MU]. unfold sub_fp, slow_W. cbn [outside]. intros x Hx.
      destruct Hx as (H1 & H2 & _). refine (conj _ (conj H2 I)). clear - GRw GRh GRl GRwa GRha GRla H1. lia. }
    pose proof DST3 as D3. open_DSTAGs D3.
    destruct GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA). change (dsA_cells L X5a hA1 hA2 hA3 hA4 hA5) with (dsA_cells L X5 hA1 hA2 hA3 hA4 hA5) in GA.
    pose proof (deg_zsh _ _ _ _ _ _ _ _ _ ENV3) as ZSH3. pose proof ART3 as ART3'.
    destruct (af_acc_live RT AF Σc m3 p pk ART3 INp) as [_ ACCp].
    pose proof (acc_sub asegs m3 p pk (dl_NO L + Z.of_nat kk) n ACCp ltac:(lia) ltac:(lia)) as ACC.

    pose proof (stoA_rdoB RT AF ADL Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV LOW X5 n TIE HV5 RAI RAO RINL RN
                  u0 u1 u2 (wz (dl_NO L + Z.of_nat kk)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F3 fc m3 j168 j192 (wz last) zp1 zp2 zp3 zresv hA1 hA2 hA3 hA4 hA5
                  KL MI3 STK3 AM3' FR3 ZS3 ZSH3 GA BS3 ACC) as W.
    walk_cps W c3 Hc3' Σc MST. intros c4 Hc4. clear Hc3'.
    destruct (ASTA_unpack RT Σc _ _ c4 Hc4) as (ms4 & (m4 & F4 & fc4 & w1 & w5 & w6 & w7 & w8 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w19 & w21 & w24 & w28 & w29 & w30 & w31 & ->
                                                 & MU4 & WM4 & MI4 & STK4 & FR4 & ZS4 & ZSH4 & GA4) & Hc4'). clear Hc4.
    assert (SINV6 : SI Σc k (st_rdo X5 n) m4 j168 j192 (wz last) zp1 zp2 zp3 zresv).
    { split; [exact SAME|]. split.
      { apply (denvAG_ret RT AF Σc Σc m3 m4 L (sp_ + -320) lo 0 [(lo, sp_ + -320); (dl_S L, dl_S L + 112)] ENV3 ltac:(lia)).
        - split; [exact (AM3' m4 MU4 WM4)| split; [exact MI4| split; [exact WM4| exact STK4]]].
        - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; split; [lia| exact (fun _ h => h)]]]].
        - intros a Ha Ho. apply MU4. exact Ho.
        - intros x Hx. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx QzS SR LOS LO'. lia.
        - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
          cbn [di_top haI] in RS. unfold ZA_SEGTOP in *. clear - GRw GRh GRl GRwa GRha GRla Rx RS LOS. cbn [outside]. lia. }
      split.
      { intros a Ha Ho. rewrite (MU4 a); [exact (PR3 a Ha Ho)|]. unfold slow_W in Ho. cbn [outside] in Ho |- *.
        destruct Ho as (H1 & HS & _). refine (conj _ (conj HS I)). clear - GRw GRh GRl GRwa GRha GRla H1. lia. }
      split; [exact (wmono_trans _ _ _ _ WMe3 WM4)|].
      split; [exact FR4|].
      split.
      { assert (D5 : DSTAGs haI asegs m4 L X5 wsG hsG lbG).
        { apply (DST_unstrm m4 L X5 (cset_avail_in (ds_strm X5) (cs_avail_in (ds_strm X5) - n))). fold X5a.
          apply (DSTAGs_agree haI asegs m3 m4 L X5a DST3). eapply (ag_blocksAGs_munch haI); [exact LAY| exact MU4| ..]; cbn [disjoint_from]; lia. }
        rewrite (st_rdo_eq X5 n) by lia. unfold st_rbfin, rb_mid. cbv zeta.
        destruct (ds_wrap X5 =? 1); [| destruct (ds_wrap X5 =? 2)]; repeat apply DST_set_strmA; exact D5. }
      split; [exact ZS4|].
      split.
      { assert (OUT3' : u8arr asegs m3 (dl_NO L) (outv rest0 (cs_emit (ds_strm X5) l))).
        { rewrite outv_emit by (rewrite Ll; exact KL). fold kk. rewrite Ll. subst X5a. dsred_in OUT3. exact OUT3. }
        assert (OUT4 : u8arr asegs m4 (dl_NO L) (outv rest0 (cs_emit (ds_strm X5) l))).
        { apply (u8arr_agree asegs m3 m4 _ _ OUT3'). rewrite outv_length by (rewrite P.Z_dkit.cs_emit_out_len, Ll; exact KL).
          apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia| cbn [disjoint_from]; clear - GRw GRh GRl GRwa GRha GRla NO0 SEPoS LO'; lia]. }
        unfold dout. rewrite (st_rdo_eq X5 n) by lia. unfold st_rbfin, rb_mid. cbv zeta. destruct TIE as [TIE1 _]. rewrite TIE1. fold l.
        destruct (ds_wrap X5 =? 1); [| destruct (ds_wrap X5 =? 2)]; unfold outv, cs_emit in OUT4 |- *; dsred; exact OUT4. }
      split; [apply P.Z_slow_kit.box; exact RM6|].
      unfold din in DIN3. unfold din. apply (bytes_at_agree asegs m3 m4 _ _ DIN3). rewrite zb8_length. fold (zlength inp).
      destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
      pose proof (iog_iS _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPiS. pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0. unfold apart in SEPiS.
      eapply agree_iv_munch; [exact MU4| lia| lia|]. cbn [disjoint_from]. clear - GRw GRh GRl GRwa GRha GRla SEPiS NI0. unfold io_low in NI0. lia. }
    unfold KLAT in HKL.
    exact (HKL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F4 fc4 m4 _ _ _ _ _ _ c4 SINV6 Hc4').
Qed.
End TR4.
