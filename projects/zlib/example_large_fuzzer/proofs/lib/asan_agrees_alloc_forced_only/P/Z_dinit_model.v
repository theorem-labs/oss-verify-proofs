(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b HarnessSmall ZApiInst ZTaint.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_dinit_model () := "C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState?set_pending_outC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1ZARefDeflateInitLib3RK0I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes6option00K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state01K47Corelib4Init5Logic2eq01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5ZProg3blkI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState5cstrm00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z>RefDeflSafeI5b3S5gC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1ZARefDeflateInitLib5s_finC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5Trees7tr_initC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1ZARefDeflateInitLib2LMC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZTaint8dinit_ofC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z>RefDeflSafeI5b6dFg_eqc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P=Z_dinit_model:RK0_set_poc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P=Z_dinit_model4spreI47Corelib7Numbers7BinNums1N00K47Corelib7Numbers7BinNums1N01K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZTaint8dinit_csK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z7DeflateAdeflateStateCheckC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState<ds_hash_sizeI47Corelib4Init5Logic3and00K47Corelib4Init5Logic3and01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dlens01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7zr_strmC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface6zs_msgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface<zs_data_typeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface8zs_adlerC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface;zs_total_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface<zs_total_outK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z8ZApiInst7dstream01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z8ZApiInst4dz_zC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface8MSG_NULLI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface5zstrm00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZTaint8dinit_zrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z8ZApiInst3dz0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZTaint6dz0_ofC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z8ZApiInst3ds0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z8ZApiInst7zd_initI45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dl_SC45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes3nat02K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface8init_u64K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7swrap32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7swrap64K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface8init_u32K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02K47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dlay00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState:INIT_STATEK47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface8init_u16K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell03c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P=Z_dinit_model5s_rawC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep:dsBi_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep9dsC_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep3dltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep3ddtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep3dbtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dblcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dheapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4ddepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z7Deflate9blk_bytesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview3av8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Image5psegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z7Deflate7blk_ushC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4av16C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit6u16arr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition spre (G : N -> Z -> Z) (po : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 15 8) 6 0 8) po.

Lemma RK0_set_po : forall s po, RK0 (set_pending_out s po) = RK0 s.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "p'0h09ds_bi_bufi009ds_bi_bufh1;ds_bi_validi01;ds_bi_validh2;ds_bl_counti02;ds_bl_counth3>ds_bl_max_codei03>ds_bl_max_codeh4=ds_bl_tree_dli04=ds_bl_tree_dlh5=ds_bl_tree_fci05=ds_bl_tree_fch6>ds_block_starti06>ds_block_starth7=ds_d_max_codei07=ds_d_max_codeh88ds_depthi088ds_depthh9?ds_dyn_dtree_dli09?ds_dyn_dtree_dlh:?ds_dyn_dtree_fci0:?ds_dyn_dtree_fch;?ds_dyn_ltree_dli0;?ds_dyn_ltree_dlh<?ds_dyn_ltree_fci0<?ds_dyn_ltree_fch==ds_good_matchi0==ds_good_matchh>9ds_gzheadi0>9ds_gzheadh?:ds_gzindexi0?:ds_gzindexh@<ds_hash_bitsi0@<ds_hash_bitshA<ds_hash_maski0A<ds_hash_maskhB=ds_hash_shifti0B=ds_hash_shifthC<ds_hash_sizei0C<ds_hash_sizehD7ds_headi0D7ds_headhE;ds_head_blki0E;ds_head_blkhF7ds_heapi0F7ds_heaphG;ds_heap_leni0G;ds_heap_lenhH;ds_heap_maxi0H;ds_heap_maxhI=ds_high_wateri0I=ds_high_waterhJ8ds_ins_hi0J8ds_ins_hhK9ds_inserti0K9ds_inserthL=ds_l_max_codei0L=ds_l_max_codehM=ds_last_flushi0M=ds_last_flushhN8ds_leveli0N8ds_levelhO>ds_lit_bufsizei0O>ds_lit_bufsizehP<ds_lookaheadi0P<ds_lookaheadhQBds_match_availablei0QBds_match_availablehR?ds_match_lengthi0R?ds_match_lengthhS>ds_match_starti0S>ds_match_starthT:ds_matchesi0T:ds_matcheshUCds_max_chain_lengthi0UCds_max_chain_lengthhVAds_max_lazy_matchi0VAds_max_lazy_matchhW9ds_methodi0W9ds_methodhX=ds_nice_matchi0X=ds_nice_matchhY:ds_opt_leni0Y:ds_opt_lenhZ:ds_pendingi0Z:ds_pendingh[>ds_pending_bufi0[>ds_pending_bufh\Bds_pending_buf_blki0\Bds_pending_buf_blkh]Cds_pending_buf_sizei0]Cds_pending_buf_sizeh^>ds_pending_outi0^>ds_pending_outh_7ds_previ0_7ds_prevh`;ds_prev_blki0`;ds_prev_blkha>ds_prev_lengthi0a>ds_prev_lengthhb=ds_prev_matchi0b=ds_prev_matchhc;ds_self_blki0c;ds_self_blkhd=ds_static_leni0d=ds_static_lenhe9ds_statusi0e9ds_statushf;ds_strategyi0f;ds_strategyhg7ds_strmi0g7ds_strmhh;ds_strstarti0h;ds_strstarthi:ds_sym_endi0i:ds_sym_endhj;ds_sym_nexti0j;ds_sym_nexthk9ds_w_bitsi0k9ds_w_bitshl9ds_w_maski0l9ds_w_maskhm9ds_w_sizei0m9ds_w_sizehn9ds_windowi0n9ds_windowho=ds_window_blki0o=ds_window_blkhp>ds_window_sizei0p>ds_window_sizehq7ds_wrapi0q7ds_wraphr2pohs1si0r1dp;2p;1p;3p;rg0000R0p4p70p1001Lp4p710p8g001jj25Tg003Xj10Tg005?j32Tg005Yj11Tg006;lr4Tg007ij23Tg008CR1g00:1R2P1f0R3f1R4'5#0%03521P4g00:OR5%15R5g00;jfqR6fpR7foR8fnR9fmR:flR;fkR<fjR=fiR>fhR?fgR@ffRAfeRBfdRCfcRDfbREfaRFf`RGf_RHf^RIf]RJf\RKf[RLfZRMfYRNfXROfWRPfVRQfURRfTRSfSRTfRRUfQRVfPRWfORXfNRYfMRZfLR[fKR\fJR]fIR^fHR_fGR`fFRafERbfDRcfCRdfBRefARff@Rgf?Rhf>Rif=Rjf<Rkf;Rlf:Rmf9Rnf8Rof7Rpf6Rqf5Rrf4Rsf3Rtf2RuP4P3Mr4#0,31WgX\5XE5X`5WoWcXI2X12X02XK2XT2Xd2XY2Xi2Xj2XO2X80XH2XG2XF0X20X32X72XL2X40X50X90X:0X;0X<0XX2X=2Xf2XN2XV2XU2Xa2XP2XS2Xh2XQ2Xb2XR2X62XB2XA2X@2XC2XJ2XD0X_0Xp2Xn0Xl2Xk2Xm2XM2XW2X?2X>2Xq2XZ2X^2X]2X[0Xe2P6P7P8P9P:P;P<P=P>P?P@PAPBPCPDPEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPXPYPZP[P\P]P^P_P`PaPbPcPdPePfPgPhPiPjPkPlPmPnPoPpPqPrPsPtPuP4P3Orn0110r0001r010e10[10]10^10Z10q10>10?10W10M10m10k10l10n10p10_10D10J10C10@10A10B10610R10b10Q10h10S10P10a10U10V10N10f10=10X10<10;10:10910510410L10710310210F10G10H10810O10j10i10Y10d10T10K10010110I10c10o10`10E10\10gWrWso"). Qed.

Lemma dinit_state_eq : forall G po, LM (tr_init (RK0 (spre G po))) = dinit_of G.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11dh22pop;1p;>p;4p;3p;Ap;2p;6g00=Pj10Tg00=nj12Tg00>Sj15Tg00?8j11Tg00?Vl>?Tg00A:j4;Tg003Xj17Tg00Bcj14Tg00DBj16Tg00Ehj18Tg005?j33Tg00GIlA9Tg001jj2:Tg00I0j2>Tg001Lj6=Tg00JZj2<Tg00L>g00:1R0P0[[g008CR1g00L\R2g00M:R3#0R4%23R5#0R6%53R7#0R8%25R5#0R9f1R:P2O1R;P:P4O1R<P:P6O1R=P:P8O1R>P:P9O1R?g00M_R@%13R3%57#5#1RA%25#1R5M>?%27#1R7g00O@RBP5C;RC#7RDf0RE#4#6f2#8531X11P2P4P6P8P9P;P<P=P>P?P@P3PAP5P7PBP5MA9%4D#6%8:RD531e1:CE#71>CEE=1<:E#7#4#6=31DeX20W0o"). Qed.

Lemma spre_facts : forall G po,
  deflateStateCheck (spre G po) = false /\ ds_wrap (spre G po) = 1 /\ ds_level (spre G po) = 6
  /\ ds_w_size (spre G po) = 32768 /\ ds_hash_size (spre G po) = 32768.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh12pop;2p;1p;3p;4g00JZj2=Tg00O^j1<Tg005?j31Tg00QIj17Tg00?8j16Tg00Roj1;Tg00>Sj1:Tg00=nj12Tg00TVj19Tg00V>j18Tg00Wij25Tg007ij23Tg00XDj44Tf0R0#2#2p=0g00L>g00:1R1P1[[g00X_R2f1/=0R0#<g00Y?R331%70g00M:R4#6R5511R6%;0%:4#2#6R7511R8%90%24#0#0#0#0#0#0#0#6R4511R9%80=114R0'5R:'5R;'51323P6P;1315P8P:1317P9P01314R4P4C4C4C4C4X11W0o"). Qed.

Lemma spre_lens : forall G po, dlens (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh12pop;2p;1p;>g00JZj27Tg00=nj11Tg00>Sj10Tg00?8j14Tg00Y_l>6Tg007ij25Tf0R0#1#1p=2g00:1R1/50p=3g00L>P1\1[f1/70g00M:R0#2R2#1R3#0#0#0#0#1#0#4#3R4P4%00#0#0#1#0#4#3R0P0%02#0#0#4#3R2P2%13R3#4#3P4P4%13#2#2#2#2#2R3#1#4#3R4%43#3R3P3P4M>6X11W0o"). Qed.

Lemma dz_init_scalars : zs_msg (dz_z zd_init) = MSG_NULL /\ zs_data_type (dz_z zd_init) = 2 /\ zs_adler (dz_z zd_init) = 1
  /\ zs_total_in (dz_z zd_init) = 0 /\ zs_total_out (dz_z zd_init) = 0.
Proof.
  unfold zd_init, dz_z, dz0, dinit0.
  vm_compute.
  repeat split; reflexivity.
Qed.

Local Notation wz := (Z_to_bv 64).

Definition s_raw (G : N -> Z -> Z) : deflate_state := ds_of_oracle (G 0%N) 0%N dinit_cs.

Lemma spre_A_cells : forall G po L h1 h2 h3 h4 h5,
  dsA_cells L (spre G po) h1 h2 h3 h4 h5 =
  [C8 (wz (dl_S L)); C4 (wz INIT_STATE); CB 4 h1;
   C8 (wz (dl_Ab L)); C8 (wz 65536); C8 (wz (dl_Ab L + po));
   C8 (wz (init_u64 (G 0%N) 40 0)); C4 (wz 1); CB 4 h2; C8 (wz 0); C8 (wz (init_u64 (G 0%N) 64 0));
   C1 (Z_to_bv 8 8); CB 3 h3;
   C4 (wz (swrap32 (init_u32 (G 0%N) 76 0)));
   C4 (wz 32768); C4 (wz 15); C4 (wz 32767); CB 4 h4;
   C8 (wz (dl_Aw L)); C8 (wz (init_u64 (G 0%N) 104 0));
   C8 (wz (dl_Ap L)); C8 (wz (dl_Ah L)); C4 (wz (init_u32 (G 0%N) 128 0));
   C4 (wz 32768); C4 (wz 15); C4 (wz 32767); C4 (wz 5); CB 4 h5;
   C8 (wz (swrap64 (init_u64 (G 0%N) 152 0)));
   C4 (wz (init_u32 (G 0%N) 160 0));
   C4 (wz (init_u32 (G 0%N) 164 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 168 0)));
   C4 (wz (init_u32 (G 0%N) 172 0));
   C4 (wz (init_u32 (G 0%N) 176 0));
   C4 (wz (init_u32 (G 0%N) 180 0));
   C4 (wz (init_u32 (G 0%N) 184 0));
   C4 (wz (init_u32 (G 0%N) 188 0));
   C4 (wz (init_u32 (G 0%N) 192 0)); C4 (wz 6);
   C4 (wz 0); C4 (wz (init_u32 (G 0%N) 204 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 208 0)))].
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Lh22h1h32h2h42h3h52h4h62h5h72pop;1p;2p;3g00=nj10Tg00=Pj1HTg011oj1UTg012Rj1ETg0132j1WTg014Oj23Tg0155j1?Tg015Tj2;Tg0174j1MTg018Rj2ITg00>Sj11Tg00?8j12Tg018oj3BTg01:Pj1ATg01<0j1VTg01=Pj1CTg01?0j1TTg01@Nj1STg01Alj1RTg01CJj1OTg01Djj1LTg007ij2QTg01EJj3<Tg01Fkj1:Tg01HKj35Tf0R0#0#0p=4f1R1/30#Ap=G%20,31p=>%10#1p=9%20g00O@R25<1p=D1310#:p=@%00#2p=Pf2R3%00#2=<12'3p=Ng01HkR4%:1;50p==f3R5%01#2=<32'3#:=540p=7%:3%:1=540554p=FA54109543p=8A<312,35#:=540p=K1331#A=540p=6%A1=540p=Jg00L>g00:1R6P6[[g01JKg00M:R7#0R8#0R9#0R:#HR;#U#ER<%E4%0:#4R=#HR>f5R?#Wg01Kj,3>g01MS#?#?#?R@#?RAf4';%M?RB,G>%0=RC#4#4#4#4RD#0,>>f6,IBf7g00L\O1RB%18R8#0RE#0RF#0RG#2;B21>>71;A513>2R5#A%2==BB21>;:#V1;@3%99#4R9,DB#C,3>%2D,@>RD%17R7#9R@#2,@>R3%1@#9#9#9#9#9#2,@>R@1;A1%T?%07R7#1#0#4R1#2=BB2%S?%R?P>PB%2C%28,@>1;A0%P9=BB2#O,G>P>PB%0GP>PB%1F#0%1ERE#0#4,DB#C,3>%1E#09N>BP>PB%18R8#0RE#4P>PB%1E#0P>PB%18R8#4P>PB%18#0P>PB%07R8#0#41>>7P>PB%98#0%01,DB#C,3>%L4'=C77F5C7C7C7C7C73FC7C73858@98D3CK56>56>56>56>3838'=3856>38'=56>56>'J38'=36'QX6<X5<X4<X3<W2W1X76W0o"). Qed.

Lemma spre_D_cells : forall G po L h0 h1 h2 h3 h4,
  dsD_cells L (spre G po) h0 h1 h2 h3 h4 =
  [CB 7 h0; C8 (wz (dl_Ab L + 16384));
   C4 (wz 16384); C4 (wz (init_u32 (G 0%N) 5900 0));
   C4 (wz 49149); CB 4 h1;
   C8 (wz (init_u64 (G 0%N) 5912 0));
   C8 (wz (init_u64 (G 0%N) 5920 0));
   C4 (wz (init_u32 (G 0%N) 5928 0));
   C4 (wz (init_u32 (G 0%N) 5932 0));
   C2 (wz (init_u16 (G 0%N) 5936 0)); CB 2 h2;
   C4 (wz (swrap32 (init_u32 (G 0%N) 5940 0)));
   CB 4 h3; C4 (wz 0);
   C8 (wz 0);
   CB 4 h4; C4 (wz 0)].
Proof.
  unfold dsD_cells.
  reflexivity.
Qed.

Lemma spre_Bi_cells : forall G po, dsBi_cells (spre G po) = dsBi_cells (s_raw G).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh12d1h22d2h32d3h42d4h52d5h62d6h72h1h82h2h92h3h:2pop;1p;2g00=nj10Tg00=Pj13Tg011oj12Tg012Rj11Tg01Q3j16Tg01RXj15Tg007ij24Tg00L>g00:1R0P0[[g00M:#0#0#0R1#0#0#0#3#2R2%31#2#1R1g01Hk#1^91^81]7^62^52^42^32^22]1f1#6#5'4X:0W0o"). Qed.
Lemma spre_C_cells : forall G po, dsC_cells (spre G po) = dsC_cells (s_raw G).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh12pop;1p;2g012Rj13Tg01Q3j12Tg01T;j10Tg007ij21Tg00L>g00:1R0P0[[g01Hk#3f1#2#0'1X10W0o"). Qed.
Lemma spre_lt : forall G po m L, dlt m L (s_raw G) -> dlt m L (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Hh21Lh31mh42pop;1p;3g00=nj10Tg00=Pj12Tg011oj11Tg005Yj13Tg01Q3j15Tg01U]j34Tg00L>g00:1R0P0[[g00M:#0#0#0R1#0#0#0#2#1%21#1#3[g01JKf1f0R1f3#534P1W1W2W3X40W0o"). Qed.
Lemma spre_dt : forall G po m L, ddt m L (s_raw G) -> ddt m L (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Hh21Lh31mh42pop;1p;3g00=nj10Tg00=Pj12Tg011oj11Tg005Yj13Tg01Q3j15Tg01W9j34Tg00L>g00:1R0P0[[g00M:#0#0#0R1#0#0#0#2#1%21#1#3[g01JKf1f0R1f3#534P1W1W2W3X40W0o"). Qed.
Lemma spre_bt : forall G po m L, dbt m L (s_raw G) -> dbt m L (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Hh21Lh31mh42pop;1p;3g00=nj10Tg00=Pj12Tg011oj11Tg005Yj13Tg01Q3j15Tg01XUj34Tg00L>g00:1R0P0[[g00M:#0#0#0R1#0#0#0#2#1%21#1#3[g01JKf1f0R1f3#534P1W1W2W3X40W0o"). Qed.
Lemma spre_blc : forall G po m L, dblc m L (s_raw G) -> dblc m L (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Hh21Lh31mh42pop;1p;3g00=nj10Tg00=Pj12Tg011oj11Tg005Yj13Tg01Q3j15Tg01Z1j34Tg00L>g00:1R0P0[[g00M:#0#0#0R1#0#0#0#2#1%21#1#3[g01JKf1f0R1f3#534P1W1W2W3X40W0o"). Qed.
Lemma spre_heap : forall G po m L, dheap m L (s_raw G) -> dheap m L (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Hh21Lh31mh42pop;1p;3g00=nj10Tg00=Pj12Tg011oj11Tg005Yj13Tg01Q3j15Tg01[Nj34Tg00L>g00:1R0P0[[g00M:#0#0#0R1#0#0#0#2#1%21#1#3[g01JKf1f0R1f3#534P1W1W2W3X40W0o"). Qed.
Lemma spre_dep : forall G po m L, ddep m L (s_raw G) -> ddep m L (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Hh21Lh31mh42pop;1p;3g00=nj10Tg00=Pj12Tg011oj11Tg005Yj13Tg01Q3j15Tg01\lj34Tg00L>g00:1R0P0[[g00M:#0#0#0R1#0#0#0#2#1%21#1#3[g01JKf1f0R1f3#534P1W1W2W3X40W0o"). Qed.

Lemma spre_win : forall G po m L, u8arr psegs m (dl_Aw L) (av8 (blk_bytes (G 1%N) 65536) 65536) -> dwin m L (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Hh21Lh31mh42poh51xp;1p;2p;4g00=nj11Tg00=Pj12Tg011oj13Tg005Yj19Tg01?0j18Tg00?8j17Tg01^Ij24Tg01_lj25Tg01aIj46Tf0R0#1#1p=0g00L>g00:1R1P1[]5g00M:R2#1#0R3#1#0R4#2#3%23#3#9[g01JKg01bff1%80f3%22O1%04#0#0#0#0#7R4'4/54C6P0W1W2W3X41W0o"). Qed.
Lemma spre_prev : forall G po m L, u16arr psegs m (dl_Ap L) (av16 (blk_ush (G 2%N) 32768) 32768) -> dprev m L (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Hh21Lh31mh42poh51xp;1p;2p;4g00=nj11Tg00=Pj12Tg011oj13Tg005Yj19Tg01@Nj18Tg00?8j17Tg01dEj24Tg01efj25Tg01gDj46Tf0R0#1#1p=0g00L>g00:1R1P1[]5g00M:#1R2#0R3#1#0R4#2#3%23#3#9[g01JKg01bff1%80f3%22O1%14#0#0#0#0#7R4'4/54C6P0W1W2W3X41W0o"). Qed.
Lemma spre_head : forall G po m L, u16arr psegs m (dl_Ah L) (av16 (blk_ush (G 3%N) 32768) 32768) -> dhead m L (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Hh21Lh31mh42poh51xp;1p;2p;4g00=nj11Tg00=Pj12Tg011oj13Tg005Yj1:Tg01Alj19Tg00>Sj18Tg00?8j15Tg01dEj26Tg01efj27Tg01gDj44Tf0R0#1#1p=0g00L>g00:1R1P1[]5g00M:R2#1#0R3#1#0R4#2#3%23#3#:[g01JKg01bff1%90f3%82#2O1%14#0#0#0#0#5R4'6/74C4P0W1W2W3X41W0o"). Qed.
Lemma spre_pend : forall G po m L, u8arr psegs m (dl_Ab L) (av8 (blk_bytes (G 4%N) 65536) 65536) -> dpend m L (spre G po).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "h01Gh11Hh21Lh31mh42poh51xp;1p;2p;4g00=nj11Tg00=Pj12Tg011oj13Tg005Yj19Tg0174j18Tg00?8j17Tg01^Ij24Tg01_lj25Tg01aIj46Tf0R0#1#1p=0g00L>g00:1R1P1[]5g00M:#0R2#1R3#1#0R4#2#3%23#3#9[g01JKg01bff1%80f3%22O1%04#0#0#0#0#7R4'4/54C6P0W1W2W3X41W0o"). Qed.
