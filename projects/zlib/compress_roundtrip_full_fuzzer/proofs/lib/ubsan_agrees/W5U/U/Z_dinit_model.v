(* w5u-carry (       ): U/Z_dinit_model.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b HarnessSmall ZApiInst ZTaint.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
Ltac2 kr_t_Z_dinit_model () := "C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState?set_pending_outC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1ZARefDeflateInitLib3RK0I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes6option00K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState=deflate_state01K47Corelib4Init5Logic2eq01I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface3arrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z5ZProg3blkI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState5cstrm00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition spre (G : N -> Z -> Z) (po : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 15 8) 6 0 8) po.

Lemma RK0_set_po : forall s po, RK0 (set_pending_out s po) = RK0 s.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_dinit_model ()) [] "p'0h09ds_bi_bufi009ds_bi_bufh1;ds_bi_validi01;ds_bi_validh2;ds_bl_counti02;ds_bl_counth3>ds_bl_max_codei03>ds_bl_max_codeh4=ds_bl_tree_dli04=ds_bl_tree_dlh5=ds_bl_tree_fci05=ds_bl_tree_fch6>ds_block_starti06>ds_block_starth7=ds_d_max_codei07=ds_d_max_codeh88ds_depthi088ds_depthh9?ds_dyn_dtree_dli09?ds_dyn_dtree_dlh:?ds_dyn_dtree_fci0:?ds_dyn_dtree_fch;?ds_dyn_ltree_dli0;?ds_dyn_ltree_dlh<?ds_dyn_ltree_fci0<?ds_dyn_ltree_fch==ds_good_matchi0==ds_good_matchh>9ds_gzheadi0>9ds_gzheadh?:ds_gzindexi0?:ds_gzindexh@<ds_hash_bitsi0@<ds_hash_bitshA<ds_hash_maski0A<ds_hash_maskhB=ds_hash_shifti0B=ds_hash_shifthC<ds_hash_sizei0C<ds_hash_sizehD7ds_headi0D7ds_headhE;ds_head_blki0E;ds_head_blkhF7ds_heapi0F7ds_heaphG;ds_heap_leni0G;ds_heap_lenhH;ds_heap_maxi0H;ds_heap_maxhI=ds_high_wateri0I=ds_high_waterhJ8ds_ins_hi0J8ds_ins_hhK9ds_inserti0K9ds_inserthL=ds_l_max_codei0L=ds_l_max_codehM=ds_last_flushi0M=ds_last_flushhN8ds_leveli0N8ds_levelhO>ds_lit_bufsizei0O>ds_lit_bufsizehP<ds_lookaheadi0P<ds_lookaheadhQBds_match_availablei0QBds_match_availablehR?ds_match_lengthi0R?ds_match_lengthhS>ds_match_starti0S>ds_match_starthT:ds_matchesi0T:ds_matcheshUCds_max_chain_lengthi0UCds_max_chain_lengthhVAds_max_lazy_matchi0VAds_max_lazy_matchhW9ds_methodi0W9ds_methodhX=ds_nice_matchi0X=ds_nice_matchhY:ds_opt_leni0Y:ds_opt_lenhZ:ds_pendingi0Z:ds_pendingh[>ds_pending_bufi0[>ds_pending_bufh\Bds_pending_buf_blki0\Bds_pending_buf_blkh]Cds_pending_buf_sizei0]Cds_pending_buf_sizeh^>ds_pending_outi0^>ds_pending_outh_7ds_previ0_7ds_prevh`;ds_prev_blki0`;ds_prev_blkha>ds_prev_lengthi0a>ds_prev_lengthhb=ds_prev_matchi0b=ds_prev_matchhc;ds_self_blki0c;ds_self_blkhd=ds_static_leni0d=ds_static_lenhe9ds_statusi0e9ds_statushf;ds_strategyi0f;ds_strategyhg7ds_strmi0g7ds_strmhh;ds_strstarti0h;ds_strstarthi:ds_sym_endi0i:ds_sym_endhj;ds_sym_nexti0j;ds_sym_nexthk9ds_w_bitsi0k9ds_w_bitshl9ds_w_maski0l9ds_w_maskhm9ds_w_sizei0m9ds_w_sizehn9ds_windowi0n9ds_windowho=ds_window_blki0o=ds_window_blkhp>ds_window_sizei0p>ds_window_sizehq7ds_wrapi0q7ds_wraphr2pohs1si0r1dp;2p;1p;3p;rg0000j25Tg001Wj10Tg0037j32Tg003Qj11Tg0043lr4Tg005Zj23Tg0064R0g007[R1P0f0R2f1R3'5#0%02520P3g0089R4g009NR5%15R5g00:bfqR6fpR7foR8fnR9fmR:flR;fkR<fjR=fiR>fhR?fgR@ffRAfeRBfdRCfcRDfbREfaRFf`RGf_RHf^RIf]RJf\RKf[RLfZRMfYRNfXROfWRPfVRQfURRfTRSfSRTfRRUfQRVfPRWfORXfNRYfMRZfLR[fKR\fJR]fIR^fHR_fGR`fFRafERbfDRcfCRdfBRefARff@Rgf?Rhf>Rif=Rjf<Rkf;Rlf:Rmf9Rnf8Rof7Rpf6Rqf5Rrf4Rsf3Rtf2RuP3P2Mr4#0,30WgX\5XE5X`5WoWcXI1X11X01XK1XT1Xd1XY1Xi1Xj1XO1X84XH1XG1XF4X24X31X71XL1X44X54X94X:4X;4X<4XX1X=1Xf1XN1XV1XU1Xa1XP1XS1Xh1XQ1Xb1XR1X61XB1XA1X@1XC1XJ1XD4X_4Xp1Xn4Xl1Xk1Xm1XM1XW1X?1X>1Xq1XZ1X^1X]1W[Xe1P6P7P8P9P:P;P<P=P>P?P@PAPBPCPDPEPFPGPHPIPJPKPLPMPNPOPPPQPRPSPTPUPVPWPXPYPZP[P\P]P^P_P`PaPbPcPdPePfPgPhPiPjPkPlPmPnPoPpPqPrPsPtPuP3P2Orn0110r0001r010e10[10]10^10Z10q10>10?10W10M10m10k10l10n10p10_10D10J10C10@10A10B10610R10b10Q10h10S10P10a10U10V10N10f10=10X10<10;10:10910510410L10710310210F10G10H10810O10j10i10Y10d10T10K10010110I10c10o10`10E10\10gWrWso"). Qed.

Local Notation wz := (Z_to_bv 64).

Definition s_raw (G : N -> Z -> Z) : deflate_state := ds_of_oracle (G 0%N) 0%N dinit_cs.

