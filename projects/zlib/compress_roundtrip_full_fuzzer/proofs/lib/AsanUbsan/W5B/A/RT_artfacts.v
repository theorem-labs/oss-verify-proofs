(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_artfacts.v, from W5A md5                                  *)
(* w5a-carry (            ): A/RT_artfacts.v, source md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_artfacts () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep5ART_AI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6framesC46Stdlib5Lists4List2InC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep9sep_frameK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7fs_sizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_release9fsb_grantC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_FSBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8grant_okC56Stdlib6ZArith6BinInt1Z6moduloC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2or00K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout?K_LOW_SHADOW_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout@K_HIGH_SHADOW_hiC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8SEGTOP_AK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4rtsA00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes3nat00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface3rtsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface3ARTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7rt_liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts<rta_acc_liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts>rta_live_slackC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface6rt_sp0C56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts=rta_acc_stackC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_facts0>rta_live_rangeC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts=rta_live_disjC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9rt_framesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts@rta_frames_rangeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_releaseArta_frame_releaseC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts@rta_frames_alignC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts?rta_frames_disjC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_factsArta_fshadow_apartC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts;rta_got_libc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_artfacts=rta_frames_hiK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9art_facts01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep3RTAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_facts0Arta_client_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep@ART_client_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_facts0<rta_with_fdsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_facts0>rta_mat_stableC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts>rta_acc_staticC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_facts0=rta_sp0_rangeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_facts0;rta_sp0_winC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts<rta_acc_litsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9STACK_WINC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface:USTACK_TOP".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma rta_frames_hi : forall Σ m f k, ART_A Σ m -> In (f, k) (frames Σ) -> f + fs_size k <= 0x7fff7000 \/ 0x10007fff8000 <= f.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_artfacts ()) [] "h01Hh12_Hh24__x1h34__x2h44__x3h52G4h62HAh73Hinh82X1h92X2h:3_H0h;3_H1h<3_H2h=7__arithh>4__ffh?8__varmaph@5__withA1ahB1fhC1khD1mhE2Σp;1p;2p;4p;3p;6p;7p;8g0000j10Tg000Uj1RTg0013j1QTg001Vj1sTg0028j2jTg003Xj2eTg0048j4aTg004Xj1^Tg006;j3\Tg006Rj6[Tg0086j14Tg008[j1@Tg0099j21Tg009Vj13Tg00;:j3_Tg00<bj18Tg00>Bj17Tg00?dj3]Tg00AIj2ITg00Aij1CTg00CMR0j26Tg00Chj25Tg00DDj1GTg00Dcj2ETg00ELj3MTg00F5j2XTg00Faj1rTg00GAj3WTg00Gaj1qTg00HAj2VTg00H_j4pTg00I=j1oTg00I[j1nTg00JFj2PTg00Jij2LTg00KLj3OTg00Koj1iTg00LQj2gTg00M3j2fTg00MMj2dTg00N9j3TTg00NSj3hTg00O2j4cTg00Odj2kTg00P@j2KTg00PZj4bTg00QEj7lTg00Qij7mTg00RMj8`Tf0R1#0#0p=F%81#7p=2%01#0#0#0p=D%01#0#0#0#0#0#0#0p=H%41#4p=Sg00S1R2/k1p=>f2R3f1R4'5/61p=:1134/51p==%41#4#4#4p=?f4R5f3R6'1/531541'Kp=9g00SOR7?T12p=Jg00Sm,54g00UW/51'Kp=;1534g00WBR8/51'Kp=<1581p=Z1163/54/K1p=YP7P4g00XgP1Cbp=BP4g00YNR8g00YmR9P9g00ZMR:P1g00ZmFlp=AP3P8P9P9P:P4P1Fmp=UP6P8P9P9P:P3P4P1G`p=Ng00[Mg00]0R8#0R;#0R<#0R=#0#FR>#R#Q%R=#Q#s[g00]UR=1j631e7=P7P=P3P4Ca%^53\f5R=P5P4P6P3P1E[%2=R?%4<#D#H#@R<'1%33R@,16%S;#D#4#F#4#D#H#@RA,1?%>@3:7:6P0f6R@#2R??=<5%36RB,1511?A%>B3:P=%35%48RB#4#?#?#?#0#4#S#D#H#@R?%F>#DR>#0RC#?#?#?#?#0#F#D#H#@RDP=D9P1f8R=#2?=<@f7RE%3@R@'1f9RF#2/1A%>@3:P0%3EREf:R@#2/1A5==%>EPF%3=P?PDPFD9P1%3Ff<#2/1A5=@%3@#>f>RFf=R=;_@%8FR@%7@;]AP0f?#8R@#7RE#>%@>R>,IE#J11EARG%C@1;GE%0C#F#@RC=<GE'63:'6PF%3=P?PDPFD9P1fARF#2#>fBR=#8RG#7RE/I>#J11EAR@%CG1;@EA<@CE'63:'6P0fCR@#8RE#7RG/I>#J11GARH%CE1;HGA<HCG'63:P=%3FP?PDP=D9P1fER=#2/I>#JfFR>#8RF#7RH/1ARG%CF1;GHA<GCH'63:P0fGRG#8RH#7RF/1ARE%CH'51;EFA<ECF'6P>%3=P?PDP>D9P1fIR>#8R=#7%C=7=AfJR=#2RE/1ARF/;EA<FCE'6P0fK#2R0/1ARF/;0A<FC0P=%3>P?PDP=D9P1fMR=#2R>/1A/;>fNR>#2RFPAPC%ZFCYg00^4RFg00^`RC#GR0#GRE#GRH#G,E7RI1E7E1E7C5M75M7g00_?RC'X1E7H1E705M79M7I/XC%rF5WF3W%qFP71V73P41V76Cp%o7%n7RF1P7BRB1L7A5O7RC1L7?RI'B,AF1L7DR0/BB,AF5UF%i9R9PF1P78R81P7;5O7R;/BC,AFP9PF1L7<9O7B/B8,AFP91B;I,AF1B08,AF5UFCNCNCN1gF:P1P3g00_kRFg00`KR:'f1d13=TF:dAh724Ccb>b?b@X27X37X47P3PAP?PDP3D9116A9=43A=5<3P6P5P?PDP6D9[[[^27^37^47P1fP#2%3=P>P3P@PGO6b=W<W5P4P1O2n2001000000121000000W0W;P4P1O2n2001000000121000000W0W:P4P1O2n2001000000121000000W0W1P4P1O2n2001000000121000000b0W1W9P4P1O2n2001000000121000000W0W8P4P1O2n2001000000121000000bAW7W6WCXB7WDWEo"). Qed.

Lemma rta_frames_wr : forall Σ m f k, ART_A Σ m -> In (f, k) (frames Σ) ->
  wr_at asegs m f (fs_size k - 8) /\ wr_at asegs m (shad f) (fs_size k / 8).
Proof.
  intros Σ m f k HA Hin. pose proof (ART_fs Σ m HA) as (_ & _ & _ & _ & _ & _ & _ & FB).
  unfold fs_busy in FB. rewrite Forall_forall in FB. destruct (FB (f, k) Hin) as (p & _ & (W0 & W1 & W2) & W3 & _).
  cbn [fst snd] in W0, W1, W2, W3. split; [|exact W3].
  split; [exact W0|]. split; [lia|]. intros i Hi. apply W2. lia.
Qed.

Lemma rta_vsh_bytes : forall Σ m, ART_A Σ m -> bytes_at asegs m (shad (l_ceil (lay Σ))) (l_vsh (lay Σ)).
Proof.
  intros Σ m HA. destruct (ART_shadow Σ m HA) as ((BC & B) & _). pose proof (rta_sp0 Σ m HA) as (_ & X3).
  assert (MA : l_ACEIL (lay Σ) mod 8 = 0) by (unfold l_ACEIL, rtA_sp0, STACK_WIN in *; Z.div_mod_to_equations; lia).
  assert (MC : l_ceil (lay Σ) mod 8 = 0) by (unfold l_ceil; change (2 ^ 47) with 140737488355328; Z.div_mod_to_equations; lia).
  apply (bytes_at_app asegs) in B. destruct B as (_ & B).
  unfold R_glue_defs.zrun in B. rewrite repeat_length, Z2Nat.id in B by (Z.div_mod_to_equations; lia).
  replace (shad (l_ACEIL (lay Σ)) + (l_ceil (lay Σ) - l_ACEIL (lay Σ)) / 8) with (shad (l_ceil (lay Σ))) in B
    by (unfold shad; Z.div_mod_to_equations; lia).
  exact B.
Qed.

Theorem rta_art_facts : art_facts RTA.
Proof.
  apply mkAF.
  - exact rta_client_consts.
  - exact ART_client_frame.
  - exact rta_with_fds.
  - exact rta_mat_stable.
  - intros Σ m p n HA Hin. exact (rta_acc_live Σ m HA p n Hin).
  - intros Σ m p n HA Hin. exact (rta_live_slack Σ m HA p n Hin).
  - intros Σ m a n HA H1 H2. exact (rta_acc_stack Σ m HA a n H1 H2).
  - exact rta_acc_static.
  - intros Σ m p n HA Hin. exact (rta_live_range Σ m p n HA Hin).
  - intros Σ m p1 n1 p2 n2 l1 l2 HA E Hin. exact (rta_live_disj Σ m HA p1 n1 p2 n2 l1 l2 E Hin).
  - intros Σ m f k HA Hin. exact (rta_frames_range Σ m HA f k Hin).
  - exact rta_sp0_range.
  - exact rta_sp0_win.
  - intros Σ m f k fr HA E. exact (rta_frame_release Σ m f k fr HA E).
  - intros Σ m f k HA Hin. exact (rta_frames_align Σ m HA f k Hin).
  - intros Σ m f1 k1 f2 k2 l1 l2 HA E Hin. exact (rta_frames_disj Σ m HA f1 k1 f2 k2 l1 l2 E Hin).
  - intros Σ m f k HA Hin. exact (rta_fshadow_apart Σ m HA f k Hin).
  - intros Σ m HA. exact (rta_got_lib Σ m HA).
  - exact rta_acc_lits.
  - intros Σ m f k HA Hin. exact (rta_frames_hi Σ m f k HA Hin).
  - intros Σ m f k HA Hin. exact (rta_frames_wr Σ m f k HA Hin).
  - intros Σ m HA. exact (rta_vsh_bytes Σ m HA).
Qed.
