(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_artfacts.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 21 of its 58 lines of code are new or changed and 52 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_artfacts.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface RT_state RT_rep RT_facts0 RT_sep RT_facts RT_release.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_artfacts () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C5ARocqVerifyHarness?AgentSubmission1B6RT_rep5ART_AI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C5ARocqVerifyHarness?AgentSubmission1B8RT_state6framesC46Stdlib5Lists4List2InC5ARocqVerifyHarness?AgentSubmission1B6RT_sep9sep_frameK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC5ARocqVerifyHarness?AgentSubmission1B8RT_iface7fs_sizeC5ARocqVerifyHarness?AgentSubmission1B:RT_release9fsb_grantC5ARocqVerifyHarness?AgentSubmission1B8RT_state3layC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_FSBC5ARocqVerifyHarness?AgentSubmission1B8RT_state8grant_okC56Stdlib6ZArith6BinInt1Z6moduloC5ARocqVerifyHarness?AgentSubmission1B8RT_state7l_ACEILI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2or00K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C5ARocqVerifyHarness?AgentSubmission1B6Layout?K_LOW_SHADOW_loC5ARocqVerifyHarness?AgentSubmission1B6Layout@K_HIGH_SHADOW_hiC5ARocqVerifyHarness?AgentSubmission1B8RT_iface8SEGTOP_AK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I5ARocqVerifyHarness?AgentSubmission1B8RT_state4rtsA00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes3nat00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C5ARocqVerifyHarness?AgentSubmission1B8RT_iface3rtsC5ARocqVerifyHarness?AgentSubmission1B8RT_iface3ARTC5ARocqVerifyHarness?AgentSubmission1B8RT_iface7rt_liveC5ARocqVerifyHarness?AgentSubmission1B8RT_facts<rta_acc_liveC5ARocqVerifyHarness?AgentSubmission1B8RT_facts>rta_live_slackC5ARocqVerifyHarness?AgentSubmission1B8RT_iface6rt_sp0C56Stdlib6ZArith6BinInt1Z3subC5ARocqVerifyHarness?AgentSubmission1B8RT_facts=rta_acc_stackC5ARocqVerifyHarness?AgentSubmission1B9RT_facts0>rta_live_rangeC47Corelib4Init9Datatypes3appC5ARocqVerifyHarness?AgentSubmission1B8RT_facts=rta_live_disjC5ARocqVerifyHarness?AgentSubmission1B8RT_iface9rt_framesC5ARocqVerifyHarness?AgentSubmission1B8RT_facts@rta_frames_rangeC5ARocqVerifyHarness?AgentSubmission1B:RT_releaseArta_frame_releaseC5ARocqVerifyHarness?AgentSubmission1B8RT_facts@rta_frames_alignC5ARocqVerifyHarness?AgentSubmission1B8RT_facts?rta_frames_disjC5ARocqVerifyHarness?AgentSubmission1B8RT_factsArta_fshadow_apartC5ARocqVerifyHarness?AgentSubmission1B8RT_facts;rta_got_libc5ARocqVerifyHarness?AgentSubmission1B;RT_artfacts=rta_frames_hiK5ARocqVerifyHarness?AgentSubmission1B8RT_iface9art_facts01C5ARocqVerifyHarness?AgentSubmission1B6RT_rep3RTAC5ARocqVerifyHarness?AgentSubmission1B9RT_facts0Arta_client_constsC5ARocqVerifyHarness?AgentSubmission1B6RT_sep@ART_client_frameC5ARocqVerifyHarness?AgentSubmission1B9RT_facts0<rta_with_fdsC5ARocqVerifyHarness?AgentSubmission1B9RT_facts0>rta_mat_stableC5ARocqVerifyHarness?AgentSubmission1B8RT_facts>rta_acc_staticC5ARocqVerifyHarness?AgentSubmission1B9RT_facts0=rta_sp0_rangeC5ARocqVerifyHarness?AgentSubmission1B9RT_facts0;rta_sp0_winC5ARocqVerifyHarness?AgentSubmission1B8RT_facts<rta_acc_litsC5ARocqVerifyHarness?AgentSubmission1B8RT_iface9STACK_WINC5ARocqVerifyHarness?AgentSubmission1B8RT_iface:USTACK_TOP".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma rta_frames_hi : forall Σ m f k, ART_A Σ m -> In (f, k) (frames Σ) -> f + fs_size k <= 0x7fff7000 \/ 0x10007fff8000 <= f.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_artfacts ()) [] "h01Hh12_Hh24__x1h34__x2h44__x3h52G4h62HAh73Hinh82X1h92X2h:3_H0h;3_H1h<3_H2h=7__arithh>4__ffh?8__varmaph@5__withA1ahB1fhC1khD1mhE2Σp;1p;2p;4p;3p;6p;7p;8g0000j10Tg000Uj1RTg0013j1QTg001Vj1sTg0028j2jTg002kj2eTg003Kj4aTg003kj1^Tg004aj3\Tg0058j6[Tg005oj14Tg006Tj1@Tg0072j21Tg007Oj13Tg008Fj3_Tg009Aj18Tg00:4j17Tg00:ij3]Tg00;aj2ITg00<Aj1CTg00=8R0j26Tg00=Sj25Tg00=oj1GTg00>Nj2ETg00?7j3MTg00?`j2XTg00@Lj1rTg00@lj3WTg00ALj1qTg00Alj2VTg00BJj4pTg00Bhj1oTg00CFj1nTg00D1j2PTg00DTj2LTg00E7j3OTg00EZj1iTg00F<j2gTg00F^j2fTg00G8j2dTg00Gdj3TTg00H>j3hTg00H]j4cTg00IOj2kTg00Ikj2KTg00JEj4bTg00K0j7lTg00KTj7mTg00L8j8`Tf0R1#0#0p=F%81#7p=2%01#0#0#0p=D%01#0#0#0#0#0#0#0p=H%41#4p=Sg00L\R2/k1p=>f2R3f1R4'5/61p=:1134/51p==%41#4#4#4p=?f4R5f3R6'1/531541'Kp=9g00M:R7?T12p=Jg00MX,54g00NU/51'Kp=;1534g00OSR8/51'Kp=<1581p=Z1163/54/K1p=YP7P4g00PKP1Cbp=BP4g00Q2R8g00QQR9P9g00R1R:P1g00RQFlp=AP3P8P9P9P:P4P1Fmp=UP6P8P9P9P:P3P4P1G`p=Ng00S1g00SgR8#0R;#0R<#0R=#0#FR>#R#Q%R=#Q#s[g00TLR=1j631e7=P7P=P3P4Ca%^53\f5R=P5P4P6P3P1E[%2=R?%4<#D#H#@R<'1%33R@,16%S;#D#4#F#4#D#H#@RA,1?%>@3:7:6P0f6R@#2R??=<5%36RB,1511?A%>B3:P=%35%48RB#4#?#?#?#0#4#S#D#H#@R?%F>#DR>#0RC#?#?#?#?#0#F#D#H#@RDP=D9P1f8R=#2?=<@f7RE%3@R@'1f9RF#2/1A%>@3:P0%3EREf:R@#2/1A5==%>EPF%3=P?PDPFD9P1%3Ff<#2/1A5=@%3@#>f>RFf=R=;_@%8FR@%7@;]AP0f?#8R@#7RE#>%@>R>,IE#J11EARG%C@1;GE%0C#F#@RC=<GE'63:'6PF%3=P?PDPFD9P1fARF#2#>fBR=#8RG#7RE/I>#J11EAR@%CG1;@EA<@CE'63:'6P0fCR@#8RE#7RG/I>#J11GARH%CE1;HGA<HCG'63:P=%3FP?PDP=D9P1fER=#2/I>#JfFR>#8RF#7RH/1ARG%CF1;GHA<GCH'63:P0fGRG#8RH#7RF/1ARE%CH'51;EFA<ECF'6P>%3=P?PDP>D9P1fIR>#8R=#7%C=7=AfJR=#2RE/1ARF/;EA<FCE'6P0fK#2R0/1ARF/;0A<FC0P=%3>P?PDP=D9P1fMR=#2R>/1A/;>fNR>#2RFPAPC%ZFCYg00TkRFg00UWRC#GR0#GRE#GRH#G,E7RI1E7E1E7C5M75M7g00V6RC'X1E7H1E705M79M7I/XC%rF5WF3W%qFP71V73P41V76Cp%o7%n7RF1P7BRB1L7A5O7RC1L7?RI'B,AF1L7DR0/BB,AF5UF%i9R9PF1P78R81P7;5O7R;/BC,AFP9PF1L7<9O7B/B8,AFP91B;I,AF1B08,AF5UFCNCNCN1gF:P1P3g00VbRFg00WBR:'f1d13=TF:dAh724Ccb>b?b@X27X37X47P3PAP?PDP3D9116A9=43A=5<3P6P5P?PDP6D9[[[^27^37^47P1fP#2%3=P>P3P@PGO6b=W<W5P4P1O2n2001000000121000000W0W;P4P1O2n2001000000121000000W0W:P4P1O2n2001000000121000000W0W1P4P1O2n2001000000121000000b0W1W9P4P1O2n2001000000121000000W0W8P4P1O2n2001000000121000000bAW7W6WCXB7WDWEo"). Qed.

Lemma rta_frames_wr : forall Σ m f k, ART_A Σ m -> In (f, k) (frames Σ) ->
  wr_at bsegs m f (fs_size k - 8) /\ wr_at bsegs m (shad f) (fs_size k / 8).
Proof.
  intros Σ m f k HA Hin. pose proof (ART_fs Σ m HA) as (_ & _ & _ & _ & _ & _ & _ & FB).
  unfold fs_busy in FB. rewrite Forall_forall in FB. destruct (FB (f, k) Hin) as (p & _ & (W0 & W1 & W2) & W3 & _).
  cbn [fst snd] in W0, W1, W2, W3. split; [|exact W3].
  split; [exact W0|]. split; [lia|]. intros i Hi. apply W2. lia.
Qed.

Lemma rta_vsh_bytes : forall Σ m, ART_A Σ m -> bytes_at bsegs m (shad (l_ceil (lay Σ))) (l_vsh (lay Σ)).
Proof.
  intros Σ m HA. destruct (ART_shadow Σ m HA) as ((BC & B) & _). pose proof (rta_sp0 Σ m HA) as (_ & X3).
  assert (MA : l_ACEIL (lay Σ) mod 8 = 0) by (unfold l_ACEIL, rtA_sp0, STACK_WIN in *; Z.div_mod_to_equations; lia).
  assert (MC : l_ceil (lay Σ) mod 8 = 0) by (unfold l_ceil; change (2 ^ 47) with 140737488355328; Z.div_mod_to_equations; lia).
  apply (bytes_at_app bsegs) in B. destruct B as (_ & B).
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
