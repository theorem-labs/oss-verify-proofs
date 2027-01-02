(* reloc-zl14c 531a8ec3567efcb7c77a5ae8f0a890f5 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_iface MainSkel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_D_defs () := "K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct<segs_below_bI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct@wx_segs_nowrap_bC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcctCwx_segs_nowrap_of_bK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS>mat_stable_obsK47Corelib7Numbers7BinNums8positive03I4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsI4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface4ARTMC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface4PMfdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=af_mat_stablec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs?PMfd_mat_stableC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS>mat_stable_andC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8rt_allowc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defsBASTA_PM_mat_stableC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS7ast_evtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3cpsI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs8asegs_wxc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs;asegs_belowI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:AST_conseqI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS7AST_exII47Corelib4Init5Logic2ex00K4ELinuxProcessSemantics?LinuxProcessSem3Run6config01C4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS5macctC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3HIDC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct8restrictC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS2HZK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs:drv_constsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs<stderr_cellsC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01K47Corelib4Init9Datatypes4list01K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7D_iface9ssp_cellsK47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3accI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7D_iface7GOT_SSPc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs<GOT_LLVMINITc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs7S_SHORTc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs6S_OVERC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7D_iface9SSP_GUARDK47Corelib7Numbers7BinNums1Z01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition TP_A : Z := 0x5f7c58.
Definition ERRNO_A : Z := TP_A - 164.
Definition MAIN_RA : Z := 0xaadc0.
Definition GOT_STDERR : Z := 0xbc830.
Definition STDERR_VAR : Z := 0xbbac8.
Definition RET_OPEN : Z := 0x84708.
Definition GOT_LLVMINIT : Z := 0xbc838.
Definition TR_LATCH : Z := 0x5f72d0.
Definition IN_CB : Z := 0x5f72d4.
Definition TR_INIT : Z := 0x5f72d1.
Definition TR_EMPTY : Z := 0x5f72e0.

Definition fds0 : list (word * FdEntry) :=
  [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1)); (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))].

Lemma asegs_below : segs_below_b asegs SEGTOP_A = true.
Proof.
ltac2:(KReplay.run1 (kr_t_D_defs ()) [] "p;2p;3g0000j22Tg000Jj21Tg0022j30Tg002LR0g002lR1'2g003Lg004l'1=001eo"). Qed.
Lemma asegs_wx : wx_segs_nowrap asegs.
Proof.
ltac2:(KReplay.run1 (kr_t_D_defs ()) [] "p;2p;1p;3g0000j23Tg006Oj12Tg0022j30Tg008;j21Tg003LR0g002LR1g002lR2'3%20=012e'1o"). Qed.

Section Kit.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma PMfd_mat_stable : forall F0 fs0, mat_stable (PMfd F0 fs0).
Proof.
ltac2:(KReplay.run1 (kr_t_D_defs ()) ["Kit"] "h02F0h13fdsh23fs'h33fs0p;1p;2p;3g009jj10Tg00:Oj17Tg00:mj14Tg00;Pj21Tg00<0j13Tg0022j32Tg00<Pj26Tg00<kj15Tg00>S#0#0#0#0#0#0#7#4R0g00?8'1#3R1g00@0R2g00@^1100#3g00AUf4f6521f3f5522'6UUUX22X11#5W3W0o"). Qed.

Lemma ASTA_PM_mat_stable : forall Σ F0 fs0, mat_stable (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo).
Proof.
ltac2:(KReplay.run1 (kr_t_D_defs ()) ["Kit"] "h02F0h13fs0h22Σp;1p;2p;3p;4g00B3j1:Tg009jj10Tg00:Oj12Tg00:mj11Tg00;Pj29Tg00<0j18Tg00CQj23Tg00E0j24Tg00FOj35Tg00H7j26Tg00I_j47Tp,2RTR0#:g00>S#0#0#0#0#0#0#2#1g00?8'9#8g00@0f2R1,30f1R2f0R3'4p,2AF=5011623C7W1W0W2o"). Qed.

Lemma asta_evt : forall Σ F0 fs0 Pm Q, (forall ms, Pm ms -> evt asegs Q ms) ->
  cps asegs (ASTA RT Σ (PMfd F0 fs0) Pm) (ASTA RT Σ (PMfd F0 fs0) Q).
Proof.
ltac2:(KReplay.run1 (kr_t_D_defs ()) ["Kit"] "h02F0h11Hh22Pmh31Qh43fs0h52moh62msh71xh82Σp;1p;2p;3p;:p;4g00B3j1?Tg009jj10Tg00:Oj13Tg00:mj12Tg00;Pj2>Tg00<0j1;Tg00KGj3:Tg00Lcj24Tg00CQj35Tg00E0j36j2=Tg00<Pj27Tg00NFj38Tg00P1l:9Tg00QRj41Tg00S1j3<Tp,2RTR0#?g00>S#0#0#0#0#0#0#3#2g00?8'>#;g00@0g00TNR1p-0R2]7P2\1f2R2f0R3O1g003LR4f1R57:2[^61P4g004lg00UUg00W6f5R1,40P2g00XZf6=503f4R6=613'7W5P5f3R79816P3M:9P0P11=67R7P2C1P0P1P7P5C15<4eW1W3W2W4W0W8o"). Qed.

Lemma ASTA_conseq : forall Σ PMc Pm Pm' c, ASTA RT Σ PMc Pm c -> (forall ms, Pm ms -> Pm' ms) -> ASTA RT Σ PMc Pm' c.
Proof.
ltac2:(KReplay.run1 (kr_t_D_defs ()) ["Kit"] "h02moh11Hh22H0h32HPh43PMch52Pmh63Pm'h71ch82msh91xh:2Σp;1p;5p;2p;3p;:g00B3j15Tg00QRj50Tg00Lcj23Tg00CQj31Tg00<Pj22Tg00YPl:4Tp,2RTR0#5g00XZR1p-0R2[g00TNR3P2[P2^93g00[4P0f4R2f3R4f2R5f0R6D0P2P6O1P2f1R7O1[^83g004lf6R3,30P2P4f7R2=106P3P6O1'2X01R8P8P5P7P6f8=106P2P6O1'2X01P6O1P6W2X01M:4P0P3f5P4P5D0eW3W1W7W6W5W4W:o"). Qed.

Lemma ASTA_ex : forall {X} Σ PMc (Pm : X -> machine_state -> Prop) c,
  ASTA RT Σ PMc (fun ms => exists x, Pm x ms) c -> exists x, ASTA RT Σ PMc (Pm x) c.
Proof.
ltac2:(KReplay.run1 (kr_t_D_defs ()) ["Kit"] "h01xh11Hh23PMch32Pmh41Xh51ch62moh72msh82Σp;1p;2p;5p;3p;7p200R0g00[iR1p4p7210p8g00B3j16Tg00]Jj21Tg00QRj50Tg00Lcj22Tg00CQj35Tg00<Pj24TP1j73Tp,2RTR1#6g00XZR2p-0R3[f2R4g00TNR5P3[[g00[4P1f3R3P4f5R6P3f0R7f1R8O2X06'1X75P7D0g004lP6f4R5,21P4A5167P5P7O1'4X62P8P7F3P1P6P5P3P7O1P4D0X06,16eW1W5W3W2W8X40o"). Qed.

Lemma ASTA_unpack : forall Σ PMc (Pm : machine_state -> Prop) c, ASTA RT Σ PMc Pm c -> exists ms, Pm ms /\ ASTA RT Σ PMc (eq ms) c.
Proof.
ltac2:(KReplay.run1 (kr_t_D_defs ()) ["Kit"] "p'0h02msh11Hh22H1h32H2h42H3h52H4h63PMch72Pmh81ci001ch92moh:2Σi019cfg_modeli026cfg_msp;1p;5p;2p;3p;4g00B3j1ATg00QRj54Tg0022j2=j3@Tg00<PR0j20Tg00]Jj2;Tg00]dj21Tg00Lcj23Tg00^Yj12Tg00_Oj3<Tg00`nj27Tg00bKj19Tg00c>j28Tg00CQj35Tg00dbj26Tg0000j2?Tg00f>j4:Tg00fYj4>Tp,2RTR1#Ag00XZR2p-0R3[g00TNR4P3[g00[4R3P3P1f4R3f3R5f2R6f0R7D4P3P7O1P1f6R8f5R91=47R:P6D4'0X04,;4[P7P1f7R;P8P9f1R</17D4P0g004lR=f8R>,31R?116<R6#2R@3<P817?@%96'8O1A51>@P;P@O1'016?6'0'0P>P7O1P1f:R6f9R?P:1135R5D4'0X04,;4P71316%255<=P?f;R5,31R@1193R3#2RA'7%93'8O1A515AP6PAO1'016@3'0'0P0P6f<R3,31R@1189R8#2RA'7%98'8O1A513AP5PAO1'016@8'0P3P7O1P1f>R8f=R@P:11>;R;D4'0X04,;4P7P31318%2;'7%9;'8O1f?R;11?>R>#2RA551P8PAO1'0131;/6>'0P0f@R0116?R6#2R>551P;P>O1'01310/66P0P7O1P1fBR0fAR6P:1135R5D4'0X04,;4P7%25R59510P6P5O1'0fCR5,3111@3'6P4P5P7O1P1fEfDR3P:11;8D4'0X041313R;/7@/88R:P0P:O1P1P3P51=4:118@R@D4P9%2@R99<=;17;9%9@'8R=9@4:R:A5139P5P9O1'0R916;@R@'0R;'0P?P:P;1?4=P9P@P<P7C:C:C:C:C>W5W4P<P7O2n2001000000121000000W1W3P<P7O2n2001000000121000000W1W2P<P7O2n2001000000121000000W1X92X04P<P7O2n01100000121102101W8W7W6W:o"). Qed.

End Kit.

Definition fp_local (W : list (Z * Z)) (P : mem -> Prop) : Prop :=
  forall m m', P m -> (forall a : word, in_ranges W (bv_unsigned a) -> m' a = m a) -> P m'.

Definition stderr_cells (m : mem) : Prop :=
  ro_cells asegs m GOT_STDERR [C8 (Z_to_bv 64 STDERR_VAR)] /\ ro_cells asegs m STDERR_VAR [C8 (Z_to_bv 64 STDERR_FILE)].

Definition S_SHORT : Z := 0x1f9de.
Definition S_OVER : Z := 0x158d3.
Definition drv_consts (m : mem) : Prop :=
  stderr_cells m /\ ro_cells asegs m GOT_SSP [C8 (Z_to_bv 64 SSP_GUARD)] /\ ro_cells asegs m GOT_LLVMINIT [C8 (Z_to_bv 64 0)]

  /\ acc asegs m S_SHORT 31 /\ acc asegs m S_OVER 31.

Lemma drv_ssp : forall m g, drv_consts m -> ro_cells asegs m SSP_GUARD [C8 g] -> ssp_cells m.
Proof.
ltac2:(KReplay.run1 (kr_t_D_defs ()) [] "h02H0h11gh21Hh32HGh42_Hh53_H0h61mp;1p;2p;4p;3g009jj13Tg00:Oj1@Tg00:mj1<Tg00g3j1ATg00gUj1GTg00i8j1?Tg00j]j2>Tg00kCj11Tg00lcj1BTg00mCj17Tg00mhj1FTg00<PR0j20Tg00nFj1;Tg00f>j4ETg00fYj4DTg00oij3CTg010Ij4:Tg011jj4=Tg013FR1f1R2f0R33Cp=2g003LR4P2g014fP3C:p=4P4P2g016GP3C:p=6P4P2g017lP3C=p=9P4P2g019LP3C=p=8P4P2g01:kR4P3C:p=5g00>SR5#3#3#3R6#3#3#3#@R7#<R8%@6#<#A[%G2P0f2R6#?1>74#1%B1R1'2R4,46g01<N,>7#1/21R7,66%75#7#7#7#FR5,961865'0'0'0f3%16/21'5f4R9#;[P3%?9f5R9/44169719951895'0'0'0P0f6R0/44160719051805'0'0f7%10/21'5f8R0#;[P31404f9R0/6719051805'0'0f:R5%10/21'5P8f<R0/44%13/21,50'0X18P5f;R0/44%15/21,50P6P3CECDW3W5W2P2P3O2n2001000000120000000W0W4P2P3O2n2001000000121000000W0X18W6o"). Qed.

Definition drv_cell (x : Z) : Prop :=
  (ERRNO_A <= x < ERRNO_A + 4) \/ (SSP_GUARD <= x < SSP_GUARD + 8) \/ (g_read_stage <= x < g_read_stage + 65536)
  \/ (TR_INIT <= x < TR_INIT + 1).

Section Drv.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.

Variable LIB : mem -> Prop.

Variable argvb : list (list byte).
Variable fs : Fs.

Definition ZHL_DIFF_A : Z := 0x5f7300.
Definition st_pristine (so : stdout_st) : Prop := so = stdout_init.
Definition ZPRE (so : stdout_st) (m : mem) : Prop := st_pristine so -> rw_cells asegs m ZHL_DIFF_A [C4 (Z_to_bv 64 0)].

Definition CLX (so : stdout_st) (m : mem) : Prop :=
  OUT_rep so m /\ ERR_rep m /\ XENV m /\ LIB m /\ (exists g, ro_cells asegs m SSP_GUARD [C8 g])
  /\ (exists v, rw_cells asegs m ERRNO_A [C4 v]) /\ stk asegs m g_read_stage (g_read_stage + 65536)
  /\ (exists v, rw_cells asegs m TR_INIT [C1 v])
  /\ ZPRE so m.

Definition argv_rep (m : mem) (ap : Z) : Prop :=
  exists ptrs : list word, u64arr asegs m ap ptrs /\ length ptrs = Nat.min 2 (length argvb)
    /\ (forall i s p, nth_error argvb i = Some s -> nth_error ptrs i = Some p ->
         bytes_at asegs m (bv_unsigned p) (s ++ [Z_to_bv 8 0])
         /\ ap + 8 * Z.of_nat (length argvb) <= bv_unsigned p /\ bv_unsigned p + Z.of_nat (length s) + 1 <= USTACK_TOP - 10)

    /\ (forall i s p, nth_error argvb i = Some s -> nth_error ptrs i = Some p ->
         exists slack, bytes_at asegs m (bv_unsigned p + Z.of_nat (length s) + 1) slack
           /\ (- (bv_unsigned p + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack)
           /\ bv_unsigned p + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= USTACK_TOP - 8).

Definition CREDIT_DRV : Z := 2^36 + 2^35 + 2^33.

Definition sigma0_ok (Σ : rts RT) (usp : Z) : Prop :=
  rt_live RT Σ = [] /\ rt_frames RT Σ = [] /\ CREDIT_DRV <= rt_credit RT Σ /\ usp <= rt_sp0 RT Σ
  /\ 0x7fff80000000 <= rt_sp0 RT Σ     .

Definition START (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap : Z) (gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (eq (entry_st (Z_to_bv 64 MAIN_RA) (Z_to_bv 64 usp) gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1
             (Z_to_bv 64 (Z.of_nat (length argvb))) (Z_to_bv 64 ap) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc a_main m)) c
    /\ ART RT Σ m /\ mem_inv asegs m /\ CLX stdout_init m /\ argv_rep m ap
    /\ stk asegs m (rt_sp0 RT Σ - ASTK) usp /\ sigma0_ok Σ usp
    /\ usp mod 16 = 0 /\ usp < ap /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp.

Definition main_frame (m : mem) (usp : Z) (s0 s1 s2 s3 s4 s5 s6 s7 : word) : Prop :=
  exists junk, rw_cells asegs m (usp - 80) [CB 8 junk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 (Z_to_bv 64 MAIN_RA)].

Definition MAINCTX (Σ : rts RT) (so : stdout_st) (usp ap : Z) (c0 c1 c2 c3 c4 c5 c6 c7 : word) (m : mem) : Prop :=
  ART RT Σ m /\ mem_inv asegs m /\ CLX so m /\ argv_rep m ap /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7
  /\ stk asegs m (rt_sp0 RT Σ - ASTK) (usp - 80)
  /\ usp mod 16 = 0 /\ usp < ap /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp /\ usp <= rt_sp0 RT Σ.

Definition path_b : list byte := nth 1 argvb [].

Definition path_slack (m : mem) (path : Z) : Prop :=
  exists slack, bytes_at asegs m (path + Z.of_nat (length path_b) + 1) slack
    /\ (- (path + Z.of_nat (length path_b) + 1)) mod 8 <= Z.of_nat (length slack)
    /\ path + Z.of_nat (length path_b) + 1 + Z.of_nat (length slack) <= USTACK_TOP - 8.

Definition OPEN (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path : Z) (gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (eq (entry_st (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
             (Z_to_bv 64 path) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc e_open m)) c
    /\ MAINCTX Σ stdout_init usp ap c0 c1 c2 c3 c4 c5 c6 c7 m /\ sigma0_ok Σ usp
    /\ bytes_at asegs m path (path_b ++ [Z_to_bv 8 0]) /\ ap < path /\ path + Z.of_nat (length path_b) + 1 <= USTACK_TOP - 10
    /\ path_slack m path.

Definition FAILED (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path : Z) (gp s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (ret_st (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) (Z_to_bv 64 2) s1 (Z_to_bv 64 path)
              s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (-1)) m) c
    /\ MAINCTX Σ stdout_init usp ap c0 c1 c2 c3 c4 c5 c6 c7 m /\ sigma0_ok Σ usp
    /\ bytes_at asegs m path (path_b ++ [Z_to_bv 8 0]) /\ ap < path /\ path + Z.of_nat (length path_b) + 1 <= USTACK_TOP - 10
    /\ path_slack m path.

Definition OPENED (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path : Z) (gp s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word) (m : mem) ent,
    ASTA RT Σ (PMfd (fd_insert fds0 (Z_to_bv 64 3) ent) fs)
      (ret_st (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) (Z_to_bv 64 2) s1 (Z_to_bv 64 path)
              s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 3) m) c
    /\ MAINCTX Σ stdout_init usp ap c0 c1 c2 c3 c4 c5 c6 c7 m /\ sigma0_ok Σ usp
    /\ bytes_at asegs m path (path_b ++ [Z_to_bv 8 0]) /\ ap < path /\ path + Z.of_nat (length path_b) + 1 <= USTACK_TOP - 10
    /\ open_ent path_b fs = Some ent /\ path_slack m path.

Definition EXIT (code : Z) : config -> Prop := EXITc fs code.

End Drv.
