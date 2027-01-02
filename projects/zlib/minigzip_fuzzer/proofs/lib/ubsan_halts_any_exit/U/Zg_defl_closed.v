(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_trees_iface Z_defl_iface Z_tr_stored Z_tr_fbubsan Z_trees_closed
     Zg_adler32_iface Zg_adler32 Zg_defl_iface Zg_sto Zg_fw Zg_slow Zg_defl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Usegs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_defl_closed () := "C5ARocqVerifyHarness?AgentSubmission1U;Z_tr_storedDtr_stored_block_specC5ARocqVerifyHarness?AgentSubmission1U>Z_trees_closedDtr_flush_bits_closedI47Corelib4Init9Datatypes6option00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC5ARocqVerifyHarness?AgentSubmission1U6Z_drep4DREPC5ARocqVerifyHarness?AgentSubmission3Lib3Mem7mem_invC5ARocqVerifyHarness?AgentSubmission1U6Z_drep;relro_cleanC45stdpp9bitvector;definitions;bv_unsignedC5ARocqVerifyHarness?AgentSubmission3Lib5Frame3stkC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C5ARocqVerifyHarness?AgentSubmission1U6Z_drep:dlay_belowC5ARocqVerifyHarness?AgentSubmission1Z9SendModel4BINVC5ARocqVerifyHarness?AgentSubmission1Z=RefFlushBlk137fb_safeI5ARocqVerifyHarness?AgentSubmission1Z=RefDeflSafeFB8fb_entry00C5ARocqVerifyHarness?AgentSubmission1U<Z_tr_fbubsanAflush_ubsan_factsC5ARocqVerifyHarness?AgentSubmission1U>Z_trees_closedEtr_flush_block_finalUI5ARocqVerifyHarness?AgentSubmission1U6Z_drep4dlay00I5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03C5ARocqVerifyHarness?AgentSubmission3GzU5Usegs5usegsC5ARocqVerifyHarness?AgentSubmission1U=Z_trees_iface<Z_TRFB_STACKK47Corelib7Numbers7BinNums1Z01C5ARocqVerifyHarness?AgentSubmission1U<Z_defl_ifaceDtr_flush_block_stmtEC5ARocqVerifyHarness?AgentSubmission1U5Zg_fwAfill_window_specgC5ARocqVerifyHarness?AgentSubmission1U:Zg_adler329adler32_gC5ARocqVerifyHarness?AgentSubmission1U6Zg_stoCdeflate_stored_specc5ARocqVerifyHarness?AgentSubmission1U>Zg_defl_closedAtr_stored_block_gc5ARocqVerifyHarness?AgentSubmission1U>Zg_defl_closed?tr_flush_bits_gC5ARocqVerifyHarness?AgentSubmission1U7Zg_slowBdeflate_slow_specgc5ARocqVerifyHarness?AgentSubmission1U>Zg_defl_closed=fill_window_gc5ARocqVerifyHarness?AgentSubmission1U>Zg_defl_closedAtr_flush_block_gE".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma tr_stored_block_g : tr_stored_block_stmt.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_closed ()) [] "g0000o"). Qed.

Lemma tr_flush_bits_g : tr_flush_bits_stmt.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_closed ()) [] "g0017o"). Qed.

Lemma tr_flush_block_gE : tr_flush_block_stmtE.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_closed ()) [] "h02ALh13BELh22BIh32DRh41Fh53FBSh62FEh71Lh82LOh92MIh:2RCh;3STKh<2a0h=2a1h>2a2h?2a3h@2a4hA2a5hB2a6hC2a7hD3bufhE2fchF2gphG4lasthH3lenhI2lohJ1mhK2rahL1shM2s0hN2s1hO3s10hP3s11hQ2s2hR2s3hS2s4hT2s5hU2s6hV2s7hW2s8hX2s9hY2sphZ2t0h[2t1h\2t2h]2t3h^2t4h_2t5h`2t6ha2tpp;1p;2p;3p;4p;5p;bg002Aj16Tg002cj11Tg003Hj12Tg003fj14Tg004Ij1DTg004nj2=Tg005Zj3<Tg006Lj2:Tg007@j18Tg0089j23Tg008cj47Tg009Uj29Tg00:2j2FTg00:Nj15Tg00:lj2ETg00;Lj3CTg00;fj3BTg00<^j2>Tg00=Sj4?Tg00>Oj2@Tg00?Nj5ATg00@Slb;Tf0R0#1#1p=0g00A^g00BRg00CUR1#6g00D3#1R2#0R3#1R4#1R5#1R6#2R7#4R8%D2#2/=8%25#4%23#4#6\8fWR3fVR55<0g00DXR2f1R9':f2R:#8P2f3R2fUR;fSR<,37C7fTR=,37g00EL'9,F5137;%54'Eg00FM5C1f]R4fXR>13753B%06#0#0#0#0#5/>4f^R6P4f\R7f[R?C?f_R@/@7faf`RAP@P6P4P7P?fZfYP>P3P5P;P=P<fRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4P2P:P9PAP4P0P@P6DAMb;W6W5W2W1W0W8W;W:W9W3WJWEW4X`8X_8X^8X]8XP8XO8XX8XW8XV8XU8XT8XS8XR8XQ8XC8XB8XA8X@8X?8X>8X=8X<8XN8XM8X\8X[8XZ8Xa8XF8XY8WKXI1XG1XH1WDWLW7g00Fkeo"). Qed.

Theorem fill_window_g : fill_window_stmtg.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_closed ()) [] "p;1g00H3j10Tg00I1#0o"). Qed.

Theorem deflate_stored_g : deflate_stored_stmt.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_closed ()) [] "p;3g00Ilj30Tg00Jmg00L4g00I130o"). Qed.

Theorem deflate_slow_g : deflate_slow_stmtg.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_closed ()) [] "p;3g00M9j30Tg00N:g00O=g00L430o"). Qed.
