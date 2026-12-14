(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac Arr SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB WalkB KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB PGzzeroB PGzwriteB PGzputcB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import PGzputcAE.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzputcOkB () := KReplay.lz_vm "#%f%I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?!s<23Run6config00!tVe1B8RT_iface4ASTAI!uu+4Init5Logic2eq00!toK>Riscv!sE+=machine_state!u%r8entry_stC!y2@7Z_to_bv!tJe4GzBW8PGzputcB5GPC_B!vQ:x!ubr3rtsI!{F=Z00!tW29Datatypes6option00C!x2:5!wz$7Prelude5bvmap!{oG1!ur83and!usg3Lib6MState2MS!svi5Frame3mkR!x{s7GPC_RA1!#42=Z03C56Stdlib6ZArith6BinInt1Z3add!sC<6shiftr!t%@2!z+fA6Shadow3SHB!|;xDK!zbC!u=f6Common8PropExec7seg_rom!zPjImageA5bsegsC:!vCh:!vC&OkB4Head!vJ$H!{XjRzCPS2rz!#4<o<af_sp0_range!zv<2le!#8>pSEGTOP_A!s|p9STACK_WIN!s}p6rt_sp!#8Sp:U!tz%TOP!s~q!x=&win!x;<7div_modC!#8B7not!#4M?1!#5P<mul!sC=div!#5m<modulo!sF<=mod_pos_boun!#6\<2lt!siAneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#BH:1!#=^;:comparison00!wn=!sL%e!#6i;4list02I4!sg&9micr!ty$:ZM!s1';!s|%!yo$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!v2<3nat!sEC1!u|N2!sRN1!wpB!y#=!sF%!wd76VarMap1t!wV8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!waC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x+8!t|37!sJF4K!uHL1!zw>5PExpr!zyF3Op2!y9?!us$!t8F2!sIE3!sIE5!v@F5!uJI3!sMI!t@G6!yQ<8B!sJ&!sH6!}F-CZ!sT$Checker_sou!z-?bool!#Vk-!sF81!t@A=!t@0!sR6!|v&4f!{a5!#8z$5False!#O]3!#9?%or!#NAq<unsigned_lit!t~6;ZifyClasses7rew_iff!#>i2Peano2ltC!vY;6length!wA=prod!#RH=3nat!#S~q9rt_frames!#BPpFRAMES_MAX!#@n<of_na!w3C5mkre!#Ax34Znat5Nat2Z6inj_!#@r4!sH-9is_nonneg!t:69SatDivModCZ_mod!sP&!sW'!u3;>pow_pos!sNC3pow!{%84True!#@v=:pow!t'&!#4fD4!sIE7!tq=sub!#\P@;bv_!|-'!y=p@af_client_const!zCq=!t%r!#YX+5munchK!}~A1!t@pwmono!sxi3Mem7mem_inv!tro3stk!svi4Step8rw_cellsI!triCells4cell00K!syt5!#5><to_nat!v8e!#\`09gpc_sav!}Ir>e_stack_malloc!{J<!#Nl-2K!#58<!{lj9LiaTuning9zify_done!#B@C!#M-%5!sOK7!vhp8af!#<I$!s|p7a!#5+$!s{qrt_live!x683a!#J~$!#Bf91!#7Zwstatic!u[qin!u[$!s{p9in_f!xTu@!s}+_shadow!#7Nn7outsid!u$q3ART!tsjRzCPS<cps_realiz!#Erq6ret_s!|Oq8rt_after!}Mtpre!#@Ii3Mem5wr_a!#3Bqfs_siz!ydg!#qW&4sha!#:tp6rt_vsh!~Yqrt_credit!#gZ78eq_ind_!y%f3GzB<GzContractsB4T!#m<r8RT_STACK!y2qcall_o!#DDe1B6D_defs;ASTA_unpac!#ECi!#UX%!~u$pc!x:86!x:%!#PM'5Lists4List2In!vQp?!#>t&s!#t+%!t'o<!t',hi!w[hZA_kit<!#?{%_low'!s~g5D_kit>agree_of_!#N-%!#CM3!#^i23!tKm8!tK&n!sym=!uF+!#7|h1B6Zh!wF0!#P3h1B6I_lkit;wr_at_rw_CB!t}n9!s}%sub!#MK;?!$+B$_div_pow2!#ZXBdiv!#ZX1!w|lA!#Q>&_!x,%n!#BkjCells:!t%%size!#^HA9and_morph!#9f8iff_refl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#`LDapp!#y%+!xS$8PeanoNat3Nat!$28/!sF67add_0_r!#`n8Z2Nat2i!#{D<3max!u>?@!#bc$_!#TR$_eq!sp<8max_spec!#f];3app!~3o!z6,pp!#WWt!#Nve!#W706ggc_hd!s}x!#CAh6I_lift9asta_evt'!~#i4Exec3evt!#>z;sy!$6]j!#@:$;!#@:$_even!w6s:g!s-$_wfr!$&c<!#7=$s!sG<Bdiv_lt_upper!$,4%!|$h!#?U$ART!#>T'!s~ow!#gX,!#X?;!#^+82ex!#XYh!~\&8shad_ad!vVo;!uV'nil!tyn>new!#WR$apart!#<hl;!#<_$tran!#l,oB!#6X'!t%$por!#t4B;!#xA%_rev!sQB8or!#=<$!#F,E!#m9o=disjoint_f!$CUk!t$%Fstk!vI,_!t6'!t1o;wmono!xY&!|n75proj2!#5Cr<!#5C&pro!$#7i3Tac>!yw+mer!#O&f!#=S+;!s~%byt!#[^n3le8!w=87iff_sym!#|M=7inj_iff!t\fGzB4KitB!#A1+CB0!xbs=!xb-16!#7Ynrw_C8!#MAg!#d6+3cp!xVf2Gz6GzDe!s_$en!xY,!#Wp$7ListDef6first!sE<5skip!sD-7!#K`&MorphismsM!}w$_co_eq_inv_impl!#5e$ism!s`5?Relation!s6&=eq_Tran!$Y8$!sVE8symmetry!sQE<eq_S!sT%ic!uX;3nth!uV??eq_proper_proxy!#[X6<!vc%_!vK%3!$&7$7tactics<f_equal_help!|c>8inj_succ!$+k2!$3'%e00!}f2!#Mc&K!yCg;!#bL,5gz_fn06!t#{@!u}>!$1S$e!#4+B!um~A!t#{>!t#{C!#UWBeq!$9t5!#Q}+7nat_i!#I#f!#3|,lgetI!swogzst00!syr_z!$;ef!sy,3s_z!svo6g_strmK!ult!$eP=eqb!u9s!#s4g!sy,5b_ptr!zmpg_in!ulpb_data!ulpg_ou!$DZ<3f!#{%f!w~0path!t>=snd!zVu1!#<O6:!$G,$!#^Uh!t@32!$i'uMain9gpe_ore!w\tself!syh5GzRel;GZ_OFF_STRM!s}n7zs_hea!#9Ko5s_a!}]j!ts%9gz_fields!s{n6gz_mem!turzstate!s{n<ivs!#U0m!s~+5gz_fpI!#K7:Forall!#<di!#AC-6api_ok!$vPC1!tHt5gz!$%%g!~D0mod!#;zo8GZ_WRITE!s{o=GZ_STATE_SIZE!vwt:err_resul!#6Bo4Z_OK!#4Fog_msg!ynukeep!#4Hn5fp_o!#92n:head!#ZW$!#<4y:gpe_cr_er!#Cve4GzAW9GzCreditA9cr!#_=$a!x%t7gz_use!#Mipg_f!swp8g_direc!|kp5x_po!#]Wo3g_x!#O]n6gzstrm!#O_p6g_skip!sysee!#9Npin_off!vlo5gzbuf!vkq7g_reset!szrag!#Dlj!~I/3gz!#6Qn7gzf_rel!syn6gz!sx$!#l]7!#b}%!t=e3GzB7GzKeepB;!t@%_mo!#fR-!#r;2!#Bht6src!#Bij!s~0wr_api!s~ue!s~%!#F2:4andb!sD=neg!#ZIo7GZ_READ!{5q!$Y:i!tu-set!#BOk!sz/!#?Kg!#<N,set_ha!usq;Z_MEM_ERROR!#8iox!tyj!~f/6tail_K!#DJy>gpe!#Tm%!x%s6x_n!%9q-!#dS3opp!~lt7PO!${G$!#3msin_!#U;j!#@'+wa!syq5g_h!$c>f!#>2/st!$3gg!tt0e!#MZi!vi,pas!#@{rlev!#?'i!sz&:g_strategy!vns!}rrs_nou!{Tqs_a!syk!#;^$8ou!$pP&!#wb3!%&g16".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** GzB/GzReadKitB's [pg_cb1A] over bsegs. *)
Lemma pg_cb1A : forall m a b, rw_cells bsegs m a [CB 1 [b]] -> rw_cells bsegs m a [C1 b].
Proof. intros m a b [[_ Hb] Hw]. split; [split; [exact (conj I I)| exact Hb]| exact Hw]. Qed.

Section Head.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : stack_malloc_contract RT 0.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (usp lo : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HA0 : ART RT Σ m.
Hypothesis MI0 : mem_inv bsegs m.
Hypothesis STK0 : stk bsegs m lo usp.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis USP16 : usp mod 16 = 0.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat.
Hypothesis CRED : 1 <= rt_credit RT Σ.
Hypothesis TPA : tp = wz TP_A.

(** What the head leaves at the NULL test: the runtime with the fake frame [f] pushed, the frame from [sp1] (its
    slot at [sp1 + 16] holding [f]) and the saved registers at [usp - 72], the fake frame's descriptor and the local
    byte's shadow, and the client's memory at [Σ] unchanged. *)
Definition GPC_H (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) : Prop :=
  rt_frames RT Σ1 = (f, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
  /\ rt_vsh RT Σ1 = rt_vsh RT Σ
  /\ rt_credit RT Σ1 = rt_credit RT Σ - 1
  /\ ART RT Σ1 m3 /\ mem_inv bsegs m3 /\ wmono bsegs m m3
  /\ (sp1 = usp - 96 \/ sp1 = usp - 112) /\ sp1 mod 32 = 0
  /\ 0 < f /\ f mod 64 = 0 /\ f + 64 <= rt_sp0 RT Σ - STACK_WIN /\ (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ stk bsegs m3 lo sp1
  /\ (exists j0 jg, rw_cells bsegs m3 sp1 [CB 16 j0; C8 (wz f)]
                   /\ rw_cells bsegs m3 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg])
  /\ rw_cells bsegs m3 (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7)
  /\ (exists str, rw_cells bsegs m3 f (ggc_hd GPC_B str)) /\ rw_cells bsegs m3 (f ≫ 3 + 2147450880) ggc_sh
  /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m3.

Lemma gpc_head : forall t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 t3 t4 t5 t6 F fc GPC_B m)))
    (fun cf => exists (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) (str : Z) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
       (* 1.4 (the re-walked PGzputcB): s2 := f, s3 := c (a1), s4 := the state (a0), s5 := f, s6 := shad f,
          s7 := SHB; a0 = -1, a1 = str, a2 = GPC_B, a3 = -13 (1.3.1: a0 = f .. a4 = -13, s2 = c, s3 = state, s6 = SHB) *)
       ASTA RT Σ1 PMc (eq (MS (mkR (wz GPC_RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz str)
                                   (wz GPC_B) (wz (-13)) a4' a5' a6' a7' (wz f) a1 a0 (wz f) (wz (f ≫ 3 + 2147450880)) (wz SHB)
                                   s8 s9 s10 s11 t3' t4' t5' t6')
                              F' (wz GPC_D) fc None m3 (seg_rom bsegs))) cf
       /\ GPC_H Σ1 sp1 f m3).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzputcOkB ()) [] "#:Arp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3p'4p'5g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Lg002;g003NS1;g004CS1<p,2RTp,2Σp,3PMcg005US1=g005oS1>g0076S1?p,2rag008LS1@Q19p,3uspO2S1Ap,2gpp,2tpf@f?f>p,2s0p,2s1f=f<f;f:f9f8f7f6p,2s2p,2s3p,2s4p,2s5p,2s!s?$7p,2s8p,2s9p,3s10!s+$1f5f4f3f2p,1Fp,2fcg0092S1Bp,1mOSO2f0O5Q!uG$:HS1Cg00:bS1D!uO$O1Q!s0-Cg00<3S1EQ1EQ1CQ!s/,:g00<QQ10Q11Q15!w?%FO1pB1!wx$GQ1G!sX2!s%$!s/~g00=3Q!y:$=_S1H!y1$!y%&IO1Q1:O2S1JQ1Jg00>DS1KQ!x<&f@!x9%Q1=Q!x/$>_S1Lg00?oS1MQ!x,$g00A?S1NO2S1O!s9%f?O2S1P!x<-!x$$Q1AQ1P!s\+BWS1Q!tW%2S1R!sa&<O2S1S!s3%Q1BO2S1T!s4'QQ!u3&H!u6+UO1S1V!si%W!y1%f5!sq&>O2S1XfOfPQ1X!tE+C5S1Yg00CRS1Zf>g00D2S1[!s{/\O2Q1[Q!|\4!s%@H!s%O!t7&]O1S1^!s2%_O1!s$3S1`!s;5!sI3aO1S1bO2O2S1c!u\+DPO2S1d!{o:!{m$f1OOf0!sX+E_O2S1e!|#'G5S1fQ1:O1S1gf=g00GWS1hg00I1S1iO1O7O2fAO5g00JDS1j!}h%f=O4S1kO2i202F'pB0120O2i213t6!s5%1O2i223t5!s5%2O2i233t4!s5%3O2i243t3!s5%4O2i253a7!s5%5O2i263a!sq&6O2i273a!sq&7O2i283a!sq&8O2i293t2!s5%9O2i2:3t1!s5%:O2i2;3t0!s5%;O2i2<3str!s5$<O2i2=2m3!s4$=O2i2>1f!s3$>O2i2?3sp1!s5$?O2i2@3Σ!s5%@O2g00KaS1lQ1if1f4O3!~Z%i2A2c'pB112Ag00M0!#6/&AF!#64%1mp,3HA0O5Q1Kg00NJS1mQ!zl$NfS1ng00P<S1o!t1$QSS1p!#6r+O2S1qO2Q1mQ1qg00RgS1rO2!sQ$T?!t9@m!{SU2Q1a!zYCO1S1sQ1q!tQ$UWS1t!#88$!t<$7O1S1uO2S1vg00V8S1wQ1=Q1EQ1ug00VQS1xO3S1yO1S1z!sA%!se'Yg00VoS1{!sR%WLS1|!sB'!sy$}!tA$WiS1~!s>/20O2!wS'S21g00XIS22!sI03g00Y0S24Q1x!s9&5Q1K!vC$xQ20O2S26Q24Q20!sE$O2!sv'7g00YLS28!sv09Q24Q1uQ1xO2S2:Q1K!s7&20!ws%20!sB$!sn,;g00Z3S2<!sn0=Q1y!v?'}Q1x!u>,>g00ZYS2?!sV0@!sV,20!#<P%!sY+A!sj$E!tJ$EQ!w^06O1S2BO2S2CQ!wY+2B!t@$S2DO1S2E!wT2Q1{!sH$!wJ'!se%FO2Q!wE+!s9%G!wE/HQ!w@+!sD%I!v7$x!s4&J!w;-GO2S2!vV$2G!sE$O2S2L!so'MQ!w9+!sa%N!sP$B!w9&O!w9&2B!so$!w9$G!w92PQ!w4+!si%QQ2D!ur'F!w40RQ!w/+!sQ%S!sQ-G!w/3T!se$E!t@$Ef5g00[?S2Ug00[YS2Vg00\?S2W!um'O2Q2JeS2XO1S2Y!ux+f!z4$ZQ24f0!uv+[f=Q2UQ2VQ!sf%!zK%S2\Q25eS2]O1S2^!si,8O2S2_Q24f8!sQ+`!#?k&!s%&g00\`S2ag00]@S2bg00]lS2cg00^XS2d!sI%_AS2e!s1&jS2f!sb$!#=^'2gg00`KS2h!sI%a4S2iQ!s%1g00aSS2jO1O1S2kO1S2lO1S2mO1S2nO1S2oO2S2pO3S2qQ!tF$Q!sv$Q2lO2S2r!s:'e!s+$g!sC'kO2S2sO3S2t!s9'jO2S2uO3S2vO3O3Q2c!sv1iQ2oO1S2wO2S2x!s~:mO2S2yO3S2z!sH'rQ!t7%{O3O3g00b2S2|!t%4j!v1%}Q!tQ%~g00b^S30O2S31!x]%aQ2b!td-!ue+y!t8-tO3!u32!tx+!t_/}O3S32!sP$!t+%g00cJS33Q2bO1!tw&cjS34!s7$g00dJS35Q1EQ!s+$g00dhS36Q1Ef4O2S37f2g00eFS38Q1EO1O4S39f1!sT%Q!sO%5O2S3:f3Q!sJ-;O4S3<g00edS3=!s=$g00fBS3>g00ffS3?!s;'gQS3@g00h0S3AQ3Ag00hPS3BQ3>Q!sL&Q3@Q!sB$Q3Bg00i0S3C!sB;TS3D!sB:j8S3!{K&jcS3!}M%BO2S3Gg00kFS3HQ!s<%1xO2S3IO4g00kmS3JO7O6S3KQ1fQ3AO1Q!t29Q!t,'lMS3L!so$!#Co%2S3MQ3Hg00m0S3N!sL%mSS3O!vf$GQ!sU&IO2S3PO3!s6'2!se+QO3O4Q!tX$8!tU,!vA;n6S3R!tq9!u0>Q3Ig00nZS3S!tO'3O2S3T!tH&S3U!sfBTg00oAS3V!vg'uO2S3W!u0'7S3X!u3B!s=<C!uEVWQ3HQ3I!tM'6S3Y!x1HQ!wt$Q!wo$Q!wj&W!v1'!|#$ZO3Q3TO3S3[!w]K!t@BQ!tz0S3\!su'g00ohS3]!szVT!sz2^!sVHG!wu+O8!s$%g010L!s_,!|B$_g010nS3`f0f2Q2Ug011`S3ag012@S3bO2S3cQ1=Q!s9%!sM$O2Q3bO3dg01!vk&xf1O3S3dO4S3ei2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x!#HC$Ei2F4__x2!s4$Fi2G4__x!#I2$Gi2H4__x4!s4$Hi2I4__x5!s4$IQ!#;H0Q2Dg013kS3f!#=Y%3g!#=s$f3!#@x'f5O2f2!#@Z+!#<S+!}b$hQ24f1!#<S&3iQ1yQ!su,j!su&5!su&1uf6O2f!|x$k!sx,!sJ$4!#BT$3lg014HS3mQ3l!sA+2BO3S3n!#@S&!s+812E!s+$F!s+$G!s+$H!s+$If0f4f;!#@>$f3f:f9f1f@p,5USP16O9i2J7__arith!w6$Ji2K2H0!s2$Ki2L2H5!s2$Li2M2r!s>%Mi2N2q!s2%Ni2O2H8!s2$Oi2P2H7!s2$Pi2Q2H6!s2$Q!sh'R2H4!s2$Ri2S1r!s1$Si2T1q!s1$Ti2U2H3!s2$Ui2V2H2!s2$Vi2W2H1!s2$W!th'X1H!s1$XQ3m!#G#'!vg&o!s7,!v]%pO2g014bS3q!v%%g016<S3rg016cS3sg017;g017[S3tQ1Eg018;S3uO2S3vg018ZS3w!#NC/3xO2S3yg01:1S3zO2Q24g01;IS3{Q3yO1S3|Q3{Q3z!#8%$}g01;iS3~Q3u!}=$sQ3{!sZ%<NQ3yQ3|Q2U!s@$|O2Q3z!sc'!s<'!sq'O<p,5FRMAXO4S40Q!t$$=0S41!sU%!#Gs$!tH,42Q41!t`%43!sD'|O2S44g01=US45!#Fg-46!sJ%!#Fa%2S47!#Hn&BO2Q2K!z:/S48g01>FS49!#Pj&!#X@$4:!s6$8O1S4;O2S4<!#Il%4:O2S4=!sy&!sB%>!sB%g01>nS4?Q4:!s?&@!#I1'4A!s/'B!sa'!so$Cg01?KS4Dg01?gS4E!sc%f1O3pB0000i2Y2Ha!~c$YS4FQ4CQ4D!si'@O2S4G!|U-YS4Hf1!#H>/4:O2O2Q4=eS4IO1S4JQ4A!#3O,!#C_$|!#CV6~O3S4KO3Q30O2Q!#B~'Q!#Bw%Q!#Br,!#BD%3O2S4Lf2!#BD,4Mf1!s5/NQ!#BI%!#9wX!#=G$sO2S4OQ3SQ3Z!#9-&4P!#:y^g01@KS4Q!t3$Z!t6'!#VmU2!yL$O1S4R!#V_,4S!s/'T!#Vy14UO1S4VO2S4WO3S4X!uL$Q!uL+Y!#=G`!#>[$TQ3GO3S4Z!t'$!uR_!s%74UO1!s$SS4[O2S4\!u^+]!u^g!s+%Q!uY:]O1S4!#cL$4_O1S4`O1S4aO2S4bO3!s[,4TO1S4cO2S4dO3S4e!vT$!#E6'4f!ty,!#F=9!#EXCQ3Vg01@nS4g!{=,!~q%hQ19O3S4i!#Ef+4j!#@r&Q3_Q3epB212B!s+$C!s+$D!#?D$!#?<$!#?4$Q!#>m+mQ1sf2O2S4kQ1mg01AQS4lf3Q!z5%m!sB%n!sO$Yf2!#6#$4[!#`3%YQ1Yf4Q4aO2Q!v3%of3O2!#?4+4O2S4pQ24f4Q4@!#WV+!#>%Ff0Q1qp,2lo!#=y%9p,3LOWp,4USPH!s3$UO!#=%$Ji2Z7__sat1!#=F$Zi2[!s7&!sH%[!s='\!s=&9!s7$\i2]5cst!#>=%]i2^4cst!#=V$^i2_6FRMAX!sD%_Q1KQ47Q24!#9L%!uI%eO2!#='$g01AnS4qQ19Q1AO!#[b%O3g01BX!#cE=g01D6p,1mO1Q40Q3}Q!#;7&42Q43Q44Q46Q48Q!#7A;!#VM'sQ2uO3O3S4r!#7A:!#6eD!#6,`Q!#4V%!{{'!}smTQ!}C$!}0%s!#5c1t!#M/I!#58p!#p':2Q!#o^+S4uO1!s$[S4vO2!#3k1w!~O]!~E$Q4mf1!}y/2!}y,!}v%mQ4vf3!}d:!}^93usp!}d$f8!}^'!}W$!#GN$J!};-]!|k%!|a'mQ4v!s_$O2S4xeQ4x!tz$GQ34Q1FO1S4yQ!s%%!#G4&f4Q4l!#f:&!x82UO1S4zO1S4{!v]%|O1S4}O2S4~O3!sf54aO2S50O3O2S51!#hm&~f5Q1uO2!#HC$52g01EQS53Q2aQ3t!vj%O2S54g01FcS55!s9%f6!~Q&4Q33Q54O1S56O3p,1mf5O3S57g01GCS58Q1i!s<$6O3S59g01HUS5:Q1if7O2S5;g01IgS5<Q1if8!vu%9O4S5=g01K7S5>Q1if9f:Q2ag01LKS5?g01M^S5@Q!#c33!s%-wO1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5G!vV$5Hf8O2S5IQ2aQ5?Q5@Q5Af7!#3X$5?!#_s$O4S5JQ!t[%:Q1Yf;Q1[Q4{O1S5KO2S5L!sd+g0!s|$MQ4lQ1Y!x''Q!|Y1!vO$NO1S5O!tS%PO1S5QO2S5RQ5LO2O1!tQ24S5S!tO&;Q5Rg01OQp,2ra!$&U+!$&E@O9S5TO4S5UQ1;Q!$+04!y$$>Q1?Q1OQ1X!#~N,WfVfUQ1A!#}/'!#IP$5V!#~%&[!#3-92!s+-!s8+!s%%VO!~qE2S5W!t1-!#_E$5XfQfPfOfNfM!ug$fSfT!ua,Q!#|5;LfKfJfI!$+~,1PkS5YQ2jO1f=!$,%&S5ZQ3qf?!#:>;5fB!|@&mQ1xfB!s0'!#_$$5[!s4'~fD!#s{/!s+%!#:~%4<Q4BQ4FQ4HQ2CQ!#po0!#L%$g01RGO2S5\Q2JeO3S5]Q2Lg01RmS5^g01SIS5_!#O\-5`eS5aQ5`Q1tfI!t^&bQ!#w8&fJ!#Wm'Q1|fJ!tl&Q1~!s2&S5c!#rS,5dQ22!s@$Q5!#nf$5!tT$f!#rK+5cO2Q24Q5c!#Y8&5gQ5^Q5_fK!sx&heS5iQ5hf0Q4DQ4Cf8f0f1O2i2`1!#O8$`Q4CQ4!#X>$`f9Q4IO1!#N\/!#>J9g01TcS5j!s1%ULS5kQ!#gM&5lQ2pO3S5m!#>m%!sM$Q5l!#lx$5n!s7-uO3S5oO3O3S5pQ30O2S5q!#lZ3!#m|'xO3S5r!#lq3!sF+rO3S5!#@'$S5t!#ly$|!tT1!tv$1[Q4RO1O2!sQ&u!tx4h!s/$AO2S5vO3S5w!sH'm!sQ92nO2S5!tn$y!sH4yO3S5zQ5n!#n]$!#n7$0!wz%{!ud&!s/,q!#B++!sR'!#RM0!#mp,:f3!#R]/6O2S5|f6!#RN,5}O4O4!#RRC!s=:K!#g/[!#ks'HQ1IO1S5~O2O3Q3Z!#khLQ!#fL\!#SN%M!#LG&}O2S60O3S61!#D_&!slO4bO3S62!#M#+63!#F;`!#V9$P!#BK&64!sua!tv%PQ4WO3S65!#F3066!#GC`Z!#j=06!#H:gMQ3GO3Q3SQ!#T1+6!#m2`!#S,%M!su+9!su+!#Qv+!#FSR!#j&$!#iz$i2a4__x6!s4$aQ!#5{4!#iz66O2S6:f4!#8+,6;!#E;+1Q!#Rg$!z_$<!#Dj'!s='aO2S6=O3O2S6>!#SO%!sx$?Q1mQ4lf7!#SJ$6@f4!#P/&f7!#E#$6A!#SW%7!#7?$6B!#SZ17!#H_,8O2S6C!#SZ+7O2Q24f7!#SWD!#I1C!#jl-!s+$af0Q2FQ1q!$+7'!#ER$Pf9fKfU!#IO&!#k$$!#T70=!#I^$i2b!#Sg$3!#j,$bi2c!s7&!#it$ci2d2z!#kX$d!uL,L!uL%L!#SZ&!sF$R!s+$U!s+$V!s+$!#jB%!s+$X!sv%!t5'e!t5&!#lC$ei2f!s7&!#KH$!#qK$!#KB1!tL'?!tL%?!#U$2Q!#T{%PO2f?O3g01V5!#Tw5f?f@!#T{$!#AV=C!#AV-CO2Q!#AK-E!#AK<!#A?45\O3Q2LQ5^!#@d%H!#?=$6D!#@d+I!#@d/I!#@d,!#A9%6E!{^/FQ22!s@$!t'%!#@Z'6E!#@Z$6!to'!#@W%!#AQ$Q!#?tB!#>@&!$00'6O1O2S6GQ5!{n$H!#=$3rO3S6I!s=4}O3Q5oO3S6JO3S6!#hH&S6L!t@&6L!#=3-!#hV8!s+%!#<n$f4Q5|O4!#h^-f1Q3;O4S6M!#=&~!#7^+!#=&64zO2S6NO3S6OQ3P!#=$~1!#}J&!#iP'!#<u$P!#<uH!sa1!#<u$Q!#<u,R!#<uf!#XB'6S!#<ufT!#<u%T!#:,1U!#;~`P!#<u1V!#^1lM!#^1,6W!#o<06X!z,I!ue&!#?\+Y!#<_3!$%:$3cQ3dO4S6ZpB!#<nP!#<fD4Q1YQ6:f5!$#[,!#<Y'2Q4lf4!#<Y%[!#<Y'!s='aO2S6\!#<Y$]!#]Y+5!#<E'8!#<E%^Q6C!#<l%6!#<l%_f7!#;jK!#;dI!#;a0LQ1qf6fGfQ!#;d23LOUO<!v]$!#^=$!#:mM!#:K6:Q1wg01WKS6`g01X`S6a!#}N/6bQ3xfA!#:S$f0O2O4O1f;f1g01Z5S6cQ1w!#8%$fB!sK&1O2S6d!#82%d!#{_&O2S6eO1S6fQ4DQ6e!sh%PS6g!se&C!se&!sP$h!se&hQ!$N+$S6iQ3mg01ZjS6jQ6hO1!s6%\ES6kQ6bQ!sY$!s9$]ZS6lQ3x!s9$g01_1S6m!s6'!s$%!#<A=F!#<A-F!#<A1H!#<A<!#:L;s!#zx$6n!#9T%o!#9K+S6p!#jaM!$9sW!}^3q!#7%DV!~n/rO7S6s!#4'fZ!#Iz4!s},!uQ9!t|I!su+O7S6tO8S6u!#thY!zF$0!{#%vQ24f1!zL%wO2S6x!#H-%3!#H-%y!#H-%!s[$!#iZ$24f3!s<$!~}4!#iV3!#gQ&!{Y$8O2fIf!#F{&O5!~>-!}r=6ieO3O1i2g1R!u@$gQ6feQ5^O4g01`OS6zQ2aQ54Q!#gq'B!#gq'56O3Q6dO2eO!$8'$Y!s+$`f8O:g01acS6{!~f,!#E~%c4S6|Q1i!#cYC@Q19fAO2S6}!#cc,ZfYfXQ1AQ6}Q5VQ5WQ5XfTfSfRfQfP!#b@$VfW!#b@FOfNfMfL!#b@'Q!#b;&@OSO2O4Q1;Q1CQ!$h28!x\-!$ee%1!u;'>!sE$!$gr$Kg01dMS6~!uI,FO2S70!uI,Q1AQ!s6$s2f[f\!u0F!so&2O2S71!u1$!z-$D!t=%eaS72!ta%3!#JE%70O2S73!#8f$Ef0O6!sQ%g7S74Q6bQ3xQ73!s@$!$]t$1hLS75Q1if0f2Q4lg01i\S76!v>$Q1[Q15O1S77O2S78O4Q!sR&g01k1S79f2O1Q1|Q!sW'!sO%:O4O2S7;!#6<$i2h2m!$`m$hO2i2i2ms!s4$if2!tT$Q1=Q34Q3vO1S7<Q!$7q%f1!$NX$3v!zP&3uf0Q2jO4Q3xO3S7=!#JD%!sc$54O1S7>Q!#:-%!sc$6b!sH+1EQ!$`5%!#s}$q!s@+4yg01lAS7?!sE,7?!#:s/7@!sn-g01mUS7A!sT,4lQ!s5&!sW&!#j3,7B!sa%24!$V@&7C!ta-~f0Q4;!#rC%!sK$Yf0!vk'O2!#:l%O2S7D!#:&&O2S7E!}<&>O2i2j3Σ!v|%jO2i2k1c!s3$kfKf3p,3SM0!}/0OQ!|t~!|t0f@!$%q&FDOp,3MSTQ6g!wv$uQ2jQ2jO3!#B_%!s7&k!#BV$!s4&!$Ti%3O2Q2U!s;%O2O3g01nlS7FQ1:!$jT&1oJO2!s6$=Q1:!$jl&!#oe6!s5/!s;2!s/$4|!#oeG7GO3i2l2tp!w2$lQ2UQ1:Q7GO2!vu$p,3TPAO6!$>J&p,4CREDf0f8Q7FQ1Ef!#je$KQ!#v^$A!}g%0O4!#RV%4lQ1qQ1oO2S7H!#z9&7I!#Rt&Y!s9$g020bO2S7Jf0!#9Q&!yX%2BO2S7K!yV$!z&/2B!z&&!yb'i2m1z!u:$mQ6c!t\&!w~%fA!t\%!tD+7JfAO2S7L!t8,A!sx&rO2S7M!t8,A!t8,S7NO2S7OO2S7PO2f7Q6cQ7IQ7P!#F'$!s5$LQ7O!#BC=!#qf$S7Q!#BF%D!#BF1F!#BF5S7R!#Wd/5]Q2LQ!#q<$5bQ5dQ5fQ5gQ5iQ5h!#=k,!#Bv96HQ6JO3S7S!#Bv$7T!sH&7T!#UL7!#Tp~!#Tp$!#jt,6O!#jY0S7U!#TZ|!#jCJ!sS%!#j5+!t`C!#i]a!#iO%!#T]'7!#RaC!#hza!$1u%!#Tq'7W!x#J!$2h'd!#F^$!#H='!#hSd!s+$!#Rc6!#g|-2Q!#gr,2Q!#gh$Q!#g[$6@f!s3$!#gD%Q1Yf5!$;c,7Xf7!#L\%Yf6!#gC$!#R;s!#fy,fM!#49$6fHfR!#R;>!#5l,!td%L!#f?U!#G\57LeQ6cQ7MQ7N!#4O:7QQ!#3r[!#zl2yQ4r!#z7/u!#4-+!#cU-6GQ2rO3!#y,'!#y%&7Y!#4E&Y!#bkQ3Q37O4f4!#bk06!y:$O2S7ZO!#xvC!#3|D!#upD!}KE!#rg,4]!|=[!wK0!#[h'2!#qP+4!$9>$!#[o41Q4lf2!#[o$7[!#qJ0!$9{$S7\!|`$3l!|7&4!$EJ+S7]Q7]!|2S!#[;0fMf6fH!#oi1O8!{o/fL!tA,!{mhMeQ1t!#=m&!$yr&fB!$yn-fB!sD$!#lP$!s2'!v^+22!s:&Q!$yK-1~fC!#@;%^!#Za$7^!s`&!s^'8!sH&Q!$y:-1~fD!s^&_!#4>$7_!$yD/Q2<!sH&!$xg+1|fE!#?~+!sN'?!s;'!sN,~fF!s9$fF!$aA+|!s:&!sG&G!s3+6DQ!#ny+O2Q25Q5g!u3,!#nd%!%#Z-1~!$0S&7`!u3&`!u34!sH%!%#U,|fL!s9&!u30L!sN3~fM!s9$fM!u3/M!#p;+~fN!s3'f5Q2]O1!ti$!$zw%!#B#$S7af=Q2X!sB&!$zP%!xM'!#9Q0!$0_:5xO3S7b!s='!$IV-!$0b'}O3S7cO!$vW2p!#5T&s!s[-!sR$dO!$vW+!#^W,7e!#58+<!#BWZ!$nV_PO3Q!$s#/S7f!#?EC!$Sf]!$m9-!t6D!#E@l!#s2+!$q4&!ug+!tTD!$p\'Q3^O8S7g!#@x^Q!zD2!$lA'3!$lA+!$m81S7hQ1KQ!$m1&!{4&!#8K'5!#m5%!#8D/lQ3l!sd'i!#7WL!#@c$!$lL$fR!$lH+fLO!$Tc$J!#6{,L!s+$M!s+$N!s+$O!s+$P!s+$Q!sJ-!#7k$S!s+$T!s+$!#7w;O4!s$%!#[^%6}O2f1O6g0228!#`8,@!#Ud$loO5eO^f2Q1;!#^KgQ!#^F-GO2S7j!#^F1j!#VZ$\f]!#^FF!#^<2Q!#^73jO2S7k!#D]$F!#^7%Q!#^2+k!s;$5Q!#]'&!y\$h!s-&iS7lf2O5Q!#YP-!s-$j!s-&kf0!uv&!v5R7lf3!t#8Q!%?@$2fNO3f0!w'eIO2S7m!w'2m!w'%^f_!w'imO2S7n!w'%H!w'5n!s;$!w';f5!v#2!ua82!uaEJO2S7o!ua2o!ua%_f`!ua`!|?'7oO2S7!#v_%I!ua5p!s;$!ua<6!#c_'!#cW,2O2Q!#c<,!#c4,2!#c4;2O!#c41!#b{&!st%!#bx-!#bd&!s@%BO3Q!#al-!w='!z6&6fR!z6%!wC04!wCELO2S7q!wC2q!wC%afb!wC`6!wC'qO2S7r!wC%K!wC5r!s;$!wC<8!wC74!wC<4!wC<4!wC<4!wC<4!wC9!w+/5!w+EMO2S7s!w+2s!w+%bfcp!#mQK3O2S7t!w6:7!w6'sO2S7u!$#4%!w65u!s;$!vs$!#mB&3Q!#l}-Q79f3O1Q!#lh$!w[89!w[75!#lQ41!#lQ+!ws75!ws<5!ws<5!ws<5!ws'!#ki'1!wq&!#Gs&1!#kf31!#kf5!xV/!|m$:fV!|m%!xa&7!xaEOO2S7v!xa2v!xa%dfe!xaM5O2!x^:9!x^'vO2S7w!x^%N!x^5w!s;$!x^05!x^45!x^A;!x^78!x^54!x^A8!x^<8!x^<8!x^<8!x^44O2S7x!xa04!xa44!xaB!u]39!u]55!u]A9!u]<9!u]<9!u]<9!u]45O2S7y!u]05!u]45!u]>!{>&>fZ!{>%!uf0;!uf57!ufA<!uf<<!uf<<!uf<<!uf48O2S7z!uf08!uf48!uf@!u%3=!u%<=!u%<=!u%<=!u%49O2S7{!u%09!u%49!u%<!wg&Bf^!wg+!u2,?!u2<@!u2<@!u2<@!u24<O!#640<!u/4<!u/>!tb3A!tb<A!tb<A!tb4=!tb2=!tb4=!tb:!vi&Ffb!vi'!tk-C!tk<D!tk<D!tk4@!tk2@!tk4@!tk<!tF3E!tF<E!tF4A!tF2A!tF4A!tF8!v1&Jff!v1'!tO-G!tO<H!tO4D!tO2D!tO4D!tO:!t&3I!t&4E!t&2E!t&4E!t&6!uQ&Nfj!x\-!t3'K!t34H!t32H!t34H!t38!sf'I!sf2I!sf4I!sf4!tq&Rfn!tq$!so%K!so2L!so4L!so6!sW-M!sW4M!sW2!tF&Vfr!{o/~fO!s`4P!s`2g023MS7|!vd%U!#A4DmO2S7}!#A41}p,2s2p+01Cp+01D!#A:LSO2S7~!#A=9W!#A=&}O2S80!#A=$l!#A=380!s;$!#A=/S!#A=3S!#A=@YfMO6!ul$>!s%$K!u{?nO2S81!u{181!u{+Dp+01E!u{MTO2S8!#D::X!u{&81O2S8!$8@%m!u{53!s;$!u{0T!u{4T!u{:S8!%Nn$i!#Y5$!#G3%V!$=[-f0O2S85fZO5!vS'O2!vO084!s`+W!s`&85f[!sV,!ze&[fw!ze%!w,%!w&:pO2S86!w&26!w&+Fp+01G!w&MVO2S87!w&:Z!w&'6O2S8!%%;%o!w&58!s;$!w&0V!w&4V!w&:!v;+Y!v;,]O5!~K&!u|:qO2S89!u|29!u|+Gp+01H!u|MWO2S8:!u|'2!u|1[!u|'9O2S8;!u|%p!u|5;!s;$!u|0W!u|4W!u|CZ!ys0!{C$<f^O5!y;&_f{!y;%!v7:sO2S8=!v72=!v7+Ip+01J!v7MYO2S8>!v7'4!v71]!v7'=O2S8?!v7%r!v75?!s;$!v70Y!v74Y!v7<!u`:tO2S8@!u`2@!u`+Jp+01K!u`MZO2S8A!u`'5!u`1^!u`'@O2S8B!u`%s!u`5B!s;$!u`0Z!u`4Z!u`8!xo+^!xo05O2S8Cfb!xo+cp+01@!#lP&f0!v86vO2S8D!v82D!v8+Lp+01M!v8M\O2S8E!v8'7!v81`!v8'DO2S8F!v8%u!v85F!s;$!v80\!v84\!v82!uO3wO2S8G!uO2G!uO+Mp+01N!uOM]O2S8H!uO%1f8!uO1a!uO'GO2S8I!uO%vf1!uO3I!s;$!uO-1f]!uO/1Q79f]!uO0!xY+b!xY09O2S8Jff!xY+gp+01D!xY-!v&/yO2S8K!v&2K!v&+Op+01P!v&M_O2S8L!v&%3f:!v&1d!v&&!sQ%zO2O2S8!$4I%yf4!v13M!s;$!v1-4f`!v1/4Q79f`!v12!t<,e!t<0{!t<%N!t<%zf5!t<3N!s;$!t<-5fa!t</5Q79fa!t<-!wE+f!wE0=O2S8Ofj!wE+kp+01H!wE-!to'g!to0}!}z$!tl$|f7!tl%!$Ud%fhf8!#HJ$!%>W$8O2S8P!s6$8Q1if}!sE$!%>a-!t$0~!v:$4!v>+!ui'!sJ-!~k%2O2f~!#c$&!ul%9fe!u{/9Q79fe!u{7j!u{0AO2S8Qfn!u{+op+01L!u{'!zH,!uW&jf:!uW/;!tx%!%AS$+01Af;!uW+;!uW4p+01B!uZ1!sm%<O2S8R!sp0Bf<!sp+<!sp8C!sp'!vJ?D!ws$+01Cf=!vM/=fi!vM/=Q79fi!vM7n!vM0EO2S8Sfr!vM+s!},$!vM4!uM%>!v<2Ef?!uJ+?!uJ8F!uJ/!s^+Ff@!s^+@!s^8G!s^%!v$?H!v$'GfA!v$/Afm!v$/AQ79fm!v$7r!v$0IO2fv!u}+wp+01T!u}5!u8'HfB!u8+C!u88JO2S8T!u;CK!u;'JfD!u;/Dfp!u;/DQ79fp!u;0!sz=LO2S8U!s}%KfE!s}/Efq!s}/EQ79fq!s}+!v8+v!v80MO2fz!v8+{p+01X!#3[-!tU:N!uQ'MfG!tR/Hft!tR/HQ79ft!tR-!sN'Ifu!sN/IQ79fu!sN&!tx+z!tx0QO2f~!tx'p+01@p+01\!t{/!sr$Kfw!t%/LQ79fx!t%3}!t%0T!uB%BO5Q1!&JK~!&JK&!s/@J!s%$!tf$dQ1LQ1M!#<E'p+01dO2S8V!$[j,>f=f<Q1AQ8VQ8T!&N~-f5!#<_&29p+02:!#<_E!&F5-g024dQ1OO1S8Wp,2fcQ1gf]Q1hQ!&Es%!%y4$0O2i2n2t!%5t$nO2i2o2t!%y4$oO2i2p2t!#Q`$pO2i2q2t!s^%qO2i2r2a7!s4$rO2i2s2a!sl%sO2i2t2a!sl%tO2i2u2a!sl%uO2i2v2a!sl%vO2i2w2a!#F$$wO2i2x2a!%{:$xO2i2y2t!sB%yO2i2z2t!sB%zO2i2{2t0!s4${!yn,Dp+01`O3fJ!x@j!xvdf!xv6fO2S8X!xv8XQ8U!xv:;p+02<!xvRQ!xl-_!xl7!xf'!x`'!xZ'!xT'!xN'!xH'!xB'!x<'!x6'!x0'!x&'!w|'!wv'!wS~!wSMg!wS6gO2S8Y!wS-?!wS+Y!sL,MO2!w]:<p+02=!w]^`!w]~!w]B!|G,H!#4N$3f0!w<j!wi[i!wi6iO2S8Z!wi-A!wi+Z!sL,O!wi<>p+02?!wi^b!wi~!wi<!wL~!wLDj!wL6jO2S8[!wL-Bf>!wL&[!sL,P!wL<?p+02@!wL^c!wL~!wL:!|/,Lp+01h!|/~!|/7!wX-l!wX6lO2S8\!wX-Df@!wX&\!sL,R!wX<Ap+02B!wX^e!wX~!wX4!w;~!w;;m!w;6mO2S8]!w;-EfAf=!w;$]!sL,S!w;<Bp+02C!w;^f!w;~!w;2!{e,P!z-%!{e~!{e,!wG-o!wG6oO2S8^!wG-GfCf?!wG$^!sL,U!wG<Dp+02E!wG^h!wG~!wG+!w&~!w&2p!w&520O2S8_!w&-HfDf@!w&$_!w&,VO2f<!w&8Ep+02F!w&^i!w&~!w&&!{C,T!ui%!{C~!w6/r!w662O2S8`!w6-JfFfB!w6$`!w6,XO2f>!w68Gp+02H!w6^k!w6~2!vq~!vq%s!vq63O2S8a!vq-KfGfC!vq$a!vq,YO2f?f;!vq6Hp+02I!vq^l!vq}!zy,Xp+024!zyw!v}-u!v}65O2S8b!v}-MfIfE!v}$b!v},[O2fAf=!v}6Jp+02K!v}^n!v}w!v`{v!v`66O2S8c!v`-NfJfF!v`$c!v`,\O2fB!~T$!v`3Kp+02L!v`^o!v`u!zW,\p+028!zWn!vl-x!vl68O2S8d!vl-PfLfH!vl$d!vl,^O2!#GK$!vl4Mp+02N!vl^q!vlo!vOry!vO69O2S8e!vO-QfMfI!vO$e!vO,_O2!#F_$f9!vO2Np+02O!vO^r!vOm!z5,`p+02<!z5e!v[-{!v[6;O2S8f!v[-SfOfK!v[$f!v[,aO2!#Es$f;!v[2Pp+02Q!v[^t!v[g!v>i|!v>6<O2S8g!v>-TfPfL!v>$g!v>,bO2!#E/$!}F$!v>/Qp+02R!v>^u!v>e!yk,dp+02@!yk\!vJ-~!vJ6>O2S8h!vJ-VfRfN!vJ$hQ8V!#D9$f>f:!v@0Sp+02T!v@^w!v@_!u{_p+01@!u~6?O2S8i!u~-WfSfO!u~$i!yJ,eO2!#CP$!|d&!v0,Tp+02U!v0^x!v0]!yB,hp+02D!yBS!v<1B!v<6AO2S8!$x9,fYfUfQ!v<$jQ8Y!#B]$!#7O%!v2,Vp+02W!v2^z!v2W!umZC!um6BO2S8k!um-ZfVfR!um$k!y',hO2!#At$!|7'!uw+Wp+02X!uw^{!uwU!x{,lp+02H!x{J!v'1E!v'6DO2S8l!v'-\fXfT!v'$lQ8[!#A%$!#6N&!uy+Yp+02Z!uy^}!uyO!u\QF!u\6EO2S8!$|^,f]fY!&G3$8m!xa,kO2!#@@$!{\'!uf+Zp+02[!ufG5!uf9~!ufM!xY+20p+02L!xYA!ur1H!ur6GO2S8n!ur-_f[fW!ur$nQ8]!#?M$!#5T&!uh+\p+02!%'tFf7!uh8p+01A!ukG!uNHI!uN6HO2S8!%#?,f`f\!%]t$8o!xB,nO2!#>g$!{+'!uX+]p+02^!uXG8f4!uX:B!uXE!x=,4p+02P!x=8!ud1K!ud6JO2S8p!ud-bf^fZ!ud$pQ8_!#=w$!#4]&!uZ+_p+02!%&BFf:f6!uZ:D!uZ?!u=?L!u=6KO2S8!%#w,fcf_f[!u=$q!sL,1O2!#=@$!zW'!uG+`p+02a!uGG;!zW$!uG7E!uG=!ws,8p+02T!ws/!uS1N!uS6MO2S8r!uS-efaf]!uS$rQ8a!#<M$!#3f&!uI+bp+02!$~cF!#<v$!uI8G!uI7!u+6O!u+6NO2S8!%$L,fffbf^!u+$s!sL,4O2!#;n$!y|'!u6+cp+02d!u6G!#EF$2!u66H!u65!wQ,<p+02X!wQ%!uB-Q!uB6PO2S8t!uB-hfdf`!uB$tQ8c!#:{$!~l'!u8+ep+02f!u8G!#Jt$4!u86J!u8/Q7FQ1>!tn6QO2S8u!tn-ifefa!tn$u!sL,7O2!#:?$!yD'!tx+fp+02g!txG!#C<%OOf1!tx2K!tx,S8v!tv$!$:d$!w2%!$],&p+02@!$;f,!#x$$]O3i2|4Hc2!'Rt$|i2}3ms!|M%}!sp/;!$;Y-Q8vO!u7$?O5g0268S8wQ!&@=+!uo'R!$@=$E!$Ac$p!$Th%!%jJ$!t0$mfw!sN$p+02BO6!sN,L!sN$!sj%4Q!t'8S!t''!$?k&f0p!#Lc%1NO!$8g$mft!s:'2CO6!sQ+!s;+R!tc$O5Q7FQ7<!$|61p+02:Q2jO4S8xQ3xO3Q7<g026TS8y!sO3;!sO$f0O3i2~1l!tM$~!%pA&vQ8xQ8xO3Q!s_%!su'2U!s4%!&R_$w!w3+>O2S8zp+022O6!sZ,8zO3g026k!sO%,2AFp!$%l%1O!tS'p+01Df0O8Q!$o]&!s@$O!$bq$mQ1Y!sP%!$mJ'S8{Q4l!$vb&!sw$O2Q1o!$EB&3mQ1mQ8{Q4cO!%au$n!sx&O!%P^&8y!&#b/1f0O4S8|!${I&p!#Kc$!%s8%!tQ'>!tQ,!%;p$!&x2$!$am$}!u}&O!%S]%i301npB1130i311p!s1$1O!$T-'!u_+<!u_2!${B,S8~!u_2@!u_7~!u_2<!u_4!uP1B!uP4?!tB-90!uS'!uJ%?!uJ,!uE%!u@,!}R,Ep+02aO3!$sv&!v'&!uO&90!u=2C!u=690!u=2?!u=BE!u=4B!u=/1!u=1B!u=?!wE-!$|8,S92!u-2D!u-72!u-2@!u-BF!u-4C!tB/3!u-1C!u-;!wC,Ip+02e!#:>$mQ91!u'2F!u'73!u'2C!u'BI!u'4F!u'/4!u'1F!u'=K!sk0!$}U-!t_1D!t_BJ!t_4G!}U5!t\%G!t\9!v_,Mp+02i!v_$!v=&4!t\2F!t\BM!t\4J!t\;J!t\:!#9&$!w~-L!t@&!sx'!$~:%4lf0!%}B$9!$u&&mf5Q1qp+028O6!sW,!%#S%7HO2g028H!#7'0Mp+01]!t#%!#7'$Rf>O8!u;0!%#C/!&~AH!&}R>S96!vs&!'p7~1HQ!'81&!s$]S97p!{]&2Q6`!#<t%!',v%S98Q1Ep-!%Z0$`!#98&1g029b!w+-!&X=&!sd/!#?6$1!&XL$!&#{%54!yk%f0Q6bO3S99f!$O+$Xi321epB0132Q3v!#<G$f0!&3Y$9:!sL'!sG%f0O>i332Hx!s6$3i341!s1%4!tp+!xL%!%lH%1!&=l$1!ta$O2O2S9;!zW-4g02;:S9<!&<X1p!#F'$!&<[,p,1mp+02ef1p+02_Q1Ef2!t=$!&Gi,p+02h!tB-!&G`&O1Q4Df2!tn$2Q9;!tq02!sU%!$fp$O2!ss0j!&?}'!ss/f0!sd,3!&G3>p+02n!%j8$9!'Dr%!s9$O2S9>!&'w-p+030!&'z69?!&w,&!ss$V!|}$S9@!ss,VO2Q4>!sp/2X!sL&AO2S9B!sv1Cp-!%S&$E!%h<&!%vI26!x8$O2S9Df2Q!%u}F!%eCC!%~Q,!%da+C!%giMg02<SS9E!sB7f4O6S9F!&HfG!&$j'9GO7O6!%f&Hi354__!'vU$35!v^,1m!yg%S9HQ1Kf3Q6wO2!'SZ'!{L,!%d~-35!yS%+032f;!'9E&f;f7O!&er$Ji36!&dR$65pB2136i37!s7&6!s7$7i38!s7&7!s7$!%v#$!&QO1!{'-kf4!{'%4!{'/S9I!~T$2X!|T$!{J%!{h%!{6:9=Q!zM+9@Q9CQ1tp+02W!%6;%!'qM&4;Q1xO3S9JO1S9!%7F%!zV%!%i@$4;Q1|!zg,O2Q9A!%vX/!sB'Q5\!#Cr$!{7&LeS9M!$n]$9BQ24Q9A!sh'5^Q5_p+02Y!sR&NeQ9N!&$M5!u&$37!%s8%!'wi&+038!&et-!s7&!&ew&!s5,S9O!ty3!s@$Q5e!%>n%!}?$9O!%xL$9O!sk'!to'39!sn&PeQ9P!yd-!s%4!&6o1!&eO+xO3Q7S!&%Z%S9Q!sP&9Q!&%XD7f2!'O-58O2S9Rf8!&%a,!&{[,!&%o$!&&@55!se&7O2S9SO4S9T!'k8-O!&|6~!&|6A5OO2S9UO3!&f/P6r!&5X_3IQ3V!&}`&VO2S9V!#3w'W!&+yd!&6|@!&et$!tJ%UO2S9X!tJ+!'Pc`!&f#$9X!&f#$9Z!&cx/!uLD!&eOmZ!&eO,9[!&9c/!#9MXQ6qQ!#9K9:O6S9\!#8s$!s$1!&:#^i394__x7pB0139i3:4__x8!s4$:!#9U3!s%4!&{w6!}q$]!&fA/24f2!%f4$zQ3!&1\&3Q4lf5!&1\$9^O3!s=2aO2S9_O!'DW%1s!%ZD$mQ4lf:Q4V!&{9$!sZ&:!%GN$1m!&;V%:!&{_,!s]$KQ1mf8f9O2f@!#;X6!s+M!&;gCpB1139!s+$:!#<N'24fD!#;1&Q2Fp+02a!&<3&!'Q1+Dp+03;f6f@p!#V\%36p+03@!&<E7A!#=4$!#<G-3:fC!#<G$C!#<G-!y1%!%{8@!%{+9!&{]$3!#=m<!#=J/n20010!s#$211000!s'$i3;1o!sg$;Q5^O4Q!&]]3p+02h!#H'/f1O2!#Iy$3!#IC$O6g02=7S9`f1!#HH'O3g02>JS9a!#ag+gp!#f0%1af2fC!yi$!#Km%?b!#KZ-!sY,if1f0Q54Q99f0i3<2H!tI%<p!#KJ'!#K=&!s:+!#H0?l!#=b%!#G8&lO2S9b!#H,1!#HV%O!&hI6!sm%T!#@U%!sm'T!#H#4!#HM&cO2S9d!sp0!#AA$U!sj%!#A'-V!#A'2V!#A''c!#A'3VQ4;Q!#@q'dQ24Q9c!#@q3!#BO$S9eeQ9e!#@q;5!#@q46!#@q26!#@q0!s5%S9f!#@q36!#@q5f!#@q%f!#@q3!#B<$S9geQ9g!#4k&!#K477Z!'gU/9h!#>qC!':CbQ!&|A$9!'_V&!saP4bO3S9j!&3o'S9k!#9p'6q!#8jH!v-'!#7@&0Q4lf1Q4}O2!#7='!s:'aO2O3O2S9l!#K4$2O2S9m!#5u4!&j-&p+039p+034O!'1P$J!#4Y%!+9A%!&A3&!#4FQ!&AE$!#4LBO;!#3I/8Q9`f!#r0'1aO3g02A:S9np+01bp+02NQ5Kg02BQ!s8-1[Q4_O1S9o!sH'p+01F!~aAk!z/&p!}u,k!&Xa0p+02m!#Sh7q!~d0S!|j&r!sp,S!~g5!~F%!sp3s!{N79D!{9,!z$C!'_H-!y`@!yZ$mf0f0!tR$12E!#rG$UO!'ym$J!wvG!#ON;pQ!v3+9rQ!uMb!&U3&!'DI$5KO2S9tO3S9u!uf$!sE19o!{W$!uyMQ1Yf0!s|&v!s3%!sj$!v4~!v4+!#5$3!#4u$!v6JIQ3SQ9t!ubB!z4&5KO2f0!u;MS9wO9Q9w!%6\$!'_P$5>!#y>%cp+02OQ!'[J+MQ5KO!#^Z$!'Y|'S9xO4i3=4junk!~0$=O2!ss6dp+02PQ9x!#z\$3=!#ii+X!#47%f0!sX0fp+02R!sX$Q!~j%gQ7!#z\%1Q77p+01J!~M@!#^i%!}X+30!~J432!#>,BX!#>,1X!~D5Z!~D6!xdg!{R%77O2S9y!#Nc'z!xrB!sV%{!xuO!xm8h!w4&TO1!xr077!xr5|!xD'!xj8i!sp&UO1Q!sQ,!xo,]p+039!xo4k!s]&W!s]&!&lo$!#[Y+?Q4:Q1\O!#ou&!#;X%!sF%Y!u~&}!$/j%m!+,F%!sd'!sD%~O2Q1Z!s8%1\O2S:0g02Cf!s8'!yuA5!yu25!yu57!yuC]!yu2]!yu5_!yu~E!v_%!#3cG1\!#3cPO3O6!#`y%:0Q9~!$2&%EQ9}Q1E!xV,n!#76$1bO2S:!z&/Af3!'fo0!x8%f1!wz&Y!wz&2f0O6!sv,mQ1YQ:2!sw$!st02O2S:3!sw/!uw$!#Ne&5!{<$24!#A[&O!sV$4Q!'5P&p+036!#mL'Q1rO2S:5O2S:6Q3mQ6jf1O1!s0$kQ6b!sO$3mQ6lQ3!&5t$6m!s0&!s$%!yrA9!yr29!yr5;!yr<g02DOS:7p+02a!{Q$!yw,aO2Q9{!so'!{t$c!sI$!so3!z]$b!z]2b!z]5d!z]7!#W5-!#b~'4K!+2Q@!+22$!#aw54Q37O4S:8!&e<-!#amD!'5fD!#_T,6u!&d=c6xQ7xQ7]!#X$%3f4O2S:9Q!+%9$!'3u6!#Wd=!#?y$!'=,%f9p+03>f8p!$y>$!&c@$7!}B;i3>!#lh%!}M$3>!}S5Q:6eO3i3?2HypB013?i3@1!s1%@!}i$4!#yb+!{_&4!u$,3@g02E@S::!}'%34p+01o!#5l$!}&,Hp+033!}=1p+032!'sR0S:;p+02jQ!#V1,35!s},!}]06!}]+!#~X$36Q3{g02F\S:<!tJ34!tJ5!#3Z03O1O!}I&S:=!#KY$fQ!uw$=f2f1Q3r!tI,7f1O2S:>!~_&!tL$7Q3{!'vr;5H!#}c3:?O1S:@O2S:AO2S:B!#^H$!s{35KO2S:C!tf%Dg02H3S:EQ:>Q:B!sS41E!#XV%4Q5KO1S:FO2S:GO2g02H\S:HQ:>O1Q3~!}H'4!sY/!s4$!uh$H!s}$f0O2O!#tt$@!sI%S:If1!+>?$!#xB%:JQ:AQ:Gg02I:S:K!{n0!s%&Y!t3/!s1:Y!t`'UQ1Eg02I!+_{%g02JCQ1Y!t\&4O2i3A1m!s]$A!s+$0S:L!ut$!uy%!sg$!s1$O2Q:@Q:Fg02JgS:M!+E/%!s%%3{Q3{!t[:3u!+E&'f0O1!$-O$34S:NQ:?Q5K!sD&5KO2O<S:OOBO<O6f0O4Q:D!#7t@;!#7t1;!#7t4=!#>h<!#7o$c!#7o1c!#7o4e!#7o<d!#7o1d!#7o4f!#7o7t!t#,!#wa+7!'cS%:PO1S:Q!#]\+f!#\$%77!ta&f!ta&!t2+77O2S:R!#]i3fQ77!#wn+!sL%SeS:T!#\:-:R!#\:$:R!s}'!#^''g!sZ&UeQ:U!u,&h!#_M4i!#_M2i!#^u&!to%!s5%S:V!to4i!#_Z-!t]&V!t]&V!#_b3j!sn&WeQ:W!#_b;H!#_b4I!#_b2I!#_b0!'`Q%:X!#_b3I!#_b4:X!to&X!#_b3!'{#%:YeQ:Y!}o0!#=F'6!#=F$S:Z!s:&:Z!#y0=!#`1$!#=T-!#yA&!&{a-!s2/!#xR/S:[!'MoY!'KDH9u!#MX&:\O7S:]!#whlH!,-g$2S:^!t2+_!#wmN!#s{<GO7S:`O8O8S:a!#@,a1KQ!'MD%Q9v!#9O$bQ7xQ6]Q1KQ!#@6%f5!~a3S:c!#@8E3!$,y&Fp+03LfDp!$oE%3G!#@6&!#<6+Kf!'h%$f!+vD%O2S:dO2ei3B3H10pB213Bi3C2H9!s2$!u\%!#p9W!#bq:!#AJ6i3D3Hy!tM%D!#8M%?!#;N$O8O7!#K$+!#@v%:;O4Q!#A8'5p+02!#?z+!#=W$e!#SA/4lQ5RQ:eO2O1p!#A=2S:fp!#A;36!t$/!#A;%Q:C!#A9-Q:CQ3{Q!#A2/!t9+C!t9'!#A+0!#A&,g!#;+$fRQ1EQ:gf3f1Q8wQ3ug02KLS:h!st,!uQ%8!uQ&iO2O1S:jQ2jO2Q3u!#3|&!sK$9!sK&k!#N3$lQ24!'+S$:k!#<M'!z#%0130f0Q:jg02KlS:mQ:jO!&%c%1mQ:i!#N0,YQ:i!ub$j!sf'!$EA%3{!uj-kO2S:nO1S:oO1S:p!vW,!tj%:!tj&q!'Ub+1YQ:qf0!tb,2mf0Q:ng02LPS:rQ:n!#D7%!uA1:!zy$sO2S:t!#CN%!sF/g02LnS:uQ1xQ:n!t+%O2S:vQ:EQ:lQ:t!sv2!#@#/Q!s_$!#f9$!#?o$wQ!uN%xO1S:yO2S:zO2Q:HQ:l!#Ce?:If2f2!#CE%2O2Q:sQ:zQ!#C=^:L!uv$k!#AK%:kO2Q:pQ:yQ!#BPM:NQ:oQ:xQ:M!sQ$!s]'5M!#Bv/{Q:wg02MKS:{Q:nQ:n!tD'nO2O<O<!#Bh-v!#Bh9g02N8S:|Q1x!{50=!#CW$2S:}!#T_$!$Ww&Q!s7$!#Wf%u!s7'S:~Q:}O!+Q`+:}Q1x!sO,~Q1!'I\%!s[&!t:/>!t:&O2Q1E!#DI%?!#DI1?!#DI4A!#DIBg!#DI1g!#DI4i!#DI<h!#DI1h!#DI4j!#DI5p-0!$,[5!'e+2yQ2{O!+`yH!s+-4Lf5!#x=,;0f5!#?5+!s@01!'wn4!$988!s6%:!sd/O4S;2!s71!#yMZR!#?%Z!#y%%!#od1QO2S;3O3S;4!sB'QQ9tO3S;5O3S;6!#`@&!$3\97O6S;7O7!tg;!s]:8O6S;8!u,B!#A&'2!+8Q$;9O1O2S;:!'u`/!'0,G!vTV;5!$9u,2Q!tK';!#}<G;;Q3V!vo&;5Q;:!$=I+7!#D=l6!#e#+!sz+!#edD!xB+S;<!$8Ob35i3E4__p!#90$E!}a9!#5B-4l!#ux%!z8$=Q1Yf1!#;m$;>O2O2!&s'$Kf6Q3l!#4n$!#<?%f2!sM&?!$It'Q1YQ;?!#Dw$O2Q7!'kW$!t2'3!t2$Q1Yf4!#5d'!#3]/!#EB?!s+$IpB1135!s+$E!$a`$!#6d-D!t`&@O2S;A!#7D,f5Q;AO3f5f=p+02j!sS$!#F5%6f:p+02NO:!w'$J!#D^4i3F!#_;%!#Ek$Fi3G3z!$MT%Gi3H3H!s3&H!#E14!#E&&!#@f$!#?'1!#>X%!#VA@!#Uv$S;B!#8y+=!#8y4?!#8y5S;C!#8|/!#T{$S;D!#8A+e!#9#4g!#9#5S;!#:T%!#V&%S;F!sj,f!#9,4h!#9,5S;!'r$,!$1c=4L!#74E!#3GU!$#6%!'vh';H!#PLF!#3:$9u!#7V0MQ!#7K$IQ9uO3!#3S6:`!'u9]Q9v!#F{/9v!|R&2!}^&J!#O/%!}H'9m!yn$f3!w;0!|W2!#oE&f;p+03Bf8!$Uh&p!#M?K!s>$?!s+%!#M>=20Q:eQ:f!#M<-6p+021Q5RQ5Tp!#L]37!sI-!u|+5R!#L]/5R!#L]%5TO1O1S;!#3K%S;L!#D_$fSQ1EQ;Lf4!#f=,Q5Rf1O2S;M!vm+!so%2i!s%~!s%V:?O1!s$~!vP$NO1S;OO2S;PO2S;Q!yT%!v911[Q5PO1S;RO2S;S!w$%TQ:EQ;MQ;Q!sT3!#H}+;RO1S;UO2S;V!#Kd$;MO!#KdA1f1Q:JQ;PQ;V!#K]b5RQ5R!#f&&!u3$WQ;OQ;U!#K`Q;NQ;!sn';RO2O<S;X!#K0,;T!#7W:;BQ!#6q';DQ;EQ;FQ;G!#bs%!#H{%!#dd-hQ!#dd1h!#dd0!s5%S;Y!#bs3hQ77Q!#dR0;Y!#a&$;Y!#dR3!#I{$S;ZeQ;Z!t]&j!#dR4kQ!#dR1k!#dR0!s5%S;[!t]4k!#dR4;[!t]&[!#dR3l!sn&\eQ;\!#dR;J!#dR4KQ!#dR1K!#dR0!'U<%;]!#dR3K!#dR4;]!to&]!#dR3!'U:$S;^eQ;^!zM0!$^r2zQ6J!$^g&;_!sE&;_!#d]7!#co[!#FZ@I!$iv0!#:sK;I!#K<%!{K$!#:b6!#bWe1mQ;J!#:k/;J!t?%2O2Q!#b@H4!#b@-N!#b@$Xp+03I!#b@4MfEO2Q:d!$E_%3!u'$!#a~~!#a~-pB!#awA!#;G&O4Q1G!wV$4Q5?!#A>$!s-$1K!+nW%3f2g02NZS;`Q5?f1f0!$-5$!sF'4f3f2O4!s4'!#H/$3{Q:<f2O1O1O2f1O4!#>K&S;a!t%0f1!sa+3!#?>$!sa%!#8w$2f0O4O2!t8,Q!tS%2f!+pL$;b!|i&;b!s|,5f4f3!s|+5!#I^$!s|%!#bU%f2!t_,g02O7S;c!t[%f0O4f!$Vm-12!s-%0i3I3c!%:x$3Ii3J3cs!#z?$Ji3K1!#x_$K!s+$AS;d!vs:;!$Zd$!#J\$J!s+$K!s+$AS;e!$&M$3p+039!$#'2!+s=/S;f!$#826!sF1gf3!&S>$!x]+!s}&;f!v7'!s;$!#dY'!#@]$;f!v>%Q;g!&Yo'!sR'4p+03:!tf38!tF1h!t+/4!#cs'!t+&h!t+&!u22!+ui1!$<C+ip+03EO3f0!s{,6p+03!$&B3:!si2!sU+7!#_I'!#hn2!s^$;!#ha4!tl3!t%3!+:50!$\N%!%@h+!%Ck33>O2S;!%bS,p+01Wp+01Sp!%HQ$AQ;!%b\+2d!&Yt%p!&wq&Cf~fzfvfr!%C}&3Sp+03!%eoGnfjfffbOOf^!%C}028!%Ew,2S;j!&Wd+!uJ0!'$~-!'T_-=Q1>f2!ud6AO2S;k!ud1Zp+01Vp+01R!ud$kQ!,xz'0O2S;lQ1TQ!v2%Bf}fyf!%F{,gO2S;mp+03Vp+03WQ;!%Z@%Q1Y!$<2%gQ!,x=$bO2S;nO2!sF'!s6$o!v8:qfmfifeOOfaQ!,v1%Q1gf1!%I-/1KQ!,%k$!$b1,!yg&!'ou$S;p!s6+!#UH$qO4!sW2!tq&Y!s-%5KO2!sI4Q;nQ1YQ;n!#Ae$!$c0$O3O3p+02;f1!tY&!&ax%!s8-:Q1i!#Jr$r!#5V+1Q;p!{+%g02POS;sQ;mO1!|r1!sS+!te$g02QbS;tQ1B!wY%u!#6>'1Q;ng02S9S;vO!&tL'O!#nc&<!s-&!'_5+;wO4p+03Hp+02lg02TPS;x!%5D0!yv';jQ;w!+8,%1>!|Q<?O2S;y!yk1Xp!&5m%1P!yk$y!yJ,e!|Q%Lp!&PD&Dp+01@f{fwfs!|T+Tp+03!%l;GofkfgfcOOf_!|T29!yE,f0O3Q8w!u79@O2S;z!u71Yp+01Up!%Qq$AQ;z!u7,f!&d+%p!'$D&Ep+01Af|fxft!u7+U!{|%!u7FpflfhfdOOf`!u72:!u7,Q1>g02UeS;{Q1i!~YVDO2S;|!u[1]!u`,!u[$|Q1RQ!~O/!uP,!uu,jO2S;}p+03!|i$ZQ;}!~R3j!~R/~O2Q!~G<t!ut%OOfd!~GX!'yb%<0Q;@!~:8j!~:&j!~:;~!~:$~!~:7>!~:4!s8+!~01<0!#:6%;sQ;}!~'@jQ!}t1~Q!}oCS<!&c:$iS<2f0O3i3L3ms!#Q>$Lg02W4Q1:Q8WQ1Og02WPQ1N!#a_@C!#sW1C!#a\4!+mH=!,/m-!#ae$m!#sc1mO2S<3!#ae2o!#Pi$<4O!#si6n!#Ps%>!#aX130!#aX5f3!,-0'!$Q\C!#q-Y!,P|:!+E,1H!s81!s;$5NO1S<5!#YQ8!s$,S<6O2S<7!#bE&<!#peA<7Q3VQ!,Mt,!$SS<!#Qo&!t0%9Q24Q<6!+t+%f!$Sf->!#Ky>3Fi3M!#iG$7!$-q$M!#L84!t;,1N!#S+$1N!+u>&!zD=!t]$:O2Q<9Q4C!x^+!s='S<!s'$;!y>53!+D^%<<!z},D!z}5!+Dd7<=!#i[/l!zN&>Q9b!zj3n!#iQ6<?!zj&m!#W<$<@Q<3!#iG2o!#iG6<AQ1t!uj+!%9U+!%$N$S<BO!,Cb&<!$uo&4:Q1|!v-,CO2Q<:!#WS/!sC%Q5\Q4=!#WU%<;!xY$:!,^z&5^Q5_!sk,DeQ<D!#Y&%1!#\R332!#\R132!#\R/!s5&S<E!#Y&32!#\R4<!+x%%<E!#\R233!sn&FeQ<F!t]&4!#\R335!#\R135!#\R/!s5&S<G!t]45!#\R4<G!t]&G!#\R236!sn&HeQ<H!#\R;T!#\R4U!#\R2U!#\R0!s5%S<I!to4U!#\R4<I!to&I!#\R3V!sn&JeQ<J!#wL/!+1V'5t!+0q+5xQ2yO!+0X5<K!$&42!$%2%!$&D67Z!$As-!-#e/<L!,94+!sh&3!$&t+!$BQ/O4O4S<M!#]dY!$#j95O6S<N!#7iATQ3VQ4h!#}SL!s=:!,{^U4h!$$v06!#}{H<7!%>B24h!$&&+5~O1S<OO2S<PO!+1UR!s=9<8!$$`cS!w%,!sr,UO8!tbE!$F=-^O8S<Q!$$aV!%9\2Kf3!#rd$!#5W%<B!%7Z'!#6_4f4!,y]1!#:'$4p!#9m/7x!+3-+<R!sA/!s++!#bp535f0Q<;Q<Cp+03>Q<:f>f?!#bp$b!+CW+!ta%!#8U$ei3N3H13pB213Ni3O3H12!s3$Oi3P3H11!s3$P!s+$!#c4~B213F!sJ$!#>$1!t|$1~Q1N!#:g%xO3e!#Fa$=Q1:Q1OQ8W!#M}%!s4$1:Q!#KtZEO2S<S!#Kt0^p!#WT'Q1AQ<S!#Kt2Fp!#WJ&!#Kt+kO2S<Tp+03Zp+03[Q<T!#Kt2k!#Kt,<U!#Kt>u!#W?$OOfe!#KtW!,LY%<V!s6+!#K[7!tc&Y!s-%!#K~8<UQ1YQ<U!#K~6?!#K~3?!#K~9V!#K~+<TO!#K~>k!#K~0<UQ!#VoH!xJ6!uy$W!xJ1[p!#_^'!xJ$W!x0,hO2S<Xp!'Ip&!#_a3!#Sx'Wp+03!&=AGr!#_a$OOfbf0!#Sw-<!x8/i3Q1bpB013Qg02Xip+03A!%4M'2g!#_,;p+01Np!'TX&!zT,fu!tz+!#^m$!tz,p!#^F?fa!ts$p!'1;%3>fE!%Cs$Kp+02G!#H7;9Q!,~N%HQ<OO1S<YO1S<ZO2S<[Q!,~K'<Z!#I0%x!${9%!sH%\!#m''<!+R5%S<^!,}^%!,~-$<Z!,~-+!x\$YS<_!,~$/!sk,pB1!sF$`!#I?%!#Hq$S<a!#I?+F!#I?4!,&E6S<b!#I?/!#H{$S<cQ9>!#I?130!#I?7d!#I?%!#H{$S<e!tR+2o!$3j331!#II7ff5Q4IO1S<gQ<]Q1!%3_@!#<NV!$C80!tx%hO3S<i!,$z/S<j!#?GI!s^%g!st$hQ11Q<Y!#DG$k!#?1+!%4XC!'mk$!#TD$S<l!+XI$<m!s>&!vJ%S<n!xh3E!$Zb&!&/~$!s|$!#Q:$M!#:#D!#Q/7!#o#&2g!tB&o!tB$ep+03;!{x;<<Q!#Om'<>Q<?Q<@Q<A!$$x%!y`'p!$&Z/o!#M-+<4!$$q'!#Wu&q!#?#+S<r!$$t%o!#M#&S<s!#IZ,q!#IZ%q!zT&S<t!#I]+!zi%S<ueS<vQ<u!#Ng'!uT%w!#M3/2!#M322!#M30!s5%S<x!tl/y!#Nm'!#M6%S<z!tl-x!tl&!%c&$O2S<{!#Ns-!sw%|eS<}Q<|!#M?;Q!~6&~!#MB/R!#MB2R!#MB0!s5%S=!-[G-=1!t~&R!#ME&S=!$DE'xQ=!$7Y$Q=!+X$'=3!t~,S!sw&4eS=5Q=!$t/&!#MQ2|!+eQ3yO3!+en&!,I_'nQ6JO!+ec+S=6!sf&=6Q!%c/C!#M?/5Q3:O4S=7!$Pa87!%bTQ!$JPD6N!#3,&=8!$gWN!sH:!+r#C!,[{D!,YU,!$L`F!+rT'=9!%]Pb!xr37xQ!,Xk'5!#cG$6_!+DH$mQ7Xf6O2Q7y!#Ii7!#IuA!+U}+!#4<$!,yy/p!#m3%2!zg$Pp+03Z!,z3/!$J?%Q!&2;&3T!$,{~!$,{;!tN,A!#`[=!#6P:<pQ<rQ<sQ<tQ!#4~$<wQ<yQ<zQ<{Q!#3J:<~Q=1Q=2Q=3Q!}n/!#<J3!%SeC!%R-,;H!%R-O9lQ1mQ;>f!$Fa7!%QW-U!x/$O!%QW+!#IM%T!#yd$=:!%Qb/!x+~!x+71mQ;q!tO+!x,<[Q<^Q<_Q<`Q<aQ!#B9'<cQ<dQ<eQ<fQ!#@p]!-:|-!#ZND!#?oO1mQ7K!#?e$=;!$8C$!#?Z5!},&!%4=$2S=!,L`,!#?`]!%a@%<\!|#~!|#I!s%8!+k~:!,tM%CO2S==!#;-'!s<&BO2S=>!s:'!-cG&7bQ2vO3S=?O3S=@O3O!+za6!,uW2DO2S=A!t0,!#<L&!tD-!sY+=>O3S=B!sQ35v!sQ,z!#=$+!+{\$S=C!s,%DO!+{j/=!ur'=E!#=/Q4!s6'6Q1Ef9O2S=Ff9!#<{-f2!,_z$!sl'!%xq$!sq-9R!sW/!sc1O!%y8~!tQ$!,`D6;;O3S=G!,`9Q!#d8l<!#d82S=H!~nM!uE1<!#d;&<5O2S=IO3S=JQ9V!uPO!#M4BSQ9!%x\J!sr@9V!un0!srC=9!#AjC!,c6C!%{`a!%{R%M!u$J!%{RD!,a5J!w=%!,5>7O!%zEepB0139!s+$:i3R4__x!s4%RQ!#6>=!,aN0!%z=$9!$hq$!#gS'9J!-ak+=!#NX%!,,<'4;!sV$8!sV-1!$iB%4;O2Q6@O!$gX&9!#xR$=LQ7x!%ji+6Q4lf8!%{'$=MO3!s=2aO2S=N!%{',!$v]%4lf<!%{'$9!t/+<!%{'1;!%{',<!sg&Yf!-ZX$f;!#X50!s+V!$jsA!%{/5R!,8&%|!#GR$!v?$!#O|$!s3'!,x?1!#BY';f6f9fbp+02[!#Gw9!%{A/!yO%!#C/,!ul%!#H1~!#H1A1mQ<o!#H1~!#H1L!#?&@5rQ=?!#>:8!-4R'yQ!#=,$!#<~,O!#<~&O!#<~Y9S!&7#1!,ui4!#<H~1!&6Z0=G!-3OP!#Sz~!#SzO!#7xD!--s,w!#6~rQ!#6d@!&1{,7O2!--q-!#Q9$f6O2S=PQ6]!#5D%7!#5D'8!#5D$5O2Q!,pn+v!,EOM!#4cOf0!&0S$3;!#4B8f6!#44F!~f%J!ty%!#4&~!#4&D!tN%AO2efMf3fDf=p+01lO`Q8Wf0!-R<%Xf1!s2%!&R\'LO8f\!-Jp-+02i!$PbR!#r`E!#x+0!#rM%Q<Xp!#rK'Q<X!#wt2h!#wt,=Q!#wt>!#rd,!#wtW!,@D$S=!$~U&B!#wt<h!#hz%h!#wt9=QQ1YQ=Q!#wt6<!#wt3<!#wt8=R!#wt,XO!#wt>h!#wt0=Q!#wtIf0O5S=SQ!+[E%p+02j!$VK[CO2S=T!xt1\p!$Oc'Q1AQ=T!xt3!$OS+!#xp+iO2S=U!y#$p+03YQ=U!y+3i!y+/V!y+?s!$Ow$OOfc!y+X!,F4%=W!s6+!y+<i!y+&i!y+;V!y+$V!y+7=!y+4=!y+:W!y+,=U!y+@i!y+2V!y+K1!+LD$!+Zx,<2!+[^-p+02k!&yc'f2!+[W;<!sY0l!sY,3!+[Z33p+03!'5F%!+[]1!z<HFO2S=X!z<1_!#47+!z<$X!z<3!$#^+!z<,lO2S=!xY$[p+03\Q=Y!z<3l!z</Z!z<?v!#4D$OOff!z<X!,KQ$S=[!s6+!z<<l!z<&l!z<;Z!z<$Z!z<7@!z<4@!z<:[!z<-Y!z<@l!z<2Z!z<D!yB/n!yB,5!+^a4!y$43!y$6GO2S=\!y$1`!#4C+!y$$\!y$3!$\p/!y',mO2S=]!x~$p+03]Q=]!y'3m!y'/^!y'?w!#4C$OOfg!y'X!,QI$S=_!s6+!y'<!&nK&m!y';^!y'$^!y'7A!y'4A!y':_!y'-]!y'@m!y'2^!y'Po!y''<!,<e$lQ1if7p!#k|$f0!y7?5!y76IO2S=`!y71bp!$9P'!y7$`!y73!$1z/!y7,oO2S=ap+03^p+03_Q=a!y73o!y7/b!y7?y!$9P$OOfi!y7XI!y7&c!s6+!y7<o!y7&o!y7;b!y7$b!y77C!y74C!y7:c!y7-a!y7@o!y72b!y7F!xd=6!xd6JO2S=d!xd1cp!#8|'!xd$d!xd3!$9\/!sr,0O2S=e!x_$p+03`Q=e!xd230!xd/f!xd?z!#8|$OOfj!xdXJ!xd&g!s6+!xd;3!%al&0!xd;f!xd$f!xd7D!xd4D!xd:g!xd-e!xd?30!xd2f!xdB!~s-33!~s'Cf:!~s+;p+03!+TE'f0!y598!y56LO2S=h!y51ep+01ap+01]!y5$h!y53!$lj2!su,2O2S=ip+03!~{$bQ=i!y832!y8/j!y8?|fxftfpOOfl!y8X!,gR$S=k!s6+!y8<2!sI&2!y8;j!y8$j!y87F!y84F!y8:k!y8-i!y8@2!y82j!y8<!xV69!xV6MO2S=l!xV1fp!#8P'!xV$l!xV3!$CL2!su,3O2S=m!xQ$p+03cQ=!${@233!xV/n!xV?}!#8P$OOfm!xV/2!xVKM!xV&o!s6+!xV<!%,'&3!xV;n!xV$!${27Gf2!xV2!s8,:Q1if!{c$p!x8,2Q=o!x`-!${,;2!t`%!x`-2Q=n!x`:!~j/!,HK&8Jf>!~j+?p+03!+\w-!y1/;!y16OO2S=q!y11hp!&J2%1`!y1$q!y13Pp!$zc0!su,5O2S=rp+03dp+03eQ=r!y135!y1/s!y1>p!${a+OOfo!y4/4!y4KO!y4&t!s6+!y4<5!sI&5!y4;s!y4$s!y47If4!y42!s8,!y4$4O2S=u!xd,4Q=t!y4-r!y4;4!t`%!y4-4Q=s!y44!xR,<!xR6PO2S=v!xR1ip!#8:'!xR$v!%-x+1O2!xY,Qp!#8A0!s|,6O2S=w!xT$p+03fQ=w!xY36!xY/x!xYB!%#'%OOfp!xY/5!xYKP!xY&y!s6+!xY<6Q:e!xO6x!xO$x!xO7Jf5!xO2!s8,!xO$!{_$z!x#,5Q=y!xO-w!xO;5!t^%!%-_$1!tF%!sg'x!xV2!~\/!'Q+&8OfB!~\+Cp+03!+fX-!y&%!%'~6RO2S={!y&1kp+0!'SA$c!y&${Q1RQ7t!x{,!%7~$p!#DR'!su,8O2S=|p+03gp+03hQ=|!x{38!x{,!xxB!#d\%OOfr!xx/7!xx0!'Vx93SO2S=}!uO1lp!#5+'!uO$}!{S,4!{S/!%1'$p!#53'!s|,9O2S=~!uQ$p+03iQ=~!uV39!{S->0!uYB!#aA+OOfs!u\/8!%-v/!{W?T!{W%>1Q=:!{M8:Q:!%7[4!u#,:!u#/2Q1YQ>2!{b7Nf9O3S>!{e1!s;$!{e,9O2S>!{=-9Q>1!{e,!ve+:O2!{o;!sF%!{o&5!{o-9Q>2!{o0S>5!{r1?!#S1+F!{r+Gp+03`O3S>6!#p@-i3S3ms!&iU$S!v|?S!v|&!%BF&S!#3U<9Q:k!w-5>0!vq$0!vq7M!,#$'!vn'!s8+!,#0%!uq$8Q>7!#3K,~!vZ;8!tT%!vZ%4!vZ-8Q>0!#3K3KQ>3Q>5!v`71!%:E9UO2S>8!|c1np+01jp+01fQ1AQ>8!|c,6!|c/!$aN2!s|,;O2S>!s0$jp+03kQ>9!|c3;!#3;K!$bI+OOfu!|`/!%8X,O2!y8$!y%'f0!xm<V!xm$!s3+5KO2S>!|u9<!sL&<!#>w9!uC+<!}#/;!y4$;!y47Pf;!y42Qf<!y4&R!xd,!tF'W!ty%!||5=!||=<!sF$!yH&8!yH-<!t},=!t},!yZ0!th0Rf=!~f/=O2S><!t6,=!tr&X!tr2;!#Lp;=p+03>!th&9!th-=!th,>!th8!{7/C!{7BYO2S>=!{7022!{<,!{7$=!{7,:!{7/Z!{<2Q;yp+03np+03o!%C5'!t|,?!{&L!#_V/OOfy!{,/>!{,0J!#5?'Kp+03d!#>3,!wb+Tf?!wb/@O2S>>!w0,@!wb&[!wb3k!wb;@p+03A!wb&<!wb-@!ud,A!wb:!tT'AO2S>?!sz,A!tT&\!tT2<W!tT;Ap+03B!tT&=!tT-A!tT,B!tT6!y6/G!y6B]O2S>@!y616!y;,!y6$@!y6$X!y/,^!y42Q=Tp+042p+043Q=!$v{23C!y/L!#T:2OOf}!y2/!'}5-2fN!y2+Op+03h!y2/!wJ$CO!%XP+fD!wG&_!wG3S!wG;Dp+03E!wG&@!wG-D!uR,E!wG8!sh'!#6d&`!tB2=!#~9;Ep+03F!tB&A!tB-!#6^,F!tB4!xa/K!xaBaO2S>A!xa1:!xf,!xa$A!~q,B!~q/b!xm2Q=\p+046p+047Q=\!xh3G!xhL!$vO2OO!xo$!xk/F!xk0R!xk+Sp+03l!xk/!vO$G!wB&b!#9,:H!#9,<Hp+03I!wL&D!wL-H!uR,I!wL6!sf'Ip+03J!sf&E!sf-I!sf,J!sf2!x2/O!x2BeO2S>B!x21>!x7,!x2$BQ1RQ70!x',f!x02!su,KO2S>Cp+04:p+04;Q>C!x83K!x8L!#A>2!x8%F!x8/!'|J-2fV!x8+Wp+040!x84Kp+03L!vl&G!vl-L!tn,M!vl>R!vlBhO2S>D!vl1Ap+02=p!%Ux$AQ>D!vl$m!vl,!#VW,p!#gk$!su'NO2S>Ep+04=p+04>Q>E!vl3N!vlLYp!%Vb'p+01M!vl%I!vl/M!vl0Y!'zj$1!&y\%3O!$sz$>!s9%!-Ia+!&zX%!%L&&5~O1O1S>GO1S>HO2S>IO!#_u&mQ6cQ!$qH$>F!$qH$>FQ>IO2g02ZD!t4'!%P`@!'@G$S>!$Hi$x!s9$!$~K4!'@G6S>K!$~K-3T!uH&L!sp,T!&3A33!$0`%!sp2M!t\&!'5&$S>N!sj,U!$~U4W!$~U6>!$Yq$!$dVS!$UY-U!$d+F7CQ3h!tI+!$|N'Wp!#Jq$!sU$!&0>M!we;>JQ!w#+>LQ>MQ>NQ>OQ!&}scVQ!'+_'!%Q>;:Sf0!u?SS>PO4g02Ze!z8+>IQ>PQ:Se!%/M@!{?%Q!%/=+>H!%/='>I!xV'S>!%=Z%S>S!%/2/>H!%/23>T!%/2/>IO2S>U!w{-YS>V!z2&!{B%!z/,n!{e44!'j56!{b0!{<%!sj,V!{_5X!{_6!tP&!'cC&!sd'W!{Y5!'b0%>WO2S>X!sj0<gQ>R!{bY!%->J!-R;%!|p$9y!%-G/>GO1O3O3!$mUM<m!%~g%{!y:%O2S>YO!%-15Zp!#^9$!zH-!$mO]!zS$>YO2eO5O4!#8@%OQ1\O2S>Zff!&\E'1xQ>!%6V%>Z!tn$O2!#7b/P!x\&!&%4&!u?$f0O2S>[p+03Q!sc$!s0$Q1YQ>[!xi&!#7^'!%'6$!sm&!%Tw-!sV$!%Tw-!$Em%!$Z5&!s5'O!%QL0!s=%Q:S!u8,!%'c&!#7:$\!uE&\!zC0Q28!sK,Q24!&qq%2Q!&Iq$77!sl&S!sl&]!zc%>]Q!-^W1!sK,Q:P!uD%!u6&!#8c$Q1!-^]-!s>-!sT,!%S~%77!$[[$U!$`L+|!s@,!sP,V!s6,!vj$!|Q&!%0w-!'lX23X!%0w0!'tP%>^!vm4!'=,%9LQ1KQ>X!vX$!#9j0!vX&!}L%Q24!'n-%!vX'4;!t2&!'=T$S>!-d>%>_!vX7!sK%Q9J!vX0!&5i$!vX5[!sT3!t7$\!$_5'\!vX2!s@%!sP,!'8c$S>`!v[+48!%Xp34!#AK$!%2T+49!%2T/!s5&S>a!v[3!s@&Q!0fY-!sY%:!sY&bO2S>c!vs$b!#6V/!vs%!sN&!-es1!#F~$!sg%d!vk&d!vk6!sK&!-ey-p+04<!s<&!vk2!s>+y!vk/4!&Me$!s0$!vk1!s@&!sP,>!s6+!/YD%IQ2MQ2NQ2PQ2QQ2RQ2SQ!0c10Q2YQ2[Q2^Q2`fE!0A-0!z]%9Le!&2E$!v\$f@!yx$!-4;%O2fM!sZ0!~}&:S!sZ0!#<-$fH!sE'!#?J:QQ>SQ>TQ>VQ4J!#9=%!s%2!$zp2!0_,7!$y7,!/Z2+5!&'|$sO3S>eQ!-gx&O!/qX9!#3i$f!/qV$>g!sz'x!sQ0>f!/Zh$>hQ!-hD$!$cw'!tv<>e!s/&7c!t&&i!tS1!t:5!-ia'!0a:'>h!u>$!u8+!tB&!$e/P6!s6':!$e/4!sU-4L!sE/!'u[G6Q5}!sQ%!sC/7!sn=!$f9[!$y<KQ!$y<5;:O3Q9U!#>k-!$v8B!%rb[!&a+O!#G7'!%bL~!%bL39y!$}:2>j!v|[9y!0^t$>kQ;;!w#O!t5?=I!t5$!0;wg9U!uc0S>l!su,!xSV>k!&FPY>kQ9y!v?,7!$k3hQ!#664!$z866!/$N1!#7V'5O2S>mQ24f5!#7x'P!${++>n!sr&!${\&77f3O2S>of7!su/!sJ$6f3O!$zT+1xO3S>p!#F$/!t<$qf6!#8s$6Q1YQ>!%LG&O!$l,D!$kyCf0fJfP!#H0$47Q1\O2fI!s2$fQfOf7fVp!$'O%3WO;!#IT,7!#IT2!&Gb4!-qU-3Bi3T3H1!&e0$Ti3U2r!%eN$Ui3V2q!s2%Vi3W3H!0HN$3Wi3X3H!0HJ$3Xi3Y3H1!t>%Y!sk'Z3H14!s3$Zi3[2r!%f;$[i3\2q!s2%\!s+$N!s+$O!s+$!%fY4!-s@q!#Ku%P!#Ku%rfg!#Ku+!#M]$rO2S>s!sK$!#KE'P!xI$s!xI+g02[Q!#_f$!&8?%!%FM$efP!#y}8k!$#l%!$9v&!%cY$S>u!#z$7Q!sL&Q!sL&v!#z'=Q!#_Q+S>w!tv$w!#>B%x!#z-%S>yO3S>zO3!+[{'Z!#NF&q!s+$mQ95!+8?%!#Mp$!+DW%!+J<+3!,v2$3AO6fDf@g02\iS>{Q>tQ>uQ>z!+Kc,!$#L$|!+ZM,!s8%!-w1$!t>$!w6%!uZ$l!v8&~!'JP2!$`b$S?!#>`$!'U6'!+FM$O2Q:5O2S?1!'U+4!tW,WO!+X{$?!'U;'w!sB/S?3!sE%4Q6mQ!s3'!s}$6O2S?7O2S?8!#CzG5p+04!'c,$S?9!#W$'42!#XR44!#XR5S?:!#XU/!$c7$S?;!sp+3ZO2S?<!#X[2!#Q>0!ss'=!#X^%!#LQ$S?>!sm,[O2S??!#Xd+>`!sc3@!#Op%!t%%!#S\/]!#S\2]!tv&A!#Os'!s8'B!#Os3]!&%X4?B!#O[$?B!#7S&!%Wc'!$`+$S?CeQ?!+?B%3_!#QR4`!#QR2`!#QR0!s5%S?D!t]4`!&%X4?DO2S?E!t`$D!sn'!t`+a!sq&FeQ?F!%[B:4?!#Oi4@!#Oi2@!#Oi0!s5%S?!&'L3!s@$!&%[1?!&'L%?G!sk'!to'4!'-@$S?HeQ?H!0?_'B!/eZ$!~5$`S?IQ4CQ>UpB1!s5$JfC!%fA$?K!#K|8!s%%!&_p2wQ5p!%[P&?L!sE3!%FH42pO3!%\/%!s[&M!s[&!s/,!/~^/!#J$A5|!'Ez/!',rL9Rf7!#I~/!+@1~!+@1G;:O!0=1R!#IBV!tC%!&&%$5O2S?N!/mX'!#D'U?NQ9t!#D',!u%C!+A#D!++9V?NQ!/SxL!sS&2!u&L!%3{D!/SKf!0<gD!/S@,6tO!%DI{Q!~Z;!%4R09]!%4K/!#=`&f6Q2B!+bX%!'&T%f!'H,$O2!+?c18Q!+?Y,8Q!+?O/8O2S?OQ!%5/$9!/~`$?Pf5O2Q=!#ue$Yf9!$$~$!0<>08!%CX,:O!%jA%f!$7W$24f:!'fX>!s+G!%CYO!%5z'lp+04!/Ta0J!#@O$9!$%y$Pp+04Ap+04K!%5~2!0<i-!+?V%pB!#l#'!&,s$d!#AJ-!#zX$fF!ua&!%6M~!%6M'!#m?=?1eO!$H,$!+2b%Q>{p+03QQ>vQ>yQ>|Q!#D@2p+03R!#D52R!#D5%Q!#HF%^AS?RQ?1Q?8Q?R!#D%&?7Q?RQ?2Q?6Q6gQ?4Q?5g02^[S?S!{1'CQ3u!'Lq%!+z<0!&j3$!#DK-YO2O3S?T!y^&1!/z/,l!%x2$76!'M6$S?U!#J4'O2i3]1!+&?$]!#<a%>p+03SQ?S!tK;p+03T!tN3X!tN%V!v6,T!|i,!0_G$!#lj$!tT+W!tT-!tO%Q2jQ6c!t<6SQ2jO4Q?3O3S?X!t1,S!&sA+!t1+S!+q',?Y!#R9++01I!#G?F?9Q!#FY'?;Q?=Q?>Q?@!#vj+1!%iOV!'[^-!0${_QQ!%T-$!#Wp1!%jHM:bQ!'22+Q4lQ<n!#UW4!%jX,!$H@$^f;O!%jQ%!|O,!|sU!&DN%!#Af%!|{2Q>wQ>xQ56!|y7!#PN+R!#PN,?Z!'1{/?!#KM&[O2O2Q!},B?R!},%Q!}$8!|Z'Q79f1O!|_-79Q?U!'Vh/!|I>!{x'!+,K$3TO!+A<$?\!wE%79Q?W!sr1!{l&!{N'!s_&SO1!#OS$]!{V%79Q?Y!s_%!{A%!#R|%Y!sV,Q1|Q4!$Ne$S?^!#nz%KQ!tI&!'W=$!u,$m!+vX&!v}$S!v}&!w>':1!#;j-Q:!/~S%?_!sf-!|f~!|fA!#E0]!&0r&!y^%`O3S?a!#E3Za!}F1S?b!~M+?b!}TP!w:+!#50'!w/%S?c!{n+f1!u'&d!w`0?d!}~+S?e!~%9!xR&^!#\;$?f!~4i!#R$%!#~F$fj!#]6$!zh'!zQ0!to'eQ79!#7W'4;O2O1g02_5S?g!s:'!ykS!#V?$!~_%Q!#Vv/!#{m%7!#Vv3!#Wb%!$''$S?hQ??!s],?A!#Vf2i!t2&!#|F$S?jQ!#WK'!vl$k!$112^!#TA%!sm1l!#Us%!#Vw&m!#WX/^!#WX2!#VV&n!#Uy'!s8'o!&0F,?p!#U|%^!&44'?qQ!#T3+o!#T3%!&4p$O2S?r!#V#+_!sw&seS?tQ?s!to&!#W1&u!#Wg/a!#Wg2a!#Wg0!#Vt&v!tl/w!tl&a!&44'?x!tl-vO2S?y!to$v!st&S?z!to,!+2N$S?{eS?|Q?{!#Ws;!#W@&}!#Wv/A!#Wv2A!#Wv0!#W-&~!u%-@!#Wy&A!&47'@!#|U+Q?~!vo&~!sq&S@!#X#,!0t#$S@3eS@4Q@3!#X&'C!#X&/@5Q?JfD!#Wv$@6Q>R!'^9<!#z|35!#zR'y!1\{>7bQ!1\m/!#WZ+S@7!#WW==7f5Q;1O4!#W0'!'^m$!#Vz&S@8!#Wb4!s+$7Z!sN/!sZ19!'^VQ!s=9!#z%J:^!%t?;4{O2S@!#z4j;!+Y~E!#yb,S@;!#ye[!#xwJ!ur59yQ;;!&\5i!udAIQ3SQ!'zT'!#YaCz!sH,UO8S@<!teE!#y:,!&\3&O8S@=!']u`!}46!#wr65!#wr3f6!#Bt%!#g:$!#w[6!#xO24pQ9{Q>m!#:-/>pQ=PQ>!&\{/!s+>!#U:A35S@>!']_$!#:1'!&w]$S@?O2!#7e%!&o?%@@!s6+!sH%A!sX+!sF%B!s3%@?f<f>f?f!s6$Mp+03Q!0'<&i3^!&sA%!#v+$^!#>o,d!$5~-3!'JQ$!&\;$!sK$!#UM~!#UM1!te%!$MaI!#F@?45!#H/'@CQ4!&Q?-~!s@,DO2S@E!#>B/@FQ?jQ?lQ1t!sN,G!#>F'Q4;!#>D+?^O2Q@!#l},S@HQ22!s^%!#>$$@IQ1KQ@EQ24Q@D!#=x&@J!&rj%!t0+KeS@LQ@K!#=v'7!#p>2a!#?d2!+Hv$S@M!#=v,!s8%N!#n_3a!#p>4@!&xn%@N!|&'!#=j,!sn%OeQ@O!t`&c!#p>4d!#?U2d!#?U0!s5%S@P!t]4d!#p>4@PO2S@Q!t`$P!#p>3e!sq&ReQ@R!#?I;C!#p>4D!#?F2D!#?F0!&z^%@S!#p>3D!#p>4@S!vQ&S!#p>3!1l'%@TeQ@T!#?:'F!#?:0UQ?JfG!#?:%V!#?:2!&rn4!s+5!#n@%3Q4L!#n-0!s20!sg'<L!#nQQ!#<18<NQ@;O7S@W!#;_~!&4N+!#;_0@:!#;_~!#;_0<!&pL3!#;8/<QO8S@XO!&o~l!#:41!#3d-!&ou3!#4s$!&ou1!&oiNS@Yf0Q@EQ?^p+040Q@DfAfB!$q1$T!&ol&p!#8m:@D!$3~$@Z!#8f$!$09@!#8x~!#8x9O4O6!#]\<g02`I!#]U,O3!#@'%<!/,9&p+03UfPO3Q!,Im3Q>~Q?0!$0-7RQ?Q!$/y4?ZQ?[!%&a1ffQfwfEQ1Efx!,$Y%a`!$1o,,2Σp!%q'%2h!w[$Q2j!#lZ%1p!+c~&Lp!'Cu%3D!$+}L3!#4N%[!#Rw'43!$+}4!+b~$!#Rt1@\!#<H&hQ?i!#;d%!#[b-!s%%!0ih,!#4a-:8!#|@1!'rEF!&'nE!0x1C!0wNa!0v>%!,J<3!0uf+!#FMR!vL0!&&g$!#t[+1O!&&a&2!#tX$@]!&XH,4!sD+4!&'#'!~V8!#ES=!$_d$_!,3o,!,Y,$3Cp+04>!&X@/!~i/!#\g[mQ7H!&RN'f0O?Q1K!,4T/T!'aU-!{U%!#m7+@^O2O2O1!sX+!#e},!s]+79Q@^!#ez%!v`$!t/1U!#_k-!s7$!t//_!t/9UO!#e+,79Q@_!t/'!t,/!sw%4!0Z^%@`!+>X-!s?%5KO2S@a!sa5p+03V!sV,>:!t+8!#aE%V!#jp,@b!+?f/@!#C,&c!sg&4!/{M%f0!t:0W!+'--!s7$!u|,!uy9XO1f5!sZ%5!#aD+X!s]-!v0'!#hl$!sI+!$^y$O!'wq$!sz1Z!1ST%24f7!+An%!'G,$m!#m6$!sL%YO1Q?^O2S@dQ!#bN$Y!#bNI!#5=$!,Ly%@!&sH+48!#5=$>c!#5'0f!#bz/!#H>%!#ak'`O2S@g!#c/2!%kK%!#c/6!+jS13!+jS43!+jS<!#_'&@h!sg,!+jV%@Q!u,1i!#H]'!#J?3d!#J?2!#hC&!#H]'!yE%j!#H]5!#J<4j!#Fi%j!#J<3!++|%@keQ@k!t]&f!#J<4g!#J<2g!#J<0!&s,%@l!t]4g!#J<5l!t]&l!#J93!+,I$S@meQ@m!#J9;F!#J94G!#J92G!#J90!s5%S@n!#J93G!#J95n!to&n!#J93!1;v%@oeQ@o!#J9$@5Q?JQ!#b5:!#a3?!$9;+!#a8%!#`{/@9f5Q;2!#`O~!#`O><P!#`D;!#[GbQ!#X~24!'EN%@pO!#X~%4!&uk$!s3+!}H%~!s@,!s0%@p!#Xu-Sp+03W!10H-!#Xj=!&y[%@q!#Xm~!#Xmt@eQ!#5F'!#4]$!#5F%!#59/!}[$!#597@CQ@FQ@hQ@iQ@GQ@HQ@IQ@JQ!#WX-f!#4?4g!#4?2g!#4?0!+eW%@r!~`6!#4?4r!|o&r!#4?3!+%c%@seQ@!#p/&i!#4?4j!#4?2j!#4?0!+eW%@t!t]4j!#4?5t!t]&t!#4?3!+%c%@ueQ@u!#4?;I!#4?4J!#4?2J!#4?0!+eW%@v!#4?3J!#4?5v!to&v!#4?3!+%c%@weQ@w!#4?%UQ?JQ!#W:?!'ImD!#Uv~!#Uv<!'Gf=!#TYXQ!#S,06!#S,/Z!#S,=!#Rw~!#Rwc!#Bn2YO1!$ab+@d!#Bo$!%%G/!#}F%!#CQ-:1!08f$4f8!$%3%!#CK-Z!s\%1\O2S@xfq!tC/1YQ@x!#FE%y!1VT+1YQ@y!~/&!ss$+01@f8!1q-$!,ua,!tD'!$[^%!sD29!sD%9!,m=&1!#Hv3!1XI$!$B`+!s<'!$DC&!#Hp4]!sS23]!sS:!#Hz+]!#Hz-z!sf/Q@z!u[-!#Hw/!u:':O2!,y#-!tp&!0`X$!07\$4f;!s<+!tY,S@{!u13^!sV23^!sV0|!u43?f!u&&}!s_/Q@}!u&-S@~!u,$SA0O2SA1!'W^56oQ6pO!2+%N!#_x@Z!#T/8!sr;!,T,[!1Q:J!sS%!1Q+,A2!tc,!,f[O<NQ:!,f@'!#b$`m!-<1$Q6>Q1Kf5!#P'$;!-8L$!,ce9!#aR7!#B:%!yu$!$LC$f<!,xS'<!s<$f1p+044!2&B&Q@{eQ6cQ@|QA!t`'!$84U!,j4R!$7`E<!'jr+!'ZK-!t89:]!,|\J!w9'!+uk+<l!w-0Q!$B[,!+XS$!,|b=!$B\&_f7O!'-/&@|!vp%~Q4D!vps?bO6SA!&cd+A3!ulP?c!u],?e!uNB!#5f%_!#8Y$A4f!,[;+@~!1E_$O4SA5O4i3_1!+7,$_!,~'&:!#7l&6cQ@{Q!#3q1!$a64!%-$+tQ2~!$`d+A!'=k&A!'=k?9!#bqI9G!#40B!~m/!#bq9X!#37Y!{[@4!#6#1!'e=96O6!,s;+!#NHV!$&c46w!$Y@+1Q!1YB,1Q!1Y8$Q1mQ4o!+aA%Q1mQ6yf4!1,_$!,q3@!$%u;!,pU&<!#4Z'!#:y$!&fy,!#4]0!#cX0Q@{eQA5!,Ox%_!,nk/1!,nk-pB213;i3`2N!$yg$`!s+'013`i3a2N!+?6$a!,9#$!sl-12!s/$!sj%2`!,oM4!#=+%n!#ar$A!%ws&n!#ai$A8!#m}7T!%|?6!#?b+T!#?b,A9Q1YQA9!#M,$A:!#nE,SA;f!,pa4Q9`!-TI$ffQO3g02c:SA<fx!,po&gfRQ!s6-3l!s;%vfuO6f0!sf%!sC$fR!se$dPSA=Q1iQA;p+02h!%a+$n!u3$!+=e,l!+?t/A>fafGfCg02eoSA?Q!-Fl03nQ3{Q5HO1SA@O2SAAQA!uU$BQ1mQA8!sI$O2SACO2SAD!sd,AA!v>$O2SAEQ1mQ=:!sQ+FO2SAG!sQ/QA9O2SAH!s4$!sO,IO2SAJ!#A7%!wk$LO2SAM!sa-7!t]&NQ!tP%O!sB/!tP+PQ!tC%Q!s`1!tC$RQ!t6%S!t6&!sW$UO2Q:EQADQALQAOQAUg02fZSAVQABQACQ!t?$!+Xz+1mQ!+WF-m!s=&:HQ9H!,BA1AW!ug$7!+Y5ap!%sm&n!,AI+nO2QA@Q2B!+Y8Q5H!269%1!'e0%AXO<SAYOBSAZ!w&%!sD&A7O2O<Q:HQACO1O6!vC$GQAKQAQQATQAVQAEQAFQ!w9$!v>>!u|+A!|V%!|[%!u@+T!t5+F!t5+JQ4DQ!wm$!t5$HQAIQ!x+$!t5IQA9QA9!u>'9!t/+I!t/%HQ4DO1O6O6O6!#Z{G[Q!#wH7?mQ?pQ?qQ?rQ!$Iq$?uQ?wQ?xQ?zQ!$H::?}Q@0Q@1Q@2Q!$F^,?IQ?JQ?K!#Uv$!+r|8!s%8!'@IA!{s$[O3SA\!sH'!s?%EO2SA]Q!'@0KGO2!'@,4A[O3Q!'?:/SA^O2SA_!$y;3!%EJ,4:O2SA`Q=AO3SAa!u01!%FF'!2e8&O2Q==O3SAb!$yg2!sz%A`Q5vO3SA!uy'!1y}2!29@'^!%G@$yO3Q6KO3SA!%FJ%!u3-e!#@a&!s/+_!$zG2SAf!#gdE!'AU0<O2f<!$z$/!-<:6:!sL1f6Q9R!%EU0:!'Ax1!s^%;!s^27Q=F!$',$SAg!${+~1!1v+'!'+[&9XO3SAh!$2hb!%FnV=J!$Ke&!z@$iO3SAjO!$Kca!$4AE9U!#DFA>O6O7SAk!#`J~1!%Et:!$~B$!v0$l!#mQ%SAm!v5M!t@@MQ3HQAl!#V?J!sr@!u-%QQ<h!%$6$!+w|%!u6%]O2SAn!-?+$Ao!t>gAi!%G?0Ap!u5a!'_b$!#YB~!#YB$!2?$'60!#eg'!s^P4b!%'PM!#M,@OQ3SQAn!va+q!wXaoQ3!-DLM!sr@9X!xL2!-Hk`!-D`%P!ti4R!xLl!#Pr$4Z!xAH!,%g%T!x6,!tXQ!#4W9?O6SAs!tIA;5!tIx@O6SAt!#3%G!s+%MQ?`O3Q9y!%4D%!t_,g02gB!sm7O5SAuO7!%Q50!s$3!%0/j!s+$Ri3b5__x1!#E~$bi3c!s5$!#JE$ci3d!s5$!$tk$d!s+$5!s+$Ei3e4__p!#PO$e!#D@P!1Bd0!'>e$<O2f6O2SAv!#u/'!$Z<'!'?4&4;!sM$9O2SAw!sM+!#uF&f;O2f>O2SAx!$ZB+!t0'77!sa$=O2SAy!sa,!sJ$6!&E\$!%2V%4;O2Q4lf;!$<3$AzO!'N5&=!$F;$A{!%2^1!'Na$!-;%-!s:'!-;%%!t&$sf?O2SA|Q!$<t$@!t,&}!0uQ$!s]$@!t/&~!t[%Q1Yf?!%2g,!0t5%!#Rp&f=!#M7$B0QB0!t3&Yf!,Jy$SB1f=O2!sW'f!1V$&!,J'$SB2!sD0K!t>/1bO!&S5$!sI&!#nh&!#ZI=!s+Y!$]vA!'Pe6!s+$b!s+$c!s+$d!#[W$!s+$!st$3e!#i=-!'&D%B3!#Xt+!''i$SB4!&1D&1mQB3!s@$!#{t%?!#uK$2FQ@@Q@?Q@AQ@B!'DL3QB4!s[$!t5$f9!$+~$p!&sD&Up!$^}'p+04Bp+04L!'Di7!#xH$!%5b9!#XK,4!'9{%B5QB!'u0%!s>'5K!$-V$C!xA,!uL$5p+03i!sR-3i!sR=!v@,!'<F-B!-sw&YQB6!v6$!sc,!y/'!$/&~!$/&7!#zx2QAMeg02gfSB7!#\^$!#[p$:<QA>O1O1O3eO:!&9:%!#\v%A>O4Q!#]8$!#`$7o!w4&8!s6+!|G%9!#`$7U!sL&U!sL&!#`5>U!v}/;!vx$!$`P%B<!#`5-B=p+02ifTQB!+yS-!,\`&B9O2SB>O1SB?p+03k!#_0/B@fhfHfDQ7FQ3uQB?!%-/%!yg'Q@a!,^Q'SBAQ@!1]2%@aQ@aO2SBB!y40Ap!&-:%1mQ>:!sI&C!sI1Q@b!sj&c!sG&D!#3D/0130!$#C%B>!v0$!t]0f0O2SBE!tX%!tM2E!tM'!tB2E!tB%!t74!%-2H!$Cu$!%We$SB!,E'+44!$R446!$R46BG!$5g/!%#j$SBHQ?k!%#O,n!s\3I!$C8%!%|_%B!&;h,]O2SBK!%#O2!-6J6SBL!$4U%!$~n%BM!$67/_Q!$671!$~D%BNO!$4[&!s8'!-lb,SBP!$4^%_!$hM'BQ!#<P'QB!-lh%B!&?L$O2SBR!$4d+!$8`$SBSeSBTQBS!to&!$~q%BU!$6I/bQ!$6I1b!$6I0!$FN%B!,uj,SBW!tl&b!%#O'BX!tl-VO2SBY!to$!,us&SBZ!to,!$hO$SB[eSB\QB[!$6X;!$~q%B]!$6[/!1iw&!$6['B!$6[0!$~V%B!&+g,SB_!$6^%B!%#O'B`!u%-!1j#%B^!sq&SBa!$6d+!$h[$SBbeSBcQBb!#_o<!#BXJ!#[`,!#Yo~!#Yo$QQ3HQ!#Ya~!#Ya1!#UC$!#YH+SBd!tAC!#XB~!#XB$!tc%!#Wv+SBe!#Tv`Z!#Wy/SBf!#W|fM!#W|'!#Wc'SBg!v\D!#W9g!/$F'Bh!suC9!wuD!#U9h!2p\'Bi!t?Dr!wFg!s+%P!-rb,Bj!$4j9!#R'O!#S3B!#TV$!-$5'!#S3S!#RpIM!,gn$Bk!t<a!#TI9AO6SBl!w-NZ!#TI+SBm!tb3!#T1~!#T16!s+$!+VS$cp!#Sn3!s+$ei3f4__p!$$B$f!#8ES!2%&,!#Sf64Q!#SU+SBnQ!#SG-6Q!#S6+SB!3Z+%f7f<O3SB!-bq$Yf7!#S<$AzO2SBqQA{Q7{!#S$19!#S$59!#S$+!#Rv$A}f>O2SBrQ!#Rb-@!23Z,Bs!1Ia&!#R4&B1QB1O!#R'3f?!#HZ%t!sE1L!s~/!#RJ'SBu!sM'!#RN~!#RNv!s+$f!#RT&!#O{%H!us&v!#JL&!-0J$Bw!#KN+n!#Rg%x!#Rg-wp!#}Q%!s3$!ss+2!3{/%4!#B{%!+Rt%By!#S1'!#CJ$!,'9%By!s6+7!$Y7'!sC'!-zJ+QB!&Rv$!#S\%+04H!#SO-Fp!&b<%3Np+03Rp+04Cp+04M!#SO7!#P%$!#SOA!uH&!,kt%Bz!v='!zw${O2SB|!sI+!uk&1mQBz!sH$!#KB/!$UU$O!#Sc,!,2m$!sP6!w:,!,4s-B}!sc'QB!$GM$!sa'!#S_~!#S_M!vV0B9QB!}Q$~QB8!v4&9QB9!ub2!xW$U!sF&:!sF6QB;!sD&<!sD'!ue+Q3{QB?O1Q:rQB>!#O%FBFQ!#NC'BHQBIQBJQBLQBMQBPQBQQBRQ!#KQ$BUQBWQBXQBZQ!#Ir:B]QB_QB`QBaQ!#H>8!#6M&!$B0T!2uCbT!-x$$C0!#kEG!sa24bO3SC!%s^&O7SC!$?N+;<!$CKO3!2:x/0!+4=$C!&8g+!s='aO2SC4!#d''!,w/&1!,m[$C5!$K#%!#5s4f0!~g$!~r,CO!%W&4!~8+!#M[${!#\s~!#\sH2O6Q:hQB?!-9P$:m!{0$O6QB7QB=QB!,Sw&B@!#]#2T!|W$@!#\}:@`Q@a!#\c7VQ!'1/5Q@bQ@c!#\6-C6p+02jfU!,[E$fhfIfEQ!$;c-;PQ@`O2SC7Q!#[I$5RO2SC8O2SC9!sM/!tD$O2SC:Q!#[O$!sO%;O2SC<!sv1bO2SC=!sv$c!sM&>O2SC?!$:8$C@O2SCAO2SCB!s_-S!tW&CQ!tL%!$<r,;S!tL+EQ!tA%F!s`1!tA$GQ!t6%H!t6&IO2SCJ!$;H$C9QCAQCDQCJQAVQC7QC8Q!t:$!$6t@;PQ;S!,m8h!,m,%RQ;XOBSCK!xM$`!$7o%@`!$7o&C8!$8x&C<QC@QCFQCI!u&$:QC;Q!ux$!u&GCKp!+s_&V!$:/+V!t5+;!t5+?Q4DQ!vT$!t5$=QC>Q!vk$!t5I!z5$b!u>'b!t/+>!$:/X!#`%$!-ni14!-ni44!-ni=!#_{$!%_,$QBK!#_x+BN!$|/7!%_u$!t<+3^O2SCLQ4>Q?!%Hm/!#]l%!#^|$!#_Z/`!#_Z2!#^O%C!%GE+!s8'!%GE4`!$nn4C!%GE%C!%GE4!%H5%COeQC!%GE&!-im%!#_K-c!#_K2c!#_K0!#^O%C!%GE4c!$nn4C!&D-$QC!%GB4!%H5%CQeQCQ!#_<;B!$nn4C!#_92C!#_90!#^@%C!-Yq3!s@$!$nn1C!-Y_%CR!$nn3!%H2%CSeQCS!#_,d!$?y1!$?`'A]!$>%&xQ!4?d$O3QA!y`$T!$>n2!$>U'!$>54AcQ!$=P+!$=N$CU!sf&!s/,T!&8o;!#`i~!#`i$T!#`iQ!#_pf!#^wD!#^JD!#]jf!#]=DC2!#]=d!#\h~!x2$!#\O%T!#\O~!$0\&;4!#\Oz!#\A$!t-]!#[~B!#[e$!t-/!#[e~!#[eZp!#[]a1!#[]-!#[G$BoQBpQ!#Zk49Q!+V{,9Q!+Vq%A|Q!#ZS'Bs!1~`&!#ZA'2!$,p%QO2SCV!#Oz+!#ZK$BtQ!s;0L!s;$u!s;'!#Z/~!#Z/~Q!#En$!#US'!++&$SCW!#Yg,!#FT$o!s3'!#Vz%I!#Yg,@q!#YZ1!,3h$Q@q!s6+!#YZ,o!#YZ3CW!s>$!s}$!${2&!#YZ+Gp!+H0%3Op!%48%4Dp+04N!#YZZ!u;+E!#Y7,!s8'5KO2Q5RO!#Uk/!uz%k!sP%>u!sF6!vb,!,B6-CX!t''QC!'/'$!sa'!$,p~!$,pPCBeQB7QC6!->@+!$'Q$;sp,2s7!/9]'!s6%6!s625!s624!s623!s622!s621!s620!s61r!+0V0!s$2SCY!#Qb%!u9,;K!#Qq-!#Pa%O4SCZg02i@!$/u:4!2Y7$SC[!s6+5KO2SC\!#R87!+GN&W!sL&]!$/u=W!y$/^!x{$!$%H%C_!#Re/`p+02kfV!%Q4$+041p+01OfJfF!#KYL6!#KY16!#KY48!#KYB!tm%QCL!#KY+CM!#KY7_!#KY1_O2SCaQ4>Q?!,,Z/!%XY$!#8J>!$uG2!&z#'r!4/f%!-^'$!sM;5x!$\_81]!$\_$r!+wj1>fQ2sO3Q>gO!#FD-!$vCB!$[J,5|!%gT]!#F:@!$V8'Z!$H$%!+oI';8!$NTD!#DpD!#DND!#zCh!&v=g!3#~%!$O_~!#vs%T!/[p+3T!}I%b!tJ$!$Xf&3G!$UF+!#x899O6!#ChS!tj@!tQ&M!#e+G!#EB$!$P$]\!#EBF!t-/!#EB6!#E4c!#Dh0!#D_>KQ1mQ>of2!$Mr$!#<[$f!%LQ%6_!-^f$!&WF$?P!%ab,9!#=U-!$M'$lf7f6O2O2SCcQ6B!$J<$!sK,Cc!/pR$!sU$!%9R$!sU%!#DA%!$:o$YQ1Yf9!$K$,6!#DOV!#C}H!$J28,2loQ4lp+04<!%>G+!#:''b!#Ci%d!#:-%e!#A5-!'on$!%,q&!&vG$b!#[y+CdO!,p++!,6d%QCdp!+8]%!t>&fAp!'^2%3Fp+04A!%dc/?!xy$!%dca!x#,!ue/!09\&SCfO2SCgQC!&\_%C\!v#-!x>+gp!'JN%1mQC]!sH8QC^!sF&_!sF,!#rk+B7QC`!#FB%f!#?\%<Q1i!#=X-O4p+049fcQ?S!2k3A!s//!+I`1!0rwI!s/b!0_/$!55}9!'\T,!55Y;RQ1S!'\>$!54b+Xp+04!s'$YQ1XQ1c!0pWH!'[T,=!'[T/tO5Q1k!$G+%!0c\&!%~}&!$GD&3!s-&4!s-&!+_m&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&!+HY&=!s-&!2oT&!-`,%2@p+03\!&SF/!x2~!x2Vp+03l!x5lW!x:$!x5hsO5Q1j!tm$!56_&!vr&!xB~!xBAp+042!x:1!x1~!x1Pk!'fn@4AO2SCh!x>7Ch!x>>V!xC$!x>hr!x>+k!t_$!xA~!xAFp+03X!x9$!x0~!x0Pj!x0B@O2SCi!x08i!x09!'kc&fO2SCjp+04U!xB$QCj!'kc2f!#Q8+O2!xWbq!xW+!tB$@!t-$!xZ~!xZ<fW!}b1!xF~!xF>i!xFB?O2SCk!xF8k!xF8>Bp+04T!x>$Q>B!x93e!x9`d!x90p!x9+i!ty$!t-$fd!x9~!x92fS!x1$!x$~!x$>!-X2A4>O2SCl!x$8lQ1RQ8L!}H;dO2SCmp+04S!x:$QC!+Xt3d!x5`!1qI-2fo!x5+h!u-$!t-$fc!x5~!x5&p+02K!x0~!x#:g!x#B=O2SCn!'{C0V!x&+n!++7+^O2!x1;cO2SCop+04R!x6$QCo!x13c!x1`!1zz-2!2B>$!x1$gp!'|T%3cfb!x1}p+02G!x%y!wx6f!wxB<O2SCp!wx1Up+02Q!w{&p!}#$H!wt;bO2SCqp+04Q!wy$QC!108%Q!#R>$!wbRa!wb0m!wb+f!tz$!t?$fa!wbup+02C!wZp!wQ6e!wQB;O2SCr!wQ1Tp!1SB&L!wT$r!wT$E!#:W2Ap+04P!wL$Q>A!|=3a!|=`!20|-2fl!wY+e!u&$!t-$f`!wYmp+023!wQg!wH6d!wHB:O2SCs!wH1Sp+02O!#6n$1AQCs!#4s+[O!+:++2;!|$3`O2SCtp+04O!wd$QCt!w_3`!w_`!2:<-2fk!w_+dp!+6:%3`f_!w_ep+01o!wW^!wN6c!wNB9O2SCu!wN1Rp!1_i&J!wN$u!{p$A!wG,!+9d$!wJ1_O2SCvp+04N!wO$QCv!wJ,A4!w@[^!w@0j!w@+c!u3$!tG$f^!w@]p+01k!w8U!w/6b!w/B8O2SCw!w/1Qp!0{{&I!w/$w!w/$>!w/,9p+025p+021!w2/^O2SCxp+04M!w7$QC!-eZ%Q@}!w&V!2HH-2fi!w&+b!u-$!t?$f]!w&Up+01g!vzL!vq6a!vqB7O2SC!-ms0!#7g%p+02H!vq$y!#3J+X!#3J-8p!1HW&0p+01lQ>@p+04L!vs$Q>@!vn'z!vnV\!vn0h!vn+a!u'$p+03]f\!vnMp+01c!vfC!v]6`!v]B6O2SC!-oA0!#6|%p+02G!v]$z!zP$:!vV,7p!/#y%1o!|J%!zS+\O2SC{p+04K!vh$QC{!#7'2\!#7'G!yN$!vx9[!vx0g!vx+`p!+KT%3\f[!vxEp+01_!vp:!vg6_!vgB5O2SC!-pM0!#6=%p+02F!vg$|!vg$7!vg,!+St,p!+Z1$!vg'[O2SC}p+04J!vl$QC!-pS23[!vgL!+Is$!vj7Z!vj0f!vj+_!uI$!t4$fZ!vj=p+01[!vb1!vY6^!vYB4O2SC~!vY1!#5g$p+02E!vY$~!}y,U!}y/!#5n$p+01mp+01!/&h+3ZO2SD0p+04I!ve$QD!42;&@y!vNB!+IP,!vQ5Y!vQ0e!vQ+^!uA$!tH$fY!vQ5p+01!#Ze$!v@6]!v@B3O2SD1!v@1!#56$p+02DQ1AQD1!ys$!v9-!#5/,p+01hQ>=p+04H!v1$Q>=!yf3Y!yfL!,%m$p!,G`'!vA3X!vA0d!vA+]!uB$!t:$fX!vA,p+01SQ6c!v0/\!v0B2O2SD2!v01!#4a$p+02C!v0$2Q1RQ7~!v0,!#4a,p+01!1s/+3XO2SD3p+04G!vB$QD3!v=3X!$4J,D4!v@B!,>~,!xg$!+Nx$S!vC/W!vC0c!vC+\p!+_5%3XfWO4SD5f9!v;$!3HF-!sO$O!3HI2!tu%!3HL>!s^'6bO3SD!'r{$=Q1!1;1-!sF$1qO3SD7!sF&!3>/+!sF'7@O3SD8!sf,!4@U&!sF'BO3SD9Q!2ro+!s@$fWO3SD:Q!+dW'WO2SD;!s6$8Q!52t%!sJ$!$b`'!$V[&2Q!54q+!s6%!54f%D=!u<-~p!'ni'!%MU$D>Q!1IV,!xV%?!sW,>^!sM&@!s:$!$r\&!+=L%DAQ7HO2SD!$c],DAQ!1<#&97!sy&O2SDC!u;$<!+Wp$!#{Z&2O4SD!-vo$!0Pb&!s/,!+[v&Yp+04!$;Z$!%{S%f!/:#+;sQD0O!$=o0!+XP&!$uW&!/cM$SDE!sj-!%DH&DEO2!0RL2O4O2i3g2j!/|h$gO2i3h2j!$aC$hSDFO2SDG!to,W!$>X'DH!uB&!#hZ$!sE%!,_z%;u!0LM%<SDIO2SDJ!sh/D4Q;vO4SDKQ9`Q98!xX,LO2SDMO2SDNO2SDOO2SDPO2SDQO2SDRO2SDSO2SDTO2SDUO2SDVO2SD!yP$!x=$YO2SDZO2SD[O2SD\O2SD]!'ww$PQ6cQD6QD!&oO$!s4$7QD\p+03H!s4$8QD[p+03D!s4$9QD!~J$@!s4$:QDYf6!s1$;QDXfC!s1$<QDWg02jcSD^!zq&p+02lfWQ!s7/41!s<$p!#mT%2YO6fGO!st%=QDVp+03m!s4$>QDUp+03l!s4$?QD!|:$<!s4$@QDSp+038!s4$BQDR!$@mL7!$@m17!$@m->aO!$@c<!$d=%Ca!$@c+@!$@c8!'C~$Q@gQ4>QBY!$@V4!y@&!$vcU!$6[>!-,+$!0nk+W!$9c'SD!-mO+D_!&<wPmQ<lQ!0nM$!$Qx%mQ<nQ@]O!$u17!&oU%cp+01KO!'M2fDBe!xV$CQDQf~!s1$DQDPf0!s1$GQDOQ?SQ4yQDFp+040!s4&!#3S-Xp+043!#3S-!zJ$O2SD`!#3Y+>=!#3Y-SDa!#3\,X!#3\%!,D/$SDb!#3\6b!#3\8!#3V$p+03nQ6c!~['!#7:$!ta20O2SD!,U],D3!ta1d!ta-!$Ja%4!/rH%D!04B6D!04B'n!td1g02l;SDf!t\1;`Q5?!sm&Dc!tG/gQ!tJ&!vr9D`!sS/h!vU6!$P$$D!/L]&D!#dn%1!%b}%!tU0DgO4SDi!u^4!sj&g!sj'dO4SDjO2!t`1!u;%DhQ!x/%!t2&;c!t+,!s`$!yT$iQDjf3f?QDje!%}i$!%|b$!sC$HQDNf1!s1$JQDM!#yd%DIfSf;!sI&KQDLf:f!-}K%!s$CQD5e!sLE!#:#$i4STK!-u,$ii3j4SAV!s4%ji3k4GAP!s4%ki3l4SLa!s4%li3m4AG0!s4%mi3n4AG2!s4%ni3o4ART!s4%oi3p3Hf!}8%pi3q3Hsh!s3$qi3r4Hc!6?O$3ri3s4SHF!%i;$si3t4HDR!s4%t!&=''11!&='3!1P%$u4SLb!sT%u!sTEv3MI!sS%v!sSEw3WM!sS%w!sSEx3MU!sS%x!sS'1!sS:f?!,~6+!sR20!sR3!s+$<!tM2!sL$134!sL1=!sLC!t:+0!t:=3S!sl?2132i3y3Hc!ua%yi3z3cf!s3%zQ1;Q=S!+s]%!~q$J!$d>&pB112AeO8i3{3SL!$e`${i3|3SL!$Gw$|!tF7!s/%i3}3SL!&CE$}pB2!w6$~4SAV!s:%~i404GAP!s4$4!tu%}i414STKL!s:$1i423SHF!s3$2i432E!zc$4!u0$42i443js8!s3$4!&D71!uw5453HDR!sS$5i462jh!s2$6!s_E74AG!-~{$47i484AG01!s4$8i493AC!t|%9i4:2AC!s2$:i4;3FP!s?%;i4<4FR1'!s4$<i4=3FRA!tK$=i4>3_H!x8$4>!tX7!s/%!xX,4<!w8=!sL%i4?2_H!sR$?!sR?!wW$4@3IN!w#%@i4A3PR!u^%Ai4B3ST!s3%B!t#$|p+01Rf0flO7!t8'C2F2!t8$C!{+Ci4D2w!|L$4D!sREE2w5!sR$E!sREF2w4!sR$F!sREG2w!yR%G!sREH2e!u^$4H!sREI2e!uR%I!sREJ2e!uR%J!sREK2e!uR%K!sREL2e!uR%L!sREM2e!w~%M!sREN2e1!sR$N!sREO2w!s~%O!sREP2w!s~%P!sREQ2w!s2$4Q!sRB|i4R3WS!tS%Ri4S3W!z`&!#5x+!|l?A!sLHBi4T3WM!t#%T!sY2!#9\44U3MI!sS%U!sSEV4ART!sT%V!sTC!v+7!st1W3R!v+&W!sS'!#:S:i4X2m!sR%X!wYC!sr+!vE>2}!sl?!#6Y$Y3FUT!tA$Yi4Z3F6!{U%Z!wMCi4[3F!6W1$4[!sSE\3CR!z'%\!sSE]3VS!sS%]!sSE^3SP!sS%^!wSE_3LV!sS%_!sSE`4FR!tV&`!sTEa3Hc!x&%a!xVC!s+$>!xPC!s+$@!sLCi4b3cf!tG%bO8i4c4ART!#;d$ci4d3EUB!s3$di4e3Hcf!sP$ei4f2!s2&fi4g4SA!v6&gi4h4GA!vq&hi4i3SL!s3%ii4j3ST!s3%ji4k3MI!s3%ki4l3WM!s3%li4m3MU!s3%mi4n4SP3!to%ni4o3HSP!s3$opB013gi4p2jx!s8$p!s8$hi4q2m!se%qpB012?Q1EQ1GQ!5mr'51Q52Q57Q59Q5;Q5=Q5JQ5SQ!5g>$5Z!#B&&fI!#B#-4!1Qe]3g!sh$!2&h$h!s2$qpB112?Q3mQ3oQ3!2F9%f:f;O3f4Q3og02lV!-Gz-!5ia%!$?\&!5fJ%!6mH'HfGfFfEfDfCfB!2;j&!6mHQ!6cZ%!4z8'!5zX$4STK!5L\=!'FM&uO2SDkQ47Q5[Q2!,YY/SDl!#Yi%!#XoZ!5xBKTQ3SQ!1I<'!#XaR!$e~$0!&3@,1O2SDmQ1mf1Q7[!#Xj8!wl03LOUO3SDnp!#Xq'!5>$>!+=I$Q4~O2ef3!w+;DkQDl!/9x,_O1SDoO2!,1V+D!'zg%!/9m'DoO2SDp!u$'SDq!#S8%!,1^-Do!,1^2!,1[/!se,!ua$Y!x3%f2!/ag$Dq!x:8!-u]q!,/@-1_!#X4$!xJHQ1EQ!-ub&!u?2EQ!-uQ-!1Lk%!wk/!s8%!5VF6!-uE'DpO2eSDrf0f4p,3MI0OZ!/Ho8!#j%41=!-<d%!57>+Q!5v$-4|O1SDsO2SDtO2SD!2A,-OfNfMQ1AQDu!5,_+I!~]'!~U$fKf!2t7G!#31'!57U22OS!#p]$!,^J44!6ck%!+b/&Dvp,1m!,{Q0!s7-!,{F%<Q1i!1|9%QDt!#\5'2QD!,uJ,!u~&xO2SDwO1SDx!#^8,A!}@%y!s900O2QCYO3SDzO3O3SD{O!,g:+D|O2i4r2j!#94$rO2i4s2j!#8i$!2nj%4!2ai&iQ!6}@%Q!6},/!#6c~!#6c&Q!6}$&SD}O3Q!5=a<!/y&'!tx7MfLfK!tx-J!y&,fDfC!txXBfAf@f?!tx5f0O3SD~pB013LSE0O4SE1!u&;!{pN!{O0PfO!2k>$!{O/!uM+!uG$fLf!3tNF!ww'!{O;D|O!y:+!y49SE2O4f=f<Q!/}t/!u`-E0QE2!/}t+D~!/{f&!ws7!57f%!ws+K!wu1!wsX!zO$f@!ym6E3!#4FX!wT0RfQfP!wT3!6#8%fH!wT%Nf!2ywG!u\+!wT]4O2f!09x$6i4t1E!sF$t!zN%O8f;!6'g:!uw^QfP!2oe$!uw/!x#+!uw%Mf!3$AG!}J+!uw[!4Zs$|!uV4E!#_,$!46F=!ukRSfR!2o<$!uk/M!6+x+2s2fOf!3y5F!#:?+!ukUSE5!un+!#3m7!-Y<$SE!$J5&!-Y?2E5!s\:3O5SE!$OD&!-YB'fAO3SE8f!-YB6!v]PUfTfS!v]3!5CE%!#7T$2fQf!2|GG!y~+!v]U!ur:5O5SE!1w?&!uXF4!uX7VfU!2oY$!uX/P!5Ey+2s2fRfS!uXG!#3Q'!uXj<f6O5SE:!-RG&fEO3SE;f0!udH6!ud7XfWfV!ud3R!66M&!ud%Tf!05~G!|S&!udY!u6F7!u67YfX!2n}$!u6/!5KI%!#7b$2fUf!05}G!{&+!u6S!wr8!-KC/!#S~+SE<f0!u_B9!u_7[fZfY!u_3U!5N-&!u_%Wf!/cdG!6;p'!u_M!t}?:!t}7\f[!2nO$!t}/V!u#'!t}%XfY!t}G!zJ+!t}33!#IJ,!#I'%3!#I'23O3SE=Q!$9g'3O2SE!,xn$<!s6$!#I833QDtQ!#HE-!v+3!x]8!-E6/!50O+SE?!1aJ$!vU5<!vU7^f]f\!vU3!}Z$fU!6@a$2fZf!2yrG!5T6'!vU35!vU55!vU3!s7&!-=C%!vH$5!vH45!vH=!uf6=!uf7_f^!2oz$!uf/Y!uh'!uf%!5^-H!{p,!uf36!uf56!s7&9!y/,6O2SE@!ue,6!ue46!#OA+!#O-':3Q!#Ng%EA!u~5!y@8!-?r/fQ!y@,B!y@&!vO'?!vO7af`f_!vO3!~z$fX!5Yb$2f]f!2zgG!}D&!vO58!vO58!y73!-7/0!47,-!vP-8!vP6!#RE$4O2SEC!vZ+DO!-6{1!ux%@!ux7bfa!2q{$!ux/\!uz'!ux%!5%+H!|e,!ux39!ux59!ux39O3SEEQ1KQ!-=j%!u{$9!u{49!u{<5O2SEF!sB'yQCY!%X,%EG!v-,!yZ8Q!-=Z-f!,]]'SEHf!-FN&B!vZ7dfcfb!vZ3^f]!v^%!vZ%`f!2|@G!}[&!vZ5;!vZ$!-EP%!tQ5efdfc!tQ3_!tS'!tQ%!5#3H!{[,!tQ3<OS!#Ff%!x-,=O3SEI!x11!s:$J!x1$<!x1,=!x14=!x1<9O2SEK!s9&EF!x1-L!x1'SEM!#CU;!-4O,fYO3SEN!#h2-i4u3m!0bE$4u!uD1<!zL3<O3SEOQ!-;D+!4>,-!uA-<!uA<8O2SEP!uA'C!uA-Q!zL/KQEIQEM!#QB7=!xb:gfffe!xb3af`!xf%!xb%cfd!xbG!~G&!xb5>OS!-8@%!vc'!-@G$!vO&?!vO3@O3SE!vI$>!#>M,@!vO4@!vO<<O2SES!vO'P!vO-TO!-7x-!tA+AO3SEU!tA$?!tA,A!tA4A!tA<=O2SE!0&r&EK!tA-WO4!#34:!w]<kfjfi!w]3!}V$fb!~c%2fgfh!w]G!x9+!w]3B!w]$!-6k,f]O3SEX!wi,!v=+C!wi&:Q1ifDO2SEY!vD,D!vD4D!vD<@O2SEZ!vD'S!vD-[O!-6b+!t5$EO2SE\!t5,E!t54E!t5<AO2SE]!t5'V!t5-^O4!wQRofnfm!wQ3ifh!|I%!wQ%kfl!wQG!x,+!wQ3F!wQ$!-5Q,faO3SE_!wQ,!v1$G!v>&!v-$H!v-4H!v-<!wy$!$K'&EZ!v--aO4!s{/I!s{4I!s{<E!$XX'E]!sx-b!-1[,!v~Gsfrfq!v~3mfl!{j%!v~%ofp!v~G!wZ+!v~3J!v~$!-4?,feO3SEc!v~,!ut$K!ut4L!ut<HO2SEd!uw'`!uw-e!uwRvfuft!uw3!z6&!yn%2fr!0dM$!uwC!vQ$fh!uw5M!uw$YO5Q;dQ;ef0fOQDt!$Kl%!$MK%!$N70!ud1KO2SEf!$Mu,EgO!$R%-A!zZ$!sE-h!v&%iQ5T!5~N&!vp%!tF$Ei!w$+OQ1YQDt!$Mm%Ei!$Mm%5TO!-<h/P!t}PLO2SEj!$`$-!wo'd!ts/k!ts%l!t[+P!t[1l!t[-!yP&]fk!0uM+fR!tdPN!vA1m!v`2J!$R{/!$b+-S!te0!t>LOO2SEn!tA/oO3QE!%s2$!uP-A?!z[$EQ5R!t7&:@O2SEpO3SEq!sB35!xz$rO3!&EH,!#|q%!&EM-!s9+Q!']&$!s7$f1f0O3!']31Es!&HC+EpQEr!&I9bDt!}l$UQ1EQDtO2Q:@Q5KQ!1vS$!$%'A!$+f&!$#O>!&6F?4!'Lj,!%qG&!,,y$DsO2SEtO3SEu!&k-$Ev!%ov'!$#BB!wK%;=!$+c'!st%w!wU$O3!$#O$!22{'!2DY,!$+=<O4QEq!''p%EpQ!$g['Vf0!y-$!tK$mf1!1AZ$6QCZg02n3SEx!sL$!zO$!zC&!z=8RO2SEy!z=/zO3SE{QEmf3!1-o&!sn%!{91!sk+:<QE{O1g02oLSE|!s3$O2QEm!|+&!x9~1EQEuQ3HQ!&Zh'SE}!wmKEwQC3O3SE~!w^W!sk&Dt!$pe$!wg%4!|z$!$%X3!t$+!$%W%F0p,1mfYO3!x+&HQDt!29x$!$&;3Dt!sb0!s_$XO3fiQDtfYQ;`Q1Fg030dQDw!#3o$1FfUQ33!7%4$F1O3O3fQQF1!wOf!%wp8E}!wiH!&^p+Q3_Q!6P4<!tS$mQE~!wn-4O!7+}$!wmVtQDt!&MA0!s7$!&M?+!sF'SF2O2Q1~!s6,!+y:-22!sn+!-/[-F!+To$QF3!&-g/Q28!sU,!-/I,F!&`Q%F3!-/<2!tt,!--d&F!-/01!sH63QDt!sH+F2!s:&1EQ1vQ21Q23Q27Q29Q2;Q2=Q2>Q2@Q!7nz0f5Q2\O1SF4Q!5n6$!s3$5Q!7iQ3Q!5lVO!5kGE!7]`[!5mBJ!&{s&EtO3Q3HQ!7\Y6!5j#-!6W^T!vA4hQ3i!5j,'Q1Yf5QDsO2Q!7W?,!5iAZ!&?T%!5iE+x!5iE~!5iE-f0!3eW%2!#?j%!6=z$!$mO'ErO2SF6O1SF7O3SF8!uu'x!1of%F6O2SF9!#?r$!'t'%=Q3uO1Q3{!#?j'3uQ3ug032!1pW&3{!,q-$!'AO$!6?D%!#@&$g032!$VN%!#6B$!#@5'F:Q2jQ1x!#??%1xO2QF7QF9!1sgEQ:{QF6QF6!sc&F6!1sb$!#67:!1sP$F6O!1s;0!s7$!}W&9QF6!1s0,F6!$:&$F;!sG,1!1s3&F9Q1E!#74-!&,a/!&9C'>i!&8L1SF<!'mw77Z!,i12!s2'SF=!&pqZ!'imY!1oL1Z!1^t$F>!'+x2!}b$9!,;h$!&4k&F!&2y<<NQ3^O!'bw/!tXC!-/P,!&2\L!&2D'!wX/3!1j[0C!'Ns$Yf1!~R%5KO2SF?O2!3Fq&Kf!2k:+!xc+!|9'!$GZ$!~k7!1i\,!yM'f3!ym$!~q+4!6VF/!$EE%i4v3z!6v4$4vi4w3H!s3&w!sF$!#E;2F8!2'z$Q2jQ3u!#C}%[QEr!#Co'f0QF1!$xi0!v4$0g0332fZQEr!#?II!{82!&As'6nO!1xv;!7JVf!7WYD!7SH-!y`CSQ!#J8'!&9BR!u{,4kQ!7R>&!&8\%!$P5'!%%w%1x!sB+!yn+O2!#9;Ff!7Qy2u!&55/6!yJ-!$P\>Q1xQEr!0%u=!xL/!13C-!7`_'!$O6|EvQ3S!10B,!$N~H1mQF!6}C$!vY/!$O#0b!v64!$O#<1m!{b$@O2eO4QF7!/x$,3fef;O@pB214m!s:%i4x3FRa!s9$x!s+$g!s?%pB0!s2$014x!$`@<i4y3FR!$_6$y!sx'z4Hc!8<D$4z!s+$y!s+$j!$`;11!$a/64k!sLHl!sLHm!sLCfC!${zP4r!$buF4s!sLHq!sLC!t`+!$lZ>u!sl?!$i;${3Hc!#s~${i4|3cf!s3%|O8i4}1W!x'$}i4~3A!$bg%~!3QF$pg034J!$`1~!$`1h!#7w4!$_f~Q3SQ!3%A+!$_fN!$_M'!0Q/1!#5}$Q!$_8Q50!$_8$!$Z@V!$A2;!$ZI5`O1SF@O2SFAO2SF!-ya,!$Qx+FB!#hU+!$Qxq3!$ZI<5!#Wp2Cp,!$8D+!$86$!$8+5FA!#dT'3QFA!#\o,Hf2O2QD{O3SF!$-C,SFE!$>'83g!$>3&!s-%2iQ!$X1,!$V0W!w`<!w?0!$Nj'!w?/!$Njq!w?%!uqMSFF!$VADFF!$VA5!$TnJ!v:I!$O9'!v:/!$O9q!v:UG!$U#+!sA$!$Tzc!v'I!$W|'!v'/!$W|q!v'S!$U3:FG!$U3T!u|ITfS!4Bc$!u|/N!$Ki+2s2fPf!4R>G!#52'!u|]SFH!v#+1Q!$U&;FHQ!$Th,!$T\I!v-I!$R3'!v-/!$R3q!v-MQ!$TSF!uO45!uO7!7bf'!uO/!7aCh!uOX:Q!$T>C!uO47!uO7!$R7'!uO/!$R7q!uON!uGP8!uG7!6x}'!uG/!7&sq!uGKQ!$T4=!uD4:!uD7!$R>'!uD/!$R>w!uD?!u6H;!u67]f\!4A`$!u6/W!$J2+2s2fYf!4NSG!zQ+!u634!#CO,!#C0%4!$<u2!s7&!/le%<Q1if4!#C;34QFAQ!#B~-!v0;Q!$Su4!v,4=!v,7!$Q>'!v,/!$Q>}!v,&!$Q>/!$Q45!uz-6!uzE!ul?>!ul7`f_!4Bz$!ul/Z!$IQ+2!6SlK!{_,!ul37!ul57!xs3!s7';!uw,7!uw47!#I023!#I0%!$ZH=!$SZ'!v-4@!v-7!$Pi'!v-/!$Pi}!v-&!$Pi%!$P[;!u{-9!u{35!u{>!um6A!um7cfb!4De$!um/]!$H9+2!6R{K!|?,!um3:!um5:!xu3!5d>/!-Ko%!v#%:!v#4:!v#36O2QEA!v#7QEH!$YP1C!u|7!$QO'!u|/!$QOt!u|3!$O0%!$Nz;!uj-<!uj-IQED!uc1!uU,D!uU7ffefd!uU3!$I,%!#5/$!6P,J!{v,!uU3=!uU5!/d#%!$Sl;!uU-=!xA39O2QEG!u\/!$SM7S!$O\2!u|%F!u|7hfgff!u|3b!$QB&!u|%!6MHH!$Y'+!u|3?!u|$!$XO-!tQ0ifhfg!tQ3c!tS'!tQ%ef!4POG!zZ+!tQ3@!$XO-!wP&AO3SFI!wS$!$Q::!wS-A!wS3=O2QEL!wS,SFJ!wV:<fNO5QE!/D-/!}@$u!t_1!6>5%!$T3;!t\-@!t\3<O2QEQ!y11KQFIQFJ!$G=B!wS0!$Ra'!wS/!$Ra{!$RU-!u}+C!#5]2D!v6&!$R\4!v0-D!v03@O2QET!v0,!sz1E!sz&!$RI4!sz-E!sz3AO2QEW!sz'!vwP!$R/'!vw/!$R/{!$Q{-!uj+G!#9E-HO!$R44!uq-H!uq3DO2QE[!uq,!sn'IO!$R#4!sn-I!sn3EO2QE^!sn%!v_P!$Qh'!v_/!$Qh{!$Q\-!u^$K!u^/L!u^4L!u^3HO2QEa!u^'!s_'M!s_4M!s_3IO2QE!+e{$!v=Owfvfu!v=3q!$R0&!v=%s!25D$!v=C!vq+!v=3N!v=$Z!$U#'[fi!$%\&!$T|'O!uX4P!uX3LO2QEe!uXTzfyfx!uX3t!y-%!xf%2fvfw!uXG!$U<'!uX3Q!uX$]!$T`,S!u43O!$P^/FK!$Gm%!$Ox1!sH-!8@D&EfQ!$TO$Q5TO3SFM!$TQ0!t7$FK!vU+SQ1YQFA!$Q5%FK!$PJ%FM!$TQ0T!tn3P!tn1N!sw+T!sw1N!sw&!u5/!tz,jQ!$TV$!tz$!$T6'afo!$T6,V!tI3R!$,d0!sM&W!tF0!sV/S!sV0!t]?n!$SG%!t]'!$SC'!t%%2BO2SFO!s4&A@O2SFPO3SF!-7{&FOQFO!$SCIEs!sU%!$9+&OO2SFRQFPQFO!$S'bF!#?,$!t#%A!,1;'AY!$S'~!$S'%!$R}7!#u,$SO3SF!8`I%FUQ3HQFU!$S'Q!$S$&!sw%!0//$SFWQFW!$S-[FQ!$NE%FPQ!$S-'Zf0!y::y!$QY%!y:&!to$mf1QFO!3aC+fYQFO!sf95@Q5AfQO!2Qh/fM!$[e2!z@'!~~'[!sw,!sq2SO2SFXQE!8A,$FYQ5T!6=4&!tZ%!sa$FY!|7+[!z~$O!}W'Y!$_{9\!t@<T!u32P!u33SFZ!t<+\!t<1Z!$_\4i!6Ok%!sV%^!tE<VO2QEz!$^z/_!t'0!s\8WO2SF!0oS&FX!tw1!$^g=FO!$^g$F\O3SF]!sB3!$==$^!~JM!$^D'F\QF^!~?dO!s%$R!$^<~!$^<>FU!/&J-!$]xPFW!$]n`F]!}f'\Q!}f+b!$]n9!sD%a!&G0&!|^+c!v^$!yA1[O2SF!0oi&F[!yA/SF`!6Cf&!sx%!sf&!zH+c!{M1L!yp%SFaQF`!|f1d!s`2dQFa!tU0\!|m2X!|m2!|F'qp!6M,$!|I+f!t$2g!t$3_!t$+F_!sy2!#;01!{E%b!uK,5AO1SFcO2SFdO3SFe!#;8&!sJ'77O2SFf!#;CMbQF!+-'&FbO2QFdQFf!|#lFcQ77!,EMRAQ7!,E/&77O2!3Cf$!#;v~!#;v'FT!|_$!|p1y!|pT1YQF!0CW$!|x&!u=$!|x\e!|x'!'b5$!yl$jf0!yk0b!zm2^!zm1SFg!#;k-b!}L-i!xo$!sa-a!sq2]!{`4!$hm$jQFb!s?'QFg!s1'f0!$hG'!sH$!$hG<FgO1QE|!s-$!t23g035hfkQFOQDwf4!|\+!s8$!tl-!sf$LO1SFh!#G10iO4Q!&F5'lQFA!#I'/5@Q5HfhO2SF!$tr,SFkQFi!~;%!#3/&m!#Fv2i!t61!$u0+mQ!#HA/!$u0&FiO!&F@5!t`$FkO4SFm!s9+!sf0k!sf-SFn!&F<'m!uB,Fl!t}&!t+&;c!s~'!s\$Q6cQFmQFnfEf0QFneO!vf,l!uM,Fj!uk'!|q~!|k%!$gp-SFo!|^KFVQC4O3SFp!|QW!sk'AQ50!$l['50!s+$3Q!$l=%o!$l='ZQFA!$l=9FA!$l=4nO3p+01@QFAfofkQFhQE|!|N0g!|^2c!{R2!$lJ|!wUG!+Lt'Fo!$lJI!wZ,3O3QF!%vH$!$lJWFA!$lJ1F!-sG/!sF'SFqO2Q1~!s6,!-,z0!sn+!$lJ/!-,x%Fr!$lJ3!sU+!$lJ-rO!$lJ$r!$lJ3!tt+!$l$'q!$lJ1!sH5rQFA!$lJ+q!s:&1!$lJMQF4Q7aQ!$l<~!$l<~!$l<8FS!$l<<!t2;!t#@!,L5$!7Z0&!sr,^!'m9-!$m2xF@O!$m2/3n!2KQ'!s+8!$m;Sp+01O!$m>~!$m>1!5I\$!$m>,5H!$m>+FbO2SFsO1SFtO3SFu!v%&2B!$m>&sO2SFv!$m>AF:!,b4%AXQFtQFv!$lHJsQFs!#E}&s!$lHGsO!$lH1!to$!2`l&FvQFs!$lK-sQ!3`U,Fv!$lH,vQ!$lH=!$l,,!$k^r!4ybC!,Nj,!$kS4!|y$!$kS$SFx!$}T,!$lsUFxQ3S!1q$,<N!$k}MG!$k}sf!,C'&0!$l%1!}I$!$e9$SFy!xL/y!xL$f!$k}-2B!$k}G!t8%3!x~$QFw!$k}@pB214vp!$ko=u!$ko%5H!$ko+q!#HP-f0!#>~2i!#>~1e!#>~2O!$lE5f5QFt!$cQ,=f{fM!$cQ0!s2$ii504FRb'pB2150!s:$h!s+,!$^s%hi513FRbpB0151!$_$6!$_N&2151!t,-!$dK3!sd,!$an6!$dD+!s21!$dB'x!sdK!$dz~!$dziG!$dz~!$dz<i523jg!s3$52!$eO~!$eOR!sL${!s+$|!,~`$4}!s4$~!4nD=533MID!z6$3i543LOS!s3$4i552CC!s2$5i564EUSP!s4$!{x$4~i573SPW!s9$7i584SP0R!s4$8i592Hk!v?$9i5:2Hc!s2$:!uC$ki5;1T!s7$;g037<!8M?A!&1d5>f=!5d&$!$g,%!6E^/f4p,!$g,U!3Aw%!#u;+!:6U+O!8M=H!'~T~!'~T~!'~TAfLfM!'t#gAO!'~N~!'~NR!s-%4fO3!4wP$n!s+$o!s+$!8FZ$!&Qc$!:0]$!8Nu$t!s+$u!s+$v!s+$w!s+$xi5<2a!~p%<!s8$y!s+$!8E6${o").
Qed.

End Head.

(** The tail: from the body's end (B: GPC_E), the release's first half, the frame's release in the runtime
    ([af_frame_release]: its flag byte), the second half, to gzputc's return, at the runtime with the frame popped
    ([ggc_tail] with gzputc's registers: the result in a1, the fake frame in s4, its shadow in s5). *)
Section Tail.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ2 : rts RT) (PMc : Model -> Prop).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 : word).
Variables (usp lo f : Z) (fr : list (Z * nat)).
Hypothesis MST : mat_stable PMc.
Hypothesis FRS2 : rt_frames RT Σ2 = (f, 0%nat) :: fr.
Hypothesis LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis F0 : 0 < f.
Hypothesis F64 : f mod 64 = 0.
Hypothesis FLO : f + 64 <= lo.
Hypothesis FPL : f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f.

(* 1.4 (the re-walked wep1 / wep2): the result v is in a0 (1.3.1: a1, with f in a0); f sits in s2 and s5,
   its shadow in s6 (1.3.1: s4, s5); a1 leaves as the flag pointer fl (1.3.1: v). *)
Lemma gpc_tail : forall (v ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m4 : mem) (jh js : list byte),
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  rw_cells bsegs m4 f [CB 8 jh] -> rw_cells bsegs m4 (f ≫ 3 + 2147450880) [CB 8 js] ->
  rw_cells bsegs m4 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7) ->
  cps bsegs (ASTA RT Σ2 PMc (eq (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f)
                                         (wz (f ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                    F (wz GPC_E) fc None m4 (seg_rom bsegs))))
    (fun cf => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 PMc (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6
                                   cs7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (ret_pc cra) fc None m6 (seg_rom bsegs))) cf
       /\ rt_frames RT Σ3 = fr /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7)).
Proof.
  intros until js. intros ART4 MI4 HD4 SH4 SAV4. intros T c Hc Hk.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (af_sp0_range RT AF Σ2 m4 ART4) as SP0R. pose proof (af_sp0_win RT AF Σ2 m4 ART4) as SPW.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
  assert (INF : In (f, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
  eapply (cps_realizes bsegs _ _ T c). 2: exact Hc.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzputc_wep1 f v ra sp gp tp t0 t1 t2 (wz usp) s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
             jh js F0 F64 ltac:(ul) FPL HD4 SH4 MI4). }
  (* the walk's end *)
  cbv beta. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & HD5 & SH5) & Hc5'). clear Hc5.
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m4 m5 _ lo ART4 LOW2 MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
    change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
  destruct (af_frame_release RT AF Σ2 m5 f 0 fr ART5 FRS2) as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 0) with 64 in RF. replace (f + 64 - 8) with (f + 56) in RF by lia.
  assert (SAV5 : rw_cells bsegs m5 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7)).
  { eapply (rw_cells_transport bsegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. unfold gpc_saved.
    cbn [cells_size csize Nat.add disjoint_from]. ul. }
  eapply (cps_realizes bsegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzputc_wep2 f fl usp v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 ra sp gp tp t0 t1 t2 s1 (wz (-11)) a2 a3 a4 a5 a6 a7
             s3 s4 (wz f) (wz (f ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 (Z_to_bv 8 1)
             F0 ltac:(ul) FL0 ltac:(ul) ltac:(ul) RF FL1 SAV5 MI5). }
  (* the return *)
  cbv beta. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m6 MU6 WM6 FL6) as (ART6 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  apply Hk. exists Σ3, m6, fl.
  split; [exact (ASTA_switch RT Σ2 Σ3 PMc _ _ Hc6' AL3 ARTM3)|].
  split; [exact FRS3|]. split; [exact LV3|]. split; [exact SP3|]. split; [exact VS3|]. split; [exact CR3|].
  split; [exact ART6|]. split; [exact MI6|]. split; [exact (wmono_trans bsegs _ _ _ WM5 WM6)|].
  split.
  { intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & _).
    rewrite (MU6 a ltac:(cbn [outside]; split; [exact O3| exact I])).
    apply MU5. cbn [outside]. split; [exact O1|]. split; [exact O2| exact I]. }
  split; [exact FLN|]. split; [exact FL0|]. split; [exact FLH| exact SAV6].
Qed.

Lemma gpc_tailw : forall (v ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m4 : mem) (jh js : list byte),
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  rw_cells bsegs m4 f [CB 8 jh] -> rw_cells bsegs m4 (f ≫ 3 + 2147450880) [CB 8 js] ->
  rw_cells bsegs m4 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7) ->
  cps bsegs (ASTA RT Σ2 PMc (eq (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f)
                                         (wz (f ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                    F (wz GPC_EW) fc None m4 (seg_rom bsegs))))
    (fun cf => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 PMc (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6
                                   cs7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (ret_pc cra) fc None m6 (seg_rom bsegs))) cf
       /\ rt_frames RT Σ3 = fr /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7)).
Proof.
  intros until js. intros ART4 MI4 HD4 SH4 SAV4. intros T c Hc Hk.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (af_sp0_range RT AF Σ2 m4 ART4) as SP0R. pose proof (af_sp0_win RT AF Σ2 m4 ART4) as SPW.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
  assert (INF : In (f, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
  eapply (cps_realizes bsegs _ _ T c). 2: exact Hc.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzputc_wep1w f v ra sp gp tp t0 t1 t2 (wz usp) s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
             jh js F0 F64 ltac:(ul) FPL HD4 SH4 MI4). }
  (* the walk's end *)
  cbv beta. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & HD5 & SH5) & Hc5'). clear Hc5.
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m4 m5 _ lo ART4 LOW2 MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
    change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
  destruct (af_frame_release RT AF Σ2 m5 f 0 fr ART5 FRS2) as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 0) with 64 in RF. replace (f + 64 - 8) with (f + 56) in RF by lia.
  assert (SAV5 : rw_cells bsegs m5 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7)).
  { eapply (rw_cells_transport bsegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. unfold gpc_saved.
    cbn [cells_size csize Nat.add disjoint_from]. ul. }
  eapply (cps_realizes bsegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzputc_wep2 f fl usp v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 ra sp gp tp t0 t1 t2 s1 (wz (-11)) a2 a3 a4 a5 a6 a7
             s3 s4 (wz f) (wz (f ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 (Z_to_bv 8 1)
             F0 ltac:(ul) FL0 ltac:(ul) ltac:(ul) RF FL1 SAV5 MI5). }
  (* the return *)
  cbv beta. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m6 MU6 WM6 FL6) as (ART6 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  apply Hk. exists Σ3, m6, fl.
  split; [exact (ASTA_switch RT Σ2 Σ3 PMc _ _ Hc6' AL3 ARTM3)|].
  split; [exact FRS3|]. split; [exact LV3|]. split; [exact SP3|]. split; [exact VS3|]. split; [exact CR3|].
  split; [exact ART6|]. split; [exact MI6|]. split; [exact (wmono_trans bsegs _ _ _ WM5 WM6)|].
  split.
  { intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & _).
    rewrite (MU6 a ltac:(cbn [outside]; split; [exact O3| exact I])).
    apply MU5. cbn [outside]. split; [exact O1|]. split; [exact O2| exact I]. }
  split; [exact FLN|]. split; [exact FL0|]. split; [exact FLH| exact SAV6].
Qed.

End Tail.

(** The contract: gzputc's walk between head and tail, by its model path. *)
(** 1.4: errno's cell (musl's TLS word at TP_A - 164) is the client's static memory, so the release's flag
    byte (never the client's) misses it. *)
Lemma gpc_errno_static : forall x, TP_A - 164 <= x < TP_A - 160 -> client_static x.
Proof.
  intros x Hx. unfold TP_A in Hx. split.
  - exists 0x6043d0, 0x6265f8. split; [cbn [CLIENT_STATIC In]; right; right; right; left; reflexivity| lia].
  - intros (lo' & hi' & Hin & Hr). unfold RT_STATIC in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]). exact Hin.
Qed.

(** 1.4: the head's pad0 bytes at offset 8 are again's (GzBW/PGzflushB's [pad0_len_le] / [pad0_again], word
    for word). *)
Lemma gpc_pad0_len_le : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte),
  (length (pad0_14 g pad0) <= 16)%nat.
Proof.
  intros ptr DS IS g pad0. unfold pad0_14. rewrite !length_app, length_le4, length_firstn.
  destruct (g_mode g =? GZ_READ); [rewrite length_le4| rewrite length_firstn]; rewrite length_firstn; lia.
Qed.

Lemma gpc_pad0_again : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte),
  length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat ->
  firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (Z_to_bv 64 (g_again g)).
Proof.
  intros ptr DS IS g pad0 H0.
  assert (H : length (pad0_14 g pad0) = 16%nat).
  { pose proof (gpc_pad0_len_le g pad0). rewrite length_firstn, length_skipn in H0. lia. }
  clear H0. unfold pad0_14 in *.
  set (A1 := firstn 4 pad0) in *.
  set (M := if g_mode g =? GZ_READ then le4 (Z_to_bv 64 (g_junk g)) else firstn 4 (skipn 4 pad0)) in *.
  set (R := firstn 4 (skipn 12 pad0)) in *.
  assert (LA : (length A1 <= 4)%nat) by (unfold A1; rewrite length_firstn; lia).
  assert (LM : (length M <= 4)%nat).
  { unfold M. destruct (g_mode g =? GZ_READ); [rewrite length_le4; lia| rewrite length_firstn; lia]. }
  assert (LR : (length R <= 4)%nat) by (unfold R; rewrite length_firstn; lia).
  rewrite !length_app, length_le4 in H.
  assert (LA' : length A1 = 4%nat) by lia.
  assert (LM' : length M = 4%nat) by lia.
  try rewrite <- !app_assoc. rewrite skipn_app, skipn_all2 by lia. rewrite LA'. cbn [app].
  change (8 - 4)%nat with 4%nat. rewrite skipn_app, skipn_all2 by lia. rewrite LM'. cbn [app].
  change (4 - 4)%nat with 0%nat. rewrite skipn_O.
  rewrite firstn_app, firstn_all2 by (rewrite length_le4; lia). rewrite length_le4.
  change (4 - 4)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis SM0 : stack_malloc_contract RT 0.

Local Notation owned := (GzContracts.owned dblocks iblocks).

(** The finish: from the body's end, the tail, then the contract's post, at a credit [cr] with the refund [rf] ([ggc_finish] with gzputc's frame). The env comes back by [law_A_keep] from the entry ([Σ], [m]) and the current
    point ([Σ2], [m4]): the fake frame is fresh at [Σ], the flag byte is outside the client's memory at [Σ2]. *)
Lemma gpc_finish : forall (cr : Z) (rf : option G * Z -> Z) (lv : nat) (R : option G * Z -> St -> mem -> word -> Prop)
    (f0 : option G) (r : option G * Z) (s s' : St) (c : Cl) (Σ Σ2 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (m m4 : mem) (fA lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' sp' t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s7' t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
    (v : word) (jh js : list byte) (cf4 : config),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f0) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 112 + RT_STACK <= bv_unsigned sp ->
  rt_frames RT Σ2 = (fA, 0%nat) :: rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr + rf r <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned f0) (owned (fst r)) ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  env_A addr env cl_live cl_frames RT Σ2 c s' m4 (owned (fst r)) sp tp lo -> frame c s s' m m4 sp ERRNO_IV ->
  errno_cellA m4 ->
  stk bsegs m4 lo (bv_unsigned sp + -72) ->
  rw_cells bsegs m4 (bv_unsigned sp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  rw_cells bsegs m4 fA [CB 8 jh] -> rw_cells bsegs m4 (fA ≫ 3 + 2147450880) [CB 8 js] ->
  (forall m', keeps bsegs (fp_of addr (owned (fst r))) m4 m' -> wmono bsegs m4 m' -> errno_cellA m' -> R r s' m' v) ->
  frm0 fc' ->
  (* 1.4: the body ends with v in a0, fA in s2 and s5, its shadow in s6 (gpc_tail's 1.4 entry) *)
  ASTA RT Σ2 (pin PMc mo0) (eq (MS (mkR ra' sp' gp tp t0 t1 t2 (wz (bv_unsigned sp)) s1' v a1 a2 a3 a4 a5 a6 a7 (wz fA) s3' s4'
                                         (wz fA) (wz (fA ≫ 3 + 2147450880)) s7' s8 s9 s10 s11 t3 t4 t5 t6)
                                    F' (wz GPC_E) fc' None m4 (seg_rom bsegs))) cf4 ->
  implMA bsegs node nstep obsF (mret r) s'
    (fun r s'' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
                  (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5
                                s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV [] (fun r => owned (fst r)) R r s'' ms'
                              /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr + rf r <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)))
    cf4.
Proof.
  intros until cf4. intros FDO MST Henv0 HA0 Hcall LOU FRS2 SP2 VS2 CR2 LV2 LK2 F0 F64 FLO FPL FRESH HA4 MI4 Henv4 Hfr4
    Hec4 STK4 SAV4 HD4 SH4 HR Hfc HC4.
  pose proof Hcall as (ST0 & LOW & _ & USPH & _).
  pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 (pin PMc mo0) (eq (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 v (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F' (ret_pc ra) fc' None m6 (seg_rom bsegs))) c'
       /\ rt_frames RT Σ3 = rt_frames RT Σ /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(fA, fA + 8); (fA ≫ 3 + 2147450880, fA ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7)).
  - eapply cps_conseq.
    + exact (gpc_tail RT AF Σ2 (pin PMc mo0) ra s0 s1 s2 s3 s4 s5 s6 s7 usp lo fA (rt_frames RT Σ)
               (pin_mat_stable PMc mo0 MST) FRS2 LOW2 LOU ltac:(ul) F0 F64 FLO' FPL
               v ra' sp' gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s7' s8 s9 s10 s11 t3 t4 t5 t6 F' fc' m4 jh js
               HA4 MI4 HD4 SH4 SAV4).
    + intros c0 <-. exact HC4.
    + intros c' H. exact H.
  - intros c' (Σ3 & m6 & fl & HC6 & FRS3 & LV3 & SP3 & VS3 & CR3 & HA6 & MI6 & WM6 & MU6 & FLN & FL0 & FLH & SAV6).
    destruct (asta_unpin RT Σ2 PMc mo0 _ cf4 HC4) as [_ Ho4].
    destruct (asta_unpin RT Σ3 PMc mo0 _ c' HC6) as [HC6' Ho6].
    split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho4) Ho6)|].
    (* the writes of the tail: outside the owned blocks and outside the client's memory at both states *)
    pose proof Henv4 as (_ & _ & OWN & CLL2 & _ & BD4).
    pose proof Henv0 as (_ & _ & _ & _ & CLF0 & _).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
    pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof (af_fshadow_apart RT AF Σ2 m4 fA 0 HA4 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
    rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
    assert (Hsh : 0 <= fA ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    unfold shad, SHB in FSA, FRESH. rewrite <- E3 in FSA, FRESH.
    assert (KEEP : keeps bsegs (fp_of addr (owned (fst r))) m4 m6).
    { intros x Hx. split; [| intros Hw; exact (WM6 _ Hw)].
      destruct (outside_dec (fp_of addr (owned (fst r))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
        [exfalso; exact (Hx O)|].
      unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2.
      rewrite Forall_forall in OWN. pose proof (OWN pn Hpn) as Hl.
      pose proof (FRA _ _ Hl) as D1. pose proof (FSA _ _ Hl) as D2.
      assert (D3 : ~ (addr (fst pn) <= fl < addr (fst pn) + snd pn)).
      { intros Hf. apply FLN. right; right; left. exists (addr (fst pn)), (snd pn). split; [exact Hl| exact Hf]. }
      apply MU6. cbn [outside]. subst lo' hi'. repeat split; lia. }
    assert (STK6 : stk bsegs m6 lo usp).
    { apply (stk_merge bsegs m6 lo (usp + -72) usp); [| | ul].
      - eapply stk_transport_disjoint; [exact STK4| exact MU6| exact WM6|]. cbn [disjoint_from]. ul.
      - pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
        replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                    aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned sp) (bv_unsigned a) ->
                    outside (fp_of addr (owned (fst r))) (bv_unsigned a) -> m6 a = m4 a).
    { intros a Hc0 Hc2 _. apply MU6. cbn [outside]. destruct (FRESH _ Hc0) as [N1 N2].
      assert (N3 : bv_unsigned a <> fl).
      { intros Efl. rewrite Efl in Hc2. apply FLN. destruct Hc2 as [H|[H|[H|[H|H]]]].
        - exfalso. fold usp in H. ul.
        - right; left; exact H.
        - right; right; left; exact H.
        - right; right; right; left; exact H.
        - right; right; right; right; exact H. }
      repeat split; lia. }
    destruct (HlawA Σ Σ2 c s m (owned f0) sp tp lo s' m4 m6 (owned (fst r)) sp Henv0 HA0 (Z.le_refl _) Henv4 HA4 AGR WM6
                MI6 STK6) as [Henv6 Hfr6].
    exists Σ3. split.
    + apply (asta_mono RT Σ3 (fun _ => True) _ _ c' (asta_true RT Σ3 PMc _ c' HC6')). intros ms <-. split.
      * unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
        split; [split; [exact Henv6| split; [exact (proj1 (proj2 Henv4))|
                  split; [rewrite LV3; exact OWN| split; [rewrite LV3; exact CLL2| split; [rewrite FRS3; exact CLF0| rewrite LV3; exact BD4]]]]]|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr4 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr6 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        (* 1.4: errno's cell, past the release's writes (the fake frame, its shadow, the flag byte) *)
        assert (Hec6 : errno_cellA m6).
        { refine (errno_munch m4 m6 _ Hec4 MU6 WM6 _). cbn [disjoint_from].
          pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & FR3 & _). change (fs_size 0) with 64 in FR3.
          assert (FLE : fl + 1 <= TP_A - 164 \/ TP_A - 160 <= fl).
          { destruct (Z_lt_le_dec fl (TP_A - 164)) as [L|L]; [left; lia|].
            destruct (Z_lt_le_dec fl (TP_A - 160)) as [L2|L2]; [|right; lia].
            exfalso. apply FLN. right; left. exact (gpc_errno_static fl (conj L L2)). }
          unfold TP_A, SEGTOP_A in *. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
        exact (HR m6 KEEP WM6 Hec6).
      * cbn [ms_mem]. split; [exact HA6|]. split; [exact MI6| exact STK6].
    + split; [exact FRS3|]. split; [rewrite CR3; exact CR2|]. split; [rewrite SP3; exact SP2|
      split; [rewrite VS3; exact VS2| split; [rewrite LV3; exact LV2| rewrite LV3; exact LK2]]].
Qed.

Lemma gpc_finishw : forall (cr : Z) (rf : option G * Z -> Z) (lv : nat) (R : option G * Z -> St -> mem -> word -> Prop)
    (f0 : option G) (r : option G * Z) (s s' : St) (c : Cl) (Σ Σ2 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (m m4 : mem) (fA lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' sp' t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s7' t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
    (v : word) (jh js : list byte) (cf4 : config),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f0) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 112 + RT_STACK <= bv_unsigned sp ->
  rt_frames RT Σ2 = (fA, 0%nat) :: rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr + rf r <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned f0) (owned (fst r)) ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  env_A addr env cl_live cl_frames RT Σ2 c s' m4 (owned (fst r)) sp tp lo -> frame c s s' m m4 sp ERRNO_IV ->
  errno_cellA m4 ->
  stk bsegs m4 lo (bv_unsigned sp + -72) ->
  rw_cells bsegs m4 (bv_unsigned sp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  rw_cells bsegs m4 fA [CB 8 jh] -> rw_cells bsegs m4 (fA ≫ 3 + 2147450880) [CB 8 js] ->
  (forall m', keeps bsegs (fp_of addr (owned (fst r))) m4 m' -> wmono bsegs m4 m' -> errno_cellA m' -> R r s' m' v) ->
  frm0 fc' ->
  (* 1.4: the body ends with v in a0, fA in s2 and s5, its shadow in s6 (gpc_tail's 1.4 entry) *)
  ASTA RT Σ2 (pin PMc mo0) (eq (MS (mkR ra' sp' gp tp t0 t1 t2 (wz (bv_unsigned sp)) s1' v a1 a2 a3 a4 a5 a6 a7 (wz fA) s3' s4'
                                         (wz fA) (wz (fA ≫ 3 + 2147450880)) s7' s8 s9 s10 s11 t3 t4 t5 t6)
                                    F' (wz GPC_EW) fc' None m4 (seg_rom bsegs))) cf4 ->
  implMA bsegs node nstep obsF (mret r) s'
    (fun r s'' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
                  (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5
                                s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV [] (fun r => owned (fst r)) R r s'' ms'
                              /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr + rf r <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)))
    cf4.
Proof.
  intros until cf4. intros FDO MST Henv0 HA0 Hcall LOU FRS2 SP2 VS2 CR2 LV2 LK2 F0 F64 FLO FPL FRESH HA4 MI4 Henv4 Hfr4
    Hec4 STK4 SAV4 HD4 SH4 HR Hfc HC4.
  pose proof Hcall as (ST0 & LOW & _ & USPH & _).
  pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 (pin PMc mo0) (eq (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 v (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F' (ret_pc ra) fc' None m6 (seg_rom bsegs))) c'
       /\ rt_frames RT Σ3 = rt_frames RT Σ /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(fA, fA + 8); (fA ≫ 3 + 2147450880, fA ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7)).
  - eapply cps_conseq.
    + exact (gpc_tailw RT AF Σ2 (pin PMc mo0) ra s0 s1 s2 s3 s4 s5 s6 s7 usp lo fA (rt_frames RT Σ)
               (pin_mat_stable PMc mo0 MST) FRS2 LOW2 LOU ltac:(ul) F0 F64 FLO' FPL
               v ra' sp' gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s7' s8 s9 s10 s11 t3 t4 t5 t6 F' fc' m4 jh js
               HA4 MI4 HD4 SH4 SAV4).
    + intros c0 <-. exact HC4.
    + intros c' H. exact H.
  - intros c' (Σ3 & m6 & fl & HC6 & FRS3 & LV3 & SP3 & VS3 & CR3 & HA6 & MI6 & WM6 & MU6 & FLN & FL0 & FLH & SAV6).
    destruct (asta_unpin RT Σ2 PMc mo0 _ cf4 HC4) as [_ Ho4].
    destruct (asta_unpin RT Σ3 PMc mo0 _ c' HC6) as [HC6' Ho6].
    split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho4) Ho6)|].
    (* the writes of the tail: outside the owned blocks and outside the client's memory at both states *)
    pose proof Henv4 as (_ & _ & OWN & CLL2 & _ & BD4).
    pose proof Henv0 as (_ & _ & _ & _ & CLF0 & _).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
    pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof (af_fshadow_apart RT AF Σ2 m4 fA 0 HA4 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
    rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
    assert (Hsh : 0 <= fA ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    unfold shad, SHB in FSA, FRESH. rewrite <- E3 in FSA, FRESH.
    assert (KEEP : keeps bsegs (fp_of addr (owned (fst r))) m4 m6).
    { intros x Hx. split; [| intros Hw; exact (WM6 _ Hw)].
      destruct (outside_dec (fp_of addr (owned (fst r))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
        [exfalso; exact (Hx O)|].
      unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2.
      rewrite Forall_forall in OWN. pose proof (OWN pn Hpn) as Hl.
      pose proof (FRA _ _ Hl) as D1. pose proof (FSA _ _ Hl) as D2.
      assert (D3 : ~ (addr (fst pn) <= fl < addr (fst pn) + snd pn)).
      { intros Hf. apply FLN. right; right; left. exists (addr (fst pn)), (snd pn). split; [exact Hl| exact Hf]. }
      apply MU6. cbn [outside]. subst lo' hi'. repeat split; lia. }
    assert (STK6 : stk bsegs m6 lo usp).
    { apply (stk_merge bsegs m6 lo (usp + -72) usp); [| | ul].
      - eapply stk_transport_disjoint; [exact STK4| exact MU6| exact WM6|]. cbn [disjoint_from]. ul.
      - pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
        replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                    aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned sp) (bv_unsigned a) ->
                    outside (fp_of addr (owned (fst r))) (bv_unsigned a) -> m6 a = m4 a).
    { intros a Hc0 Hc2 _. apply MU6. cbn [outside]. destruct (FRESH _ Hc0) as [N1 N2].
      assert (N3 : bv_unsigned a <> fl).
      { intros Efl. rewrite Efl in Hc2. apply FLN. destruct Hc2 as [H|[H|[H|[H|H]]]].
        - exfalso. fold usp in H. ul.
        - right; left; exact H.
        - right; right; left; exact H.
        - right; right; right; left; exact H.
        - right; right; right; right; exact H. }
      repeat split; lia. }
    destruct (HlawA Σ Σ2 c s m (owned f0) sp tp lo s' m4 m6 (owned (fst r)) sp Henv0 HA0 (Z.le_refl _) Henv4 HA4 AGR WM6
                MI6 STK6) as [Henv6 Hfr6].
    exists Σ3. split.
    + apply (asta_mono RT Σ3 (fun _ => True) _ _ c' (asta_true RT Σ3 PMc _ c' HC6')). intros ms <-. split.
      * unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
        split; [split; [exact Henv6| split; [exact (proj1 (proj2 Henv4))|
                  split; [rewrite LV3; exact OWN| split; [rewrite LV3; exact CLL2| split; [rewrite FRS3; exact CLF0| rewrite LV3; exact BD4]]]]]|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr4 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr6 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        (* 1.4: errno's cell, past the release's writes (the fake frame, its shadow, the flag byte) *)
        assert (Hec6 : errno_cellA m6).
        { refine (errno_munch m4 m6 _ Hec4 MU6 WM6 _). cbn [disjoint_from].
          pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & FR3 & _). change (fs_size 0) with 64 in FR3.
          assert (FLE : fl + 1 <= TP_A - 164 \/ TP_A - 160 <= fl).
          { destruct (Z_lt_le_dec fl (TP_A - 164)) as [L|L]; [left; lia|].
            destruct (Z_lt_le_dec fl (TP_A - 160)) as [L2|L2]; [|right; lia].
            exfalso. apply FLN. right; left. exact (gpc_errno_static fl (conj L L2)). }
          unfold TP_A, SEGTOP_A in *. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
        exact (HR m6 KEEP WM6 Hec6).
      * cbn [ms_mem]. split; [exact HA6|]. split; [exact MI6| exact STK6].
    + split; [exact FRS3|]. split; [rewrite CR3; exact CR2|]. split; [rewrite SP3; exact SP2|
      split; [rewrite VS3; exact VS2| split; [rewrite LV3; exact LV2| rewrite LV3; exact LK2]]].
Qed.

(** The model, the callees and the instance laws the body uses. *)
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGzputc = GPC_B.
Hypothesis Hpcz : pc_of FGz_zero = GPC_GZZ.
Hypothesis Hpcw : pc_of FGz_write = GPC_GZW.
Hypothesis Hstk : 112 + RT_STACK <= stack_of FGzputc /\ 112 + stack_of FGz_zero <= stack_of FGzputc
                  /\ 112 + stack_of FGz_write <= stack_of FGzputc.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hres : (fk_of FGz_zero + 1 <= fk_of FGzputc)%nat /\ (fk_of FGz_write + 1 <= fk_of FGzputc)%nat
                  /\ (lv_of FGz_error + lv_of FGz_zero + lv_of FGz_write <= lv_of FGzputc)%nat /\ 0 <= cr_of FGz_init.
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
(** cl_push laws 1-5 and 8 (GzAH/HarnessDefsP's [cl_push_laws], word for word): gzputc hands its callees
    the client with its own fake frame pushed, so that their frame law keeps the frame (its local byte's shadow). *)
Variable cl_push : Cl -> Z * nat -> Cl.
Hypothesis Hpush_live : forall c fk, cl_live (cl_push c fk) = cl_live c.
Hypothesis Hpush_frames : forall c fk, cl_frames (cl_push c fk) = fk :: cl_frames c.
Hypothesis Hpush_env : forall c fk s m O sp tp lo, env c s m O sp tp lo -> fst fk + fs_size (snd fk) <= lo ->
  Forall (fun iv => snd iv <= fst fk \/ fst fk + fs_size (snd fk) <= fst iv) (fp_of addr O) ->
  SEGTOP_A <= fst fk ->
  env (cl_push c fk) s m O sp tp lo.
Hypothesis Hpop_env : forall c fk s m O sp tp lo, env (cl_push c fk) s m O sp tp lo -> env c s m O sp tp lo.
Hypothesis Hpop_frame : forall c fk s s' m m' sp X, frame (cl_push c fk) s s' m m' sp X -> frame c s s' m m' sp X.
Hypothesis Hkeptf : forall c s s' m m' sp X f k (x : word), frame c s s' m m' sp X -> In (f, k) (cl_frames c) ->
  (f <= bv_unsigned x < f + fs_size k - 8 \/ 0 <= f /\ shad f <= bv_unsigned x < shad (f + fs_size k)) ->
  outside X (bv_unsigned x) -> m' x = m x.
Hypothesis Hzero : gz_zero_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                     frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis Hwrite : gz_write_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                      frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
(** 1.4: gzputc first calls gz_error(state, Z_OK, NULL) on a writing handle (GzBW/PGzputsB's hypotheses:
    gz_error's address, its stack, frames and credit; its contract; the bound on its other blocks; errno's cell). *)
Hypothesis Hpc_e : pc_of FGz_error = 0x88d4c.
Hypothesis Hstk_e : 112 + stack_of FGz_error <= stack_of FGzputc.
Hypothesis Hfk_e : (fk_of FGz_error + 1 <= fk_of FGzputc)%nat.
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis Hdblen : forall d, (length (dblocks d) <= 6)%nat.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 6)%nat.
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.
(** The owned blocks are 8-aligned (ASan's allocator gives 16; PGzgetcOkB's [Halign]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).

Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rapi := (res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation CBA := (cr_bytesa C KC phi PHI0 (cr_of FGz_init)).

(** gzputc's world inside its body, at runtime state [Σc], state [st], memory [mm] and handle [g1], from the entry's
    [Σ], [s], [m] and handle [g0]: the env at the entry's sp, the client framed since the entry, the handle, the
    runtime with the fake frame [fA] pushed, the credit left for the rest at least [CBA g1 1] (the slow path's
    gz_write) and gz_zero's live chunks at most, the frame from [sp1], the saved registers, and the local byte's
    shadow (1: one byte addressable). *)
Definition GPI (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (usp lo sp1 fA : Z) (tp : word) (g0 g1 : G)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : Prop :=
  env_A addr env cl_live cl_frames RT Σc c st mm (owned (Some g1)) (wz usp) tp lo
  /\ frame c s st m mm (wz usp) ERRNO_IV
  /\ gzh st mm (addr (g_self g1)) (Some g1) /\ addr (g_self g1) = addr (g_self g0)
  /\ ART RT Σc mm /\ mem_inv bsegs mm
  /\ rt_frames RT Σc = (fA, 0%nat) :: rt_frames RT Σ /\ rt_sp0 RT Σc = rt_sp0 RT Σ /\ rt_vsh RT Σc = rt_vsh RT Σ
  /\ rt_credit RT Σ - CP + CBA g1 1 <= rt_credit RT Σc
  /\ (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGz_error + lv_of FGz_zero)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σc) (owned (Some g0)) (owned (Some g1))
  /\ stk bsegs mm lo sp1
  /\ (exists j0 jg, rw_cells bsegs mm sp1 [CB 16 j0; C8 (wz fA)]
                   /\ rw_cells bsegs mm (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg])
  /\ rw_cells bsegs mm (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7)
  /\ bytes_at bsegs mm (fA ≫ 3 + 2147450880 + 4) [Z_to_bv 8 1]
  /\ w_okA g0 g1 /\ wr_ok st (g_fd g1) /\ sz_ok (Some g1) /\ errno_cellA mm.

(** The contract's post, at gzputc's credit [CP] with the refund. *)
Definition gpc_Q (CP : Z) (Σ : rts RT) (c : Cl) (s : St) (m : mem) (lo : Z) (f0 : option G) (file : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : option G * Z -> St -> config -> Prop :=
  fun r s'' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
               (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5
                             s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV [] (fun r => owned (fst r)) (fun r0 q0 n0 w0 => rapi f0 1 file r0 q0 n0 w0 /\ sz_keep f0 (fst r0) /\ errno_cellA n0) r s'' ms'
                           /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - CP + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzputc)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)).

Lemma gpc_land_range : forall cv, 0 <= Z.land cv 255 < 256.
Proof.
  intros cv. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

Lemma gpc_byte : forall cv, Z_to_bv 8 cv = Z_to_bv 8 (Z.land cv 255).
Proof.
  intros cv. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

(** The slow path, from B's GPC_SLOW (nothing allocated, or no room in [in]): the byte stored into the fake frame's byte
    32, gz_write(state, buf, 1) with the client [cl_push c (fA, 0)] (its frame law keeps the byte's shadow), its
    return, the release and gzputc's return; the result c & 255 if gz_write wrote the byte, else -1. *)
Lemma gpc_slow : forall (CP cv : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (usp lo sp1 fA : Z)
    (g0 g1 : G) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc -> in_int cv -> 0 <= usp -> usp + 16 <= USTACK_TOP ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) (wz usp) tp lo -> ART RT Σ m ->
  call_ok RT Σ m (wz usp) lo -> lo + 112 + RT_STACK <= usp -> lo <= usp - stack_of FGzputc ->
  usp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzputc <= FRAMES_MAX)%nat -> CP <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzputc) <= LIVE_MAX -> gz_room (Some g0) 1 ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  (sp1 = usp - 96 \/ sp1 = usp - 112) -> sp1 mod 32 = 0 ->
  GPI CP Σ Σc c s st m mm usp lo sp1 fA tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (* 1.4: s2 = fA, s3 = cv, s4 = the state, s5 = fA, s6 = shad fA, s7 = SHB (PGzputcB's body file) *)
    (eq (MS (mkR ra' (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz fA) (wz cv)
                 (wz (addr (g_self g0))) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz GPC_SLOW) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gz_write gops gfuel g1 [Z.land cv 255] 1)
       (fun x => let '(g2, put) := x in gret gops (Some g2, if put =? 1 then Z.land cv 255 else -1))) st
    (gpc_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP cv Σ Σc c s st m mm usp lo sp1 fA g0 g1 PMc mo0 cf ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfd Hms Hcv USP0 USPT Henv HART Hcall LOU Hlo Hceil Hfk Hcr
    Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 HW Hfc HA.
  destruct HW as ((Henv1 & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & Eself1 & ART1 & MI1 & FRS1 & SP1 & VS1
                  & CR1 & LV1 & LK1 & STK1 & (j0 & jg & SL1 & GAP1) & SAV1 & SHB1 & Hwok1 & Hwr1 & Hszo1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  rewrite EUSP in LRT, USPH, USP16, ST0.
  assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
  assert (LOW1 : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (INF : In (fA, 0%nat) (rt_frames RT Σc)) by (rewrite FRS1; left; reflexivity).
  pose proof (af_frames_range RT AF Σc mm fA 0 ART1 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
  pose proof (af_frames_wr RT AF Σc mm fA 0 ART1 INF) as (WF & WS). change (fs_size 0) with 64 in WF.
  change (64 - 8) with 56 in WF.
  destruct (Hwok1) as (Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  destruct (Hwa1 (eq_trans Emd1 Hmw0)) as (Hfresh1 & Hroom1 & Hsi1 & Hmsg1 & Hout1 & Hflat1 & Hsw1).
  pose proof Hgzf1 as Hgzf1'. destruct Hgzf1' as [[Hfile1 _] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  set (A := addr (g_self g0)) in *.
  (* the local byte: writable (the fake frame's), stored by the walk *)
  destruct (wr_at_rw_CB mm (fA + 32) 1 (wr_at_sub mm fA 56 (fA + 32) 1 WF ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia))
    as (jb & HB1).
  change (Z.to_nat 1) with 1%nat in HB1.
  assert (Ljb : length jb = 1%nat) by (destruct HB1 as [[Hwf _] _]; cbn in Hwf; intuition lia).
  destruct jb as [|b [|b' jb]]; [cbn in Ljb; lia| | cbn in Ljb; lia].
  pose proof (pg_cb1A mm (fA + 32) b HB1) as HB1'.
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
            (fun ms => exists m5 : mem,
               ms = entry_st (wz GPC_RAW) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz (fA + 32)) (wz 1) a3 a4 a5
                      a6 a7 (wz fA) (wz cv) (wz A) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6 F fc
                      GPC_GZW m5
               /\ rw_cells bsegs m5 (fA + 32) [C1 (Z_to_bv 8 cv)]
               /\ munch [(fA + 32, fA + 33)] mm m5 /\ wmono bsegs mm m5 /\ mem_inv bsegs m5) cf Hms HA).
  { intros ms <-. exact (gzputc_wslow A fA cv b ra' (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                           (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6 F fc mm F0 ltac:(ul) HB1'
                           MI1). }
  intros ms5 c5 (m5 & -> & HB5 & MU5 & WM5 & MI5) HA5.
  (* 1.4: errno's cell, past the store (the fake frame lies apart from the image's TLS) *)
  pose proof (af_frames_range RT AF Σc mm fA 0 ART1 INF) as (_ & _ & FR3 & _). change (fs_size 0) with 64 in FR3.
  assert (Hec5 : errno_cellA m5).
  { refine (errno_munch mm m5 _ Hec1 MU5 WM5 _). cbn [disjoint_from]. unfold TP_A, SEGTOP_A in *. split; [lia| exact I]. }
  (* the store was in the fake frame: the runtime, gzputc's frame and the handle stay *)
  assert (ART5 : ART RT Σc m5).
  { apply (ART_of_munch RT AF Σc mm m5 _ lo ART1 LOW1 MU5 WM5).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists fA, 0%nat.
    split; [exact INF| change (fs_size 0) with 64; lia]. }
  assert (AW : forall a0 cs, rw_cells bsegs mm a0 cs -> lo <= a0 -> rw_cells bsegs m5 a0 cs).
  { intros a0' cs Hc Ha. eapply (rw_cells_transport bsegs _ mm m5); [exact Hc| exact MU5| exact WM5|].
    cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (AW _ _ SL1 ltac:(destruct HSP; subst sp1; ul)) as SL5.
  pose proof (AW _ _ GAP1 ltac:(destruct HSP; subst sp1; ul)) as GAP5.
  pose proof (AW _ _ SAV1 ltac:(destruct HSP; subst sp1; ul)) as SAV5.
  assert (STK5 : stk bsegs m5 lo sp1)
    by (eapply stk_transport_disjoint; [exact STK1| exact MU5| exact WM5| cbn [disjoint_from]; lia]).
  assert (SHB5 : bytes_at bsegs m5 (fA ≫ 3 + 2147450880 + 4) [Z_to_bv 8 1]).
  { eapply (bytes_at_transport bsegs _ mm m5); [exact SHB1| exact MU5|]. cbn [length Z.of_nat disjoint_from].
    split; [| exact I]. rewrite E3. ul. }
  assert (KEEP5 : keeps bsegs (fp_of addr (owned (Some g1))) mm m5).
  { intros x Hx. split; [| intros Hw; exact (WM5 _ Hw)].
    destruct (outside_dec (fp_of addr (owned (Some g1))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2. subst lo' hi'.
    rewrite Forall_forall in Hlive1. pose proof (FRA _ _ (Hlive1 pn Hpn)) as D1.
    apply MU5. cbn [outside]. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st mm m5 _ g1 Hgzf1 Hsrc1
                KEEP5) as Hgzf5.
  (* the env at sp1, at m5, by law_A_keep from the entry *)
  assert (HenvS1 : env_A addr env cl_live cl_frames RT Σc c st mm (owned (Some g1)) (wz sp1) tp lo).
  { split; [| split; [exact Htp1| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]].
    apply (Lpush c st mm mm (owned (Some g1)) (wz usp) (wz sp1) tp lo Henv1); [rewrite ESP1, EUSP; destruct HSP; subst sp1; ul| | |].
    - apply munch_refl.
    - apply wmono_refl.
    - exact MI1. }
  assert (AGR5 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz sp1)) (bv_unsigned a) ->
                   aclient (rt_live RT Σc) (rt_frames RT Σc) (bv_unsigned (wz sp1)) (bv_unsigned a) ->
                   outside (fp_of addr (owned (Some g1))) (bv_unsigned a) -> m5 a = mm a).
  { intros a Hc0 _ _. apply MU5. cbn [outside]. split; [| exact I].
    rewrite ESP1 in Hc0. destruct Hc0 as [Hs|Hr].
    - destruct HSP; subst sp1; ul.
    - destruct (FRESH (bv_unsigned a) (or_intror Hr)) as [N1 _]. lia. }
  destruct (HlawA Σ Σc c s m (owned (Some g0)) (wz usp) tp lo st mm m5 (owned (Some g1)) (wz sp1) Henv HART
              ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) HenvS1 ART1 AGR5 WM5 MI5
              ltac:(rewrite ESP1; exact STK5)) as [Henv5 Hfr5].
  (* gz_write's client: the fake frame pushed *)
  set (c' := cl_push c (fA, 0%nat)).
  assert (HenvC : env_A addr env cl_live cl_frames RT Σc c' st m5 (owned (Some g1)) (wz sp1) tp lo).
  { split; [| split; [exact Htp1| split; [exact Hlive1| split; [| split]]]].
    - apply (Hpush_env c (fA, 0%nat) st m5 (owned (Some g1)) (wz sp1) tp lo Henv5); [cbn [fst snd]; change (fs_size 0) with 64; lia| |
        cbn [fst]; exact (proj2 (af_frames_align RT AF Σc mm fA 0 ART1 INF))].
      apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as (pn & <- & Hpn).
      cbn [fst snd]. change (fs_size 0) with 64. rewrite Forall_forall in Hlive1. destruct (FRA _ _ (Hlive1 pn Hpn)); lia.
    - unfold c'. rewrite Hpush_live. exact Hcl1.
    - unfold c'. rewrite Hpush_frames. intros x [<-|Hx]; [exact INF| exact (Hcf1 x Hx)].
    - unfold c'. rewrite Hpush_live. exact Hbd1. }
  assert (Hin_c' : In (fA, 0%nat) (cl_frames c')) by (unfold c'; rewrite Hpush_frames; left; reflexivity).
  pose proof (Hwrite g1 A (fA + 32) 1 [Z.land cv 255] ltac:(lia) eq_refl
                ltac:(constructor; [pose proof (gpc_land_range cv); lia| constructor])
                (eq_trans Emd1 Hmw0) ltac:(intros g' E; injection E as <-; pose proof (Hroom g0 eq_refl) as Hr0;
                                         unfold gz_used in Hu1; destruct (g_seek g0 =? 0), (g_seek g1 =? 0); lia)
                Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 Hszo1
                (* 1.4: a pending skip is a counted seek (gz_ok's seek law, as PGzputsB) *)
                ltac:(rewrite (gz_ok_seek g1 Hgok1); intros Hk; destruct (Z.eqb_spec (g_skip g1) 0);
                      [contradiction| discriminate])) as HCw.
  rewrite Hpcw in HCw.
  rewrite gbind_mbind.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact HCw.
  - exact HenvC.
  - split; [split; [rewrite Eself1 in Hgzf5; exact Hgzf5| reflexivity]|].
    split.
    { pose proof (rw_cells_bytes_at bsegs _ _ _ HB5) as Hb. cbn [cells_bytes cbytes app] in Hb.
      unfold gz_bytes. cbn [map]. rewrite <- gpc_byte. exact Hb. }
    split; [reflexivity|]. split; [reflexivity|].
    split; [right; split; [lia| exists fA, 0%nat; split; [exact Hin_c'| change (fs_size 0) with 64; lia]]|].
    split; [exact Hwr1|]. split; [ul| split; [ul| exact Hec5]].
  - cbv beta. constructor; [| constructor]. cbv beta iota. intros _. split.
    + intros i Hi. assert (i = 0) by lia. subst i. exists (Z_to_bv 8 1). split.
      * unfold shad. replace ((fA + 32 + 0) / 8 + SHB) with (fA ≫ 3 + 2147450880 + 4); [exact SHB5|].
        rewrite E3. unfold SHB. replace (fA + 32 + 0) with (fA / 8 * 8 + 32) by (Z.div_mod_to_equations; lia).
        rewrite Z.div_add_l by lia. Z.div_mod_to_equations. lia.
      * unfold sh_ok. right. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
        split; [lia|]. replace (fA + 32 + 0) with (8 * (fA / 8 + 4)) by (Z.div_mod_to_equations; lia).
        rewrite Z.mul_comm, Z.mod_mul by lia. lia.
    + right; left. exists fA, 0%nat. split; [exact INF| change (fs_size 0) with 64; lia].
  - rewrite ESP1. destruct Hstk as (_ & _ & HSw). destruct HSP; subst sp1; lia.
  - rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 Hms).
  - exact ART5.
  - unfold call_ok. rewrite ESP1. split; [exact STK5|]. split; [exact LOW1|].
    split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|]. clear - SP32. Z.div_mod_to_equations. lia.
  - rewrite ESP1, (rt_ceil_vsh RT Σ Σc VS1). destruct HSP; subst sp1; lia.
  - rewrite FRS1. cbn [length]. destruct Hres as (_ & Hfw & _). lia.
  - pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g1 (proj2 (proj2 (proj2 Hres)))).
    pose proof (gz_Phi_nonneg C KC phi HC HKC Hphi g1 ltac:(gz_ok_parts Hgok1; lia) ltac:(gz_ok_parts Hgok1; lia)).
    lia.
  - destruct Hres as (_ & _ & Hlv & _). lia.
  - exact HA5.
  - intros [g3 put] st' cf' (Σ3 & HC3 & FRS3 & CR3 & SP3 & VS3 & LV3 & LK3).
    cbv beta in CR3. unfold cr_back in CR3. cbn [fst] in CR3.
    destruct (asta_eq RT Σ3 _ _ cf' HC3) as (ms3 & (Hpost & Haft) & HC3').
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FF3 & fc3 & m6 &
                       -> & Hfc3 & (Henv6 & Htp6 & Hlive6 & Hcl6 & Hcf6 & Hbd6) & Hfr6 & Hkp6 & HR6).
    destruct Haft as (ART6 & MI6 & STK6). rewrite ESP1 in STK6. cbn [ms_mem fst snd] in *.
    destruct HR6 as (((Ea0 & Hgzf6) & Hfresh6 & Hmsg6 & Hout6) & Hwb6 & Eu6 & Hput & Edir6 & Ep6 & Hfl6 & Hszk6 & Hec6).
    cbv beta iota. rewrite gret_mret.
    replace (ret_pc (wz GPC_RAW)) with (wz GPC_RAW) in HC3'
      by (symmetry; apply ret_pc_even; unfold GPC_RAW; lia).
    (* back in gzputc: its frame from sp1 kept (law_frame_above); the env at the entry's sp, for the client c *)
    assert (AGF : forall a0 cs, rw_cells bsegs m5 a0 cs -> sp1 <= a0 -> rw_cells bsegs m6 a0 cs).
    { intros a0' cs Hc Ha. apply (rw_cells_agree_nw bsegs m5 m6 _ _ Hc). intros y1 Hy1.
      apply (Labove c' st st' m5 m6 (wz sp1) ERRNO_IV y1 Hfr6); [rewrite ESP1; lia|].
      unfold ERRNO_IV. cbn [outside]. split; [| exact I]. destruct HSP; subst sp1; unfold TP_A; ul. }
    pose proof (AGF _ _ SL5 ltac:(lia)) as SL6.
    pose proof (AGF _ _ GAP5 ltac:(destruct HSP; subst sp1; lia)) as GAP6.
    pose proof (AGF _ _ SAV5 ltac:(destruct HSP; subst sp1; lia)) as SAV6.
    assert (STKF6 : stk bsegs m6 sp1 (usp + -72)).
    { apply (stk_merge bsegs m6 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
      - pose proof (stk_of_rw_cells bsegs _ _ _ SL6) as S. cbn [cells_size csize Nat.add] in S. exact S.
      - pose proof (stk_of_rw_cells bsegs _ _ _ GAP6) as S. cbn [cells_size csize] in S.
        rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
        replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
    assert (STK6' : stk bsegs m6 lo (usp + -72))
      by (apply (stk_merge bsegs m6 lo sp1 (usp + -72)); [exact STK6| exact STKF6| destruct HSP; subst sp1; ul]).
    assert (STK6s : stk bsegs m6 sp1 usp).
    { apply (stk_merge bsegs m6 sp1 (usp + -72) usp); [exact STKF6| | destruct HSP; subst sp1; lia].
      pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
      replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    pose proof (Lpop c st' m6 (owned (Some g3)) (wz usp) (wz sp1) tp lo s m (owned (Some g0))
                  (Hpop_env c (fA, 0%nat) st' m6 _ _ tp lo Henv6) (proj1 Henv)
                  ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1, EUSP; exact STK6s)) as Henv7.
    assert (Henv7A : env_A addr env cl_live cl_frames RT Σ3 c st' m6 (owned (Some g3)) (wz usp) tp lo).
    { split; [exact Henv7| split; [exact Htp6| split; [exact Hlive6| split; [| split]]]].
      - unfold c' in Hcl6. rewrite Hpush_live in Hcl6. exact Hcl6.
      - intros x Hx. apply Hcf6. unfold c'. rewrite Hpush_frames. right. exact Hx.
      - unfold c' in Hbd6. rewrite Hpush_live in Hbd6. exact Hbd6. }
    assert (Hfr7 : frame c s st' m m6 (wz usp) ERRNO_IV).
    { apply (Ltrans _ _ _ _ _ _ _ _ _ Hfr1).
      apply (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ (wz usp) _ [] ERRNO_IV Hfr5
                                         ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) (fun _ _ => I))).
      exact (Lmono _ _ _ _ _ (wz usp) _ ERRNO_IV ERRNO_IV (Hpop_frame c (fA, 0%nat) _ _ _ _ _ _ Hfr6)
               ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) (fun x H => H)). }
    (* the fake frame and its shadow, writable for the release *)
    assert (INF3 : In (fA, 0%nat) (rt_frames RT Σ3)) by (rewrite FRS3; exact INF).
    destruct (af_frames_wr RT AF Σ3 m6 fA 0 ART6 INF3) as [Wf6 Ws6]. change (fs_size 0) with 64 in Wf6, Ws6.
    change (64 - 8) with 56 in Wf6. change (64 / 8) with 8 in Ws6.
    unfold shad, SHB in Ws6. rewrite <- E3 in Ws6.
    destruct (wr_at_rw_CB m6 fA 8 (wr_at_sub m6 fA 56 fA 8 Wf6 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh6 & HD6).
    destruct (wr_at_rw_CB m6 (fA ≫ 3 + 2147450880) 8 Ws6 ltac:(lia)) as (js6 & SH6).
    change (Z.to_nat 8) with 8%nat in HD6, SH6.
    assert (Hput' : put = 0 \/ put = 1) by (destruct Hput as [->| ->]; [left| right]; reflexivity).
    (* gz_write's return: the result, then the release and the return *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ3 _ _ cf' HC3')).
    { intros ms <-. rewrite Ea0.
      (* 1.4: gz_write's return goes to the duplicated release at GPC_EW (gpc_finishw) *)
      exact (gzputc_wwret A put cv (wz GPC_RAW) (wz sp1) gp tp u0 u1 u2 (wz usp) (wz sp1) b1 b2 b3 b4 b5 b6 b7 (wz fA)
               (wz A) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 u3 u4 u5 u6 FF3 fc3 m6 Hput'). }
    intros c7 HA7x. destruct (ASTA_unpack RT Σ3 _ _ c7 HA7x) as (ms7 & (a2x & ->) & HA7). clear HA7x.
    unfold gpc_Q.
    eapply (gpc_finishw CP (fun r => cr_backo C KC phi (fst r)) (lv_of FGzputc) (fun r0 q0 n0 w0 => rapi (Some g0) 1 A r0 q0 n0 w0 /\ sz_keep (Some g0) (fst r0) /\ errno_cellA n0) (Some g0)
              (Some g3, if put =? 1 then Z.land cv 255 else -1) s st' c Σ Σ3 (fun _ => True) (cfg_model cf') m m6 fA lo)
      with (v := wz (if put =? 1 then Z.land cv 255 else -1)).
    + exact fdfs_only_true.
    + exact mat_stable_true.
    + exact Henv.
    + exact HART.
    + exact Hcall.
    + rewrite EUSP. exact LOU.
    + rewrite FRS3, FRS1. reflexivity.
    + rewrite SP3. exact SP1.
    + rewrite VS3. exact VS1.
    + cbv beta. cbn [fst]. pose proof Hwb6 as (Em3x & _).
      erewrite cr_backo_write by exact (eq_trans Em3x (eq_trans Emd1 Hmw0)). unfold cr_back. lia.
    + destruct Hres as (_ & _ & Hlv & _). lia.
    + exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK3).
    + exact F0.
    + exact F64.
    + exact FLO.
    + exact FPL.
    + rewrite EUSP. exact FRESH.
    + exact ART6.
    + exact MI6.
    + exact Henv7A.
    + exact Hfr7.
    + exact Hec6.
    + rewrite EUSP. exact STK6'.
    + rewrite EUSP. exact SAV6.
    + exact HD6.
    + exact SH6.
    + intros m' K' WM' Hec'. cbn [fst snd]. split; [| split; [intros _; exact (Hszk6 Hszo1)| exact Hec']].
      destruct Hwb6 as (Emd3 & Efd3 & Hsr3 & Hsi3 & Hsw3). destruct (Hsr3 Hsrc1 Hroom1) as [Hsrc3 Hroom3].
      unfold res_api, res_file. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|
                      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st' st' m6 m' _ g3
                               Hgzf6 Hsrc3 K')]|].
      split; [destruct (put =? 1); [pose proof (gpc_land_range cv); lia| lia]|].
      split.
      * split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
        split; [rewrite Emd3; exact Emd1|]. split; [rewrite Efd3; exact Efd1|]. split; lia.
      * apply api_of_wA; [rewrite Emd3, Emd1; exact Hmw0| exact Hfresh6| exact Hmsg6| exact Hout6| exact Hsrc3
                         | exact Hroom3| exact (Hfl6 Hflat1)| exact (Hsi3 Hsi1)| exact (Hsw3 Hsw1)].
    + exact Hfc3.
    + rewrite EUSP. exact HA7.
Qed.

(** The model's fast path of gzputc: with [in] allocated and room in it, the byte put at [have] (next_in pointed at
    [in] first if nothing is pending), avail_in and x.pos up by one; [None] otherwise. *)
Definition gpc_fast (g1 : G) (cv : Z) : option G :=
  if negb (g_size g1 =? 0) then
    let g2 := if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1 in
    let have := in_off g2 + s_ain (g_strm g2) in
    if have <? g_size g2 then
      Some (set_pos (x_pos (g_x g2) + 1)
              (set_ain (s_ain (g_strm g2) + 1) (set_inb (lset1 (b_data (g_in g2)) have (Z.land cv 255)) g2)))
    else None
  else None.

Lemma gpc_u8_C1 : forall (m : mem) a b, rw_cells bsegs m a [C1 b] -> u8arr bsegs m a [b].
Proof.
  intros m a b [[W B] R]. split.
  - cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  - cbn [cells_size csize Nat.add] in R. exact R.
Qed.

Lemma gpc_C1_u8 : forall (m : mem) a b, u8arr bsegs m a [b] -> rw_cells bsegs m a [C1 b].
Proof.
  intros m a b [B R]. split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize Nat.add]. exact R.
Qed.

Lemma gpc_split1 : forall (l : list Z) k, 0 <= k < zlen l ->
  l = firstn (Z.to_nat k) l ++ [lget l k] ++ skipn (Z.to_nat (k + 1)) l.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzputcOkB ()) [] "#$<zp%1p%2p%3p'2g00cjS10g00<3S11O1Q11g00>DS12g00NJS13g00VQS14f0O2S15g00Y0S16f0g038LQ11f1O2O2O2g005US17Q10Q11O1g02NZS18!sz$39]S19!s1$1O1S1:f1O1f2O3S1;g03:<S1<Q11Q!s?/=O3f2O3g03:Z!s{'Q!t-,O1S1>g03;T!s8,f3Q!t?$Q!t:$Q1:f2O1f3O3S1?Q!t0+!s:&O3S1@g03<D!t+,>g03<o!sw,Q1@f3f0O6!s~'?!s/%g00\`S1A!uS%=^S1B!t'/Q14O4g00cJS1C!sq%3!tN+g00C5S1Df2g00D2S1Eg001VS1FO1O2O1S1G!tm%O3S1HQ1Hg03>:!tr,HO2O9i205lemmapB0120g03>f!v_1g03?G!s\,!s-'!u=%;O2S1IQ1IQ1=!s:'A!s+$B!sl/!u>$Q!u95Q1Df1Q1EQ!u&%S1JO1S1K!w~%LO3g00[?S1M!tM3pB1000Q1IO2g02eoS1NQ17g018;S1Og00a4S1P!tM&O1S1QQ1KO3S1R!xg$1Q1Dg02LnS1SQ14f!tI$T!tV/UQ!s@$Q1JO2S1VO3g01;iS1WQ1O!sf$7Q1OO1g01;IS1X!s|%O1!sD$Og0322!t7'Xf!s>$Xf0!up%7Q1Of1f0!vw$2!s1%2O3i211y!wJ$1i221x!s1$2Q1QQ1Ug02JgS1Y!t+%!s|$1Q1PQ1X!s%$1Q1Df0!u4/Z!sd%S1[g03?dS1\!v%&Q1TQ1Y!sY$!sn+:Q11f0!t>'!sv%!v4$0O2!sn']g02MKS1^f1f1Q1M!}e'<O<Q1KQ1V!s|E]Q1^Q1J!s%$M!sI$J!sg%g016<S1_g03@HS1`g03@bS1ap,5fk_ofg03A9S1bO1Q1Pg00aSS1c!u^%d!sJ-BRS1eO1O2Q13Q1DQ1X!sC'Q1b!xs%f!vB/g!sH0e!sH%hO2S1iQ!xU,`!u2$3g03CkS1jQ1dQ1gg02I:S1k!wV'!uk+1g02KLS1l!wa'X!z#$3DMS1m!t]0Q1f!u}'fO2!x;$cO!{p+!sA'!t|,nOB!t{0Q1h!sK'!u&$oO<p,5Hfk_eO4S1pQ1iQ1_Q12!u9$!vj/E0S1q!vj$Q!ve'r!u~12S1s!s`7FIS1t!s`1u!s`4v!s`+!sc%lv!ui'!s3,q!sQ%w!s8,t!s8%x!s8,!su&y!x<$4p,5cr!tT%Gb!s@%zO2S1{O2S1|O2!tC$!xe4q!xC%}!vg/~!vO%20!sY9t!sY$2!wB/22!sY&3!sY-!s\&!uT,O1S24!s;0!tL%25O2S26!s@0!t3&7O2S28!s@0!zE%29O2S2:Q!uZ$2;O2S2<O2S2=g02H3S2>Q1sQ1|Q20Q2<!zk5Q1jQ1rQ1~Q!za7Q!z\1Q!zW/!y-$}!yo'}!zW7!zG8oO<Q2>Q1vQ1{Q23Q2;!td:uQ22!tdTtO1Q2!{z'21!tdTyQ1zQ!vm$!td:xQ28!tdJQ1wQ26!u9M!y7,Q24!u9'4O2!y=0Q25!sA'5O2!uA$!y@,Q27!sC'7!sC1eO1Q29!sC'9O2O<g03I;!u_$zQ1Mp-0!yZ$Q17!s1%Q1zO3eO3O6O6O6p,4HresO4S2?Q2=g01=0S2@!zf4A!}:%!tN$S2BQ!sI$!|>1C!sI'!|?$DQ!sl/!{:&E!sI'!{C$F!sI0!|9&G!sI'!|B$H!t70!sl&I!sI&!}H%J!sI0!sl&K!sI'}O2S2LQ2@g017;S2MQ11f:O2S2NO1S2O!sN'XQ2N!~H%P!td0!~4&Q!td'4O2S2R!tA0!sI&S!sq'fO2S2Tg02N8S2U!s9$Df<!#3S-VO2g014HS2WQ12Q16!t%$VO!#>n'S!s7'S2XQ2VO3!#54'2VQ14!sO+2XQ14O3O2O2!#@:&Df=!t9,O2!sL$UQ14f>O2Q!t>-!s6$!t=-f>O2S2Yf>!t;,f>!t:0Y!t:2f?!t,$p-0!s%%!{k-Ag00]@S2Zg00b2S2[g00^XS2\!#Fl$`KS2]!sO$P!s%1c!vi%^O1S2_O1S2`O1O2Q!s^'_AS2a!s1&j!s-%BW!vt+bQ!s{%2`O2S2cO3!s^%!s<'^O2S2d!s4&1cO2S2eO3O3S2fO3g00b^S2gO2Q1AQ2ZQ2[!sd'c!sm0!#;>+2h!s?'a!s+$bQ2dO3Q2eO3S2iO3O3Q!sv;i!sB5f!s7&CQ2ZO1!#I#$O3Q10!s6$g00dJS2!uj&dhS2kQ11f2O2S2lf1Q!s@'eFS2mQ1!#L'$!s;$!s+'!sV$3O2f3Q!sH&O4!s2/O4O4S2ng00edS2o!s<$g00fBS2pg00ffS2q!s;'gQS2rg00h0S2sQ2sg00hPS2tg00ohS2uQ!sQ&Q2rQ!sG$Q!sB$n6S2v!sB92<SS2w!sB7f5O6g00iTS2x!s~:j8S2y!uv%lMS2z!wm$FO2S2{g00kFS2|Q!s<$g00=_S2}Q2}g0011S2~Q2~!yV%1S30O1!xG$31O4g00kmS32O7O7S33Q!u/9Q!tb9Q!t]$Q31g00nZS34g00jcS35!th$4O2S36O4Q32O7!shA2{Q2|Q!sS+S37O7O7g00G5S38Q2sO1Q2p!sg9!wL8!u>Y6g00oAS39g00m0S3:!uT%Q!uG&!#5-'3;O3S3<!uQI!wm$!wD'2S3=!ua$!sc'O7!tyY<Q34!vO,Q!yj:6O6S3>!t4$!veC!vNX!tS$1!w|+?!tV;7O6!tQ/!s{@:!y#&!w'%@!vL$=!vL'8O8O8g010L!si,tO2S3Ag010nf0f2Q1Mg011`S3Bg012@S3C!#8%$!s6%`f0f2O2Q3CO3dg013L!zk%f1O3O4S3Di234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#PY$7i284__x3!s4$8i294__p!sP%9i2:4__p!sP%:i2;4__p!sP%;!#9`52WQ12f!#SX$1!u9$3O2S3E!#:_%2!#:_,f0Q14O3S3FO2!#;Q0Q1Df3!{-/G!sZ+2Q3G!#<l,3G!sw$f5!#;L$!#J$$4f4O2f7!#;o'3Gf4O3!#WD$!s+2126!s+$7!s+$8!s+$9!s+$:!s+$;f0Q16fAQ1XQ!#@9$BO2O1!t]+3!u9$!#=W%AO2fAf3f1f2f4f@O9i2<7__arith!wK$<i2=2z9!s2$=i2>2H!s2%>i2?2z8!s2$?i2@2H!s2%@i2A5cstr7!s5$Ai2B!s5$6!s5$Bi2C!s5$5!s5$Ci2D!s5$4!s5$Di2E!s5$3!s5$Ei2F!s5$2!s5$Fi2G!s5$1!s5$Gi2H!s5$0!s5$Hi2I4cstr!s4$Ii2J5Hres!sC%Ji2K6Hfk_e!s6%KO4Q1Rg0268Q1OQ!#[#$2O1O!#Vw$!#``'!#`0+3O1f!vT$!#]06!sC$!#]07f0f4!#<t$i2L1n!zA$LQ1Ng016cS3H!tF&!wn&!z5$IO2S3J!we$SQ14f2O2S3KQ1XQ3IO1S3LO2!#KD+3HQ1XQ16g01<NS3M!sv'3K!#Y>Hf2!~3$!#>F%O<Q3IQ3L!#J$%3L!s9$!#UZ$2?Q2=Q2AQ2BQ2CQ2DQ2EQ2FQ2GQ2HQ2IQ2JQ2KQ2LQ2@!uE&;O2S3NO1!#GE+3N!#Bi$QQ2RQ2SQ2T!#E-%=!#E-1=O!#E-0=O2S3Of=!#E-,=!#E--3O!#E-+2Y!#E#'!~B,!#Aw2!#CU$_O2S3P!s:'d!s/'h!#B_$3Q!#B_;3PQ3Q!sB+!#BN+!#BJ&Q2nQ!#A7%!#<KQ!#>f<3>Q!#=R$!#9fY3?!#?QBQ39!#8^,!#9KI2{!s]0S3RO8O8Q3AQ3D!|{$!~'%!~@%5!#7q$!#7i$!#7a$!#7Y$!#7Q$!#7@53EQ12f4Q!#6p%!#6,'!xw$6f3!zv$!s1$2f3O2!#6&Lf0Q13f@!y\&!z4$@O2f@!#65+AO2O1f1f2f?O!#4|$<!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!uk%E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$KO4Q3J!#3G%!#fl$Ia!}h$!#4+%3Hf!~y'0O2S3S!{V&!#4K-f2f1!#4F6f2f1!#jK9Pf!uN$!#4F&M2Hn!v1$Mi2N1l!s1$NS3T!#4[&!t[+Q1cQ3SO2S3U!s<%Q3U!#6'5cf1O3S3V!#6&6c!tc=Q1c!td,!t^%f!tD'!uz$!sZ+2S3WO2Q1_!sD&1c!x0'!#G?%X!#5w4Q3M!sQ$!#Y1&!sO%Y!s:&3YO<f0O4Q3X!#5ET!#4{+!zz$!~k%!~g,!#M3$!~lD!#D;B9!#Eh,!}N+!#D@82O6!}7B9p-0Q3Xf1!|7-9f0!x;0!w3%!x,'!wx-O3S3Zf;O!#=+$<!{g_i2O3Hn!#=&$!#<f6c!y>/!yd6!tt,!yj>!u0/O3e!uw$!xr%!{@0!s:&AQ11!#pd$O2S3[O!#;e$0!v'-f2Q3!#YD%!u#7A!}K+S3\!u-;3\!u%A3\!t|0!s+$N!#=R$!#rF$i2P1zn10112N0002012112P12Nf0O1!s\/Q1OQ3T!uc0!~_$!~%$!}~'!s;$4!s;+!uN4Pf5!}S%!uE7!sC&!uH=!sG$!~;:Pf3O1Q!~//!tW%!~3+DQ1X!s8%!#H&&!}s&]!~D:!sf&[!s^&O1Q!#uG;[Q1\f4!t/+!xp%!s\%2O<!~{4]!#ABUf=O!#A7+f=!#A62!#;5&!#3<2!#Yg$!#Y}%1!#Y}0!#Z',1O2f1!#Z',!s2:O4!#4-c4!#St&}Q2~Q!#X6+^!#4C3!t/W!#Ud$^Q3;O3!#5BO3O6!#?UI9!w1'5!ym$J!#NC$3!#>o99f0Q3ZQ1XfAO1f3f<O4!#5E,!#>4_!#5D;!zw&!#5H>!sI0!}#?!{_&!#5PEPf7O1Q3[O2f7f1Q1NQ3Hf8!#?]%!xQ$_!}@&Xf8O1Q1XQ3_O1S3`O2!}88f8!sQ+!|_'8!yB%aQ3_Q3`!#J}&`O2S3bO<!~W,!s[$P!t-&!~_08!~_1D!sm$!#hp+S3d!~l<8!~l+8!~lF!u3+3aO<Q3cQ1[Q3`!s]C!uO&3bO<!#33&d!#33TOQ2PQ2@fB!#39-B!#MI3!tO&!#398l!~V/!~Ta@!}@$!}Q%=!}Q$!}K33R!#I`H!u%'6Q1ZQ1J!#H~$1f2!#H~,!#Hx'f0!#HP+?O2!z0$fFO1f=O!t-%<i2Q5cstr!#Vo$Q!s+$!}HfO4!#;A98!#=#%!}G9!sD%!}B?!z5%!#=iC!#=dGi2R2IH!s2$R!s+$Lf0!#4I%Lf!$08%2!~D$Gf0O6i2S2H!#B>$SO8!uV0f2!$69'!uO/g03JBf2f!|u$!uE,L!u3&i2T1!tM%Ti2U1k!s1$U!tj%o").
Qed.

Lemma gpc_set_src_same : forall (g : G) v, s_src (g_strm g) = v -> set_src v g = g.
Proof.
  (* 1.4: the record has more fields (junk, again); destruct without naming them *)
  intros g v E. subst v. destruct g. match goal with s : gzstrm _ _ |- _ => destruct s end. reflexivity.
Qed.

Lemma gpc_lset1_split : forall (l : list Z) k b, 0 <= k < zlen l ->
  lset1 l k b = firstn (Z.to_nat k) l ++ [b] ++ skipn (Z.to_nat (k + 1)) l.
Proof. intros l k b H. unfold lset1, lput. cbn [length]. f_equal. f_equal. f_equal. lia. Qed.

Lemma gpc_zlen_lset1 : forall (l : list Z) k b, 0 <= k < zlen l -> zlen (lset1 l k b) = zlen l.
Proof. intros l k b H. unfold lset1. apply lput_lenA; [lia | unfold zlen in *; cbn [length]; lia]. Qed.

(** From the test on size (B: GPC_P494), the handle [g1] with no seek pending: the fast path (the byte into [in], the
    release, gzputc's return), or the slow path ([gpc_slow]). *)
Lemma gpc_from494 : forall (CP cv : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (usp lo sp1 fA : Z)
    (g0 g1 : G) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc -> in_int cv -> 0 <= usp -> usp + 16 <= USTACK_TOP ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) (wz usp) tp lo -> ART RT Σ m ->
  call_ok RT Σ m (wz usp) lo -> lo + 112 + RT_STACK <= usp -> lo <= usp - stack_of FGzputc ->
  usp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzputc <= FRAMES_MAX)%nat -> CP <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzputc) <= LIVE_MAX -> gz_room (Some g0) 1 ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  (sp1 = usp - 96 \/ sp1 = usp - 112) -> sp1 mod 32 = 0 ->
  GPI CP Σ Σc c s st m mm usp lo sp1 fA tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (* 1.4: s2 = fA, s3 = cv, s4 = the state, s5 = fA, s6 = shad fA, s7 = SHB *)
    (eq (MS (mkR ra' (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz fA) (wz cv)
                 (wz (addr (g_self g0))) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz GPC_P494) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (match gpc_fast g1 cv with
     | Some g2 => gret gops (Some g2, Z.land cv 255)
     | None => gbind gops (gz_write gops gfuel g1 [Z.land cv 255] 1)
                 (fun x => let '(g2, put) := x in gret gops (Some g2, if put =? 1 then Z.land cv 255 else -1))
     end) st
    (gpc_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP cv Σ Σc c s st m mm usp lo sp1 fA g0 g1 PMc mo0 cf ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfd Hms Hcv USP0 USPT Henv HART Hcall LOU Hlo Hceil Hfk Hcr
    Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 HW Hfc HA.
  pose proof HW as HW0.
  destruct HW as ((Henv1 & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & Eself1 & ART1 & MI1 & FRS1 & SP1 & VS1
                  & CR1 & LV1 & LK1 & STK1 & (j0 & jg & SL1 & GAP1) & SAV1 & SHB1 & Hwok1 & Hwr1 & Hszo1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  rewrite EUSP in LRT, USPH, USP16, ST0.
  assert (LOW1 : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  destruct (Hwok1) as (Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & Hsi1 & Hmsg1 & Hout1 & Hflat1 & Hsw1).
  pose proof Hgzf1 as Hgzf1'. destruct Hgzf1' as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  set (A := addr (g_self g0)) in *.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
    rewrite Eself1 in X. exact X. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  rewrite Eself1 in HA8.
  pose proof Hrel1 as Hrel1'.
  destruct Hrel1' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eself1 in Hhead, Hzs.
  unfold GZ_OFF_STRM in Hzs.
  unfold gpc_fast.
  destruct (Z.eq_dec (g_size g1) 0) as [Hs0|Hs0].
  - (* nothing allocated: the slow path *)
    rewrite (proj2 (Z.eqb_eq _ _) Hs0). cbv iota beta.
    rewrite Hs0 in Hhead.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (gzputc_w494z RT AF A); [exact HAp0| exact HA8| ul| exact ART1| exact INA| exact Hhead| exact MI1]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a0x & a1x & a4x & ->) & HA2). clear HA2x.
    exact (gpc_slow CP cv Σ Σc c s st m mm usp lo sp1 fA g0 g1 PMc mo0 c2 ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             ra' t0 t1 t2 a0x a1x a2 a3 a4x a5 a6 a7 t3 t4 t5 t6 F fc Hfd Hms Hcv USP0 USPT Henv HART Hcall LOU Hlo Hceil
             Hfk Hcr Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 HW0 Hfc HA2).
  - (* the buffers exist: room in [in] (the fast path), or not (the slow path) *)
    rewrite (proj2 (Z.eqb_neq _ _) Hs0). change (negb false) with true. cbv iota beta zeta.
    destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct (F1 Hs0) as (pin & Epin & Einp).
    assert (Hdl : zlen (b_data (g_in g1)) = 2 * g_size g1) by (rewrite (Hinlen Hs0), Hmw1; reflexivity).
    assert (Hinr : 0 < inp /\ inp + 2 * g_size g1 < 2 ^ 63).
    { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ g1 pin Hs0 Epin) in R.
      cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
      rewrite <- Einp, Hdl in R. lia. }
    assert (Hsep_in : A + 248 <= inp \/ inp + 2 * g_size g1 <= A).
    { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ g1 pin Hs0 Epin) in D.
      cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
      rewrite Eself1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
    (* next_in is [in] when something is pending ([in_off] is 0 then) *)
    assert (Eni : s_ain (g_strm g1) <> 0 -> ni = inp /\ s_src (g_strm g1) = SrcIn 0).
    { intros Ha. destruct (Hsrc1 Ha) as [off Eoff]. pose proof (F7 Ha) as E7. rewrite Eoff in E7.
      pose proof (Hflat1 Ha) as Eio. unfold in_off in Eio. rewrite Eoff in Eio. subst off. split; [lia| exact Eoff]. }
    pose proof (Hroom1 Hs0) as Hrm.
    assert (Eg1s : g_size (if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1) = g_size g1)
      by (destruct (s_ain (g_strm g1) =? 0); reflexivity).
    assert (Eh : in_off (if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1)
                 + s_ain (g_strm (if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1)) = s_ain (g_strm g1)).
    { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [E0|E0].
      - change (in_off (set_src (SrcIn 0) g1)) with 0.
        change (s_ain (g_strm (set_src (SrcIn 0) g1))) with (s_ain (g_strm g1)). lia.
      - rewrite (Hflat1 E0). lia. }
    rewrite Eh, Eg1s.
    destruct (Z.ltb_spec (s_ain (g_strm g1)) (g_size g1)) as [Hlt|Hge]; cbv iota.
    + (* room in [in]: the byte at [have] = avail_in, the release, gzputc's return *)
      assert (Eg1' : (if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1) = set_src (SrcIn 0) g1).
      { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [E0|E0]; [reflexivity|].
        symmetry. apply gpc_set_src_same. exact (proj2 (Eni E0)). }
      rewrite Eg1'.
      lazymatch goal with |- context [gret gops (Some ?G2, _)] => set (g2 := G2) end.
      assert (Hai : 0 <= s_ain (g_strm g1) < zlen (b_data (g_in g1))) by lia.
      pose proof Hdl as Hdl'. unfold zlen in Hdl'.
      assert (Eni' : (if s_ain (g_strm g1) =? 0 then inp else ni) = inp).
      { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [E0|E0]; [reflexivity| exact (proj1 (Eni E0))]. }
      (* [in] around [have]: the byte there as a cell *)
      pose proof Hmem as (Hinm & _). specialize (Hinm Hs0).
      rewrite (gpc_split1 (b_data (g_in g1)) (s_ain (g_strm g1)) Hai) in Hinm.
      unfold gz_bytes in Hinm. rewrite !map_app in Hinm.
      apply u8arr_appA in Hinm. destruct Hinm as [HinA Hinm].
      rewrite length_map, length_firstn in Hinm.
      replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat (s_ain (g_strm g1))) (length (b_data (g_in g1)))))
        with (inp + s_ain (g_strm g1)) in Hinm by (unfold zlen in Hai; lia).
      apply u8arr_appA in Hinm. destruct Hinm as [HinB HinC].
      cbn [map length] in HinB, HinC. change (Z.of_nat 1) with 1 in HinC.
      pose proof (gpc_C1_u8 mm _ _ HinB) as BIN.
      assert (Eow : owned (Some g1) = [(g_self g1, GZ_STATE_SIZE)] ++ (pin, zlen (b_data (g_in g1)))
                                        :: zf_rest dblocks iblocks g1).
      { change (owned (Some g1)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g1).
        rewrite (zf_owned_split _ _ g1 pin Hs0 Epin). reflexivity. }
      assert (INP : In (inp, zlen (b_data (g_in g1))) (rt_live RT Σc)).
      { pose proof Hlive1 as L. rewrite Eow in L. pose proof (Forall_inv (Forall_inv_tail L)) as X. cbn [fst snd] in X.
        rewrite <- Einp in X. exact X. }
      pose proof (af_live_range RT AF Σc mm _ _ ART1 INP) as (_ & HPe & _).
      (* the walk's arithmetic premises, each from the few facts it needs (lia is slow in this context) *)
      assert (Q1 : 0 < g_size g1 < 2 ^ 31) by (clear - Hsize Hs0; lia).
      assert (Q2 : 0 <= s_ain (g_strm g1) < 2 ^ 31) by (clear - Hsize Hlt Hai; lia).
      assert (Q3 : s_ain (g_strm g1) <> 0 -> ni + s_ain (g_strm g1) - inp = s_ain (g_strm g1))
        by (intros Ha; destruct (Eni Ha) as [E1 _]; clear - E1; lia).
      assert (Q4 : 0 <= s_ain (g_strm g1) < g_size g1) by (clear - Hlt Hai; lia).
      assert (Q5 : s_ain (g_strm g1) < zlen (b_data (g_in g1))) by (clear - Hai; lia).
      assert (Q6 : s_ain (g_strm g1) <> 0 -> 0 < ni < 2 ^ 63)
        by (intros Ha; destruct (Eni Ha) as [E1 _]; clear - E1 Hinr Hsize; lia).
      assert (Q7 : 0 < inp) by (clear - Hinr; lia).
      assert (Q8 : inp + zlen (b_data (g_in g1)) < 2 ^ 63) by (clear - Hinr Hdl; lia).
      assert (Q9 : inp + s_ain (g_strm g1) + 1 <= A \/ A + 248 <= inp + s_ain (g_strm g1))
        by (clear - Hsep_in Hlt Hai; lia).
      assert (Q10 : - 2 ^ 62 <= x_pos (g_x g1) < 2 ^ 62).
      { pose proof (Hroom g0 eq_refl) as Hr0. unfold gz_used in Hu1. unfold POS_MAX in *.
        clear - Hr0 Hu1 Hpos Hskip. destruct (g_seek g0 =? 0), (g_seek g1 =? 0); lia. }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
      { intros ms <-. eapply (gzputc_wfast RT AF A) with (lo := lo) (ni := ni) (hv := s_ain (g_strm g1))
          (N := zlen (b_data (g_in g1))) (cv := cv);
          [exact HAp0| exact HA8| ul| exact ART1| exact LOW1| exact INA| exact INP| exact Hhead| exact Q1| exact Hzs
          | exact Q2| exact Q3| intros E; exact E| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8| exact BIN| exact Q9
          | exact Q10| exact MI1]. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σc _ _ c2 HA2x)
        as (ms2 & (a2x & a3x & a4x & a5x & a6x & a7x & t0x & m2 & -> & GH2 & ZS2 & BIN2 & MU2 & WM2 & MI2) & HA2).
      clear HA2x. rewrite Eni' in ZS2.
      (* the runtime: the stores were in the state block and in [in] *)
      assert (ART2 : ART RT Σc m2).
      { apply (ART_of_munch RT AF Σc mm m2 _ lo ART1 LOW1 MU2 WM2).
        apply wclient_cons; [intros y Hy; right; right; left; exists A, 248; split; [exact INA| lia]|].
        apply wclient_cons; [| apply wclient_nil]. intros y Hy. right; right; left.
        exists inp, (zlen (b_data (g_in g1))). split; [exact INP| lia]. }
      (* [in]'s new bytes *)
      assert (HinAll : u8arr bsegs m2 inp (gz_bytes (lset1 (b_data (g_in g1)) (s_ain (g_strm g1)) (Z.land cv 255)))).
      { rewrite (gpc_lset1_split _ _ _ Hai). unfold gz_bytes. rewrite !map_app.
        apply (proj2 (u8arr_appA _ _ _ _)). split.
        - eapply u8arr_transport; [exact HinA| exact MU2| exact WM2|]. rewrite length_map, length_firstn.
          cbn [disjoint_from]. clear - Hsep_in Hai Hdl Hlt. unfold zlen in *. split; [lia| split; [lia| exact I]].
        - rewrite length_map, length_firstn.
          replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat (s_ain (g_strm g1))) (length (b_data (g_in g1)))))
            with (inp + s_ain (g_strm g1)) by (unfold zlen in Hai; lia).
          apply (proj2 (u8arr_appA _ _ _ _)). split.
          + cbn [map]. rewrite <- gpc_byte. exact (gpc_u8_C1 _ _ _ BIN2).
          + cbn [map length]. change (Z.of_nat 1) with 1.
            eapply u8arr_transport; [exact HinC| exact MU2| exact WM2|]. rewrite length_map, length_skipn.
            cbn [disjoint_from]. clear - Hsep_in Hai Hdl Hlt. unfold zlen in *. split; [lia| split; [lia| exact I]]. }
      assert (Hrel2 : GzRel.gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g1)) g2).
      { eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
                 mm m2 g1 g2 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
                 nxt start skip no how eof past rst ao).
        - exact Hs0.
        - exact (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
        - exact Hmem.
        - exact Hz.
        - exact Hdisj.
        - exact Hrng.
        - eapply zf_hzin_keeps; [exact Hs0| exact Epin| exact Hdisj| | exact WM2].
          eapply munch_weaken; [| exact MU2]. intros y Hy. cbn [outside] in Hy |- *.
          rewrite Eself1, <- Einp in Hy. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hy.
          destruct Hy as (Hy1 & Hy2 & _). clear - Hy1 Hy2 Hai Hlt Hdl. unfold zlen in *.
          split; [lia| split; [lia| exact I]].
        - rewrite Eself1. exact GH2.
        - rewrite Eself1. unfold GZ_OFF_STRM. exact ZS2.
        - (* 1.4: gz_fields' ninth conjunct (next_in on a write handle) for the new handle: SrcIn 0 *)
          destruct F8 as [F8a F9].
          refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8a _)))))))).
          + intros _. cbn. lia.
          + intros _. split; [| intros E; exfalso; exact (Hs0 E)].
            intros _. change (s_src (g_strm g2)) with (SrcIn 0). cbv iota. left. split; [lia|]. unfold zlen. lia.
        - exact HinAll.
        - intros _. exists 0. split; [reflexivity|]. split; [lia|].
          change (b_data (g_in g2)) with (lset1 (b_data (g_in g1)) (s_ain (g_strm g1)) (Z.land cv 255)).
          rewrite gpc_zlen_lset1 by lia. change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + 1). lia.
        - reflexivity.
        - reflexivity.
        - change (b_data (g_in g2)) with (lset1 (b_data (g_in g1)) (s_ain (g_strm g1)) (Z.land cv 255)).
          apply gpc_zlen_lset1. lia.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hok2 : gz_ok g2).
      { apply zw_ok_cp; [apply zw_ok_src; exact Hgok1| | |].
        - change (b_data (g_in (set_src (SrcIn 0) g1))) with (b_data (g_in g1)). apply gpc_zlen_lset1. lia.
        - change (s_ain (g_strm (set_src (SrcIn 0) g1))) with (s_ain (g_strm g1)). lia.
        - change (x_pos (g_x (set_src (SrcIn 0) g1))) with (x_pos (g_x g1)).
          pose proof (Hroom g0 eq_refl) as Hr0. unfold gz_used in Hu1. unfold POS_MAX in *.
          destruct (g_seek g0 =? 0), (g_seek g1 =? 0); lia. }
      assert (Hgzf2 : gzh st m2 A (Some g2)).
      { split; [split; [exact (eq_sym Eself1)| rewrite <- Eself1; exact Hrel2]|].
        intros g' E. injection E as <-. split; [exact Hok2| split; lia]. }
      (* the env and the client's memory at m2, by law_A_keep from the entry *)
      assert (STKu : stk bsegs mm lo usp).
      { apply (stk_merge bsegs mm lo (usp + -72) usp); [| | destruct HSP; subst sp1; ul].
        - apply (stk_merge bsegs mm lo sp1 (usp + -72)); [exact STK1| | destruct HSP; subst sp1; ul].
          apply (stk_merge bsegs mm sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
          + pose proof (stk_of_rw_cells bsegs _ _ _ SL1) as S. cbn [cells_size csize Nat.add] in S. exact S.
          + pose proof (stk_of_rw_cells bsegs _ _ _ GAP1) as S. cbn [cells_size csize] in S.
            rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
            replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S.
        - pose proof (stk_of_rw_cells bsegs _ _ _ SAV1) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
          replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
      assert (STK2u : stk bsegs m2 lo usp)
        by (eapply stk_transport_disjoint; [exact STKu| exact MU2| exact WM2| cbn [disjoint_from]; ul]).
      assert (Hin_b : In (A, A + 248) (fp_of addr (owned (Some g1)))).
      { rewrite Eow. cbn [fp_of map app fst snd]. left. rewrite Eself1. reflexivity. }
      assert (Hin_c : In (inp, inp + zlen (b_data (g_in g1))) (fp_of addr (owned (Some g1)))).
      { rewrite Eow. cbn [fp_of map app fst snd]. right; left. rewrite <- Einp. reflexivity. }
      assert (AGR2 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                       aclient (rt_live RT Σc) (rt_frames RT Σc) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                       outside (fp_of addr (owned (Some g1))) (bv_unsigned a) -> m2 a = mm a).
      { intros a _ _ Ho. apply MU2. pose proof (outside_mem _ _ _ _ Hin_b Ho) as O1.
        pose proof (outside_mem _ _ _ _ Hin_c Ho) as O2. cbn [outside]. clear - O1 O2 Hai.
        split; [lia| split; [lia| exact I]]. }
      destruct (HlawA Σ Σc c s m (owned (Some g0)) (wz usp) tp lo st mm m2 (owned (Some g1)) (wz usp) Henv HART
                  (Z.le_refl _) (conj Henv1 (conj Htp1 (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))) ART1 AGR2 WM2 MI2
                  ltac:(rewrite EUSP; exact STK2u)) as [Henv2 Hfr2].
      assert (Eog : owned (Some g2) = owned (Some g1)).
      { change (owned (Some g2)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
        change (owned (Some g1)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g1).
        rewrite (zf_owned_split _ _ g2 pin Hs0 Epin), (zf_owned_split _ _ g1 pin Hs0 Epin).
        change (b_data (g_in g2)) with (lset1 (b_data (g_in g1)) (s_ain (g_strm g1)) (Z.land cv 255)).
        rewrite gpc_zlen_lset1 by lia. reflexivity. }
      (* gzputc's frame, the fake frame and its shadow at m2 *)
      assert (AW : forall a0 cs, rw_cells bsegs mm a0 cs -> lo <= a0 -> rw_cells bsegs m2 a0 cs).
      { intros a0' cs Hc Ha. eapply (rw_cells_transport bsegs _ mm m2); [exact Hc| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
      pose proof (AW _ _ SL1 ltac:(destruct HSP; subst sp1; ul)) as SL2.
      pose proof (AW _ _ GAP1 ltac:(destruct HSP; subst sp1; ul)) as GAP2.
      pose proof (AW _ _ SAV1 ltac:(destruct HSP; subst sp1; ul)) as SAV2.
      assert (STK2' : stk bsegs m2 lo (usp + -72)).
      { apply (stk_merge bsegs m2 lo sp1 (usp + -72)); [| | destruct HSP; subst sp1; ul].
        - eapply stk_transport_disjoint; [exact STK1| exact MU2| exact WM2| cbn [disjoint_from]; ul].
        - apply (stk_merge bsegs m2 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
          + pose proof (stk_of_rw_cells bsegs _ _ _ SL2) as S. cbn [cells_size csize Nat.add] in S. exact S.
          + pose proof (stk_of_rw_cells bsegs _ _ _ GAP2) as S. cbn [cells_size csize] in S.
            rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
            replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
      assert (INF : In (fA, 0%nat) (rt_frames RT Σc)) by (rewrite FRS1; left; reflexivity).
      assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
      destruct (af_frames_wr RT AF Σc m2 fA 0 ART2 INF) as [Wf2 Ws2]. change (fs_size 0) with 64 in Wf2, Ws2.
      change (64 - 8) with 56 in Wf2. change (64 / 8) with 8 in Ws2.
      unfold shad, SHB in Ws2. rewrite <- E3 in Ws2.
      destruct (wr_at_rw_CB m2 fA 8 (wr_at_sub m2 fA 56 fA 8 Wf2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh2 & HD2).
      destruct (wr_at_rw_CB m2 (fA ≫ 3 + 2147450880) 8 Ws2 ltac:(lia)) as (js2 & SH2).
      change (Z.to_nat 8) with 8%nat in HD2, SH2.
      (* the credit: the byte raises the potential by at most C + K *)
      assert (HPhi : gz_Phi C KC phi g2 <= CBA g1 1).
      { rewrite (gz_Phi_eq C KC phi g1 g2 1 eq_refl eq_refl eq_refl eq_refl).
        pose proof (gz_ind_range g1) as I1. pose proof (gz_ind_range g2) as I2.
        pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g1 (proj2 (proj2 (proj2 Hres)))) as Al.
        assert (Hk : KC * (gz_ind g2 - gz_ind g1) <= KC * 1) by (apply Z.mul_le_mono_nonneg_l; lia).
        unfold cr_bytesa, cr_bytes. clear - Hk Al. lia. }
      unfold gpc_Q. rewrite gret_mret.
      eapply (gpc_finish CP (fun r => cr_backo C KC phi (fst r)) (lv_of FGzputc) (fun r0 q0 n0 w0 => rapi (Some g0) 1 A r0 q0 n0 w0 /\ sz_keep (Some g0) (fst r0) /\ errno_cellA n0) (Some g0)
                (Some g2, Z.land cv 255) s st c Σ Σc PMc mo0 m m2 fA lo)
        with (v := wz (Z.land cv 255)).
      * exact Hfd.
      * exact Hms.
      * exact Henv.
      * exact HART.
      * exact Hcall.
      * rewrite EUSP. exact LOU.
      * exact FRS1.
      * exact SP1.
      * exact VS1.
      * cbv beta. cbn [fst]. erewrite cr_backo_write by (first [exact Hmw1 | exact Hmw | exact Hmw0 | exact (eq_trans Emd3 Hmw) | exact (eq_trans Emd3 Hmw0) | assumption | congruence]).
        unfold cr_back. lia.
      * destruct Hres as (_ & _ & Hlv & _). lia.
      * cbn [fst]. rewrite Eog. exact LK1.
      * exact F0.
      * exact F64.
      * exact FLO.
      * exact FPL.
      * rewrite EUSP. exact FRESH.
      * exact ART2.
      * exact MI2.
      * cbn [fst]. rewrite Eog. exact (conj Henv2 (conj Htp1 (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
      * exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ (wz usp) (wz usp) [] ERRNO_IV Hfr2 (Z.le_refl _) (fun _ _ => I))).
      * (* 1.4: errno's cell, past the stores into the state block and [in] (live chunks, apart from the TLS) *)
        refine (errno_munch mm m2 _ Hec1 MU2 WM2 _). cbn [disjoint_from].
        pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (_ & _ & RA).
        pose proof (af_live_range RT AF Σc mm _ _ ART1 INP) as (_ & _ & RI).
        clear - RA RI Hai. unfold TP_A, SEGTOP_A in *. split; [lia| split; [lia| exact I]].
      * rewrite EUSP. exact STK2'.
      * rewrite EUSP. exact SAV2.
      * exact HD2.
      * exact SH2.
      * intros m' K' WM' Hec'. cbn [fst snd].
        split; [| split; [intros _ g' E Hm; injection E as <-; destruct (Hszo1 g1 eq_refl Hm) as [S X]; split; [exact S| change (x_pos (g_x g2)) with (x_pos (g_x g1) + 1); lia]| exact Hec']].
        unfold res_api, res_file. cbn [fst snd].
        split; [split; [rewrite gzw_wz; reflexivity|
                        exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m2 m' _ g2
                                 Hgzf2 (fun _ => ex_intro _ 0 eq_refl) K')]|].
        split; [pose proof (gpc_land_range cv); lia|].
        split.
        -- split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
           split; [exact Emd1|]. split; [exact Efd1|].
           unfold gz_used in Hu1 |- *. change (x_pos (g_x g2)) with (x_pos (g_x g1) + 1).
           change (g_seek g2) with (g_seek g1). change (g_skip g2) with (g_skip g1).
           clear - Hu1 Hx1. destruct (g_seek g0 =? 0), (g_seek g1 =? 0); lia.
        -- apply api_of_wA.
           ++ exact Hmw1.
           ++ split; [intros E; exfalso; exact (Hs0 E)| exact (proj2 Hfresh1)].
           ++ exact Hmsg1.
           ++ exact Hout1.
           ++ intros _. exists 0. reflexivity.
           ++ intros _ _. change (in_off g2) with 0. change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + 1).
              change (g_size g2) with (g_size g1). clear - Hlt. lia.
           ++ intros _. reflexivity.
           ++ exists 0. reflexivity.
           ++ exact Hsw1.
      * exact Hfc.
      * rewrite EUSP. exact HA2.
    + (* no room: the slow path *)
      assert (Ha0 : s_ain (g_strm g1) <> 0) by (clear - Hge Hs0 Hsize; lia).
      destruct (Eni Ha0) as [Eni0 Esrc0].
      assert (Hrm' : s_ain (g_strm g1) <= g_size g1).
      { specialize (Hrm Ha0). unfold in_off in Hrm. rewrite Esrc0 in Hrm. lia. }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
      { intros ms <-. eapply (gzputc_wfull RT AF A) with (hv := s_ain (g_strm g1));
          [exact HAp0| exact HA8| ul| exact ART1| exact INA| exact Hhead| lia| exact Hzs| lia| lia| lia| lia| lia
          | exact MI1]. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σc _ _ c2 HA2x)
        as (ms2 & (a0x & a1x & a2x & a3x & a4x & a5x & a6x & a7x & ->) & HA2). clear HA2x.
      exact (gpc_slow CP cv Σ Σc c s st m mm usp lo sp1 fA g0 g1 PMc mo0 c2 ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11 ra' t0 t1 t2 a0x a1x a2x a3x a4x a5x a6x a7x t3 t4 t5 t6 F fc Hfd Hms Hcv USP0 USPT Henv HART Hcall LOU
               Hlo Hceil Hfk Hcr Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 HW0 Hfc HA2).
Qed.

(** gz_zero's result keeps [w_okA] of the entry handle (GzBW/PGzflushB's [fl_wok_zero]). *)
(** 1.4: gz_zero's handle keeps [w_okA] (PGzflushB's [fl_wok_zero], word for word). *)
Lemma gpc_wok_zero : forall (g0 g g1 : G), w_okA g0 g -> g_skip g <> 0 -> gz_ok g ->
  fresh_ok g1 -> msg_ok g1 -> out_ok g1 -> w_back g g1 ->
  gz_used g1 <= x_pos (g_x g) + g_skip g -> x_pos (g_x g) <= x_pos (g_x g1) ->
  s_ain (g_strm g1) = 0 -> w_okA g0 g1.
Proof.
  intros g0 g g1 Hw Hsk Hgok Hfr Hmsg Hout Hwb Hu Hx Hs0.
  pose proof (gz_ok_seek g Hgok) as Es. replace (g_skip g =? 0) with false in Es by (symmetry; apply Z.eqb_neq; exact Hsk).
  assert (Ug : gz_used g = x_pos (g_x g) + g_skip g) by (unfold gz_used; rewrite Es; reflexivity).
  pose proof Hw as (_ & _ & _ & _ & Hu0 & _).
  eapply (w_ok_backA g0 g g1); [exact Hw | exact Hfr | exact Hmsg | exact Hout | exact Hwb | lia | exact Hx
                               | exact (fun _ H => False_ind _ (H Hs0))].
Qed.

(** A pending skip (1.4), from gz_error's return (GPC_RAE) with gz_error's handle [g1]: gz_zero(state) with the client
    [cl_push c (fA, 0)] (its frame law keeps the local byte's shadow); on -1 the release and gzputc's return, on 0 the
    test on size ([gpc_from494]) with gz_zero's handle.  The credit: gzputc's [cr_flusho] for [g1] (gz_error changes
    none of its terms) and [C]; gz_zero costs gz_init's part and the potential (the skip is counted, gz_ok's seek
    law), and gives back its result's potential. *)
Lemma gpc_seek : forall (CP cv : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (usp lo sp1 fA : Z)
    (g0 g1 : G) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc -> in_int cv -> 0 <= usp -> usp + 16 <= USTACK_TOP ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) (wz usp) tp lo -> ART RT Σ m ->
  call_ok RT Σ m (wz usp) lo -> lo + 112 + RT_STACK <= usp -> lo <= usp - stack_of FGzputc ->
  usp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzputc <= FRAMES_MAX)%nat -> CP <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzputc) <= LIVE_MAX -> gz_room (Some g0) 1 ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  (sp1 = usp - 96 \/ sp1 = usp - 112) -> sp1 mod 32 = 0 ->
  GPI CP Σ Σc c s st m mm usp lo sp1 fA tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 ->
  rt_credit RT Σ - CP + cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g1) + C <= rt_credit RT Σc ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGz_error)%nat ->
  g_skip g1 <> 0 ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR ra' (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz fA) (wz cv)
                 (wz (addr (g_self g0))) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz GPC_RAE) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gz_zero gops gfuel g1)
       (fun x => let '(g2, r1) := x in
                 if r1 =? -1 then gret gops (Some g2, -1)
                 else match gpc_fast g2 cv with
                      | Some g3 => gret gops (Some g3, Z.land cv 255)
                      | None => gbind gops (gz_write gops gfuel g2 [Z.land cv 255] 1)
                                  (fun y => let '(g3, put) := y in
                                            gret gops (Some g3, if put =? 1 then Z.land cv 255 else -1))
                      end)) st
    (gpc_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP cv Σ Σc c s st m mm usp lo sp1 fA g0 g1 PMc mo0 cf ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfd Hms Hcv USP0 USPT Henv HART Hcall LOU Hlo Hceil Hfk Hcr
    Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 HW CRs LVs Hsk Hfc HA.
  destruct HW as ((Henv1 & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & Eself1 & ART1 & MI1 & FRS1 & SP1 & VS1
                  & _ & _ & LK1 & STK1 & (j0 & jg & SL1 & GAP1) & SAV1 & SHB1 & Hwok1 & Hwr1 & Hszo1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  rewrite EUSP in LRT, USPH, USP16, ST0.
  assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
  assert (LOW1 : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Hsh0 : 0 <= fA ≫ 3) by (rewrite E3; apply Z.div_pos; lia).
  assert (INF : In (fA, 0%nat) (rt_frames RT Σc)) by (rewrite FRS1; left; reflexivity).
  pose proof (af_frames_range RT AF Σc mm fA 0 ART1 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
  pose proof Hwok1 as (Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1).
  assert (Hmw : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  destruct (Hwa1 Hmw) as (Hfresh1 & Hroom1 & _ & Hmsg1 & Hout1 & Hflat1).
  pose proof (proj2 (proj2 (proj2 Hres))) as Hcri.
  set (A := addr (g_self g0)) in *.
  rewrite Eself1 in Hgzf1.
  pose proof Hgzf1 as Hgzf1'. destruct Hgzf1' as [[_ Hrel1] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
    rewrite Eself1 in X. exact X. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  rewrite Eself1 in HA8.
  pose proof Hrel1 as Hrel1'.
  destruct Hrel1' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as Hfs. destruct Hfs as (_ & _ & _ & _ & _ & Hfskip & _). subst skip.
  rewrite Hmw in Hhead.
  (* the walk to gz_zero's entry (no store at 1.4: gz_zero(state) clears the skip itself) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
  { intros ms <-. eapply (gzputc_wtozeroE RT AF A);
      [exact HAp0| exact HA8| ul| exact ART1| exact INA| exact Hhead| exact Hsk| | exact MI1].
    unfold POS_MAX, in_int in *. lia. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a1x & ->) & HA2). clear HA2x.
  (* gz_zero's client: at sp1, the fake frame pushed *)
  assert (HenvS : env c st mm (owned (Some g1)) (wz sp1) tp lo).
  { apply (Lpush c st mm mm (owned (Some g1)) (wz usp) (wz sp1) tp lo Henv1);
      [rewrite ESP1, EUSP; destruct HSP; subst sp1; ul| apply munch_refl| apply wmono_refl| exact MI1]. }
  set (c' := cl_push c (fA, 0%nat)).
  assert (HenvC : env_A addr env cl_live cl_frames RT Σc c' st mm (owned (Some g1)) (wz sp1) tp lo).
  { split; [| split; [exact Htp1| split; [exact Hlive1| split; [| split]]]].
    - apply (Hpush_env c (fA, 0%nat) st mm (owned (Some g1)) (wz sp1) tp lo HenvS);
        [cbn [fst snd]; change (fs_size 0) with 64; lia| |
         cbn [fst]; exact (proj2 (af_frames_align RT AF Σc mm fA 0 ART1 INF))].
      apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as (pn & <- & Hpn).
      cbn [fst snd]. change (fs_size 0) with 64. rewrite Forall_forall in Hlive1. destruct (FRA _ _ (Hlive1 pn Hpn)); lia.
    - unfold c'. rewrite Hpush_live. exact Hcl1.
    - unfold c'. rewrite Hpush_frames. intros y [<-|Hy]; [exact INF| exact (Hcf1 y Hy)].
    - unfold c'. rewrite Hpush_live. exact Hbd1. }
  assert (Hin_c' : In (fA, 0%nat) (cl_frames c')) by (unfold c'; rewrite Hpush_frames; left; reflexivity).
  (* the credit: the skip is counted (gz_ok's seek law), so gz_zero costs gz_init's part and the potential *)
  pose proof (gz_ok_seek g1 Hgok1) as Esk.
  replace (g_skip g1 =? 0) with false in Esk by (symmetry; apply Z.eqb_neq; exact Hsk).
  assert (Hskp : gz_skp g1 = g_skip g1) by (unfold gz_skp; rewrite Esk; reflexivity).
  pose proof (cr_zeroa_counted C KC phi PHI0 (cr_of FGz_init) g1 Hskp) as Ezc.
  rewrite (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g1 Hmw) in CRs. unfold cr_flusha in CRs.
  pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g1 Hcri) as Hal1.
  pose proof (gz_Phi_nonneg C KC phi HC HKC Hphi g1 ltac:(gz_ok_parts Hgok1; lia) ltac:(gz_ok_parts Hgok1; lia)) as HPh1.
  assert (Hrm : x_pos (g_x g1) + g_skip g1 <= POS_MAX).
  { pose proof (Hroom g0 eq_refl) as Hr. unfold gz_used in Hu1. rewrite Esk in Hu1. change (1 =? 0) with false in Hu1.
    cbv iota in Hu1. clear - Hr Hu1. destruct (g_seek g0 =? 0); lia. }
  assert (Hsk0 : 0 < g_skip g1 < 2 ^ 63) by (unfold POS_MAX, in_int in *; lia).
  pose proof (Hzero g1 A Hsk0 Hmw Hrm Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1) as HZ.
  rewrite Hpcz in HZ.
  rewrite gbind_mbind.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact HZ.
  - exact HenvC.
  - split; [split; [exact Hgzf1| reflexivity]|]. split; [exact Hwr1| exact Hec1].
  - constructor.
  - rewrite ESP1. destruct Hstk as (_ & HSz & _). destruct HSP; subst sp1; lia.
  - rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 Hms).
  - exact ART1.
  - unfold call_ok. rewrite ESP1. split; [exact STK1|]. split; [exact LOW1|].
    split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|]. clear - SP32. Z.div_mod_to_equations. lia.
  - rewrite ESP1, (rt_ceil_vsh RT Σ Σc VS1). destruct HSP; subst sp1; lia.
  - rewrite FRS1. cbn [length]. destruct Hres as (Hfz & _). lia.
  - clear - Ezc CRs Hcr Hal1 HPh1 HC HKC. lia.
  - destruct Hres as (_ & _ & Hlv & _). lia.
  - exact HA2.
  - intros [g2 r1] st' cf' (Σ3 & HC3 & FRS3 & CR3 & SP3 & VS3 & LV3 & LK3).
    cbv beta in CR3. unfold cr_back in CR3. cbn [fst] in CR3.
    destruct (asta_eq RT Σ3 _ _ cf' HC3) as (ms3 & (Hpost & Haft) & HC3').
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FF3 & fc3 & m6 &
                       -> & Hfc3 & (Henv6 & Htp6 & Hlive6 & Hcl6 & Hcf6 & Hbd6) & Hfr6 & Hkp6 & HR6).
    destruct Haft as (ART6 & MI6 & STK6). rewrite ESP1 in STK6. cbn [ms_mem fst snd] in *.
    destruct HR6 as (((Ea0 & Hgzf6) & Hfresh6 & Hmsg6 & Hout6) & Hwb6 & Hu6 & Hr1 & _ & Hx6 & _ & Hsz6 & _ & _ & Hai6
                     & Hsz06 & Hec6).
    replace (ret_pc (wz GPC_RAZ)) with (wz GPC_RAZ) in HC3'
      by (symmetry; apply ret_pc_even; unfold GPC_RAZ; lia).
    pose proof (gpc_wok_zero g0 g1 g2 Hwok1 Hsk Hgok1 Hfresh6 Hmsg6 Hout6 Hwb6 Hu6 Hx6 Hai6) as Hw2.
    destruct Hwb6 as (Emd3 & Efd3 & Hsr3 & _). destruct (Hsr3 Hsrc1 Hroom1) as [Hsrc3 Hroom3].
    (* back in gzputc: its frame from sp1 kept; the env at the entry's sp, for the client c *)
    assert (AGF : forall a0 cs, rw_cells bsegs mm a0 cs -> sp1 <= a0 -> rw_cells bsegs m6 a0 cs).
    { intros a0' cs Hc Ha. apply (rw_cells_agree_nw bsegs mm m6 _ _ Hc). intros y1 Hy1.
      apply (Labove c' st st' mm m6 (wz sp1) ERRNO_IV y1 Hfr6); [rewrite ESP1; lia|].
      unfold ERRNO_IV. cbn [outside]. split; [| exact I]. destruct HSP; subst sp1; unfold TP_A; ul. }
    pose proof (AGF _ _ SL1 ltac:(lia)) as SL6.
    pose proof (AGF _ _ GAP1 ltac:(destruct HSP; subst sp1; lia)) as GAP6.
    pose proof (AGF _ _ SAV1 ltac:(destruct HSP; subst sp1; lia)) as SAV6.
    assert (STKF6 : stk bsegs m6 sp1 (usp + -72)).
    { apply (stk_merge bsegs m6 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
      - pose proof (stk_of_rw_cells bsegs _ _ _ SL6) as S. cbn [cells_size csize Nat.add] in S. exact S.
      - pose proof (stk_of_rw_cells bsegs _ _ _ GAP6) as S. cbn [cells_size csize] in S.
        rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
        replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
    assert (STK6' : stk bsegs m6 lo (usp + -72))
      by (apply (stk_merge bsegs m6 lo sp1 (usp + -72)); [exact STK6| exact STKF6| destruct HSP; subst sp1; ul]).
    assert (STK6s : stk bsegs m6 sp1 usp).
    { apply (stk_merge bsegs m6 sp1 (usp + -72) usp); [exact STKF6| | destruct HSP; subst sp1; lia].
      pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
      replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    pose proof (Lpop c st' m6 (owned (Some g2)) (wz usp) (wz sp1) tp lo s m (owned (Some g0))
                  (Hpop_env c (fA, 0%nat) st' m6 _ _ tp lo Henv6) (proj1 Henv)
                  ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1, EUSP; exact STK6s)) as Henv7.
    assert (Henv7A : env_A addr env cl_live cl_frames RT Σ3 c st' m6 (owned (Some g2)) (wz usp) tp lo).
    { split; [exact Henv7| split; [exact Htp6| split; [exact Hlive6| split; [| split]]]].
      - unfold c' in Hcl6. rewrite Hpush_live in Hcl6. exact Hcl6.
      - intros y Hy. apply Hcf6. unfold c'. rewrite Hpush_frames. right. exact Hy.
      - unfold c' in Hbd6. rewrite Hpush_live in Hbd6. exact Hbd6. }
    pose proof (Hpop_frame c (fA, 0%nat) _ _ _ _ _ _ Hfr6) as Hfr6c.
    assert (Hfr7 : frame c s st' m m6 (wz usp) ERRNO_IV).
    { apply (Ltrans _ _ _ _ _ _ _ _ _ Hfr1).
      exact (Lmono _ _ _ _ _ (wz usp) _ ERRNO_IV ERRNO_IV Hfr6c
               ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) (fun x H => H)). }
    (* the local byte's shadow, kept by gz_zero's frame law (the fake frame is the client's) *)
    assert (SHB6 : bytes_at bsegs m6 (fA ≫ 3 + 2147450880 + 4) [Z_to_bv 8 1]).
    { eapply bytes_at_agree; [exact SHB1|]. intros a Ha. cbn [length Z.of_nat] in Ha.
      apply (Hkeptf c' st st' mm m6 (wz sp1) ERRNO_IV fA 0 a Hfr6 Hin_c').
      - right. split; [lia|]. change (fs_size 0) with 64. rewrite (shad_add fA 64) by lia. change (64 / 8) with 8.
        unfold shad, SHB. rewrite <- E3. clear - Ha. lia.
      - unfold ERRNO_IV. cbn [outside]. split; [| exact I]. clear - Ha Hsh0. unfold TP_A. lia. }
    assert (INF3 : In (fA, 0%nat) (rt_frames RT Σ3)) by (rewrite FRS3; exact INF).
    (* gz_zero's return: -1 to the release, 0 to the test on size *)
    cbv beta iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ3 _ _ cf' HC3')).
    { intros ms <-. rewrite Ea0.
      exact (gzputc_wzret r1 (wz GPC_RAZ) (wz sp1) gp tp u0 u1 u2 (wz usp) (wz sp1) b1 b2 b3 b4 b5 b6 b7 (wz fA) (wz cv)
               (wz A) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 u3 u4 u5 u6 FF3 fc3 m6 Hr1). }
    intros c7 HA7x. destruct (ASTA_unpack RT Σ3 _ _ c7 HA7x) as (ms7 & (a1y & ->) & HA7). clear HA7x.
    destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
    + (* gz_zero failed: -1 *)
      subst r1. change (-1 =? -1) with true in HA7 |- *. cbv iota in HA7 |- *.
      rewrite gret_mret. unfold gpc_Q.
      destruct (af_frames_wr RT AF Σ3 m6 fA 0 ART6 INF3) as [Wf6 Ws6]. change (fs_size 0) with 64 in Wf6, Ws6.
      change (64 - 8) with 56 in Wf6. change (64 / 8) with 8 in Ws6.
      unfold shad, SHB in Ws6. rewrite <- E3 in Ws6.
      destruct (wr_at_rw_CB m6 fA 8 (wr_at_sub m6 fA 56 fA 8 Wf6 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh6 & HD6).
      destruct (wr_at_rw_CB m6 (fA ≫ 3 + 2147450880) 8 Ws6 ltac:(lia)) as (js6 & SH6).
      change (Z.to_nat 8) with 8%nat in HD6, SH6.
      eapply (gpc_finish CP (fun r => cr_backo C KC phi (fst r)) (lv_of FGzputc) (fun r0 q0 n0 w0 => rapi (Some g0) 1 A r0 q0 n0 w0 /\ sz_keep (Some g0) (fst r0) /\ errno_cellA n0) (Some g0)
                (Some g2, -1) s st' c Σ Σ3 (fun _ => True) (cfg_model cf') m m6 fA lo)
        with (v := wz (-1)).
      * exact fdfs_only_true.
      * exact mat_stable_true.
      * exact Henv.
      * exact HART.
      * exact Hcall.
      * rewrite EUSP. exact LOU.
      * rewrite FRS3, FRS1. reflexivity.
      * rewrite SP3. exact SP1.
      * rewrite VS3. exact VS1.
      * cbv beta. cbn [fst]. erewrite cr_backo_write by exact (eq_trans Emd3 Hmw).
        unfold cr_back. clear - CR3 CRs Ezc Hal1 HC HKC. lia.
      * destruct Hres as (_ & _ & Hlv & _). lia.
      * exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK3).
      * exact F0.
      * exact F64.
      * exact FLO.
      * exact FPL.
      * rewrite EUSP. exact FRESH.
      * exact ART6.
      * exact MI6.
      * exact Henv7A.
      * exact Hfr7.
      * exact Hec6.
      * rewrite EUSP. exact STK6'.
      * rewrite EUSP. exact SAV6.
      * exact HD6.
      * exact SH6.
      * intros m' K' WM' Hec'. cbn [fst snd].
        split; [| split; [intros _; exact (sz_keep_of g1 g2 Emd3 Hsz6 Hsz06 Hx6 Hszo1)| exact Hec']].
        unfold res_api, res_file. cbn [fst snd].
        split; [split; [rewrite gzw_wz; reflexivity|
                        exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st' st' m6 m' _ g2
                                 Hgzf6 Hsrc3 K')]|].
        split; [clear; lia|].
        split; [| exact (proj1 Hw2)].
        destruct Hw2 as (_ & Emd & _ & Efd & Hu & Hx).
        split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
        split; [exact Emd|]. split; [exact Efd|]. clear - Hu Hx. lia.
      * exact Hfc3.
      * rewrite EUSP. exact HA7.
    + (* gz_zero done: the test on size, with gz_zero's handle *)
      assert (E0 : r1 = 0) by (destruct Hr1; [assumption| contradiction]).
      subst r1. change (0 =? -1) with false in HA7 |- *. cbv iota in HA7 |- *.
      pose proof Hgzf6 as Hgzf6'. destruct Hgzf6' as [[Hfile6 _] _].
      assert (Hal2 : cr_alloc C PHI0 (cr_of FGz_init) g2 <= cr_alloc C PHI0 (cr_of FGz_init) g1)
        by (apply (cr_alloc_le C PHI0 HC HPHI0); [exact Hcri| exact Hsz6]).
      assert (GPI3 : GPI CP Σ Σ3 c s st' m m6 usp lo sp1 fA tp g0 g2 ra s0 s1 s2 s3 s4 s5 s6 s7).
      { split; [exact Henv7A|]. split; [exact Hfr7|].
        split; [rewrite <- Hfile6; exact Hgzf6|]. split; [rewrite <- Hfile6; reflexivity|].
        split; [exact ART6|]. split; [exact MI6|].
        split; [rewrite FRS3; exact FRS1|]. split; [rewrite SP3; exact SP1|]. split; [rewrite VS3; exact VS1|].
        split.
        { unfold cr_bytesa, cr_bytes. clear - CR3 CRs Ezc Hal1 Hal2. lia. }
        split; [clear - LVs LV3; lia|].
        split; [exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK3)|].
        split; [exact STK6|].
        split; [exists j0, jg; split; [exact SL6| exact GAP6]|].
        split; [exact SAV6|]. split; [exact SHB6|]. split; [exact Hw2|].
        split; [rewrite Efd3; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr6c Hwr1)|].
        split; [exact (sz_keep_of g1 g2 Emd3 Hsz6 Hsz06 Hx6 Hszo1)| exact Hec6]. }
      exact (gpc_from494 CP cv Σ Σ3 c s st' m m6 usp lo sp1 fA g0 g2 (fun _ => True) (cfg_model cf') c7
               ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz GPC_RAZ) u0 u1 u2 (wz (-1)) a1y b2 b3 b4 b5 b6 b7
               u3 u4 u5 u6 FF3 fc3 fdfs_only_true mat_stable_true Hcv USP0 USPT Henv HART Hcall LOU Hlo Hceil Hfk Hcr
               Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 GPI3 Hfc3 HA7).
Qed.

(** 1.4: gz_error(state, Z_OK, NULL)'s helpers (GzBW/PGzputsB's [ps_*], word for word): what gzputc hands
    gz_error besides the state block and its message ([HERR]'s [Orest]), and the handle gz_error gives back. *)
Definition gpe_orest (g : G) : list (ptr * Z) :=
  (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

Lemma gpe_owned_perm : forall g : G,
  Permutation (owned (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ gpe_orest g).
Proof.
  intros g. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, gpe_orest, msg_allocs.
  apply perm_skip. destruct (g_msg g) as [[p bs]|]; cbn [app]; [|reflexivity].
  set (A := if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g)).
  set (pa := (fst (g_path g), zlen (snd (g_path g)) + 1)). set (Zl := z_allocs dblocks iblocks g).
  symmetry. replace (A ++ pa :: (p, zlen bs + 1) :: Zl) with ((A ++ [pa]) ++ (p, zlen bs + 1) :: Zl)
    by (rewrite <- app_assoc; reflexivity).
  apply Permutation_cons_app. rewrite <- app_assoc. reflexivity.
Qed.

Lemma gpe_orest_len : forall g : G, (forall i, s_z (g_strm g) = ZInf i -> (length (iblocks i) <= 6)%nat) ->
  (length (gpe_orest g) <= 9)%nat.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzputcOkB ()) [] "#%GCp%1p%2p%3p%4p%5p'2g03KSp,3ptrp,2DSp,2ISO3!s,$g005US10g03LfS11!sG-2S12g03N9S13!s=,g03OIS14!sv3f1O4O3S15g03P\S16!sA-0O3S17O3g03@HS18g017;S19g017[!so%g00<3S1:O2S1;p,7iblocksf1O1O2g00a4S1<Q!s%1g00aSS1=O1!s$,S1>O2S1?pB1000i201ipB1120g01nlS1@g018;S1Ag03@bS1BQ19Q1;g011`S1Cg00cjS1DQ1;O1S1Eg03QoS1Fg03RLS1G!ul7g00VQS1H!tv$cJS1I!sd&Jg02NZS1K!t/$0<QS1L!sg%Q!t$$S_S1M!uu'3U1S1N!vt82g00\`S1O!tw%FcS1P!sn':f0g038LS1QQ1:g03VBS1R!sD'!sv52O4O2O2O4Q1JO3Q1Ji211xi221pn10112100021012200Q!t~-Q!ty-WUS1S!ty9Q!tt$Q!to0Q!tj$Q!te,S!teE!t[5O3n010!s#$20001S1TO2!x+%!tC5g03Xg!s4'DQ1:O1g03YD!u'7S1UO3g00C5S1VQ!vf'ZW!se1Q1UO3!wQ$D2S1Wg001VS1XO1!u+%!|G-!vK$5Q1Jp,7d!{,&0O1!{;-0O1i231dn20!u\'300101231012!|=$YO2O2S1ZQ1AQ18f0!{_->!{Q'[O2i241npB0124!tC$2g00[?S1\Q12f0O2Q10Q12Q!}x/Q!}s62O4O3f0O3!u@2!scH4!sc'!s[-f2Q17O3Q!}@'!};%Q18Q!}%'Q1C!vH$FQ!|e66O4Q1HO2Q1JQ!|N$!zI8!{G76O4O2S1]!zGH!se57O4S1^!zJCS1_!t_:S!t_9!{}Z!t\$`!t\EaO3S1b!|-1O2!yC$!w1%!z]1f2!z\B!zW<2O!s~$!z7$52H!#6Z$5i261E!s1$6f1!yKJ3O4O3g03[4!s;,O2S1c!y]0Q1c!y^9!yL85!yL+C!s%$!z'3f0!yfC^!wqJ!yO58!#4pD!tB:`O2S1d!y8Z8O4S1e!#6:R!y20JO2S1fO1S1g!xJ&f0Q1]!t|+O1!u/-!vq%=!se$=O1O2S1h!sZ$S1if0!sL'!{u>9O4S1jO2S1k!t09!sm+g02eoS1lQ1ig00NJS1mQ1VQ1HQ1WQ!#6x$S1nQ1Wg00=_S1og0011S1pQ1p!sF%!#5}%qO2S1rg01;iS1sQ1A!vs$8g01;IS1tQ1mg03CkS1uQ1hQ1ng02I:S1v!sP$A!sV':Q1:g02KLS1wQ1t!s%'Vg03DMS1x!v4$HQ1\!sQ$HO2S1y!vE'!u$'!sD'!u6,zOBS1{Q1[Q1q!sD'!t~$|O<g016<S1}!w<%p,5fk_ofg03A9S1~O1!wK-20!sE-BRS21!}_%!vP%t!sC'Q1~!v1$22!tR-23!sH/!s`$1S24O2S25Q!vN-!ue$mQ1uQ20Q23Q!v?7Q!v:1Q1x!tI0Q22!u[&22!zB&!v<0zOB!tW0Q24!sV'!t^$6O<p,5Hfk_eO4S27Q25Q1}g00>DS28!vF4E0S29!vF1:!u_12S2;Q!s`6FIS2<!s`1=!s`4>!s`+!sc%lv!u^'!s3+29!sQ%?!s8,<!s8%@!s8,!su&A!v|$Hp,5cr!tT%Gb!s@%BO2S2CO2S2DO2!tC$!xF3!t6$1S2E!xF/F!vT&G!sY9<!sY%!|]/2I!sY&J!sY-!s\&!uT,O1S2K!s;/!tL'LO2S2M!s@0!t3&NO2S2O!s@0!y~&PO2S2QQ!uZ%RO2S2SO2S2Tg02H3S2UQ2;Q2DQ2GQ2S!zL::Q2F!zLS!y-$2E!yt'E!zLK26O<Q2UQ2>Q2CQ2JQ2R!td:=Q2I!tdT<O1Q2!#3K&2H!tdTAQ2BQ!vm$!td:@Q2O!tdJQ2?Q2M!u9M!y7,Q2K!u9'KO2!y=0Q2L!sA'LO2OB!y@0Q2N!sC'N!sC1!u^$P!sC'PO2O<g03I;!ue$BQ1\p-0!yZ$Q10!s1%Q2BO3eO3O6O6O6p,4HresO4S2VQ2Tg01=0S2W!zf4X!}:%!tN$S2YQ!sI$!|>1Z!sI'HO2S2[Q!sl/!{:&\!sI'!{C$]!sI0!|9&^!sI'!|B$_!t70!sl&`!sI'!}H$a!sI0!sl&b!sI'EO2S2c!t7/!}_'d!sI'KO2S2e!sl/!sI'f!sI'2O2S2gQ1Ig00]@S2hO1Q1DQ2hO1g00eFS2i!#Ma%0edS2j!s3'iTS2kg00ffS2l!s;'gQS2mg00h0S2nQ2ng00hPS2og00j8S2pQ1:g00m0S2q!s1%jcS2r!ys$!vx$sQ!s4&!#4L+tO3S2ug00nZS2v!sF'qO2S2wO4g00kmS2xO7g010LQ!tY&Q2oO2S2yg010nf0f!#9x$Cg012@S2z!#M9%!s6$`f0f2O2Q2zO3dg013L!t]%f1O3O4S2{i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q1rf0i2:7__arith!s<$:i2;5cstr6!s5$;i2<!s5$5!s5$<i2=!s5$4!s5$=i2>!s5$3!s5$>i2?!s5$2!s5$?i2@!s5$1!s5$@i2A!s5$0!s5$Ai2B4cstr!s4$Bi2C5Hres!sC%Ci2D6Hfk_e!s6%DO4Q1ieS2|i2E2p0pB012Ef0O1Q2|i2F1o!#E+$F0002111220!tC%F!sP$2!sP$1d!#CYAQ2|!sU-2|!sz;!s>;!#<\&fQ!#F&'eQ1@Q1A!#I`,_O!#Um'aO2O2!sD$8Q1B!#SK%=O!#L2&!#S>&!#Fj?!s~+!#I3+f0!#JCY9O4S2}!#H|C2!tA5!#Gz,e!#KjIj!t6E!#9V+!#Ip'!sd'k!v2H!tU42!u|F;!#MA$S2~!tl&!ug7!w&J!#K#4<O4S30!ur-S31!uuUl!ua-!#<p&!#D:'3!s^-S33!sa$!#Ad,!#=@&!#4g'34!s3/5!#4a$36!#=9833Q35!#=9J32Q34!sSK!#?14!#?D7S37!s>8!#Kk&|O<Q!#HI$2VQ2TQ2XQ2YQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ1IQ!#9P-Q!#9K%Q!#9F%Q2k!#7a+mQ2n!s%$oQ2pQ1:Q2q!s+-tQ2tO3S38!s-$Q2vQ2wO4Q2xO7Q2yQ2{pB2127!s+$8!s+$9Q36f!#5H$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$DO4!{qE3!{qF<!{q&39!{q331!z^6e!#7=,!za8=O2S3:!z\/;!z\;HO2S3<!zW/=!zW&>!zW:;Q3=!zWL:Q3<!zW_!#SS$yOBS3?!zM~!zMrsO3S3@!zMO>!zM~!zM01!zMF:O4S3A!zP%B!zP-f!zH5!#=9&1!#>MT!tx+f!#8Em!u1$C!#8E/D!#8E]h!|R/E!|R0n!|B/F!|B&G!|B:EQ3!#QRJ!#\k$Q1{!{U~!{Uiu!{GOG!{Gt!yM'3D!#5y;2!#5y4=!#5t%H!xH/I!#5t2H!#5o%J!xS/K!xS&L!xS:IQ3K!#5oKHQ3J!y$L!#5\%!#5e/M!#5e~!#5ems!#5e%N!yDOL!yDwfO2S3O!#4pJ!s>;!#4[&bO2S3Pg03\GS3Q!s9$_Q1aO3O6!tE&3P!#Kf,i2G1bn0112G010201!sv&G!zg$5!s+$!$%c$!#pHI5O4O3S3Rg03\fS3S!sA-0O3!#pM0!sD02O3!#p[6p,6Hdblenf2O1!u8$9Q1;!#r},!#rS%>O2!#q-98!#q-%S3T!#q1[3AO!#LE8!#JD'!#pbM3CO2S3U!#9AY;O4S3V!#pbTS3W!yz$!v]25O1O2O1S3X!#9e'!tx,2}O2S3Y!#;o>=!s{76!#4H$ZO1S3[O2S3\!#q<$3]!#q<430O2S3^!t2T9!u/'_!#;n<!s_8:!tk%`O1S3aO2S3b!tk&c!#6h&H!s+$tQ!sJ%d!#6k-eO2S3fQ1qO2!#6m9bQ3f!#6@S3aQ3eg02JgS3g!s^1<!sX':Q1Vf0!t[,!}R$1S3hg03?dS3iQ3`Q3d!#be%3dO2S3jO<S3k!#6~0!#qi$3`!|B&mQ!uX&pQ1o!t%%1O1S3lO2S3m!u[:!t7$3jQ1>Q3l!t@'!sX$nO<f7O4S3oQ3m!#8:TW!wu4C!w?%pO1S3q!#aB%1tQ!s7%rO2S3s!#8q0:!#8t2g00dhQ1:f!so$tQ!#aQ+fBS3u!#9$8!#9?=g00lM!t6$XO2S3vQ!#`|'3l!}L$2xO7S3wg00G5S3xQ2n!#:9Is!s/&3v!#PJ%y!#:91O8!#:;:i2H4__x1!y+$HS3z!to$mf0!w^&{!{C/f!#UV/|O2!{7$!#6u,HS3}f0!x_$!wU2G!},%f<O2S3~!tJ$:i2I5cstr!t_%I!s+$!#;cYi2J2H!#<S$JO4Q3c!#Pc8!~788!uE$40O1S4!s0$!~v%S43!~73!sJ%!#XF-45O2S46!~7>42Q46!~7T41Q45Q!~2;3hQ3iQ40Q4!#y@&44O2S47O<S48!}m740!}m+44!xI%49!u#:!s}$47!}[&!}P$5O4S4:Q49!}PgA!vX%;O1S4<!}P,4;!s>%=!}M03zQ!yi;E!yi-4!y<%:!y`e!yZ+43eS4?!#gGE3U!#9{S7!#9{%4@!#9{24?!#Ia03]!#9T3ZO1S4A!zC/BO2S4C!#9T>\Q4C!#9TT[Q4B!zCB3ZQ4A!zC'AO2S4DO<S4E!#927Z!zC,A!zC&F!u#:!s}$4D!zC/3O4S4GQ4F!zCg?!vX%HO1S4I!zC-H!s>%J!zC83r!z'%K!z't3]e!#mM]!yw54!yw'LO!#mh:!#E9,3Y!#E'7!#X|'!$<O84MO!#lB7kQ!#WK9S4NO2O2S4O!tX$8!#n|$!#Dp'!#nw%!#Df@!#nwL!#b\'!#nMU3VO2Q!#k$=S4PQ3[!}r3!#Ed@!#mu`>!$<8/O!#mrn?!t%0S4Q!um>RQ!#G^=32Q3aO2S4S!#W#-34Q3eO2S4T!#;l>SQ4T!#m6P37!#F}$Q!#F#2!#DqX3qQ!#D@CQ!#D4+Q!#D/93wQ!#C@M38Q!#C2M!#C&%4U!sa${!v~-!#Bi74VQ!#BH&!s+$!#4Xh!{4D!#m8F?!{494Q!y|%W!y^$!#^8,!#CN13:Q!#C0$X!z#0<Q!#Bm$Y!z#?XQ4Y!#l^P3?!#Bm%!#B92!#AHX4<Q!#@r1!z#~!z#+@!z#WZ!z#1<!z#;[Q!#B^u!z#D!#ljF=!z#4fO2S4\!yV$!#^p@!#ChK!#lbq!u%1S4]!#75=^Q!#Dp4!#l]-!|4%_!|4/1n!|4&`!|4?_Q4`!#lPS!|4~!|4~!|4-2u!|4Wa!|401n!|4;b!|4~!zB-4]!y2%c!{J-!#mU63HQ3[O2S4d!#6C/JQ!#Jm$e!y5?dQ4e!#m2P3M!#Jm%!#J92!#IHX4IQ!#Hr1!#6C~!#6C&N!y5Wf!y503J!y5;gQ!#Jvu!xY&O!#F++!#m8[K!ys$MQ4NO3O2S4hQ!#m>$!s9&S4i!#mA'4hQ!#K?+!#m<6i2K1H!s1$K!#mG/B0123!$_`$!#l],RQ17!$^?16!#lp0S4j!#ls6!$@g'2Q4j!#vU$!#lw+i!#lw4!#lX1!#ip0i!#ip14k!#6x'Q!#ibMi!#ib/4lO1S4mO2S4n!ss$S4o!#JnI!s|8!#iT&4pO!#iTHi!#iT/4qO1S4rO2S4s!t]&tQ!#V~1!sJ%u!#V~-vO2S4w!#37>sQ4w!#^CTrQ4v!#^CBqQ4u!#V~&uO2S4xO<S4y!#^C7q!#V~+u!#V~%z!u#:!s}$4x!#V~-7O4S4{Q4z!#V~^i!#hm/4|O1S4}Q!#V~+!s7$~O2S50!#^FBi!#e155!|o%!#^Fot!#dzEi!#dz/52O1S53O2S54!y]%55!y]3!sJ%6!y]-57O2S58!y]>54Q58!y]T53Q57!y]B52Q56!y]&56O2S59O<S5:!y]75!#y,&mQ56!y]%5;!u#:!s}$59!#dz25<Q5;!y]g!#dz$5=O1S5>!y],5!$+8$5?!yZK!#dz-5@!yZt55eS5A!#dzpi!#dz15B!#5I25A!#A-04o!#4z3lO1S5C!zC/DO2S5E!#4z>nQ5E!#4zTmQ5D!#4zBlQ5C!zC'CO2S5FO<S5G!#4z7l!zC,C!zC&H!u#:!s}$5F!#dz25IQ5H!zCg!#dz$5JO1S5K!zC-J!s>%L!zC84~!z'%M!z't4o!#dzhi!#dz15NO!#dz0!#cN0!#>N'!#cNF4PQ4mO!#avN4RQ!#=k=32Q4rO2S5O!#IC/4Q4vO2S5P!#6S>OQ5P!#_aS!#=2$!#<V2!#;eX4}Q!#;414UQ4VQ!#:ku!vj&W!vL$!#M2,!#\O4!#:]$Q!vm0<Q!#:B$R!vm?QQ5R!#\OS!#:B$!#9f2!#8uX5>Q!#8G14ZQ4[Q!#7~u!vm&\!vL$!#J}@!#83J4^Q!#7p4!#Wz-!w_%!#h1/1n!w_&!#h1>5SQ5T!#WzS!w_~2gQ4aQ4b!w_~c!w_-!#UZ94mO2S5U!{N0JQ!#;M$V!vm?UQ5V!#UZS!#;M$!#:q2!#:$X5KQ!#9R14fQ4gQ!#9Iu!vL&O!#7[+!#SMT4hQ!#S%0!#9F+!$A?8!#R|70f0O1i2L1g!%3U%L010301111231!#RS&O!$j%$6i2M2g!$/=$M!tG$Z!#:_&!#U&,1TQ1YO3O2!#U#%!s6'!ty%9Q1;g03^9!%Dd$!yb-!te%Lo").
Qed.

Lemma gpe_api_err : forall (g g' : G), api_ok (Some g) -> g_mode g = GZ_WRITE -> err_result g Z_OK g' ->
  g_msg g' = None -> api_ok (Some g').
Proof.
  intros g g' Ha Hmw (h' & e' & mg' & -> & He & Hh) Hm g1 E. injection E as <-.
  cbn in Hm. subst mg'.
  destruct (Ha g eq_refl) as (Hsrc & Hwr & Her).
  destruct (Hwr Hmw) as (F1 & F2 & F3 & _ & F5 & F6 & F7).
  split; [exact Hsrc|]. split.
  - intros _. split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
    split; [intros _; reflexivity|]. split; [exact F5|]. split; [exact F6| exact F7].
  - intros E. cbn in E. rewrite Hmw in E. unfold GZ_WRITE, GZ_READ in E. discriminate E.
Qed.

Lemma gpe_sz_err : forall (g g' : G), err_result g Z_OK g' -> sz_keep (Some g) (Some g').
Proof.
  intros g g' (h' & e' & mg' & -> & _ & _) H g1 E. injection E as <-. exact (H g eq_refl).
Qed.

Lemma gpe_cr_err : forall cri n (g g' : G), err_result g Z_OK g' ->
  cr_bytesa C KC phi PHI0 cri g' n = cr_bytesa C KC phi PHI0 cri g n /\ gz_used g' = gz_used g
  /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_direct g' = g_direct g /\ x_pos (g_x g') = x_pos (g_x g)
  /\ g_strm g' = g_strm g /\ g_self g' = g_self g /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g
  /\ in_off g' = in_off g /\ g_size g' = g_size g /\ g_in g' = g_in g /\ g_out g' = g_out g
  /\ g_path g' = g_path g /\ g_reset g' = g_reset g /\ g_again g' = g_again g.
Proof.
  intros cri n g g' (h' & e' & mg' & -> & _ & _). repeat split.
Qed.

Lemma gpe_flusha_err : forall cri (g g' : G), err_result g Z_OK g' ->
  cr_flusha C KC phi PHI0 cri g' = cr_flusha C KC phi PHI0 cri g.
Proof.
  intros cri g g' (h' & e' & mg' & -> & _ & _). reflexivity.
Qed.

Lemma gpe_fields_err : forall (g g' : G) inp outp nxt start skip ni no how eof past rst ao,
  g_mode g = GZ_WRITE -> err_result g Z_OK g' ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao.
Proof.
  intros g g' inp outp nxt start skip ni no how eof past rst ao Hmw (h' & e' & mg' & -> & _ & _)
         (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  unfold gz_fields, out_live, comp_live in *. cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size
    g_want g_in g_out g_direct g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg
    g_strm g_junk x_have x_next x_pos].
  split; [exact F1|]. split; [exact F2|].
  split; [intros Ho _; apply F3; [exact Ho| rewrite Hmw; unfold GZ_WRITE, GZ_READ; intros E; discriminate E]|].
  split; [exact F4|]. split; [exact F5|]. split; [exact F6|]. split; [exact F7|]. split; [exact F8| exact F9].
Qed.

Lemma gpe_gzf_err : forall (g g' : G) (s' : St) (m m' : mem) nxt inp outp start skip ni no ti to how eof past rst ao
    pad0 pad1 p1 p2,
  rw_cells bsegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> gz_ok g -> g_mode g = GZ_WRITE -> 0 < addr (g_self g) ->
  addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  err_result g Z_OK g' -> g_msg g' = None ->
  keeps bsegs ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gpe_orest g)) m m' ->
  rw_cells bsegs m' (addr (g_self g)) (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  gzh s' m' (addr (g_self g)) (Some g').
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzputcOkB ()) [] "#:&fp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3g03KSp,3ptrp,2DSp,2ISO3S10Q10p,2Stg0000S11g000SS12g0011S13Q!s%1g001VS14O1O1S15O1S16!s2%7O1S18O1O1g00<QS19Q11Q12Q!sG':O1pB1!t4$;Q1;g00<3S1<Q!s%Ig00cjS1=Q1:O1S1>Q!s%'g01K7S1?g00I1S1@fCg00C5S1Ap,4addrg03_ZS1B!uu3fFO4O1g03`mS1CO2g03bDf<g03cWS1D!sO,g03OIS1E!sg83f:f;f4f9f1f0O8O4g03di!sQ3!tY&fGfAf@fBf?f>f=f<f9f8f7f6f5OAg03f>Q1@!sa:p,7dblocksp,7i!s0%fEfHfBfAf>O<g03gP!se83zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7$fFQ!vV+Q!vQ6IO4O1Q1CO2fIf=f<O?g03heg03j=S1F!u2OJO7!wD$kNS1Gg017[S1H!xZ%O2S1IQ1Ig00>DS1Jg00Y0S1Kg00VQS1Lg03Xg!sQ%f0O3O2Q1Kg03ZWS1M!s=,g01>nS1Ng00D2S1O!{#$!zw&PQ1Og00=_S1QQ!s%0!sG$!sK%RO1S1SO1S1TO2S1UO2O2i202ivpB0120Q!ugQKO7O3g03ko!s\3g03mGS1VQ10fLO2!yZ$miS1W!wF4MO4g005US1X!{z$3o@S1Y!sM4NO4g040SO3Q1KQ1L!x@>OO4O1!v`$!xhAP!|;%41hS1ZO2Q1UO2g043!sP5Qg044^S1[fPO6Q1XQ19Q1H!sM%Q1=Q1<O1O2S1\O1S1]g045oS1^!sm5!ua$G5S1_Q!sR%`O3g047AS1aQ1@g00\`S1b!y>$1Fc!#30&!u;?SO4O1S1c!{$$Q1AQ1cQ1Z!w8%48X!sV'!#3=&^9fSO1O3O3fPfOO4Q1?Q1@fP!t0>TO4S1d!vH$9iS1e!y7:fSfOfNfMfLfKfFfEfDfCfAf@O@!tY$;?Q1LQ1LfUfTf3O5Q1JQ!x`&4<aS1f!s}51Cp,2KCp,3phip,4PHI0Q1LfTQ1LO:Q!sYOU!sY$S1gO3!tG/><S1h!ug7Q!s=6UO4S1i!sg-Q!ze6!sb$Y!sb9j!tK1?US1k!sg9k!sg9l!sg1@fS1m!sg9m!sg9n!sg1B;S1og04CMS1p!so7O1Q1oQ!sB6U!z4%q!sv'g04D]!sF,O2S1rQ!#9U5!tk$E!tk9s!ss'!sE%Q1d!zL7!sQ$t!u>1F2S1u!t:9u!sg9v!sg1GES1w!sg9w!sg9x!sg1HXS1y!sg9y!sg9z!sg03RLS1{!sg9{!sg9|!wB-IkS1}!sM%O1g03U1S1~!st9~!st820!t],!so/WUS21!so8!s=6!so$2!so,\g03YDS23!sg93!sg94!vx1K?S25!sg95!sg96O3!sd+LSS27!sd97!sd98O3O2!s$A!~_-g!#44OVQ1LO:!#3H/i!#3p6VO!u{/Q1j!#3Y6!sK3l!#3=6!sK3n!~y7!sK3q!~S:VO4O1!sP,rQ1s!~'7!su-!sB%Q1t!~$7!tE3v!}d7!sK3x!}H7!sK3z!}+7!sK3|!|h7!sK0!{o+Q20!|G7!sS;2!|'7!sS0\Q2!{g8!tr226!{K7!sK&!sH%8!{/7!sH$!{&Ag04MgS29Q1@p,2St!sj3!#C|'!#H9N!#DR7UfS!#?C=W!#9[$VQ10fVO2OBf0!wg'!|gNW!#>PTX!}B5!}?5X!#>H8YO4S2!sb1Y!sb9Y!sb9;!sb0k!sb9k!sb9<!sb0m!sb9m!sb9=!sb0!~C8X!#>4=YO4O1S2>!~b0E!tP9E!tP9?!~y3B!se9B!se9@!u70u!sb9u!sb9A!sb0w!sb9w!sb9B!sb0y!sb9y!sb9C!sb0{!sb9{!sb9D!#3g6!#495X!#=q8!sj$E!#4S71!sj8!s=6!sj$F!#4j/3!sb93!sb9G!#5%/5!sb95!sb9H!#5@+7!s_97!s_9I!#5WB!ta-:!~B7Z!#711;!~'7!sK3!~'8!sK3=!}U7!sK3>!}9:Z!#<r22?!|z7Z!#<r32@!|c7!tE3A!|L7!sK3B!|57!sK3C!{v7!sK3D!{_7Z!#<E9E!{H7!sS;F!{17Z!#<r1G!zr7!tr3H!z[7Z!#<r-I!zD7Z!#<rBQ!#<k~!#<k&YfW!#<k=[!#<k,Z!#<k0h!sS7!s=7\!vM1!|36\!#;O8]O4S2J!sb0k!sb9k!sb9K!sb0m!sb9m!sb9L!sb0!|x8\!#;O=]!#;O$M!}?/!}<6\!#;O8!tP$N!}V2!we6\!#;O8!se$O!u70u!sb9u!sb9P!sb0w!sb9w!sb9Q!sb0y!sb9y!sb9R!sb0{!sb9{!sb9S!~D7!~n6\!#;O8!sj$T!#3071!sj8!s=6!sj$U!#3G/3!sb93!sb9V!#3^/5!sb95!sb9WO!#;O=\!#;O8!s_$X!#44A!t_,J!}\7^!#5d1K!}E7!sK3L!}-7!sK3M!|j:^!#;$3N!|S7^!#;$4O!|<7!tE3P!{}7!sK3Q!{f7!sK3R!{O7!sK3S!{87^!#:S9T!zy7!sS;U!zb7^!#;$1V!zK7!tr3W!z47^!#;$-X!yu7^!#;$@!#:~~!#:~']f[!#:~=_!#:~,^!#:~0Y!sS7!s=7`!#:~1k!sH7!s=7aO4S2Y!sb0m!sb9m!sb9Z!sb0!|:8`!#:B=a!#:B$[!|Y/!|V6`!#:B8!tP$\!|p2!w%6`!#:B8!se$]!u70u!sb9u!sb9^!sb0w!sb9w!sb9_!sb0y!sb9y!sb9`!sb0{!sb9{!sb9a!}^7!~06`!#:B8!sj$b!~J81!sj8!s=6!sj$c!~a03!sb93!sb9d!~x05!sb95!sb9eO!#:B=`!#:B8!s_$f!#3N?!t],Y!|v7b!#4|1Z!|_7!sK3[!|C:b!#9s3\!|+7b!#9s4]!{m7!tE3^!{V7!sK3_!{?7!sK3`!{$7!sK3a!zi7b!#9F9b!zR7!sS;c!z;7b!#9s1d!y|7!tr3e!ye7b!#9s-f!yN7b!#9s>!#9q~!#9q'af_!#9q=c!#9q,b!#9q0k!sS7!s=7d!#9q1m!sH7!s=7eO4S2!#{1-!{T:d!#95=e!#95$h!{s/!{p6d!#958!tP$i!|22!vE6d!#958!se$!#{u-!|F7d!#958!sb$k!sb0w!sb9w!sb9!#|T-!|t7d!#958!sb$m!sb0{!sb9{!sb9n!|x7!}J6d!#958!sj$o!}d81!sj8!s=6!sj$p!}{03!sb93!sb9q!~:05!sb95!sb9rO!#95=d!#958!s_$s!~h>!t[,g!|87f!#4<1h!{t:f!#8f3i!{]7f!#8f4j!{F7!tE3k!{/7!sK3l!zp7!sK3m!zY7!sK3n!zB7f!#899o!z'7!sS;p!yl7f!#8f1q!yU7!tr3r!y>7f!#8f-s!y#7f!#8f<!#8d~!#8d'efc!#8d=g!#8d,f!#8d0m!sS7!s=7h!#8d1!zn8h!#8$=i!#8$$!$/j,!#8$7h!#8$8iO4S2u!{L2!ua6h!#8$8!se$!$0L-!{`7h!#8$8!sb$w!sb0w!sb9w!sb9!$1'-!|67h!#8$8!sb$y!sb0{!sb9{!sb9z!|:7!|d6h!#8$8!sj${!|~81!sj8!s=6!sj$|!}=03!sb93!sb9}!}T05!sb95!sb9~O!#8$=h!#8$8iO4S30!~&<!tY,t!{M:j!#7Y3u!{67j!#7Y4v!zw7j!#4N1w!z`7!sK3!$-+7!sK3y!z27!sK3z!ys7j!#7+9{!y\7!sS;|!yE7j!#7Y1}!y-7!tr3~!xo7j!#7Y,30!xX7j!#7Y:!#7W~!#7W'ifg!#7W=k!#7W,j!#7W0!z38k!#6v=l!zO3!zL6l!#6s8mO4S31!zf2!t}6l!#6s8!se$!$<G,!#6s7l!#6s8!sb$3!sb0w!sb9w!sb9!#:L0y!sb9y!sb95!sb0{!sb9{!sb96!{T7!{~6l!#6s8!sj$7!|@81!sj8!s=6!sj$8!|W03!sb93!sb99!|n05!sb95!sb9:O!#6s=l!#6s8!s_$;!}D:!zv+31!zb7n!#6G332!zK7n!#3<033!z47!sK3!yu8!sK35!y^7!sK36!yG7n!#5r837!y07!sS;8!xq7!sS0\Q39!xZ7!tr3:!xC7n!#6G-;!x+7n!#6G8!#6E~!#6E'mfk!#6E=o!#6E,n!#6E,!#5Z7o!#5Z8p!yv4!t76p!#5W8qO4S3!$;?0u!sb9u!sb9!$;?0w!sb9w!sb9>!sb0y!sb9y!sb9?!sb0{!sb9{!sb9@!zd7!{66p!#5W8!sj$A!sj7!{M6p!#5W8!sj$!$;B,!#5W7p!#5W8!sb$!$;B/!{{6p!#5W8!sb$DO!#5W=p!#5W8!s_$E!|T8!z8/3<!y|7r!}}2=!ye7!sK3>!yN7!sK3?!y77!sK3@!xx7r!#4[9A!xa7!sS;B!xJ7r!#501C!x37!tr3D!wt7r!#50-E!w]7r!#506!#5-~!#5-'qfo!#5-=sO4S3F!#51'r!#51'!y>'F!s\7t!v31!y;6t!#498uO4S3!$AE/!yR6t!#498!sb$HO!#49@t!#498!sb$IO!#49@t!#498!sb$JO!#49Ht!#498!sj$KO!#49Ht!#498!sj$!$7],!#497t!#498!sb$!$7S,!#497t!#498!sb$NO!#49=t!#498!s_$O!{]6!|\,G!y;7v!}%2H!x|7!sK3I!xe7!sK3J!xN7v!#3:9K!x77!sS;L!wx7v!#3g1M!wa7!tr3N!wJ7v!#3g-O!w37v!#3g4!#3e~!#3e'ufs!#3e=w!#Am,v!#Q40u!sS7!s=7x!#3s1w!sH7!s=7yO4S3P!#37Ax!#378!sb$Q!#37Ax!#378!sb$R!#37Ix!#378!sj$S!#37Ix!#378!sj$T!#37Ax!#378!sb$U!#37Ax!#378!sb$V!#37>x!#378!s_$W!{,4!|&,P!xU7z!|O2Q!x>7!sK3R!x#7z!~;:S!wh7!sS;T!wQ7z!~h2U!w:7!tr3V!v{7z!~h/W!vd7z!~h3!~f~!~f,yfw!~f>{!~f-z!~f1w!sS7!s=7|!~f2y!sH7!s=7}O4S3X!~&B|!~&9!sb$Y!~&J|!~&9!sj$Z!~&J|!~&9!sj$[!~&B|!~&9!sb$\!~&B|!~&9!sb$]!~&?|!~&9!s_$^!zG2!{B,X!wo7~!{g2Y!wX7~!}-:Z!wA7!sS;[!w&7~!}[2!w&8!tr3]!vT7~!}[/^!v=7~!}[1!}Y~!}Y,}f{!}Y=p+01@!}\-~!}\1y!sV:!s@:A!}b2{!sK:!s@:BO4S3_!}+I!sp+~!sp<`!}2I!sp'!s@9!sp$a!}8A!sh+3!sh<b!}>A!sh+5!sh<c!}D>!se+7!se<d!z60!{/,_!wR:C!|Q:`!w8:!sV;a!vv:C!}+2b!v\:C!}/2c!vB:C!}2/d!v$:C!}5/!}3~!}3+!wE$p+01@!}9AD!}9,!tv%!}<0{!sY:!s@:E!wQ9!w~9E!|R<FO4S3e!|RME!|R<!sp$f!|REE!|R<!sh$g!|REE!|R<!sh$h!|RBE!|R<!se$i!yS-!{P5e!vf:G!|$:f!vL:G!|$2g!v2:G!|$2h!up:G!|$/i!uV:G!|$,!{~~!{~0Fp+01D!{~AH!{~1G!{~-!{?CH!{?<I!wW9!wT9I!{<<JO4S3j!{<EI!{<<!sh$k!{<EI!{<<!sh$l!{<BI!{<<!se$m!xg+!zb5j!ur:K!zb2k!uX:K!zb2l!u>:K!zb/m!t|:K!zb'!z`~!z`0J!y^$!z`AL!z`1K!z`8!vc9L!yq<M!v}1!vz9M!yn<NO4S3n!ynEM!yn<!sh$o!ynBM!yn<!se$p!ws&!y<,n!t~:O!y<2o!td:O!y</p!tJ:!sK$!y:~!y:2N!x8$!y:AP!y:1O!y:-!xK;P!xK<Q!vK1!vH9Q!xH<RO4S3q!xHBQ!xH<!se$r!w#$!wv,q!t::S!wv/r!sx:!sK%!wt~!wt/R!vz$!wtAT!wt1S!#Bj/!u_9T!w5<U!uy-!uv9U!w2<VO4O3g01Z5S3sg04O<!vB$!v=~S!v8AWO4S3tO1S3u!v>,VO2O@Q1!v?%9Q10O1S3v!sF,WO2S3w!#Pm%0O2O3S3x!yS$!%]i41O4!s@$!%]>@p+01!%<@$3yO!%]D%Q3yQ!%\z'O2O2!%h,$i211gpB1121Q3s!zI'u!t&AVO4S3zO1O3g04PO!w;~!w;%Q3u!tE%@g04QaS3!#IL%Q1<!tw'3tQ3zg02W4!sA&3zQ3tfQO4O6g04R>!tp},4H!si$4Hzri!{S$!y@%+01W!u,$p!|f'Qp!|k$+01Op!#5p&Mp+01Lp+01Kp!#<@&Ip+01Hp+01Gp!#D6&Ep+01Dp+01Cp!#MJ&Ap+01@f}f|f{fzg04SXg04T3!zY:Q1Jg04UK!sE:g04Vc!sB:O2fy!s1$g00[?S3|Q3vQ3w!y`$3fQf=f9f5fUfAfef]g01nlS3}Q1!$vM6!sx&S3~!sF$Xg011`S40g04X;S41g04XYS42g03QoS43f0g04Y7S44O2O1Q43!#3O9WO4S45Q1LO2S46O2Q41Q42Q43!tR:XO4Q!sz%S47!s}=XO4!sz$O2S48O3i221zpB0122Q!uX%45!u>%Q40!tA$7Q43f0!sZ&Q48O3!sU'|!sI'!td$3~!tM&Q46!#C:$5!|z:f1O6!u;:VO4fe!%g_$!v`$ZKS49!sO:Q!s@9WO4O3eg01ZP!~]$]Q!%h-4!sh&S4:Q1`!#7U%]Q4:!sQ:!sy$fsO3g00:HS4;!v@$<Q!s/0]!s%$!#;i$0p+01Yg04[^S4<!sy3!xp$]2S4=!s@41g04^FS4!~=4f2p+01ZO5!s$$3!{a$14HS4?!#5:$f1Q1[!#9o&!sm$_[S4@O3O2S4AQ!sM+2Q1LO3S4B!s6'g04a3S4C!$I>5!t@%4O1!#JN&i234msg'!xo$3O2i244err!s6%4O2i255have!s7%5Q!%kq%4bFS4D!t+4!#4_&!#5{8WO7p+01Up!#<\$ft!w7E[Q!w27Q!w,7Q!w$;\!w$-Q!vW%!vJ,Q!vE<\!vE/!v='!v5'!u,B\!u,a3p+01]!u,5!u&%3!x^&E!s6+!u:<]!u:=!x8%Q!x3T[!x3%Yp!#4#$f0!u{<^!u{a5p+01_!u{;5!u{&F!s6+!u{<_!u{7!u%9_!u%L2!u%76p+01`!u%0!}[-!~&,2Q!}}'G!sH,6!uH&H!s6+!uH<`O4O1S4I!uK1!x@[_!x@%]!{[&f0!v43a!v4L4!v478p+01b!v484!v4/4!v4+!sH-8!v4&K!s6+!v4<b!xV/!u70b!u771!u775!u779p+01c!u785!u7/5!u7+L!sH,9!u7&M!s6+!u7<c!xE%N!#Sz&!x=Yc!x=%a!y?&!#Ld%!u~$d!u~73!u~77!u~7;p+01e!u~+3}Q10!sx74!sx78!sx7<p+01f!sx%S4O!#KH&!#=v6f0O4Q1`O3S4P!%}N$!uH$!#I|@!$m`%!%}L;1!vO$!y9$!vR,p+01_p+01Zp!#5?'p!#GP&!#:[%@O4!x>%!%;|62O4S4Q!#AE9i!#P[,!$p/53O4S4R!s@6p+01!$bm+!$Q274O4S4S!s@6p+01k!sb&!sB%!$'o65O4S4T!vh:lO4S4U!u0,!#}s46O4S4V!#o59m!u0+!$&d?7O4S4W!#fq9n!sj6!#~I58O4S4X!#_{9o!sj+!#~`79O4S4Y!#ZS820!#U]-!#G/3f:O4S4Z!#GI821!#[7&!~v+D!#3@-D!#3@'[!sH,H!#3@%\!s6+!#3@:22!#5Q&S4]!#3@Xf<O7!u[$!vD&!#T%&63ErspB1126i272Ep!s2$7i284Eout!s4$8i293Ein!s3$9i2:3Esz!s3$:i2;2E!sf%;i2<5Estrm!s5$<i2=3Edr!s3$=i2>3Emd!s3$>i2?5Hhea!s5%?i2@3Hm0!s3$@i2A2!#F+%A!#32;Q4O!#33%!#30+c!#30@g!#30@!#5=65!#5=69!#5=6=!t0%5O5O5p!#3s9^p!#3s4Vp!#TY'!#3x?!tl76!tl7:!tl7>p+01h!#7}%4!#4e9h!#4e?!tO77!tO7;!tO7?p+01i!tO,!#5R7i!#5R?!tO78!tO7<!tO7!y7$j!tO,!#6?7j!#6?B!tR79!tR7=!tR7Ap+01k!tR,!zd8kO4S4^!#7+=!tR7:!tR7>!tR7Bp+01l!tR,!#7q7l!#7qG!tW7;!tW7?!tW7Cp+01m!tW,!#8^7m!#8^G!tW7<!tW7@!tW7Dp+01n!tW+!#9K8n!#9K?!tO7=!tO7A!tO7Ep+01o!tO,!#^w7o!#:8?!tO7>!tO7B!tO7F!#;A$!tO+!#:}70!#:}3C!#:}-C!#:}'_!sH,G!#:}%`!s6+!#:};1!#IP+!t3$[Q4]!#;'V!v$7A!v$7E!v$7Ip+023!v$&!#;s/f0!uM,F!uo/F!uo+a!sH,K!uo&b!s6+!uo<5!#J0$cO3O!#`Z$]Q1`!s+$!xZN!#Nh7I!uX7Mp+027O5O5S4d!x]>7!{WT!#N'7J!tR7Np+028!tR%e!{Z=28!~\\2!tZ7K!tZ7Op+029!tZ%f!~_=29!#5i[!#N;7L!tZ7Pp+02:!tZ%g!#5l<2:!#=?-!#8nG!#Nm7M!tR7Qp+02;!tR%h!#8q<2;!#;qV!#B,7N!tU7Rp+02<!tU%i!#;t<2<!#>qS!#Ak7O!tR7!t/$=!tR%j!#>t<2=O4S4kO!#AqeP!tU7Tp+02>!tU%l!#At<2>!y+/!#DnG!#At7Q!tR7Up+02?!tR%m!tR%!#Dq62?O4S4nO!#Hb+2<!#Hb?2@!#HbT!#BN7R!u+7V!t0%5O!#Hb$2;!|K$p+029p+028p+027p+022p+021p!#8='p+01m!#A?$@O4!#9}j!#C'7S!u/7Wp+02A!#9}->p!z#%!#ME$!#MZ$!#Mm$!#N$$!#N=$!#NO$!#Nb$!#Nu$!s+$7!s+$6i2B3m!#Mo%B!#9UNQ1`!u17H!u17Lp+026O!#?2@6!#9SR!tP$d!#8y=7!#8yZ!t$$e!#8G=8!#8GZ!t$$f!#7m=9!#7mR!sx$g!#7;=:!#7;U!s{$h!#6a=;!#6aR!sx$i!#6/=<O4S4o!#6/P!s{$j!#5U==!#5UR!sx$l!#4{=!#6O%!#4x&;!#4x@?!#4xS!tO$m!#4I$!#4D66p!#4D4np+01l!#P6$@O4p+01\!~/$?!s+$>!s+$=!s+$<!s+$;!s+$:!s+$9!s+$8!s+$7!s+$6fDf?f5f6f7f8f9f:f;f<f=f>O@i2C3_H0!sM$Ci2D2_H!s2$Df1f0O2n20010!s#$12!s/&i2E1!sK%E!t+%!t8-8!tP-:!th-!tt%!u$%!u4%!u@%@p+01ef!up$Cp+01Aftflfdf`fPfLfHfDf@OA!t;%!t`=!t[-B!sL%i2F1xn201!sQ,12F!sQ+i2G2!#{O%G!s}+!sR<H2h!sR%H!sR=fqg04c[p!#[7/!$0Q+Rp!$0V9!$0L7fwftf~OAOgO4Q10Q3xQ3{Q3v!s2$v!$7>$Q10f0!vW%Yi2I1on10112I00021!v9%i2J1e!u/$J!$7g+XO2!$7d%1O2f0!&l6%!sA%f1!|j&!s}%f2O3g0268!s7&Z!tE$!$8970O!$89J\!#Lw$p!$89'4p!$890i2K2g1!u,$KQ3s!t<6!tZ$!t?L[!t?%qO2S4r!tB'q!tB,S4s!#~D2!#~M<]!#>06!$$TQ^!#;}%!$$TQ^!$$T>!s-$5!vJ:[O4fx!uRE_!uRf`!uRAI!$&dY`!tia3p+01a!ti6!$&WEa!$&W>!w58_!$&&?b!uAa5p!#z`3!uA%!$%u,N!$%YHc!tXL!$%Y<d!tX0G!tX$!$%,Ed!vs5!vk:c!$$U6e!u0L!$$U<f!u00J!u0$!$$%Ef!$$%;f!tc7!$$%Qg!tc0L!tc$!$#UEg!#_<-W!sH:!#~}-h!tz7!#~}Q!#lU&!#~}l!#k~%S4t!sv$!#~[,h!#B='U!#~DDg!wT$!y>$!z&$p!#~X&^p!$/C'p+01[p!$4l+!#qJ+!#~,;!#hs+<Q!#}n;!#gg+rQ!#}W;o!#I60!#}@:!#zE/!#|~:!#z-&!#L#/!#|g:22!sS7!#|P923!#N},!#|9;4!tr/!#{z:5!sK%!#fn$?Q!#{NF6!#{N+u!{<8f<!#zy&!#RU$!#Ra,8!#Ry,:!#S9,<!#SQ,!#S]$!#Si$@pB!#y{AtO!#y{2!%eD'4^!#yd~!#sP+!{;;b!{;6Zp!#ys'!#yd~p!#sj0!|D8l!#Nn-!#ydv!#sb,!}H8m!#R6R!#ydR!#sZ+!~L9n!#T\U!#ydR!#s]+!#G&8!#s]-!#yav!#s],!#4T80!#4#5!#yav21!tW,!#5X7!#6,6!#yav22!tW+!#6\8!#71+!#yax!#u6'!#_2:!#8,+!#yay4!tO,!#8d74!#8d'_Q4?Q!#y5-c!#xq0u!#8N5!to7!#xPQ7!to'f0Q!#w}$!#wpF9!#:8&p+01\!#BN82:!#BN$!sB8;!#Qq%Jg00NJS4vQ1L!t==<O4S4wO1S4x!#S9$4xQ1NQ1PQ1OQ1RO1S4yO2S4z!#Eg'JQ!sy$g04eAS4{Q!sd%|O2Q4vQ4|g00VoS4}!si${!tA<~O2S50!s{0g04fTS51g04g1S52O1Q1o!t,%53!t,%53Q5!#GA&g04hJS5!#_^:<O4S55O1Q1JQ5!&D#6!sK&!sH%!uL'Q4~!u}&~Q!uj4OQ16O1S56g04ibS57!tF<8!t}&8Q!'It%!s%;S!'Ik&!s$/S59!tH'5!#c/:!u0+54g04k5S5:!uWHg04lGS5;!u1<<!uv%5<!#Y$%!t2+m[S5=!tYEnmS5>!sMD50@S5?!sME1TS5@!sMB!~^:!xJ5!%UN4!ul+A!ul&A!ul-!#:n%w!s[:Q4!#T4$3!s\$LO2!t1$OQ14O1n!#az&2000!'=K%!uF$2kS5B!t|J!'U_,Q4oO3S5C!tt&C!}Y-7O1S5DO2S5E!}Y554=S5F!sn4G!z]&GQ!}90!s^-5PS5H!s^4I!tN&IQ!t;%g00V8S5!vI'55Q44O3O1!t'$!se0kO3Q!~r?=O4S5KO!$qA'!z6&!t$'4~Q1L!t$$!s6$g038LS5L!s1%VBS5M!s{%!#=+9=O4!u]$4}!w{,!#3<8=!$j#%S5N!x:'Q1P!x=1Q!tw$3!tw%Q1Jg056cS5O!y>;!v;&L!s+$!tw'!#=L8!tw45!xV+!yl4!tU3Q1G!zn$<!s2$KQ1Lf!ve$Kf0!#44,8!#3k%2O2i2L1cpB012LS5PQ1!vb+!'S0$!#=n9<O4O3S5!%]M&K!uO'QO2Q5DO2!}G$!#5p:!tG%!s$O!#=1IG!#=16!$0y<=!#=1,!#8I+!#;j:>O4O1S5R!{d&R!#8h4LQ4{!sc:?O4S5SO1S5T!}+&T!{p@!sV$UO2S5V!t3151Q!#;Z&!sv%W!sv&W!#;Z+Q54Q4n!#;;A?!#3q35U!uQ&U!uQ456Q!#;-8!tv$X!tQ&XQ!#:QE?!#7Y,!#:L8!th6;!tJ<Y!u&&Y!#:G/Q!#:B8!tJ0>!sHD?!sHD@!sHC!#:38?!#:3I!uX$Z!uX&Z!#:3I?!#:3/Z!#:3HQ5B!twJ!#:--!#}%8!u+$[O3S5\!u1&\Q!#:54Q!#:0/!sV%]!y_&]Q!{]0!sY,H!sY4^!t1&^!t1'!#8|+n!#9~:!u,9@O4S5_O3S5`!}Q@!sN$aO2S5b!#:F95U!#:F/!#8C2!#:<8@!#:<K!tO$c!#:?%d!#:?=a!#8h0!#::8?!#::P!tu45d!#::=a!#::6!#9\L?!#9\$e!#9\2e!#9\C?!#9\X!#7qF!wE$fO1S5g!zm&gQ5bO!#7L;!sQ$h!sQ&h!#7L05c!#7LA@!#5b4a!{X&a!#7LL!u%$i!tQ&i!#7LF@!#7LC@!#7LI!tJ$j!u&&j!#7LF@!#7LC@!#7LC@!#7LC@!#7LC@!#7LI!uX$k!uX&k!#7LI@!#7L/k!#7L_@!#7L@!#5'$l!to&l!#72D!sV$m!yE&m!{C1!sY,`!sw&`!#6x3!#4K$!#6xL!%fA$!#6r>AO4S5nO!#J7:5a!#6oUA!#6oKA!#J,'o!#6l=n!#6lF@!#6lP!tr45o!#6l=n!#6l`@!#6l$p!#6l2p!#6lC@!#6lT!#IHIK!#IH6!$M8<A!#IH7!#7p:BO4O1S5q!{P&q!zA@B!wQ%!#849!t/9C!t/%r!t/&r!#8K0!z'9CO4S5s!#8eAC!~P5{!ss<t!}_&t!#9#L!s^$u!u,&u!#9#FC!#9#CC!#9#I!tJ$v!u&&v!#9#FC!#9#CC!#9#CC!#9#CC!#9#CC!#9#I!uX$w!uX&w!#9#IC!#9#/w!#9#_C!#9#@!#7L8!u+$xO3S5!%Lp%5y!#9AD!sV$z!y_&z!|o&5t!|X0!sa,H!sa4{!t9&{!#9[4s!#9[PDO4S5|O3S5}!~F@!sN$~O2S60!#9d:t!#9dUD!#9dKDO4S61!#9g$62!#9g=~!#9gFC!#9gP!tu462!#9g=~!#9g`CO4O3S63!#9g163!#9gCC!#9gV!#7]KDO4O1S64!zu%64!#7]061!#7CAD!#5?4!#me%5~!#7%L!xu$5!tQ&5!#7%FD!#7%CD!#7%I!tJ$6!u&%66!#7%FD!#7%CD!#7%CD!#7%CD!#7%CD!#7%I!uX$7!uX&7!#7%ID!#7%-67!#7%_D!#7%@5|O3S68!to&8!#6gD!sV$9!yE&9Q6!#l@6Q5}!zF&}!#6M3!#3x$!#6MLE!#I&CEO4S6:O!#I&;~!#6DUE!#6DKE!#I&&6;!#6A<!tm$!#6ACD!#6AP!tr46;!#6A<!tP3!#6ARD!#6A$<!#6A2<!#6ACD!#6AR!#I$IO!#I$6!$h$<E!#I$3!#7ECF!#7E$=!{S&=!#G|FGO4S6>!#7_AG!}J5{!ss<?!}R&?!#7yL!s^$@!u,&@!#7yFG!#7yCG!#7yI!tJ$!#z~%6A!#7yFG!#7yCG!#7yCG!#7yCG!#7yCG!#7yI!uX$B!uX&B!#7yIG!#7y/B!#7y_G!#7y@!#6F8!u+$CO3S6D!u1&D!#8;C!sV%E!y_&E!#7+%6?!}^'!#8C1H!sa4F!t9&F!#8U4>!#8UPHO4S6GO3S6H!#8[?!sN$IO2S6J!#8^96?!#8^UH!#8^K!tO$K!#8a%L!#8a=I!#8aFG!#8aP!tu46L!#8a=I!#8a`G!#8a$M!#8a2M!#8aCG!#8aT!{u$6K!#6WAH!|$46!$+s%6I!#6=L!x1$N!{\&N!#6=FH!#6=CH!#6=I!tJ$O!u&&O!#6=FH!#6=CH!#6=CH!#6=CH!#6=CH!#6=I!uX$P!uX&P!#6=IH!#6=/P!#6=_H!#6=@!#3l$Q!to&Q!#5{D!sV$R!yE&RQ6JO!#5s56H!sw&H!#5a4K!#5aPI!#G8CIO4S6SO!#G8:6I!#5XUI!#5XKI!#G8'T!#5U=S!#5UFH!#5UP!tr46T!#5U=S!#5U`H!#5U$U!#5U2U!#5UCH!#5UP!#G6IS!#G66W!#G66[!vJ%!#G6+!#FL;J!~T-!#6p8K!|[5{!sN:S6V!{j&V!#72L!s^$!$3A%6W!#72FK!#72CK!#72I!tJ$X!u&&X!#72FK!#72CK!#72CK!#72CK!#72CK!#72I!uX$!$4H%6Y!#72IK!#72/Y!#72_K!#72@!#5W8!u+$ZO3S6[!u1&[!#7LD!sV$\!y_&\!#FI&V!|q'!#FI>!sa$]!t9&]!#7f3!|I9!vD$!#7}NLO4S6^O3S6_!#8'?!sN$`O2S6a!#8-:V!#8-UL!#8-K!tO$b!#81%c!#81=`!#81FK!#81P!tu46c!#81=`!#81`K!#81$d!#812d!#81CK!#81R!#6a=L!|246!$%I%6`!#6GL!w|$e!{f&e!#6GFL!#6GCL!#6GI!tJ$f!u&&f!#6GFL!#6GCL!#6GCL!#6GCL!#6GCL!#6GI!uX$g!uX&g!#6GIL!#6G/g!#6G_L!#6G@!#3_$h!to&h!#6,D!sV$!$70%6iQ6aO!#5}56_!sw&_!#FS4b!#5TPM!#FSCMO4S6jO!#FS;`!#5KUM!#5KKM!#FS'k!#5H=j!#5HFL!#5HP!tr46k!#5H=j!#5H`L!#5H$l!#5H2l!#5HCL!#5HN!#FQIW!#FQ6[!#FQ6_!vH%!#FQ0!#6L7N!|75!z,8OO4S6m!{F&m!#6fL!s^$n!|G&n!#6fFO!#6fCO!#6fI!tJ$o!u&&o!#6fFO!#6fCO!#6fCO!#6fCO!#6fCO!#6fI!uX$!%@|%6p!#6fIO!#6f/p!#6f_O!#6f@!#538!u+$qO3S6r!u1&r!#7$D!sV$s!y_&s!#F/&m!|O'!#F/>!sa$!$6L%6t!#F/IO!#F/RPO4S6uO3S6v!#7_?!sN$wO2S6x!#7b:m!#7bUP!#7bK!tO$y!#7e%z!#7e=w!#7eFO!#7eP!tu46z!#7e=w!#7e`O!#7e${!#7e2{!#7eCO!#7eP!#>C-!$8o%6w!#5{L!wX$!$w&%6|!#5{FP!#5{CP!#5{I!tJ$!$$-%6}!#5{FP!#5{CP!#5{CP!#5{CP!#5{CP!#5{I!uX$!$2$%6~!#5{IP!#5{/~!#5{_P!#5{@6uO3S7!$l\$Q70!#5aD!sV$1!yE%71Q6xO!#5Y56!$Bi%6v!#Ec4y!#50PQ!#EcCQO4S7!{r$!#5#8w!#5#UQ!#5#KQ!#Ec&73!#4|<!tm$!#4|CP!#4|P!tr473!#4|<!tP3!#4|RPO4O3S74!#4|174!#4|CP!#4|L!#EaI[!#Ea6_!#Ea6c!vF%!$OF5!ya9RO4S75!{s&5!#6BLSO4S76!{{&6!#6BFS!#6BCS!#6BI!tJ$!$:4%77!#6BFS!#6BCS!#6BCS!#6BCS!#6BCS!#6BI!uX$!$:u%78!#6BIS!#6B-78!#6B_S!#6B@!#4g8!u+$9O3S7:!u1&:!#6\C!sV%;!y_&;!#5M?!t-$<!|G'!#EY=!s{%=!tS&=!#EYIS!#EYRTO4S7>O3S7?!u-@!sN$@O2S7A!#7X97<!#7XUT!#7XK!tO$B!#7[%C!#7[=@!#7[FS!#7[P!tu47C!#7[=@!#7[`S!#7[$D!#7[2D!#7[CS!#7[N!#5uC!w8$!$4%%7E!#5uFT!#5uCT!#5uI!tJ$!$4j%7F!#5uFT!#5uCT!#5uCT!#5uCT!#5uCT!#5uI!uX$G!uX&G!#5uIT!#5u/G!#5u_T!#5u@!~s%!$&R%7H!#5[D!sV$I!yE&IQ7AO!#5957!$B&%7?!#5#3!~;%!#4hLU!#E9CUO4S7JO!#E9:7@!#4_UU!#4_KU!#E9'K!#4\=J!#4\FT!#4\P!tr47K!#4\=J!#4\`T!#4\$L!#4\2L!#4\CT!#4\J!#E7I_!#E76c!#E76g!vD%!$KU3!#5`:VO4S7M!{A&M!#5`FW!#5`CW!#5`IWO4S7N!|D&N!#5`FW!#5`CW!#5`CW!#5`CW!#5`CW!#5`I!uX$!$<_%7O!#5`IW!#5`/O!#5`_W!#5`@!#4,8!u+$PO3S7!$:G%7!$:GD!sV%!$:G%7R!#4k?!t-$S!{g'!#DW>!s{$T!tS&T!#DWIW!#DWRXO4S7UO3S7V!u-@!sN$WO2S7X!#6v:S!#6vUX!#6vK!tO$Y!#6y%Z!#6y=W!#6yFW!#6yP!tu47Z!#6y=W!#6y`W!#6y$[!#6y2[!#6yCW!#6yL!#5;=X!#5;CX!#5;I!wz$!%>A%7\!#5;FX!#5;CX!#5;CX!#5;CX!#5;CX!#5;I!uX$!$4p%7]!#5;IX!#5;/]!#5;_X!#5;@!~9%!%AY%7^!#4yD!sV$_!#4y%_Q7XO!#4W57!$?V%7V!#Cu4Y!#4-PY!#CuCYO4S7`O!#Cu;W!#3}UY!#3}KY!#Cu'a!#3z=!$77GX!#3zP!tr47a!#3z=!$77aX!#3z$b!#3z2b!#3zCX!#3zH!#CsIc!#Cs6g!#Cs6k!vB%!$$g0!#4~7Z!#4~C[!#4~I[O4S7c!{b&c!#4~F[!#4~C[!#4~C[!#4~C[!#4~C[!#4~I!uX$d!uX&d!#4~I[!#4~/d!#4~_[!#4~@!#3K8!u+$eO3S7!$;R%7f!#5@D!sV$!%I7%7g!#41?!t-$h!{/'!#C;>!s{$i!tS&i!#C;I[!#C;R\O4S7jO3S7k!u-@!sN$lO2S7m!#6<:h!#6<U\!#6<K!tO$n!#6?%!%Aq=7l!#6?F[!#6?P!tu47!%Aq=!tP3!#6?R[!#6?$!%Aq27!%AqD[!#6?J!#4o=\!#4oI!wV$q!z]&q!#4oF\!#4oC\!#4oC\!#4oC\!#4oC\!#4oI!uX$!$2k%7r!#4oI\!#4o/r!#4o_\!#4o@!}m%s!to&s!#4UD!sV$t!#4U%tQ7mO!#Bo6!%Q3%7k!#Bo4!%^CQ]!#BoC]O4S7uO!#Bo;l!#3YU]!#3YK]!#Bo'v!#3V=u!#3VF\!#3VP!tr47v!#3V=u!#3V`\!#3V$w!#3V2w!#3VC\!#3VF!#BmIg!#Bm6k!#Bm6o!v@%!#Bm/!#4Z8^!#4ZI_O4S7!&,c%7x!#4ZF_!#4ZC_!#4ZC_!#4ZC_!#4ZC_!#4ZI!uX$!%Gq%7y!#4ZI_!#4Z/y!#4Z__!#BKV!u+$zO3S7!%Hi%7{!#4tD!sV$!$:6%7|!#3e?!t-$}!ze'!#BK>!s{$!$75%7~!#BKI_!#BKR`O4S80O3S81!u-@!sN$2O2S83!#5p:}!#5pU`!#5pK!tO$!#5s%85!#5s<82!#5sF_!#5sP!tu485!#5s<!tP3!#5sR_O4O3S86!#5s186!#5sC_!#5sH!#4KC!w2$!$1^%8!$1^G`!#4KC`!#4KC`!#4KC`!#4KC`!#4KI!uX$!$1^%8!$1^J`!#4K-8!$1^``!#4K@!}I%9!to&9!#41C!sV%:!#41$8:Q83O!#3g58!-\8%81!#3U38!#3>Qa!#B#CaO4S8;O!#B#:82!#35Ua!#35Ka!#B#&8<!#32=;!#32F`!#32P!tr48<!#32=;!#32``!#32$=!#322=!#32C`!#32D!#A}Ik!#A}6o!#A}6s!v>%!$@r5!#468bO4S8>!zr&>!#46Fc!#46Cc!#46Cc!#46Cc!#46Cc!#46IcO4S8!$,5%8?!#46Ic!#46/?!#46_c!#A[V!u+$@O3S8!%H@%8A!#4PD!sV$B!#4P%B!#3A?!t-$CO!#:M-!#A[8!s{%!%E0%8D!#A[Ic!#A[RdO4S8EO3S8F!u-@!sN$GO2S8H!#5L:C!#5LUd!#5LK!tO$I!#5O%J!#5O=G!#5OFc!#5OP!tu48J!#5O=G!#5O`c!#5O$K!#5O2K!#5OCc!#5OF!#3i=d!#3iCd!#3iCd!#3iCd!#3iCd!#3iI!y&$L!|1&L!#3iId!#3i/L!#3i_d!#@yA!|g$M!to&M!#3OD!sV$!%GN%8NQ8HO!#@y6!$A~%8!%Oj4!|/%!~\Me!#@yCeO4S8OO!#@y;G!~SVe!~SLe!#@y'P!~P>O!~PGd!~PQ!tr48P!~P>O!~Pad!~P%!&Mi28!&MiDd!~PC!#@wIo!#@w6s!#@w6w!v<%!#[v0!#3T7f!#3TCg!#3TCg!#3TCg!#3TCg!#3TIgO4S8!&OJ%8R!#3TIg!#3T/R!#3T_g!#@?V!u+$SO3S8!$9%%8T!#3nD!sV$U!#3n%U!~_@!t-$!%=kF!s{%W!tS&W!#@?Ig!#@?RhO4S8XO3S8Y!u-@!sN$ZO2S8[!#4j:!%=kVh!#4jK!tO$\!#4m%]!#4m=Z!#4mFg!#4mP!tu48]!#4m=Z!#4m`g!#4m$^!#4m2^!#4mCg!#4mD!#3E=h!#3ECh!#3ECh!#3ECh!#3EI!x^$!%7e%8_!#3EIh!#3E/_!#3E_h!#?sA!|C$!%@v%8`!#3'D!sV$a!#3'%aQ8[O!#?s6!%LZ%8Y!#?s4\!~8Qi!#?sCiO4S8bO!#?s;Z!~/Vi!~/Li!#?s'!%Hq=!tm$!~+Dh!~+Q!tr48!%Hq=!tP3!~+Sh!~+%!%Hq28!%HqDh!~+A!#?qIs!#?q6w!#?q6{!v:%!#?q0!#307j!#30Ck!#30Ck!#30Ck!#30IkO4S8e!|F&e!#30Ik!#30/e!#30_k!#?OV!u+$fO3S8!%Hd%8g!#3JD!sV$!&XP%8h!~;@!t-$i!yA'!#?O>!s{$!&VV%8j!#?OIk!#?ORlO4S8kO3S8l!u-@!sN$mO2S8n!#4F:i!#4FUl!#4FK!tO$o!#4I%p!#4I=m!#4IFk!#4IP!tu48p!#4I=m!#4I`k!#4I$q!#4I2q!#4ICk!#4IB!~y>l!~yDl!~yDl!~yJ!x:$!$4t%8!$4tJl!~y0!$4t`l!#?'A!{w$!$4t%8!$4tD!sV%!$4t%8tQ8nO!#?'6!&]8%8l!#?'4o!}lQm!#?'CmO4S8!$4t<8!%ApVm!}cLm!#?''!$4t=8!$4tGl!}`Q!tr48!$4t=8!$4tal!}`%!$4t28!$4tDl!}`?!#?%Iw!#?%6{!#?%5p+0!'pd$m!#?+1!~g8n!~gDo!~gDo!~gJoO4S8!$5[%8x!~gJo!~g0x!~g`o!#>bV!u+$yO3S8z!u1&z!#3%D!sV${!#3%%{!}r@!t-$|!xz'!#>b>!s{$!%Ej%8}!#>bIo!#>bQ30O4S8~O3S90!u-?!sN$91O2S9!#3};|!#3}T30!#3}J!tO%3!#4$$94!#4$<91!#4$Fo!#4$O!tu594!#4$<!tP3!#4$RoO4O3S95!#4$195!#4$Co!#4$@!~U=!uW$!~U@!sH,!~UA!wn%!&T,%96!~UI30!~U/96!~U_!tw7!#>>/!{S$!$5V%97!~;E!sV$!'FL%98Q9!}q890!sw&0!}_4!zs%!}HM1!#>>B31O4S99O!}?;91!}?V1!}?L1!#>>&9:!}<>9!}<F!xe$!}<N!tr49:!}<>9!}<`!y]$3S9;!}<3;!}<C!z?%O!}::!#><G{!#><5p+01@!#>?9D!v<%!#>?0!~F82!~FD3!~FJ3O4S9!'M@%9<!~FJ3!~F0<!~F`3!#=uU!u+%=O3S9!$4$%9>!~`D!sV%?!~`&!%E'?!t-%@O!#3&7!~Z0!s{%!$0p%9A!#=uH!v^%!#3SN4O4S9BO3S9C!u-@!sN$DO2S9E!#3\:!%9RU34!#3\K!tO$F!#3_%G!#3_=D!#3_F3!#3_P!tu49G!#3_=D!#3_`3!#3_$H!#3_2H!#3_C3!#3_>!~1>4!~1J!wJ$!&LJ%9I!~1J4!~10I!~1`4!~1A!{/%J!to&J!}oE!sV$K!}o&KQ9E!}M79!'VQ%9C!#=Q4F!||Q5!#=QC5O4S9LO!#=Q;D!|sV5!|sL5!#=Q'M!|p>L!|pG4!|pQ!tr49M!|p>L!|pa4!|p%N!|p3N!|pD4!|p;!#=OH!#=:%!#=R7D!#=R9H!v=%!#=R/!}}96!}}J7O4S9!%?d%9!%?dI37!}}0!%?d_37!#=0V!u+$PO3S9!%?d%9!%?dD!sV%!%?d%9!%?d?!t-%!%?dF!s{%!$,a%9!%?dI!v^%!#32N8O4S9UO3S9!%?d?!sN%WO2S9!%?d:9!%?dU38!#3;K!tO$!%?d%9!%?d=9!%?dF!vF$!#3>M!tu49!%?d=9!%?d`!zv$3S9!%?d29!%?dC!{X%!#3>8!}eD!v~$!%>h%9\!}eJ8!}e0\!}e`8!#<dA!zc$!%>#%9]!}KE!sV$^!}K&^Q9!%<679!%<6%9!%<649!%<6P39!#<dC9O4S9_O!#<d;!%<6U!tD$!|OI9!#<d'`!|L>_!|LG8!|LQ!tr49`!|L>_!|La8!|L%a!|L3a!|LD8!|L9!#<bLD!#<b9H!#<b9L!v;%!$]A5!}Y9:O4S9b!zo&b!}YJ;!}Y/!s~9;O4!}p`;!#<WV;O4S9cO3S9!%;3%9d!~2E!sV$!&OP%9e!|{@!t-$fO!#<WE!s{$!$&i%9g!#<WI;!#<WR<O4S9hO3S9i!u-@!sN$jO2S9k!#3-:f!#3-U<!#3-K!tO$l!#31%m!#31=!&J0F!yr%!#31L!tu49m!#31=!&J0`!zv$3S9n!#312n!#31C;!#31:!}BA<!}BE<!}Bb!+$LA!z@%!&Gn%9o!}$E!sV$p!}$&pQ9k!|^79!%BN%9!%BN4!y`%!|5M=!#<4C=O4S9qO!#<4;j!|+V!+#}K3!+#}'9r!|%>q!|%G!+#xP!tr59r!|%>q!|%a!+#B$9s!|%3s!|%D!+#B7!#<2LH!#<29L!#<29P!v9%!#<2,!}6>>!}6E>!}6b!'wTV3?O4S9tO3S9u!|W&u!}PE!sV$v!}P&!&Km?!t-%wO!#;RE!s{$!$%d%9x!#;RI?!#;RR@O4S9yO3S9z!u-@!sN${O2S9|!~L;!&?tU3!'x5K!tO%}!~O&~!~O>{!~OG!'x5P!tu59~!~O>{!~Oa!'x5$:0!~O2:0!~OD!'x57!|2@!'p:A!y0$:!%+u%:1!{pE!sV$!vH$vQ:2Q9|!{N79!$/o%9z!#:B4}!z}Q!'p:C3AO4S:3O!#:B;{!ztV!'p:K3!'p:':!$,w=!tm$!zqD!'p:P!tr5:!$,w=!tP3!zqS!'p:$:!$,w2:!$,wC3!'p:5!#:@LL!#:@9P!#:@9T!v7%!#{\0!{~8B!#92VCO4S:6O3S:!$+{%:!$+{D!sV%!$+{%:8!{1@!t-$9O!#92D!s{%!&B{%::!#92IC!#92RDO4S:;O3S:<!u-@!sN$=O2S:>!}<::9!}<V!'gjK!tO%?!}?&@!}?>=!}?G!'gjP!tu5:@!}?>=!}?a!'gj$:A!}?3A!}?D!'gj5!{f=!xd%!'Pl%:B!{LE!sV$C!{L&CQ:>!{&7:!$+k%:<!zp4!x+%!zYM!'_vC3EO4S:DO!#8f::=!zPV!'_vK3!'_v':E!zM>!$$hG!'_vP!tr5:E!zM>!$$ha!'_v$:F!zM3F!zMD!'_v3!#8dLP!#8d9T!#8d9X!v5%!#a26!#8BDF!uX%!&E{%:G!{qD!sm9GO4S:HO3S:!&DL%:I!z|@!sV$JO!#8YE!s{$K!tm&K!#8YIG!#8YRHO4S:LO3S:M!u-@!sN$NO2S:O!}/;J!}/V!'XGK!tO%P!}2&Q!}2>N!}2G!'XGP!tu5:Q!}2>N!}2a!'XG$:R!}23R!}2D!'XG3!{4=!xb%S!zr&SQ:O!zP7:!%7U%:M!#8#4P!z#Q!'PeC3IO4S:TO!#8#;N!yvV!'PeK3!'Pe':U!ys>T!ysG!'PeP!tr5:U!ys>T!ysa!'Pe$:V!ys3V!ysD!'Pe1!#7}LT!#7}9X!#7}9\!v3%!#7}5!#76EJ!uV%!'O9%:W!z0@J!w@%!#70A!t79!'CC$:!'N~%:X!#7GI!'I-R3!'61$:!%2>?3LO4S:Z!|I<!s[9K!#`5$!|`R!'I?K!tc%[!|c&\!|c>!%2RF3!'I?P!tu5:\!|c>!%2R`!xz']!|c3]!|cD!'I?1!#6~3!%,g%:!%,g4!vx%!y^M!'A8C3MO4S:^!y[<:!%,gU3!'A8K3!'A8':_!yA>^!yAG!'A8P!tr5:_!yA>^!yAa!~,&`!yA3`!yAD!'A8/!#6|LX!#6|9\!#6|9`!v1%!#6|/!#5nNN!uW%!+Z<%:a!#5nIN!#5nRO!{6DOO4S:!%5w<:b!{6V!'8dK3P!{6+!%5w=!u/9PO4S:d!{PG!'8{P!u45:!%69=!tP3!{PS!'8{$:!+c;2:!+c;C3!'8{/!wz1d!wzV!'/_K3!'/_':f!wzSQO4S:g!wzG!'/yP!u45:f!wz>g!wza!'/y$:h!wz3h!wzD!'/y,!#4JL\!#4J9`!#4J9d!v/%!#g,,!#@p@R!#@pWS!yFL!'#w%2!yCS!t0%!y@D!&}^P3!'#UK3T!u-+!y_;!u-9T!u-3!yvS!&~<$:i!yv3i!yvD!&~<,!vO=!&sQP3!&uEK3U!vOZU!vOc!&t/$:j!vO3j!vOD!&t/'!}EM`!}E:d!}E:h!uY%!}E-!w\8V!w\QW!w\LW!w\ZW!w\c!&hj$:k!w\3k!w\D!&hj'!tEW!&]5$:!'^|2:!'^|C3!&]5%!xyMd!xy:h!xy:lp+03!&\v-!uRS!13A$!uO1!saJ[!sa$!uyC!&Po%!t/W\!t/H!&La%!w$Kh!w$:l!w$920p+03!&E1-!u<S^!u<H!&AC$!-Fs&p+01o!-G@,!s6%4!01\&!#J5%p+02!}=$K!s0$!,7wN3aO4S:mO1S:!'c[%:n!#IK?!sV$oO2S:p!t31!+ME,!sv%!+o5%:q!+M-,!sQ+4zO1S:r!#3_9!t3$!%C^%:s!uF4:r!'f{8!s^%!'^W%:t!u~7:!$C}%:o!'HXK!s|%!+nC%:!+nC-!t\,m!s^<!'Ql%:v!u<7!&Ka7!s^%!'Yl%:w!u<7!&1<7!s^%!$:V%:!%=</!t>+=!s^<!&Iw%:y!tv8>!s^<!$3X%:z!s^8?!s^<!&I+%:{!s^8@!s^<|!s^&|!s^7!$ks8!s^$!%<l%:}!vn7!$A=8!s^$!&IO%:!'Y^I3a!$B=-:!'Y^G!u5'p+020O!}}'0!tw8!#vVDaO4S;0O3S;!$94%;!$94D!sV%2!{I%;2Q!~:0!sY,H!sY4!1y&$Q;3!#^]4!+o}$S;4!#VPKb!#VPCbO4S;5O!#VP;o!#K4%S;6!#K7Nb!#A$Kb!#QW&;7!#K:<!tp$!#@l-JQ;6Q4?Q;!#Bf&:v!tw%!w'$!#BxL!tv4;7!#BY<!tT4!#>OQaO!x,$8!#>R1;8!#:a&!}+,!#64;;!&G?%;9!{3&!s$U!#_%$!#;C&20!#;S$!#;f,2!/-Q%;:!s9/!,Ll:3!/$|%S;;!{B/p+026!}1+6!#<0OcO4S;<O1S;!+a@%;=!{'@!sV$>O2S;?!t31!#<0,!sv%!+`1%;@!#<03!#<$;!t'$!%49%;A!#<$L!s^$!$3]%;B!uv7;!%6d%;>!#<$L!s|$!$4'%;C!#<$L!s^$D!t>&D!#<$L!s^$E!s^&E!#<$L!s^$!&47%;F!#<$L!s^$!$-@%;G!#<$L!s^$!'L+%;H!#<$L!s^$!%24%;I!#<$L!s^$!%0{%;J!#<$L!s^$!$/%%;K!#<$L!s^$!&:i%;!&:iI3!&GT/;L!#<$R!t0$!}u$2!#<$Y!u+$MO3S;!'FP%;N!#<$D!sV$O!{I&OQ!~20!sY,H!sY4!+X0%;P!#<$3;A!#<$%Q!#<$Kd!#<$CdO4S;RO!#<$:;>!#<$'S!#<$N!&FpK3d!#<$'!+UL=!tp$!#<$1SQ4?Q;Q!tw'D!#<$W!tv4;!+UP=!tT4!#<$Q!&Fq$;!+UP2;U!#<$I!zF$!$}&%;V!#<$[S;Wp+01Y!#;]+!/@y%;X!/QV%1[!s+$!-1?;!#S>62!->870!#S;98p+03eO5S;!#WB$4!/P3+!,|6Ip+02!-=n71!tA:9p+03fO5S;!/OI$!%7%:!1+E+!-#9I!#3a%!tX52!tX::p+03gO5S;[!tX'!yF8g!tX+!-&DQp+02!-?-73!t`:;p+03hO5S;\!t`'!|=8h!t`6!~_5!t`:!-?n74!t`:<p+03iO5S;]!y7'!#3o7!/=U/{!tXJ!-8J75!tX:=p+03jO5S;^!tX'!#6H7!/-NV!#E'%!t[56!t[:>p+03kO5S;_!t['!$X|7!/?D&!-6nKp+02!-8B77!tX:?p+03lO5S;`!tX'!#9y7!-9qS!~}$!tX78!tX:@p+03mO5S;a!tX'!#Dk7!-Di-!#:&4!tX:!-8Q79!tX:Ap+03nO5S;b!tX'!#;:7!-:'%!-@T%3k!-Y1?3!%oJ%!-@kMp+02!-917:!u/:B!t6%5O!-@q$3j!|i$p+03hp+03gp+03fp+03ap+03`p+03_p+03^p+03\p+03[!-@q$!#@j+p+02C!#BY'C!#MPN40O4S;cO1S;d!#Aw%d!#@S>!sV%eO2S;f!t31!#MP-!sv$!'AG%;g!#MPK!t'%!+R`%;h!#MPK!s^%!$~:%;i!#MP7!&5t%;e!#MPK!s|%j!u<&j!#MPK!s^%!'6E%;k!#MPK!s^%!&%/%;l!#MPK!s^%!+Lu%;m!#MPK!s^%n!s^&n!#MPK!s^%!#fB%;o!#MPK!s^%!+J7%;p!#MPK!s^%!'?Q%;q!#MPK!s^%!&/a%;r!#MPK!s^%!#ip%;s!#MPH4!%q%/;s!#MPNf;!t:$f;!tq$S;t!tt3!#MMC!u%%uO3S;!#ib%;v!#MMD!sV$w!{F&wQ!~/0!sY,H!sY4!#iU%;!$},4;h!#MM%y!#MMJ4!%qUC41O4S;!x&$!#MM8e!#MM'{!#MMM4!%qXK!tO%|!#MP%}!#MP=z!#MP4{Q4?Q;y!tz'k!#MPV!ty5;}!#MP=z!#MP_4!%q_$;~!#MP2~!#MPH!zI$<!#ja$Q<0!#MP[!-WT,!/+?S!-X2,GS<1!#MtQ1!&cA6Q1[!#=f97p+03dO5S<2!#Mu,S<!#MxS0!tE:!#Nu'!#MZ8eO4S<4O3S<5!#M`R1!t@;Z!#MB?fO4S<6O3S<7!#MHZ2!tH;[!#M&?gO4S<8O3S<9!#M0Z3!tH;\!#Lj?hO4S<:O3S<;!#LpR4!t@;]!#LR?iO4S<<O3S<=!#LXU5!tC;^!#L:?jO4S<>O3S<?!#L@R6!t@;_!#Kz?kO4S<@O3S<A!#L$R7!t@;`!#Kb?lO4S<BO3S<C!#KhR8!t@;a!#KJ?mO4S<DO3S<E!#KP+j!#KP@nO4O1S<F!#KSS9!tr;b!#K8&!#K36ep!#K34]p+03[p+03ZO@O4S<G!#]J&!$0A$!#]JP;!#6TKf0!#9>$5S<H!#6Q,!vY,m!vY@41!vY%I!vYT<!tqM1!t7%5S<J!vu'lp+03kp!#O94cp+03bp!#O9/!w#%!-hzRp+02=!tsM2p+042O5S<K!z^?42O4S<L!#V9T>!tYM3p+043O5S<M!}S?43O4S<N!#YFT?!tYM4p+044O5S<O!#4H>44O4S<P!#\VW@!t\M5p+045O5S<Q!#7@>45O4S<R!#_fTA!tYM6p+046O5S<S!#:8>46O4S<T!#b{\B!taM7p+047O5S<U!#=5>47O4S<V!#f@\C!taM8p+048O5S<W!#@:>48O4S<XO!#iUSD!tYM9p+049O5S<!#DQ'!#II79O4S<ZO!#EhSE!tYM:p+04:O5S<!#CH'!#TB7:O4S<\!#R^-1Lf;O2Q;tO2S<]!#Q2/!#]K;;O4S<^O1S<!+,6%<!,<>?!sV%`O2S<aO2O2S<b!t6,!#]N,!sy%c!sy&c!#]N%S<dQ!#Vk-!#6B8!t1$!#\S%<!#\S&S<f!sa1k!sa<!%f6%<g!sa+h!v&0<!&vf%<!,8^&S<i!u;-!#]Z:!t&$!#]Z%<!#]Z&S<k!te1m!sa<!#\}%<!#\}&S<m!sa0!#]`8!sa$!#\H%<!#\H&S<o!uH0!#]c8!sa$!#[k%<!+~|&S<q!tD1=!sa<!#[6%<!#[6&S<s!sa1>!sa<!$EK%<!$EK&S<u!sa1?!sa<!#Yl%<!$DP&S<w!sa1@!sa<!#YD%<x!sa+y!sa0!|V9!sa$!$C>%<!$C>&S<{!w$0!#]u8!sa$!$Ba%<|!w$+}!sa$!#]x=!%q7/<|!#]xBS<~!u>01!,I?%1[!t|'=!$o~0!#]}E;O4S=1O3S=2!ss%=2!#]}C!sV%!-qd%=3Q<!,;,7!#]@/!sY%!$NL$Q=4!#]}3<e!#]}$=5!#]}K<!#]}C<O4S=6O!#]}:<!,;B&S=!#S|$!#]}I!%p>K4<!$+L&=8!#]z<!tp$!#]z0=7Q4?Q=5!tw'l!#]zW!tv4=8!#]z<!tT4!#]zQ!%p?$=9!#]z1=9!#]zI!zF$!%P0%=:!#]z7S=;!s;5!s$5!#]G,!/71^HS=!#NOS:!#=tK!#si$3oO5S==!#NP7l!#NP@0O4O1S=>!#NPS;!trR40O5S=?!#NQ&!#NL6g!#NL5_p!#RM&\!#NQV<!ttS1O5S=!/kG$4Q;|!#N8T=!t@S2O5S=A!#N9?2O4S=B!#N9T>!tZS3O5S=C!#N:?3O4S=D!#N:W?!t]S4O5S=E!#N;?4O4S=F!#N;T@!tZS5O5S=G!#N<?5O4S=H!#N<\A!tbS6O5S=I!#N=?6O4S=J!#N=\B!tbS7O5S=K!#N>?7O4S=L!#N>TC!tZS8O5S=M!#N??8O4S=N!#N?TD!tZS9O5S=O!#N@?9O4S=PO3Q3s!#BZ,LO2S=QQ1KQ1L!#y}$=RO2S=S!#A\/!#NO;:O4S=TO1S=UO2S=VQ4vQ=!'O,?!sY%WO2S=XO2S=YO2S=Z!t<,!#NU,!t#%[O2S=\!t#$[Q52O2S=]O2S=^Q!#E</Y!t:<_O2S=`Q1KQ=_!uY&aO2S=b!sg1k!sg<cO2S=d!sg$c!sg&eO2S=f!vB0!uJ%g!sM$W!sM&hO2S=!#NmF!t6$jO2S=k!u`$!#Np$S=lO2S=!#N80!#7k8!sg$nO2S=o!tP$!#N;$S=pO2S=!#M[1:!sg<rO2S=s!sg$!#M^$S=tO2S=u!u`0!#O#8!sg$vO2S=w!sg$!-Y+$S=xO2S=!#LI0!#O,8!sg$!tB${!sg$!#LL$S=|O2S=}!sg1>!sg<~O2S>0!sg$!-LW$S>1O2S>!$-#F:O4S>3O2S>4Q1KQ>3!sg&5O2S>6!sg1@!sg<7O2S>8!sg$7!sg&9O2S>:!sg0<\O2S>;Q1KQ<\!sM&<O2S>=!w20!#O18!t6$>O2S>?!t6$!'w]$S>@O2S>A!sg$!#O7=:!#O7->>!#O7C>B!u001LO2S>CQ=RO2S>D!t}1!#O2D!u2$EO3S>FO2S>G!u7$!'gg$S>HO2S>I!sy0!#O;/!s_%JO2S>KQ4vQ>JQ=XO2S>!tb$M!s_&!sb,H!sb4NO2S>O!tC$!$Ux$S>PO2S>Q!#N1+=_!#OM$>RO1S>S!}G$4Q<!,qI'S>TO2S>UQ!#Nf-=!&L'&S>V!#NfN;!#Nf5!#Pv$2S>W!#NO<<!+_U,S>X!um&>VQ4?Q>R!tc'n!#NR'S>Y!#NUN!te4>W!#NU<!tZ1!#7s$!#NXQ:O!w8$[O3S>\!sg$!#N[&>!&UM&S>]!zC,2!#6E;>^O2S>_!xP$^!|g&`O2S>aO2S>bO2S>cO2S>dO2S>eO2S>fO2S>gO2S>hO2S>iO2S>jO2S>kO2S>lO2S>mO2S>nO2S>oO2S>pO2S>qO2S>rO2S>sO2S>tO2S>uO2S>vO2S>wO2S>xO2S>yQ3sQ=QQ=Rg016<S>zg03@HS>{g03@bS>|p,5fk_ofg03A9S>}O1g00a4S>~g00aSS?0O1O2S?1!sO-BRS?2O!,MO%1Ag01;IS?3!sH'Q>}O1O1S?!&%x'O2S?5Q!sH-!se$1S?6O2S?7g01;iS?8g018;S?9!wA${Q?3Q4vg03CkS?:Q?1Q?5g02I:S?;Q?9!s%&1!3sf'2KLS?<Q?3!s%&1Ag03DMS?=!tg0Q?4Q3|Q1<Q?4O2Q>~Q?0O1!{S+!sA%!u-->OB!u,0Q?6!sf'!u4$?O<p,5Hfk_eO4S?@Q?7Q>z!{w${Q!v~0E0S?AO1!tA'O2S?!t%1O2S?C!s`7FIS?D!s`1E!s`4F!s`+!sc%lv!ui'!s3+?A!sQ%G!s8,D!s8%H!s8,!su&I!#4v$p,5cr!tT%Gb!s@%JO2S?KO2S?L!#W]'1A!xM0A!xM%M!vg/N!vO&O!sY9D!sY%P!sY/Q!sY&R!sY,!s\'!uT,O1S?S!s;/!tL'TO2S?U!s@0!t3&VO2S?W!s@0!zO&XO2S?YQ!uZ%ZO2S?[O2S?\g02H3S?]Q?CQ?LQ?OQ?[Q?8Q!zk1Q?:Q?BQ?NQ!za7Q!z\1Q!zW-!y-$?M!yo'M!zW6!zG8??O<Q?]Q?FQ?KQ?RQ?Z!td:EQ?Q!tdTDO1Q?P!td'P!tdTIQ?JQ!vm$!td:HQ?W!tdJQ?GQ?U!u9M!y7,Q?S!u9'SO2!y=0Q?T!sA'TO2!uA$!y@,Q?V!sC'V!sC1!u^$X!sC'XO2O<g03I;!u_$JQ3|p-0!yZ$Q1X!s1%Q?JO3eO3O6O6O6p,4HresO4S?^Q?\g01=0S?_!zf4`!#?2%!zo%aQ!sI$!|>1b!sI'PO2S?cQ!sl/!{:&d!sI'!{C$e!sI0!|9&f!sI'!|B$g!t70!sl&h!sI'!}H$i!sI0!sl&j!sI'MO2S?k!t7/!}_'l!sI'SO2S?m!sl/!sI'n!sI'4O2S?og01>FS?!'YG$!tm$qQ!#PA$1!ui$r!sU&1!&qe%1!$s>$!#>P%?s!s/'t!sN'!s\$ug01?KS?vg01?gS?w!t,%f1O3pB0000i2M2HapB012MS?xQ?uQ?v!si'!t-+pB1!sF$yQ!to%5DO2S?zQ!td+!#fX$!td$5!'/}'S?{!s/'|!t#&!tO%5D!tO,!tI'}!tI0!sk,!tI'~!tI&4yO2S@0!tI,4yO2Q=R!t8&@!413&@2!tA04y!tA4@3!tA04z!tA2@4f1Q3|g00[YS@5g00\?!vx'O2Q?reS@6O1S@7Q@1f4Q!s3%8Q?{f7!s3&9Q?sg00cJS@:g00]@S@;O1Q1=Q@;O1g00eFS@<Q1<!s3%dS@=!s3'iTS@>g00ffS@?!s;'gQS@@g00h0S@AQ@Ag00hPS@Bg00j8S@C!43G$jcS@DQ1!'9&$S@Eg00nZS@FQ@EO4g00kmS@GO7g010LQ!t'&Q@BO2S@Hg010nf0f!1Ak%g012@S@I!#n/$!s6%`f0f2O2Q@IO3dg013!$9i$Lf1O3O4S@Ji2N4__ffpB212Ni2O8__varmap!s8$Oi2P5__wit!s5$PQ=Qf0i2Q7__arith!s<$Qi2R7__sat12!s7$Ri2S!s7&0!s7$Si2T6!s7$8!s6$Ti2U!s6%7!s6$U!s<'V!s<%9!s6$V!sb'W!ss&1!s7$W!t2'X5cstr6!s5$Xi2Y!s5$5!s5$Yi2Z!s5$4!s5$Zi2[!s5$3!s5$[i2\!s5$!t}%\i2]!s5$!t-%]i2^!s5$!u2%^i2_4cstr!s4$_i2`5Hres!sC%`i2a6Hfk_e!s6%aQ3|Q@5g01RGO2S@KO4S@LQ3sQ=ZQ>x!s/$VQ=YQ!#Bs$?^Q?\Q?`Q?aQ?bQ?cQ?dQ?eQ?fQ?gQ?hQ?iQ?jQ?kQ?lQ?mQ?nQ?oQ?qQ?tQ?xQ?yQ?zQ?|Q?}Q?~Q@0Q@2Q@3Q@4Q!{O$Q!{H$Q!{A$p-0Q1<Q@:Q!{=2dhS@MQ1<f1O2S@NQ!{=,fBS@O!z3,@Q!{-$Q!{%$n6S@P!sB7Q@>!s=9C!tM$EQ@Fg00lMS@Q!zI$4O2S@RO4Q@GO7S@Sg02<SS@T!sk7f3O6S@UO7Q1_Q@AO1Q@SO8Q@HQ@J!wE$N!s+$O!s+$Pi2b4__x!0CX$bi2c4__p!s4%cS@V!v/&!#R{&f0O2S@Wf!#Ja&L!v-%X!#3m,b!s+$cS@Yf0Q4v!#a=<NO4S@ZO1S@[!#a2?!sN$\O2S@]O2S@^Q@[p+02<O!ze%Q!{O%!s+$S!s+$T!s+$U!s2-V!sD-W!sV-X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!zV~!zVA!zY9JS@_!sA$!z_$2O2S@`f1Q!#7,%O4S@a!zn'Q!zi9Q!zd;!yw94O6S@b!{&BR!{&%mSS@c!s7$!#7g$PO2S@dQ!{>&!4=o%2S@eO3!{E+f!zz/f!zz=!zr'd4__x!0@7$d!zx'g!vQ,1Jf2Q4vf!']{%f!%bt&4vf!+j9%f!#|M&!{'1d!{1'h!{1%1LQ@[O2S@iQ@\!zE+!#6;$!zE~!zE;O4S@jQ3sQ=^Q>w!s/$\Q=]!z\~!z\SQ!z8]!yr>g0587S@k!y}%O2Q@FQ@e!yT+lQ@b!yW/l!yWC!yO/!yL/Q4vQ51f0O1f1O2f!yI%Q51f1O1f!yF>!yC&oQ!#54$m!#n?$@nQ!s1$p!0cU$!tO$!#4j~!#4j~!#4jh!y4^!#4'F!y&/o!y#/o!y#[!#3M%!#3G$Q4vf!xuF!#tI&@mO2S@pQ52Q@m!xr~!xrGO4S@qQ3sQ=bQ>v!s/$`Q=a!#BM~!#BMNQ!#B>+!#3<mQ@kQ1<g01@nS@r!s7$dQ12Q1RO1O3S@sO2S@t!yN$!#BG+uQ!#B#0u!yQHcS@v!#Ao/:rf0O2!#Al&:rf1!yM6cS@w!%gL$!#z68NO4S@!$C?$S@yQ@xp+024!#A<~!#A<~!#A<]!yEmU!#3MBg00oAS@zQ@s!y&+{!y#/{!y#K|!y#+f1!0#{$!$=_$Q1Kf1!#TY2!y#+}!#3K$:rQ@xO2S@~!xe~!xeJO4SA0Q3sQ=fQ>u!s/$dQ=e!x|~!x|:Q@vQ!|@+k!|@;A!v{%SA2QA!0q}$!|@~!|@~!|@YQ@|Q!y[-A1O2SA3!v$~!v$JO4SA4!yR$iQ>t!s/$gQ=h!v?~!v?<VQ@Y!y[%@!$&1%A5Q@\p+01l!yA~!yA~!yAe1LQ@\O2SA6!v$~!v$JO4SA7!y8$mQ>s!s/$kQ=l!#@;~!#@;~!#@;JDQ1<Q56!#LL%!#?x'A8!#?x0A8!#9wH!#?u/56!#?u-56!#?u8!#F>%7!#6X;9!$8~$A:QA9p+01h!#?r~!#?r~!#?r~!#?rl!xw$!y,%9O2!y#+;!x|/;!x|Rf1!#Xg$!%D]%4vf1!s2$!x|<6QA!xb$<!xb~!xbJO4SA=!~n$qQ>r!s/$oQ=p!#?o~!#?oEm!|=<!%om$SA?QA>p+01d!#?o~!#?o~!#?of>O2SA@!v$~!v$JO4SAA!yR$uQ>!#Rr$sQ=t!y[~!y[F!$GS8!y[$!%vh$SACQABp+01`!y[~!y[~!y[iBO2SAD!v$~!v$JO4SAE!yR$yQ>p!s/$wQ=x!#FL~!#FLD!$MG8!y[$!%zO$SAGQAFp+01\!#=O~!#=O~!#=O~!#=OnzQ!#\`/!5$&$!#=W&H!#=W-H!#VNIAI!#VN3!%UQ&Kf1!$-g2!#VN&AJ!#IV'AFO2SAK!xp~!xpJO4SA!#~:$}Q>o!s/${Q=|!#7$~!#7$E=!|K<M!#7$%NQAMp+01X!#7$~!#7$~!#7$fMO2SAO!v$~!v$JO4SAPQ3sQ>2Q>n!s/$0Q>1!y[~!y[G>!y[<Q!y[&RQAQp+01T!y[~!y[~!y[iQO2SAS!v$~!v$JO4SAT!yR$6Q>m!s/$4Q>5!y[~!y[G?!y[<!0bL$SAVQAUp+01P!y[~!y[~!y[iUO2SAW!v$~!v$JO4SAX!yR$:Q>l!s/$8Q>9!y[~!y[G@!y[<Y!y[&ZQAYp+01L!y[~!y[~!y[iYO2SA[!v$~!v$JO4SA\!yR$=Q>k!s/$;Q><!y[~!y[F!$x08!y[$]!y[&^QA]p+01H!y[~!y[~!y[i]O2SA_!v$~!v$JO4SA`!yR$AQ>j!s/$?Q>@!#QL~!#QLD!$sa8!y[$a!#QL%bQAap+01D!y[~!y[~!y[ZAIQ!#N\-aO2SAc!v$~!v$JO4SAd!yR$BQ>i!v6~!v6;!$6:%bQ@;g00b2SAeg00^XSAf!$U2$_ASAg!s1&j!s-%BWSAh!$DH&Aig00`KSAjQ1<!$jg,AkO3SAlQ!s>%?0O2SAmO3g00b^SAnO2SAo!#U|&O3SAp!$9mN!$,+CkFSAq!$9X,Ar!#UZ+r!$9VH!v9'XQ1<f0!1lK'<f1f!$uo'!$9L-f0!$x;+Aa!$|o@SAs!$}^9!}a$tp+01@!zT~!zTBSAu!zR$DQ>h!s/$CQ=R!#5/~!#5/:!#\32!$MI$!y5,!xv@!$8{$E!xq&!xa;Q>Cf!$XE$!#5_~!#5_:@KO4!w$$IQ>g!s/$GQ>H!#9:~!#9:E!%'vD!zd$vO3SAw!%&N$AxQAwfw!#co~!#co~!#co~!#co}7!#co/y!#co-y!#zHT1Kf!,%X$SAz!#co&!s5%{!#zN:1LQAwO2SA|!xm~!xmG!|T&MQ>f!s/$KQ>L!|T~!|TC4v!%4Q0!|:%}Q@]O2SA~QA}fs!#I:~!#I:~!#I:XgQ!$ZD,A}O2SB0Q@\!v$%!$N$~!$N$A!yD$UQ>e!s/$QQ>!#]8$OQ>P!#3Y~!#3Y;!s%e!#4Cs!$U:<!$btO5O6SB1!s[R6O6SB2!s[R7O6SB3!s[R8O6SB4!s[R9O6SB5!s[R:O6SB6!s[R;O6SB7!s[R<O6SB8!s[R=O6SB9!s[R>O6SB:!s[R?O6SB;!s[R@O6SB<!s[RAO6SB=!s[RBO6SB>!s[RCO6SB?!s[RDO6SB@!s[REO6SBA!s[RFO6SB!~L=!s=QS!t4;GO6SBCO7!sF;HO6SBD!sF=IO6SBEO7!s$K!$vHG!#A,-i2e4__p!$nR$ei2f4__p!3B[$fi2g4__p4!s4$gi2h4__p5!s4$hi2i4__p!2BR$ii2j4__p!2BZ$ji2k4__p!2Bb$ki2l4__p!2Bj$li2m5__p1!%+8$mi2n!s5$!$wn$ni2o!s5$!t]%oi2p!s5$!t^%pi2q!s5$!t_%qi2r!s5$!t`%ri2s!s5$!ta%si2t!s5$!tb%ti2u!s5$!tc%ui2v!s5$!td%vi2w5__p2!td%wi2x!s5$!td%xi2y!s5$!td%yi2z!s5$!td%z!#:7U!s%5!#EQ+Jf2Q1Jf3Q1Jf4Q1Jf5Q1Jf6Q1Jf7Q1Jf8Q1Jf9Q1Jf:Q1Jf;Q1Jf!sb$=Q1Jf>Q1Jf?Q1Jf@Q1JfAQ1JfBQ1JfCQ1Jf!%QD&1JQ@WfEO2fFO2fGO2!s$KQ!$|/6!s+$e!s+$f!s+$!3Ry$h!s+$i!s+$j!s+$k!s+$l!s+$!2}I$!2}w$o!s+$!2~F$q!s+$!2}Z$!2}|$!2~P$u!s+$v!s+$w!s+$x!s+$y!s+$zf!']B$!%P}&@\!%P}&BF!%P}NO!%O>$SBG!%xhEOO4SBH!%QB$BI!%QB;SBJ!$~n9!sg$!1`j2JQBF!'7k'Q@x!%Ss$BL!s7&A>!%y>W!uO+M!uO,BI!%Qj;SBNQBK!%yD`!'p|$BO!%yD1BOO2SBP!%yGGNO4SBQO2SBRQ1KQB!$$[%BS!zP,SBTQ5JQBL!&#ZK!w<$UO3SB!,-Q&BKO2SBW!%;B'BX!t}$H!#K}2B!'{1$!wj$0QA~O2SBZQ1JQA|QAxO2SB[!uH,!+O&7!uH%!,%}%B!$Zd$O2SB!2q5&AtQAsO3SB^!s}$cQAbO2SB_!s4$_QA^O2SB`!s4$[QAZO2SBa!s4$WQAVO2SBb!s4$SQARO2SBc!s4$OQANO2SBd!s4$KQAGO2SBe!s4$DQACO2SBf!s4$@QA?O2SBg!s4$<QA:O2SBh!s4$6QA5O2SBi!s4$3QA!u/$jQ1JQ@~Q@yO2SBk!s4$pQ@nO2SBl!s4$iQ@!u+$mQ!%\f'4C!$yg$B!sM$o!v&$!%eh%BpO2SBqQBYp+040OIpB!#Y<~!#Y<~!#Y<U!s%e!#La~!#LaG!#LF<!#L'<!#Kh<!#KM<!#K2<!#Jo<!#JT<!#J9<!#Iv<!#I[<!#I@<!#H}<!#Hb<!#HG<!#H+<!#Gi<!#GN<!#G3jBCQAyO7QBDO7Q!#F:W!#`AKB012!2\G$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$r!s+$s!s+$t!s+$u!s+$!6Mf$w!s+$x!s+$y!s+$!#D+~!#D+|fEQAz!#D+U!#d,6!s+$!#D+~!#D+HBTQBX!#9V%BYO2QBZQB[QB]QB^QB_QB`QBaQBbQBcQBdQBeQBfQBgQBhQBiQBjQBkQBlQBmQ!#9t~!#9tJO4Q>S!#9y~!#9yzQ!#xy%!#|:+QAeQAfQ1<Q!#{^'!s%+?0O1O1SBrO1SBsO1SBtO2SBuQAlO3QAnO2!#{^+!#:m+!%D1$!s+5!#ui$f4Q!%DS-4O2SBvf4!%DS+O4!s4/f2!s2-1!sq;!t%83O2SBw!t%1O4O4!#<\Ag00i0SBx!#6R8!#o^?!%Dy$!6[O'!6[s'ByO1O1O2QAq!%EF,!s%$ByO1SBz!sF%!#p/%O6SB{!#V$+!#>ROB2!sW;!sy/fO8O7SB|!t3[!#>O~!#>O~!#>O~!#>O~!#>OQBC!s@<D!s@<E!s@;!#^99JO6SB}!su<|!s^;KO6SB~!#?UD!s$'SC0!zeC!sH/fO8!s$%!$/`Fi2{4__x!#[p${i2|4__x!#]U$|!s+$!#@R~!#@RF!#80T!s%2Q!#8?/XQ1<f2f3O3g013kSC1!#V>'f!&R$%f3f4O3Q!s@+4vf2!%QR%!,%H2!#A%hfEQ1JfFQ1JfGQ1JfHQ1JfIQ1Jf!#AD&!'ox%f4f5!th2!&VZ%f4!th/fKO2!s$KQ!u7~!u7%fK!u<&!&Wf%f5f6!u<24!u<&5O2O2SC!u?,LO2!s$KQC!$e}+!s+5!$7a'!s+${!s+$|!s+$!#DN~!#DNE!#aN1BK!#aN&C3!#aNN!+M2K4!+M2'C!,0'=!#aE8PO4SC!'tI,SC!&;[&C!'r5+Q!#bP$3SC!&]F&!$}_8OO4SC8!#abW!uc4C!,0t=C!'vJ`4!+Ma$C!&[z2C!&[zJ!u^$!&[z%C!&[z-SC;O2SC<!si+!&;32BUO3SC!'tG%C=QBW!s]%>Q!&<^8!sV%!/4W%C!0:f&SC@Q!#a&A!tq$!'t#%C!'t#&SC!3@b&!$@L8!0k@/!$KR8!s~$C!&?FCCD!uG,C!,xT%CC!&ho&CE!w$-5!t5<!'r`%CF!u5+G!um-@!s^<!'r$%C!'r$&SCI!s^-?!s^<!'qH%C!'qH&SCK!s^->!s^<!'ph%CL!s^+M!s^-=!s^<!'o=%CN!s^+O!yM-;!s^<!'nj%C!1Gt&SCQ!t>-:!s^<!-yu%C!2JA&SCS!s^,C!/Hd%C8!sD+T!sD&!&LQ;!s|$!-x8%CU!&t@&CV!u<,B!'t\%B!'t\$SCWO2SCX!tE,!%Jy8!t#$!+f&%CY!t_+Z!s^,B!xS&B!xS,!#i~&!1`wB!t+%\O1SC!2C_%C]!&xn&C^!u2,4{Q!sL%!&z7%C_!}e+`!sL-C!sL&!+`0%C!2;F&SCb!u~-!'mV%B!,kZ&SCcQ44QBHQBKQBVfDfpp+02Ep+041O!#Cb$!#UZ~!#UZ9!&%#$!$6V%XQ>dQ>V!#hd~!#hd~!#DP'!$QS-!#SQ$`f1QBw!#S<CQ!#S7`!$Sh$CdQAq!$L7+O6SCe!#QYC!#J19!s_-!$EBAAqQ!%rw%eQCd!$E=+CfO8SCg!#S&Z!#k/~!#k/~!#k/~!#k/~!#k/~!#k/%!#S^pCgQB}!#R\Dh!s5/!zK~!zK~!#nb=!&,TCQCd!}G+iQB~O7Q!v1:C!#UQO!s+${!s+$!#ng~!#ng~!#ng9!s%$4B!#Pq'SCjQ4E!s5-k!#U_&Q4}f3f4O2O3SCl!#Ua/!#o;n!#S#;!#U-&Q1LO3SCm!tr-n!#W4&Q4}f4f5!tr%o!sE%f!,?l%!s$IQ!uC>!#?]'f5O2SCpf!&P^$!#Wgn4F!uM-q!ui+4}f5f6!uM%r!uM&!#W_MO2Q!s]'!#UHK!#rj~!#rjNCWQC<Q1JQCcQ5JQC7!$2:KP!'2n,C!+L|/SCsQC>QC@QCBQCDQCEQCGQCIQCKQCMQCOQCQQCSQCTQCVQCXQCZQC[QC^QC`QCbQBKQBJQBGfDfl!#E4~!#E4PQ3sQ>ZQ>cQ>Y!#E2~!#E2}!#bb3!s%%!#t%1g!s+$i!#t25BtO1SC!s'$uO1SCvO1!|C%wQAk!#t4%SCx!sx&!s/+!t%;Cv!sd%y!s6&BsO2!sl+z!sc3Cy!t3/{!t&Cu!t&%|QBu!s[+}!th'!sd+o!t44|!t4/~!sW'~!sW4o!sr3!un5!u:+!tG6!uL/!us%rO2SD0!tI'D1!th7!uQ%t!vE,D2!sw6!uh,D3!sE4wQ!t3-4!sE&!s/+!t<0m!sN+5!uu<!wF5!tL%!sb,6!t2'6!sb3!s}+!u<+!ul+!u/+!tq/!#z~'!s$e!#{hK6QBvO4f6!#{L0!sO8!#{6-6O2!sZ/!sh1!#|+53!sz;!st$5O2!sh3!#OkD!#Fh:eg00oh!#D0U!#{s0!7Xl'SD7!#|@6QQ!#|81!#}FL!sw0!#Q7'7O7SD8!#Q9Y!s_-CfO8SD9!#I4Z!#Oc~!#Oc~!#Oc~!#Oc~!#Oc~!#Oc%!#|$=~!s@;!#|?9LO!$e9RM!sX=D9!s[;NO6O7!s$CSD:!s5/!{W~!{W~!#4w=i!v<;OO6O7Q!ut:!#QP[|i2}4__x!$^A$}i2~4__x!$^@$~!s+$!#Qr~!#QrKi305__p24pB0130!#DQU!s%8Q!#Df5JQCj!#vk'f3!#~P$!0Mi'Ck!sB,4f6O3Q4F!#MB$!#R<,!#~-~!#~-%fLQ1Jf!'0_&Cn!td,5f7O3Q4!/ro$!#R-'NO2!s$OQ!u7>!t?$pfP!sL%!u?mfN!t''q!uD,6f8!%8;'7!#zk+!#R/'OO2!s$O!#R1T!$$S$}!s+$~!s+$!#RC~!#RCKpB1130!#RI%;QC6Q!#QUa44QC8!#oi&NQBMfDfh!#Q^,!#Pz$!#Q^~!#Q^D\Q>bfO!s1$]Q>a!%C%~!%C%<!$XkU!%3QE!&-k$D!&-k+D;!#8''D!&-iCQ1<!%39%!&w1$f1!s0$!{?/f0QBPf_O!&n`$!$^N~!$^N:3sQ>_Q>`!%U1~!%U1ABSQBQf^!%Ta~!%Ta~!%Ta_BR!ur~!urG!$LL&!s$'SD<!s93!s$5SD=O4Q1JQ!'RP$!'Q@$!'Pj$!'P/$!'OL$!'O'$!'NH$!'Me$!'M&$!'LG$!'Kd$!'K%$!'JF$!'Ic$!'IB$!'H_$!'Gk$=0Q>h!#9=DSD>O!#AI%!4>2b2Bf;f:f0f1f2f3f4!4@'+!4>+%!4@wY!t/,3!44?$jp!4qR&ap!3vl&cp!3w$&ep!3w<&gp!,L+%1iOAi312HhpB0131f0O!,V%%p!+>U$CQ;<O1O3SD?!+o[+<1Q<3Q<5Q<7Q<9Q<;Q<=Q<?Q<AQ<CQ<EQ!+9d'!,+u;oO4O1SD@Q!'jZ~QD@!'jZ&DA!'jZ8Q!'j7~S!v^$cO1p!'j<%DB!'j<~!'j<`!wq;!+=%$!s/%5SDC!'jX~!'jX+!t\<2!t\'2O5SDD!t\&!'jZ~!t\?3!t\'3O5SD!'i?&!'j\~!'j\$!t_<4!t_'4O5SDF!t_'!'j^~!t\>5!t\'5O5SD!'jz&!'j`~!'j`,!td<6!td'6O5SD!+E}&!'jb~!'jb,!td<7!td'7O5SD!'lb&!'jd~!t\?8!t\'8O5SDJ!t\'!'jf~!t\>9!t\'9O5SD!'n:&!'jh34C!'h~$DLO2SDMQ1KQD!'jp%DNO2SDOQ!'U`$DMQDN!%Qf~!%QfABpQBn!|s$!#E}~!#E}~!#E}`o!uu~!uuJO4SDPQ!#EP&DOQ!#Cu~!#Cu~!#CuRp!#Co'!4\K'1021100!4[-$i322H!v#$32!#D=00!,^7$4?Q;:Q;;Q!,56&!,4~'4@Q!+f0i4@Q!+ei0DQ!#3~R0!s~:!+ei'<4O3SDR!#6\R1!s~;!+eO&<6O3SDS!#9BZ2!t-;!+Hk&<8O3SDT!#<0Z3!t-;!+ds&<:O3SDU!#>nR4!s~;!+dY&<<O3SDV!+d?j4@!+d?+<>O3SDW!#D0R6!s~;!+c}&<@O3SDX!#FfR7!s~;!+cc&<BO3SD!'l{&!+cI`4@!+cI+<DO3SDZ!+c/,Q!+bdj4@!+bdeD[!+bds4@Q!+bH:Q!+a}j4@Q!+aa~!+aaL4@Q!+aE'!+a'k4@Q!+`g'!+`Mk4@Q!+`1'!+_on4@Q!+_S'!+_9k4@Q!+^u'!+^[s4@Q!+^?'!+]}s4@Q!+]a'!+]Gk4@Q!+]''!+\ik4@Q!+\M'!+\3&!+[y$!+Zo$!+ZG$!+Yj$!+Y5$!+Xr$!+X=$!+W`$!+W'$!+VN$!+Uq$!+U<$!+T_$!+T&$!+SM$!+Rp$!+Q|14@!$`b$4@!$a$&D\Q!+Ia~!+Ia5D]!#5LR:!vl:!+ID:!#]hk4@Q!+H\~!+H\L4@Q!+H?t4@Q!+Gz'!#\+k4@Q!+GC'!#[Kn4@Q!+Fd'!#Zjk4@Q=!#Z1{4@Q!+EN'!#YPs4@Q!+Do'!#Xok4@Q!+D8'!#X6k4@Q!+CY'!#WU&!#oL~!#oL+!#5L'AhQ15O1SD^O2SD_Q1KQD!+0b%D`O2SDaQ>hO2SDbO2SDcO2SDdO2SDeO2SDfO2SDgO2SD!sI$iO2SDjO2SDkO2SDlO2SDmO2SDnO2SDoO2SDpO2SDqO2SDrQ!'hS'DqQ!'YQ'DpQ!'MD'DoQ!'A3'DnQ!':b'DmQ!'4S'DlQ!'$f'DkQ!&z='DjQ!&sl'DiQ!&jS'DhQ!&d&'DgQ!&]Y'DfQ!&W0'DeQ!&P_'DdQ!&J6'DcQ!&Ce'DbQ!&<E$!v?$!s/$_QD`!&<E~!&<E}DQ1<QD^!$Ej,!&<M9D_!&<M~!&<MF!#y%Hs!#y%~!#y%2D\!#y%It!#\2~!#\2~!#\2ZQ!#xf'!#[C$DQQDRQDSQDTQDUQDVQDWQDXQDYQDZQ!#Of'D@Q!#A@l!#x&~!t2+B!#A@~!#A@M!#w#t4@Q!#vFt4@Q!#uew4@Q!#u+t4@QD!#A@~!#sj|4@Q!#s1t4@Q!#rPt4@Q!#qo3DOQDrQDPQ!#7t&DOQ!#6A~!#6A~!#6A\!#kM8p!#kG'!sF9Q!$s=,!tZ$O2!,g&%!+X@$!$KQ$!%52-!$0W8`O4SDuO1SD!/Y}%D!/Y}@!sV$wO2SDx!t31!%7+,!sv%y!sv&y!3pfE!s}%zO!0G6&!-5;8!1Zj4D!-H5%D!2z{L!t9%!0[h%D{!2N-E!sX%|!tk+!-4j8!tk5!-4Z8!ss$!-FL%D!2z~F3!1a&C3!1a&C3!1a&C3!1a&C3!1a&I!uX%!-HF%D!-HFJ!1a&/D!2z~Ip+01oO!/P}S`O4SE0O3SE!-H1%E!-H1D!sV%2!yM%E2QD!2{'7!$y4/!sY%!-H1%E!-H14Dz!%M{$E4!$yq$;3Q:p!%WB/!sR-!/aZ&SE!,'3&!%PbF3!1`W6!-IQ$2SE6!%PK<:o!&2P3E5Q4?QE!#@X&D|!%O^V!t_5E6!%O^<!tT4!-2$Q!1`D$E!7r0&!%O^&E7!-ZeC!1`DE!s$7e!x|0!$-N7!#;{81!1`k6!{E$!$/O5p+023!tt%5O5O5SE8O4SE9O1SE!%Q\%E:!#8T9!sL%!2sU%E!2sU<Q!sz%<O2SE=O!#88:!st%>!st&>!#88B!s{&?!#86=!sI$!~12E!/R=%E<!#84H!t5&!-HM%E!4%XC!sV&A!#80=!te7!#8-4!so&!-HV%EB!#8+B!s|-!#8&7!sF2?!sFB@!sFA!#CG5!uL6!#7z4!uL&!%U+%EC!#7xE!sY$!#3x+ECQ!/t>Z!tq8!#81@!t~&DO3SE!-Jk%EE!#8/D!sV$F!yJ&FQ!{\0!#8/9!sY$!-J^%EG!#8/3E!/Yr$SEH!%2zG!~x:l!~x92!-=J:4!#6e$!~x&!/Im@QEIO4SE!2o,<E!2|f&SEK!#9nJ!s{$O2!%cPC!sN$!#:%%L!#:%<EJ!#:%4KQ4?QE!5Y2%QEA!#:%S!tr6E!4&&=E!2o-]!{$%3SE!4&$2E!4&$@!{`&O2!s$Se!-pS6!{z%NeQENei336HagainpB0133i345Hple!s5%4!5mQBi355Hpat!$UJ$5!sUE67Hout!t-'6!5m-6!sW176Hin!sV'7!sVE85Haout!sU$8!sU'1!sU<95Hn!sU'9!t+E:4H!vI':!sTE;4Herr!sT$;!sTE<5Hseek!sU$<!sUE=5Hskip!sU$=!sUE>6Hrese!u`%>!sVE?6Hstra!sV%?!sVE@6Hlevel!sV$@!sVEA5Hpas!t,%A!sUEB4Heof!sT$B!sTEC6Hstar!t+%C!sVED4Hhow!sT$D!sTEE7Hdirec!t,%E!sWEF5Hwan!sU%F!sUEG5Hsiz!$An$G!sUEH3Hfd!sS$H!sSEI5Hmod!t&%I!sUEJ4Hpos!sT$J!sTEK5Hnex!u^%K!sUEL5Hhav!tZ%L!sU?2!sU$M3Hg'pB213M!sY$1!s+$2!s_+!#3z9!s+$!5|Yci!5y$$Gp+01EfxfpfhfdfT!5|[&!5|YV!ub1!5|$-!s+$G!sLH!5|H=Q3sQ4rQ4sfzfyO4O4f3f0O!v$%Ef0O1!vw'N1!sr$3N!sA$KO4i3O3_H!sP$3O!s;$6!uOH7!sLH8!sLH!#73C!s+$!#7'EP3_H5!uA$P!sSEQ3_H!%+c$Q!sSER3_H3!sS$R!t{H;!sLH!#8IES3_H2!tG$S!syH!#8mET3_H!|_%T!syH>!sLHC!sLH!#6q?2!sL'?i3U2H!#;e$U!s8$@i3V3He!#<O$Vi3W3Hhi!s3$Wi3X3Hnz!s3$Xi3Y3Hm!#8,$Yi3Z4Hgo!sn%Zi3[4Hap!s\%[i3\4Hrng!s4$\i3]5Hdisj!s5$]i3^2H!sx%^i3_4Hmem!s4$_i3`7Hfield!#6$$`i3a3Hz!s3%ai3b2!&nm$3bi3c2!+fA$3ci3d4pad!s4%di3e4pad!v5$3ei3f2ao!s2$fi3g3r!#;o%gi3h4!#;}'hi3i3!#;\&ii3j3!#:c&ji3k2t!sg%ki3l2t!uX%li3m2n!s>%mi3n2n!s>%ni3o4!#?4'oi3p5!#<-+pi3q4out!sC%qi3r3in!s3%ri3s3n!#8@%si3t2m'!s2$ti3u1!v=%ui3v2s!s=%!%6o$!#6&$1o").
Qed.

Lemma gpe_envA_perm : forall (Σ : rts RT) c s m O O' sp tp lo, Permutation O O' ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo -> env_A addr env cl_live cl_frames RT Σ c s m O' sp tp lo.
Proof.
  intros Σ c s m O O' sp tp lo HP (He & Ht & Hl & Hc & Hf & Hb).
  pose proof Hlaws as (_ & _ & _ & Lperm & _).
  split; [exact (Lperm _ _ _ _ _ _ _ _ HP He)|]. split; [exact Ht|].
  split; [exact (Permutation_Forall HP Hl)|]. split; [exact Hc|]. split; [exact Hf|].
  rewrite <- (Permutation_length HP). exact Hb.
Qed.

Lemma gpe_owned_err : forall (g g' : G), err_result g Z_OK g' -> g_msg g' = None ->
  owned (Some g') = (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ gpe_orest g.
Proof.
  intros g g' (h' & e' & mg' & -> & _ & _) Hm. cbn in Hm. subst mg'. reflexivity.
Qed.

Lemma gpe_lk_perm : forall (L L' : list (Z * Z)) (O1 O O' : list (ptr * Z)), Permutation O1 O ->
  live_keep addr L L' O O' -> live_keep addr L L' O1 O'.
Proof.
  intros L L' O1 O O' HP H p k Hk HL HF. apply H; [exact Hk| exact HL| exact (Permutation_Forall HP HF)].
Qed.

(** gzputc's contract on the ASan image, in the refund form (1.4): the head (the frame and the fake frame), then NULL
    (-1), not writing or an error with no EAGAIN pending (-1), or gz_error(state, Z_OK, NULL) and then a pending skip
    ([gpc_seek]) or none (the test on size, [gpc_from494]). *)
Theorem gzputc_okA : gzputc_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                       frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof.
  unfold gzputc_stmtAr, call_contract_Ar. intros f file cv Hcv Hroom Hapi Hszf.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([Hf Ha0] & Ha1 & Hwr & Hec).
  rewrite gzw_wz in Ha1. subst a1.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  (* sp as the word of its value everywhere, so the post is [gpc_Q] at [wz usp] *)
  set (usp := bv_unsigned sp) in * |-.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Henv, Hcall, HA |- *.
  assert (USP0 : 0 <= usp) by (clear - RSP; lia).
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  assert (LOU : lo + 112 + RT_STACK <= usp) by (destruct Hstk as (Hs1 & _); lia).
  assert (FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat) by (destruct Hres as (Hf0 & _); lia).
  pose proof (proj2 (proj2 (proj2 Hres))) as Hcri.
  assert (CRED : 1 <= rt_credit RT Σ).
  { destruct f as [g|]; [|cbn [cr_flusho] in Hcr; lia].
    destruct Hf as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _]. pose proof Hgok as Hgo. gz_ok_parts Hgo.
    pose proof (cr_flusho_nonneg C KC phi PHI0 HC HKC Hphi HPHI0 (cr_of FGz_init) g Hcri ltac:(lia) ltac:(lia)). lia. }
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMc mo0 cf HAp); [| split; reflexivity].
  eapply cps_conseq;
    [exact (gpc_head RT AF SM0 Σ (pin PMc mo0) ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo
              (pin_fdfs_only PMc mo0 Hfd) (pin_mat_stable PMc mo0 Hms) HART MI ST0 LOU USPH USP16 LOW FRMAX CRED Htp
              t0 t1 t2 a0 (wz cv) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    | intros c0 H; exact H |].
  intros c3 (Σ1 & sp1 & fA & m3 & str & t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HA3 & HH).
  do 2 eexists. split; [exact HA3|].
  destruct HH as (FRS1 & LV1 & SP1 & VS1 & CR1 & ART3 & MI3 & WM3 & HSP & SP32 & F0 & F64 & FLO & FPL & STK3
                  & (j0 & jg & SL3 & GAP3) & SAV3 & (str' & HD3) & SH3 & AG03).
  assert (CL1 : incl (cl_live c) (rt_live RT Σ1) /\ incl (cl_frames c) (rt_frames RT Σ1)
                /\ (length (rt_live RT Σ1) <= length (cl_live c) + length (owned f))%nat)
    by (split; [rewrite LV1; exact Hcl| split; [rewrite FRS1; apply incl_tl; exact Hcf| rewrite LV1; exact Hbd]]).
  assert (FRESH : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)).
  { intros x Hx. destruct (newframe_apart RT AF Σ Σ1 m3 fA 0 usp x ART3 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
    change (fs_size 0) with 64 in N1, N2. rewrite (shad_add fA 64) in N2 by lia. change (64 / 8) with 8 in N2. split; assumption. }
  (* gzputc's frame from sp1, the stack to usp *)
  assert (STK3' : stk bsegs m3 lo (usp + -72)).
  { apply (stk_merge bsegs m3 lo sp1 (usp + -72)); [exact STK3| | destruct HSP; subst sp1; ul].
    apply (stk_merge bsegs m3 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
    - pose proof (stk_of_rw_cells bsegs _ _ _ SL3) as S. cbn [cells_size csize Nat.add] in S. exact S.
    - pose proof (stk_of_rw_cells bsegs _ _ _ GAP3) as S. cbn [cells_size csize] in S.
      rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
      replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
  assert (STKu : stk bsegs m3 lo usp).
  { apply (stk_merge bsegs m3 lo (usp + -72) usp); [exact STK3'| | destruct HSP; subst sp1; ul].
    pose proof (stk_of_rw_cells bsegs _ _ _ SAV3) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
    replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
  (* the env at m3, by law_A_keep from the entry *)
  assert (AGR3 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                   aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                   outside (fp_of addr (owned f)) (bv_unsigned a) -> m3 a = m a)
    by (intros a H _ _; rewrite EUSP in H; exact (AG03 a H)).
  destruct (HlawA Σ Σ c s m (owned f) (wz usp) tp lo s m m3 (owned f) (wz usp) Henv HART (Z.le_refl _) Henv HART
              AGR3 WM3 MI3 ltac:(rewrite EUSP; exact STKu)) as [Henv3 Hfr3].
  (* 1.4: errno's cell, kept by the head (the client's static memory) *)
  assert (Hec3 : errno_cellA m3).
  { destruct Hec as [v Hv]. exists v. apply (GzCall.rw_cells_agree bsegs m m3 _ _ Hv). intros x Hx.
    cbn [cells_size csize Nat.add Z.of_nat] in Hx. apply AG03. right; left. apply gpc_errno_static. lia. }
  pose proof (Lmono _ _ _ _ _ (wz usp) (wz usp) [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)) as Hfr3E.
  (* the fake frame's first word and its shadow, as 8-byte blocks; the local byte's shadow *)
  assert (HD3' : rw_cells bsegs m3 fA [CB 8 (cells_bytes [C8 (wz 0x41b58ab3)])]).
  { unfold ggc_hd in HD3. change [C8 (wz 0x41b58ab3); C8 (wz str'); C8 (wz GPC_B)]
      with ([C8 (wz 0x41b58ab3)] ++ [C8 (wz str'); C8 (wz GPC_B)]) in HD3.
    apply rw_cells_app in HD3 as (HD3a & _). exact (rw_C8_CB m3 fA _ HD3a). }
  assert (SH3' : rw_cells bsegs m3 (fA ≫ 3 + 2147450880) [CB 8 (cells_bytes ggc_sh)]).
  { pose proof SH3 as S. apply (rw_cells_merge bsegs m3 _ [] ggc_sh []) in S. exact S. }
  assert (SHB3 : bytes_at bsegs m3 (fA ≫ 3 + 2147450880 + 4) [Z_to_bv 8 1]).
  { pose proof SH3 as S. unfold ggc_sh in S.
    change [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 1);
            C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]
      with ([C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15))]
            ++ [C1 (Z_to_bv 8 1)] ++ [C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]) in S.
    apply rw_cells_app in S as (_ & S). cbn [cells_size csize Nat.add] in S. change (Z.of_nat 4) with 4 in S.
    apply rw_cells_app in S as (S & _).
    pose proof (rw_cells_bytes_at bsegs _ _ _ S) as Hb. cbn [cells_bytes cbytes app] in Hb. exact Hb. }
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzputc. cbv beta iota. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. exact (gzputc_wnull (wz GPC_RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz str)
                             (wz GPC_B) (wz (-13)) a4' a5' a6' a7' (wz fA) (wz cv) (wz fA) (wz (fA ≫ 3 + 2147450880))
                             (wz SHB) s8 s9 s10 s11 t3' t4' t5' t6' F' fc m3). }
    intros c4 HA4.
    eapply (gpc_finish (cr_flusho C KC phi PHI0 (cr_of FGz_init) None + C + 1 + cr_of FGz_error)
              (fun r => cr_backo C KC phi (fst r)) (lv_of FGzputc)
              (fun r0 q0 n0 w0 => rapi None 1 0 r0 q0 n0 w0 /\ sz_keep None (fst r0) /\ errno_cellA n0) None (None, -1)
              s s c Σ Σ1 PMc mo0 m m3 fA lo) with (v := wz (-1)).
    - exact Hfd.
    - exact Hms.
    - exact Henv.
    - exact HART.
    - exact Hcall.
    - rewrite EUSP. exact LOU.
    - exact FRS1.
    - exact SP1.
    - exact VS1.
    - cbv beta. cbn [fst cr_backo cr_flusho]. rewrite CR1. clear - HC Hcr_e. lia.
    - rewrite LV1. clear. lia.
    - exact (live_keep_eq _ _ _ _ LV1).
    - exact F0.
    - exact F64.
    - exact FLO.
    - exact FPL.
    - rewrite EUSP. exact FRESH.
    - exact ART3.
    - exact MI3.
    - split; [exact Henv3| split; [exact Htp| split; [constructor| exact CL1]]].
    - exact Hfr3E.
    - exact Hec3.
    - rewrite EUSP. exact STK3'.
    - rewrite EUSP. exact SAV3.
    - exact HD3'.
    - exact SH3'.
    - intros m' _ _ Hec'. split; [| split; [intros _; exact sz_ok_none| exact Hec']].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [clear; lia|]. split; [exact (gz_step_same None 1 ltac:(lia))| intros g' Eg; discriminate Eg].
    - exact Hfc.
    - rewrite EUSP. exact HA4. }
  (* a handle: carried to m3 (its blocks are live, so the client's memory at Σ), its head cells *)
  assert (KEEP03 : keeps bsegs (fp_of addr (owned (Some g))) m m3).
  { intros x Hx. split; [| intros Hw; exact (WM3 _ Hw)].
    destruct (outside_dec (fp_of addr (owned (Some g))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2. subst lo' hi'.
    apply AG03. right; right; left. exists (addr (fst pn)), (snd pn).
    split; [rewrite Forall_forall in Hlive; exact (Hlive pn Hpn)| lia]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m3 file g Hf
                (proj1 (Hapi g eq_refl)) KEEP03) as Hf3.
  pose proof Hf3 as Hf3'. destruct Hf3' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  assert (Henv3' : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) (wz usp) tp lo).
  { split; [exact Henv3| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
  assert (INA0 : In (addr (g_self g), 248) (rt_live RT Σ1)) by (rewrite LV1; inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  set (A := addr (g_self g)) in *.
  assert (INA : In (A, 248) (rt_live RT Σ1)) by exact INA0.
  pose proof (af_live_range RT AF Σ1 m3 _ _ ART3 INA) as (HAp0 & HAe & _).
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (_ & _ & _ & _ & _ & Hfskip & _).
  (* 1.4: the head's pad bytes, with again at pad0's offset 8 *)
  assert (LP1 : length pad1 = 4%nat).
  { pose proof Hhead as [[Hwf _] _]. unfold gz_head in Hwf. cbn [cells_wf cell_wf] in Hwf. clear - Hwf. tauto. }
  assert (LPa : length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat).
  { pose proof Hhead as [[Hwf _] _]. unfold gz_head in Hwf. cbn [cells_wf cell_wf] in Hwf. clear - Hwf. tauto. }
  assert (LP0 : length (pad0_14 g pad0) = 16%nat).
  { pose proof (gpc_pad0_len_le g pad0) as L. pose proof LPa as L2. rewrite length_firstn, length_skipn in L2. lia. }
  pose proof (gpc_pad0_again g pad0 LPa) as HAG.
  destruct (not_writing g) eqn:Enw.
  - (* not writing, or an error with no EAGAIN pending: -1 *)
    unfold gzputc. cbv beta iota. rewrite Enw. cbv iota. rewrite gret_mret.
    assert (Hmt : g_mode g <> GZ_WRITE \/ (g_err g <> 0 /\ g_again g = 0)).
    { unfold not_writing in Enw. apply orb_true_iff in Enw as [E|E].
      - left. apply negb_true_iff, Z.eqb_neq in E. exact E.
      - right. apply andb_true_iff in E as [E1 E2]. apply negb_true_iff, Z.eqb_neq in E1. apply Z.eqb_eq in E2.
        split; [exact E1| exact E2]. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. eapply (gzputc_wnotw RT AF A);
        [exact HAp0| exact HA8| ul| exact ART3| exact INA| exact Hhead| lia| lia| exact LP0| exact LP1| exact HAG
        | lia| exact Hmt| exact MI3]. }
    intros c4 HA4x. destruct (ASTA_unpack RT Σ1 _ _ c4 HA4x) as (ms4 & (a2x & a3x & ->) & HA4). clear HA4x.
    eapply (gpc_finish (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + C + 1 + cr_of FGz_error)
              (fun r => cr_backo C KC phi (fst r)) (lv_of FGzputc)
              (fun r0 q0 n0 w0 => rapi (Some g) 1 A r0 q0 n0 w0 /\ sz_keep (Some g) (fst r0) /\ errno_cellA n0)
              (Some g) (Some g, -1) s s c Σ Σ1 PMc mo0 m m3 fA lo)
      with (v := wz (-1)).
    + exact Hfd.
    + exact Hms.
    + exact Henv.
    + exact HART.
    + exact Hcall.
    + rewrite EUSP. exact LOU.
    + exact FRS1.
    + exact SP1.
    + exact VS1.
    + cbv beta. cbn [fst cr_backo cr_flusho]. destruct (Z.eqb_spec (g_mode g) GZ_WRITE) as [Ew|Ew]; cbv iota.
      * unfold cr_flusha, cr_back. rewrite CR1.
        pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri) as Hal. clear - Hal HC HKC Hcr_e. lia.
      * rewrite CR1. clear - HC Hcr_e. lia.
    + rewrite LV1. clear. lia.
    + exact (live_keep_eq _ _ _ _ LV1).
    + exact F0.
    + exact F64.
    + exact FLO.
    + exact FPL.
    + rewrite EUSP. exact FRESH.
    + exact ART3.
    + exact MI3.
    + exact Henv3'.
    + exact Hfr3E.
    + exact Hec3.
    + rewrite EUSP. exact STK3'.
    + rewrite EUSP. exact SAV3.
    + exact HD3'.
    + exact SH3'.
    + intros m' K' WM' Hec'. split; [| split; [exact (sz_keep_refl _)| exact Hec']]. unfold res_api, res_file.
      cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|
                      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m3 m' _ g Hf3
                               (proj1 (Hapi g eq_refl)) K')]|].
      split; [clear; lia|]. split; [exact (gz_step_same (Some g) 1 ltac:(lia))| exact Hapi].
    + exact Hfc.
    + rewrite EUSP. exact HA4.
  - (* writing (1.4: no error, or an error with EAGAIN pending): gz_error(state, Z_OK, NULL), then the skip *)
    assert (Hmw : g_mode g = GZ_WRITE).
    { unfold not_writing in Enw. apply orb_false_iff in Enw as [E1 _]. apply negb_false_iff, Z.eqb_eq in E1. exact E1. }
    assert (Hea : g_err g = 0 \/ g_again g <> 0).
    { unfold not_writing in Enw. apply orb_false_iff in Enw as [_ E2]. apply andb_false_iff in E2 as [E|E].
      - left. apply negb_false_iff, Z.eqb_eq in E. exact E.
      - right. apply Z.eqb_neq in E. exact E. }
    pose proof Hhead as HheadW. rewrite Hmw in HheadW.
    unfold gzputc. cbv beta iota. rewrite Enw. cbv iota. rewrite gbind_mbind.
    (* the walk to gz_error's entry *)
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _
              (eq (entry_st (wz GPC_RAE) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz A) (wz 0) (wz 0) (wz (-13))
                     a4' a5' a6' a7' (wz fA) (wz cv) (wz A) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11
                     t3' t4' t5' t6' F' fc GPC_ERR m3)) c3 Hms HA3).
    { intros ms <-. eapply (gzputc_wtoerr RT AF A);
        [exact HAp0| exact HA8| ul| exact ART3| exact INA| exact HheadW| lia| exact LP0| exact LP1| exact HAG| lia
        | exact Hea| exact MI3]. }
    intros ms4 c4 <- HA4.
    (* gz_error(state, Z_OK, NULL) by HERR, with Orest := gpe_orest g, the client [cl_push c (fA, 0)] at sp1 *)
    assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m3 fA 0 ART3 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof Henv3' as (_ & _ & Hlive3 & Hcl3 & Hcf3 & Hbd3).
    assert (HenvS : env c s m3 (owned (Some g)) (wz sp1) tp lo).
    { apply (Lpush c s m3 m3 (owned (Some g)) (wz usp) (wz sp1) tp lo Henv3);
        [rewrite ESP1, EUSP; destruct HSP; subst sp1; ul| apply munch_refl| apply wmono_refl| exact MI3]. }
    set (c' := cl_push c (fA, 0%nat)).
    assert (HenvC : env_A addr env cl_live cl_frames RT Σ1 c' s m3 (owned (Some g)) (wz sp1) tp lo).
    { split; [| split; [exact Htp| split; [exact Hlive3| split; [| split]]]].
      - apply (Hpush_env c (fA, 0%nat) s m3 (owned (Some g)) (wz sp1) tp lo HenvS);
          [cbn [fst snd]; change (fs_size 0) with 64; lia| |
           cbn [fst]; exact (proj2 (af_frames_align RT AF Σ1 m3 fA 0 ART3 INF))].
        apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as (pn & <- & Hpn).
        cbn [fst snd]. change (fs_size 0) with 64. rewrite Forall_forall in Hlive3. destruct (FRA _ _ (Hlive3 pn Hpn)); lia.
      - unfold c'. rewrite Hpush_live. exact Hcl3.
      - unfold c'. rewrite Hpush_frames. intros y [<-|Hy]; [exact INF| exact (Hcf3 y Hy)].
      - unfold c'. rewrite Hpush_live. exact Hbd3. }
    assert (Hin_c' : In (fA, 0%nat) (cl_frames c')) by (unfold c'; rewrite Hpush_frames; left; reflexivity).
    pose proof (gpe_orest_len g (fun i _ => Hiblen i)) as Hlen9.
    assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (gpe_orest g)).
    { unfold gpe_orest. apply in_or_app. right. left. reflexivity. }
    assert (Hincl : incl (gpe_orest g) (gz_owned dblocks iblocks g)).
    { intros y0 Hy0. unfold gpe_orest in Hy0. unfold gz_owned. apply in_app_or in Hy0. apply in_or_app.
      destruct Hy0 as [Hy0|Hy0]; [left; exact Hy0| right]. destruct Hy0 as [Hy0|Hy0]; [left; exact Hy0| right].
      apply in_or_app. right. exact Hy0. }
    assert (HOr : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                    (fp_of addr (gpe_orest g))).
    { pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
      destruct Hd as [Hd _]. unfold fp_of. apply (incl_Forall (incl_map _ Hincl)).
      refine (Forall_impl _ _ Hd). intros [xa ya] Hxy. cbn in Hxy |- *. lia. }
    assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
    { intros p bs Em. rewrite Forall_forall in Hrng.
      assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
      { unfold gz_fp, gz_allocs, gz_owned, fp_of. rewrite Em. cbn [map]. right. apply in_map_iff.
        exists (p, zlen bs + 1). split; [reflexivity|].
        apply in_or_app. right. right. apply in_or_app. left. left. reflexivity. }
      specialize (Hrng _ Hin). cbn [fst snd] in Hrng. unfold zlen in Hrng. lia. }
    destruct (Hapi g eq_refl) as (_ & Hwa0 & _). destruct (Hwa0 Hmw) as (_ & _ & _ & Hmok & _).
    pose proof (HERR g Z_OK None 0 (gpe_orest g) nxt inp outp start skip how eof past rst pad0 pad1
                  ltac:(unfold in_int, Z_OK; lia) Herr Hnz ltac:(unfold GZ_STATE_SIZE in *; lia) Hplen Hpin Hlen9 HOr
                  Hmok Hmr) as HE.
    cbv zeta in HE. rewrite Hpc_e in HE.
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    16: exact HA4.
    { exact HE. }
    { apply (gpe_envA_perm Σ1 c' s m3 (owned (Some g))); [exact (gpe_owned_perm g)| exact HenvC]. }
    { split; [exact Hhead|]. split; [split; [exact (proj1 (proj1 (proj2 (proj2 (proj2 Hmem)))))| exact Hpath]|].
      split; [reflexivity|]. split; [rewrite ?gzw_wz; reflexivity| reflexivity]. }
    { constructor. }
    { rewrite ESP1. destruct HSP; subst sp1; lia. }
    { rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia. }
    { exact Hfc. }
    { exact (pin_fdfs_only PMc mo0 Hfd). }
    { exact (pin_mat_stable PMc mo0 Hms). }
    { exact ART3. }
    { unfold call_ok. rewrite ESP1. split; [exact STK3|]. split; [exact LOW1|].
      split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|]. clear - SP32. Z.div_mod_to_equations. lia. }
    { rewrite ESP1, (rt_ceil_vsh RT Σ Σ1 VS1). destruct HSP; subst sp1; lia. }
    { rewrite FRS1. cbn [length]. lia. }
    { pose proof (cr_flusho_nonneg C KC phi PHI0 HC HKC Hphi HPHI0 (cr_of FGz_init) g Hcri ltac:(lia) ltac:(lia)).
      rewrite CR1. lia. }
    { destruct Hres as (_ & _ & Hlv & _). rewrite LV1. lia. }
    intros g' st1 cf1 (Σe & HAer & Hfre & Hcre & Hsp0e & Hvshe & Hlve & Hlke).
    destruct (asta_eq RT Σe _ _ cf1 HAer) as (ms5 & (Hpost & Haft) & HC5').
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FF3 & fc3 & m4 &
                       -> & Hfc3 & (Henv4 & Htp4 & Hlive4 & Hcl4 & Hcf4 & Hbd4) & Hfr4 & Hkp4 & HR4).
    destruct Haft as (ART4 & MI4 & STK4). rewrite ESP1 in STK4. cbn [ms_mem] in ART4, MI4, STK4.
    destruct HR4 as (Her4 & Hmo4 & Hn4 & Hh4 & _).
    pose proof (Hn4 eq_refl) as Hm4.
    replace (ret_pc (wz GPC_RAE)) with (wz GPC_RAE) in HC5' by (symmetry; apply ret_pc_even; unfold GPC_RAE; lia).
    cbv beta in Henv4, Hlive4, Hbd4, Hlke.
    rewrite <- (gpe_owned_err g g' Her4 Hm4) in Henv4, Hlive4, Hbd4, Hlke.
    (* gzputc's frame from sp1, kept (gz_error writes none of the client's memory) *)
    assert (AGF : forall a0 cs, rw_cells bsegs m3 a0 cs -> sp1 <= a0 -> rw_cells bsegs m4 a0 cs).
    { intros a0' cs Hc Ha. apply (rw_cells_agree_nw bsegs m3 m4 _ _ Hc). intros y1 Hy1.
      apply (Labove c' s st1 m3 m4 (wz sp1) [] y1 Hfr4); [rewrite ESP1; lia| exact I]. }
    pose proof (AGF _ _ SL3 ltac:(lia)) as SL4.
    pose proof (AGF _ _ GAP3 ltac:(destruct HSP; subst sp1; lia)) as GAP4.
    pose proof (AGF _ _ SAV3 ltac:(destruct HSP; subst sp1; lia)) as SAV4.
    assert (STKF4 : stk bsegs m4 sp1 (usp + -72)).
    { apply (stk_merge bsegs m4 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
      - pose proof (stk_of_rw_cells bsegs _ _ _ SL4) as S. cbn [cells_size csize Nat.add] in S. exact S.
      - pose proof (stk_of_rw_cells bsegs _ _ _ GAP4) as S. cbn [cells_size csize] in S.
        rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
        replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
    assert (STK4s : stk bsegs m4 sp1 usp).
    { apply (stk_merge bsegs m4 sp1 (usp + -72) usp); [exact STKF4| | destruct HSP; subst sp1; lia].
      pose proof (stk_of_rw_cells bsegs _ _ _ SAV4) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
      replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    pose proof (Lpop c st1 m4 (owned (Some g')) (wz usp) (wz sp1) tp lo s m (owned (Some g))
                  (Hpop_env c (fA, 0%nat) st1 m4 _ _ tp lo Henv4) (proj1 Henv)
                  ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1, EUSP; exact STK4s)) as Henv5.
    assert (Henv5A : env_A addr env cl_live cl_frames RT Σe c st1 m4 (owned (Some g')) (wz usp) tp lo).
    { split; [exact Henv5| split; [exact Htp4| split; [exact Hlive4| split; [| split]]]].
      - unfold c' in Hcl4. rewrite Hpush_live in Hcl4. exact Hcl4.
      - intros y Hy. apply Hcf4. unfold c'. rewrite Hpush_frames. right. exact Hy.
      - unfold c' in Hbd4. rewrite Hpush_live in Hbd4. exact Hbd4. }
    pose proof (Hpop_frame c (fA, 0%nat) _ _ _ _ _ _ Hfr4) as Hfr4c.
    assert (Hfr5 : frame c s st1 m m4 (wz usp) ERRNO_IV).
    { apply (Ltrans _ _ _ _ _ _ _ _ _ Hfr3E).
      exact (Lmono _ _ _ _ _ (wz usp) _ [] ERRNO_IV Hfr4c
               ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) (fun _ _ => I)). }
    (* the local byte's shadow, kept by gz_error's frame law (the fake frame is the client's) *)
    assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHB4 : bytes_at bsegs m4 (fA ≫ 3 + 2147450880 + 4) [Z_to_bv 8 1]).
    { eapply bytes_at_agree; [exact SHB3|]. intros a Ha. cbn [length Z.of_nat] in Ha.
      apply (Hkeptf c' s st1 m3 m4 (wz sp1) [] fA 0 a Hfr4 Hin_c'); [| exact I].
      right. split; [lia|]. change (fs_size 0) with 64. rewrite (shad_add fA 64) by lia. change (64 / 8) with 8.
      unfold shad, SHB. rewrite <- E3. clear - Ha. lia. }
    (* errno's cell (gz_error writes none of the client's memory) *)
    assert (Hec4 : errno_cellA m4).
    { destruct Hec3 as [ve Hve]. exists ve. apply (GzCall.rw_cells_agree bsegs m3 m4 _ _ Hve). intros xe Hxe.
      cbn [cells_size csize Nat.add Z.of_nat] in Hxe.
      exact (Hclkeep c' s st1 m3 m4 (wz sp1) [] (TP_A - 164) 4 xe Hfr4 (Hcl_errno c' s (wz sp1)) ltac:(lia) I). }
    (* gz_error's handle *)
    pose proof (gpe_gzf_err g g' st1 m3 m4 nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
                  Hzs Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hmw Hnz Hhi Her4 Hm4 Hkp4 Hh4) as Hf4.
    pose proof (gpe_api_err g g' Hapi Hmw Her4 Hm4) as Hapi4.
    pose proof (gpe_cr_err (cr_of FGz_init) 1 g g' Her4) as (Ecr4 & Eu4 & Emd4 & Efd4 & Edr4 & Epos4 & Estrm4 & Es4
                                                             & Esk4 & Esq4 & Eio4 & Esz4 & _).
    assert (Eself4 : addr (g_self g') = A) by (rewrite Es4; reflexivity).
    assert (INA4 : In (A, 248) (rt_live RT Σe)).
    { rewrite Forall_forall in Hlive4. pose proof (Hlive4 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
      rewrite Eself4 in X. exact X. }
    set (CP := cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + C + 1 + cr_of FGz_error).
    assert (GPI0 : GPI CP Σ Σe c s st1 m m4 usp lo sp1 fA tp g g' ra s0 s1 s2 s3 s4 s5 s6 s7).
    { split; [exact Henv5A|]. split; [exact Hfr5|].
      split; [rewrite Eself4; exact Hf4|]. split; [exact Eself4|].
      split; [exact ART4|]. split; [exact MI4|].
      split; [rewrite Hfre; exact FRS1|]. split; [rewrite Hsp0e; exact SP1|]. split; [rewrite Hvshe; exact VS1|].
      split.
      { unfold CP. rewrite Ecr4. rewrite (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g Hmw).
        unfold cr_flusha, cr_bytesa, cr_bytes.
        pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri) as Hal. rewrite CR1 in Hcre.
        clear - Hal Hcre HC HKC. lia. }
      split; [rewrite LV1 in Hlve; clear - Hlve; lia|].
      split; [rewrite LV1 in Hlke; exact (gpe_lk_perm _ _ _ _ _ (gpe_owned_perm g) Hlke)|].
      split; [exact STK4|].
      split; [exists j0, jg; split; [exact SL4| exact GAP4]|].
      split; [exact SAV4|]. split; [exact SHB4|].
      split.
      { split; [exact Hapi4|]. split; [exact Emd4|]. split; [exact Hmw|]. split; [exact Efd4|].
        split; [rewrite Eu4; lia| rewrite Epos4; lia]. }
      split; [rewrite Efd4; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr4c (Hwr g eq_refl Hmw))|].
      split; [exact (gpe_sz_err g g' Her4 Hszf)| exact Hec4]. }
    destruct (Z.eq_dec (g_skip g') 0) as [Hs0|Hs1].
    + (* no skip pending: to the test on size *)
      unfold gz_seek_pending. replace (negb (g_skip g' =? 0)) with false by (rewrite Hs0; reflexivity).
      cbv iota. rewrite gret_mret, gbind_mbind. apply implMA_mret_bind. cbv beta iota.
      change (0 =? -1) with false. cbv iota.
      pose proof Hh4 as Hh4'. unfold head_cells in Hh4'. rewrite Emd4, Hmw in Hh4'.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σe (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true
                (asta_pin RT Σe _ _ cf1 HC5')).
      { intros ms <-. eapply (gzputc_wto494E RT AF A);
          [exact HAp0| exact HA8| ul| exact ART4| exact INA4| exact Hh4'| | exact MI4].
        rewrite Hfskip, <- Esk4. exact Hs0. }
      intros c6 HA6x. destruct (ASTA_unpack RT Σe _ _ c6 HA6x) as (ms6 & (a0x & a1x & ->) & HA6). clear HA6x.
      exact (gpc_from494 CP cv Σ Σe c s st1 m m4 usp lo sp1 fA g g' (fun _ => True) (cfg_model cf1) c6
               ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz GPC_RAE) u0 u1 u2 a0x a1x b2 b3 b4 b5 b6 b7
               u3 u4 u5 u6 FF3 fc3 fdfs_only_true mat_stable_true Hcv USP0 USPH Henv HART Hcall LOU Hlo Hceil Hfk Hcr
               Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 GPI0 Hfc3 HA6).
    + (* a skip pending: gz_zero first *)
      unfold gz_seek_pending.
      replace (negb (g_skip g' =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hs1).
      cbv iota.
      assert (CRs : rt_credit RT Σ - CP + cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g') + C <= rt_credit RT Σe).
      { unfold CP. rewrite (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g Hmw),
          (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g' (eq_trans Emd4 Hmw)),
          (gpe_flusha_err (cr_of FGz_init) g g' Her4).
        rewrite CR1 in Hcre. clear - Hcre. lia. }
      assert (LVs : (length (rt_live RT Σe) <= length (rt_live RT Σ) + lv_of FGz_error)%nat)
        by (rewrite LV1 in Hlve; exact Hlve).
      exact (gpc_seek CP cv Σ Σe c s st1 m m4 usp lo sp1 fA g g' (fun _ => True) (cfg_model cf1) cf1
               ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz GPC_RAE) u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7
               u3 u4 u5 u6 FF3 fc3 fdfs_only_true mat_stable_true Hcv USP0 USPH Henv HART Hcall LOU Hlo Hceil Hfk Hcr
               Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 GPI0 CRs LVs Hs1 Hfc3 (asta_pin RT Σe _ _ cf1 HC5')).
Qed.

End Main.
