(*                        for        (claim                   ): the UBSan (       ) twin of the r2 plain text
   D17b/DP/RF_am_H.v, made by                      (names only: D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg). *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import F_malloc_free MallocTree MallocModel_B F_ntf_A F_ntf_B MallocKit_B MallocKit_B3 F_am_A F_am_K F_am_C F_am_F F_am_G F_am_H.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require KStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B3 RF_mm_syscalls RF_ntf_A RF_am_A RF_am_K RF_am_C RF_am_F RF_am_G.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RF_am_H () := KReplay.lz_vm "#$GRI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Malloc6mstate00I!vB?!sD?Z00C:!tSVD17b2DU:R!tW%Rep5rmrep!uj25Logic2eq00C!ubbGc_avail_meta_area_count!s~c3ctx!yy>Z01!wlc8brk!wn&!t{c5c_brkK!t_l3C56Stdlib6ZArith6BinInt1Z2l!vxd4concK!{k;4prod01!tO<3add!w^@2!sa=pow!zG83and!{Wl;rregions_wf!syj9!|R$_ctx!swj=!sw%globals!uol!s{$area!syk<!tv&roup!szrshadow!{2W3Lib4Exec3evt!tc_5DUImg5psegsI!#9\9?!s<2>Riscv!sE+=machine_!#3O]3Lib6MState2MS!sh[5Frame3mkRC!#=R?7Z_to_bv!}z@3!xZj:RSSP_GUARD!sxj6RMLOCKK!#=ZB2!vf[8PropExec7seg_rom!za\Step8rw_cel!~Bl4RCTX!srj?rctx_head!tq&!u_Z3Arr6u64arr!siW!#:4%9!tf+7actives!ssh6usage!uR`5u8!uQk:unmap_seq!uTi8bounces!sti>ctx_tail!x~&!#=A66eq_ind!#>}<list02I!#4tZCells4cell00K!skf1!v8h2wz!#@d<mul!#3s[RunConst6SECRET!#Cab;c_init_done!v\g2!t_c>c_mmap!#J1$e!|Si2pw!tec@c_free!#Kz$head!swc<!#Lt-!sscB!#Mi/!#MdgBc!#N^%lloc_shift!vbf!#OY+!vbg!sw0tail!vfqareas!#4fA1!|Cg4!{Lib8!uvc5c_seq!uIg5!vV<3nat!#Zg-!sE7!#7&h5zeros!#7,<sub!#7,Z4Step<evt_step_genK!#^>C1!#H5@D!#H5%_obligation_1K!#]a?5Instr5instr06!sRHmsize04!{<=bool01!#_%H9bv!#@'$tK!sVH4tree02!sSO1!#I-C!sH3!#]@+!u<<!#NaA:fetch_wordI!vFA0!vfB2!tPZ8is_ecallI!#Yk@0I!y6M0!xBBDecodeC:d!s-$_any!#CU78!#CU$_r!#@P[!#ME&6v_addi!{|A9bv_signed!#SvY>!#Sv&result!vQC3Sem4core!sO=!#U7Baccess_report!#f2-!#9770!y9Z=ov_read_bytesK!v;i1K!ujh!#4eA!w&,!#5iA:bv_extract!#V{=N!~GM6BvBase@le!vU%_to!~E$!tUA6b!zh$I!#:Q?!x6\memory_!v`%!skZ@range_meets_vvar!x~j3!snj!#YR[!#?9$6c!wt$!sk[3Mem3le8!sf_8load_u64!#>p_@!#Z{&!}q%a!#Gyc5oconc!v|a7cell!tZZ!sl,5csize!w%_2wa!#C2;6of_nat!}^A;bv_un!#8|$!wm`D!sl'_!#Br&add!#AIH4sext!#;ac9b_add!sq`StepFast;sf_!#E~&!#D|M5!sRG;branch_cond02C!#;/;negb!v]I6bv_eqb!uld8sf_cong!#FGA3Sem2w0!t=d<sf_!v&&pc!std?sf_install_load!swhload8_direc!yke=sf_addr_ztobv!#DV;trans!t;d7sf_ref!#^q[!#p8%6w0_lit!y#E5alu64!|:Haluop!#QdX!~N08alu_addi!}XN8!|3lT!~JT!#~'=eqb!x~83not!s\<7eqb_neqI4!sG&9micromega:ZM!s1';!s\%!ua$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!u>N!sR76VarMap1t02I!sD?!vN75Tauto8GFormula08I!uLC7!sQ'0C!su;5eKin!#S?=uni!t\?4kind!u`8!t|34K!t|L1!wL>5PExpr03!sIE2!sIE1!tbD3Op205!spE7K!v`A!v@G7!t\I!v<F4!x]<8B!t<&!sH6!{--CZ!sT$Checker_sound!sXA=!sX0!sR6!{B&4f!z,5!#3y$5Fals!$&Ad<!#D<'lit!w<F5!w<I!$6p>e!~G@!#9fd5!#FP$!#GJ^F!#GJ6!#[\e7!#;Q%!#;PM:!#9g77f_equal!#z3;sym!wI<9add_asso!#CT[4Exec8ev!#vY$!v5d;!#G?$_refl".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ====================================================================== *)
(** **         with avail_meta_area_count = 0, brk untried: to the brk(0) ecall at         *)
Section CANSEC1. Context {rc : runConstT}.
Lemma ram_disp_untried : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (st : mstate),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkUntried ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 4095) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x144))) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x108))) fc None m (seg_rom psegs)).
Proof.
  intros until st. intros MR CNT BRK.
  pose proof MR as (WF & (C1 & _ & _ & _ & _ & C6) & _). unfold rctx_head_cells, rsecw in C1. rewrite CNT in C1.
  unfold ctx_tail_cells, brk_word in C6. rewrite BRK in C6.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1, C6.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (AddrU.d___malloc_context + 912) with (addr! (AddrU.d___malloc_context + 0x390)) in C6.
  (* ld a0,48(s3) ; bnez a0 (not taken) *)
  st1. st1. rewrite bv_eqb_refl. cbn [negb]. cbv iota.
  (* ld s1,928(s3) ; li a1,-1 ; beq s1,a1 (no) ; beqz s1 (yes) ; li a0,0 ; li a7,214 ; addi a1,s0,-1 *)
  st1. st1. st1.
  change (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 (-1))) with false. cbv iota.
  st1. rewrite bv_eqb_refl. cbv iota.
  st1. st1. st1.
  apply evt_done. reflexivity.
Qed.

(** **         with avail_meta_area_count = 0, brk live at [old]: to the brk(new) ecall at         *)
Lemma ram_disp_live : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (st : mstate) (rid : N) (off : Z),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkLive rid off ->
  0 < conc st (rid, off) -> conc st (rid, off) + 4096 < 2^64 ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (conc st (rid, off) + 4096))
                                   (Z_to_bv 64 (conc st (rid, off) + 4096)) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x12c))) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x108))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_am_H ()) [] "#&'Yp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%sg002;Q!tk$2gS1;!tb$!tZ&<O1S1=Q1:O2S1>Q10Q11Q!ta%?O1S1@!sf%3LS1A!sD'5!sa%BO1pB1!uv$Cg003ng0057S1Dg005US1Eg0063S1Fp,2rcf2f3O3g007@S1GQ!sD$7ZS1Hg0092S1If!t`$g00:6S1JO3Q1Gg00:TS1Kg00;_S1LQ1If4!sL&<eS1Mf3f2O2!s}$>0S1NQ1Jg00>LS1Of5g00?QS1PQ1DQ1Ef4f3O4O2O2Q1Ng00@1S1QQ1Of6Q!sI+5f4O4O2g00@NS1RQ!x64Q18O1!s$/S1S!sV%lQ!sV&!vv&T!s6$8O1O2S1UO2f4Q!v#'7f8!u$$AIS1Vg00AdS1W!sA%8O2Q!s:$C7S1X!s:&f9O3!s<%DHS1Y!s<%9!sP'E]S1Z!sP4G0S1[!s7$2g00HDS1\!s4%!s$'g00IXS1]g00JYS1^g00KaS1_Q1GQ1_f0g00LhS1`g00MjS1af>fYfXfWfVfUfTg00NlS1bQ19Q1SO2S1cQ!s4&!vr$:!vr,9f8O4O2!sM$O2S1dQ1d!sR%g00ORS1e!vR%2S1ffPfOfNfMfL!st'!vr%;Q!zs&!s++!w+&gO1S1h!s2%i!s,%jO1S1kO2S1l!t5+P0O2S1m!s6+QBO2S1nfJfIfHfGfFfEfDfCfBfAf@f?OOf=!tO1!s%5;!s27;Q!|^%o!y7/pO1S1q!s6,r!yV-2S1sf<g00RPS1tQ1:O1S1uf;g00S2S1vQ1^O1O7O3i203ms'pB0120Q1`Q1af=!wV,fSQ1cfRfQ!v`,fKfJQ1mQ1n!u[9f>OOf<!u]4;!w44!u1$S1wO!{_0O2S1xf;Q1uf:Q!tw-f0Q!{3':!za$Q!{-';f<!z\$Q!{%'<!sF&Z!sF3[!s2$2Q1\!s/%!s$'!st/<f=!st1=!st1!sF,[!s2$!st$!s/$!sr']Q1^Q!{W,!vs&Bf]f\f[fZfYfXQ!{=2>!{=,=f<!{=0yQ1yQ1ffTfS!wN%Q1l!wE&!wU+!wO1OOfAQ1sf@Q1uf?!vb/!xT0A!t],fWQ1c!x_'!x\,!t5&!t38fBOOf@Q1xf?Q1uf>!wq3!vl&>f?!#3@&T;S1zQ1^f@g00UAS1{g00VMS1|!sQ%?O2O4!sQ%WdS1}!sQ$!v>${!|<4!{s$~!{_&20!yL$21g00XgS22f?O1!sq$Q!slA;!zW-!~V%23O1S24!zL,S25!t'%6g00Z4S27!t'+g00[@S28!t0?i!{>029g00\BS2:!tp,!sfA!tj%!#46$2;O1S2<!sv/=g00]RS2>!sv'z!ueD24O1S2?O!}$12@g00^`S2A!sp%!|#0!{n&A!{n1@fA!{n+@!sC%\!s/%!{nAFfaf`f_f^f]f\!{n3B!{n,Af@!{n/2BQ2BQ1f!#4I+!{n,!#4M3!zi%OOfEQ1sfDQ1ufC!{n<E!t],f[Q1c!{y'!{v,!t5&!t38fFOOfDQ1xfCQ1ufB!t511000f0!w^&B!w[$|!vl+!za/CQ21Q22fB!zx1CQ26Q27!s=,!yE%CQ29Q2:!s=6=Q2>!s='z!s:&@Q2A!s:%!xE0!t/$D!tF&C!tF1D!tF&C!t/1D!tF&!s=5!tF$C!tF-D!tF&C!tF,!yc/E!yc1DfE!yc+D!sC%\!s/%!ycAJfefdfcfbfaf`!yc3F!yc,EfD!yc0CQ2CQ1f!#77-!yc'!#5\3!x^%OOfIQ1sfHQ1ufG!yc<I!t],f_Q1c!yn'!yk,!t5&!t38fJOOfHQ1xfGQ1ufF!yc9!wh$F!x#&E!x#1G!x#&F!wh1G!x#&!s=5!x#$F!x#-G!x#&F!x#2!t,$H!t,&G!sn1H!t,&!s=5!t,$G!t,-H!t,&G!t,'!y+/I!y+1HfI!y++H!sC%\!s/%!y+ANfifhfgfffefd!y+3J!y+,IfH!y+0DQ2DQ1f!#4M-!y+'!~r4!x#%OOfMQ1sfLQ1ufK!y+<M!t],fcQ1!y7+!y4,!t5&!t38fNOOfLQ1xfKQ1ufJ!y+>J!wf&I!wO1K!wf&J!s=4!wf$J!wf-K!wf&J!wf/!sU%L!sl&K!sl1L!sl&K!sl-L!sl&!s:$!xR1M!xR1LfM!xR+L!sC%\!s/%!xRARfmflfkfjfifh!xR3N!xR,MfL!xR0EQ2EQ1f!#3<-!xR'!}a4!wM%OOfQQ1sfPQ1ufO!xR<Q!t],fgQ1c!x]'!xZ,!t5&!t38fROOfPQ1xfOQ1ufN!xR8!w6%N!wM&M!wM1O!wM&N!wM-O!wM&N!wM,!sS%P!sS&O!sS-P!sS&!s:&!wx,Q!wx1PfQ!wx+P!sC%\!s/%!wxAVfqfpfofnfmfl!wx3R!wx,QfP!wx0FQ2FQ1f!~0/!wx'!|U4!vs%OOfUQ1sfTQ1ufS!wx<U!t],fkQ1c!x''!x$,!t5&!t38fVOOfTQ1xfSQ1ufR!wx>R!w4&Q!w4-S!w4&R!w43T!w41SfT!w4+S!sC%\!s/%!s$%g00`4S2GQ1EQ1HQ1IfTO1O1!s5$!t7$VQ1{g00`PS2Hg00a0S2Ig00b5S2Jg00c:S2Kg00dBS2Lg00d_S2M!tI$O1g00egS2NQ1IfU!#EZ$OO2!t,$2HQ!sm$g3S2PQ2KQ2O!s>,Q!s9$g00h8S2Q!sd+!sG/Jg00iGS2RfUg00jOS2S!sN,2!sN-Q!sI&k`S2T!sI;Kg00lmS2U!t:9Q2Kf0!s83g00n@S2V!sY;!tE%oSS2W!th@10dS2X!sIA25S2Y!sI0g013HS2ZQ2IO1O3!s$84i211z!zq$1fBQ1JfPO6!xD&UQ1{!uD/Q2LQ!w~+Q!wy%!xw$S2[!wy/!wa%Q2[!s95Q!sZ+!v$4TQ!we%T!uX8TQ!w`%!sD7KQ!w[%!s~7KQ1J!s94!wW%!tU<W!tU@X!sD@Y!sD2!wCAQ2GQ1KQ!#aR$!w~$!s5$!wD$W!}s$H!{i$13hS2\g014mS2]g0165S2^Q1IfV!u;'S2_!sT+7;g018@S2`Q!s%4g018_S2a!s^'!sd'bg019>Q2b!#Nj$c!vb1KQ1Ef0Q1Jg01:IQ1UQ1R!#^8&2dQ1OfX!#6[+1f0O4O2i221xi233ridi243offn0112200030000201231!#Rh$!vH24i251b!zU$5f2Q1MfTfSO2!z[-V!v=+Q2\Q2]Q!v-%!|t4!u?2OfU!tw,TfSO4!zx'!tN1g01:f!#9Y7[fvfuftfsfrfq!#9Y2W!t',VfUO4O2S2e!#9\'fQ2fQ1f!#?<+Q!#`u&!#TC9!#VA3!#TI+S2g!x11!s$$2S2h!#a3?!sl%!sa$S2!#bS$2j!sg,S2kO2S2l!#:?-!#:9-OOfZQ1sfYQ1ufX!#;<6afZ!v=,fpQ1c!#;F+!#@H'2hQ2l!t09f[OOfYQ1xfXQ1ufW!t2'g01<0S2mQ1?!uQ$!v?/!#W#3!#Yl/!vl8!s%%gO1S2n!uo%!#c}-2pO!vx2S2q!s95rg01<SS2sQ1?Q2rO2O3S2tg01=FS2ug01>2S2vg01>^S2wQ2mQ1=!u3$~O1S2xQ2s!s7&!t'$!sd$y!sL-!u+%4O1S2z!t?%{!sY-p!sY%!sV$1Q2nO1S2|!s@$oO1S2}Q2sQ2|Q2}!t#%~O5S30!s~$4O1S31Q1`g01?>S32!sy$:Q2y!yQ'JO2S33g01?nS34Q1:Q!s+@g01@[!#f~$35g01AHS36Q1:f[O2S37Q35O4Q!s8%iO2S38!s8/pO2S39!su'5!s<&cO2!sK$S3:!sP+tO2S3;!tM1!sV&Q2l!sW+<!sU&mO2S3=!t#3_O2S3>!sQ&?O4O4S3@!sB&ZO2S3A!u\7!sd'g!t4+B!s8&oO2S3C!sN3a!sN+D!u5+rO2S3E!s~9e!sV+F!s8&kO2S3G!sN3]O2S3H!sQ&IO4S3J!u9%KQ1u!wk=!se'h!t5+L!vV&1cO2S3M!sO3b!sO+N!u6+sO2S3O!t#9f!sV+P!s8&lO2S3Q!sN3^O2S3R!sQ&SO4S3TO4S3U!sE&uO2S3V!u8>Q2!u9,W!s[&nO2S3X!t83`O2S3Y!sQ&Z!u;+qO2S3[!u;9d!t%+\!s8&jO2S3]!sN3\O2S3^!sQ&_O4S3`O4!s$$5fY!#6|<;Q1wO1S3aO1S3bO1S3c!#3Q'3dO2S3e!#5J1O7S3fg01AjS3gQ1AQ1@O1S3h!tV$@Q2!{w$iO2Q1GQ3hg01BDS3jQ1^Q1xO2Q3iO3dQ3gg01CFS3kg01CfS3!w`$m!sZ$kg01DFS3nQ2tO1Q3l!sW%Q1Ag01EFS3og01EfS3pQ1EO2S3qO1S3rQ36Q3qQ1PQ!s?$Q30Q31O4O2S3s!t\&rg01FRS3t!t$&sO3dg01GCS3u!#38$GaS3vQ2lg01HiS3wQ2|Q2~O2S3xO2!zY$Gg01IQS3yQ1_O1Q3yQ!t^$JYS3zQ1CO2S3{Q!sD,g01KBS3|Q3{O1S3}!sW$!s1$~!uG%LIS40Q1BO1S4!su%}O1S42g01LiS43Q1^fXf0Q2`Q2bO1S44O4S45g01MnS46Q3}g01O6S47Q3{!ut$zQ1Cg01P=S48Q!#6F,g01PfS49Q19g01QOS4:!s1&mS4;f0O1O4S4<!}g=!s+%IQ3G!#6%%EQ3FO4S4=!zB&vO2S4>!sO'<Q3CQ3DO4O4Q3^!|N:!#6t$S4?Q3[Q!#6U$!#6K'BQ3=Q3?O4S4@!sl$!#3TA]!sr&AQ3MQ3\O4Q!}m,LQ3XQ3ZO4S4BO4S4C!u%&wO2S4D!sq1WQ39Q!#3j$OQ3T!|U'S4Ef[g01RmS4F!|]$x!|f&31O2S4GO3fZQ1uO5fYO4Q2HQ3o!yl%SRS4HO2S4IQ1PQ1:Q4Hf1Q44O4Q2Zg01T1S4JO1O3S4KO3O2Q3kQ!xp$U6S4LQ1^f0Q44O3g01V>S4M!y:&Ng01WFS4O!s6&Pn010!s#$20000S4Qi262bsn1!#F`&21112601Q46Q3{Q!zU$Q3{f0f1i271ai28<access_valuei29?!s6%ed_range!ss&7000120128129O2S4RQ4O!{?%4SQ4M!s1&Ti2:1ri2;6report!sc%:00031112;0000Q3o!zr%!|D'f0Q46Q1_Q1`!s?$>f1f4i2<1ci2=6c_regsi2>7c_f!s1%?4c_pci2@6c_fcsri2A!sM$svn0112<00015012=12>12?12@12A!t%+3!sKC:f1f2!sKC@f1f1!sKCAQ1:O1f1f0!sP>f0!#F@,2i2B6resulti2C2m'n200112B!wF$112<12CS4UQ4O!#3x$4M!s-$!w/2B!w/$!vt,!#B;,33!|b=!s+%_!|h'!}Y$\O4S4V!|h-<!|h'O4S4WQ37!sd1L!|[5S4X!~%94?!}p$!~d&4@O4S4YQ!#3X+!}U+!#3^$Q3EQ!#?Q$O4S4ZO5fZQ3e!#I}42S4[!#J&%5Q3uQ1:!#M5+2kQ3x!#`K$:Q1G!#7`,Q!#7n/Q3}Q3~Q1AQ41Q42Q45!|R$}Q!#6v0Q48Q4Ef[Q3e!~j-S4\Q!~8&4Q!}D7RQ4SQ4T!|,8!xKK!uY1AQ41O1S4]Q36Q41g01XNQ2JQ33O1S4^O1O2Q4]!uhN!}L%!ug+4\Q2HQ!#5#,!#PA>2i!#Km12S4_!#5V&Q!#5Q$!#5N+Q4LQ1^Q!sH%3Q4NQ!#502!va~i2D1o!vf$D!yA&33!y12!|U7f0Q!z??!wd0g!sp23f!z>$49Q19Q4:!s+$;g01YS!wt$O1O4g01Z!s4&6Q!#>R$W!v?&4g01[X!s8%!wC0;Q!#SJ/4`!#Vr+!wq%!#^w5V!sQ%aO2!#\5-P!sW&!s>$!s<4!#^}$!#[9$!#\j/!sE$g01\fS4bfV!#_0%!sO'!sQ5Q!sL%T!sLB!#_=$!t>34^!sN4V!tf?!t;&W!taHX!sLHY!sL4!#_N>S4cQ!#^I6!s%o4!$1F,!s$YS4dQ4^Q44Q4_f1!#HT$!uK$Q36!w=%O2S4e!#H-$!sA&g01]lQ4cQ4dO2Q4eO3eQ3gQ4HQ44!sO%!s1$g01_2Q4^O1!sG&1:g01`6Q1QQ4`g01a5S4fQ4d!x-%S4g!t4&:!{`$gO3eO<O6!#7q'g01aUS4h!xj$lO2S4i!#8%%g01b?S4j!#8;'6Q!#CG$2lg01cQS4kQ2|!s7$~O3O3g01d<S4lQ2l!#Iv%3O6g01eGS4m!#_e4!#:f5!#;f1!#R3$fO2S4n!#;q'o!#;q3!s+%!#Pc&1!#V;'4p!#Pv&!si$q!#<=1!#<:+!#;s74q!#;s3!#^m@S4r!sd'!#To-UQ!#Rc2!#RJ%Q33O2S4s!uP$Q3[Q!#Q0$S4tO4S4ufYQ!#PR3Q!#^q;!#_$7!$C`4!s8'20O1S4v!zo/wO!{8@O1S4!#]{$?Q4xO2O3S4yg01fTS4zg01g@!#^'%!#^I-!s{$!#]n&=Q1J!sA-vO1S4{!#^4,1hO1S4|Q4{Q2sQ!s/$!t5%}O4S4~Q31Q1`Q!v7%k!{\%h2S50g01hPS51Q19Q33Q33O3S52O1S53!#Tn<!v6/p!ud854O2S55!si4;Q!#UA,56O2S57!#J_158!#UR3Q3gQ!#UB'4yO2S59!#UB&Q!#U=$3eO2Q59O3dQ!#U$&Q3nQ4y!#T{-!#T^4!v8$O!t{$:!#T^&Q3t!s^%5:!#TY$i=S5;!{Q$!#<s'!{`%X!{lCs!{l2S5<O4S5=fZf0!#=H5i2E1y!{v$E!wl%Q50Q!wb'g01jGS5>O3O1!#3Q%3eQ4kQ4|Q19Q4}O3O3!s?-GO3!vx-101Q58g01jlS5?Q53Q3dQ54Q56Q31!yF$}Q3gQ1EQ!x%%@!s4'6O2O9O4Q3uQ3kQ2w!tg$]!#4?G=!v1-<Q4n!#TF%S5A!#TI2!#3s'!#GI'!#pV0WfV!wk%B!#mX%O2S5C!#I'/!#4A/CQ!#Se45C!#Se3f[Q1sfZQ1ufY!#4A55DQ1`Q5=fZ!wT+f0O1Q55Q!zt3!#5-:5Q!#7c$4r!}2%57!#4CK!#441!#l6B25O1S5E!}:/F!}M5G!s95H!#4F%5HO2O3S5IQ2uQ2vQ!#km-2zO1S5!#4/,!so$!sU$K!#4h&!#kX,!tH$!#4J%!#kP$5EO1S5L!#kP%5L!sb%MO5S5N!#4J%!wu0@Q!#hL2B!y81OfV!y5,UfT!$5T$S5OO2!}&2Q1uQ4tO4!#bo8;Q3bO1S5P!v1+2S5Q!#b\45R!#43/5IO2S5S!#43157O2Q5S!#4325I!#43@!uy$!{F%T!#43-!s^$5T!#43$l:!}&$!t_%fW!#?3'Q!#?-'5MO3O3S5UQ44Q41Q4<!zA$6Q5O!{{$6!#PB2!#Ji'5Kf0Q5=O5fZ!s~&57Q4GO3!{=$O5fXO4O2!st$2!#5[%5RO2S5Vg01mK!#I~71!#t,1!sA-2;!zB3W!s73X!#Fl&_!#z\55OO1S5Y!#Fi0Q44Q5OQ5Uf0!#D`45Y!#Bq%n\Q5U!#ha8!tS5ZQ1QQ5XQ4f!#FS$2g01okS5[!vR$U!#4[+4i!{9%2!s9,2k!s9'!#CY'5MO3Q!#D?$!sA$6!#6a&ZO2O5O:g020IQ5VO1O;!#Om&vQ5>Q!#g8%!|Z'!v{&!s%723!u:1!u>%\O1S5]!}2']!}2%^O2S5_!#W%'1:f0Q1f!#4e&S5`!#Q@2!t]$f0Q!s[%f!#X&:1J!sH$O2Q5`!#H/$Q1f!v8/!#GS$33O2S5a!sR&S5bQ4j!sb+6!t>&5b!t7$e!tM+Q33!tN,eQ5>g021RS5cO6g022XS5dg023@S5eQ5>!|%-^!|%%fg023lS5gQ5>!v'$^O3!t<,fQ1fQ1:eO3!#7\%5!#9;0!#\W8!#4D,2eO2S5hO2!#9`/S5i!#44$5<O4fZQ5Q!#8|1!#8R9;!|[:!s%:5\!xb/j!xu5k!s95l!#8J&l!y'%mg0256S5nQ5e!#|m,oO1S5o!#8-,k!#Ep;!tG$2O3Q5^O4S5p!#8'5!#KK$!v3/S5qfZ!#DZ5!#7<+S5rO2S5!#J^4!#7<0mO2S5t!#7<2QO2Q5t!#7<3m!#7<Ap!#7<'u!#7</mO1Q5uO3dg025bS5v!xo$!#DL3!ui0!#AA0!#lt$0O2S5w!#nk94?!yp05BO2S5xO2!#c/05y!#A,C4s!#d725zO4f[Q5!#A052i2F1t!~7$F!{v%f0O5!{t,!wn$!wL4!#MoH!#8X6!sA3!s/+5O1S5{!xj'|!zr/}!{,3!s$3S5~!{='~!{=$60Q4zg026lS6!t{%=Q!#@[/}!{50!{P0|!sA,4|!z[012!#AM$62!tG+63!#N;%63!tG%4O4S65!{j&!v[$!#Dw%1!xC$hQ1fO3S66Q!#MA5!t6'3aO1S67O1S6!$s{'S69O2S6:!#MQ16;!|-A60O2S6<!|-3sO2Q6<!|-360!|-A!uN$!|-$6=!|-/!s^$6=O3dQ!#ML7!s+%!#Iz$!z~'5zO4S6>f[f0!zS6!#M$/6!#Y>&5s!#Lk+64!#Lk,5s!#Lk66;Q5?Q66Q5rQ54Q69!#Lf%64Q!#L['69!#L[+1EQ2eQ1E!v/%g027^S6?f0!#:^%1!#dn$3l!#;N%!$I9$EQ1V!v`&6?f1f0!sI&g028;S6@Q1GQ1Ef2f1O3O1S6A!$KA$Q!s@+1f0O3O1!sj,2f1!t5+1!xR$BQ6A!sF,3f2!sF0g028T!tH%f0n20!u{'1!y8$000!vk%!#CR$S6C!u,&6BpB1!s>$1!s>$Df0Q5BQ2d!u~$Hg0295S6Eg029ag02:MQ1Eg02;6S6F!sI$`Q2a!#AY$2;_!sC%<H!t'$!$w~&Q!sP&aO2!#^-$2<iO2Q2ZQ6EO1O3Q40!s0$g02=U!v&$O2S6Gg02>3S6HQ1!sB%>QS6Ig02?5S6J!s;'?`S6Kg02@?S6LQ6Lg02@_S6Mg02A?S6NQ!sQ&Q6KQ!sG$Q!sB%cS6O!t{%BN!s-%C!x7%3O2S6Pg02CTS6Q!s9$SO2!u+$D7S6Rg02D^!vW$!sC%TO2Q19O3S6SO4g02EAS6TO7S6UQ1tQ6L!tt$EaS6V!tY7Q!tp9Q!tk$Q!tV$FES6Wg02Fl!s9$S!tG'!$Dj&O3O4Q6TO7O6O8g02GO!sx,MO2S6Xg02H1f0f2!~,$kQ2w!}l&kg02Hcf0!y`$2w!#:w$I!tI$1J!zh$4S6Yi2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x1!z#$J!sr$NQ1Qf0!vg$Q1UO2S6Z!{\'Q2d!vz$InS6[!{/%!s++12Jf0Q1OfY!#OW+XfW!#4$$\fRO2i2K7__arith!tK$KO3i2L1H!s3$L!}g&5h!z[$JKS6]!~8&!z9&!z7'Q6GQ!y~&Q6I!wW9!x=+!sH<!x8@!wz%JO2S6^Q6RQ6P!w|&S6_!y?-KWS6`!t,V^g02L;S6a!t#,!yqC!tT$S!yR'7O8O8Q6XQ6Y!xV%!xJ%!xA%!x9%S6b!s`$Z!x?$Jf1O2Q1Vg02LbS6cQ1J!y]$1Nf!xS%O2!x=5S6df0Q5BfQfRO3!wy&!#Il%3kQ66Q3lO3S6eeQ6e!#\g%3l!#\gL!s+0?Q3=!$#/%;Q3BO!$:]&xO2S6f!#Br+4nQ3:O4O4S6gQ3R!#Bk0!#]56Z!zM,Y!#S#$S6h!$Kg&6iO2S6jQ3FO4!#D%+4?!$#+&S6kO!$2{EQ!#kR$6lQ3MQ3PO4!#Cg+4A!$$r&S6mO4S6n!uO&yO2S6o!sq1WQ6j!$3c'4B!#^<%]Q1sf\Q1uf[!#^<4!vyFS!to'Q3O!tl2!vo&N!vo%pQ3H!vo1A!vo06\O2S6qO2!tr2!v=C!$7y$S6r!v=$!w1&6kO4S6sQ!xK,!uz'4s!#ah1O4S6tf\!#?@$f0Q55Q!#B22f[Q1ufZ!#`g;!zJ=!ul6!y]46\!yG+uO2S6v!uw<!uG86v!uG4f\Q1s!u';0Q6>f[Q6:!#BC1!#I7K!s5-!#Fu$S6!#o`=S6!#oZ&6!#oZ$6yQ4zQ!#HR45J!sE%z!#P_3J!#HK02?O1S6!#oI&6!#oI$6|O4S6}!#H4%!uX$!#H4/x!#o<$6~!#Pp51;Q!%6G-S70O2S71!sP6!#HK,72O2S73!#HK174!#F93!#HK0yO2S75!#HK16:O2Q75!#HK3!#nvA!ue$O4O2S76!#HK/yO1Q76!#HK56tf\f!{56!#H+0!vQ+5>!#Gv'6:!#H7,|!#H7,6:!#H7674Q5?Q6~Q69Q70Q72!#H7&|!#H4%70O2!s1'2!#H?/5BQ!#H?&Q6?f0Q5a!#H20!sM%1J!sM/Q6\!#H6'!sM&6CQ6Df0!|m$J!#>$Y!#<~'Q!#C:XQ6WQ6^!#Bs,!#<E@!#AX&J!uB$!#AM&1JO3Q!#AH96hfTO2!#A#&!#@z%5aQ6]!|N$!uh1g02M>!t{&!uo'!#?HWQ6a!uM,!sSE!#?C/!ux;Q1VQ6c!wq$JO2!u}%!#>{%f0!#>],!#CO%xO2Q6]Q5BQ6bQ6d!xV$fRfS!#?16~!#?1$77eQ77!#?1bZQ3X!#;6%VQ3LO4Q!#<V+!#;6$\O4O4S78Q3>!#8HA1Of[!#?#+ZfY!~'%!%G,%7:O2S7;O2S7<!#<H'6m!t+%=!#;]B!#@~&M!#@~$!#9-'6r!$Kv&S7>O4S7!#\R%fzO2S7@!#9T27<!#<B/O4O4f^Q1sf]Q1uf\!#p',7A!#v2'7B!#;N3!#B,36r!#><0hO2S7CO2!t=2!#;C,nQ!#@`44s!#;s1S7DO4S7Ef]!#=g'71Q!#7N2!#A#:!#i?%g02M\Q6q!$Zm$7FQ!#j=,6i!#j='7G!#in26\!#Up&!s_$HO2O2S7IQ!sP+6u!s2$g!s2%O2Q7Ig02NcQ1SQ6\!zs%!#jB06qO2Q!sp'JQ4jQ6\!s6%!#i%&7JQ6u!#j?+7F!s5&5dQ5e!u<&3S7Kg02P7!uL'!sd,KQ6u!#ig/7BQ!v^$73!vE2!#hq<!#`e1!#hq1!s>/6!#</+LO!#>i27M!s95N!#>|%7NO2O3S7Og02Q@!#hi+!#`R-!sf$!#`R,!sA/L!#h|0R!#b=$7P!sI&7P!#SE$S7Q!#h|5!z}8!#IP,!zj,7D!#Gz$!#`V4;Q67O1S7R!uT+2S7S!zH4!#>m/7OO2S7T!#>m173O2Q7T!#>m27O!#>m@!uP$!#3h$U!#>m-!s^$7UO3dQ!#i=@!#5%46lQ5w!#4J1!}h,7?Q!#3W44s!vT2S7VO4f^Q7S!#3Z3!#?~%F!{1&7C!{1$Q6if0O5!#ut<k!#u<%1k!yI%WO2S7XO!#u<0l!}},Y!#u<:!s[%l!#u<=7XO2O2Q7Y!#u<&lO!#u<,5a!sG&S7Z!#u1%!s6$!}2+Z!t+$!#u10!tC+eQ5>Q5cO6!uu&!#tz-7WO3O3S7[Q!#tu'!s9$!t$+[Q1l!~40!#;'ODQ3C!#96$4>Q4?O4!x7-!#;'$F!x%%\Q3Y!sa0!#;'7\!#;'+[fZO!%2H+O2S7]!#:?'7>!s{%^!#:zBX!#:z+!#<o/6lQ3E!#<o'_!#:w%{O2S7!ui2WQ7]!zv2O4f_Q1sf^Q1uf]!#MM4S7a!sj0!{t8!#=@3!~r$!{G:!#xAE2!#6Q9!s%/!$MB-7b!#6@4c!s95d!#6S&d!|0%eQ!#x<15{O1!#6;,c!#x9;!t?$2O3Q7WO4S7f!#6;/!#@4$7VO4S7gf^!#Mg5!#5d0h!~`4!#5d0eO2S7i!#5d2SO2Q7i!#5d3e!#5dAf!#5d'j!#5d/eO1Q7j!#5dE!{b4!z_+5w!z_%!{B4!#5r,_Q!zR54s!zR77h!zR5!#5o&!~F$!#wE,7aQ!w0$!vi4!z&C2!#=[/!#U#-S7!#~r47!#~r&7!#~r$7m!yW0!$EW-7!#~e&!#U/$2|!yU&!s/$!sc%nO4S7oQ31Q7A!x_1mO2S7p!x_3hO2Q7p!x_4!#}aA!t0$!x_%q!x_0mO1Q7q!x_?!#4@-!x#8!#;K3!#3S;!#:p1;!#7y,n!#7y$rQ7;Q!$2}$7r!#6E+7:!#gZ$7sO2S7t!sK9!#Da$7;O2!v{%2Q7tQ5gQ7;Q2|!t0$Q4j!sq'O6g02QlQ1EQ!#7V&O1Q7s!t<$!#7a$S!sm&S7ug02RI!vf$uQ7sg02Re!sL$!sI$3O4O6O6O5g02SH!zG'!x;$1_Q7AO2O4OBOBi2M3sfEpB212MOB!s-%!#Vn%6qQ33O3f0O6i2N2CF!sD$NOB!#W6+1f!sF%!s@'!sh'OB!#O0%4rQ!$Kg&!$A[3O7O3e!sN5!$GI'2w!$Bt9!sm752g02TNQ!$43%O6OB!tS+1!%4QC!%4$9mQ1n!%2H\`!%2KI!t5%!%2KO!uj$i2O2C!wA%Oi2P2C1!s2$Pi2Q3_H!tU%Q!s+$Oi2R3_H!{Q%R!#y~$!#y|'1012!v}&!sF$Li2S3_H!#s&$S!sS+1!sS;T3_H!s3%T!sSEU2_H!s2$U!sRC!s+$P!sLC!uBEV2WF!s2$V!sR?2!sR$W3C!%<C%Wi2X2C!sk%Xi2Y3BRK!s3$Yi2Z3CNT!s3$Zi2[2MR!s2$[!s+$4!s+$3i2\2s!$1$$\i2]1m!s1$]i2^2fc!s2$^i2_1!tg%_i2`2!#w:%`i2a2t6!s2$ai2b2t5!s2$bi2c2t!t+%ci2d2t!xN%di2e3s1!sc%ei2f3s1!u+%fi2g2s9!s2$gi2h2s8!s2$hi2i2s7!s2$ii2j2s!t<%ji2k2s!t<%ki2l2s!t<%li2m2a!sV%mi2n2a!sV%ni2o2a!sV%oi2p2a!sV%pi2q2a!tl%qi2r2a!z5%ri2s2a!tw%si2t2a!tv%ti2u2s!s>%ui2v2t!sV%vi2w2t!s>%wi2x2t!sV%xi2y2tp!s2$yi2z2g!s2%zi2{2s!s2%{o").
Qed.

(* ====================================================================== *)
(** ** The inline brk ecalls as one-node [impl] facts: (port) [rbrk_regs], [ram_brk0_node],
    [ram_brk_node_at] are now provided by Plain/RF_mm_syscalls.v (same statements; the decoder
    lemmas of the current Lib carry a copy-in existential, handled there). *)

(* ====================================================================== *)
(** **         after brk(0) = cur (page aligned): [ctx.brk = cur (+ (-cur & 4095) = 0); new = cur + 2*4096]
    up to the brk(new) ecall at        .  Explicit chunks: ctx tail [TC], nothing else touched. *)
Lemma ram_bu_mid : forall (sp gp tp t0 t1 t2 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc
    (m : word -> option byte) (cur : Z),
  0 < cur < 2^64 -> cur mod 4096 = 0 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a2' m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 0) a2' a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x168))) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 cur) (Z_to_bv 64 4095) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x148))) fc None m (seg_rom psegs)).
Proof.
  intros until cur. intros CR CAL TC MI.
  pose proof (munch_refl [(RCTX + 920, RCTX + 928)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (land_neg_aligned cur CR CAL) as AL.
  assert (AL' : Z.land 4095 (bv_unsigned (Z_to_bv 64 (0 + - cur))) = 0) by (rewrite Z.land_comm; exact AL).
  change (cur mod 4096 = 0) with (pgal cur) in CAL.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (AddrU.d___malloc_context + 912) with (addr! (AddrU.d___malloc_context + 0x390)) in TC. change (AddrU.d___malloc_context + 920) with (addr! (AddrU.d___malloc_context + 0x398)) in MU. change (AddrU.d___malloc_context + 928) with AddrU.d_dummy_file in MU.
  (* neg a2,a0 ; and a1,a1,a2 ; slli s1,s0,1 ; add a0,a1,a0 *)
  st1. st1. rewrite ?AL, ?AL'. st1. st1.
  replace (0 + cur) with cur by lia.
  (* sd a0,928(s3) ; add s1,a0,s1 ; li a7,214 ; mv a0,s1 *)
  st1. st1. st1. st1.
  replace (8192 + cur) with (cur + 8192) by lia.
  apply evt_done. do 2 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. exact TC.
Qed.

(* ====================================================================== *)
(** **         after a GROWN brk (a0 = new = s1): [mmap(ctx.brk, 4096, PROT_NONE, ANON|PRIVATE|FIXED, -1, 0)] : to __mmap
    (no memory effect; [ctx.brk] is re-read from the ctx tail chunk) *)
Lemma ram_bu_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) (q0 : byte) (q1 : list byte) F fc
    (m : word -> option byte) (cur : Z),
  0 < cur -> cur + 8192 < 2^64 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)] ->
  evt psegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x18c))) sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192))
                                   (Z_to_bv 64 cur) (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 50) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 rmmap_entry) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 (cur + 8192)) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x16c))) fc None m (seg_rom psegs)).
Proof.
  intros until cur. intros C0 C1b TC.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (AddrU.d___malloc_context + 912) with (addr! (AddrU.d___malloc_context + 0x390)) in TC.
  (* bne a0,s1 (not taken) ; ld a0,928(s3) ; li a3,50 ; li a4,-1 ; mv a1,s0 ; li a2,0 ; li a5,0 ; jal __mmap *)
  st1. rewrite bv_eqb_refl. cbn [negb]. cbv iota.
  st1. st1. st1. st1. st1. st1. st1.
  apply evt_done. unfold rmmap_entry. reflexivity.
Qed.

(* ====================================================================== *)
(** **        : [ctx.brk = new; p = new - 4096; ctx.avail_meta_area_count = pagesize>>12 (=1)] ->         (carve; p = s1, s0 = 1).
    Reached directly after the guard-page mmap returns (BrkUntried) and from         (BrkLive grown). *)
Lemma ram_b_store : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc (m : word -> option byte) (nw : Z),
  0 <= nw < 2^64 ->
  rw_cells psegs m RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (nw - 4096)) a0 a1 a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x218))) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 (Z_to_bv 64 1); C8 w7; C8 w8; C8 w9; C8 w10]
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 nw)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 nw) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x18c))) fc None m (seg_rom psegs)).
Proof.
  intros until nw. intros NW HC TC MI.
  pose proof (munch_refl [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (AddrU.d___malloc_context + 912) with (addr! (AddrU.d___malloc_context + 0x390)) in TC.
  change (AddrU.d___malloc_context + 40) with (addr! (AddrU.d___malloc_context + 0x28)) in MU. change (AddrU.d___malloc_context + 48) with (addr! (AddrU.d___malloc_context + 0x30)) in MU. change (AddrU.d___malloc_context + 920) with (addr! (AddrU.d___malloc_context + 0x398)) in MU. change (AddrU.d___malloc_context + 928) with AddrU.d_dummy_file in MU.
  (* sd s1,928(s3) ; sub s1,s1,s0 ; srli s0,s0,12 ; sd s0,48(s3) ;         *)
  st1. st1. rewrite ?(unsigned_lit nw) by lia. replace (nw + - (4096)) with (nw - 4096) by lia. st1. change (Z.shiftr 4096 12) with 1. st1. st1.
  apply evt_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact HC| exact TC].
Qed.

(** **         after a GROWN brk on the BrkLive path (a0 = new = s1): straight to [ram_b_store] *)
Lemma ram_bl_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc (m : word -> option byte) (nw : Z),
  0 <= nw < 2^64 ->
  rw_cells psegs m RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (nw - 4096)) (Z_to_bv 64 nw) a1 a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x218))) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 (Z_to_bv 64 1); C8 w7; C8 w8; C8 w9; C8 w10]
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 nw)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 nw) (Z_to_bv 64 nw) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x130))) fc None m (seg_rom psegs)).
Proof.
  intros until nw. intros NW HC TC MI.
  (*                 : taken *)
  st1. rewrite bv_eqb_refl. cbv iota.
  eapply (ram_b_store sp gp tp t0 t1 t2 _ a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 q0 q1 q2 F fc m nw NW HC TC MI).
Qed.

(** ** brk refused: [ctx.brk = -1] and on to the mmap block        .
    From         (both the BrkLive and the BrkUntried failure arrive here). *)
Lemma ram_brk_dead : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (q0 : byte) (q1 : list byte) (q2 : word) F fc (m0 m : word -> option byte) (st : mstate),
  rmrep st m0 -> munch [(RCTX + 920, RCTX + 928)]%Z m0 m -> wmono psegs m0 m ->
  c_avail_meta_area_count (ctx st) = 0 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> q0 = b8 (c_seq (ctx st)) -> q1 = zeros 7 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x1b8))) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x1a0))) fc None m (seg_rom psegs)).
Proof.
  intros until st. intros MR MU0 WM0 CNT TC -> -> MI.
  pose proof MR as (WF & (C1 & _) & _). unfold rctx_head_cells, rsecw in C1. rewrite CNT in C1. unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  lazymatch type of C1 with rw_cells _ _ _ ?cs =>
    assert (C1' : rw_cells psegs m RCTX cs)
      by (eapply RMallocKit_B.rrw_cells_agree; [exact C1| | exact WM0]; cbn [cells_size csize Nat.add]; intros y Hy; apply MU0;
          rewrite wa_unsigned by (unfold RCTX in *; lia); unfold RCTX in *; cbn; lia) end.
  clear C1.
  pose proof (munch_refl [(RCTX + 920, RCTX + 928)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (AddrU.d___malloc_context + 912) with (addr! (AddrU.d___malloc_context + 0x390)) in TC.
  change (AddrU.d___malloc_context + 920) with (addr! (AddrU.d___malloc_context + 0x398)) in MU, MU0. change (AddrU.d___malloc_context + 928) with AddrU.d_dummy_file in MU, MU0.
  (* ld a0,48(s3) ; li a1,-1 ; sd a1,928(s3) ; beqz a0 (taken) *)
  st1. st1. st1. st1. rewrite bv_eqb_refl. cbv iota.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MR' : rmrep (upd_ctx (set_brk BrkDead) st) mX) end.
  { eapply (rmrep_ctx_frameW st _ m0 _ [(RCTX + 920, RCTX + 928)]%Z MR); try reflexivity.
    - unfold RCTX. first [exact MU0 | eapply munch_trans; [exact MU0| exact MU]].
    - first [exact WM0 | eapply wmono_trans; [exact WM0| exact WM]].
    - intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - left. unfold ctx_tail_cells, brk_word, RCTX. cbn [ctx upd_ctx s_ctx set_brk c_brk c_seq]. change (AddrU.d___malloc_context + 912) with (addr! (AddrU.d___malloc_context + 0x390)).
      replace (wz (2 ^ 64 - 1)) with (Z_to_bv 64 (-1)) by (apply Z_to_bv_eqm; reflexivity).
      let a__1 := eval vm_compute in (AddrU.d___malloc_context + 0x390)%Z in lazymatch goal with H : rw_cells psegs ?mX a__1 _ |- _ => exact H end. }
  apply evt_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. exact MR'.
Qed.

(** from         (BrkLive refused: a0 = old <> new = s1) *)
Lemma ram_bl_fail : forall (sp gp tp t0 t1 t2 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    F fc (m : word -> option byte) (st : mstate) (old : Z),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> 0 < old -> old + 4096 < 2^64 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (old + 4096)) (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x1b8))) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (old + 4096)) (Z_to_bv 64 old) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x130))) fc None m (seg_rom psegs)).
Proof.
  intros until old. intros MR CNT O0 O1 MI.
  pose proof MR as (WF & (_ & _ & _ & _ & _ & C6) & _). unfold ctx_tail_cells in C6.
  (* beq a0,s1 : not taken ;         *)
  st1.
  assert (CF : bv_eqb (Z_to_bv 64 old) (Z_to_bv 64 (old + 4096)) = false) by (unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
  rewrite CF; clear CF.
  st1.
  eapply (ram_brk_dead sp gp tp t0 t1 t2 _ _ _ _ a2 a3 a4 a5 a6 _ s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 _ _ _ F fc m m st MR (munch_refl _ m) (wmono_refl psegs m) CNT C6 eq_refl eq_refl MI).
Qed.

(** from         (BrkUntried refused: a0 = cur <> new = s1), memory already has [ctx.brk = cur] *)
Lemma ram_bu_fail : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (q0 : byte) (q1 : list byte) F fc (m0 m : word -> option byte) (st : mstate) (cur : Z),
  rmrep st m0 -> munch [(RCTX + 920, RCTX + 928)]%Z m0 m -> wmono psegs m0 m ->
  c_avail_meta_area_count (ctx st) = 0 -> 0 < cur -> cur < 2^64 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)] -> q0 = b8 (c_seq (ctx st)) -> q1 = zeros 7 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x1b8))) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 cur) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x16c))) fc None m (seg_rom psegs)).
Proof.
  intros until cur. intros MR MU0 WM0 CNT C0 C1b TC -> -> MI.
  (* bne a0,s1 : taken *)
  st1.
  assert (CF : negb (bv_eqb (Z_to_bv 64 cur) (Z_to_bv 64 (cur + 8192))) = true).
  { apply Bool.negb_true_iff. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
    apply Z.eqb_neq. rewrite (Z.mod_small cur) by lia. Z.div_mod_to_equations. lia. }
  rewrite CF; clear CF.
  eapply (ram_brk_dead sp gp tp t0 t1 t2 _ _ _ _ a2 a3 a4 a5 a6 _ s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 _ _ _ F fc m0 m st MR MU0 WM0 CNT TC eq_refl eq_refl MI).
Qed.
End CANSEC1.
