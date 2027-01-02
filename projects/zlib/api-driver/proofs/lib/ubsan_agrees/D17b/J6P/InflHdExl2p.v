(*         (P2-E13,           ): the P twin of                  (                            over        's rename
   draft): hold's two bytes at sp - 224 + 116 / 117 (InflGzExl4p's frame hole), the crc32 return at + 0xf48, InflGzExl4p's
   ECALL. The U text's comment follows. *)
(* E13 remainder (          ): EXLEN with a gz_header, the stores and the crc run. hrep6 after head->extra_len := hold
   (H + 32; hrep6 r3's range 0 <= extra_len < 2^32) and after head->extra := NULL (H + 24); hctx6 / hfp6 across the
   extra buffer cleared; the crc32 call with the extra_len store between the length store and hold's two bytes
   (exlh_tc_crc: E12's exl_tc_crc on that memory), and the joined run to EXTRA's code (exlh_tail_crc). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflA_Check1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzChkp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzHcrc2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzLibp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExlMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExl3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExl4p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd5p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdExl1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require CkZAgree.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflHdExl2p () := KReplay.lz_vm "##m4I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3J6P8InflHdSp5hbufs!stY8ZlibSpec6zmodel8GzHeader9gz_h!s0$00C!tujrep6!srg5p8bufs_off!wH25Logic3and00C56Stdlib6ZArith6BinInt1Z2lt!y7>Z01!s{82eq!sz>6modulo!s~@2!sd<3add!z/G1!sh=pow!vy`9InflCtx6p6offimgC9!stU2E16MemRel6mapped!ska4cell!uL\2DP5DPImg5psegsK!}b;3nat!~N/!sE71C!|jo8gzh_text!s|vime!s|p:gzh_xflags!s~p6gzh_os!#3ah4optr!sqjhb_xC!#6Hqh_extra!s}p=!s}+_len!t%{max!vvmn!{Vuna!{Vr<!s|'!uqqc!tsp;gzh_comment!utucomm!ut[!wtAhcrc!s|udone!#>'=!sB=3opp!xQi5obuf6C8!srU7CatExec6wbytes!#;wY:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tP%!#3Psset!#3T$K!#GUB2!#Gw;4list00!#?6`@!s7$_out_!w4%K!t=A!t]>prod!#K--!sF81!t-B1!uEa>!uE,reflI4!{M&9micromega:ZM!s1';!{b%!t3$00K!sR56VarMap1!um$!sD>!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!wI=uni!t\?4kin!wI$!t|D4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!#Ej<!ur%!t8J3!t8E3!wK<8B!uq&C!yt@CZ!sT$Checker_soundK!#M\:1!xB=bool!|e?!sF$1!tZA=!tZ0C!{2<4findC!ts78eq_ind_rI!#J3?!#Ot=of_nat!w?E7C!#5i;length!#9I^D!si%_!#8,0!ug76!ug%!vJ6;ZifyClasses7rew_iff!sMB9and_morph!v{9iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!#69?3!sD@!#4;F5!sJF6!sJF3!#Wk8or!#]&-!s@-5False!#<Pb:in_frang!#@X[!so&;sub!spi9!#;l'!zM83not!|sXStoreOk<!#?0$_grows!~o<>pow_pos_nonneg!wH84True!#3[=:pow!sf&!zg69SatDivModCZ_mod!sP&!s,&K!#60?!#>Z/2!#9LC5Psatz!zD8!sO82!tLN!|1G2!y#a<disj!yr'!#:C73and01C!#h6?;bv_unsign!#]|b>cell_!zd,!ss`?!ss$write_sameK!z$=1!#Lif1p;obuf6!sE%!#Mch7obuf_inK!#4p:2!s@<1".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(** head->extra_len := hold (`sw`, the low 32 bits) *)
Lemma hrep6_st_extra_len : forall M H hb g h,
  hrep6 M H hb g -> bufs_off H hb g ->
  hrep6 (wbytes M (zw (H + 32)) (Z_to_le_bytes 4 h)) H hb (gzh_set_extra_len g (wrap32 h)).
Proof.
  intros M H hb g h HH Hsep. pose proof HH as HH0. open_hrep6 HH.
  set (M1 := wbytes M (zw (H + 32)) (Z_to_le_bytes 4 h)).
  assert (Hag : agree_out [(H + 32, 4)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
  assert (DS1 : forall a n, H <= a -> a + n <= H + 32 -> disj_franges [(H + 32, 4)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  assert (DS2 : forall a n, H + 36 <= a -> a + n <= H + 80 -> disj_franges [(H + 32, 4)] a n).
  { intros a n A1 A2 y Hy Hin. cbn in Hin. lia. }
  pose proof (wrap32_range h) as Hw.
  unfold hrep6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                     gzh_comment gzh_comm_max gzh_hcrc gzh_done gzh_set_extra_len].
  split; [lia|]. split; [exact Hhal|]. split; [lia|]. split; [exact Hhoff|]. split; [intros a Ha; apply Hg, Hhmap, Ha|].
  repeat match goal with
         | |- cell _ _ (H + 32) _ _ /\ _ => split; [subst M1; rewrite (exl_le4_wrap32 h); apply cell_write_same; lia|]
         | |- cell _ _ ?a _ _ /\ _ =>
             split; [eapply (cell_agree_out _ _ M M1);
                     [exact Hag | first [apply DS1; cbn; lia | apply DS2; cbn; lia] | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split]; (eapply obuf6_agree; [eassumption | exact Hag | exact Hg |]; intros a Hin Hb; cbn in Hin; apply (Hsep a);
    [first [left; exact Hb | right; left; exact Hb | right; right; exact Hb] | lia]).
Qed.

(** head->extra := Z_NULL (`sd zero, 24(head)`) *)
Lemma hrep6_null_extra : forall M H hb g,
  hrep6 M H hb g -> bufs_off H hb g ->
  hrep6 (wbytes M (zw (H + 24)) (Z_to_le_bytes 8 0)) H hb (gzh_set_extra g None).
Proof.
  ltac2:(KReplay.run1z (kr_t_InflHdExl2p ()) [] "#-iRp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<pB1!t=$=g002]S1>g003;g004Ig005bS1?f3f2f1f0O4g006n!s5%O3f1Q1?f5f4f3f2!sB$8=S1@g008XS1Ag0094S1Bf5O2Q!s=$9RS1CQ!t0$9lS1Df5g00:LS1E!tb$S1FO2Q1BO3Q1@Q!sg$:jS1Gf5Q1E!up2;GS1H!s4$!uv$!uG%IO1S1J!s2%KO!sM$lS1L!sd'!vH&M!s6$H!s%1!sB&NO1S1OO1S1PO1S1QO1S1RO2S1S!u:'<IS1Tf5Q1K!s8'=WS1Uf6!s:%3!s:%>\S1Vg00?_S1Wf6Q!u;%B!tb$@gS1XQ!s%'g00AFS1Y!tN%ZO1S1[O1S1\g00AeS1]f3O1O5!v0$VQ!ss-!vJ$!sn,Q1\!v#,^g00C;S1_!sc;EQ!y=%`O2Q!t9$DQS1a!sT>!vy$b!sT'EiS1c!sT>!wq+!vx,d!s,%eO1S1fO2Q!tr$G=S1gg00HHS1hf4O1g00ISS1i!t&$2!t+:!{B$j!tZ'JjS1k!tZDHQ14!v<'lO1S1m!sf'LES1n!sf>JO1S1o!u$$Q!t{$M`S1p!t{&NkS1q!t{@2Q1e!tE%r!t@'PAS1s!v\G!zL$t!u,'u!tR-Q[S1v!tR&RfS1w!tR@!~f$x!tM'T?S1y!vOG5!yg,z!sc'UYS1{!scAl!sY%|!sY'VoS1}!sY-@g00XES1~Q1BQ!za&2Q1A!s2&Q1LQ1MQ1xO2S20O2!|u$!s%$!sW%k!sW-k!sW/jO2S21!sW5n!sW-!s2$Q!sL7s!sL-s!sL<y!sL-y!sL7g00Xa!t`'EQ1PO1S22O2S23O1S24Q!~/&!si%!s2$Q23!t7124Q!}B&!sL%a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL1g00Y>S25f6Q!}]%Q!}X&3Q1@Q!s>%!{x$Q!{s&3!s;&!za$Q!z\&!st$!s$YQ1?g00ZJS26f7g00[MS27Q1Gf6Q1fO2!{m$\R!|+$BO2S28O3f6f5g00]OS29f4g00^jS2:g00_LS2;Q1>!zd$2<O2O4f!ul%Bf7!v3&CQ1>Q1Df8Q!#:11Q1Gf8!#8J%!#8a$Q1T!s8+@Q1Uf9!s5%!sW%!|,$9!s\&BO2Q1\Q1]f6!|N1!sG'!t:$^Q1_!sG;!#7U$Q1a!sG;!#7H$Q1c!sG;!#6y$Q1gQ1hf7!x8%6!#3A2!sS'!#6b$Q1k!st;!#6C$Q1n!sG;!#66'Q1p!t=%q!t==!#5w$Q1s!st;!#5X'Q1v!st%w!st=!#5F$Q1y!st;!#5&$Q1{!sG;!#4p$Q1}!sG-!~h+!wj%!#4f&6O1Q!#4[8!sL,!s2$!#3\7n!sL-n!sL<s!sL-s!sL<y!sL-y!sL8!#43$!sL,!s2$!#439!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225f9!zt23!s>,!yu03!s;&!y<0!#4-_!~s-9!~s79!~s49!~s/:!s5%!~s-:!s\&!~s,7!zD1!sG'!~s,!sG:!~s,!sG:!~s,!sG:!~s08!v}%7!|f3!sS'!~s,!st:!~s,!sG:!~s0!t=$q!t==!~s,!st:!~s0!st$w!st=!~s,!st:!~s,!sG:!~s,7!~s77!~s-7!~s<!sL,!s2$!~s:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!~s%!sL,!s2$!~s:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225f:!zt23!s>,!yu03!s;&!y<0!~s\Q1?Q26f;Q!#?o$:!#?o%Q28O3!~M$29f8Q!#?F%0!#3D+;!#3D6<!#3D3<!#3D-=!s5%!#3D,=!s\&!#3D+:!zm1!sG'!#3D+!sG:!#3D+!sG:!#3D+!sG:!#3D/;!wN%:!}73!sS'!#3D+!st:!#3D+!sG:!#3D/!t=$q!t==!#3D+!st:!#3D/!st$w!st=!#3D+!st:!#3D+!sG:!#3D+:!#3D6:!#3D,:!#3D;!sL,!s2$!#3D9!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!#3D$!sL,!s2$!#3D9!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225f=!zt23!s>,!yu03!s;&!y<0!#3D]!~Y'=!~Y4=!~Y/>!s5%!~Y->!s\&!~Y,;!z&1!sG'!~Y,!sG:!~Y,!sG:!~Y,!sG:!~Y0<!vc%;!|L3!sS'!~Y,!st:!~Y,!sG:!~Y0!t=$q!t==!~Y,!st:!~Y0!st$w!st=!~Y,!st:!~Y,!sG:!~Y,;!~Y7;!~Y-;!~Y<!sL,!s2$!~Y:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!~Y%!sL,!s2$!~Y:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225f>!zt23!s>,!yu03!s;&!y<0!~YZ!#>u%?!#>u%>!#>u/>f=Q29f<!#>u,AQ1Gf?!#3&3@!#3&-A!s5%!#3&,!s\$@!#3&->!zS1!sG'!#3&+!sG:!#3&+!sG:!#3&+!sG:!#3&/?!w4%>!|u3!sS'!#3&+!st:!#3&+!sG:!#3&/!t=$q!t==!#3&+!st:!#3&/!st$w!st=!#3&+!st:!#3&+!sG:!#3&+>!#3&6>!#3&,>!#3&;!sL,!s2$!#3&9!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!#3&$!sL,!s2$!#3&9!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fA!zt23!s>,!yu03!s;&!y<0!#3&[!~B$A!~B/B!s5%!~B-BQ1GfA!~B/?!yk1!sG'!~B,!sG:!~B,!sG:!~B,!sG:!~B0@!vL%?!|53!sS'!~B,!st:!~B,!sG:!~B0!t=$q!t==!~B,!st:!~B0!st$w!st=!~B,!st:!~B,!sG:!~B,?!~B7?!~B-?!~B<!sL,!s2$!~B:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!~B%!sL,!s2$!~B:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fB!zt23!s>,!yu03!s;&!y<0!~BX!#>D%C!#>D%B!#>D/BfAQ29f@!#>D,TfC!~k/EfD!~k2EQ1GfD!~k/B!z<1!sG'!~k,!sG:!~k,!sG:!~k,!sG:!~k0C!vu%B!|^3!sS'!~k,!st:!~k,!sG:!~k0!t=$q!t==!~k,!st:!~k0!st$w!st=!~k,!st:!~k,!sG:!~k,B!~k7B!~k-B!~k<!sL,!s2$!~k:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!~k%!sL,!s2$!~k:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fE!zt23!s>,!yu03!s;&!y<0!~kZ!~3$FfE!~32FQ1GfE!~3/C!y\1!sG'!~3,!sG:!~3,!sG:!~3,!sG:!~30D!v=%C!{~3!sS'!~3,!st:!~3,!sG:!~30!t=$q!t==!~3,!st:!~30!st$w!st=!~3,!st:!~3,!sG:!~3,C!~37C!~3-C!~3<!sL,!s2$!~3:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!~3%!sL,!s2$!~3:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fF!zt23!s>,!yu03!s;&!y<0!~3V!#=v%G!#=v%F!#=v/FfEQ29fD!#=v,UfHfG!~\2IQ1GfH!~\/F!z,1!sG'!~\,!sG:!~\,!sG:!~\,!sG:!~\0G!vf%F!|O3!sS'!~\,!st:!~\,!sG:!~\0!t=$q!t==!~\,!st:!~\0!st$w!st=!~\,!st:!~\,!sG:!~\,F!~\7F!~\-F!~\<!sL,!s2$!~\:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!~\%!sL,!s2$!~\:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fI!zt23!s>,!yu03!s;&!y<0!~\X!y&'JQ1GfI!}z/G!yK1!sG'!}z,!sG:!}z,!sG:!}z,!sG:!}z0H!v+%G!{m3!sS'!}z,!st:!}z,!sG:!}z0!t=$q!t==!}z,!st:!}z0!st$w!st=!}z,!st:!}z,!sG:!}z,G!}z7G!}z-G!}z<!sL,!s2$!}z:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!}z%!sL,!s2$!}z:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fJ!zt23!s>,!yu03!s;&!y<0!}zT!#=V%K!#=V%J!#=V/JfIQ29fH!#=V,!yS$LQ1GfK!~K/I!yt1MQ1GfL!~K/J!sG9!~K,!sG:!~K,!sG:!~K0K!vU%J!|>3!sS'!~K,!st:!~K,!sG:!~K0!t=$q!t==!~K,!st:!~K0!st$w!st=!~K,!st:!~K,!sG:!~K,J!~K7J!~K-J!~K<!sL,!s2$!~K:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!~K%!sL,!s2$!~K:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fM!zt23!s>,!yu03!s;&!y<0!~KV!y$'NQ1GfM!}W/K!yI1!sG'!}W,!sG:!}W,!sG:!}W0L!ua%K!{J3!sS'!}W,!st:!}W,!sG:!}W0!t=$q!t==!}W,!st:!}W0!st$w!st=!}W,!st:!}W,!sG:!}W,K!}W7K!}W-K!}W<!sL,!s2$!}W:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!}W%!sL,!s2$!}W:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fN!zt23!s>,!yu03!s;&!y<0!}WR!#<z%O!#<z%N!#<z/NfMQ29fL!#<z2PQ1GfO!~$/M!yr1QQ1GfP!~$/N!sG9!~$,!sG:!~$0O!v2%N!{s3!sS'!~$,!st:!~$,!sG:!~$0!t=$q!t==!~$,!st:!~$0!st$w!st=!~$,!st:!~$,!sG:!~$,N!~$7N!~$-N!~$<!sL,!s2$!~$:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!~$%!sL,!s2$!~$:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fQ!zt23!s>,!yu03!s;&!y<0!~$T!x~'RQ1GfQ!}4/O!yG1!sG'!}4,!sG:!}40P!u>%O!{#3!sS'!}4,!st:!}4,!sG:!}40!t=$q!t==!}4,!st:!}40!st$w!st=!}4,!st:!}4,!sG:!}4,O!}47O!}4-O!}4<!sL,!s2$!}4:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!}4%!sL,!s2$!}4:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fR!zt23!s>,!yu03!s;&!y<0!}4P!#<4%S!#<4%R!#<4/RfQQ29fP!#<42TQ1GfS!}]/Q!yp1UQ1GfT!}]/R!sG9!}]0S!ug%R!{P3!sS'!}],!st:!}],!sG:!}]0!t=$q!t==!}],!st:!}]0!st$w!st=!}],!st:!}],!sG:!}],R!}]7R!}]-R!}]<!sL,!s2$!}]:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!}]%!sL,!s2$!}]:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fU!zt23!s>,!yu03!s;&!y<0!}]R!x|'VQ1GfU!|i/S!yE1!sG'!|i0T!ts%S!z\3!sS'!|i,!st:!|i,!sG:!|i0!t=$q!t==!|i,!st:!|i0!st$w!st=!|i,!st:!|i,!sG:!|i,S!|i7S!|i-S!|i<!sL,!s2$!|i:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!|i%!sL,!s2$!|i:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fV!zt23!s>,!yu03!s;&!y<0!|iN!#;F%W!#;F%V!#;F/VfUQ29fT!#;F2XQ1GfW!}:/U!yn1YQ1GfX!}:2W!uD%V!{,3!sS'!}:,V!st9!}:,!sG:!}:0!t=$q!t==!}:,!st:!}:0!st$w!st=!}:,!st:!}:,!sG:!}:,V!}:7V!}:-V!}:<!sL,!s2$!}::!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!}:%!sL,!s2$!}::!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fY!zt23!s>,!yu03!s;&!y<0!}:P!xz'ZQ1GfY!|F2X!tP%W!z93!sS'!|F,W!yp1!sG'!|F,!sG:!|F0!t=$q!t==!|F,!st:!|F0!st$w!st=!|F,!st:!|F,!sG:!|F,W!|F7W!|F-W!|F<!sL,!s2$!|F:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!|F%!sL,!s2$!|F:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fZ!zt23!s>,!yu03!s;&!y<0!|FL!#:X%[!#:X%Z!#:X/ZfYQ29fX!#:X2\Q1Gf[!|o2Z!ty%Y!zb3]Q1Gf\!|o/Z!zA1!sG'!|o,!sG:!|o0[!ux%Z!t=;!|o,!st:!|o0!st$w!st=!|o,!st:!|o,!sG:!|o,Z!|o7Z!|o-Z!|o<!sL,!s2$!|o:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!|o%!sL,!s2$!|o:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225f]Q1h!xg%i!sO$3!s>,!yu03!s;&!y<0!|oN!xx'^Q1Gf]!{o/[!yA1!sG'!{o,!sG:!{o0\!tx%[!zy3!sS'!{o,!st:!{o0!st$w!st=!{o,!st:!{o,!sG:!{o,[!{o7[!{o-[!{o<!sL,!s2$!{o:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!{o%!sL,!s2$!{o:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225f^Q1h!xg%i!sO$3!s>,!yu03!s;&!y<0!{oJ!#9^%_!#9^%^!#9^/^f]Q29f\!#9^2`Q1Gf_!|@/]!yj1aQ1Gf`!|@/^!sG9!|@0_!uI%^!{J3!sS'!|@,!st:!|@0!st$w!st=!|@,!st:!|@,!sG:!|@,^!|@7^!|@-^!|@<!sL,!s2$!|@:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!|@%!sL,!s2$!|@:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225faQ1h!xg%i!sO$3!s>,!yu03!s;&!y<0!|@L!xv'bQ1Gfa!{L/_!y?1!sG'!{L0`!tU%_!zV3!sS'!{L,!st:!{L0!st$w!st=!{L,!st:!{L,!sG:!{L,_!{L7_!{L-_!{L<!sL,!s2$!{L:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!{L%!sL,!s2$!{L:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fbQ1h!xg%i!sO$3!s>,!yu03!s;&!y<0!{LH!#8d%c!#8d%b!#8d/bfaQ29f`!#8d2dQ1Gfc!{u/a!yh1eQ1Gfd!{u2c!t~%b!{#3!sS'!{u,b!st9!{u0!st$w!st=!{u,!st:!{u,!sG:!{u,b!{u7b!{u-b!{u<!sL,!s2$!{u:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!{u%!sL,!s2$!{u:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225feQ1h!xg%i!sO$3!s>,!yu03!s;&!y<0!{uJ!xt'fQ1Gfe!{%2d!t2%c!z33!sS'!{%,c!yj1!sG'!{%0!st$w!st=!{%,!st:!{%,!sG:!{%,c!{%7c!{%-c!{%<!sL,!s2$!{%:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!{%%!sL,!s2$!{%:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225ffQ1h!xg%i!sO$3!s>,!yu03!s;&!y<0!{%F!#7v%g!#7v%f!#7v/ffeQ29fd!#7v2hQ1Gfg!{R2f!t[%e!z\3iQ1Gfh!{R/f!z;1!sG'!{R0g!u<%f!st;!{R,!st:!{R,!sG:!{R,f!{R7f!{R-f!{R<!sL,!s2$!{R:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!{R%!sL,!s2$!{R:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fiQ1h!xg%i!sO$3!s>,p!s>%q!s>&!s;%!y<0!{RH!xr'jQ1Gfi!zR/g!y;1!sG'!zR0h!t<%g!zR3!sS'!zR,!st:!zR,!sG:!zR,g!zR7g!zR-g!zR<!sL,!s2$!zR:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!zR%!sL,!s2$!zR:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fjQ1h!xg%i!sO$3!s>,p!s>%q!s>&!s;%!y<0!zRD!#6|%k!#6|%j!#6|/jfiQ29fh!#6|2lQ1Gfk!z{/i!yd1mQ1Gfl!z{2k!te%j!z{3!sS'!z{,j!st9!z{,!sG:!z{,j!z{7j!z{-j!z{<!sL,!s2$!z{:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!z{%!sL,!s2$!z{:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fmQ1h!xg%i!sO$3!s>,p!s>%q!s>&!s;%!y<0!z{F!xp'nQ1Gfm!z/2l!sq%k!z/3!sS'!z/,k!yf1!sG'!z/,!sG:!z/,k!z/7k!z/-k!z/<!sL,!s2$!z/:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!z/%!sL,!s2$!z/:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fnQ1h!xg%i!sO$3!s>,p!s>%q!s>&!s;%!y<0!z/B!#6&%o!#6&%n!#6&/nfmQ29fl!#6&2pQ1Gfo!zX2n!tB%m!zX3qQ1Gfp!zX/n!z71!sG'!zX,!sG:!zX,n!zX7n!zX-n!zX<!sL,!s2$!zX:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!zX%!sL,!s2$!zX:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fqQ1hfo!zX%n!zX-qQ1p!s>%q!s>&!s;%v!s;%w!s;%O!zXB!xn'rQ1Gfq!yX/o!y71!sG'!yX,!sG:!yX,o!yX7o!yX-o!yX<!sL,!s2$!yX:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!yX%!sL,!s2$!yX:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225frQ1hfp!yX%o!yX-rQ1p!s>%q!s>&!s;%v!s;%w!s;%O!yV@?Q26fs!#50%r!#50/rfqQ29fp!#502tQ1Gfs!z%/q!y`1uQ1Gft!z%/r!sG9!z%,r!z%7r!z%-r!z%<!sL,!s2$!z%:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!z%%!sL,!s2$!z%:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fuQ1hfs!z%%r!z%-uQ1p!s>%q!s>&!s;%v!s;%w!s;%O!z%@!xl'vQ1Gfu!y5/s!y51!sG'!y5,s!y57s!y5-s!y5<!sL,!s2$!y5:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!y5%!sL,!s2$!y5:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fvQ1hft!y5%s!y5-vQ1p!s>%q!s>&!s;%v!s;%w!s;%O!y3>?Q26fw!#46%v!#46/vfuQ29ft!#462xQ1Gfw!y^/u!y^1yQ1Gfx!y^/v!y^7v!y^-v!y^<!sL,!s2$!y^:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!y^%!sL,!s2$!y^:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fyQ1hfw!y^%v!y^-yQ1p!s>%q!s>&!s;%v!s;%w!s;%O!y^>!xj'zQ1Gfy!xj/w!xj7w!xj-w!xj<!sL,!s2$!xj:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!xj%!sL,!s2$!xj:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225fzQ1hfx!xj%w!xj-zQ1p!s>%q!s>&!s;%v!s;%w!s;%O!xh<?Q26f{!#3H%z!#3H/zfyQ29fx!#3H2|Q1Gf{!y;/y!y;7z!y;-z!y;<!sL,!s2$!y;:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!y;%!sL,!s2$!y;:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225f}Q1hf{!y;%z!y;-}Q1p!s>%q!s>&!s;%v!s;%w!s;%O!y;<!xG1{!xG-{!xG<!sL,!s2$!xG:!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!xG%!sL,!s2$!xG:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225f~Q1hf|!xG%{!xG-~Q1p!s>%q!s>&!s;%v!s;%w!s;%O!xE:?Q26p+01@!~]&~!~]0~f}Q29f|!~]-!xs-}!xs-}!xs<~!xs-~!xs<!sL,n!sL<s!sL-s!sL<y!sL-y!sL8!xs%!sL,!s2$!xs:!sL,a!sL<c!sL-c!sL<{!sL-{!sL<}!sL-}!sL225p+01BQ1h!wx$!xy%~!xy,!sD&p!sD+q!sD&!sA+v!sA+w!sA%O!y,:!x10!s[&!td&!s5'!x79!sR1n!sR?s!sR1s!sR?y!sR1y!sR;!xI$!sR1!s5'!xO9!sR1a!sR?c!sR1c!sR?{!sR1{!sR?}!sR1}!sR5!x-%C!xg&A!xg$!s['3!sG0p!sG+q!sG,!sD+v!sD+w!sD+O!xn8!~u'D!~u%!sf&!~x,!s7$p!yk$29!s|$!#3%6!yA$B!yP1B!yP?C!yP1C!yP?C!yP1C!yP?C!yP1C!yP?C!yP1C!yP?C!yP1C!yP?C!yP1C!yP?C!yP1C!yP?C!yP1C!yP6F!yP&D!yP+C!yP1F!yP&D!yP+C!yP-F!yP&D!yP+!%zq;Q!xB5D!xB1D!xB?D!xB1D!xB?D!xB1D!xB?D!xB1D!xB?D!xB1D!xB?D!xB1D!xB?D!xB1D!xB?D!xB1D!xB6G!xB&E!xB+D!xB1G!xB&E!xB+D!xB-G!xB&E!xB+D!xB9!~j,H!~j,G!~j3!s<$F!~j&E!~j7!xk$F!xz1F!xz?G!xz1G!xz?G!xz1G!xz?G!xz1G!xz?G!xz1G!xz?G!xz1G!xz?G!xz1G!xz?G!xz1G!xz6J!xz&H!xz+G!xz1J!xz&H!xz+G!xz-J!xz&H!xz+!%oW9!wl6H!wl1H!wl?H!wl1H!wl?H!wl1H!wl?H!wl1H!wl?H!wl1H!wl?H!wl1H!wl?H!wl1H!wl6K!wl&I!wl+H!wl1K!wl&I!wl+H!wl-K!wl&I!wl+H!wl7!}f,L!}f,K!}f3Kp!xf$!}f%I!}f7!x=$J!xL1J!xL?K!xL1K!xL?K!xL1K!xL?K!xL1K!xL?K!xL1K!xL?K!xL1K!xL?K!xL1K!xL6N!xL&L!xL+K!xL1N!xL&L!xL+K!xL-N!xL&L!xL+!%cm7!w>6L!w>1L!w>?L!w>1L!w>?L!w>1L!w>?L!w>1L!w>?L!w>1L!w>?L!w>1L!w>6O!w>&M!w>+L!w>1O!w>&M!w>+L!w>-O!w>&M!w>+L!w>5!|b,P!|b,O!|b3Op!x6$!|b%M!|b7!wg$N!wv1N!wv?O!wv1O!wv?O!wv1O!wv?O!wv1O!wv?O!wv1O!wv?O!wv1O!wv6R!wv&P!wv+O!wv1R!wv&P!wv+O!wv-R!wv&P!wv+!%Wm5!vh6P!vh1P!vh?P!vh1P!vh?P!vh1P!vh?P!vh1P!vh?P!vh1P!vh6S!vh&Q!vh+P!vh1S!vh&Q!vh+P!vh-S!vh&Q!vh+P!vh3!{^,T!{^,S!{^3Sp!w^$!{^%Q!{^3!wH+R!wH1R!wH?S!wH1S!wH?S!wH1S!wH?S!wH1S!wH?S!wH1S!wH6V!wH&T!wH+S!wH1V!wH&T!wH+S!wH-V!wH&T!wH+!%KW3!v:6T!v:1T!v:?T!v:1T!v:?T!v:1T!v:?T!v:1T!v:6W!v:&U!v:+T!v:1W!v:&U!v:+T!v:-W!v:&U!v:+T!v:1!zZ,X!zZ,W!zZ3Wp!w-$!zZ%U!zZ7!vc$V!vr1V!vr?W!vr1W!vr?W!vr1W!vr?W!vr1W!vr6Z!vr&X!vr+W!vr1Z!vr&X!vr+W!vr-Z!vr&X!vr+!%?'1!ud6X!ud1X!ud?X!ud1X!ud?X!ud1X!ud6[!ud&Y!ud+X!ud1[!ud&Y!ud+X!ud-[!ud&Y!ud+X!ud/!yV,\!yV,[!yV3[p!vV$!yV%Y!yV7!v5$Z!vD1Z!vD?[!vD1[!vD?[!vD1[!vD6^!vD&\!vD+[!vD1^!vD&\!vD+[!vD-^!vD&\!vD+!%2M/!u66\!u61\!u6?\!u61\!u66_!u6&]!u6+\!u61_!u6&]!u6+\!u6-_!u6&]!u6+\!u6,!xR,`!xR,_!xR3_p!u~$!xR%]!xR7!u_$^!un1^!un?_!un1_!un6b!un&`!un+_!un1b!un&`!un+_!un-b!un&`!un+!$}e,!t`6`!t`1`!t`6c!t`&a!t`+`!t`1c!t`&a!t`+`!t`-c!t`&a!t`+`!t`'!wN,d!wN,c!wN3!|I$b!wN&a!wN7!u1$b!u@1b!u@6f!u@&d!u@+c!u@1f!u@&d!u@+c!u@-f!u@&d!u@+!$pg'!si,g!t2&e!t2+d!t21g!t2&e!t2+d!t2-g!t2&e!t2+!sD$!vJ/h!vJ,g!vJ3g!tv%!vJ%e!vJ,!t'%i!tj&g!tj+f!tj1j!tj&h!tj+g!tj-j!tj&h!tj+!$c_%!sg,k!sg&i!sg+h!sg-k!sg&i!sg+!sD%!uQ+l!uQ,k!uQ3k!tQ%!uQ%i!uQ3m!tG&k!tG+j!tG-n!tG&l!tG+!$Vx%!tD$o!tD,!$VH/Q1=g00_lg00a;S2=g00a[Q1>Q1>O2S2>g00b;S2?!s9%!sh&o!sh$S2@Q1FO4g00b[S2AQ2>O1S2BO3S2Cp+020!s'$Q2@Q28g00c;Q!s>&O2Q1>Q2Ag00dHS2DO1Q2;Q2DO1g00e4S2EQ1>f1O2S2Fg00eRS2GQ1>!sE$f0S2Hg00fTS2I!s;'g?S2Jg00g^S2KQ2Kg00h>S2Lg00h^S2MQ!sQ&Q2JQ!sG$Q!sB$iBS2N!+$^$imS2O!uX$BO2S2Pg00jPS2Qg00k7S2R!sA$3O2S2S!uh$kZS2TO7S2UQ2:Q2KO1Q!t59Q!t0$Q!sx$l:S2Vg00laS2W!s<$SQ!tD&fO2O3S2XO4Q2TO7O8g00mD!sw,LO2S2Yg00mff0f2g00nXS2Zg00o2S2[g00oRS2\O2Q1CQ2[g0102f0f2O2Q2\O3dg010^!uV%f1O3O4S2]i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123S2!su%AQ1Bf0O2S2_Q!#UA%Gf1!y7&`O2!+,u$pB1!sZ$af0!y0'1hO2i247__arith!t2$4g011=g011[S2bQ1^Q2b!s|$G!z8%20!t#&cg012:S2df0O1O2Q20O2i251n!tk$5!yu%Q!yp/Q2FQ!y\&Q2H!wp9!x/@!ww2K!ww%eQ2Qg012ZS2f!sG$!sD%MO2S2gQ11Q1QO!w6$!xE$S2h!yEJ!t<%X!sv'FO2S2iO3S2jQ2VQ!t:&gQ19O3S2k!yL+Q2YQ2]!x?%!x3%!x&%!wz'l!wz'Gf0!u:$S2mQ1SO2S2n!w/&2`!t=&o!vt$!x-1p!x--!xK$2124!s_'@Q2dQ1^O1S2q!wZ&eg013=Q1;Q28O2S2rg013]Q1!'x7&sO6!t`$!#;,$cf!~y$Af0!sv$cQ2dQ2rO1S2t!#=s$g014nQ2bQ2r!y0$!s]$!y0%2!y0&uf2O2S2vQ1Af2!sm$uQ!y='O2O!v$%5f0!ys$!tM$!sk-!zv'wf!#<V$f1!sh$wQ2q!tO+5JQ1@Q!t/2qO2S2xO2S2y!#8y%!sF01F!se%S2zg0161Q2vQ2y!sK3>f0i261x!tq$6Q1FO1S2{O2S2|!tH$6ZS2}Q2vO1g0178Q!#79%A!s`$!s['A!s=&2}!u6$f0O2O1i271y!sH$7!sN%f2f2Q2ZQ1>!#3%$xQ2|g017]!s{'!s%/G!t/0!s19G!tE'ZQ1>g018!'d^$!s1$f!~q$!tX$4O2i281m!s]$8!}c&2u!s%$Z!sf$uO2Q2qQ2{g019J!xT$!tW'2d!yw$!tO82b!sg'!xZ&!sI'^Q1F!sA&!wL$<OBO<O6f0O4Q2zp-0!t''!#350g019oS2~!sA$E!vF&S30f1g01:MS31!+#i$4S32!#3^Ag01:kS33!#3zUX!~K$!#9s$!+:_%2S34!~M&!scA34Q2QQ2j!~z'7S35!#4'&g01;OS36!se835g01<3S37!sE7f4O6!#3pDi294__x!s4%9i2:4__p!#90$:!w:,!}1'f!#7}%38!}-03!+&1$S39!|J$3:g01<WS3;!#36&`!z{$!|Q$2oO2O2f3!#4_0!s+$9!s+$:f0g01=1S3<f4p+024f1O4!#4o$i2;3Ha!u=%;g01=NS3=Q2=Q2>Q!#A1'!}}%4Q2BO3f2O2ei2<2Ha!s[$<!uP$<i2=1a!s1$=g01>WQ2CQ2@Q2tO3eO9g01?a!#A9&f0O3Q1:g01@iS3>Q1CQ1<p+022f0O1Q2:Q1;O1S3?O3O1S3@g01ABQ28p+023Q27Q2uO1!|c$5!tJ%!tE%Q1:Q3@Q!sw'f3f1O1Q!sl%!v7-=!wG'~!sv$f!ym$A!wS&2!s5%B!#5j%4!wb&CO2S3D!w}+f4!#7S-f4f!#N>%S3EQ!v[5!sq%7!sq$!ve-!t7$Fg01BKS3GQ1MQ1RO2S3H!#?>$!#<6$3I!#??&R!#Lk%BQ1S!xW-000S3J!sK'!sY$Kg01C3S3Lg01COS3M!t&%f1O3pB0!s]$012<S3NQ3KQ3L!sc'!s}/!sF$OQ!tf&jO2S3PQ!t[,j!t[+21!t[3Q!s|&!tF&j!tF5R!tF0!sh0!sF$S!tF&2!vq$T!tF,22!tF,3!tF3U!tF022!tF5V!tF13!tF3W!uf'xO2S3X!uf-x!tF,0!tF3Y!uf1x!tF5Z!tF10!tF3[g01D3S3\p+02!']o&~Q1B!s6$!s3'!~n&]!s4'Dp+02!s<%!ta1p-!s%&!z>'!}y%=Q2Dg01Ddg01EPS3^!#:@$F9S3_!sJ$[O2Q!s<$Q!s7&ZO2!s1'XQ1!%xI$3O3g01FbO2!#9+&O3S3`!#E@+!#9+$!s+$!#8v%f4!s65EQ1>f3O2S3aO4O4f!s_;30O4!sf<4O2O4O4O4!#F[B!#8;:!#:5bOO2S3b!#:0&!#9&96O6S3cO7g01GN!sH7O5S3dO7!#GC+H!t|O!tD:7O6S3e!#;lAbQ2Q!#H=&!uH%HQ1d!#<W$f!s9'tO2O3S3g!#<:'!twC!tBAg!v^$!#OR&!srD!#Pq+!u_:8O6O8!s$%!#=,@!#<}&>4__x!s4%>i2?4__x4!s4$?!#=9$i2@4__p!s\%@i2A4__p!sV%A!|i9!#=''38f3O2f4O2Q3<O2Q1@f6Q1Af4!#9Q$!#`4'~Q1Gf3!sN$1Gf!#I4$!#3h&!{|%hf:!~10!s+1!#=t0>!s+$?!#>$$!s+$@!s+$Af0Q3<Q1~f@f!t\$Af<!#P\+B!#:-'2O2f<f?f@!s=$f:f;f=p+02:O;!#>a&B7__sat8!vo%Bi2C!s7&!#Lt$Ci2D!s7&3!s7$Di2E!s7&!#?M$Ei2F!s7&5!s7$Fi2G!s7&6!s7$Gi2H!s7&7!s7$Hi2I!s7&8!s7$Ii2J!s7&9!s7$Ji2K3Hi!#RV$KQ3>Q3FO1ei2L2H!#Ih$L!s+$7g01H2S3i!#=085!#=023f!{X$jei2M2A!xw%Mi2N2A!#CL$N!s+$!#?b$!#?4&3AQ3DQ3j!wp45!#?[1!#?@+jO!#?T%k!yR$B!t],K!#?3$l!t#$!#?9<8!#?97mQ3HQ3JQ3NQ3OQ3PQ3QQ3RQ3SQ3TQ3UQ3VQ3WQ3XQ3YQ3ZQ3[Q!#9o$A!#9o1AO2Q!#9d1C!#9dH!#8]3!#7_&!#8483!#84$3!s=5a!#8,v!#3N95O6!#6+G!#Jr+Q!#7\]!t8AfQ2VQ!#9O,c!#6sa!#Z^2j!#7y$n!t5$f!#71Ue!#6qN!#6i$!#6[$!#6S$!#6K;3;Q1@f3!#LE$!#Li$!#6H&Q1~!#6A$!+e%$!#H|$!|S%3O2Q3hf9!#60Q!#6&6!#5y$f@f?!#7P+!{`&fO2f<O2f<!#6#$Cf:f;f>p+02;O:!#6#$!#5t$!#5i$!#5^$!#5S$!#5H$!#5=$!#52$!#5#$!#4t$!#4m,mO1e!#4g-Q!#4b:6!#4b9o!se%M!#4V<kQ3lQ3o!#4V:g01I=S3p!#:'$p+023O2S3q!wH$!+=^%!s<$!#34%BO3S3r!sD$A!tj&3!#_C$3s!#_C$3t!sD$T!sA/u!s9$U!#QC$!s;$3S3v!s;$VQ1Wf4!sq,BO2S3wQ1\!$2^$21O1O5S3x!sS8FO2S3yQ1^Q1_!sS-z!sS8`O2S3{!t$$a!sS-|!sS8bO2S3}!sS$c!sS-~!sS8fO2S40!#`x%5S41!sL8jO2S4!$u]$k!sy,43!sS8mO2S44!sS$n!sS-5!sS8oO2S46!%eE'p+022!#pF&!s`$2S47O5S48!se8rO2S49!t:$s!t:-:!sS8uO2S4;!%GW'!t:+w!t:-<O5S4=!se8xO2S4>!%:4$!t:-?!sS8zO2S4@!%,Q$!sS-A!sS8|O2S4B!$y\$!sS-C!sS$@!#:v&!y=+!#B]$!s5'!$nR%S4D!sU1k!sU1!s5'!$Bh%S4E!sU1n!sU1n!sU3F!sU1s!sU1s!sU3G!sU1y!sU1y!sU3H!sU,24!|M-!sU%!s5'!#|4%S4I!sU1a!sU1a!sU3J!sU1c!sU1c!sU3K!sU1{!sU1{!sU3L!sU1}!sU1}!sU3MQ1@Q3!s[$25f4!{[83S4N!sD&!ze63S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4!~v$kO!#xv%!#r#S!#w;,U!#=7B!t1$_!#K?%!#Y~03!#oT$4!#|E$2S4l!#;&$Q3pQ3rQ4kp+01g!s4$tQ4j!t{Z!#rq,h!t{Hn!#9^$f1!#9@$4m!#]N2!u-/!w-$n!u--uQ4!$0A$!s4$vQ4hQ1!#5,$~!s[$g01IXQ19f0O2S4o!z+%4o!#3[%4!#Hh%O2f4f1p+01]!#lI%!tp%!#bf&3ve!t-$xQ4gg01JBS4pQ1W!#=`240!#=V+S4!ze$4f4Q!#;31f3f1Q3wQ2dQ1\O1S4r!w1C!#D8?SQ2V!#D>,PO3S4s!#D0'!wEC1~!#cx$0!#=-$4t!wA$!w;,O!sX%4!#e3&Q3wO2e!u#`!ty$4s!#F9&EQ14O1S4uO2S4vO3S4w!#VO1!u:EQ1GQ4tQ4uO2Q38!u9=Q1GQ3wQ4rO2S4xQ40O2eO4!}Me!$%b@Q2VQ!wY+!}wK!#8_$!{}$!w_$y!{z1Q!}t+!}]d!u3?!wR&k!u3O!#|i&4y!wW%!#|f2Q!}w+1~Q4x!#|H$p+01WO<!|t$zQ4fQ!|o%!|S-!#D30!|S%yQ2q!|KoiO3S4z!|KWFO2S4{!|KDy!|Kiz!ty&|!|8Y{!#Ia$!|8Dy!#~I$4}!|8~!|85z!|8]!wL$~!|8~!|8>|!|8^~!wW%!|8A}!|8,S!|8&|Q4e!|85!#Lp0!|8%{Q!#9]p!#7b$`O2O3S50!|@W`O2S51!|@D{!|@h50Q4vO3S52!|@X51!#9RI{!#9R$53!|@~!|@4!wF+!|@V!wL$4!|@~!|@=!wR&!|@X54!#9RE53!|@,O!|@&~Q4d!|@5!#U]0!|@%}!|@xb!|@%5!|@WbO2S56!|@D}!|@i5!|@&7!|@Y6!|@J}!|@&8!|@~!|@55!|@]!wL$9!|@~!|@>7!|@^9!|@G8!|@,K!|@%41Q4cg01KOQ1W!x0$Q!#^G&Q2^Q2a!ur,2lQ2p!sv+O7!se$3Q4b!}#4!#^c1f3f0Q42!}#b!#it%n!zhQf0!#`F$5:Q5:!zj>42Q42!|hh3n!|h&;!x<$e!|hS:!x7&m!|hA!vn$O2S5<Q3s!|h~!|h1!wE+!|hV!wM$=!|h~!|h>;!|h^=!|hG<!|h,C!|h&5Q4a!|%5!#g90!|%%4!|%h!#:&2m!#:&$>!z?O5:!|B&mO2S5?!|?B4!#:%h>!|?&@!|?Y?!|?J4!|?&A!|?~!|?4!wE+!|?V!wJ$B!|?~!|?>@!|?^B!|?GA!|?%f~!|<&8Q4`!|<56Q1^Q47!|5%6!#Uea!|59o!|5%C!|5XoO2S5D!|5B6!|5iC!#Ul$5E!|5Y!+_6%!|5D6!#Ul$5F!|5~!|55C!|5]!wJ$G!|5~!|5>E!|5^G!#UlE5F!|5&z!|5&:Q4_!|55!#xJ0!|<%9!#9Kwr!|<%H!|<XrO2S5I!|<B9!|<iH!#9K%J!|<YI!#9KI9!#9K%K!|<~!|<5H!|<]!t|$L!|<~!|<>J!|<^L!#9KFK!|<&v!|<&=Q4^!|<5;Q1^Q4<!|5%;!#9Kwu!|5%M!|5XuO2S5N!|5B;!|5iM!#9K%O!|5YN!#9KI;!#9K%P!|5~!|55M!|5]!wJ$Q!|5~!|5>O!|5^Q!#9KFP!|5&r!|5&?Q4]!|55!$1[0!|<%>!#9Kwx!|<%R!|<XxO2S5S!|<B>!|<iR!#9K%T!|<YS!#9KI>!#9K%U!|<~!|<5R!|<]!wJ$V!|<~!|<>T!|<^V!#9KFU!|<&n!|<&AQ4\!|<5!$:D0!|<%@!|<xz!|<%W!|<XzO2S5X!|<B@!|<iW!|<&Y!|<YX!|<J@!|<&Z!|<~!|<5W!|<]!wJ$[!|<~!|<>Y!|<^[!|<GZ!|<&j!|<&CQ4[!|<5!$C,0!|<%B!|<x|!|<%\!|<X|O2S5]!|<BB!|<i\!|<&^!|<Y]!|<JB!|<&_!|<~!|<5\!|<]!wJ$`!|<~!|<>^!|<^`!|<G_!|<&f!|<&DQ4Zfb!s1$EQ4Yf^!s1$FQ4XfZ!s1$GQ4WfV!s1$HQ4VfR!s1$IQ4UfN!s1$JQ4TfJ!s1$KQ4SfF!s1$LQ4RfB!s1$MQ4Qf>Q3pQ3LQ4Pg01L]!s?$NQ4Og01M9S5a!}b-!$H$5f6f3f2!}&$!$c033C!$WK,0O2S5bg01NKS5!%J4%24!sq+3O1f1O3S5d!t1$f2g01OYS5eQ5!%K&%25!%Ep&24O1f!~%$fQ3;Q!st+5!st+!sG+g!sD$v!sD+w!sD0hO2S5ig01P3Q5gQ5hf0O3O3!$dsY>!$ds1>!$ds4@!$ds5!vK&!zy3!%0,C!$d%;5!$b{0!$u@WSQ2VQ!%0?P!#4U&!|'E!s+$9!y;';Q3:!$`w-1!%-[+4m!vK0!$`W'f0f<!vm$f;O!$n3$!$_eYS5jO3i2O3Hb!$m`$OQ3>Q5d!$_q&K!s+$=O9Q!{n1!$PR4f5!{n'5b!z2,4!sI+!{F+k!{F&Q5eQ5fQ5i!s/$!z;-!ta%P3Hbc!tL$P!ta$k!ta4!$j>$!s$YQ1@Q!$`f$!$`N$!$`6$!$`%$!$_r0!$KX&!%Mr$21Q2<O2S5lO1S5m!&`M-!$BV+Q!sD%n!sD2!$9b%!sD&o!sD2!$0f%!sD&p!sD1!$#m%!%SE%!w?%i!sQ&q!&}20!$#X+!sF&r!sD2!#vs%!sD&s!sD2!$^w6!sQ&t!t74!#eA%!sF&u!sD2!$^V6!sQ&v!sq4!#Sg%!sF&w!sD2!#Jo%!sD&x!sD2!#Aw%!sD&y!&X`15n!$R$$5nQ2!&MB45r!sD&r!&''65s!sD&s!sD8u!sD&u!sD8w!sD&w!%zI65m!sD&m!%^O65!$T+%5o!sD8p!sD&p!sD8!%0~%5x!sD8y!sD&y!%[G/f4!yq-5q!%XE&!#;9/5tO3!$\125v!&&M4!s$OeQ1?!$j#%!sy$Q5lO4ei2Q3DS!$|M$Qi2R3DS!#6>$Ri2S2Hg!s2$Si2T3Ha!s3%Ti2U2M!sK%Ui2V2B!#3B$Vi2W2B!#51$W!$WV$n20010!s#$12!s/&i2X2H!%3y$Xi2Y2B!%Gq$Y!sX=!sR'Z5Rdon!#4H$Z!sUE[5Rhcr!tj%[!sU+1!sU;\3Ros!s3$\!sSE]4Rxfl!s4$]!sTE^5Rtext!s5$^!sUE_4Rcm!%HL$_!sTE`4Rn!sT&`!sTEa3Rx!sS%a!sSEb3Rx!u[%b!sSEc5Rtim!wd%c!sUEd5C!x;+d!sUEe5C!x;+e!sUEf4C!va'f!sTEg3Cc!sS%g!sSEh4C!w6'h!sTEi3Cn!sS%i!sSEj3C!wc&j!sSEk3C!wc&k!sSEl4C!z?'l!sTEm3C!{q&m!sSEn4C!{q'n!sTEo5C!y<+o!sUEp5C!|H+p!sUEq5Hhmap!s5$q!sUEr5Hhoff!s5$r!sUEs4Hh8!s4%s!sTEt4Hha!v6%t!sTEu3Hh!s3%u!sS=i2v3HH!#Fc$vi2w4Hse!uc%wi2x2HH!s2$xi2y1g!s1$yi2z2hb!s2$zi2{1!sH%{i2|1!$}Q$|o").
Qed.

Lemma hfp6_extra_null : forall H hb g x, hfp6 H hb (gzh_set_extra g None) x -> hfp6 H hb g x.
Proof.
  intros H hb g x Hx. unfold hfp6 in *. cbn [gzh_extra gzh_name gzh_comment gzh_set_extra obuf_in] in Hx.
  destruct Hx as [A | [A | [A | A]]]; [left; exact A | contradiction | right; right; left; exact A | right; right; right; exact A].
Qed.

Lemma hctx6_extra_null : forall v hb g, hctx6 v hb g -> hctx6 v hb (gzh_set_extra g None).
Proof.
  intros v hb g (HF & S1 & S2 & S3 & F1 & F2 & F3 & P1 & P2 & P3).
  unfold hctx6. cbn [gzh_extra gzh_name gzh_comment gzh_set_extra gzh_extra_max gzh_name_max gzh_comm_max].
  split; [intros x Hx; exact (HF x (hfp6_extra_null _ _ _ _ Hx))|].
  split; [unfold sep; lia|]. split; [exact S2|]. split; [exact S3|]. split; [exact I|]. split; [exact F2|]. split; [exact F3|].
  split; [exact I|]. split; [exact I | exact P3].
Qed.

Lemma hctx6_set_extra_len : forall v hb g x, hctx6 v hb g -> hctx6 v hb (gzh_set_extra_len g x).
Proof. intros v hb g x H. apply (hctx6_same v hb g); try reflexivity; exact H. Qed.

(** MFRAME is an MFRAMEH for any header (InflHdCom3.MFRAMEH_of_MFRAME's text) *)
Lemma MFRAMEH_of_MFRAME_x : forall v hb g p0 p1 M M', MFRAME v p0 p1 M M' -> MFRAMEH v hb g p0 p1 M M'.
Proof. intros v hb g p0 p1 M M' (A & B & E). split; [exact A|]. split; [exact B|]. intros x N1 N2 N3 N4 _. exact (E x N1 N2 N3 N4). Qed.

Section ExlCrcH.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.

  (** the memory at the crc32 call, a header: length, extra_len, hold's two bytes *)
  Definition exlh_mb (M : word -> option byte) (h : Z) : word -> option byte :=
    wbytes (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 h)) (zw (cv_hd v + 32)) (Z_to_le_bytes 4 h))
      (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 h)) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (h / 2 ^ 8)).

  (** the crc32 call, to its return at + 0xf48 (E12's exl_tc_crc with the extra_len store inside) *)
  Lemma exlh_tc_crc : forall s c r R1 M hb g,
    0 <= is_check s < 2 ^ 64 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ECALL v r s R1 ->
    exists R2 mem3,
      msteps DPImg.psegs (mkst R1 (Z_to_bv 64 AddrP.f_crc32) (exlh_mb M (ir_hold r)) s6p_rom)
        (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf40))) mem3 s6p_rom)
      /\ getr R2 10 = zw (exl_crc2 s (ir_hold r)) /\ getr R2 2 = zw (cv_sp v - 224)
      /\ getr R2 8 = zw (cv_S v) /\ getr R2 9 = zw (ir_left r) /\ getr R2 3 = getr (cv_R0 v) 3 /\ getr R2 4 = getr (cv_R0 v) 4
      /\ getr R2 22 = zw (cv_S v + 168) /\ getr R2 25 = zw A6P_JTAB /\ getr R2 20 = zw 16209
      /\ getr R2 18 = zw (ir_have r) /\ getr R2 19 = zw (cv_P0 v + ir_put r) /\ getr R2 23 = zw (ir_hold r) /\ getr R2 24 = zw (ir_bits r)
      /\ getr R2 27 = zw (cv_I0 v + ir_next r)
      /\ LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 /\ RETC v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3
      /\ hrep6 mem3 (cv_hd v) hb (gzh_set_extra_len g (wrap32 (ir_hold r)))
      /\ MFRAMEH v hb g (ir_put r) (ir_put r) M mem3 /\ 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32.
  Proof.
    intros s c r R1 M hb g Hck HC HR HM HRC RI HCl.
    destruct HCl as (A1 & A2 & A10 & A11 & A12 & Q25 & Q8 & Q3 & Q4 & Q21 & Q24 & Q19 & Q9 & Q18 & Q22 & Q23 & Q26).
    pose proof C as C0. open_ictx C0. pose proof HM as HM0. open_lmem HM0. pose proof RI as RI0. open_rinv RI0. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof HC as HC1. destruct HC1 as (HF & _).
    set (L := wrap32 (ir_hold r)).
    set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))).
    set (Mh := wbytes Ma (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r))).
    set (Mb := exlh_mb M (ir_hold r)).
    assert (HMa : LMEM v (mkW (iset_length s L) c r) Ma).
    { unfold Ma. rewrite exl_le4_wrap32.
      apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_length_h M (cv_S v) _ s L (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HRCa : RETC v (mkW (iset_length s L) c r) Ma) by (unfold Ma; retc_tower C HRC).
    assert (HRa : hrep6 Ma (cv_hd v) hb g).
    { assert (Hag1 : agree_out [(cv_S v + 108, 4)] M Ma).
      { subst Ma. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
      apply (hrep6_agree _ M Ma _ hb _ HR Hag1); [intros a Ha; subst Ma; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HF x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    pose proof HRa as HRa'. destruct HRa' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    assert (Hagh : agree_out [(cv_hd v + 32, 4)] Ma Mh).
    { subst Mh. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Ggh : forall x, Ma x <> None -> Mh x <> None) by (intros x Hx; subst Mh; apply wbytes_grows, Hx).
    assert (Hfar : far6 v [(cv_hd v + 32, 4)]).
    { apply (far6_hfp v hb g Ma _ HC HRa).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    pose proof (LMEM_agree_far v C _ _ c r Ma Mh HMa Hput Hfar Hagh Ggh) as HMh.
    pose proof (RETC_agree_far v C _ _ Ma Mh HRCa Hfar Hagh) as HRCh.
    assert (HRh : hrep6 Mh (cv_hd v) hb (gzh_set_extra_len g L))
      by (subst Mh L; exact (hrep6_st_extra_len Ma (cv_hd v) hb g _ HRa (bufs_off_ctx v hb g HC))).
    assert (AGb : agree_out (HOLE v) Mh Mb)
      by (unfold Mb, exlh_mb; fold Ma; fold Mh; apply (hole_wbytes v C); [apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia] | lia | cbn; lia]).
    assert (Gb : forall x, Mh x <> None -> Mb x <> None) by (intros x Hx; unfold Mb, exlh_mb; fold Ma; fold Mh; apply wbytes_grows; apply wbytes_grows; exact Hx).
    pose proof (LMEM_agree_hole v C _ c r Mh Mb HMh Hput AGb Gb) as HMb.
    pose proof (RETC_agree_hole v C (mkW (iset_length s L) c r) Mh Mb HRCh AGb) as HRCb.
    pose proof (lm_rod _ _ _ HMb) as Mrodb. pose proof (lm_map_f _ _ _ HMb) as Mmapb. unfold mapped, INF_FRAME, INF_SCRATCH in Mmapb.
    assert (D0 : cell DPImg.psegs Mb (cv_sp v - 224 + 116) 1 (ir_hold r))
      by (unfold Mb, exlh_mb; apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | cbn; lia | cbn; lia]).
    assert (D1 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 1) 1 (ir_hold r / 2 ^ 8))
      by (replace (cv_sp v - 224 + 116 + 1) with (cv_sp v - 224 + 117) by lia; unfold Mb, exlh_mb; apply cell_write_same; lia).
    pose proof (rdn2_cells Mb (cv_sp v - 224 + 116) (ir_hold r) (ir_hold r / 2 ^ 8) ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
    remember (Z_to_le_bytes 1 (ir_hold r) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)) as d eqn:Ed in Hrdn.
    assert (Hlen : length d = 2%nat) by (rewrite Ed; reflexivity).
    rewrite <- Hlen in Hrdn.
    destruct (CRC Mb R1 (is_check s) (cv_sp v - 224 + 116) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0xf40))) Hrdn
                ltac:(clear - Hck; lia) ltac:(clear - Csp; lia) ltac:(rewrite Hlen; clear - Csp; cbn; lia) ltac:(rewrite Hlen; cbn; lia)
                ltac:(unfold CRC_FR6pJ; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { intros x Hx; apply Mmapb; unfold CRC_FR6pJ in Hx; clear - Hx; lia. }
    { intros _; right; lia. }
    { apply ROMok; exact Mrodb. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact A1. }
    { exact A2. }
    { exact A10. }
    { change (reg_get R1 11) with (getr R1 11); rewrite A11; reflexivity. }
    { change (reg_get R1 12) with (getr R1 12); rewrite A12, Hlen; reflexivity. }
    assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d))
      by abstract (apply Forall_forall; intros b Hb; apply in_map_iff in Hb; destruct Hb as (y & <- & _);
        pose proof (bv_unsigned_in_range _ y) as Ry; unfold bv_modulus in Ry; change (2 ^ Z.of_N 8) with 256 in Ry; exact Ry).
    assert (EC0 : CkModel.crc32_z_model (cv_sp v - 224 + 116) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
      by abstract (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
    assert (EC : CkModel.crc32_z_model (cv_sp v - 224 + 116) (is_check s) (map bv_unsigned d) = exl_crc2 s (ir_hold r))
      by abstract (rewrite EC0; unfold exl_crc2; f_equal; rewrite Ed, bytes2_val, !OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflArmLib6p.wrap8_mod, Z.shiftr_div_pow2 by lia; reflexivity).
    assert (HA32 : 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32) by abstract (rewrite <- EC, EC0; apply icrc32_upd_range32; exact Hbm).
    rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) Mb mem3)
      by (eapply agree_out_weaken; [exact AG|]; intros x Hx; unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *; cbn in Hx |- *; clear - Hx; lia).
    assert (HFb : MFRAME v (ir_put r) (ir_put r) Mh Mb) by exact (MFRAME_of_hole v C (ir_put r) Mh Mb AGb Gb).
    assert (HFc : MFRAME v (ir_put r) (ir_put r) Mb mem3)
      by (split; [lia|]; split; [exact Hgrow|];
        intros x N1 N2 N3 N4; rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity).
    assert (HCh : hctx6 v hb (gzh_set_extra_len g L)) by exact (hctx6_set_extra_len v hb g L HC).
    exists R2, mem3. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|].
    split; [rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q25|]. split; [rewrite (Hfr2 (9%bv : reg) eq_refl); exact Q8|].
    split; [rewrite (Hfr2 (3%bv : reg) eq_refl); exact Q3|]. split; [rewrite (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
    split; [rewrite (Hfr2 (22%bv : reg) eq_refl); exact Q21|]. split; [rewrite (Hfr2 (25%bv : reg) eq_refl); exact Q24|].
    split; [rewrite (Hfr2 (20%bv : reg) eq_refl); exact Q19|]. split; [rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q9|].
    split; [rewrite (Hfr2 (19%bv : reg) eq_refl); exact Q18|]. split; [rewrite (Hfr2 (23%bv : reg) eq_refl); exact Q22|].
    split; [rewrite (Hfr2 (24%bv : reg) eq_refl); exact Q23|]. split; [rewrite (Hfr2 (27%bv : reg) eq_refl); exact Q26|].
    split; [exact (LMEM_agree_scratch v C (iset_length s L) c r Mb mem3 HMb Hput AG' Hgrow)|].
    split; [exact (RETC_agree_scratch v C (mkW (iset_length s L) c r) Mb mem3 HRCb AG')|].
    split; [exact (hrep6_mframe v hb _ (ir_put r) (ir_put r) Mh mem3 HCh HRh ltac:(clear - Hput; lia) ltac:(clear - Hput; lia)
                     (MFRAME_trans v _ _ _ _ _ _ HFb HFc))|].
    split; [| exact HA32].
    (* MFRAMEH from M: the length store (state), the extra_len store (footprint), then MFRAME *)
    assert (HMFh : MFRAMEH v hb g (ir_put r) (ir_put r) M Mh).
    { clear - CS Hh0 Hh80. subst Mh Ma.
      apply MFRAMEH_wb; [apply MFRAMEH_wb; [apply MFRAMEH_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
        | rewrite length_Z_to_le_bytes; cbn; lia |].
      - intros x Hx. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
      - intros x Hx. right. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
    exact (MFRAMEH_trans v hb g g _ _ _ M Mh mem3 HMFh (MFRAMEH_of_MFRAME_x v hb g _ _ Mh mem3 (MFRAME_trans v _ _ _ _ _ _ HFb HFc))
             (fun x Hx => Hx)).
  Qed.
End ExlCrcH.
End FXG.
