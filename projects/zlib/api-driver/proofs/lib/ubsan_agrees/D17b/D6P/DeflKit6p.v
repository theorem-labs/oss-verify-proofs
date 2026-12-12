(*                   (zlib 1.4): the P twin of flush's 1.4              (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_4p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflKit6p () := KReplay.lz_vm "#$,mI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees2E16MemRel:in_frangesC<!soU4D17b3D6P9DeflKit6p3FXG4Walk2GD!sys<region_facts!v5,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3powK!w1?2!sD=8positive!sKI3!sKG1!t[@1!u>=add!uw>t!yGZ8DSLayout8p_window!tP=mulC:!t4U8ZlibSpec6zmodel<DeflateState9ds_w_size!u7c6p_prev!smfhead!u_t<ds_hash!ubh=p_pending_buf!tzt>ds_lit_buf!w`jstrm!sm[Z!sm'zp_out!z^<6of_natC!#3G09Datatypes6length!vLt:cs_out_rev!t&t7ds!vZ%!zMtcs_avail!vq$!w`b5zp_in!trg6ZIface7arr_len!umt8cs_inpu!y<3!#9]%no!yu=3sub!#;@r8apart_ijK!zs;3nat!#9&-!sE72K!uC74True01I!sB=0C4!ub&9micromega;ZifyClasses;rew_iff!{@$!sm2Peano2lt!siB5mkrelI!u5@!#=n34Znat5Nat2Z6inj_lt!uW82eq!v8>4list01I!tn5:ZM!ty,!t?$!x8$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!x$7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA!|l92eq!wh8!tZ-=!tZ0C!yQ<4find!#7EY:FillWinMem5apar!#5J,5Lists7ListDef3nth!v#=prod00!#70V!#5P'<DeflBlkApi6p:zr_!#Ig$sK!tCA!~;C2K!~;M2!zCD5Psatz06!sOK!tLO1!#3A?3!sD@2!#3AE8!sJF6!}`E3!sIE4!sIE2!~NI3!xL<6option!so8!t:25!uoF!sJG3!sJF!wOG7!~o9or!#9T3!s@%5False00I45stdpp9bitvector;definitions2bv!#49-!#PF3N02I!vkC0!#B}m3arrI!#Byr5cstrm00!t#t=d!s3%_state00!#X`sRZ!#7HY7BitsLib2BR!#6^[2DP5DPImg5pseg!#[5tFd!#\y`5cells!#J:rge!#K{c;zsl_scalars!src9zsl!#Jv%!#;nk8zsl_outA!xAs6RZmisc!s}s3CSTC8!szU7CatExec6wbyte!wQ[:SymEx2Expr2zw!#JN73and01!{4aA!{4$_write_other!#;3H!#GME7!spD!#?_%5!sOK7!{=cA!|1-_frame!sxc!{;$SIZE!#T-78eq_ind_r!sD86!sD%!#[F<to_nat!#c%t!#Z~$p!#Xv[!#85&6BR!#Yd^!#_5&;d!#4gd!sr':dsl_array!#7Ig9TreeM!s0$tree_len!tqd9dsl_pendA!}qa9!s7$!wG^!sn&6mapped!uMc8d!{p'!#7-q9!#8,$_st!#9/sin_GDo!v]a;sub!#tJz3GDoC!#Gp?;bv_unsigne!#3O=moduloC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!#:e$!#A#qse!x=t8!{/%_i!#jP;3fs!#@_m3ZRF!t9=snd!t9m5rod6p!#;n5!#TO:3!#@H^D!#mo$_!xod!uC1Slow6_1p;cells16_set!#>9J!#TU>3Pol!#y}A3!z}n;!#l:%!{%$!td5!#gT-7!#h?%!sMB9and_morph!#?+8!#i%$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#j#Dapp!#i`=9is_nonneg!sp69SatDivModCZ_mod!sP&!sW'!#4w:>pow_pos!sNC:pow!sJ&".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record DKH (ROM : (word -> option byte) -> Prop) (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
           (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z) : Prop := {
  dsh_L : ZRH6p K mem S sp p zp ds;
  dsh_ret : ret_ok ra;
  dsh_zr : ZR6p mem S p zp ds;
  dsh_flush : 0 <= flush <= 5;
  dsh_wf : DWF ds;
  dsh_rom : ROM mem;
  dsh_roml : rom_local6p ROM;
  dsh_K : 0 <= FR <= K }.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp K FR.

Let HL : ZRH6p K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Let HKF : 0 <= FR <= K := dsh_K _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Definition Fd : franges := ZRF K S sp p zp ds.
(* [comment removed for export] *)
Definition GD : franges := (sp - K, K - FR) :: tl Fd.
(* [comment removed for export] *)
Definition GDo (st : cstrm) : franges :=
  [(sp - K, K - FR); (S, ds6p_SIZE); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (PB, PBL); (strm, zsl_SIZE);
   (OUTB, Z.of_nat (length (cs_out_rev st)))].

Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma region_facts :
  K <= sp <= 2 ^ 63
  /\ (0 <= S /\ S + 5968 <= 2 ^ 63) /\ (0 < W /\ W + 2 * ws <= 2 ^ 63)
  /\ (0 <= PV /\ PV + 2 * ws <= 2 ^ 63) /\ (0 <= HD /\ HD + 2 * hs <= 2 ^ 63)
  /\ (0 <= PB /\ PB + PBL <= 2 ^ 63) /\ (0 <= strm /\ strm + 112 <= 2 ^ 63)
  /\ (0 <= OUTB /\ OUTB + (OLEN0 + AV0) <= 2 ^ 63)
  /\ (0 <= INP /\ INP + ILEN < 2 ^ 63).
Proof using HL.
  pose proof (zrh_sp _ _ _ _ _ _ _ HL) as Hsp. pose proof (zrh_W _ _ _ _ _ _ _ HL) as HW0. pose proof (zrh_in _ _ _ _ _ _ _ HL) as HI.
  pose proof (zrh_rng _ _ _ _ _ _ _ HL) as HR. unfold zr_regions, ds6p_SIZE, zsl_SIZE in *.
  repeat match type of HR with Forall _ (_ :: _) => apply Forall_cons_iff in HR; destruct HR as [? HR]; cbn [fst snd] in * end.
  repeat split; lia.
Qed.

(* [comment removed for export] *)
Lemma apart_ij : forall i j, (i < j)%nat -> (j < 9)%nat ->
  apart (nth i (zr_regions K S sp p zp ds) (0, 0)) (nth j (zr_regions K S sp p zp ds) (0, 0)).
Proof using HL. intros i j Hij Hj. apply apart_get; [exact (zrh_apart _ _ _ _ _ _ _ HL) | exact Hij | cbn; lia]. Qed.

(* [comment removed for export] *)
Ltac apartF i j H := pose proof (apart_ij i j ltac:(lia) ltac:(lia)) as H; unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE in H.

Lemma mapped_i : forall i, (i < 8)%nat ->
  mapped mem (fst (nth i (ZRF K S sp p zp ds) (0, 0))) (snd (nth i (ZRF K S sp p zp ds) (0, 0))).
Proof using HL.
  intros i Hi. pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM. unfold ZRF in HM |- *.
  do 8 (destruct i as [|i]; [apply Forall_inv in HM; exact HM | apply Forall_inv_tail in HM]). lia.
Qed.
Ltac mappedF i H := pose proof (mapped_i i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE in H.

Lemma BRH_d : BRH Fd S p PBL.
Proof using HL.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). apartF 1%nat 5%nat Ap15.
  unfold BRH, Fd, ZRF, ds6p_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia|].
  do 5 apply sub_franges_later. apply sub_franges_here; lia.
Qed.

Lemma HFS_d : sub_franges Fd S ds6p_SIZE.
Proof using . unfold Fd, ZRF. apply sub_franges_later; apply sub_franges_here; lia. Qed.

(* [comment removed for export] *)
Lemma in_Fd : forall x,
  (sp - K <= x < sp \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + (OLEN0 + AV0)) ->
  in_franges Fd x.
Proof using . intros x Hx. unfold Fd, ZRF, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. lia. Qed.

Lemma in_GD : forall x,
  (sp - K <= x < sp - FR \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + (OLEN0 + AV0)) ->
  in_franges GD x.
Proof using . intros x Hx. unfold GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE. cbn [in_franges tl]. lia. Qed.

Lemma GD_Fd : forall x, in_franges GD x -> in_franges Fd x.
Proof using HKF. intros x Hx. unfold GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE in *. cbn [in_franges tl] in *. lia. Qed.

Lemma in_GDo : forall st x,
  (sp - K <= x < sp - FR \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + Z.of_nat (length (cs_out_rev st))) ->
  in_franges (GDo st) x.
Proof using . intros st x Hx. unfold GDo, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. lia. Qed.

Lemma GDo_GD : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> in_franges GD x.
Proof using . intros st x Hx Hle. unfold GDo, GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE in *. cbn [in_franges tl] in *. lia. Qed.

Lemma GDo_mono : forall st st' x, in_franges (GDo st) x ->
  Z.of_nat (length (cs_out_rev st)) <= Z.of_nat (length (cs_out_rev st')) -> in_franges (GDo st') x.
Proof using . intros st st' x Hx Hle. unfold GDo, ds6p_SIZE, zsl_SIZE in *. cbn [in_franges] in *. lia. Qed.

Lemma out_GD : forall x, in_franges GD x -> ~ (sp - FR <= x < sp).
Proof using HKF HL.
  ltac2:(KReplay.run1z (kr_t_DeflKit6p ()) [] "#%aWp%1p%2p%3p'2g0000S10g000Ng001Wf0O2g002jg004GS11Q11g004bS12p,1Kp,2spO2Q12!s0$g005>g005[S13g0069S14g006^S15O1O1S16Q!s@$7CS17Q!s%0!sG&8O1S19O1!s$$2S1:O2O2S1;Q!tK$Q12g007hS1<p,1S!tI$g008FS1=p,1SQ13Q14!s%-7!s+17!s2'!t<&>O1S1?!t<&!s$0S1@O2Q!tM'AQ!ur'8cS1BQ1<g009?S1Cp,1pO1!tW$Q1=Q!s7'g00:HS1DQ16g00:eS1Ep,2ds!uK%F!t%-G!uP+!s|%<@S1H!s|3!s7&Q!s`0I!s`2=GS1J!s`3!s7&Q!tY'>NS!w~$!tY%!st-L!st2?lS1M!st3M!st+g00A:S1N!sq&!w?-!vy&OO1S1P!t10Q!t12BZS1R!t13!s7&!x84!y/$S!we,T!t#-U!t#2CaS1Vp,2z!t$0!s8'Q1=g00DhS1Wg00EHQ!{Y$Ehg00GDS1X!v<'1O2O1S1Yg00H]Q!s>-S1Z!uN0[!tJ/J;S1\!tJ-B!tJ$!s8'g00KA!t?%LTQ!t:1!sw,]O2S1^O2S1_O2S1`O2S1aO2S1bO2S1cO2S1dO2!tD$;Q1dg00MnS1e!|/+NGS1f!}I$p,2FRO2S1gf3!t\$f3!}k&O2O1f0!sg%!s_$AQ1cQ!sk'Q1gf7!sW%7!sW2!sN%1Q1GQ1b!sW0;!sW%;!sW2!sN%1Q1IQ1a!sW0?!sW%?!sW2!sN%1Q1LQ1`!sW0C!sW%C!sW2!sN%1Q1QQ1_!sW0G!sW%G!sW2!sN%1Q1UQ1^!sW0K!sW%K!sW2!sN%1Q1[Q1]!sW0O!sW%O!sW2[Q1]g00NdS1hg00P=S1ig00P\S1jQ1i!xx$Q;S1kg00QWS1lg00R3S1mg00R^S1nQ1iQ!sQ&!y]&<!{z$5!#3I$og00S6S1pg00S[S1qQ10Q1nQ1WQ1Bg00T:S1r!sj$<g00T\S1s!sH$<O2S1t!t$'!sx'Q!sD&!t-,uO<g00U6S1vg00UVS1w!u&$VBS1xQ!s3'bS1yQ10!s3$W@S1z!s3+^S1{g00XBS1|!s;'XmS1}g00YLS1~Q1~g00YlS20g00ZLS21!{~%[7S22!tz+23g00[ZS24Q!s<&!tr+25O4g00\AS26O7g00\aQ!t;&Q20O2S27g00]Cf0f2Q1sg00^5S28g00^US29O2g00_5Q!s8$_Of0f2O2Q29O3dg00`;!tQ%f1O3O4S2:i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q1of0i237__arith!s<$3O4i247liafas!sO%4Q1kQ1lQ1m!x+$!w]'j!s%=iO1O1S2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2B!yO&!xR'3Q17Q1OO1S2CO1S2DO2S2EQ1pQ!yU1Q1r!y75uQ2BQ2D!y@&!sb%FO<Q1v!x|$Q!y+&Q!y#&Q!xz&Q1{!w[+1}Q!xf$Q20Q!x\$Q25Q!xG+!sy%GO4Q26O7Q27Q2:!w3%!w#%!vv&2Ef0!vk'!v`%!xt$`ZS2Hg00abS2Ig00b>!uH$!xu$JQ!}2$b^!#@B$1S!#5q%1pp,2zp!#7&$6S2Kg00d3!s^%!|}$<O4S2LO4S2MQ2IQ2J!v5+2KQ2LO4O2Q1hQ1iQ2;!x61iQ2;!}m,6O2S2N!w/:i!sI$t!si$6!}?'!sX$O!v}d3!v},!sy%P!v}DN!v}3!uO02;Q!ym+6!wy&Q!uO9!uF%2O!yN&!yCfP!uD$!y8EQ!y85Q2HQ!x3+2;!x-5<!x-4<!#6u/!#Ex'2RO2S2S!x;C<Q2R!|:'!sX$T!x;o!sy%U!v$DS!x;A<!x;+2R!x;&V!x;:!uF$2T!x;mU!x;JV!x;C<!x;5=!x;4=!x;,PO2S2W!x-C=Q1P!}C'!sX$X!}Cp!sy$Y!usDW!x-A=!}C,P!x-&Z!x-:!uF$2X!x-mY!x-JZ!x-C=!x-5>!x-4>!}C0>O1S2[O2S2\!x6C>Q2[!}>'!sX$]!}>p!sy$^!u{D\!x6A>!}>,[!x6&_!x6:!uF$2]!x6m^!x6J_!x6C>!x65?!x64?!x604!#6V-`O1S2aO2S2b!xCC?Q2a!xC'!sX$c!xCp!sy$d!v0Db!xCA?!xC,a!xC&e!xC:!uF$2c!xCmd!xCJe!xCC?!xC5@!xC4@!xC08O1S2fO2S2g!x6C@Q2f!x6'!sX$h!x6p!sy$i!u{Dg!x6A@!x6,f!x6&j!x6:!uF$2h!x6mi!x6Jj!x6C@!x6/kQ1lp-0p-!#Fg$!s%Ng00dSS2kQ1wg00e3S2lg00e_S2m!sD%fHS2n!u1$>O2S2oQ!s?$Q!s:&<O2!s71;O2!s1&!#RI'O3O3S2pO3g00g1S2qO2S2rQ!tB$Q2l!sf1@O2S2sQ2pO3Q!sP%t!sP:BO2S2u!sP/v!sP9!#M|$2BO1S2w!#Pv$x!s]/y!t/:wO2S2z!sP/{!sP:AO2S2|!sP/}!sP:?O2S2~!sP-30!sP&!s/+!sb,!t=+!tp+!uX+!v35!w_2=!wN,iO2O3S31!tA+2!tA'2!su4v!tA4{!te4!tA+~Q!s{-3!s{'3!u>Xr!s/4!t5+s!t5/4!txN!tbY!t1+!vF5!tLQ!xHX!t1,!v04!tLH!vT+|!vT/5!tb<!sA+!v0}!tL,!wV4!tLP!y:6t!tL~!tL%!t1+!|DY!w@b!|-?!~a5u!xa/6!tbr!sw,!v0F!tLH!wVO!tL5!|->!tL}!{pG!w@}!~zG!tL>!#4HX!urk!#7<X!urG!z4G!tLb!{Zb!w@b!~dG!tL6!~v+z!~v/7!tbN!sS,!v0j!tL6!wV=!tLG!{pP!tLk!{pY!w@k!~dY!sw+!#42F!ur}!#6~F!urY!z4G!tLb!{Zb!w@b!#>JGv!tLr!#A>a!w@b!#A>F!y%,!tL|!{ZG!w@}!~NG!tL>!#3tX!urk!#6hX!#Ira!tLk!{Zb!w@b!~NQ!#>''x!#>'-8!tb`!se+!v0Y!tL?!wVF!tL>!{pG!tLt!{pP!w@t!~dP!tL5!#42O!urt!#6~O!urP!z4G!tLb!{Zb!w@b!~dG!#AU+!tLj!#A$X!w@k!#I\X!tLt!{ZG!w@}!~NG!tL>!#3tX!urk!#6hX!#I\X!tLt!{Zb!w@b!~NY!#VhX!urk!#Y\X!~Nk!tLk!{ZY!w@k!~NY!sw,!#3tE!ur}!#6hF!urY!z4G!tLb!{Zb!w@b!~NG!#?D4!tLb!#@ja!w@b!#IFa!tLk!{ZG!w@}!~NG!tL>!#3tX!urk!#6hX!#IFa!tLk!{Zb!w@b!{Z/!$2h%O3!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$`Q!$mU+g]S39Q10Q!s+4g00h;S3:Q10f@O2f8!$G^&O4f4Q!s>%<O2O4f2!s]'!s:$:O2f6!s2&>O2O4O4f1!t,1!sB$9O2f5!s2&=!sn$3!sF0;O2f7!s2&?!sn%O4Q!$oE+hYS3;!$I/6g00i=S3<!$IK7!$Ib>g00iaS3=!s1%jDS3>!s1&gS3?Q10Q15O2S3@Q!s4&OO2S3AO3S3BQ!s-%Cg00kJS3D!sI'SO2S3E!$J[&!$K0?!tG$Q3E!s/'!sg%9O2!s1'!$|s$OO1S3F!$Hu'3GQ3DQ3B!t1&O7g00l1S3HQ1~O1Q!vA9Q!v<VQ3CQ!uN,7Q2`O1O2S3I!uSOI!$_c&T!$Fa$J!u32Q!u-~!u-$?O2S3K!u%OKg00lSS3L!w[-4!ut&Q2Y!wK%M!u>~!u>72CO2S3N!u>ONQ!u9%2P!yf->!y^,O!u9~!u973FO2S3P!u9OP!u948!y]%QO3S3R!wJ~!wJ8`O2S3S!u7OSQ!ty%T!{]~!{]8>O2S3U!tyOU!}`'@!w%%V!u%hg00m6S3W!sB;ZS3X!sB7fBO6!u,B!#4F&!%$$%3YQ24!uC'BQ3>!s/$A!{b-!sN&ZO3O3!uM-!w19!u%9!taBU!vR$Y!w=I!t~%V!tXyS!tXUT!tXyP!tXUR!tXyN!tXUO!tXyK!tXUM!tXyI!tXUJ!tXyE!tXU!$ez&O7g00n>!sW7O5O7!s$1!#4vC!u39!#4U9C!#4UCZ!uN$A!#6F3g00nb!v]m!#5E$@Q3ZO3!vhU@!tm+O6O8!s$3!$iz:i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>5__x10!s5$>i2?!s5$!t\%?i2@!s5$!t]%@i2A!s5$!t^%Ai2B!s5$!t_%Bi2C!s5$!t`%Ci2D!s5$!ta%Di2E4__p!t#%Ei2F4__p!s~%F!$lA[oFS3[!%Fd&ff0f3O2S3\f3O2f=O!%F~%f=Q1=f>f?O2O2Q3\!s,%!s]-1f4O2S3]f4!s]3TO2Q3]!sW42f5O2S3^f5O2f<!sW+<Q1Df=Q!%Ir%3^!s^43f6O2S3_f6O2!%Db$!s^$;!%Kj$f<!sW%_!s^44f7O2S3`f7!s^8:!sW%`!s^45f8O2S3af8O2f:!s^+:!s^&;!sW%a!s^46f9O2S3bf9!s^3@O2Q3b!sW+1fGQ1Bf9!s^&7!sS%ff:f8O2!s$%!sN%Q12f;f9O2!sU'f;!#AZ$!sH0<!sH0<!tu&=O2S3c!sR3>!sR0>Q!sH5?!sH0?!st&@!tg5A!sO0AQ1DfB!x4&!sO1C!sO0C!#NN$!sH0D!sH0DQ1=fEfF!sp'g00o`S3d!s6'!t0+11fIQ12f9!wZ&!%H2%ff9f:!xa'B!v_%O2Q3dpB1000!s+\125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0!u>$<!%NK%!uK%!%?j&KO2f[O2Q1ZQ1Y!%Q[-!%Rg'!%Sj+!%T,'!%Tp&!%U6,!%Uy'!%Vg&!%W2'!%A$$1Kf[!tO$!tG$f2f3f4f5f6f7f8fZp,3HKFOK!$y|$i2G;!%E{%_de!%F_$Gi2H4Ap07!s4$Hi2I4Ap06!s4$Ii2J4Ap05!s4$Ji2K4Ap0!$zi$Ki2L4Ap03!s4$Li2M4Ap02!s4$Mi2N4Ap0!#8R$Ni2O3HINpB012Oi2P4HOUT!s4$Pf1f0O2n20010!s#$12!s/&i2Q1H!sK$Qi2R5Hstrm!s5$R!sZ+1!sZ3!sU'S3HPB!s3$S!sSET3HHD!s3$T!sSEU3HPV!s3$U!sSEV2HW!s2$V!sREW2HS!s2$W!sREX3Hsp!s3$X!sS?2!sS$Y2Hx!sR$Yi2Z1!s1%Zo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma GD_img : forall x, in_franges GD x -> IMG6P_LO <= x < IMG6P_HI -> False.
Proof using HKF HL. intros x Hx Hi. exact (zrh_img _ _ _ _ _ _ _ HL x (GD_Fd x Hx) Hi). Qed.

Lemma GDo_img : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  IMG6P_LO <= x < IMG6P_HI -> False.
Proof using HKF HL. intros st x Hx Hle Hi. exact (GD_img x (GDo_GD st x Hx Hle) Hi). Qed.

Lemma out_GDo : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> ~ (sp - FR <= x < sp).
Proof using HKF HL. intros st x Hx Hle. exact (out_GD x (GDo_GD st x Hx Hle)). Qed.

(* [comment removed for export] *)
Definition CST (w pv hd : arr) (st : cstrm) : Prop :=
  arr_len w = 2 * ws /\ arr_len pv = ws /\ arr_len hd = hs /\ cs_input st = cs_input (ds_strm ds)
  /\ Z.of_nat (length (cs_out_rev st)) + cs_avail_out st = OLEN0 + AV0
  /\ 0 <= cs_avail_out st /\ OLEN0 <= Z.of_nat (length (cs_out_rev st)).

(* [comment removed for export] *)
Definition RZmisc (m1 m : word -> option byte) (st : cstrm) : Prop :=
  rod6p m /\ ROM m /\ agree_out (GDo st) m1 m /\ mapped m (sp - K) K /\ (forall x, mem x <> None -> m x <> None).

(* [comment removed for export] *)
Definition RZ (m1 m : word -> option byte) (w pv hd : arr) (st : cstrm) : Prop :=
  cells DPImg.psegs m W 1 1 (arr_len w) (arr_get w)
  /\ cells DPImg.psegs m PV 2 2 (arr_len pv) (arr_get pv)
  /\ cells DPImg.psegs m HD 2 2 (arr_len hd) (arr_get hd)
  /\ zsl_scalars DPImg.psegs m strm zp S st /\ zsl_input DPImg.psegs m zp st /\ zsl_outA m zp st
  /\ RZmisc m1 m st
  /\ CST w pv hd st.

Definition DI (m1 m : word -> option byte) (X : deflate_state) : Prop :=
  BRm m X /\ RZ m1 m (ds_window X) (ds_prev X) (ds_head X) (ds_strm X)
  /\ (ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lbs).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma RZmisc_st : forall m1 m (b : Z) bs st,
  RZmisc m1 m st ->
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  sub_franges (GDo st) b (Z.of_nat (length bs)) ->
  Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  (forall x : word, b <= bv_unsigned x < b + Z.of_nat (length bs) -> m x <> None) ->
  RZmisc m1 (wbytes m (zw b) bs) st.
Proof using HKF HL HRL.
  intros m1 m b bs st (HRC & HRD & HAG & MF & HGR) Hb0 Hb1 HG Hol Hm. unfold RZmisc.
  split; [split; [apply (trees_rod_clear_wr R6p _ _ (proj1 HRC)) | apply (rom_clear_wr _ _ _ _ (proj2 HRC))];
         (apply wr_ok_wbytes; [apply wr_ok_refl | exact Hm | lia | lia])|].
  split.
  { apply (proj1 HRL m _ HRD). intros x Hx.
    assert (Hag1 : agree_out [(b, Z.of_nat (length bs))] m (wbytes m (zw b) bs)).
    { apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia]. }
    apply Hag1. intros Hin. cbn in Hin. apply (GDo_img st (bv_unsigned x)); [apply HG; cbn; lia | exact Hol | exact Hx]. }
  split; [apply agree_out_wbytes; try lia; [exact HAG | exact HG]|].
  split; [apply mapped_wbytes; exact MF|].
  intros x Hx; apply wbytes_grows; exact (HGR x Hx).
Qed.

(* [comment removed for export] *)
Lemma RZmisc_mono : forall m1 m st st',
  RZmisc m1 m st -> Z.of_nat (length (cs_out_rev st)) <= Z.of_nat (length (cs_out_rev st')) -> RZmisc m1 m st'.
Proof using .
  intros m1 m st st' (HRC & HRD & HAG & MF & HGR) Hle. unfold RZmisc.
  split; [exact HRC|]. split; [exact HRD|]. split; [| split; [exact MF | exact HGR]].
  intros x Hx. apply HAG. intros Hin. apply Hx. exact (GDo_mono st st' _ Hin Hle).
Qed.

Lemma RZmisc_eqo : forall m1 m st st',
  RZmisc m1 m st -> cs_out_rev st' = cs_out_rev st -> RZmisc m1 m st'.
Proof using . intros m1 m st st' H E. apply (RZmisc_mono m1 m st st' H). rewrite E. lia. Qed.

Lemma RZ_st_S : forall m1 m w pv hd st (b : Z) bs X,
  RZ m1 m w pv hd st -> BRm m X ->
  S <= b -> b + Z.of_nat (length bs) <= S + 5968 ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof using HKF HL HRL.
  ltac2:(KReplay.run1z (kr_t_DeflKit6p ()) [] "#&iWp%1p%2p%3p%4p%5p%6p'2g010=S10g010`S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g011>Q10Q11Q15!sE%:O1S1;pB1000S1<Q1<g011`S1=Q!s%$g012og0!sD$>g00VBS1?Q1:O1g014Hg015iS1@f8f7f6f5f4f3O6g017<g018>S1Ag005[S1B!u#/7CS1C!s4$!s++!s%2!uV+CQ!uQ'DO1S1EO1S1FO1!s$,S1G!s5/!s9%HQ!t?-!sw-CQ1GO1S1I!sW3J!sW7CQ!sO5Kg019FS1Lp,3memp,1Sp,1pg00:HS1Mg00A:p,2dsO1!sy$!wW$NO2S1Of8f1O;g004bS1Pp,1Sf4O2Q1Pg008FS1Qf5g00DhS1Rg00EHS1SQ1:f4O2O1O2Q1Qp,1S!tv1!ty/2!v]1!vT&T!u71!u?,UO2S1VO2f3Q1@f<f;f:f9f8f7O6g004GS1Wg01:YS1XQ1Af<g009?S1Yp,1p!uR&3O1g00P\S1Zg00P=S1[!s8$KAS1\Q1>f;O2g01;]S1]!s5&O7Q1WQ!sy,<@S1^!sy-!u/,_Q1Z!s%$[!s6%`Q!sz%:O2Q!su%:!su5=GS1a!su'_Q!s[+9!s[+9!s[&g01=0S1b!s`'BZS1c!s`%p,2zp!we$8O6!sQ%><S1d!sQ$!sC$f8O4!s?%?FS1e!s<,3!s<%@YS1ff=f<f8O3g01B0S1g!w$'O4O2!s$,Q1@f>g01CDS1hf=g01DGS1if8O1f7O3!w_'O6f0!u^&>Q!wK3!vE'!uc&=O2S1j!uf&!s3$k!vF/?Q!w8,!vA%jQ!sH4!vc7<!vc+<!w@+b!sV&!vY4;!vY$Q!vT%?!v>%;!vT$Q1e!s7,3!s7$ff@f?!s4%gf>!vW$;!vE3!tk'@!u54!tk$>!tk+>!y,1@!uC4!ue-b!sH&!u54<!u5/@!t|%<!u5+!s7+!u5'Af@!s4%gf?!u7%!u5/Q1@fBQ1hfAQ1if<O1f;O3!ui$>f=!xH-B!uQ9@O2S1l!uT&!s3$m!uW/C!uW4lQ!sH+b!sH&!uW4?!uW/C!uF%?!uW+!s7+!uW'DfC!s4%gfB!ud$?!uW1!t['D!yQ9A!wd+A!yQ1D!ti6@!ti/D!tX%@!ti+!s7+!ti'EfD!s4%gfC!tk%!ti,Q1@fFQ1hfEQ1if@O1f?O3!uC$BfA!w@-F!u,9C!u,+C!u,1G!u,6C!u,/G!tt%C!u,+!s7+!u,'HfG!s4%gfF!u:$C!u,/!t7'H!t76D!t7/H!s~%D!t7+!s7+!t7'IfH!s4%gfG!t9%!t7'Q1@fJQ1hfIQ1ifDO1fCO3!tg$FfE!v<%!tS$J!tS6F!tS/K!tB%G!tS+!s7+!tS'LfK!s4%gfJ!t`$G!tS,!sl'L!s[%H!sl+!s7+!sl'MfL!s4%gfK!sn%!sl%Q1@fNQ1hfMQ1ifHO1fGO3!tB$JfI!u?%!t0$N!sw%J!t0+O!s7%K!t0+PfO!s4%gfN!t=$K!t0'!sV$P!sV%L!sV+QfP!s4%gfO!sX%O4!t^%RQ1hfQQ1ifLO1fKO3!t&$NfM!t^%efR!sr%N!sr+TfSfO!sr%R!t#$O!sr%!sC$UfTfP!sC%S!sE%O4Q1@fVQ1hfUQ1ifPO1fOO3!sm$RfQ!t5%ffWfVfR!s_%V!sl$SO4g002j!t#$WQ1Pp,1Kp,2spO2!s4$2spg005>S1n!{t$B!#B|3!#=9%o!#?2&pO1O2S1qO2O2S1r!t$+g007hS1sp,1SO2S1tQ1PQ1VQ1qO2S1uO2S1v!sS%g008cS1wQ1s!#:}'O2S1x!sX$Q!#;9,MQ1_g00:eS1y!#BG%O2S1zO2S1{!t$&|O2S1}!tU+!s{$^!s{,~!s{'!#6l'zO2S20!sd%21O2S22!sd1a!sd+23!sd'a!ta2>NS24!ta+O2S25!sx&6O2S27!sx/g00?lS28!s}'!sz&!s7'Q1OO2S29Q!vr&2:!t]1c!t],;!t]'!s:&!#DO3oO1S2<!#D#'2=O2S2>!th&?O2S2@!th2CaS2A!z\$!t1%B!tl'!s;'!t>$RQ1SQ1>g00EhS2Cg00GDS2D!uw'1O2O1S2Eg00H]S2FQ!sA-S2GO2S2HO2!tU&IO2S2J!tR/J;S2K!tR-LQ1w!tR$!s;'!#7I$g00LTS2M!t+1NO2S2O!t++PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2X!||&rQ2XQ1@f[Q1hfZQ1ifUO1fTO3fYfXfWfV!|j%!sM%WQ1vQ2WQ1@f_Q1hf^Q1ifYO1fXO3f]f\f[fZ!sV%!sM%WQ1}Q2VQ1@fcQ1hfbQ1if]O1f\O3faf`f_f^!sV%!sM%WQ22Q2UQ1@fgQ1hffQ1ifaO1f`O3fefdfcfb!sV$!sM&WQ27Q2TQ1@fkQ1hfjQ1ifeO1fdO3fifhfgff!sV%!sM%WQ2:Q2SQ1@foQ1hfnQ1ifiO1fhO3fmflfkfj!sV%!sM%WQ2@Q2RQ1@fsQ1hfrQ1ifmO1flO3fqfpfofn!sV%!sM%WQ2JQ2QQ1@fwQ1hfvQ1ifqO1fpO3fuftfsfr!sV%JQ2QfQQ1gfxfwfvfu!#H3%0_5S2YQ1>!#=+%yO2Q1z!#65$!s>/xO2Q!~r,!sE4wO2Q!}V,!sE+=Q2MfvO1Q2N!sZ0!{H,Q2Cfv!{6'ZQ2F!s4%Q2!#:7&!}J$!s=+1PQ2EQ2ZO!#F=/@f|Q1hf{Q1ifvO1fuO3fzfyfxfw!ut%!tx-{O2S2[!uZ22[!uS?z!uS>y!uSCy!uS'\Q2F!s4%!uS5y!uS/\!uS1!tZ1|!wN;2[!tr<z!trCz!tr']Q2F!s4%!tr5z!tr/]!wE0p+01AQ1hp+01@Q1ifzO1fyO3f~f}f|f{!wK4~O2S2^!u?:^!u?<}!u?C}!u?'_Q2F!s4%!u?5}!u?/_!w1<!uC$!xh>~!t[C~!t['`Q2F!s4%!t[5~!t[/`!vr2E!vr&DQ1if~O1f}O3p+01Cp+01B!w<$!tt%!v~2!sE$!u1=!sE%!u4A!sJ&!u7%aQ2F!s7+!u:4!s@,!u=&a!vp3!tC'C!tCFC!tC'b!t%&C!tC<C!tC/b!vX0I!vX&HQ1i!sQ&!tu%!v^$Gp+01!si$Ep+01D!v^+!tw'E!twFF!tw'c!t]&F!tw<F!tw/c!z+4!t%4G!t%'d!sg&G!t%<G!t%/d!ux-M!ux&L!ux&G!ux%F!ux%Kp+01Jp+01Ip+01H!yX/!t]4I!t]%!t@&I!tZ<J!tZ-!si2!sA$!s&$2!s\3K!s\=K!s\'!uJ&Q!uJ&P!uJ&K!uJ%J!uJ%Op+01Np+01!x2$L!#>#$!t8-M!t8=N!t8'g01ELS2e!#Qr$!t>&S!t>&N!t>%MO3S2f!#[pAp+01RO2S2g!#RD$!s6+h!#V^,Q2f!#W=7!uc$O2S2i!sc,!s6$jO7S2k!sf1a!sf9PO2!sc,PO2O7S2l!s`$b!s`'!#Q/2!vd$O6S2m!sN$d!sN%!sE%!sA$4S2n!sA$e!s>13S2o!s>$fp+01TQ2f!s>+pQ1g!ur$!u:$!tZ$!sr+qO2S2rO2S2sO2S2tO2S2uO2S2vO2g00NdS2w!vt,`g00Q;S2xg00QWS2yg00R3S2zg00R^S2{!sQ-O2Q1w!w_,_O2S2|g00S6S2}g00S[S2~!xm${!xy$wg00T:S30!sj,!#eZ'T\S31!|$$!s9%O2S32!w1$_Q!s?&_O2S33O<g00U6S34g00UVS35O1Q1?Q35!sn$VbS36Q1>!s3$W@S37!s3+^S38g00XBS39!s;'XmS3:g00YLS3;Q3;g00YlS3<g00ZLS3=!#Ho$[7S3>!tk2?g00[ZS3@Q!sA&!tm$AO4g00\AS3BO7g00\aQ!t;&Q3<O2S3Cg00]Cf0f2Q31g00^5S3Dg00^US3EO2Q2YQ!s6$_Of0f2O2Q3EO3dg00`;!t4$sf1O3O4S3Fi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q2|f0i237__arith!s<$3O4i247liafas!sO%4Q2xQ2yQ2z!w}$`!#i;&!s%2`O1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3M!y6&!#T/'4O1S3NO1S3OO2S3PQ2}Q!y71Q30!xb'3Q3MQ3O!xk&!sX%QO<Q34Q!xa/Q!x\&Q!xW&Q38!w8,:Q!xC$Q3<Q!x9$Q3AQ!ww+!sy%RO4Q3BO7Q3CQ3F!vj%!v^%!vU&3Pf0!vJ'!v?%!xQ$`ZS3Sg00abS3Tg00b!xs%>O2S3U!{F'g00b^!#WC$1Sp,2spp,1p!~h&2dsO6S3Vg00d3!sc%Q1sQ1sO4S3WO4S3XQ3TQ3UQ1`Q3VQ3WO4!#69$gS3YQ!#?|$T!#5wESO2S3Z!#4U+SO2p!#7p/E!xa&!vya?g00kJS3[Q3?!vsC1P!t},!|a'!w,'!w'%S3\!td%p-0!t,$!tj1g00h;S3]Q1>f!}E$^Q!~H,hYS3_!ty7g00m6S3`!u=9!uT@!we&O2S3aQ3@g00jgS3b!s<$3O2S3c!uj&g00mZS3d!ss7f3O6S3e!sK$l1S3fQ3;!vvDaQ3[Q!t,+S3gO8!vv;i254__x1pB0125i264__p!s4%6!vf&1W!}J$sf0O2f!#=@%1s!vb%h!#|4$pB1125!s+$6f0Q1|!yz+faO!we%3i27;!#3<%_de!#3x$7!ww+!t:'!s%&g00dSS3iQ35g00e3S3jg00e_S3k!sD%fHS3l!uc$GO2S3mQ!s?$Q!s:%1`O2S3n!s4'[O2S3oO3S3pO3S3qg00g1S3rO2S3s!y='O3!y?-g]S3t!sv$!yE$2O2S3uf1Q!s;&!sA-4O2S3vf3!{`'O4f4!s2,O4!{p,_!yYV!yC%2!#98'wg01G7S3xg00lSS3yQ!#4P%!sO$3NO2O3S3z!xg+{Q!yG+!tM:!{?:!zJ96O6S3|!u&@g00iaS3}!t^$cQ3zO3S3~Q3[g01G^S4!}P%AQ11Q1pO1O3S41!t}&O7!t|q7O6S42!w$B}!w--TO2S43!}o'UO2S44O3S45Q3[Q!tu+S46O7S4!t{-!t/FcQ!wr&?Q3wO3O3S48!s|$!v-+8O3S49!t2+:O8O8!}m=!}e'84__x!s4%8i294__x3!s4$9i2:4__x4!s4$:!~/%i2;4__p!sV%;!}+5!#K0$f!#f\%f3O2O3Q1Wf5!~Q$Q!s?+4O2S4;O2!#f$&4<Q1Wf7!sL&4!vZ&=!sE+>!s@&3!sf$!#7d$f4!sB%?Q!#k8+7!{L$4@O2!#3]'!s+/!#3i&8!s+$9!s+$:!#3{$!s+$;f0Q1tQ1x!#Wg+!$+l$!#:u&!te$A!#4J+HfafeO9!#9;,7!#98/1>Q3iQ35Q3j!#3f&n!#3o0!$'1%2S4BQ3oO3S4CO3Q3rO2!#3^+S4D!#;f+!#3G-uf2!#3=,!#<''!#3;E!#:,V!#8c$!{P%!x/$E!z'+F!|Q;4O6S4G!}OF!tH?4E!#:,/!sr,gO8S4H!{KC!{C%!{#%S4I!zq-WQ3hf2O2Q1Pf2f!wL$J!#:;%!yq$K!yV@6S4Lf0Q1u!#Mx&Qfep+01LO5!y#/S4M!y&31>Q!xA5!#8m,]Q1>f3O2S4N!#8g-!xF]!wc95O6S4OQ46!wfb!#4Q+wO3S4PQ3[Q45!wt4!xQ@!s[%!#4m&O8S4Q!xFN9!xL'R!#4?0Wf!#s~%f2!#3Z%S!#3Z%!#4?&!xm%Qf3!sF&T!sA+2!wH%UQ!#3U5!#3O66S4Vf0Q1t!#39$!#W,$:p!#TR%1S4W!y:-KO6!y:1X!#G6%!#6K-!#3G8!#@C$IO2S4Y!s:1HO2S4Z!#3o+4BO3S4[O3S4\O3S4]!#3^%!sw1!sl,m!#40%^!#405_!#@m+!#420v!#42-S4`!#@s76O2S4af6!sP/bf3!sD&5O2S4c!{FFg00i=S4d!za\!#4k$oO2S4eQ!#=2$f!#Fi04g!soB~!zg$e!#?YL{!|jg!u/%!$#'%2S4hQ4EO3S4i!t\$f!u4+j!#6g`e!su$h!su+k!su+!w;W!#@0%!su'!sSBi!wO2lO7O8O8S4m!#@VD!~i4:i2<4__x!s@%<i2=4__x6!s4$!t=$!s%1g00oFS4nQ1PQ4=f0O2S4o!~f&0!#@B%!zd$pO2!#?^&q!#@{%2!sF&6!#@{$!#@P$!sT%rQ1Qf6Q1U!sX%sQ1Pf7!sA%tQ!t<%!#@}$!#@c+5!sQ%uf6!#47'6f7!tD%S4v!#@g9!#@mB<!s+$=f0!#@g1!#4B%Q!#@b-2fHp!#go&LO:!#4U-O@i2>3Ap2!s5$>Q2eQ2kQ2vQ!#`\,3G!#Zk0!s=+!#`H1B!$/:,4wO2S4x!#Z:9!#`F0Q32Q3GQ4w!#ZD%!sb%y!#ZDc?!#ZD+!sy%!#Ls&!#VO;4x!#ZD2!up03GQ!#\}&4w!#[@$4{!uY9!uF%4y!#\m&!#\bc4z!uD$!#\WC4{!#\W4Q3SQ!#[M'3G!#[M+Q!#[H-!#iR02gQ2h!#[#0A!#[#gA!~s$A!u>C1P!tW$_!#Zp34|!#Zp>Q!#Za+!#B0RgQ3e!#Ea1!#4QE6S4}!#Xc,P!#Xc-!#XY6S4~f0Q21!w6+f]!#X\&!s+$!#XM;!#={1g01HAS50!s1&j!sK$_O2S51Q3mO3Q3p!#>2452!#>08!x/%f2!#>@+!#WW,S53!#KQ$!sB$4N!sB1!#WvcwQ3x!#W|,TO1O2S5!#EB&S56!#UXZ|!#T4PAQ55O3O3S57!#U2/!#>ND!#UNZA!#UN&58!#GQ259!#;hV!zO%!s+$!#Tx=f3O3Q4<Q!#T1,4;O2Q!#Sj\S5:!#Sm%~!#Sm:TO2S5;!{[,Df]!#Sm34MQ!#G[L!#Fb'!{i$Q51Q4ZO3Q4[O3!{^'4_O3S5<!#Fc<4b!{?-!{k'3Q4cO4S5=!{?E!#Ax9!#EGB!yw&!#EGL!{jE!#DTD!#D#a5!#D#1!#CR'5>!zh\<!#CB:Q!#Bh+f6O3Q4sQ!#B<04pO2f6O2Q!#AubS5?!#Ax;!zm/2fD!#Ax>?3Ap!s5%?Q2eQ2lQ2u!#Ax/H!#Ax8H!#Ax1NO2S5@!#AkLHQ1N!#zv&!sb$A!#Akn!sy%B!#=@B5@!#Ak@H!#Ak'1N!#Ak$5C!#Ak9!uF$5A!#Akk5B!#AkH5C!#AkBH!#Ak9!$'W02iQ2j!#Ak+f|Q!#@<&Q4}Q!#>8$6!s[+fY!#>8I!#=M:!#4f/4Q3vO4S5D!#ax1!#=8pEO2S5!#a\'5F!#=3~!#=30E!#;q$G!#=3:!#;ydQ!#:e&23!$<=+!~q$3Z!w{,@fY!#:XQ!#9y:!x,24aO4!x&3!#9{}G!#9{R!xZ,!#8Be5?f0!w'2!#6v&!w3/2f@!#6v>@3Ap!}g%@Q2eQ2mQ2t!#6v/J!#6v8J!#Qp4DO1S5HO2S5I!#6~LJQ5H!#6~%!sb%J!#6~n!sy%K!#4kCI!#6~@J!#6~'5H!#6~%L!#6~9!uF$5J!#6~lK!#6~IL!#6~BJ!$-:/IS!#7$+!$:w6P!#7&,x!$;K$!sT?O6e!#7L2!$qA+fQ!#7L2;e!#Q8ye!#5kJ!y5$2=O2S5MO3S5N!#Kx;!wd@N!#K=1!#RMF!#RJ'f1!#_4'!tX%O!#kN1!s=$!#Jt0!#Rd'f0Q2;!w%=1!$_p/g01JeO2S5P!st$e!#;n8!#vP<3!#IX4NO4!#v]~!#v]42<O2S5Q!#Ge'OO!$$hZ4FQ3|!sd-4H!#73U!#P3:WQ4Kf3O2!s0&5!#vG$3!#vP%Q1sf3O2S5R!#H<K!#|t,u!|d/!#v_+!#va'8!xq4s!}}$!x`<!xc>!#Ww'5D!#A;L!#@9^5QQ5MO3!#V8\4Q!#UHu1Wf4!#U;'!}\%!#v++Wf6Q1PQ4T!}n-4UQ4!sM$T!s]'f4O2S5UQ!$&`b!~M-!#>+-!xm'K!#B01!tL$!xm$!#vv/N!$Nx$S5V!~i/!uj0!#U~'4\!#us8ZQ!#ue5O3S5W!#^[BvO4S5Xf1Q4N!#Bv[!#80F!#H9$DO2S5Y!#u&$5Z!#pY/!#7~F5Y!zEL!tbGwQ4hO3S5[!t&$Z!tW+!t$^5Y!uK$w!sr3!#WFWN!sr2!sS@[!vl0!#Wp$!}3U!z50!#sp%Tf0!|X%5Of3!|d$!|Y$f5f3O2!sK&5!%9f&Q4r!sK%!|gMf0!#GR/!#<0'2!#GM,7!|X0!tB&!$T8%!tj%V!$uP,O2eO>i2A3Ap!$-c$AQ2eQ2nQ2s!#Gq/L!#Gq8L!#Gq45O1S5\O2S5]!#GqLLQ5\!#Gq&!sb$^!#Gqo!sy$_!#E^C]!#Gq@L!#Gq+\!#Gq%`!#Gq9!uF$5^!#Gql_!#GqI`!#GqBL!#Gq/KnQ1=Q2NQ1=!$^F/U!$^F%P!$^F$OO3S5a!$y+-!$ON6f0O2S5b!%1b%!s3$cO7i2B1a!|A$Bg01LL!$eR+PO1!tF+!tC%!t/=5bQ5cO7!sn%ftQ2Nf:O6!sb,T!sb>2O!ta%Q2NO2S5dO7!#Zc+U!s^A5dp!#Jo'f0Q!$Ov&!#JH+P!sf,fM!#Zo9!#3&%!xo4!#Ex&!#E_d4G!yUA4PQ3@!#@%74:!$;tN!$;q-f!~X%Qf0f1O2S5e!#Iw2!$%;,!$i~$!#J'7!$<%%f0Q2LQ2O!vm04!vm5Q4IQ!$<T1Rffp+01M!$<T0!sU'RQ!$7+:QO2O1S5f!sj-L!$7+0!#Zr8!#>h34`!#ZK~!$;R'!#ZK54m!#Z#Z!uK34nQ!$/G$5e!$/6$!s2$UQ1Qf5!$;P$5g!#J,$6f4!#:j'4?!#JC%!sN$f6O2S5h!#:sR!s+$<!#:y%!wU&!xx13!wb$!xS%!#JF/O@i2C2Zi!s4$C!#3]+!~z%d!#4~+T!#4~%O!#4~$NO3S5i!$iM'PO4ei2D3Ap!t+%DQ2eQ2oQ2r!#;J/K!#;J8K!#;J4oO1S5jO2S5k!#;JLKQ5j!#;J&!sb$l!#;Jo!sy$m!#97Ck!#;J@K!#;J+j!#;J%n!#;J9!uF$5l!#;Jlm!#;JIn!#;JBK!#l=8!%6W,!#:}2!$sJ0P!$sJ$!w%$T!$&a$Lhf0O1g01MH!#3b$1Q1sO4i2E1i!}$$Ep!#]'+p!#9?5I!tM,!#9?;!#OG3!#9N$!#LP33q!#LP3!#hR>!#LW/6!#hX$!$Bx,!$+G+!#5D$c!sC0!s2-!#|=-!s+/v!sW03!sc;!#ne`!$QC-FO2S5o!y>&S5p!#Lph5oO3Q3x!$B`35!#QJ$q!$-E+3!$y[$3S5r!tS+s!#p:Z!$Ni88O6!u,HcQ5rO3S5t!#WBQ!t\Q9O6!$PD0!$\\&!#m>`!#?[%B!#X-:!s%%PQ1sf5!$te$1>!$Nh$6O2Q4r!$\Z$8!#:>%2Q5hO2!#XO,:Q1PQ5g!#XO-u!#X8<!#:`C!s+$=!#@]$!s+$!#XJ&B!%#|%RO1Q2GQ2E!#?q-!#3Z&R!#3Z$S5u!~g-4f8fMfeO<!~m0!#sv@1!~s7!$Ow%JO2S5vQ4]!~~+!sM15v!#Xl8!#3DK8!$O$%8O2!$i-0!#3K1!sL%7O2f8!sJ-8!#3RC4a!sW;!$10%!#Bc{!|P&!#v0M!#3}C!~r-!$LB$!|<ai2F4__x!#M:$Fi2G4__x!sT%GQ!y>;!#C~'1Qf0!|/$!#D,+1sf8!|e/3!%f?$Qf7f8O2S5w!$LM$5h!s:$!$LD%Q1Pf8!}6%!$1$&5!#J%-6O2O2f7!#E7%w!$LN$!}#>!},OF!s+$Gf0!}#8!$1P'!|p/2f4f8p!#Y4+=!|x/O@Q1eQ!#DW/3ei2H3Ap!#JF$HQ2eQ2pQ2qg01NcQ1AQ1HQ1JQ1KQ!%nZ2Q!#><$Sp!#FJ&JO<!%hv$OiS5x!sb/!sN%!s^&!tf%8!sQ%Q5S5y!#@?%S!#Lo&L!%i}&R@S5z!s8%1!s8%SXS5{!sV-p!sV0TbS5|!tw,+01SO3!sA%UjS5}!t4+g01VoS5~!%7p$!s?&!%S,/3Q19g00MnS6!%8m$;!s{%f0O1Q3fQ1:O1S61O3O1S62Q!sK++01Uf1O1Q!sB%!x_%i2I1x!x:$IO2!s$/!tL$!vI4T!vI/M!vI$Q!vD+T!vD'M!%\]$!v?%M!v?$Q!v:+T!se,!sL%!v51T!uo/!sx$Q!v'1T!v'4Q!u\2V!u\4!uW5!%5l%VQ5ap+01QO3f0!uf6V!uf/O!uf2W!uf'P!uf/P!uf2W!se'P!uf8W!uR/W!uf6W!ufDY!ufH!u/-X!u/'Q!u//Q!u/2X!u/'Q!u/8X!ts/X!u/6X!u/DZ!u/D!wm&Z!#Pj%Y!#Pj%T!#Pj$S!%?J$U!x'%!uT'Z!uT'S!uT/T!uT2[!uT'T!uT8[!u@/[!uT6[!uTD]!uTF!tl'U!tl2\!tl'U!tl8\!tX/\!tl6\!tlD^!tlB!w@&^!w@&]!w@&X!w@%W!w@%Y!w@%!u9$W!u92_!u9'X!u98_!t}/_!u96_!u9Da!u9D!t]-`!t]'Y!t]8`!tI/`!t]6`!t]Db!t]@!vn&b!vn&a!vn&\!vn%[!vn%]!vn%!u&'b!u&'[!u&8c!tn/c!u&6c!u&De!u&B!tB4d!t-/d!tB6d!tBDf!tB>!vD&f!vD&e!vD&`!vD%_!vD%a!vD%!tg1f!tS/g!tg6g!tgDi!tg@!sn'h!t&6h!t&Dj!t&<!ui&j!ui&i!ui&d!ui%c!ui%e!ui%!t;$j!tO6k!tODm!tO>!sl'l!slDn!sl:!u;&n!u;&m!u;&h!u;%g!u;%i!u;-n!t9C21!t9:g01X8!sG$p+020!ut$!v5%+01lp+01I!#i6;!y@$B!th%!#i9QlO2!uC%!sj,g!#i911!$b8%!sU$!#z=$wf0!$&=%l!st0k!$&=%63O2O2g01YR!v4$f1!#\p;!#PN%s!$&E6C!$&E664!#PZ=5!#PA0!s22!sO/3!%-g:O!$72x!#Zx$6O2S6!%6z$!$trIhQ3@!#Z%%65Q5qO3S66O!$&xg66!tW$!%&54!srV43Q3[Q6!sr4!$&j:|!s@<`!tK[!vpP!ul+O7Q42!$'J\!#\OBW!%2#$!|D+4!#RA&Q5UQ4SO!$:~%4O2S67Q4nf!$&O$!s]$4!$;P$wf3Q4=O2O2f8O2!$5\]!t#'!$w?+!t-+1{!te$!sH,^!sH320!sH2a!sH45!sH1!#5`&!sH-9!sj2c!sH4>!#:4&1P!#Sj,!tv,!%z[/!#^>/20O!%a-'!s$/!ss%g00NGS68!%Q5&KO2!s|,!s=+2FR!s['!#5+,nO2O1S69p+01op,1Sf3!$/V$ip+01j!$900O3i2J2Hx!y%$J!s+$Ig01Zig01\3!#6q$1p+01k!t20j!u1$3!$9G6!$?J:!#4v$D!#^b2!#5&,!$8uF!#iRhc!#iR'5[!#3U3!sf@cQ3[!s[,!$5]c5RQ2!#\\&1!#y^$UO3!};$Q5U!%64G:!#[D'n!#[D&!#eA2n!z%%fPfT!#;s29!#;s,g01]GS6:Q18f0O2S6;!z0$Q6;Q!#;h$f7!#;`&!u;0!#;%35X!$Dra!#6<D!$:YI3w!#:-+43Q5YO3S6<!#:-i<!tW$!yh'44O3S6=!#:<f!y|%43!sr4`!sr[!vMP!u;+!$>$g1WQ4JQ1wf1!#9D0!$/Y$!#dq'2!$={$WQ67Q1wf4Q4TO!$>%QQ!#5J%Q!{%%3O2p,1S!#5R/!$>&0!{a%,1S!sX&1O2S6>!{[&>!&Qp&5~!#6c$eO2!#5|-O;i2K3_H!uv%Ki2L3_H!%OR$Lf1f0O2n20110!s#$12!s/&i2M1H!sK$Mi2N2MS!s2$N!sW=!sR'O3_H!%Pf$O!sSEP3_H!t{%P!sSEQ3_H!%\]$Q!sSER3_H!s3%R!sSES2_!ub%S!sR'1!sR6212MfjO4!s$/!%u+%!%p=&!%p036ei2T3Hol!t,$Ti2U3Hao!s3$U!tf+0!tf;V4Eout!s4$V!sTEW3Ein!s3$W!sSEX2Lh!s2$X!v=EY2Lp!s2$Y!sREZ2Lw!s2$Z!sR?2!sR$[3HIN!sS$[i2\4HOUT!s4$\!u5E]5Hstrm!s5$]!tdE^3HPB!s3$^!sSE_3HHD!s3$_!sSE`3HPV!s3$`!sSEa2HW!s2$a!sREb2H!}&%b!sREc3Hs!wh%c!w<Ed2HC!sR$di2e2HM!s2$e!w9Ef2Z!zw%f!sRC!s+$C!sxEg2Zs!s2$g!sREh2C!zn%h!sREi2C!v+%i!vYEj2C!zn%j!vXEk3Hb!#4/$ki2l3Hb!sl%li2m2H!yu%mi2n2HR!s2$ni2o1X!s1$oi2p2b!uc%pi2q1b!s1$qi2r2s!~?%ri2s2hd!s2$si2t2pv!s2$ti2u1!tq%ui2v1!{Z%vi2w2m!t[%wo").
Qed.

Lemma RZ_st_PB : forall m1 m w pv hd st (b : Z) bs X,
  RZ m1 m w pv hd st -> BRm m X ->
  PB <= b -> b + Z.of_nat (length bs) <= PB + PBL ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof using HKF HL HRL.
  ltac2:(KReplay.run1z (kr_t_DeflKit6p ()) [] "#&h6p%1p%2p%3p%4p%5p%6p'2g010=S10g010`S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g011>Q10Q11Q15!sE%:O1S1;pB1000S1<Q1<g011`S1=Q!s%$g012og0!sD$>g00VBS1?Q1:O1g014Hg015iS1@f8f7f6f5f4f3O6g017<g018>S1Ag005[S1B!u#/7CS1C!s4$!s++!s%2!uV+CQ!uQ'DO1S1EO1S1FO1!s$,S1G!s5/!s9%HQ!t?-!sw-CQ1GO1S1I!sW3J!sW7CQ!sO5Kg019FS1Lp,3memp,1Sp,1pg00:HS1Mg00A:S1Np,2dsO1!s|$!wZ$OO2S1Pf8f1O;g004bS1Qg00?lS1Rp,1pO1f4O2Q!s;$8FS1Sf5g00DhS1Tg00EHS1UQ1:f4O2O1O2Q1SQ!s^'Q1PO2S1VO2f3Q1@f<f;f:f9f8f7O6g004GS1Wg01:YS1XQ1Af<g009?S1Y!sf'B!w&$g00P\S1Zg00P=S1[!s8$KAS1\Q1>f;O2g01;]S1]!s5&O7Q1WQ!sy,<@S1^!sy-2!x$+_Q1Z!s%$[!s6%`Q!sz%:O2Q!su%:!su5=GS1a!su'_Q!s[+9!s[+9!s[&g01=0S1b!s`'BZS1c!s`%p,2zpp,1Sf8O6!sQ%><S1d!sQ$!sC$f8O4!s?%?FS1e!s<,3!s<%@YS1ff=f<f8O3g01B0S1g!w$'O4O2!s$,Q1@f>g01CDS1hf=g01DGS1if8O1f7O3!w_'O6f0!u^&>Q!wK3!vE'!uc&=O2S1j!uf&!s3$k!vF/?Q!w8,!vA%jQ!sH4!vc7<!vc+<!w@+b!sV&!vY4;!vY$Q!vT%?!v>%;!vT$Q1e!s7,3!s7$ff@f?!s4%gf>!vW$;!vE3!tk'@!u54!tk$>!tk+>!y,1@!uC4!ue-b!sH&!u54<!u5/@!t|%<!u5+!s7+!u5'Af@!s4%gf?!u7%!u5/Q1@fBQ1hfAQ1if<O1f;O3!ui$>f=!xH-B!uQ9@O2S1l!uT&!s3$m!uW/C!uW4lQ!sH+b!sH&!uW4?!uW/C!uF%?!uW+!s7+!uW'DfC!s4%gfB!ud$?!uW1!t['D!yQ9A!wd+A!yQ1D!ti6@!ti/D!tX%@!ti+!s7+!ti'EfD!s4%gfC!tk%!ti,Q1@fFQ1hfEQ1if@O1f?O3!uC$BfA!w@-F!u,9C!u,+C!u,1G!u,6C!u,/G!tt%C!u,+!s7+!u,'HfG!s4%gfF!u:$C!u,/!t7'H!t76D!t7/H!s~%D!t7+!s7+!t7'IfH!s4%gfG!t9%!t7'Q1@fJQ1hfIQ1ifDO1fCO3!tg$FfE!v<%!tS$J!tS6F!tS/K!tB%G!tS+!s7+!tS'LfK!s4%gfJ!t`$G!tS,!sl'L!s[%H!sl+!s7+!sl'MfL!s4%gfK!sn%!sl%Q1@fNQ1hfMQ1ifHO1fGO3!tB$JfI!u?%!t0$N!sw%J!t0+O!s7%K!t0+PfO!s4%gfN!t=$K!t0'!sV$P!sV%L!sV+QfP!s4%gfO!sX%O4!t^%RQ1hfQQ1ifLO1fKO3!t&$NfM!t^%efR!sr%N!sr+TfSfO!sr%R!t#$O!sr%!sC$UfTfP!sC%S!sE%O4Q1@fVQ1hfUQ1ifPO1fOO3!sm$RfQ!t5%ffWfVfR!s_%V!sl$SO4g002j!t#$WQ1Qp,1Kp,2spO2!s4$2spg005>S1n!{t$B!#BG3!#=9%o!#@n&pO1O2S1qO2O2S1r!t$+g007hS1sp,1S!t'$Q1Sp,1S!#An0!#Aq-2!#CU0!t7&tO1S1u!#B40!s$&2S1vQ!tH'w!tH%g008cS1xQ1s!#;r'O2S1y!tP%!#<-,MQ1_g00:eS1z!#B\%O2S1{O2S1|!s}$S1}O2S1~!uJ+!s{$^!s{+20!s{'!#7a'{O2S21!sd%22O2S23!sd1a!sd,4!sd'a!ta2>NS25!ta+O2S26!sx&7O2S28!sx1R!sx,9!s:$V!sS&:O2S2;!sS1c!sS,<!tM'!s:&!w_4oO1S2=!w4'S2>O2S2?!t'&@O2S2A!t'/g00CaS2B!{A$!t1%C!t1&!s;+!t>$TQ1UQ1>g00EhS2Dg00GDS2E!ug'1O2O1S2Fg00H]S2GQ!sA-S2HO2S2IO2!tU&JO2S2K!tR/J;S2L!tR-MQ1x!tR$!s;'!#8-$g00LTS2N!t+1OO2S2P!t++QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2Y!}a&rQ2YQ1@f[Q1hfZQ1ifUO1fTO3fYfXfWfV!}O%!sM%WQ1wQ2XQ1@f_Q1hf^Q1ifYO1fXO3f]f\f[fZ!sV%!sM%WQ1~Q2WQ1@fcQ1hfbQ1if]O1f\O3faf`f_f^!sV%!sM%WQ23Q2VQ1@fgQ1hffQ1ifaO1f`O3fefdfcfb!sV$!sM&WQ28Q2UQ1@fkQ1hfjQ1ifeO1fdO3fifhfgff!sV%!sM%WQ2;Q2TQ1@foQ1hfnQ1ifiO1fhO3fmflfkfj!sV%!sM%WQ2AQ2SQ1@fsQ1hfrQ1ifmO1flO3fqfpfofn!sV%!sM%WQ2KQ2RQ1@fwQ1hfvQ1ifqO1fpO3fuftfsfr!sV%KQ2RfQQ1gfxfwfvfu!#Hp%0_5S2ZQ1>!#=i%yO2Q1{!#6r$!s>/xO2Q!~b,!sE4wO2Q!}F,!sE+=Q2NfvO1Q2O!sZ0!{H,Q2Dfv!{6'[Q2G!s4%Q2I!#8F%!}J$!s=+1QQ2FQ2[O!#Fz/@f|Q1hf{Q1ifvO1fuO3fzfyfxfw!ut%!tx-{O2S2\!uZ22\!uS?z!uS>y!uSCy!uS']Q2G!s4%!uS5y!uS/]!uS1!tZ1|!wN;2\!tr<z!trCz!tr'^Q2G!s4%!tr5z!tr/^!wE0p+01AQ1hp+01@Q1ifzO1fyO3f~f}f|f{!wK4~O2S2_!u?:_!u?<}!u?C}!u?'`Q2G!s4%!u?5}!u?/`!w1<!uC$!xh>~!t[C~!t['aQ2G!s4%!t[5~!t[/a!vr2E!vr&DQ1if~O1f}O3p+01Cp+01B!w<$!tt%!v~2!sE$!u1=!sE%!u4A!sJ&!u7%bQ2G!s7+!u:4!s@,!u=&b!vp3!tC'C!tCFC!tC'c!t%&C!tC<C!tC/c!vX0I!vX&HQ1i!sQ&!tu%!v^$!sd$Fp+01Ep+01D!v^+!tw'E!twFF!tw'd!t]&F!tw<F!tw/d!z+4!t%4G!t%'e!sg&G!t%<G!t%/e!ux-M!ux&L!ux&G!ux%F!ux%Kp+01Jp+01Ip+01H!yX/!t]4I!t]%!t@&I!tZ<J!tZ-!si2!sA$!s&$2!s\3K!s\=K!s\'!uJ&Q!uJ&P!uJ&K!uJ%J!uJ%Op+01!x,$Mp+01L!#>#$!t8-M!t8=N!t8'g01ELS2f!#RW$!t>&S!t>&N!t>%MO3S2g!#\UAp+01RO2S2h!#S%$!s6+i!#WC,Q2g!#Wz7!uc$O2S2j!sc,!s6$kO7S2l!sf1a!sf9PO2!sc,PO2O7S2m!s`$b!s`'!#Ql2!vd$O6S2n!sN$d!sN%!sE%!sA$4S2o!sA$e!s>13S2p!s>$fp+01TQ2g!s>+qQ1!s3$R!u:$!tZ$!sr+rO2S2sO2S2tO2S2uO2S2vO2S2wO2g00NdS2x!uJ$Z!s%'`O1S2yO1S2zO1S2{g00Q;S2|g00QWS2}g00R3S2~g00R^S30Q1`Q2{O2Q1x!#Nj&tO1S31O2S32g00S6S33g00S[S34Q1>Q30!y2$xg00T:S35!tN$_g00T\S36!|/$_O2Q2{Q31Q!s7%!st%7O<g00U6S38g00UVS39O1Q1?Q39O1g00VbS3:Q1>!s3$W@S3;!s3+^S3<g00XBS3=!s;'XmS3>g00YLS3?Q3?g00YlS3@g00ZLS3A!#Hn$[7S3B!tc'S3Cg00[ZS3DQ!s<%!th%EO4g00\AS3FO7g00\aQ!t6&Q3@O2S3Gg00]Cf0f2Q36g00^5S3Hg00^US3IO2Q2ZQ!s6$_Of0f2O2Q3IO3dg00`;!tJ$sf1O3O4S3Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q32f0i237__arith!s<$3O4i247liafas!sO%4Q2|Q2}Q2~Q30Q2{!y$-ZQ2{O1S3KO1S3LO1S3MO1S3N!xb%31!#TN&4O1S3OO1S3PO2S3QQ33Q!x`1Q35!xE'7Q3NQ3P!xN'!sX$RO<Q38Q!xD/Q!x?&Q!x:&Q3<!vx,>Q!w~$Q3@Q!wt$Q3EQ!w_,!sy$SO4Q3FO7Q3GQ3J!vR%!vF%!v='Qf0!v2'!v#%S3T!x<$`ZS3Ug00abS3Vg00b>!wP$>O2S3WQ1`g00b^!#W`$1Sp,2spp,1p!~H&2dsO6S3Xg00d3!s^%Q1sQ1sO4S3YO4Q3VQ3W!v'$XQ3YO4S3Z!#5q$gS3[Q!#?\$T!#5WESO2S3\!#45+SO2p!#7P/E!xG&!vwa!{h%!tS%O2S3]g00kJS3^Q3]!w%C1Q!u5,!sh'!w;'!w9'_!tt%p-0!t=$!tz1g00h;S3`Q1>f!tL$aQ!~9,hYS3b!u17g00m6S3c!uM9!udFsO2S3dQ3Dg00jgS3e!s<$3O2S3f!uj&g00mZS3g!ss7f3O6S3h!sK$l1S3iQ3?!w-DdQ3^Q!t,+S3jO8!vv;i254__x1pB0125i264__p!s4%6!vf&1WQ1xQ1sf0O2f!#=0%1s!vb%k!#|+$pB1125!s+$6f0Q1}!z2+faO!we%3i27;!#32%_de!#3n$7!ww0!s%$g00dSS3lQ39g00e3S3mg00e_S3n!sD%fHS3o!sR$`O2S3pQ!s?$Q!s:&!#vg%2S3q!s9'[O2S3rO3S3sO3S3tg00g1S3uO2!y9'O3S3v!y>-g]S3w!s{$!yD$2O2S3xf1Q!s;&!{Z%f3Q!sK/!x@$yf3!sE'O4O4O4!|#,b!yXV!yB%2!|>+zg01G7S3{g00lSS3|!sL$C!sO'uO2S3}O3S3~!xi'40Q!yI+!tP:!{A:!zL95O6S4!z=Ag00iaS42!tj$fQ3~O3S43Q3^g01G^S4!#7r$CQ11Q1p!wB$45!t}&O7Q!{GH!t',!ux%]Q3zO3O3S46Q3^Q!t1,8O3S47!v'+8O8!{p=!{h'84__x!s4%8i294__x3!s4$9!{|1!s%$2ZQ1>f!#cu%f2O2O3Q1Wf!#d=%!s?+3O2S49O2!#f`&4:!sG&2!sG$!#4~$f3!#HE$!#h|'7!xd$4;O2!|t+!|z18!s+$9!}-,y!#TY+!#8'+UO2S4<!}H,HfaO6!#67,!};4!{r,!{H'!s+%xf2!{D,f!#8K'!{LF!#6=V!#4s$!{@%4O2S4=!x6+>!z];4O6S4?!y]/!},V4=!#6=/!sr,jO8S4@!yXC!yP%!yB%S4A!yE-WQ3kf!xQ$Qf!#6H-!y$$B!xR@6S4Cf0Q2:!#jB'p+01QfUp+01LO5!x=/S4D!#6U4!xF?!#4~%2!#4x%!w3$EO4S4F!#5J+yf4!#50-!x`[!w}96O6S4G!~RH!x~%tO2!~Z'!s7%DO2S4H!#<b&OO2S4I!~p%J!~p$!#3h&S4K!y4c!#4&'zO3S4L!t,$J!yB4!si@!s[%!#4F&O8S4M!ylN9i2:4__x4!s4$:!z$'N!x]3!#46,2Q1Mf3!v7&!s'$P!#49%!#4W&!zV%Sf3Q1Mf4!sP$O2S4Q!sH+2!#4s$RQ!#4>I:!zv'Sf0Q29Q!$7},!$6z'!#U2$:p!#RW%1S4T!{=-KO7!{=1U!#E[%!u[0!{C+lQ39Q3m!#>M/2{O2S4V!s:1yO2S4WQ3rO3S4XO3Q3uO2S4Y!si3!s^3zO2S4Z!s:'pQ3qO3S4[O3S4\O3S4]Q!#?:0O3!|}9!#>s,6O2S4^!|i/S4_!#6d-S4`!#?^A7O2S4af5!#?^Og00i=S4!{eW3!#7=,oO2S4c!{b+!|EE4c!}m15O2Q!}_'!#F314e!}_E!#@lE!#3YK!#~M%2S4fQ4=O3S4g!}\$d!t_+h!t;ac!su$!uV,i!su+!wNX6!su0!sSBg!vz2jO7O8O8S4k!#AHD!#4$-!#3x$i2;4__x!s@%;i2<4__x6!s4$<i2=4__x7!s4$=Q!}a7g00oFS4l!#3_%0!#AZ%6O2O2!$CN%Q1Sf4Q1Mf5!#4b%mO2S4nf0O2S4!z4$p!#BY%!#Aw$_f7!#BY$!s`%f5O2S4qQ1Sf6Q1Mf7!#4~%O2S4rQ1Qf7!sH%sQ!tT+4!#Bg-5!tY$6!tY+6!|t%t!#;a$u!#5V3!#5bH;!s+$<!s+$=f0!#C1-!#5r4!#5`%Q!#C?-2fHp!#g:&LO;!#5s-O@i2>3Ap2!s5$>Q2fQ2lQ2wQ2xQ2yQ2{!#Z70y!#_S+B!$/0,4v!#\x$4w!#Yl9yQ4v!#Yc%4v!#_D+7!#YicB!sy+3DQ3E!{<+!#Uc94w!#Yf2Q3TO4Q3U!#Xa&y!#Xa&Q3ZO2Q!#X\-!#fF02hQ2i!#X;0A!#X;gC!}&$C!uAC1Q!tW$_!#Wt34x!#Wt>Q!#We+!#BbRjQ3h!#FU1!~`F6S4y!#Ug,Q!#Ug-!#U]6S4zf0Q22!w6+f]!#U`&!zq%!#Ez5!#<o0g01HAS4{!s1&j!sK$_O2S4|Q3pO3Q3s!#=S%!#Tv,4}!#<c>!#<0+yO4S4~!#L?[!xh@zQ3{!#9M&EO2S50!#6w&51!#T=Y4!#RpQCQ50O3O3S52!#F~/!#ShZC!#Sh&53!#F:/S54!#98U!#SJ7f2O3Q!#Rw,49O2!#ECJ6S55f0Q20!#R^6TO2S56!zF,Df]!#R^14DQ!#E3F!#DQ=!zd$Q4|Q4ZO3Q4[O3!zY4O3S57!z[>4^f4Q4aO4!zS3!zy3`Q1>f5O2S58O4S59!zmE!#?GV!yO&!#Cd'!#BnF!{EE!#A{D!#ANa!z^&!#AN'!#@y'5:!#@yV!#@q$!#@i$!#@a=Q!#?v+f7O3Q4rQ!#?C4_!#?>,!#?'hS5;!#?-J!{g/2fD!#?->?3Ap!s5%?Q2fQ2mQ2vQ2xQ2z!#?-3z!#?-+O!#>y$5<!#>y9z!sI$!#w?$O!#>ym4I!#>qH5<!#>qBz!#>q<!#}Q02jQ2k!#>q+f|Q!#=B&Q4yQ!#;>$7!s[+fY!#;>C!#:S:!#Z7'4~!#:>y2=O2S5!#_@'5>!#:>~!#:>0=!#5i$?!#:>:!#9PXQ!#8W$4!$5j+Q3\!wR,@fY!#8JR!#7[9!#TV$!wn07Q4aO4!wp$!#7<{?!#7<U!xC,!#5[k5;f0!w%-!#4#=!wD/2f@!#4#>@3Ap!}R%@Q2fQ2nQ2uQ2xQ2{Q3K!$#@23K!#~x/DO1S5@O2S5A!#~pBKQ5@!#48%!sX%B!#~pn!sy%!#ImC5A!#4=3!uW/3KQ!$%Q&5@!$#l$5D!uO9!uF%5B!$%A&!$%6c5C!uD$!$%'C5D!u93!#6M%Z!#6P%3K!#6P&O2g01IS!#6O+!$4@6P!#6Q,x!$4l$!sT?O6e!#6s2!$i8+fQ!#6s2<e!#Meyh!#5PJ!y5$2>O2S5EO3S5F!#HhW!s]&!#gc+!#NzF!#Nw'f1!#Yl'!tX%G!#g-1!s=$!#HE0!#O9'f0Q2<!w%=1!$Y9/g01JeO2S5H!st$!wD,!#OX0!#sq;3!#;;T!#sl[!#;G'Q41!#m5E!#;I9>Q4G!sd-4@!#:^Vi2A4__p!sF%A!vM31WQ4Bf3O2!s0&5!#sS$3!#s\%Q1sf3O2S5I!#E+K6!s+$A!#sb$!|O-!#sn1!#sp'8!xa4s!}m$!xP<!xVA!#@p'!s614Q58!#<8%!s?&y!#iX-S5JO!#t1q7O6S5K!~%G5=Q5EO3!}s<!t\g8O6S5LQ!#t[/4M!#=Ra6!yj:!yp&f5!#Kt'!~b$!~v'Wf!xV$4Q!#30,4RQ4nO2S5M!sZ&3f4O2S5N!#T_6!#LAH!zG-9!#3m-!#?B=!zT'KO:!#474!zT$!#si/N!$Ip$S5O!#4@-!zh4!#U8&4\!#To%!#UI1ZQ!#s;'!#U30P!{I24F!#D7%S5Q!#D:v!#pa%H!#Gz%4c!#pY&5R!#l]/!#9FGH!{0M!#;4EzQ4fO3S5SQ3^Q5R!tW+!t$_H!uK$z!#Kq'T!#U~`F!su0!sSBS!vo0!#VP$!}B[!z/3!#U|$4Qf0!|j%5G!$2#%!|k$f5f3O2!#VI+3!}S$!#p5&4q!sR%!}$Sf0!#I%>!#=x'2!#H|,!#8G0!t^%5H!#8J%!s3$O!$pa,O2eO>i2B3Ap!$,r$BQ2fQ2oQ2t!#IH&M!#IH3M!#IH/5O1S5UO2S5V!#IHBMQ5U!#IH&!sX$W!#IHo!sy$X!#G5CV!#IH@M!#IH+U!#IH%Y!#IH9!uF$5W!#IHlX!#IHIY!#IHBM!#IH/KnQ1=Q2OQ1=!$Y>/U!$Y>%P!#>}$OO3S5Z!$s|-!%6n70O2S5[!%,?%!s3$\O7i2C1a!|G$Cg01LL!$`J+PO1!tF+!tC%!t/=5[Q5\O!#z3$CftQ2Of:O6!sb,T!sb>2P!ta%Q2OO2S5]O7!#[a+U!s^A5]p!#LF'f0Q!$J~&!#Kw+Q!sf,fM!#[m@!xo4!#GO&!#GHd4?!#6yALQ3D!#@{74!#5\N!#ld-Wf!#al$Sf0f1O2S5^!#KN2!#|},!$dv$!#KZ7!$:|%f0Q2MQ2P!vm04!vm5Q4AQ!$;O6RfVp+01M!$;O0!sZ'NQ!$43IQO2O1S5_!sy-L!$430!#\W;!#>|4`!#\5`4e!xCE!#\8,!xC/k!#[i`!uT64lQ4oQ1QQ5^f!%2f%QQ5NQ1Sf5Q1Mf6!$'#'Q1Qf6f4!#;90!xz-!sd$S5`!#Li%!sh$f6O2S5a!#;QX!s+$<!#;W8!x8&!yo13!xE$!yE%9!xJ/O@i2D2Zi!s4$D!#4T+!#3q$d!#5u+T!#5u%O!z;%NO3S5b!$e<'PO4ei2E3Ap!#<a$EQ2fQ2pQ2s!#<$&L!#<$3L!#<$/oO1S5cO2S5d!#<$BLQ5c!#<$&!sX$e!#<$o!sy$f!#9mCd!#<$@L!#<$+c!#<$%g!#<$9!uF$5e!#<$lf!#<$Ig!#<$BL!#<$+!#mq-!%2,,!#;[2!$nx0P!$nx$!uh$V!$%I$Lhf0O1g01MH!#4+$1Q1sO4i2F1i!}A$Fp!#_8+p!#9u5J!tM,!#9uB!s%+!#L}2WQ3t!#L}3!#{,=!#U?05Q58O4!#U2-!#Ub+!#5]$E!#UO0h!$@80f!t115J!sq0!sQ0!#pB`!$P\-FO2S5i!#KO'j!#MHh5iO3Q3{!$?<35!#Qk$k!$Zm+3O!xz$3S5l!tS+m!#W#Y!#XBH3fQ5lO3S5n!#XE:!$Xj$!#WFa!#W=5QQ1sf4!$nZ$1>Q1Sf2f5O2Q5!%Cv$!#WB$!$+^$q!#W[,QQ5`!#W2]f0Q2C!$yD%RO1Q2H!$yB5R!}H%S5o!|U-4f8f!#8f1!#siD1!|h7!$JT$3KO2S5pQ4]!|s+!sM15p!#W68!}9L6!$,$%9O2O4!$Ji-!}@2!sL%8O2f9!sJ-9!}D>!}x&a!sW;f3!#`u%!#@qy!zl&!#@q5!#v$:!~%D!|v-!$Fz$!#vLfi2G4__x!sL%Gi2H4__x!sT%HQ!yG>!#B4'1Sf0Q4t!#Un$!#AN%sf9!|D/3!%a#$Sf8!xW$3!|1$aQ1Sf7Q1Mf8!#B_/8!$,z$!#B_&5!#B_-!$H5$7!#B\'7!y%$5!#BY;!#BeO!s+$=!s+$G!s+$Hf0!}=5!$-d=!}A/2f4f8p!#Wh+>!}K/O@Q1eQ!#BU/3ei2I3Ap!#~^$IQ2fQ2qQ2rg01NcQ1AQ1HQ1JQ1KQ!%hO2Q!#OJ$Sp!#DH&JO<!%cH$OiS5q!sb/!sN%!s^&!tf%8!sQ%Q5S5r!#>V%S!#u<&L!%dO&R@S5s!s8%1!s8%SXS5t!sV-p!sV0TbS5u!tw,+01SO3!sA%UjS5v!t4+g01VoS5w!%1]$!s?&!%iV/3Q19g00MnS5x!yg$;!s{%f0O1Q3iQ1:O1S5yO3O1S5zQ!sK++01Uf1O1Q!sB%!xt%i2J1x!xI$JO2!s$/!tL$!vI4T!vI/M!vI$Q!vD+T!vD'M!%W/$!v?%M!v?$Q!v:+T!se,!sL%!v51T!uo/!sx$Q!v'1T!v'4Q!u\2V!u\4!uW5!%/Y%VQ5Zp+01QO3f0!uf6V!uf/O!uf2W!#{B+!uf-P!uf2W!se'P!uf8W!uR/W!uf6W!ufDY!ufH!u/-X!u/'Q!u//Q!u/2X!u/'Q!u/8X!ts/X!u/6X!u/DZ!u/D!wm&Z!#Nh%Y!#Nh%T!#Nh$S!%97$U!x'%!uT'Z!uT'S!uT/T!uT2[!uT'T!uT8[!u@/[!uT6[!uTD]!uTF!tl'U!tl2\!tl'U!tl8\!tX/\!tl6\!tlD^!tlB!w@&^!w@&]!w@&X!w@%W!w@%Y!w@%!u9$W!u92_!u9'X!u98_!t}/_!u96_!u9Da!u9D!t]-`!t]'Y!t]8`!tI/`!t]6`!t]Db!t]@!vn&b!vn&a!vn&\!vn%[!vn%]!vn%!u&'b!u&'[!u&8c!tn/c!u&6c!u&De!u&B!tB4d!t-/d!tB6d!tBDf!tB>!vD&f!vD&e!vD&`!vD%_!vD%a!vD%!tg1f!tS/g!tg6g!tgDi!tg@!sn'h!t&6h!t&Dj!t&<!ui&j!ui&i!ui&d!ui%c!ui%e!ui%!t;$j!tO6k!tODm!tO>!sl'l!slDn!sl:!u;&n!u;&m!u;&h!u;%g!u;%i!u;-n!t9C21!t9:g01X8!sG$p+020!ut$!v5%+01lp+01I!#h'@mfq!tj%!#h'`lO2!sv0g!#h$11!$_?%!sR$!#yC$xf0!$%@%l!sq0k!$%@&{O2O2g01YR!vB$f1!$1:-!s%/Q!#Qb@4W!$u,,r!$Wc,!$%r3!$_Z5O3S5|!#Qe=!#[:$y!#[m15!sP78!#[E:!#QP+x!$uAQ!$8eX!#ZI$6O2S5}Q!$pwMfQ3D!$3-&}Q5kO3S5~O!$&yg5~!tW$!#Zn$}!$+c%50!$+c&6!$bC&!t3`3!ud$5}!sr3!#Tp95K!s@<L!$'];!$5I89O6!sXR:!sXT;!sX>c!vK[!y1P!wl+O7!ts;<O6O7!s$-8!$8Ehi2K4__p!%:%$Ki2L4__p!%+q$Li2M4__p!sn%Mi2N4__p!s^%N!#3RD1W!$?j$!#4a'5N!#;H$QQ4qQ4PO!$@2%5O2Q4lf8Q4lf9Q4lf:Q4lf;Q4lf<Q4!%X;$Qf4!$@m$xf3Q4nO2O2f=O!#K^,!#8$'!s+/!$9RI!s+$K!s+$L!s+$M!s+$Nf0!tM+!$/b+!tT+2?!#=f&1Q!#WD,!sF+!%wz0!#bA/20!%\]&!#AV+1Q!$Rn+!t2,6!sE/^!sE4!%_7/Y!sE31|!sE,p,1S!s@-v!s@,g00NGS61!%P3&KO2!sO,!s=+2FR!tz'!#9g,nO2O1S62p+01o!#;/5f3!$32$ip+01j!#ZH13i2O2Hx!ye$O!s+$Jg01Zig01\3!#;`$1p!#?z$!tA-j!vW$3!$=<6!$D{:!#dK54Q4E!#dD4!#9L-y!#98D!#m8hf!#m8'5S!#7Q3!#3m?fQ3^!s[,!~mW!v]05IQ2!#b5&!&Fw$4RO3Q1Qf2!}q$!|kG!#`e'n!#j|:n!{a%fPfT!$_X119!#@w,g01]GS63Q18f0O2S64!zQ$Q64Q!#@l$f3!#@d&Q!#3~1!#?[,!$B?D!#pM:T!wBBz!#=g+4HQ4cO3S65!#=gh65!#=g,!$dH&4f!#=g'6!#=ggf!$Ce/!sr,c!sr[!$AjI!vX%!u;+!$Ajp!#9i&1!#4n$1!#9i01Sf1Q4O!s8&!#sw%!sY'!yv%f4!$,p$4m!#9MXf0Q!#5d4!{+%3O2!#5n+!#5l-!$Ax/O2!#5f-O;i2P3_H!uw%Pi2Q2MP!s2$Qf1f0O2n20110!s#$12!s/&i2R1H!sK$Ri2S3_H!#=d$S!sX=!sS'T3_H!#>G$T!sSEU3_H!t{%U!sSEV3_H!%[D$V!sSEW3_H!s3%W!sSEX2_!uc%X!sR'1!sR6212Rfj!#J7$!s$'!%s[%!%nl&!%n_36ei2Y3Hol!t,$Yi2Z3Hao!s3$Z!tf+0!tf;[4Eout!s4$[!sTE\3Ein!s3$\!sSE]2Lh!s2$]!v=E^2Lp!s2$^!sRE_2Lw!s2$_!sR?2!sR$`3HIN!sS$`i2a4HOUT!s4$a!u5Eb5Hstrm!s5$b!tdEc3HPB!s3$c!sSEd3HHD!s3$d!sSEe3HPV!s3$e!sSEf2HW!s2$f!sREg2HS!s2$g!sREh3Hs!wh%h!w<Ei2HC!sR$ii2j2HM!s2$j!w9Ek2Z!zw%k!sRC!s+$D!sxEl2Zs!s2$l!sREm2C!zn%m!sREn2C!v+%n!vYEo2C!zn%o!vXEp3Hb!#4/$pi2q3Hb!sl%qi2r2H!yu%ri2s2H!ux%si2t1X!s1$ti2u2b!uc%ui2v1b!s1$vi2w2s!~?%wi2x2hd!s2$xi2y2pv!s2$yi2z1!tq%zi2{1!{Z%{i2|2m!t[%|o").
Qed.

Lemma RZ_st_frame : forall m1 m w pv hd st (b : Z) bs,
  RZ m1 m w pv hd st ->
  sp - K <= b -> b + Z.of_nat (length bs) <= sp - FR ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof using HKF HL HRL.
  intros m1 m w pv hd st b bs HR Hb0 Hb1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [apartF 0%nat 2%nat Ap2; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat Ap3; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat Ap4; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat Ap5; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat Ap8; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat Ap6; unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  pose proof HM as (_ & _ & _ & MF & _).
  apply RZmisc_st; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply MF; lia].
Qed.

(* [comment removed for export] *)
Lemma BR_st_far : forall m X (b : Z) bs,
  BRm m X -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (S + 5968 <= b \/ b + Z.of_nat (length bs) <= S) ->
  (PB + PBL <= b \/ b + Z.of_nat (length bs) <= PB) ->
  sub_franges Fd b (Z.of_nat (length bs)) ->
  BRm (wbytes m (zw b) bs) X.
Proof using HL.
  intros m X b bs HB Hb0 Hb1 DS DP HF.
  apply (BR_st_other DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d m X b bs HB Hb0 Hb1); [unfold ds6p_SIZE, dsl_SIZE; exact DS | exact DP | exact HF].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma RZ_st_prev : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < ws -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (PV + 2 * i)) (Z_to_le_bytes 2 v)) w (arr_set pv i v') hd st.
Proof using HKF HL HRL.
  ltac2:(KReplay.run1z (kr_t_DeflKit6p ()) [] "#'0=p%1p%2p%3p%4p%5p%6p'2p'3g010=S10g010`S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g011>Q10Q11Q15!sE%:O1S1;pB1000S1<Q1<g011`S1=Q!s%$g012og0!sD$>Q!s%$g015iS1?f8f7f6f5f4f3O6g004GS1@g004bS1Ag007hS1Bf3O2S1Cg008cS1Df3g00:eS1Ep,2dsO1O2O2g00_5S1F!t'%^1S1Gf2g005>S1Hg005[S1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q1@g01:YS1Mg018>S1Nf;g009?S1Op,1pO1!sz$3O1g00P\S1Pg00P=S1Q!s8$KAS1RQ1>f:O2g01;]S1S!s5&O7Q1@Q1MQ!sy&<@S1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5=GS1V!sh-!s['8!s[+8!s[&g01=0S1W!s`'BZS1X!s`%p,2zpp,1Sf7!uu'><S1Y!sQ$!sC$f7O4!s?%?FS1Z!s<,3!s<%@YS1[f<f;f7O3g01B0S1\!vs'O4O2!s$,Q1?f=g01CDS1]f<g01DGS1^g008FS1_Q!v/'g00:HS1`Q1Jf7O2S1aO2O1g01^QS1bQ1Uf6!x/$;g01_NS1c!w&$f7f5O4f9f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?Q!xr%>f;f9O4f=f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$C!wj&Bf?f=O4fAf@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$G!vf&FfCfAO4fEfD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$K!ui&JfGfEO4fIfH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$O!u0&NfKfIO4fMfL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$S!t_&RfOfMO4fQfP!t_%[fVfUfQ!t1%U!t>$RO4g002j!tQ$@Q1Ap,1Kp,2spO2!s4$2spQ1H!}g$Ig007CS1hQ!s%0!#Bh%iO1S1j!s2%kO1S1lO2S1mO2O2S1n!t-+Q1Bp,1S!t+$Q1_p,1SQ!#CY%!s%+h!s+1h!s2'!t8&oO1!s$82S1pQ!t@'q!t@'DQ1B!#>_'O2S1r!tH%!#>s,`!uU$!#E^+S1sO2S1t!ss$S1uO2S1v!u8/!wL+O2S1w!sv'!w`+sO2!sa&xO2S1y!sa1V!sa,z!sa'V!tY/g00>NS1{!#G>,S1|!sx&}O2S1~!sx/g00?lS20!s}'!sz&!s7'Q1`g00A:!st&!w3$4O1S2!t#%22!vQ'23!tv1X!tv+24!tv'!s:&!wx4i!wM,S25O2S26!t~%27O2S28!t~2CaS29!|&$!t-%:!u&'!s;'Q1_g00DhS2;g00EHS2<Q1>g00EhS2=g00GDS2>!v?'!sj$?O1S2@g00H]S2AQ!sD-S2BO2S2C!w\'2DO2S2E!t_/J;S2F!t_-G!yN$_Q!s;+!#:J$g00LTS2H!t+1IO2S2J!t++KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2S!~W&nQ2SQ1?fZQ1]fY!~E9T!~E0S!~E$X!~E&WfTfRO4fVfU!~E%!sw%@Q1qQ2RQ1?f^Q1]f]!t$9X!t$0W!t$$\!t$&[fXfVO4fZfY!t$%!sw%@Q1vQ2QQ1?fbQ1]fa!t$9\!t$0[!t$$`!t$&_f\fZO4f^f]!t$%!sw%@Q1yQ2PQ1?ffQ1]fe!t$9`!t$0_!t$$d!t$&cf`f^O4fbfa!t$%!sw%@Q1~Q2OQ1?fjQ1]fi!t$9d!t$0c!t$$h!t$&gfdfbO4fffe!t$%!sw%@Q23Q2NQ1?fnQ1]fm!t$9h!t$0g!t$$l!t$&kfhffO4fjfi!t$$!sw&@Q28Q2MQ1?frQ1]fq!t$9l!t$0k!t$$p!t$&oflfjO4fnfm!t$%!sw%@Q2EQ2LQ1?fvQ1]fu!t$9p!t$0o!t$$t!t$&sfpfnO4frfq!t$%EQ2LfQQ1\fwfvfuft!#=B%FQ1>!#Cp%xO2Q1s!#;S%!s>-wO2!#6},!sE4vO2Q!#5d+!sE+=Q2HfuO1Q2I!sZ0_Q2;Q2<Q1>Q2=fuO1O2O1S2TQ2A!s4%Q2!#C>&AQ1B!s=,1AQ2@Q2!|z%!s$&Q1?f{Q1]fz!vA9u!vA0t!vA$y!vA&xfufsO4fwfv!yG%!uJ-zO2S2U!v+22U!u}?y!u}>x!u}Cx!u}'VQ2A!s4%!u}5x!u}/V!u}1!tZ1{!wx;2U!tr<y!trCy!tr'WQ2A!s4%!tr5y!tr/W!wo0p+01@Q1]f~!wr9y!wr0x!wr$}!wr&|fyfwO4f{fz!wr4}O2S2X!uf:X!uf<|!ufC|!uf'YQ2A!s4%!uf5|!uf/Y!wX=~!y4>}!tXC}!tX'ZQ2A!s4%!tX5}!tX/Z!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01B!wD%p+01Af}f{O4!x2$f~!wJ3!sH$!uX=!sE%!u[A!sJ&!u^%[Q2A!s7+!ua4!s@,!ud&[!w<3!tC'B!tCFB!tC'\!t%&B!tC<B!tC/\!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%F!w,,E!sP$p+01@!w3%Dp+01C!w6+!uO'D!uOFE!uO']!u5&E!uO<E!uO/]!{$4!t%4F!t%'^!sg&F!t%<F!t%/^!vP-L!vP&K!vP<F!vP3E!vP'J!vP,I!sP$!v2%!vP$!v>$G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$!s&$2!s\3J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'N!uz,M!sP$!uB%!uz$Lp+01K!uz%!th-L!th=M!th'g01`aQ1PQ1UO1S2_g00Q;S2`g00QWS2ag00R3S2bg00R^S2cQ2_!#jX&!s%'2_O1S2dO1S2eO1S2fO1S2gO1S2hO2Q1DQ1I!#QP,2i!s6$5O1S2jO2S2kg00S6S2lg00S[S2m!tt$cQ2;Q1Dg00T:S2nQ2_Q2ig00T\S2o!sH$iO2S2pQ2hQ2jQ!s:&!sw$qO<g00U6S2rg00UVS2sO1g00VBS2tQ!s3'bS2uQ1>!s3$W@S2v!s3+^S2wg00XBS2x!s;'XmS2yg00YLS2zQ2zg00YlS2{g00ZLS2|!#KT$[7S2}!tk,~g00[ZS30Q!s<&jO2S31O4g00\AS32O7g00\aQ!t6&Q2{O2S33g00]Cf0f2Q2og00^5S34g00^US35O2Q1FQ!s6$_Of0f2O2Q35O3dg00`;!{f$Bf1O3O4S36i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q2kf0i237__arith!s<$3O4i247liafas!sO%4S37!yP$UjS38p,3memg01b:!tM$>g00abS39g00b!#tI%O2S3:Q2_g01bW!#Wz$1Sp,2spp,1p!#^v%2dsO6g00d3!s[%Q1BQ1BO4S3;O4S3<O3g01ce!sC&3<O3!#I'$[p+01Tp+01S!|k$!~7$g01dBS3!{S$TO1Q1@p,3ROM!s6,g01TbS3>g01\3S3!}W%O1p+0!}0%T!#3#$38!s3$g00NGS3@!u''KO2S3A!s/$3Q19g00MnS3BQ1FQ1;!v1%f0!yQ$l1S3CQ1:O1S3DO3O1S3EQ!sP++01Vf1O1Q!sB%!#x?$i251xpB1125!#9l/V!#3F%U!#3F;P!#3F2O!#3F&T!#3F+!vE$Pp+01N!#3F$Rp+01QO6f0Q!vP%V!vP2W!s6$Q3>Q!vF%S!vF%X!sB%!vF-WQ!v3-Q!u_2Y!u_4!uZ1!t?-X!t?2T!t?%Y!sB%!t?-X!t??Z!t?>!vq&Z!vq&Y!vq<T!vq3S!vq'X!vq,Wp!zB'R!vq%Vp+01UO6f0!uK,Z!uK2W!uK%\p+01[!uK/[!uK?]!uK@!t,-X!t,%!uU$\!t,/\!t,?^!t,<!vP&^!vP&]!vP<X!vP3W!vP'\!vP,!}l$!yW$V!vP%Zp+01!#X$$!u9+Z!u9%_!tF$!u9/_!u9?a!u9>!sg'`!sg?b!sg:!ux&b!ux&a!ux<\!ux3[!ux'`!ux,!uL$!xk$Z!ux%^p+01!#Yx$!ts%b!ts?e!ts:g01KnS3!#H|0bO2S3G!s9$!#u7%!u:&e!u:<`O2O2S3H!u=/_O2S3IO3S3J!#}|Ap+01dO2S3K!#sT$!s6+L!#x@,Q3J!tG-JQ1Uf0!sU%!vD,c!tZ$!v=$O4S3MO2O7S3N!sj1!#tw03G!tB,!uo$O!#tv,!sV$!#qg2p+01a!#qj,Q3!#qZ$!s>%4S3!#]J$Z!s>13S3!#^d$!{2$fQ3J!s>&Q!xE%dQ3!~V$b!sm&!#5>$!s$'i261zpB0126g01ELS3R!w`0d!w`<_!w`%S!w`/^O2S3TO3S3U!w`FcO2S3V!vD,c!$#z/Q3U!w]2!vq+!w^,!uK$!{%$]O4S3W!w^%X!sk1!#yW5!v&%2!tJ,a!s`%Y!wh-U!wh9`O6S3Z!wk-U!wS+`O4S3[!wk'!s>/3S3\!wk,eQ3U!s>+]!wn&cQ3W!tX$!sp+!vl$!{S$`O2S3aO2S3!y`$cO2g00NdS3dQ1UQ2_Q2`Q2aQ2bQ2c!s8%!#Fr%J!#D3$3eQ2lQ!#FS0Q2n!v,$J!#F5%1JO2S3f!#Fb$Q2pO<Q2rQ2sO1Q!#F/%Q!#F&%Q!#E}%Q2w!#Dc+yQ2z!s%${Q2|!t6$}!s|,gQ30Q2~O4Q32O7Q33Q36!#D=$!#D1$!#D$%3ef0!#Cu&!#Cj$!uO0!#Ik$2hO1S3!#IK%!#I>%h!#n}$3iO1S3jO2S3k!ug9!uS'Q3hQ3!#I#&!sX%l!ugd~Q!#H3'!sy%m!ugDk!ug3O4g00`ZS3nQ39Q3:Q1Ug00b^!#F,?S3oQ3;O4!sY&2_Q!s7&S3pO2g01EgS3qQ1N!z;%!}P<3KQ3LQ3HQ3Ip+01W!wD'!xuf!t8%O2S3rg00kJS3sQ3r!v>C1A!tr,!sh'!vP'!#I{&t!tt%p-0!t=$!tz1g00h;S3uQ1>f!tL$vQ!#Mz+hYS3!u18g00m6S3x!uM9!udFBO2S3yQ30g00jgS3z!s<$3O2S3{!uj&g00mZS3|!ss7f3O6S3}O7Q3CQ2z!w%C3yQ3sQ!t$+S3~O8!vq;i274__x1pB0127i284__p!s4%8!va&1!#{g%f0O2f!#Tj%1B!v]$40!#=z,7!s+$8f0Q1u!yj+fsO!w`%3i29;!#Nn%_de!#OR$9!wr0!#Nf&dSS41Q2sg00e3S42g00e_S43!sD%fHS44!sR$UO2S45Q!s?$Q!s:&!$A2%2S46!s9'QO2S47O3S48O3S49g00g1S4:O2!y4'O3S4;!y9-g]S4<!s{$!#WC$!{F%f2Q!yO%3O2S4=O4f!{a+O4S4>!{f+!y[9!wzB!y%%!$$O%2S4?g01G7S4@g00lSS4A!sL$g!sO-!#Wc'4BO2S4CO3S4D!|P+!y?&!tZ:!{2:!z=:5O6S4E!u7@g00iaS4F!tt${Q4DO3S4GQ3sg01G^S4H!u5&11Q1k!w8%I!tz&O7S4J!{@I!t-,!v,%rQ4?O3O3S4KQ3sQ!t4,!xX$L!{g'4MO8!{i=!{a':4__x!s4%:i2;4__x3!s4$;!{u1!s%%FQ1>f!#i1&2O2S4NO3Q1@f!$%>%!sB+!yD$OO2S4P!#~;$4!zO$R!sM&2!sM$!#4{$f3O!sp$S!$/t'Q17!x}%TO2!|y+!}#1:!s+$;!}3,r!#nD+!#@k+fO2S4!#Bc+fZfsO6!#67,!}@,!u]1>Q!}A&1eRS4V!|{02dO2S4WQ47O3Q42!sB'7!sE'_O2S4XO3Q4:O2!||/!#90'!|t9!s6%!|z%4O2S4Yf4!|x,!}-$!s_&=!s?1!}8C!{\;~!{_;6O6S4ZO7S4[!|`Z!#7OC0!~0-oO1O2!}x+!ta97O6S4\!~@\!#9/E4?!|F+]!}EB?!u6-oO2S4^!sa+_!#:LP!~83g!~8+`!sy+aO8!}~E!}v%!}n%i2<4__x4!s4$<!}|%i2=4__p!sT%=!{V6!#jg&f0O2S4bf!$<&&DQ1Bf4O2f6!s7&CQ1Df3!z`%cO2S4d!#i^%1_f3!~[&!sC$eO2S4!}7$g!}z2!~$=<!~-%!s+$=!#<A%x!#C0,!~@'p!#UP$!#M-%fofsp+01^O9!~:03FQ2mQ1U!s+$!$6d$!#O%6a!#4,$hQ2;f0!#3~$iQ4TO2i2>1n!vP$>S4j!#31841Q2s!~e-!#=/%g01HAS4k!s1&j!sT$JO2S4lQ46O3Q!#=1$m!#3,%!#=%-n!#3-1!~p%!tq$o!~b/3!~b/S4p!~eZ!#;$A!za7^O3O3!z}$!#:k&S4q!}R\4ZQ!|EM!t\%4`Q3g!tQ&!#;5+r!|5Q!#:}%!{w$S4s!{z4@f3!#:K%0Q4NO!$=c&Q1@f5Q1Df2!#;&$t!#DI%_!#:u$!#;:$u!x[&vQ!#:aJ!{Y%S4w!#s>&p!#Y#%4xQ1w!{`=!{^%7!#:r0<Q1:Q3IO2S4yg01f>S4z!#[|,4{O6S4|!|-/g00oFS4}!uA'!$CG-!#KA&!#<C&e!#Y&$Q4h!uq%4i!$D3,O!w0%>!#MK%!#3i/!|<5!#;x$eO2S4~!s:'k!s+$lQ45O3S50!|8%51!|8&S52!sl4!sa+W!sj4XO3!|~$S53O3S54O3S55!}%2!#=094Yf2!#Fh,56!}3+!#=J&3!}R&5O2S57!}=$58!}=Bg00i=S59!#:ET!}?5!#9y%iO2S5:O3S5;!{z%!s>&!#GP%2S5<!#<L&!t/F5<Q!sn+!#Mb'5=!~=E!#;zB4@Q5;!#Hw`!#OfF!ur%4O2S5>!umH5>Q30Q5:!#Hf+5?!tn+!woXK!#=q+5<!wu,5>O!zC$@!wTO@!#5@'!wT-AO7O8S5B!#5GU<i2?4__x5!s4$?Q!}W3}!#5J+eO2f2!#54&f2!s7$S5Cf0O2S5DO2!#J+%!#IA$J!{l%EO!$'P+f5O2Q1Df5f6O2O2S5F!t,,3!#Iv-4!sE%GQ1_f5!st&!sY&H!#6\'5HQ1JO!#6s$5I!#6S3!#?:B?f0!#6C:Q!#J@-2fZ!#6Q$8!#6Q/4yQ4{O6O@i2@3Ap2!s=$@Q3RQ3XQ3cg01LLS5J!vd$R!x^$WO2S5K!s1$N!w2$6g01gO!#\m%d!tL+p!#f>/!#n5$p+01R!#6@2!#5L0g01heS5L!s1%iN!s-&o!~R+M!#5S%8!#?I3!#5D+p!#Tk_!~2%!#F{'!#T'Z~!~5B{Q30!t4,!t6/!sw`!#Ie&O7!|TQ!|=-!#Rk$f2O3S5NQ1@Q40Q1Df!#R/%!{n,!{0$OQ4t!#>IB!zb/Q3Kp+01afU!y%$O5!#=y0!#`{<Q!#`l+!#OxU!#_U-!#_$>!v7-8S5P!#^s+4bf1O2Q!#^b6S5Qf0Q1x!#@M+n!#^e&!uM6!#>p750!{87S5R!{;,>!{;gC!{;J!#ZaK`!#F'05S!#F'W!v8/5NQ!#YE$4u!#E<KS5Tf0!#D~/Q3K!wU,Ufn!#Xm6!wQ:L!s+$M!#L>+!#3n;!#B-$o!#ap/5U!#ap`{!wn$!#Tc'5V!#=J+V!vxIQ!}}/0f1O3Q5N!v^5f0Q1Gp!#~m$!%%:$p+01_!s3$p!$'U$!vQ/O<Q3Gg01jM!#wC75WO6Q3RQ3YQ3bQ3dQ2_Q2d!#r?22d!#r7'21O2S5X!#r#A2dQ21!$<$&!sX$Y!#r#n!sy%Z!{{+!#ng95X!#th@dQ!#t`'1!#r{$5[!uO:!uF$5Y!#tP%!#tEd5ZQ30Q!#t:D5[!#t:4Q3nQ3p!#s]&d!#s]&O2Q!#sU-!$%-33O!#sK+O!#sKf3gQ3sQ3g!u:C1A!tS$J!#s+2!tR&5PQ!#7/$}!u'+fk!#7/C!#6a-!~-,!#cQ63Q4=O4S5\!#WI0!#7=e!#LG'4B!#@s$]!~]+^!#V|Z!#XMS5]!#I=$_!#XP/!#8y,!#8&XQ!#7A$z!$T7+Q3K!wg,Rfk!#i0C!#7G%V!#\z,!#hr35!#hg>!#7:D!#grS4O6S5`!#[c\]Q4E!sd-!#d<$!vzL!#Z}&5!#`F1@Q4b!#LJ$@Q5O!#cs$AQ1BQ4u!#<7A!#ZG&5bf0Q!$U9$b!$u7/5cQ1xp!#ZD7!x-0S5dQ!#Yz0!#M4'!$tc1Q3V!#Yf3V!#YfH!#=L4!#Y^5WO3Q53O3!#=W&!sX%5!#Xp>!#X[,!~Z16!#Xa%6O2S5eO4f3Q!#Xh$!yoC!#So95=!#7}A!}<$!#X/'!y~E!#3/D!#UTb`!t`$!#U;'!#T[$!#TXV!s+$?i2A4__x6!s4$A!xO7}Q5D!#Td'5E!#Td$!#TM+f6O3Q!#T&'4fQ5HO2Q!#SIV!s+$Af0!#4Q,!#SY:!#4i-2fRp!#kd5!#SY,B3Ap!#<\$BQ3RQ3ZQ3a!#AR&f!#AR3fO!$4c,4BO1S5fO2S5g!#AZBfQ5f!#AZ%!sX%h!#AZn!sy%i!#?GCg!#AZ@f!#AZ'5f!#AZ%j!uO:!uF$5h!#AZli!#AZIj!#AZBf!#AZ+g01IS!#A\+!$C47!#A^+K!$>u$!sS?O6e!#@W127!sQ+fc!#@W24e!#S3y}!#>wI!#Gh%5O2S5kO3S5l!#>w:!wcAl!#PP/!#THH!#TE'f1!#3$'!tX%m!#o5'!$'=%25O2!#PV0!#Tf'f0Q24!w%=1!%-?/g01JeO2S5n!st$e!#@6-!#U00n!#E#<!#Dy+5\!$$q]!#Gt@!#gV-!|v$o!{_'!#?Y/!#UP:[!#@a]\!#@a3!#thZi2C4__p!$1%$C!w,6!#@p$3!#@z$40!#ek$@Q1Cf7O2Q!#}2M!#A0%!s+$Cf0Q5cQ1x!}2/!#A'1c!#A,&9!yD4BQ3HO2e!#A3+!#|L0!$0Z3!y@>4=f4!yK24Q4YO4S5p!yP^4Z!~<G5oQ5k!#{Q1!#Fi\\Q!#|4]!#HM98O6S5q!#|O0!#{o$!#?vY!z5&!z,=>!$7t-3!#3]$!#|$+6Q4Q!s0%8Q4c!#4,&Q4f!#{w$5r!#]a6!#@#B!zX3!#{y$!#4a,!#|,;!zb+:!#5$53HQ2;!$pZ$5sO2S5t!#5$%!#@H%!#I255n!#Ht/X!#HtE!#Hn'54!#HM-!#I#+WQ!#{C,u!#Hc-S5v!#zX7!{o'2!{o$f1!#T>%w!#HRY!{oF4?Q4D!#tU1!#:mG?!|Dc!#81E!#{EI5<Q30!#fx+!#U#-!v6V!uV&!v<+!#V<'<O3S5xO3S5y!teH!#3p%y!#xV4!#nxR!}|%Q!z;0!#J2$Pf0!zs%5mf!${^$4d!#wR+2!#>Z%f!sJ&r!#J~$!}UG!#vs=!#?5'2!#R{5!|],3!#xP%5t!|]0!};+O>i2D3Ap!#p,$DQ3RQ3[Q3`!#J]&hQ37!#H/0h!#bc+j!#H/%z!#H/9!$z,$q!#H/k31!#H/Iz!#H/Bh!#bc-!%,3$IQ1=!$bS/fQ1^Q4hO!$b8,`O2S5{O3!%Gd-!%en70O2S5|!%[C%!s3$}O7i2E1a!y\$EQ5J!%-P+aO1!tJ+!tG%!t,=5|Q5}O!zV%Ep+01GQ2IfLO6!se,e!se>2J!$cB%2IO2S5~O7!#eZ+f!s^A5~Q4hQ5{f0Q!$X<&!#J`+K!sb,f_!#d:@!xp3!#^s[5`!#bYJ?O3S60Q30!#?M74M!#^PO!#^D,f!$ce$_f0f1O2S61!#J32!$'',!$7Z%!#J?6!#^X%f0Q2GQ2J!vi04!vi5Q5aQ!#^},c!#^}-!#^z%c!#=9+pp+01_!~}2!$BxIbO2O2S62!$Bx+63!u9&!#<|,4sQ!$;}0cO2!$;z3!t`5!$;z65{O2S64Q!$;u'`O2S65!#>j7!%Qz0!$;n+2J!w0$6!wN&6!}c-!#`}B!#>N,!$9?C!#_XZ60!#_X:5B!#]zZ!u>3!#]i'6!z6'!$&&'4O2S66Q1Df4f!${m$!#:b%SQ1_f4Q5EO2S67!#E0'67!#oo$!#:QK!s+$!$2L3!xm,!{G13!xz764Q65!#]p$F2Zi!s<$F!#6&+fLO6Q3Pei2G3Ap!$3-$GQ3RQ3\Q3_!#:W&g!#^63gO!$ks-iO1S68O2S69!#^6BgQ68!#^6%!sX%:!#^6n!sy%;!#:rB69!#^6@g!#=,'68!#=,$6<!uO:!uF$6:!#=,k6;!#=,H6<!#=,Bg!#xj8!%^{,!#:62!%<y0a!~B$1S6=Q1>Q39!$7<$Lh!%3E$1M!yY$bO1Q1BO4i2H1i!|O$H!#_#+C!#:{5D!tO,!#:{B!}9,!#KL1XQ49!$'hC!#KD2!s<-4=f5!#x\+!s2/!$]0-!sm65Q57!sW1f5!sU1Y!t$=!#yla!#[i/hQ12!#yo$1O2S6!$DK&S6?!#L%B!#MWH6>O3Q4@!#>5&!$]u&3iO1O2!tS,!s6%O3S6!#my&S6A!#Vq\!#?hH6@O3S6B!#X7:!$gP$!#8LZ!#?~3!s%'66!%I='f2!#]O$_!$\%%6!%I%$f7!#Kj'1_!#8`'!#@S+5G!#VNV?!#@^+:!%Ge%cO1Q2B!%Gc5c!x|%DO1S6E!|v-FfJf_!#^91!#x@=!#3$,!#>H,!t91b!~{'FO!#x]1!%kx,!#x^C!~=9!$SO$fO2S6GQ55!#xY0!sM+6G!#W2+!#xl=!}N+!~a15ef8!}_-8!~aL8!#yK%8O2!s^1f3!sV0!sL%7O2!sJ0!~oR!#AMZB!#z#Q!#3=D!~5-!$Ni$!|o`Ai2I4__x!sL%Ii2J4__x!#`]$JQ!y><!#yS/1_!$NK&!#Bu&AQ1B!&:Q$!}_'3!&;=$_f7!wv$!$O5,6O2Q1Df6f7!#C>,1_f4!#K,-!}x&_f6Q1aO2S6!$O$+6!$O$%4!#CQ5!~7OA!s+$I!s+$Jf0!~@4!#WX:!~>02fFfJp+01^O<!~C0!#zu'Q3Qei2K3Ap!ww%KQ3RQ3]Q3^g01X8p+01ep!%8h$SQ3Tp+01`f}!#M97a!#M95a!$G+,p!%>j$!tV0!#M943H!#Lv'!#LsEaO!#Ls4!tB5!$ao7TO2S6I!#Ls+^O2S6J!#Ls0g01ZiS6K!%Cc%aO1!tn-!#o4$!zB%!yT$3H!#]8$Df0Q5tO2O2g01YR!wg$f1g01kdS6L!sS&4h!#R+$MQ1Df1Q1_Q4hQ5sO2S6NO2S6OO2Q1@Q!sF11JO2S6P!#P?$Qg01lKS6RQ6MQ6O!sQ3>f0!to$5Q1JO1S6SO2S6T!tb$m4S6UQ6MO1Q2l!|U'D!sY0D!s=&6U!$OS$0O2O1i2L1y!sH$L!sN%S6Vf1f!$Bq%f1O2Q6NQ6Tg01mR!}a7_!t20!s19_!sS&!sz$g01n8!s7%g01n[Q1_!t[&4O2i2M1m!s]$M!wQ&4hQ4h!#Jc%4hO2Q5sQ6Sg01o?!#Hq%!t&&;Q2;!tO:2m!$E8&!zE&!sI'UQ1JQ3fO<OBS6WO<O6f0O4Q!wN$odS6XQ!#<O$Y!z]%Q6EO2S6ZQ6XQ2?O1S6[!s?&2@O2S6\g020IS6]!}w&LO2S6^Q4x!sL&!s7%_!s4'G!}<%1L!#3^2S6`g021:S6aQ1JQ1lO2S6bQ!&-6%!yG$c!sk'l!#L&$1BQ1m!sl3!$u8'!sY$eQ2ag021bS6f!s}%f!{X%000i2N2H!#_I$NS6gQ!sS$!sd'!s~/!sF$hQ!tg&KO2S6iQ!t\,K!t\,L!t\3j!s|&!tL&K!tL,!tF'k!sH'_!t>1lQ!vq%h!v`&m!#34+hO2Q!vp2j!vp8n!#s:'!#x43!$9,$u!#KA6!$u>4O3S6o!#?^8!#?j0!$Dr,!%%,-!s22!#?W01Q4o!$#]z!#IU/5O2S6p!$kX36O2S6q!u[%r!#o%T!t0$6rQ3gO3O!#pn~!#pn$6q!tkH6q!$jF1!#pnB4Z!s@<\!#C,;q!s@;!uVW6p!wC[pQ5;!wC0!#}589O6O7!s$&!#}$gi2O4__p!%'B$O!|z<!#;o%u!#<D+4v!#_N&!#_D&!#fo%}f6Q4}f7Q4}f8Q4}!sb%!sF%Q1D!#N8%Q4!&@=$2f9!s-%!#_SM!#}U/!s+$Of0!t8+!$>F+;!t?%;Q1|!#Do'!sH$!&;V&!sH,22!sH1!#ss'!sH,6O!#b6+!#C]+!t2,!#NR-!#NG1lO!%r_'!s$'!t6'O!tz4t!sE,!&St%!s@'p!s_-3A!s?,!%h#'2FR!vi&+01k!#iV,!#Br&f;f9p+01g!$$N&i2P6__sat!#]6$Pi2Q!s6%!#uu$Qi2R!s6%!y{%Ri2S!s6%!#CN$Si2T!s6%!#bt$Ti2U!s6%!#R#$Ui2V5cstr!z\%Vi2W4cstr!s4$Wi2X3Hx!sA%XO3i2Y2Hx!zG$Y!#>#%!#Cu'`O1Q3SQ5sO3eQ6IQ6JO6!$%R6;!$1o=!#Pb$p!#7o/!$V/O!#ZWg3{!#ZW14?!#}z$6s!#b,'!t3&!#6I@{Q3sQ!s[+!#}pc1C!#NQ+1!$QW$_!%,I$O3Q1Af2Q6C!#}ZK!#M8$bO!#M8&6FfEfI!#K7>9!#HZ'g01]GS6tQ18f0O2S6u!#@&$6u!#Gu%2;f1!|['!%c[/g!%c[9!ud$>!t2,3HQ!s{-!#J=$f2f1fCf1Q!#J4,Q!tS%1O2S6vO2S6w!sY$vQ!#J5$x!#5U%!s<+!#J'%yQ6RQ6wQ6x!sB-TO2Q6UQ6wO!#I_>6V!sS$v!#kC&v!#I=&Q!#Fd-yQ6YQ6ZQ6[Q6\Q6^Q6`Q6bQ6dQ6gQ6hQ6iQ6jQ6kQ6lQ6mQ6n!xW0!#A<,!$1XD!#@?WG!$0x/!sSB?!#;K+4G!#?h~!#?h-!$p}+!tkACQ30!#ZB8!tIW{!v6Z3{Q5x!v6-!~Je!#9r$_f0!%8M$6z!%V/$!#Qi%6zQ!&+z%!#=v/!$y[,!~w%Q1Df3Q5CO!$1SK!#:6%!$rj'!|o%;O2!#U~+!#:>%!#31-P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$XO!#c\&!#9>'!#9$$O;Q!%oA$!%o4+!s5%K!&B\0!#ws-!s=-!s]$!&9l<aO!&5~56=!#5c%aO!&2X:!s@%!&08$6=O!#>c,!u<&6f|Q5KQ!$r$$^e!#bu$!s$'!s@+!%se$!%hr&!%he16ei2Z3HGR!sw$Zi2[3_H!t+%[!#Tt$n20110!s#$12!s/&i2\1H!sK$\i2]3_H!%\`$]!sX=!sS'^3_H!s3%^!sSE_2_!t4%_!sR?2!sR$`2M!y'%`i2a3Hol!s_$ai2b3Hao!s3$b!sl+0!t@;c4Eout!s4$c!sTEd3Ei!%G}$d!sSEe2Lh!s2$e!uoEf2Lp!s2$f!sREg2Lw!s2$g!vCEh3HI!%1z$hi2i4HOUT!s4$i!u5Ej5Hstr!#Zi$j!tdEk3HPB!s3$k!sSEl3HHD!s3$l!sSEm3HPV!s3$m!sSEn2HW!s2$n!sREo2HS!s2$o!sREp3Hs!wh%p!w<Eq2HC!sR$qi2r2H!#^G$r!w9Es2Z!zw%s!sRC!s+$F!sxEt2Zs!s2$t!sREu2C!zn%u!sREv2C!v+%v!vYEw2C!zn%w!vXEx2Ev!sR$xi2y2H!$$2$yi2z2H!#4_$zi2{2v'!s2${i2|1!sU%|!s+$Hi2}2s!~+%}i2~2hd!s2$~i302p!sP$30i311!t^$3!#4r$Mi322m!s2$32o").
Qed.

Lemma RZ_st_head : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) w pv (arr_set hd i v') st.
Proof using HKF HL HRL.
  ltac2:(KReplay.run1z (kr_t_DeflKit6p ()) [] "#'+5p%1p%2p%3p%4p%5p%6p'2p'3g010=S10g010`S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g011>Q10Q11Q15!sE%:O1S1;pB1000S1<Q1<g011`S1=Q!s%$g012og0!sD$>Q!s%$g015iS1?f8f7f6f5f4f3O6g004GS1@g004bS1Ag007hS1Bf3O2S1Cg008cS1Df3g00>NS1Ep,2dsO1O2O2g00_5S1F!t'%^1S1Gf2g005>S1Hg005[S1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q1@g01:YS1Mg018>S1Nf;g009?S1Op,1pO1!sz$3O1g00P\S1Pg00P=S1Q!s8$KAS1RQ1>f:O2g01;]S1S!s5&O7Q1@Q1MQ!sy&<@S1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5=GS1V!sh-!s['8!s[+8!s[&g01=0S1W!s`'BZS1X!s`%p,2zpp,1Sf7!uu'><S1Y!sQ$!sC$f7O4!s?%?FS1Z!s<,3!s<%@YS1[f<f;f7O3g01B0S1\!vs'O4O2!s$,Q1?f=g01CDS1]f<g01DGS1^g008FS1_Q!uE'g00:HS1`Q1Jf7O2S1aO2O1g01^QS1bQ1Uf6!x/$;f:g01_NS1c!vB$f7f5O4f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?f>Q!xr%=f;f9O4f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$CfB!wj&Af?f=O4f@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$GfF!vf&EfCfAO4fD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$KfJ!ui&IfGfEO4fH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$OfN!u0&MfKfIO4fL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$SfR!t_&QfOfMO4fP!t_%[fVfUfQ!t1%U!t>$RO4g002j!tQ$@Q1Ap,1Kp,2spO2!s4$2spQ1H!}g$Ig007CS1hQ!s%0!#Bh%iO1S1j!s2%kO1S1lO2S1mO2O2S1n!t-+Q1Bp,1S!t+$Q1_p,1SQ!#CY%!s%+h!s+1h!s2'!t8&oO1S1pO1!s$62S1qQ!tC'r!tC'DQ1B!#>b'O2S1s!tK%!#>v,`Q1Jg00:eS1t!#Ef'S1uO2S1v!sx$S1wO2S1x!u@/!#9k'O2S1y!s{'!#:#'!sd$z!sd&{O2S1|!sd1V!sd,}!sd'!xN0Q!#GD/!sp&~O2S20!sp/g00?lS21!su'!sr&!s7'Q1`g00A:!sq&!w6$4O1S2!~P$S23!vQ'24!tn1X!tn+25!tn'!s:&!w{4i!wM,S26O2S27!t~%28O2S29!t~2CaS2:!|,$!t-%;!u&'!s;'Q1_g00DhS2<g00EHS2=Q1>g00EhS2>g00GDS2?!v<'!sj$@O1S2Ag00H]S2BQ!sD-S2CO2S2D!vb'2EO2S2F!t_/J;S2G!t_-H!yN$_Q!s;+!#:M$g00LTS2I!t+1JO2S2K!t++LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2T!~Z&nQ2TQ1?fZQ1]fY!~H9T!~H0S!~H$XfW!~H&VfTfRO4fU!~H%!sw%@Q1rQ2SQ1?f^Q1]f]!t$9X!t$0W!t$$\f[!t$&ZfXfVO4fY!t$%!sw%@Q1xQ2RQ1?fbQ1]fa!t$9\!t$0[!t$$`f_!t$&^f\fZO4f]!t$%!sw%@Q1|Q2QQ1?ffQ1]fe!t$9`!t$0_!t$$dfc!t$&bf`f^O4fa!t$%!sw%@Q20Q2PQ1?fjQ1]fi!t$9d!t$0c!t$$hfg!t$&ffdfbO4fe!t$$!sw&@Q24Q2OQ1?fnQ1]fm!t$9h!t$0g!t$$lfk!t$&jfhffO4fi!t$%!sw%@Q29Q2NQ1?frQ1]fq!t$9l!t$0k!t$$pfo!t$&nflfjO4fm!t$%!sw%@Q2FQ2MQ1?fvQ1]fu!t$9p!t$0o!t$$tfs!t$&rfpfnO4fq!t$%FQ2MfQQ1\fwfvfuft!#=E%FQ1>!#Cs%xO2Q1u!#;V%!s>-wO2Q!#6x+!sE4vO2!#5a,!sE+=Q2IfuO1Q2J!sZ0_Q2<Q2=Q1>Q2>fuO1O2O1S2UQ2B!s4%Q2D!sW&AQ1B!s=,1AQ2AQ2U!ul$!s$&Q1?f{Q1]fz!vA9u!vA0t!vA$yfx!vA&wfufsO4fv!zI%!uJ-zO2S2V!v+22V!u}?y!u}>x!u}Cx!u}'WQ2B!s4%!u}5x!u}/W!u}1!tZ1{!wx;2V!tr<y!trCy!tr'XQ2B!s4%!tr5y!tr/X!wo0p+01@Q1]f~!wr9y!wr0x!wr$}f|!wr&{fyfwO4fz!wr4}O2S2Y!uf:Y!uf<|!ufC|!uf'ZQ2B!s4%!uf5|!uf/Z!wX=~!y4>}!tXC}!tX'[Q2B!s4%!tX5}!tX/[!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01Bp+01A!wG%!x+$f}f{O4f~!wJ3!sN$!uX=!sE%!u[A!sJ&!u^%\Q2B!s7+!ua4!s@,!ud&\!w<3!tC'B!tCFB!tC']!t%&B!tC<B!tC/]!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%Fp+01E!w,,Dp!wB'@O4p+01C!w6+!uO'D!uOFE!uO'^!u5&E!uO<E!uO/^!{$4!t%4F!t%'_!sg&F!t%<F!t%/_!vP-L!vP&K!vP<F!vP3E!vP'!sE$I!vP,Hp!ve'D!vP%G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$O1!vG+!s\-J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'Np+01M!uz,Lp!v7'H!uz%K!uz%!th-L!th=M!th'g01`a!#j,&UO1S2`O1S2ag00Q;S2bg00QWS2cg00R3S2dg00R^S2eQ2!s\+!s%$2aO1S2fO1S2gO1S2hO1S2iO2Q1DQ22Q1IQ15O1S2jO2S2kg00S6S2lg00S[S2m!tg$eQ2<Q1Dg00T:S2nQ2aQ22g00T\S2o!sH$2O2S2pQ2iQ2jQ!s:&!sw$qO<g00U6S2rg00UVS2sO1g00VBS2tQ!s3'bS2uQ1>!s3$W@S2v!s3+^S2wg00XBS2x!s;'XmS2yg00YLS2zQ2zg00YlS2{g00ZLS2|!#KG$[7S2}!tk,~g00[ZS30Q!s<&jO2S31O4g00\AS32O7g00\aQ!t6&Q2{O2S33g00]Cf0f2Q2og00^5S34g00^US35O2Q1FQ!s6$_Of0f2O2Q35O3dg00`;!{Y$Bf1O3O4S36i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q2kf0i237__arith!s<$3O4i247liafas!sO%4S37!yC$UjS38p,3memg01b:!tM$>g00abS39g00b!#t?%O2S3:Q2ag01bW!#Wp$1Sp,2spp,1p!#^l%2dsO6g00d3!s[%Q1BQ1BO4S3;O4S3<O3g01ce!sC&3<O3O3flQ1[p+01Tp+01S!|^$!~&$g01dBS3=!sB$O1Q1@p,3ROM!s6,g01TbS3>g01\3S3!}J%O1p+0!|{%T!~r%38!s3$g00NGS3@!u''KO2S3A!s/$3Q19g00MnS3BQ1FQ1;!v1%f0!yQ$l1S3CQ1:O1S3DO3O1S3EQ!sP++01Vf1O1Q!sB%!#x5$i251xpB1125!#9_/V!#39%U!#39;P!#392O!#39&!v?%!#39+R!sU$p+01N!#39$QO6f0Q!vP%V!vP2W!s6$Q3>Q!vF%S!vF%X!sB%!vF-WQ!v3-Q!u_2Y!u_4!uZ1!t?-X!t?2T!t?%Y!sB%!t?-X!t??Z!t?>!vq&Z!vq&Y!vq<T!vq3S!vq'!uu%!vq,Vp!w-'R!vq%UO6f0!uK,Z!uK2W!uK%\p+01[!uK/[!uK?]!uK@!t,-X!t,%!uU$\!t,/\!t,?^!t,<!vP&^!vP&]!vP<X!vP3W!vP'!ua%!vP,Zp!ve'V!vP%!#Ws$!u9+Z!u9%_!tF$!u9/_!u9?a!u9>!sg'`!sg?b!sg:!ux&b!ux&a!ux<\!ux3[!ux'`!u4%!ux+^p!v5'Z!ux%!#Yk$!ts%b!ts?e!ts:g01KnS3!#Ho0aO2S3G!s9$!#u,%!u:&e!u:<`O2O2S3H!u=/_O2S3IO3S3J!#}rAp+01dO2S3K!#sJ$!s6+L!#x6,Q3J!#xm7p+01cO2S3M!sc,!s6$N!sc3V!sc/f0!sU%!v|,bp!w9'^O4S3OO2O7S3P!sj$W!sj'!#qj2!vN%!#qm+Q3!#q]$!s>%4S3Q!sA$Z!s>13S3!#^d$[p+01fQ3J!s>&Q!xM%d!u;$Q3O!sm&!#5K$!s$'i261zpB0126g01ELS3S!wm0d!wm<_!wm%T!wm/^O2S3UO3S3V!wm=3MQ!vn2V!wS<bO2!wP,b!vd%W!s`1!wP0Q3G!wQ3ap!~#']O4S3X!sk%Y!wQ-V!wQ9`O6S3Z!wT-V!w<+`O4S3[!wT'!s>/3S3\!wT,eQ3V!s>+]!wW&c!uB$Q3X!sp+!vU$!{I$`O2S3!|B$bO2S3cO2g00NdS3dQ1UQ2aQ2bQ2cQ2dQ2e!s8%!#F[$1J!#D%$3eQ2lQ!#FI0Q2n!vr$J!#F'%1JO2S3f!#FX$Q2pO<Q2rQ2sO1Q!#E}%Q!#Ex%Q!#Es%Q2w!#DY+yQ2z!s%${Q2|!t6$}!s|,gQ30Q2~O4Q32O7Q33Q36!#D3$!#D#$!#Cv%3ef0!#Ck&!#C`$!uO0!#IL$2iO1S3h!#I4/h!#nf$3!sA$jO2S3k!ug9!uS'Q3hQ3!#Hu&!sX%l!ugd~Q!#H%'!sy%m!ugDk!ug3S3nO4g00`ZS3oQ39Q3:Q1Ug00b^!#E~?S3pQ3;O4!sY&2aQ!s7&S3qO2g01EgS3rQ!#Nh$e!}<>KQ3LQ3HQ3Ip+01W!wG'!xxf!t8%O2S3sg00kJS3tQ3s!vAC1A!tr,!sh'!vS'!vQ'u!tt%p-0!t=$!tz1g00h;S3vQ1>f!tL$wQ!#Ms+hYS3x!u17g00m6S3y!uM9!udFBO2S3zQ30g00jgS3{!s<$3O2S3|!uj&g00mZS3}!ss7f3O6S3~O7Q3CQ2z!w%C3zQ3tQ!t$+S40O8!vq;i274__x1pB0127i284__p!s4%8!va&1!#{S%f0O2f!#TV%1B!v]$4!#=s-7!s+$8f0Q1w!yj+fsO!w`%3i29;!#Ng%_de!#OK$9!wr0!#N_&dSS42Q2sg00e3S43g00e_S44!sD%fHS45!sR$UO2S46Q!s?$Q!s:&!$@y%2S47!s9'QO2S48O3S49O3S4:g00g1S4;O2!y4'O3S4<!y9-g]S4=!vh$!y?$2O2S4>f1Q!s;%!{U&f3Q!sK/3O2S4?f3!sE'O4S4@O4O4!{}+!yr9!x9B!y@%!$$U%2S4Ag01G7S4Bg00lSS4C!sL$g!sO'pO2O3S4D!|W+!yF&!tJ:!{9:!zD:5O6S4E!u#@g00iaS4F!td$|Q4DO3Q3tg01G^S4G!tz&11Q1k!w<%H!tw&!{AK!t$,!uo%sQ4AO3O3S4IQ3tQ!t1,!x^$J!{h+KO8!{j=!{b':4__x!s4%:i2;4__x3!s4$;!{v1!s%%FQ1>f!#hv&!y9$LO3Q1@f4!|/$_!sB+!y0$MO2S4N!#~$$4OO2S4P!sM&2!sM$!#4|$f3O!sp$Q!$/d'Q17!xg%RO2!|z+!}$1:!s+$;!}4,s!#n1+!#A\+fO2S4S!}N,ZfsO6!#68,!}A,!u],!}<&1eR!|s'6Q48O3Q43!s7'8Q46O3Q4;O2!|^/!#8j'!|1%!|L$!|#-T!{{C!zW:40!zZ;4O6S4U!{X\!#6NE4A!yd+VQ4E!#73P!zv3g!zv+W!s|+X!zb9S4Y!ze/!z]%!zO%i2<4__p!s@%<S4Z!x+0!#f|&f0O2S4[f!#g8-!zo%\f4!#7u&!zH%!ze%]!z%B8!s+$<S4^f0Q!#m'$b!$3:-S4_Q1~!s=&!#HI%fkp+01^O6S4`!z4/S4aQ3FQ2mQ1U!s+$!$2N$!#Jk6a!|&%bQ2<f0!t6%cQ4RO2i2=1n!uz$=S4d!{-6!{1'!zv-!#9,%g01HAS4e!s1&j!sT$JO2S4fQ47O3!{U$S4g!{I&!#9#-h!{J74@O4S4i!{E[E!#5TP!#8E'oO2S4jO3O3!z'$!#6T&S4k!#8Rr6O6S4l!tuBAQ30Q4j!tT+m!#8,P4WQ3g!uA&!#7i+n!#7iD!|&-!#7Y&!|$&o!x~31@f3!#7#%0Q4LO!$6C$!|0$f5Q1Df2!#7^$!$?x$Q1_Q4]!y0$Q!#70J!|3'q!#oR&!{w$O2S4rQ1}!|>,!|697!#7A0=Q1:Q3IO2S4sg01f>S4t!#XE,4uO6S4v!|X/g00oFS4w!|`'!$?[-!#Gi&!#8j&eO2S4x!uu$4b!ug%4c!$@J,O!v~%=!#Iv%!vc,!|l;5Q1>Q2fO2S4y!s:'e!s+$fQ46O3S4z!|h&{!|h&S4|!sl4y!su1aO2S4}!su4!sC%`O2S4~O3!}l$S50O3S51O3S52!}o2!#::4!s+-!#Ca&4!#C[%6O2S53O4f2!#:\+!#D65!sS%5O2S54O4S55!#C|Cg00i=S56!#:'T!~b<!$FD'!$F/$57O1S58O2S59O3S5:O3S5;Q3t!sV'!sP&2S5<!#D\&!tGF5<!tG4iO2S5=!#4'&!#K=+5>!#4'D!#3NB4BQ5:!#FK`!#MAF!u?%4O2S5?!v'H5?Q30Q5=!#F='S5@!tn+!xEXI!#>e+!w&/5?O3O3S5A!wjOA!#6>'!wT-BO7O8S5C!#6EPi2>4__x4!s4$>i2?4__x5!s4$?i2@4__x6!s4$@Q!~u6w!#6a'!#G1$!|1$DO2!#?r$!#F},Jf!wC$EO2S5Ff0O2S5GO2S5H!#H6%!sL'!}G$IO!$%G+f5O2Q1Df5f6O2O2S5J!tD,3!#H$-4!sE%KQ1_f5Q5IO2S5L!#8''5LQ1JO!#8B$5M!#8/3!#85<>!s+$?!s+$@f0!#HH-!#8/8Q!#HS-2fZ!#8=$9!#8=/4sQ4uO6O@i2A3Ap2!s=$AQ3SQ3WQ3cQ3dQ2`!#`x2!s8$!#`x%I!~g/N!#a,$5O!#^D9`Q5N!#^;%5NO2!#a&q!sy$!#a#G5O!#a#33nO4Q!#^9'2`!#]^&Q3qO2Q!#]Y-!#gB03MQ3N!#]O+S!#]Of3g!|_$g!u=C1A!tS$J!#]02!#],>Q!#\v+!#M$U!#[_-!#[2>!~<-8S5P!#Z}+4[f1O2Q!#Zl6S5Qf0Q1{!w$+fo!#Zo&!zk&!#Z`3!#=^3zQ49!#Gg45R!#<wE3Q4?O4S5S!#<p1!s2+!#YT_!#9W%9!#9W`!#I+B!#<d$!#X9TW!#G#05T!#G#W!#WZ5f2O3S5UQ!#W%$4]!#FQKS5Vf0Q1y!#5<,4x!y0,Vfo!#VQD!#MM,!#R6;!s+$<Q4^Q!#P;0Q!#Fa0!#88'!~]-`Q1JQ3K!#FJ3T!#FJR!#Ee=!#EQ'}O3Q50O3!{C4!#E;9!#DV$4O2S5W!{7/S5Xf1!{f86Q53O4f3Q54!#b&F!#E#ohQ5!#\j$5Y!#Cc&!#DY+!#CcjY!}2J!#B=b!|[$!#A|+!#AD$!|_V>!s+$?!s+$!#A%6!#@@+f6O3Q!#?u0!#@n$ZQ5LO2Q!#?M~!}O22fV!#?MAB3Ap!s=%BQ3SQ3YQ3bg01LLS5[!uP$R!y2$XO2S5\!s1$P!uy$6g01gO!#<u%d!tL+p!#|B/^p!$1`&N!}+3!|r1g01heS5]!s1%iN!s-&o!#Kp'^Q!#OJ$!#9E4!|~,i!#8ae!#Wb'!#8aZ0!#?2A|!#Xp/!t6/!sw`!{F'!{C%!{AM!z~-UQ1@Q41Q1Df!#h]%!s7$\Q4p!#8sBf0!zL,Q3M!xs$fQ!xk$O5!#8f4Q5PQ!#?D$~!#XM+j!#?DC!#>v9!#60&2Q4?!#>as!#5h$57O2S5_!#>l~!#7565_O3S5`O3S5a!#?0:!#>[XQ!#=f$}!w}0!wR,Qfj!#=f6Q!}q7Q!}l$Q5^!#de+!}X<T!#ui`|!}X$!#kT'5b!u|,b!uzI!yc'FQ1>f0f1O3Q5U!{<5f0Q1Gp+01`Q!%=9%p!$:~$LO2p!$?^$!v</O<Q3Gg01jM!$2t75cO6Q3SQ3ZQ3aQ3dQ2aQ2g!#O%0aQ2g!$-J-!#Zc$dO2S5e!$-BA2gQ5d!#O,&!sX$f!$-Bn!sy%!#LkC5!$1'AgQ!$0{&5d!$/>$5h!uO:!uF$5f!$0k%!$0`d5gQ30Q!$0UD5h!u93O!#Q:$q!#Q=&g!#Q=&O2g01IS!#Q<+!$<\7!#Q>+K!$8\$!sS?O6e!#5t128!sQ+fc!#5t25e!#Pex3~!#4TI!$US%6O2S5iO3S5j!#L[W!s]&!#L[&!#QzH!#Qw'f1!#\V'!tX%k!#l<'!#|x%26!#l$2!#R@'f0Q25!w%=1!%#g/g01JeO2S5l!st$e!#LP-!#Rb0!#r}8!#R;15S!#ILF!#c_c!|v$!{_+!#zZ/!#@fS4l!sd]V!#s\:7O6S5n!#Wm-X!#HlW!#PH%i2C4__p!$'C$C!wd61@Q4\f3!#@j%1!#a{$@Q1Cf7!yK&BQ5Z!#HnM!#rL%!s+$Cf0Q4_Q1~!}q/p!#rD0c!#rF&9!z'4BQ3HO2e!#RG+!#zq0!u>1!z#A4?f4!#o@35WO4S5o!z7^!#xNC!#hT$mQ5i!#z/1!yQ\5nQ!#zjt8O6S5pQ!#z=/!#y]$!#O}Y!z=&!z5=>!$2>-3!#4D$!#yn+6Q4O!s0%8Q1Df3!#V$$q!#hs+Z!$$&$5r!#ZP6!#PKB!za4rQ1}!#5Q-!#z1;!zk+:!#5p53HQ2<!$jo$5sO2S5t!#5p%!#Pl%!#ZO55l!#Z9/X!#Z9E!#EC'51!#E,$!#Z;2}Q!#yA+5u!#Z$-S5v!#JOA5W!#w|$?O4S5w!#YZ|4AQ5`!#qN1!#;]GA!|Mc!#8yE!#xTI5<Q30Q!#Ls'!#KI-!v6V!uV&!v<'!#La+<O3S5xO3S5y!teH!#3y%y!#uO4!#RiR!~,%Q!z;0!zt$4N!#tF$z!{%$kf!$uy+CQ!}[$!#[/'2!~7%5Z!{J%5rf2!{C%!}`E!#SI-!}<1!#@0+2!}C%!#NX0!|h+3H!tD&t!|h0!}F+O>i2D3Ap!#T?$DQ3SQ3[Q3`!#KX&iQ37!#I&0i!#I&'2j!#I&%{!#I&9!$t]$q!#I&k31!#I&I{!#I&Bi!#I&+Q3!%#V$JQ1=!$\v/fQ1^Q4bO!$\[,`O2S5|O3!%B/-!%`<7!y1$}!%Ui%!s3$~O7i2E1a!yg$EQ5[!%$s+aO1!tJ+!tG%!t,=5}Q5~O!za%Ep+01GQ2JfLO6!se,e!se>2!$c%%Q2JO2S60O7!#v5+f!s^A60Q4bQ5|f0Q!$Rs&!#K[+L!sb,f_!#ZR@!xp3!$CD\U!#Y1JAO3S6!yR$!#?a64K!~oN!#pP-@f!#|M$_f0f1O2S62!#K-2!$#W,!$rV$!#K:7!$A=%f0Q2HQ2K!vi04!vi5Q4ZQ!$Ab,c!$Ab-!$A_%c!#=D+lp+01_!~}2!$AYIbO2O2S63!$AY+64!u9&!#=/,4oQ!$:40cO2!$:13!t`5!$:165|O2S65Q!$:+'`O2S66!#>u7!%LE0!$9}+2!#rL$63!wN%64!sM,!#rMB!#>Y35Xf1Q!$6~E!#;4:5>!zaA61!#<Z/!#<,-C!#nJZ!uK34wQ5G!v$$2f!%4_+AQ1Bf4O2S67Q1Df4f!$vR$!#:z%QQ1_f4Q5DO2S68!#EH'68!$$W$!#:^K!s+$?!#:d2!xz,!{T13!y/765Q66!#nT$F2Zi!s<$F!#67+fLO6Q3Qei2G3Ap8!sE$GQ3SQ3\Q3_!#:d&h!#_>3!$fb0iO1S69O2S6:!#_>BhQ69!#_>%!sX%;!#_>n!sy%<!#;#B6:!#_>@h!#=:'69!#=:$6=!uO:!uF$6;!#=:k6<!#=:H6=!#=:Bh!#=:-!$1R+!%YS,!#:C2!%7Q0a!~O$1S6!{m$39!#sE$Lh!%-&$1MH!#59$1Q1BO4i2H1i!|O$H!#`/+C!#;05E!tO,!#;0B!}9,!#Kd1~Q4:!#j/=!#o,8!s<-4?f5!$-~,!s2-!$D~,!sm75Q54!sW1f5!sO05W!t$=!$bZb!#\q-hQ58!#9G$!$AW&S6@!#L<B!#MjH6?O3Q4B!#>=&!$FL&3iO1O2!tN,!s6%O3S6!#mQ'6B!#W5\!#?pH6AO3S6C!#XS:!$b6$!$#k_8!z=667!%Ch'f2!#]s$_!#VM%6!%CT$f7!#Kr'1_!#8['!#@[+5K!#VaV?!#@f+;!%B8%cO1Q2C!%B65c!x|%EO1S6F!|q-FfJf_!$$72a!$1p;!~{-!#>P,!t91b!~v'GO!$251!%fK,!$26C!~89!$PL$gO2S6HQ52!~C'!sM26H!#WE+!$2DC5W!~\253f8!}Z-8!~\L8!$38%8O2!s^1!$n:'!s+%!sL%7O2!sJ0!~jR!#AHZC!#AH:!t6:!#3=D!~5-!$Ku$!$1\`i2I4__x!sL%Ii2J4__x!#`y$JQ!y><!#Bc&!$L+$_!$K#&!#Bp&AQ1B!&5#$!}_'3!&5k$_f7!wv$!$Ki,6O2Q1Df6f7!#C9,1_f4!#K5-!}x&_f6Q1aO2S6I!#CL+I!#CL$4!#CL5!~7O@!s+$I!s+$Jf0!~@4!#W`:!~>02fFfJp+01^O<!~C1!$3T&Q3Rei2K3Ap!ww%KQ3SQ3]Q3^g01X8p+01ep+01dQ3TQ3!#JT$f}!#MA7a!#MA5a!$,C,p!%9J$!tV0!#MA43H!#L~'!#L{EaO!#L{4!tB5!$`-7UO2S6J!#L{+^O2S6K!#L{0g01ZiS6L!%>C%aO1!tn-!#oX$!~2$!yT%3Hf0!yT%0Q5tO2O2g01YR!wg$f1g01kdS6M!sS&4b!#R4$NQ1Df1Q1_Q4bQ5sO2S6OO2S6PO2Q1@Q!sF11JO2S6Q!#PG$Rg01lKS6SQ6NQ6P!sQ3>f0!to$5Q1JO1S6TO2S6U!tb$m4S6VQ6NO1Q2l!|U'D!sY0D!s=&6V!$3c$0O2O1i2L1y!sH$L!sN%S6Wf1f1!#I$$f1O2Q6OQ6Ug01mR!}a7_!t20!s19_!sS&!sz$g01n8!s7%g01n[Q1_!t[&4O2i2M1m!s]$M!wQ&4bQ4b!#J^%4bO2Q5sQ6Tg01o?!#Hl%!t&&<Q2<!tO:2m!%Tr&!zE&!sI'UQ1JQ3fO<OBS6XO<O6f0O4Q!wN$odS6YQ!#<O$Z!z]%Q6FO2S6[Q6YQ2@O1S6\!s?&2AO2S6]g020IS6^!}w&LO2S6_Q4r!sL&!s7%`!s4'G!}<%1L!#3^2S6ag021:S6bQ1JQ1lO2S6c!%+4$!yG&d!sk'l!#K}$1BQ1m!sl3e!sK'!sY$fQ2cg021bS6g!s}%f!{X%000i2N2H!#_Q$NS6hQ!sS$!sd'!s~/!sF$iQ!tg&KO2S6jQ!t\,K!t\,L!t\3k!s|&!tL&K!tL,!tF'l!sH'`!t>1mQ!vq%h!v`&n!#34+hO2Q!vp2j!vp8o!#sV'!#xS62Q2sQ5u!#K?6!$t&4O3S6p!#?a7!#?m14!#>L,!s21!sO&?!s=/!s?/!s+%>!s\0!$<A,!$%&x!#Iw-3iO2S6q!$K[36O2S6r!uz%s!#o^S!t0%6sQ3gO3O!#qK~!#qK$6r!tkH6rQ30!$l6,o!#H&$tO!#q[J4l!#CE;n!s@<p!s@;!#|]99O6!sX<!v@V6q!x,[!y+-6tO3!x80!u19:O6O7!s$+!#~]gi2O4__p!$j7$Oi2P4__p!$j7$P!~I?1@Q5z!#=g$1_Q4NQ!%j$%!#=1$!#`j%!%1}$6uQ4wf6Q4wf7Q4wf8Q4wf!#s1$@Q1Af3!$je$Df!#tZ$O2f:O!%N3'!#DJK!$#>/!s+$O!s+$Pf0!t9+!&7;'!&PL$Df;Q23!#FK'!#Ff$X!sH47O!#cC+!#Do+!sF+!#Od/!#OY1lO!%nD'O!#d2/T!t431z!sE/O!sE4v!sE,!&Oy%!s@'q!s_-3A!s?,!%d6'2FR!vj&+01k!$GK,!#D;';f9p+01gO;!#D=$i2Q6__sat!#wD$Qi2R!s6%!z%%Ri2S!s6%!#Dm$Si2T!s6%!#d6$Ti2U!s6%!#SF$Ui2V7!s6$1!zd%Vi2W5cstr!s5%Wi2X4cstr!s4$Xi2Y3Hx!sA%YO3i2Z2Hx!zP$Z!#?W%!#EM'`O1Q3TQ5sO3eQ6JQ6KO6!$'=6<!$3c=!#9\$o!#8r/3!#8rN!#\/g3|!#\/14A!$#e$6v!#cX'!t3&!#7W@|Q3tQ!s[+!$#[c1C!#P%+1!%5~$_!%,'$O3Q1Af2Q6D!$#:K!#Nh$bO!#Nh&6GfEfI!#Lg>9!#J2'g01]GS6wQ18f0O2S6x!#AZ$6x!#IM%2<f1!|y'!%_k/g!%_k9!ud$=!t2,3HQ!s{-!#Km$f2f1fCf1Q!#Kd,Q!tS%1O2S6yO2S6z!sY$yQ!#Ke${!}D%!s<,!#K[%|Q6SQ6zQ6{!sB-UO2Q6VQ6!xF$!#K7;6W!sS$y!#ln&y!#Jm&Q!#H<-|Q6ZQ6[Q6\Q6]Q6_Q6aQ6cQ6eQ6hQ6iQ6jQ6kQ6lQ6mQ6nQ6o!xW0!#Bi,5w!#AMv!$UL%!$~@IA!#;o+5a!#@v~!#@v-!$Xc+!u@A_Q30!#[r8!tIW|!v6Z3|Q5x!v6-!~Je!#9s$_f0!%A8$6}!%RF$!#SA%6}!#={+6u!#=S%!~i$Q1Df3Q5FO!$2}K!#:%2!|a%;O2!#:3+!#:1%!~{/Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$YO!#d~&!#90'!#8r$O;Q!%kC$!%k6+!s5%K!&>Q13M!&9n7!#yP-!s=,!$/~-!&1s36>!#5U%aO!&-M:!s@%!&+,$6>!#>q&!#=R%B0126f|Q5\Q!$Yy$^e!#d?$!s$'!s@+!%og$!%d~&!%dq16ei2[3HGR!sw$[i2\3_H!t+%\!#V>$n20110!s#$12!s/&i2]1H!sK$]i2^3_H!%Xi$^!sX=!sS'_3_H!s3%_!sSE`2_!t4%`!sR?2!sR$a2M!#wf$ai2b3Hol!s_$bi2c3Hao!s3$c!sl+0!t@;d4Eout!s4$d!sTEe3Ei!%H0$e!sSEf2Lh!s2$f!uoEg2Lp!s2$g!sREh2Lw!s2$h!vCEi3HIN!sS$ii2j4HOUT!s4$j!u5Ek5Hstr!#\3$k!tdEl3HPB!s3$l!sSEm3HHD!s3$m!sSEn3HPV!s3$n!sSEo2HW!s2$o!sREp2HS!s2$p!sREq3Hs!wh%q!w<Er2HC!sR$ri2s2H!#_i$s!w9Et2Z!zw%t!sRC!s+$F!sxEu2Zs!s2$u!sREv2C!zn%v!sREw2C!v+%w!vYEx2C!zn%x!vXEy2Ev!sR$yi2z2H!$%O$zi2{2H!#4_${i2|2v'!s2$|i2}1!sU%}!s+$Hi2~2s!~+%~i302hdpB0130i312p!sP$31i321!t^$3!#5L$Mi332m1!s8$3o").
Qed.

(* [comment removed for export] *)
Lemma RZ_st_strm : forall m1 m w pv hd st st' (o : Z) (n : nat) v,
  RZ m1 m w pv hd st ->
  zsl_scalars DPImg.psegs (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) strm zp S st' ->
  cs_input st' = cs_input st -> cs_out_rev st' = cs_out_rev st ->
  Z.of_nat (length (cs_out_rev st')) + cs_avail_out st' = OLEN0 + AV0 -> 0 <= cs_avail_out st' ->
  0 <= o -> o + Z.of_nat n <= 112 ->
  RZ m1 (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) w pv hd st'.
Proof using HKF HL HRL.
  intros m1 m w pv hd st st' o n v HR Hz' Ein' Eor' Esum' Hao' Ho0 Ho1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  mappedF 6%nat M6. pose proof HM as (_ & _ & _ & _ & HGR).
  unfold RZ.
  split; [apartF 2%nat 6%nat Ap2; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Cw|].
  split; [apartF 3%nat 6%nat Ap3; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Cp|].
  split; [apartF 4%nat 6%nat Ap4; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Ch|].
  split; [exact Hz'|].
  split; [apartF 6%nat 8%nat Ap8; unfold zsl_input in *; rewrite Ein', Ein in *; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Zi|].
  split; [apartF 6%nat 7%nat Ap6; unfold zsl_outA, cs_output in *; rewrite Eor'; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Zo|].
  split; [eapply RZmisc_eqo; [| exact Eor'];
          apply RZmisc_st; rewrite ?length_Z_to_le_bytes; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply HGR; apply M6; lia]|].
  unfold CST. rewrite Eor' in Esum'. rewrite Ein', Eor'. repeat (split; [first [assumption | lia]|]). lia.
Qed.

Lemma BR_st_strm : forall m X (o : Z) (n : nat) v,
  BRm m X -> 0 <= o -> o + Z.of_nat n <= 112 ->
  BRm (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) X.
Proof using HL.
  intros m X o n v HB Ho0 Ho1.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 6%nat A; lia | apartF 5%nat 6%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_prev : forall m X i v,
  BRm m X -> 0 <= i < ws -> BRm (wbytes m (zw (PV + 2 * i)) (Z_to_le_bytes 2 v)) X.
Proof using HL.
  intros m X i v HB Hi.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 3%nat A; lia | apartF 3%nat 5%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_head : forall m X i v,
  BRm m X -> 0 <= i < hs -> BRm (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) X.
Proof using HL.
  intros m X i v HB Hi.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 4%nat A; lia | apartF 4%nat 5%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_frame : forall m X (b : Z) bs,
  BRm m X -> sp - K <= b -> b + Z.of_nat (length bs) <= sp ->
  BRm (wbytes m (zw b) bs) X.
Proof using HL.
  intros m X b bs HB Hb0 Hb1.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; [exact HB | lia | lia | apartF 0%nat 1%nat A; lia | apartF 0%nat 5%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof BRH_d as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6p_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6p_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6p_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply HFS_d; cbn in Hx; unfold ds6p_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_ins_h : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof using HL. scalar_head (dsl_upd_ins_h DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_block_start : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 v)) (set_block_start s v).
Proof. scalar_head (dsl_upd_block_start DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_match_length : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 160)) (Z_to_le_bytes 4 v)) (set_match_length s v).
Proof. scalar_head (dsl_upd_match_length DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_strstart : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof using HL. scalar_head (dsl_upd_strstart DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_lookahead : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof using HL. scalar_head (dsl_upd_lookahead DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_insert : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5932)) (Z_to_le_bytes 4 v)) (set_insert s v).
Proof using HL. scalar_head (dsl_upd_insert DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_prev_length : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 184)) (Z_to_le_bytes 4 v)) (set_prev_length s v).
Proof. scalar_head (dsl_upd_prev_length DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_prev_match : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 164)) (Z_to_le_bytes 4 v)) (set_prev_match s v).
Proof. scalar_head (dsl_upd_prev_match DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_match_available : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 168)) (Z_to_le_bytes 4 v)) (set_match_available s v).
Proof. scalar_head (dsl_upd_match_available DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_sym_next' : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5900)) (Z_to_le_bytes 4 v)) (set_sym_next s v).
Proof using HL. intros m s v HB. apply (BR_st_sym_next DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d HFS_d). exact HB. Qed.
Lemma BR_st_pending' : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (set_pending s v).
Proof using HL. intros m s v HB. apply (BR_st_pending DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d). exact HB. Qed.

Lemma dsR_upd_pending_out : forall m0 S0 p0 s v,
  ds6p_scalars m0 S0 p0 s -> 0 <= S0 -> S0 + ds6p_SIZE <= 2 ^ 64 ->
  ds6p_scalars (wbytes m0 (zw (S0 + 32)) (Z_to_le_bytes 8 (p_pending_buf p0 + v))) S0 p0 (set_pending_out s v).
Proof.
  intros m0 S0 p0 s v H HS0 HS1. unfold ds6p_scalars in *.
  pose proof (fields_write_field DPImg.psegs m0 S0 _ _ ds6p_SIZE 4 32 8%nat (p_pending_buf p0 + v) H eq_refl
                ltac:(vm_compute; reflexivity) ds6p_layout_within HS0 HS1) as H'.
  replace (ds6p_vals (set_pending_out s v) p0 S0) with (list_upd (ds6p_vals s p0 S0) 4 (p_pending_buf p0 + v)) by (destruct s; reflexivity).
  exact H'.
Qed.

Lemma BR_st_pending_out : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 32)) (Z_to_le_bytes 8 (PB + v))) (set_pending_out s v).
Proof. scalar_head dsR_upd_pending_out. Qed.

(* [comment removed for export] *)
Lemma BR_st_fc' : forall m s t i v,
  BRm m s -> 0 <= i < tsize t ->
  BRm (wbytes m (zw (S + toff t + 4 * i)) (Z_to_le_bytes 2 v)) (set_tree_fc s t (arr_set (tree_fc s t) i (wrap16 v))).
Proof using HL. intros m s t i v HB Hi. apply (BR_st_fc DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d HFS_d); assumption. Qed.

Lemma BR_st_pb' : forall m s (a i c : Z),
  BRm m s -> a = PB + i -> 0 <= i < PBL ->
  BRm (wbytes m (zw a) (Z_to_le_bytes 1 c)) (set_pending_buf s (arr_set (ds_pending_buf s) i (wrap8 c))).
Proof using HL. intros m s a i c HB Ha Hi. apply (BR_st_pb DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d); assumption. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac di_scalar BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply RZ_st_S; [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3 ] ].

(* [comment removed for export] *)
Lemma DI_st_ins_h : forall m1 m X v a, DI m1 m X -> a = S + 128 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_ins_h X v).
Proof using HKF HL HRL. di_scalar BR_st_ins_h. Qed.
Lemma DI_st_block_start : forall m1 m X v a, DI m1 m X -> a = S + 152 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_block_start X v).
Proof. di_scalar BR_st_block_start. Qed.
Lemma DI_st_match_length : forall m1 m X v a, DI m1 m X -> a = S + 160 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_match_length X v).
Proof. di_scalar BR_st_match_length. Qed.
Lemma DI_st_strstart : forall m1 m X v a, DI m1 m X -> a = S + 172 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_strstart X v).
Proof using HKF HL HRL. di_scalar BR_st_strstart. Qed.
Lemma DI_st_lookahead : forall m1 m X v a, DI m1 m X -> a = S + 180 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_lookahead X v).
Proof using HKF HL HRL. di_scalar BR_st_lookahead. Qed.
Lemma DI_st_insert : forall m1 m X v a, DI m1 m X -> a = S + 5932 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_insert X v).
Proof using HKF HL HRL. di_scalar BR_st_insert. Qed.
Lemma DI_st_prev_length : forall m1 m X v a, DI m1 m X -> a = S + 184 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_prev_length X v).
Proof. di_scalar BR_st_prev_length. Qed.
Lemma DI_st_prev_match : forall m1 m X v a, DI m1 m X -> a = S + 164 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_prev_match X v).
Proof. di_scalar BR_st_prev_match. Qed.
Lemma DI_st_match_available : forall m1 m X v a, DI m1 m X -> a = S + 168 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_match_available X v).
Proof. di_scalar BR_st_match_available. Qed.
Lemma DI_st_sym_next : forall m1 m X v a, DI m1 m X -> a = S + 5900 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_sym_next X v).
Proof using HKF HL HRL. di_scalar BR_st_sym_next'. Qed.
Lemma DI_st_pending : forall m1 m X v a, DI m1 m X -> a = S + 40 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof using HKF HL HRL. di_scalar BR_st_pending'. Qed.
Lemma DI_st_pending_out' : forall m1 m X v a, DI m1 m X -> a = S + 32 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (PB + v))) (set_pending_out X v).
Proof. di_scalar BR_st_pending_out. Qed.
Lemma DI_st_pending_out : forall m1 m X v a pv, DI m1 m X -> a = S + 32 -> pv = PB + v ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 pv)) (set_pending_out X v).
Proof. intros m1 m X v a pv HDI Ha ->. apply DI_st_pending_out'; assumption. Qed.

Lemma DI_st_pb : forall m1 m X a i c c', DI m1 m X -> a = PB + i -> 0 <= i < PBL -> c' mod 2 ^ 8 = c mod 2 ^ 8 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 1 c)) (set_pending_buf X (arr_set (ds_pending_buf X) i (wrap8 c'))).
Proof using HKF HL HRL.
  intros m1 m X a i c c' (HB & HR & HS3) Ha Hi Ec.
  rewrite (Z_to_le_bytes_mod_eq 1 c c') by (change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8); symmetry; exact Ec).
  split; [apply BR_st_pb'; assumption|].
  split; [dsred; subst a; eapply RZ_st_PB; [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3].
Qed.

Lemma DI_st_fc : forall m1 m X a t i v v', DI m1 m X -> a = S + toff t + 4 * i -> 0 <= i < tsize t -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v'))).
Proof using HKF HL HRL.
  intros m1 m X a t i v v' (HB & HR & HS3) Ha Hi Ev.
  rewrite (Z_to_le_bytes_mod_eq 2 v v') by (change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); symmetry; exact Ev).
  subst a. pose proof (toff_tsize t) as Ht.
  split; [apply BR_st_fc'; assumption|].
  split; [| destruct t; dsred; exact HS3].
  replace (ds_window (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v')))) with (ds_window X) by (destruct t; reflexivity).
  replace (ds_prev (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v')))) with (ds_prev X) by (destruct t; reflexivity).
  replace (ds_head (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v')))) with (ds_head X) by (destruct t; reflexivity).
  replace (ds_strm (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v')))) with (ds_strm X) by (destruct t; reflexivity).
  eapply RZ_st_S; [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia].
Qed.

Lemma DI_st_prev : forall m1 m X a i v v', DI m1 m X -> a = PV + 2 * i -> 0 <= i < ws -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_prev X (arr_set (ds_prev X) i v')).
Proof using HKF HL HRL.
  intros m1 m X a i v v' (HB & HR & HS3) -> Hi Ev.
  split; [apply BR_st_prev; assumption|].
  split; [dsred; apply RZ_st_prev; assumption | dsred; exact HS3].
Qed.

Lemma DI_st_head : forall m1 m X a i v v', DI m1 m X -> a = HD + 2 * i -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_head X (arr_set (ds_head X) i v')).
Proof using HKF HL HRL.
  intros m1 m X a i v v' (HB & HR & HS3) -> Hi Ev.
  split; [apply BR_st_head; assumption|].
  split; [dsred; apply RZ_st_head; assumption | dsred; exact HS3].
Qed.

Lemma DI_st_frame : forall m1 m X (a : Z) bs, DI m1 m X -> sp - K <= a -> a + Z.of_nat (length bs) <= sp - FR ->
  DI m1 (wbytes m (zw a) bs) X.
Proof using HKF HL HRL.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  split; [apply BR_st_frame; [exact HB | lia | lia]|].
  split; [apply RZ_st_frame; assumption | exact HS3].
Qed.

Lemma BR_set_strm' : forall m X c, BRm m X -> BRm m (set_strm X c).
Proof using . intros m X c H. exact H. Qed.

(* [comment removed for export] *)
Lemma DI_st_strm : forall m1 m X st' (o : Z) (n : nat) v,
  DI m1 m X ->
  zsl_scalars DPImg.psegs (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) strm zp S st' ->
  cs_input st' = cs_input (ds_strm X) -> cs_out_rev st' = cs_out_rev (ds_strm X) ->
  Z.of_nat (length (cs_out_rev st')) + cs_avail_out st' = OLEN0 + AV0 -> 0 <= cs_avail_out st' ->
  0 <= o -> o + Z.of_nat n <= 112 ->
  DI m1 (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) (set_strm X st').
Proof using HKF HL HRL.
  intros m1 m X st' o n v (HB & HR & HS3) Hz Ein Eor Esum Hao Ho0 Ho1.
  split; [apply BR_set_strm'; apply BR_st_strm; [exact HB | lia | lia]|].
  split; [dsred; eapply RZ_st_strm; eassumption | dsred; exact HS3].
Qed.


(* [comment removed for export] *)
Lemma DI_eqst : forall m1 m s1 s2, DI m1 m s1 -> s1 = s2 -> DI m1 m s2.
Proof using . intros m1 m s1 s2 H <-. exact H. Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Glue.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp K FR.
Local Abbreviation DI := (DI ROM mem S p zp ds sp K FR).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (Fd S p zp ds sp K) mem S p PBL).   (* [comment removed for export] *)
Local Abbreviation Fd := (Fd S p zp ds sp K).
Local Abbreviation GD := (GD S p zp ds sp K FR).
Local Abbreviation GDo := (GDo S p zp ds sp K FR).
Local Abbreviation RZ := (RZ ROM mem S p zp ds sp K FR).
Local Abbreviation RZmisc := (RZmisc ROM mem S p zp ds sp K FR).
Local Abbreviation CST := (CST ds).

Let HL : ZRH6p K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Let HKF : 0 <= FR <= K := dsh_K _ _ _ _ _ _ _ _ _ _ _ HH.

Let GDI : forall x, in_franges GD x -> IMG6P_LO <= x < IMG6P_HI -> False := GD_img _ _ _ _ _ _ _ _ _ _ _ HH.
Let GDoI : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> IMG6P_LO <= x < IMG6P_HI -> False
  := GDo_img _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, dsl_SIZE, zsl_SIZE in H.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma RZ_agree : forall m1 m m' w pv hd st (Fc : franges),
  RZ m1 m w pv hd st -> agree_out Fc m m' ->
  (forall x, in_franges Fc x -> in_franges (GDo st) x) ->
  (forall x : word, in_franges Fc (bv_unsigned x) -> m x <> None) ->
  disj_franges Fc W (2 * ws) -> disj_franges Fc PV (2 * ws) -> disj_franges Fc HD (2 * hs) ->
  disj_franges Fc strm 112 -> disj_franges Fc INP ILEN -> disj_franges Fc OUTB (OLEN0 + AV0) ->
  (forall x, m x <> None -> m' x <> None) ->
  RZ m1 m' w pv hd st.
Proof using GDoI HRL.
  intros m1 m m' w pv hd st Fc HR Hag HG HM DW DP DH DS DI DO HGR'.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [eapply cells_agree_out; [exact Hag | rewrite Lw; intros x Hx; apply DW; lia | cbn; lia | lia | rewrite Lw; lia | exact Cw]|].
  split; [eapply cells_agree_out; [exact Hag | rewrite Lp; exact DP | cbn; lia | lia | rewrite Lp; lia | exact Cp]|].
  split; [eapply cells_agree_out; [exact Hag | rewrite Lh; exact DH | cbn; lia | lia | rewrite Lh; lia | exact Ch]|].
  split; [eapply zsl_scalars_agree; [exact Zs | exact Hag | unfold zsl_SIZE; exact DS | lia | unfold zsl_SIZE; lia]|].
  split; [eapply zsl_input_agree; [exact Zi | exact Hag | rewrite Ein; exact DI | lia | rewrite Ein; lia]|].
  split.
  { unfold zsl_outA in *. eapply cells_agree_out; [exact Hag | intros x Hx; apply DO; lia | cbn; lia | lia | lia | exact Zo]. }
  split; [| exact HC].
  unfold RZmisc. split; [split; [exact (trees_rod_clear_agree R6p Fc m m' (proj1 HRC) Hag HM) | exact (got_agree Fc m m' (proj2 HRC) Hag HM)]|].
  split; [exact (rom_agree ROM Fc m m' HRL HRD Hag ltac:(intros x Hx; exact (GDoI st x (HG x Hx) ltac:(lia))))|].
  split; [eapply agree_out_trans; [exact HAG | eapply agree_out_weaken; [exact Hag | exact HG]]|].
  split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
  intros x Hx. apply HGR'. apply HGR. exact Hx.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition Fbits : franges := [(S, ds6p_SIZE); (PB, PBL)].

Lemma call_bits : forall regs m1 m X (ra' : word),
  DI m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_flush_bits X) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_flush_bits) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (tr_flush_bits X)
    /\ (forall r : reg, reg_in r FB_CLOB = false -> getr R r = getr regs r)
    /\ agree_out Fbits m m'.
Proof using GDoI HRL TFBITS.
  intros regs m1 m X ra' HDI Hret HBI Hroom P10 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  assert (HLc : BRH Fbits S p PBL).
  { pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (Ap1 & Ap2 & Ap3 & _). unfold BRH, Fbits.
    split; [exact Ap1|]. split; [exact Ap2|]. split; [exact Ap3|]. unfold ds6p_SIZE, dsl_SIZE.
    split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|].
    apply sub_franges_later; apply sub_franges_here; lia. }
  destruct (TFBITS Fbits m m S p PBL X ra' regs HLc Hret (BR_self DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc _ Fbits _ _ _ _ _ _ HB) HBI Hroom P10 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6P_TR_FLUSH_BITS in Hms. symex_pc_lit_in Hms.
  destruct (BR_back DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd Fbits mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Fbits. intros x [Hx|[Hx|[]]]; cbn in Hx; apply in_Fd; unfold ds6p_SIZE, dsl_SIZE in Hx; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|]. split; [| split; [exact Hfr | exact Hag]].
  pose proof (tr_flush_bits_nobits X) as En. unfold ds_nobits, ds_sizes in En.
  injection En as Ew Ep Eh Est Esz1 Esz2 Esz3 _ _.
  split; [exact HB2|]. split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
  rewrite Ew, Ep, Eh, Est.
  eapply (RZ_agree m1 m m' _ _ _ _ Fbits HR Hag); try exact HGR'.
  - unfold Fbits. intros x [Hx|[Hx|[]]]; cbn in Hx; apply in_GDo; unfold ds6p_SIZE, dsl_SIZE in Hx; lia.
  - unfold Fbits. intros x [Hx|[Hx|[]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx].
  - apartF 1%nat 2%nat Ap12. apartF 2%nat 5%nat Ap25. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 3%nat Ap13. apartF 3%nat 5%nat Ap35. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 4%nat Ap14. apartF 4%nat 5%nat Ap45. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 6%nat Ap16. apartF 5%nat 6%nat Ap56. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 8%nat Ap18. apartF 5%nat 8%nat Ap58. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 7%nat Ap17. apartF 5%nat 7%nat Ap57. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fbytes_nth_mod : forall f k a j, (j < k)%nat -> bnth (fbytes f a k) j = (f (a + Z.of_nat j)) mod 2 ^ 8.
Proof using .
  induction k as [|k IH]; intros a j Hj; [lia|].
  destruct j as [|j].
  - cbn [fbytes bnth nth]. unfold bnth. cbn [nth]. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    change (2 ^ Z.of_N 8) with (2 ^ 8). rewrite Z.add_0_r. reflexivity.
  - cbn [fbytes]. unfold bnth. cbn [nth]. fold (bnth (fbytes f (a + 1) k) j).
    rewrite IH by lia. f_equal. f_equal. lia.
Qed.

Lemma cs_output_emit : forall st l, cs_output (cs_emit st l) = cs_output st ++ l.
Proof using .
  intros st l. unfold cs_output, cs_emit. destruct st; cbn -[rev_append].
  rewrite !List.rev_append_rev, !app_nil_r, rev_app_distr, rev_involutive. reflexivity.
Qed.

Lemma length_cs_output : forall st, length (cs_output st) = length (cs_out_rev st).
Proof. intros st. unfold cs_output. rewrite List.rev_append_rev, app_nil_r, length_rev. reflexivity. Qed.

(* [comment removed for export] *)
Lemma DI_out_write : forall m1 m X bs,
  DI m1 m X ->
  Z.of_nat (length bs) <= cs_avail_out (ds_strm X) ->
  let st := ds_strm X in
  let M' := wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev st)))) bs in
  BRm M' X
  /\ cells DPImg.psegs M' W 1 1 (arr_len (ds_window X)) (arr_get (ds_window X))
  /\ cells DPImg.psegs M' PV 2 2 (arr_len (ds_prev X)) (arr_get (ds_prev X))
  /\ cells DPImg.psegs M' HD 2 2 (arr_len (ds_head X)) (arr_get (ds_head X))
  /\ zsl_scalars DPImg.psegs M' strm zp S st /\ zsl_input DPImg.psegs M' zp st /\ zsl_outA M' zp st
  /\ (forall st', Z.of_nat (length (cs_out_rev st')) = Z.of_nat (length (cs_out_rev st)) + Z.of_nat (length bs) -> RZmisc m1 M' st')
  /\ RZmisc M' M' st.
Proof using HL HRL.
  intros m1 m X bs (HB & HR & HS3) Hlen.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HM as (HRC & HRD & HAG & MF & HGR). mappedF 7%nat M7.
  set (olen := Z.of_nat (length (cs_out_rev (ds_strm X)))) in *. cbv zeta.
  split.
  { apply (BR_st_far _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | lia | lia | apartF 1%nat 7%nat A; lia | apartF 5%nat 7%nat A; lia | intros x Hx; apply in_Fd; lia]. }
  split; [apartF 2%nat 7%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 3%nat 7%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 4%nat 7%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 6%nat 7%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 7%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
  split.
  { intros st' Eol'.
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); [ | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply HGR; apply M7; lia].
    eapply RZmisc_mono; [exact HM | lia]. }
  unfold RZmisc.
  split; [split; [apply (trees_rod_clear_wr R6p _ _ (proj1 HRC)) | apply (rom_clear_wr _ _ _ _ (proj2 HRC))];
         (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply HGR; apply M7; lia | lia | lia])|].
  split.
  { refine (rom_agree ROM [(OUTB + olen, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [apply agree_out_refl|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* [comment removed for export] *)
Lemma DI_out_self : forall m1 m X bs,
  DI m1 m X ->
  Z.of_nat (length bs) <= cs_avail_out (ds_strm X) ->
  let M' := wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) bs in
  DI M' M' X.
Proof using HL HRL.
  intros m1 m X bs HDI Hlen. pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & HC) & HS3).
  destruct (DI_out_write m1 m X bs HDI Hlen) as (HB & Cw & Cp & Ch & Zs & Zi & Zo & _ & HMs). cbv zeta.
  split; [exact HB|]. split; [| exact HS3]. unfold RZ.
  repeat (split; [assumption|]). exact HC.
Qed.

Lemma fp_finish : forall m1 m X (n : nat) (vtot : Z),
  DI m1 m X ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let l := arr_slice (ds_pending_buf X) (ds_pending_out X) len in
  let M0 := wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 vtot) in
  let M4 := wbytes M3 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  let M6 := if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5 in
  0 < len -> len <= cs_avail_out (ds_strm X) -> len <= ds_pending X -> 0 <= ds_pending_out X -> ds_pending_out X + len <= PBL ->
  0 <= cs_total_out (ds_strm X) -> vtot mod 2 ^ 64 = (cs_total_out (ds_strm X) + len) mod 2 ^ 64 ->
  DI m1 M6 (fp_tail X len).
Proof using HL HRL HWF.
  intros m1 m X n vtot HDI len olen l M0 M1 M2 M3 M4 M5 M6 Hlen0 Hla Hlp Hpo0 Hpo1 Htot Evt.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  assert (Hl : Z.of_nat (length l) = len) by (subst l; unfold arr_slice; rewrite arr_slice_nat_length; lia).
  (* [comment removed for export] *)
  set (st' := cs_emit (ds_strm X) l).
  assert (Eol' : Z.of_nat (length (cs_out_rev st')) = olen + len).
  { subst st' olen. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev. lia. }
  destruct (DI_out_write m1 m X (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n) HDI
              ltac:(rewrite fbytes_length; fold len; lia)) as (HB0 & Cw0 & Cp0 & Ch0 & Zs0 & Zi0 & Zo0 & HMf & _).
  fold olen M0 in HB0, Cw0, Cp0, Ch0, Zs0, Zi0, Zo0, HMf.
  pose proof (HMf st' ltac:(rewrite Eol', fbytes_length; fold len; lia)) as HM0. clear HMf.
  (* [comment removed for export] *)
  pose proof (memcpy_dst_cells' m (OUTB + olen) (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n)) as Cnew0. fold M0 in Cnew0.
  (* [comment removed for export] *)
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit DPImg.psegs M0 strm zp S (ds_strm X) l Zs0 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB0 | lia | cbn; lia]).
  assert (HM1 : RZmisc m1 M1 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (zsl_upd_avail_out DPImg.psegs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : RZmisc m1 M2 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out DPImg.psegs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : RZmisc m1 M3 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (BR_st_pending_out _ _ _ _ _ _ _ _ _ _ _ HH M3 X (ds_pending_out X + len) HB3) as HB4.
  replace (PB + (ds_pending_out X + len)) with (PB + ds_pending_out X + len) in HB4 by lia. change (wbytes M3 _ _) with M4 in HB4.
  assert (Zs4 : zsl_scalars DPImg.psegs M4 strm zp S (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)))).
  { apartF 1%nat 6%nat A. apply zsl_scalars_frame; rewrite ?length_Z_to_le_bytes; unfold zsl_SIZE; first [exact Zs3 | lia | cbn; lia]. }
  assert (HM4 : RZmisc m1 M4 st').
  { pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB3) as (_ & _ & _ & _ & _ & MS3 & _ & _).
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM3 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply MS3; unfold ds6p_SIZE, dsl_SIZE; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (BR_st_pending' _ _ _ _ _ _ _ _ _ _ _ HH M4 _ (ds_pending X - len) HB4) as HB5. change (wbytes M4 _ _) with M5 in HB5.
  assert (Zs5 : zsl_scalars DPImg.psegs M5 strm zp S (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)))).
  { apartF 1%nat 6%nat A. apply zsl_scalars_frame; rewrite ?length_Z_to_le_bytes; unfold zsl_SIZE; first [exact Zs4 | lia | cbn; lia]. }
  assert (HM5 : RZmisc m1 M5 st').
  { pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB4) as (_ & _ & _ & _ & _ & MS4 & _ & _).
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM4 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply MS4; unfold ds6p_SIZE, dsl_SIZE; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells DPImg.psegs M0 P (Z.of_nat w) w nn f -> cells DPImg.psegs M5 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartF 1%nat 2%nat Ap12. apartF 1%nat 3%nat Ap13. apartF 1%nat 4%nat Ap14. apartF 1%nat 8%nat Ap18.
    apartF 2%nat 6%nat Ap26. apartF 3%nat 6%nat Ap36. apartF 4%nat 6%nat Ap46. apartF 6%nat 8%nat Ap68.
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 5 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof HC as HC'. pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'. pose proof Zi0 as Zi0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'. unfold zsl_input in Zi0'. rewrite Ein in Zi0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw5.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp5.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; left; auto) Ch0') as Ch5.
  pose proof (OTH INP ILEN _ 1%nat ltac:(lia) ltac:(right; right; right; auto) Zi0') as Zi5.
  (* [comment removed for export] *)
  assert (Zo5 : cells DPImg.psegs M5 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells DPImg.psegs M0 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite cs_output_emit. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite length_cs_output; lia). apply Zo0. lia.
      - rewrite app_nth2 by (rewrite length_cs_output; lia). rewrite length_cs_output.
        specialize (Cnew0 ltac:(lia) ltac:(rewrite fbytes_length; fold len; lia) (i - olen) ltac:(rewrite fbytes_length; fold len; lia)).
        cbn beta in Cnew0. rewrite fbytes_nth_mod in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (ds_pending_out X + Z.of_nat (Z.to_nat (i - olen))) with (ds_pending_out X + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cell_mod DPImg.psegs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 1%nat 7%nat Ap17. apartF 6%nat 7%nat Ap67.
    do 5 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  (* [comment removed for export] *)
  assert (HD5 : DI m1 M5 (set_pending (set_strm (set_pending_out X (ds_pending_out X + len))
                                         (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len))))
                               (ds_pending X - len))).
  { split; [exact HB5|]. split; [| dsred; exact HS3]. dsred. unfold RZ.
    rewrite Lw, Lp, Lh. split; [exact Cw5|]. split; [exact Cp5|]. split; [exact Ch5|]. split; [exact Zs5|].
    split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi5|].
    split; [unfold zsl_outA; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
              by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo5|].
    split; [eapply RZmisc_eqo; [exact HM5 | subst st'; dsred; reflexivity]|].
    unfold CST. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
    repeat split; try assumption; lia. }
  unfold fp_tail. cbv zeta. subst M6.
  destruct (ds_pending X - len =? 0).
  - replace PB with (PB + 0) by lia. eapply DI_eqst; [apply (DI_st_pending_out' _ _ _ _ _ _ _ _ _ _ _ HH); [exact HD5 | reflexivity]|].
    dsred. reflexivity.
  - eapply DI_eqst; [exact HD5|]. dsred. reflexivity.
Qed.


(* [comment removed for export] *)
Lemma call_mc : forall regs m1 m X (n : nat) (ra' : word),
  DI m1 m X -> ret_ok ra' ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> len <= cs_avail_out (ds_strm X) ->
  getr regs 1 = ra' -> getr regs 10 = zw (OUTB + olen) -> getr regs 11 = zw (PB + ds_pending_out X) -> getr regs 12 = zw len ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
           (mkst R ra' (wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n)) s6p_rom)
    /\ getr R 10 = zw (OUTB + olen)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HWF MEMCPY.
  intros regs m1 m X n ra' HDI Hret len olen Hpo0 Hpo1 Hla P1 P10 P11 P12.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs. mappedF 7%nat M7. apartF 5%nat 7%nat Ap57.
  destruct (MEMCPY m regs (OUTB + olen) (PB + ds_pending_out X) n (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n) ra'
              ltac:(apply (cells_rdn DPImg.psegs m PB PBL); [exact Hpb | lia | fold len; lia | lia | lia])
              ltac:(lia) ltac:(fold len; lia) ltac:(lia) ltac:(fold len; lia) ltac:(fold len; lia)
              ltac:(intros x Hx; apply HGR; apply M7; fold len in Hx; lia) Hret P1 P10 P11 P12)
    as (R & Hms & R10 & Hfr). symex_pc_lit_in Hms.
  exists R. split; [exact Hms|]. split; [exact R10 | exact Hfr].
Qed.

(* [comment removed for export] *)
Lemma DI_init : DI mem mem ds.
Proof using HL HWF.
  pose proof (dsh_zr _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsc & Har & Hlens & HwA & HpA & HhA & HbA & Hzs & Hzi & Hzo).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  mappedF 0%nat M0. mappedF 1%nat M1. mappedF 5%nat M5.
  split.
  { apply (BR_init DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc _ mem S p PBL ds Hsc Har Hlens HbA (wf_blen _ HWF)); [exact M1 | exact M5]. }
  split; [| repeat split; reflexivity].
  unfold RZ. split; [exact HwA|]. split; [exact HpA|]. split; [exact HhA|]. split; [exact Hzs|]. split; [exact Hzi|]. split; [exact Hzo|].
  split.
  { unfold RZmisc. split; [exact (zrh_rod _ _ _ _ _ _ _ HL)|]. split; [exact (dsh_rom _ _ _ _ _ _ _ _ _ _ _ HH)|].
    split; [apply agree_out_refl|]. split; [exact M0 | intros x Hx; exact Hx]. }
  unfold CST. pose proof (wf_ao _ HWF).
  repeat split; first [exact (wf_wlen _ HWF) | exact (wf_plen _ HWF) | exact (wf_hlen _ HWF) | reflexivity | lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma DI_st_top : forall m X (a : Z) bs,
  DI m m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HKF HL HRL.
  intros m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [split; [apply (trees_rod_clear_wr R6p _ _ (proj1 HRC)) | apply (rom_clear_wr _ _ _ _ (proj2 HRC))]; (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [apply agree_out_refl|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* [comment removed for export] *)
Lemma top_keep : forall m1 m X a (w : nat) v,
  DI m1 m X -> cell DPImg.psegs m1 a w v -> sp - FR <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m a w v.
Proof using HKF.
  intros m1 m X a w v (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _) Hc Ha0 Ha1.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  apply (cell_agree_out DPImg.psegs (GDo (ds_strm X)) m1 m a w v HAG); [| lia | lia | exact Hc].
  intros x Hx Hin. exact (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH _ x Hin ltac:(lia) ltac:(lia)).
Qed.

End Glue.
End FXG.
