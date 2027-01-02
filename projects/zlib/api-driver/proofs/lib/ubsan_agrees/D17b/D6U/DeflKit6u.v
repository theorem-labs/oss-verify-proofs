                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u DeflBlkApi6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflKit6u () := KReplay.lz_vm "#$I5I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees2E16MemRel:in_frangesC<!soU4D17b3D6U9DeflKit6u3FXG4Walk2GD!sys<region_facts!v5,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3powK!w1?2!sD=8positive!sKI3!sKG1!t[@1!u>=add!uw>t!yGZ8DSLayout8p_window!tP=mulC:!t4U8ZlibSpec6zmodel<DeflateState9ds_w_size!u7c6p_prev!smfhead!u_t<ds_hash!ubh=p_pending_buf!tzt>ds_lit_buf!w`jstrm!sm[Z!sm'zp_out!z^<6of_natC!#3G09Datatypes6length!vLt:cs_out_rev!t&t7ds!vZ%!zMtcs_avail!vq$!w`b5zp_in!trg6ZIface7arr_len!umt8cs_inpu!y<3!#9]%no!yu=3sub!#;@r8apart_ijK!zs;3nat!#9&-!sE72C4!u&&9micromega;ZifyClasses;rew_iff!z`$!un2Peano2lt!siB5mkrelI!tU@!#=634Znat5Nat2Z6inj_ltK!w<72eq!#;>4!sb-9is_nonneg!wb<>pow_po!sN'!#?&74True!#?'=:pow!sf9!u^,:comparison!sp>7!sL%e!w|<4list01I!w:5:ZM!wE,!s|$!y|$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1I!|{;0!tZA=!tZ0C!yQ<4find!#91Y:FillWinMem5apar!#76,5Lists7ListDef3nth!v#=prod!#MBX3D6S@DeflBlkApi6_free:zr_!#KR$sK!tBA1!~:B2K!~:M2!zBD5Psatz06!sOK!tLO1!#3@?3!sD@2!#3@E8!sJF6!}_E3!sIE4!sIE2!~MI3!xL<6option!so8!t:25!uoF!sJG3!sJF!wOG7!~n9or!#9S3!s@%5False00I45stdpp9bitvector;definitions2bv!#48-!#R13N02I!vkC0!#Dhm3arrI!#Ddr5cstrm00!t#t=d!s3%_state00!#ZKsRZ!#7GY7BitsLib2BR!wdW!tc+6Segs6u8s6u_seg!#\}tFd!#^i`5cells!#L&rge!#Mkc;zsl_scalars!src9zsl!#Lf%!x;_<!#;w,u:zsl_outA6u!xCs6RZmisc!s}s3CSTC8!szU7CatExec6wbyte!wS[:SymEx2Expr2zw!#Lx73and01!{6aA!{6$_write_other!#;:H!#GSE7!spD!#?f%5!sOK7!{?cA!|3-_frame!sxc8zsl_SIZE!#Ux78eq_ind_r!sD86!sD%!#]8<to_nat!#dst!#\p$p!#Zh[!#8<&6BR!#[V^!#a#&;d!#4id!sr':dsl_array!#7Kg9TreeM!s0$tree_len!tqd9dsl_pendA!}qa9!s7$!wG^!sn&6mapped!uMc8d!{p'!#7-q9!#8,$_st!#9/sin_GDo!v]a;sub!#v<z3GDoC!#Gw?;bv_unsigned!#=Cl5rod6u!#4G<moduloC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!#;]$!#Ayqse!y5t8!|#%_i!#W{59SatDivModCZ_mod!#aA%!#bX&!#L2:3fs!}dX!#V~73ZRF!t8=snd!#<F5!#U-:3!#@x^D!#p9$_!xO1!u]_Slow6_1!u]$;cells16_set!#>hJ!#U3>3Pol!#|FA3!z\n;!#n[%!z`$!td5!#jU-7!#k@%!sMB9and_morph!#?[8!#l&$fl!smB6mkapp!#l|B3inj!sI68ZifyInst7Inj_Z_Z!#m$Dapp!sK+!#`D$4List:rev_append!}ws:!#90%eqoC;!t%l2DI!stoFd!stoRZ!#D]tds!$'r&!#zNvp!#{Ozhea!vyo!#Pt&!sxm3CST!suoGD!{Mo!$5}/!s~n;BR_st!#N<%!s}m!#{b'!#A<_:TreesRod6uAtrees_rod_clear6u!#B>l;got6u!s~%!#HFZ!tx'B!tv2_wr!uyk3R6u!#9Y75proj!#VxZ7RomRead<wr_ok_!#Xt_!sr':!sr%refl!tdcrom!vg,!us<2!{xorom!sH%6u!#KR`@!s7$_out!vua!su&>!su,!vx^!tj'!#M>,_here!|]m7zrh_img!#EIZ3DS68ds6!#Qu$!u\`=!#JR%!wE&!#G{VStoreOk<!si%_grows".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
Lemma memcpy_dst_cells6u : forall (m : word -> option byte) (dst : Z) (bs : list byte),
  0 <= dst -> dst + Z.of_nat (length bs) <= 2 ^ 64 ->
  cells s6u_segs (wbytes m (zw dst) bs) dst 1 1 (Z.of_nat (length bs)) (fun i => bnth bs (Z.to_nat i)).
Proof. exact (memcpy_dst_cells s6u_segs). Qed.

(* [comment removed for export] *)
Lemma rom_agree6u : forall (ROM : (word -> option byte) -> Prop) F m m',
  rom_local6u ROM -> ROM m -> agree_out F m m' -> (forall x, in_franges F x -> IMG6U_LO <= x < IMG6U_HI -> False) -> ROM m'.
Proof.
  intros ROM F m m' HL Hc Hag HF. apply (proj1 HL m m' Hc). intros x Hx. apply Hag. intros Hin. exact (HF _ Hin Hx).
Qed.

(* [comment removed for export] *)
Lemma got_agree6u : forall F m m',
  got6u_clear m -> agree_out F m m' -> (forall x : word, in_franges F (bv_unsigned x) -> m x <> None) -> got6u_clear m'.
Proof. intros F m m' Hc Hag HF. unfold got6u_clear in *. eapply rom_clear_agree; eassumption. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record DKH (ROM : (word -> option byte) -> Prop) (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
           (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z) : Prop := {
  dsh_L : ZRH6u K mem S sp p zp ds;
  dsh_ret : ret_ok ra;
  dsh_zr : ZR6u mem S p zp ds;
  dsh_flush : 0 <= flush <= 5;
  dsh_wf : DWF ds;
  dsh_rom : ROM mem;
  dsh_roml : rom_local6u ROM;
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

Let HL : ZRH6u K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Let HKF : 0 <= FR <= K := dsh_K _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Definition Fd : franges := ZRF K S sp p zp ds.
(* [comment removed for export] *)
Definition GD : franges := (sp - K, K - FR) :: tl Fd.
(* [comment removed for export] *)
Definition GDo (st : cstrm) : franges :=
  [(sp - K, K - FR); (S, ds6_SIZE); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (PB, PBL); (strm, zsl_SIZE);
   (OUTB, Z.of_nat (length (cs_out_rev st)))].

Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc Fd mem S p PBL).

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
Proof.
  pose proof (zrh_sp _ _ _ _ _ _ _ HL) as Hsp. pose proof (zrh_W _ _ _ _ _ _ _ HL) as HW0. pose proof (zrh_in _ _ _ _ _ _ _ HL) as HI.
  pose proof (zrh_rng _ _ _ _ _ _ _ HL) as HR. unfold zr_regions, ds6_SIZE, zsl_SIZE in *.
  repeat match type of HR with Forall _ (_ :: _) => apply Forall_cons_iff in HR; destruct HR as [? HR]; cbn [fst snd] in * end.
  repeat split; lia.
Qed.

(* [comment removed for export] *)
Lemma apart_ij : forall i j, (i < j)%nat -> (j < 9)%nat ->
  apart (nth i (zr_regions K S sp p zp ds) (0, 0)) (nth j (zr_regions K S sp p zp ds) (0, 0)).
Proof. intros i j Hij Hj. apply apart_get; [exact (zrh_apart _ _ _ _ _ _ _ HL) | exact Hij | cbn; lia]. Qed.

(* [comment removed for export] *)
Ltac apartF i j H := pose proof (apart_ij i j ltac:(lia) ltac:(lia)) as H; unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

Lemma mapped_i : forall i, (i < 8)%nat ->
  mapped mem (fst (nth i (ZRF K S sp p zp ds) (0, 0))) (snd (nth i (ZRF K S sp p zp ds) (0, 0))).
Proof.
  intros i Hi. pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM. unfold ZRF in HM |- *.
  do 8 (destruct i as [|i]; [apply Forall_inv in HM; exact HM | apply Forall_inv_tail in HM]). lia.
Qed.
Ltac mappedF i H := pose proof (mapped_i i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

Lemma BRH_d : BRH Fd S p PBL.
Proof.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). apartF 1%nat 5%nat Ap15.
  unfold BRH, Fd, ZRF, ds6_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6_SIZE, dsl_SIZE; lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6_SIZE, dsl_SIZE; lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6_SIZE, dsl_SIZE; lia|].
  do 5 apply sub_franges_later. apply sub_franges_here; lia.
Qed.

Lemma HFS_d : sub_franges Fd S ds6_SIZE.
Proof. unfold Fd, ZRF. apply sub_franges_later; apply sub_franges_here; lia. Qed.

(* [comment removed for export] *)
Lemma in_Fd : forall x,
  (sp - K <= x < sp \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + (OLEN0 + AV0)) ->
  in_franges Fd x.
Proof. intros x Hx. unfold Fd, ZRF, ds6_SIZE, zsl_SIZE. cbn [in_franges]. lia. Qed.

Lemma in_GD : forall x,
  (sp - K <= x < sp - FR \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + (OLEN0 + AV0)) ->
  in_franges GD x.
Proof. intros x Hx. unfold GD, Fd, ZRF, ds6_SIZE, zsl_SIZE. cbn [in_franges tl]. lia. Qed.

Lemma GD_Fd : forall x, in_franges GD x -> in_franges Fd x.
Proof. intros x Hx. unfold GD, Fd, ZRF, ds6_SIZE, zsl_SIZE in *. cbn [in_franges tl] in *. lia. Qed.

Lemma in_GDo : forall st x,
  (sp - K <= x < sp - FR \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + Z.of_nat (length (cs_out_rev st))) ->
  in_franges (GDo st) x.
Proof. intros st x Hx. unfold GDo, ds6_SIZE, zsl_SIZE. cbn [in_franges]. lia. Qed.

Lemma GDo_GD : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> in_franges GD x.
Proof. intros st x Hx Hle. unfold GDo, GD, Fd, ZRF, ds6_SIZE, zsl_SIZE in *. cbn [in_franges tl] in *. lia. Qed.

Lemma GDo_mono : forall st st' x, in_franges (GDo st) x ->
  Z.of_nat (length (cs_out_rev st)) <= Z.of_nat (length (cs_out_rev st')) -> in_franges (GDo st') x.
Proof. intros st st' x Hx Hle. unfold GDo, ds6_SIZE, zsl_SIZE in *. cbn [in_franges] in *. lia. Qed.

Lemma out_GD : forall x, in_franges GD x -> ~ (sp - FR <= x < sp).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKit6u ()) [] "#%ixp%1p%2p%3p'2g0000S10g000Ng001Wf0O2g002jg004GS11Q11g004bS12p,1Kp,2spO2Q12!s0$g005>g005[S13g0069S14g006^S15O1O1S16Q!s@$7CS17Q!s%0!sG&8O1S19O1!s4%:O2S1;O2O2S1<Q!tN$Q12g007hS1=p,1S!tL$g008FS1>p,1SQ13Q14!s%-7!s+17!s2'!t?&?O1S1@!t?%!s$1S1AO2Q!tM'BQ!uu'8cS1CQ1=g009?S1Dp,1pO1!tW$Q1>Q!s7'g00:HS1EQ16g00:eS1Fp,2dsO1O2S1G!t%-H!uP+!s|%<@S1I!s|3!s7&Q!s`0J!s`2=GS1K!s`3!s7&Q!tY'>NS1L!tY+!st-M!st2?lS1N!st3N!st+g00A:S1O!sq&!w?-!vy&PO1S1Q!t10R!t12BZS1S!t13!s7&!x84!y2$T!we,U!t#-V!t#2CaS1Wp,2z!t$0!s8'Q1>g00DhS1Xg00EHQ!{\$Ehg00GDS1Y!v<'!wq$ZO1S1[g00H]Q!sA-S1\!uQ0]!tM/J;S1^!tM-C!tM$!s8'g00KA!tB%LT!sz/!sw0_O2S1`O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fO2!tD$<Q1fg00MnS1g!|2+NGS1h!}O$p,2FRO2S1if3!t\$f3!}q&O2O1f0!sg%!s_$BQ1eQ!sk'Q1if7!sW%7!sW2!sN%1Q1HQ1d!sW0;!sW%;!sW2!sN%1Q1JQ1c!sW0?!sW%?!sW2!sN%1Q1MQ1b!sW0C!sW%C!sW2!sN%1Q1RQ1a!sW0!|A$CfG!sW2!sN%1Q1VQ1`!sW0K!sW%K!sW2!sN%1Q1]Q1_!sW0O!sW%O!sW2]Q1_g00NdS1jg00P=S1kg00P\S1lQ1k!xx$Q;S1mg00QfS1nQ1kQ!sA&!yM&=!{m$5!zI%og00R>S1pg00RcS1qQ10Q1nQ1XQ1Cg00SBS1r!sj$=g00SdS1s!sH$=O2S1t!t$'!sx'Q!sD&!t-,uO<g00T>Q!{[%v!{6%Q1[O2S1wg00TcQ16Q!#7>$x!tn'6O2S1y!sR':!u/,;O2pB1000S1z!s/'{!sN'!s\$|g00UKS1}g00Ug!t&%f1O3pB0000i202HapB0120S1~Q1|Q1}!sf'!t'+pB1120S20f1Q1sg00VKg00W1!t4'O2Q1yeO1S21Q1zg00WRS22g00X2S23!wJ$X^S24Q!s3&Y>S25Q10!s3%\S26!s3'Z:S27g00Z^S28!s;'[IS29g00[hS2:Q2:g00\HS2;g00\hS2<!~F%]SS2=!wR+2>g00^6S2?Q!s<&!wJ+2@O4g00^]S2AO7g00_=Q!t;&Q2;O2S2Bg00__f0f2!ue%`QS2Cg00a1S2DO2g00aQQ!s8%kf0f2O2Q2DO3dg00bW!tQ%f1O3O4S2Ei214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1of0i247__arith!s<$4i256__sat1!s6$5i26!s6%0!s6$6!s<'74cstr!s4$7O4Q1m!zy$!zR'l!s%=kO1O1S2FO1S2GO1S2HO1S2IO1S2JO1S2KO1S2LO1S2M!z;&!{G'3Q17Q1PO1S2NO1S2OO2S2PQ1pQ!|J1Q1r!|+5uQ2MQ2O!|5&!sb%QO<Q1vQ1wQ1xQ1{Q1~Q20Q!yp$Q22!yY$Q!ya&Q!y\&Q!yW&Q27!x8,9Q!yC$Q2;Q!y9$Q2@Q!x|+!t9%RO4Q2AO7Q2BQ2E!wh%!w\%!wS&2Pf!w$%4!w$%!w4/!w+'!yc$c6S2Sg00d>S2Tg00dZ!ur$0O2S2UQ1kg00e:!#CW$1S!#9$%1pp,2zp!#:9$6S2Vg00fN!s^%!|h$=O4S2WO4S2XQ2TQ2U!v_+2VQ2WO4O2Q1jQ1kQ2F!xZ'kQ2F!}E$!wH:k!t$$t!sX$6!#4M&6O2S2Y!w>|>!w>,!t9%Z!w>C1y!w>E!uh&2FQ!zR+6!xF&[!us9!uj%2Y!z3&!z$~Z!uh$!yuE[!yuGQ2SQ!xp+2F!xk5G!xk-G!#:s/!#Il'2\O2S2]!y'CGQ2\!}C'!sX$^!y'~!y'+!t9%_!vLD]!y'MG!y'+2\!y'&`!y':!uj$2^!y'~!y'&_!y'J`!y'UG!y'5H!y'-H!y',QO2S2a!xvCHQ1Q!~{'!sX$b!~{~!~{,!t9$c!v?Da!xvMH!~{,Q!xv&d!xv:!uj$2b!xv~!xv&c!xvJd!xvUH!xv5I!xv-I!~{0?O1S2eO2S2f!x~CIQ2e!~v'!sX$g!~v~!~v,!t9$h!vGDf!x~MI!~v,e!x~&i!x~:!uj$2g!x~~!x~&h!x~Ji!x~UI!x~5J!x~-J!x~04!#8~-jO1S2kO2S2l!y3CJQ2k!y3'!sX$m!y3~!y3,!t9$n!vTDl!y3MJ!y3,k!y3&o!y3:!uj$2m!y3~!y3&n!y3Jo!y3UJ!y35K!y3-K!y308O1S2pO2S2q!x~CKQ2p!x~'!sX$r!x~~!x~,!t9$s!vGDq!x~MK!x~,p!x~&t!x~:!uj$2r!x~~!x~&s!x~Jt!x~UK!x~/!u33p-0p-!#K`$!s%Ng00fnS2uQ23g00gNS2vg00h:S2w!sD%hcS2x!uO$IO2S2yQ!s?$Q!s:&GO2!s71FO2!s1&!#Za'O3O3S2zO3g00iLS2{O2S2|Q!tB$Q2v!sf1KO2S2}Q2zO3Q!sP%~!sP:MO2S30!sP-31!sP9!#SG$2MO1S32O1O2S33!s]/4!s]932O2S35!sP/6!tY:LO2S37!sP/8!sP:JO2S39!sP/:!sP&!s/,!sb'!t=+!tp+!uX,!v35!w_2H!wN,kO2O3S3;!tA+<!su'<!su3!t/+!tA,6!te3!tA+39Q!s{-=!sN'=!u>X|!s/4!uP+}!t5/>!txN!tbY!t1,!vF4!tLQ!xHX!t1+!v05!tLG!wc,7!vT/?!tb=?!tbN!v0Z!t1+!wV5!tLO!y:6~!tL~!tL%!t1,!|DY!w@a!|-?!~a430!xa/@!tbs@!tG3!v0?!tLG!wVP!tL4!|-?!tL|!{pH!w@|!~zH!tL>!#4HX!urk!#7<X!urF!z4H!tLa!{Zc!w@a!~dG!tL5!~v,5!~v/A!tbOA!tbE!v0Q!tL5!wV>!tLF!{pQ!tLj!{pZ!w@j!~dZ!sw+!#42F!ur}!#6~F!urX!z4H!tLa!{Zc!w@a!~dH1!tLs!#A>a!w@b!#A>E!z4,!tL|!{ZH!w@|!~NH!tL>!#3tX!urk!#6hX!#Ira!tLj!{Zc!w@a!~NP!#>'+3!#>'-B!tbaB!tb<!v0H!tL>!wVG!tL=!{pH!tLs!{pQ!w@s!~dQ!tL5!#42O!urt!#6~O!urO!z4H!tLa!{Zc!w@a!~dH@!tLs!#A$X!w@k!#I\X!tLs!{ZH!w@|!~NH!tL>!#3tX!urk!#6hX!#I\X!tLs!{Zc!w@a!~NZ!#VhX!urk!#Y\X!~Nk!tLj!{ZZ!w@j!~NZ!sw+!#3tF!ur}!#6hF!urX!z4H!tLa!{Zc!w@a!~NH1!tLs!#@ja!w@b!#IFa!tLj!{ZH!w@|!~NH!tL>!#3tX!urk!#6hX!#IFa!tLj!{Zc!w@a!{Z0!$3-$O3!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$`Q!$s=+j8S3CQ10Q!s+4g00jVS3DQ10f@O2f8!$G|&O4f4Q!s>%<O2O4f2!s]'!s:$:O2f6!s2&>O2O4O4f1!t,1!sB$9O2f5!s2&=!sn$3!sF0;O2f7!s2&?!sn%O4Q!$u,+k4S3E!$IM6g00kXS3F!$Ii8!$J$=g00l<S3G!s1&_S3!%&A%mBS3IQ10Q15O2S3JQ!s4&PO2S3KO3S3LQ!s-%Mg00meS3N!sI'TO2S3O!$Jy'!$KN>!tG$Q3O!s/'!sg%9O2!s1'!%+~$PO1S3P!$Hu'3QQ3NQ3L!t1&O7g00nLS3RQ2:O1Q!vA9Q!v<VQ3MQ!uN,7Q2j!$Hh$S!uSOS!$bu&U!$Fa$T!u32Q!u-~!u-$@O2S3U!u%OUg00nnS3V!w[-4!ut&Q2c!wK%W!u>~!u>72NO2S3X!u>OXQ!u9%2Z!yf-?!y^,Y!u9~!u973!|L$Z!u9OZ!u948!y]%[O3S3\!wJ~!wJ8jO2S3]!u7O]Q!ty%^!{]~!{]8?O2S3_!tyO_!}`'A!w%%`!u%hg00oQS3a!sB9105S3b!sB7fBO6!u,B!#4F&!%,h%3cQ2?!uC'LQ3H!s/$K!{b-!sN&dO3O3!uM-!w19!u%9!taB_!vR$c!w=I!t~%`!tXy]!tXU^!tXyZ!tXU\!tXyX!tXUY!tXyU!tXUW!tXyS!tXUT!tXyO!tXUQ!tX+g010Y!sW7O5O7!s$1!#4vC!u39!#4U9C!#4UCd!uN$K!#6F3g011=!v]m!#5E$JQ3dO3!vhUJ!tm+O6O8!s$3!$j@:i284__x1pB0128i294__x2!s4$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A5__x10!s5$Ai2B!s5$!t\%Bi2C!s5$!t]%Ci2D!s5$!t^%Di2E!s5$!t_%Ei2F!s5$!t`%Fi2G!s5$!ta%Gi2H4__p!t#%Hi2I4__p!s~%I!$lAZ11aS3e!%No&hf0f3O2S3ff3O2f=O!%O1%f=Q1>f>f?O2O2Q3f!s,%!s]-1f4O2S3gf4!s]3UO2Q3g!sW42f5O2S3hf5O2f<!sW+<Q1Ef!%-X$O2Q3h!s^43f6O2S3if6O2!%Lj$!s^$;!%Su$f<!sW%i!s^44f7O2S3jf7!s^8:!sW%j!s^45f8O2S3kf8O2f:!s^+:!s^&;!sW%k!s^46f9O2S3lf9!s^3AO2Q3l!sW+1fGQ1Cf9!s^&7!sS%hf:f8O2!s$%!sN%Q12f;f9O2!sU'f;!#AZ$!sH0<!sH0<!tu&=O2S3m!sR3>!sR0>Q!sH5?!sH0?!st&@!tg5A!sO0AQ1EfB!x4&!sO1C!sO0C!#NN$!sH0D!sH0DQ1>fEfF!sp'g012;S3n!s6'!t0+11fIQ12f9!wZ&!%P:%hf9f:!xa'C!v_%O2Q3n!%L;'!s+Y128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0!%N@$!%VS%!uK%!%Dc&KO2f]O2Q1\Q1[!%Yf-!%Zr'!%[u+!%\8'!%\{&!%]A,!%^+'!%^r&!%_='!%Ey$1Kf]!tO$!tG$f4f5f6f7f8f9f:f\p,3HKFOK!$zB$i2J7!%KU$8!s7$Ji2K!s7&9!s7$!sN%7i2L4Ap07!s4$Li2M4Ap0!$zt$Mi2N4Ap0!$z|$Ni2O4Ap0!${D$Oi2P4Ap03!s4$Pi2Q4Ap0!#8W$Qi2R4Ap0!#8k$Ri2S3HINpB012Si2T4HOUT!s4$Tf1f0O2n20010!s#$12!s/&i2U1H!sK$Ui2V5Hstrm!s5$V!sZ+1!sZ3!sU'W3HPB!s3$W!sSEX3HHD!s3$X!sSEY3HPV!s3$Y!sSEZ2HW!s2$Z!sRE[2HS!s2$[!sRE\3Hsp!s3$\!sS?2!sS$]2Hx!sR$]i2^1!s1%^o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma GD_img : forall x, in_franges GD x -> IMG6U_LO <= x < IMG6U_HI -> False.
Proof. intros x Hx Hi. exact (zrh_img _ _ _ _ _ _ _ HL x (GD_Fd x Hx) Hi). Qed.

Lemma GDo_img : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  IMG6U_LO <= x < IMG6U_HI -> False.
Proof. intros st x Hx Hle Hi. exact (GD_img x (GDo_GD st x Hx Hle) Hi). Qed.

Lemma out_GDo : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> ~ (sp - FR <= x < sp).
Proof. intros st x Hx Hle. exact (out_GD x (GDo_GD st x Hx Hle)). Qed.

(* [comment removed for export] *)
Definition CST (w pv hd : arr) (st : cstrm) : Prop :=
  arr_len w = 2 * ws /\ arr_len pv = ws /\ arr_len hd = hs /\ cs_input st = cs_input (ds_strm ds)
  /\ Z.of_nat (length (cs_out_rev st)) + cs_avail_out st = OLEN0 + AV0
  /\ 0 <= cs_avail_out st /\ OLEN0 <= Z.of_nat (length (cs_out_rev st)).

(* [comment removed for export] *)
Definition RZmisc (m1 m : word -> option byte) (st : cstrm) : Prop :=
  rod6u m /\ ROM m /\ agree_out (GDo st) m1 m /\ mapped m (sp - K) K /\ (forall x, mem x <> None -> m x <> None).

(* [comment removed for export] *)
Definition RZ (m1 m : word -> option byte) (w pv hd : arr) (st : cstrm) : Prop :=
  cells s6u_segs m W 1 1 (arr_len w) (arr_get w)
  /\ cells s6u_segs m PV 2 2 (arr_len pv) (arr_get pv)
  /\ cells s6u_segs m HD 2 2 (arr_len hd) (arr_get hd)
  /\ zsl_scalars s6u_segs m strm zp S st /\ zsl_input s6u_segs m zp st /\ zsl_outA6u m zp st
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
Proof.
  intros m1 m b bs st (HRC & HRD & HAG & MF & HGR) Hb0 Hb1 HG Hol Hm. unfold RZmisc.
  split; [split; [apply (trees_rod_clear_wr R6u _ _ (proj1 HRC)) | apply (rom_clear_wr _ _ _ _ (proj2 HRC))];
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
Proof.
  intros m1 m st st' (HRC & HRD & HAG & MF & HGR) Hle. unfold RZmisc.
  split; [exact HRC|]. split; [exact HRD|]. split; [| split; [exact MF | exact HGR]].
  intros x Hx. apply HAG. intros Hin. apply Hx. exact (GDo_mono st st' _ Hin Hle).
Qed.

Lemma RZmisc_eqo : forall m1 m st st',
  RZmisc m1 m st -> cs_out_rev st' = cs_out_rev st -> RZmisc m1 m st'.
Proof. intros m1 m st st' H E. apply (RZmisc_mono m1 m st st' H). rewrite E. lia. Qed.

Lemma RZ_st_S : forall m1 m w pv hd st (b : Z) bs X,
  RZ m1 m w pv hd st -> BRm m X ->
  S <= b -> b + Z.of_nat (length bs) <= S + 5968 ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKit6u ()) [] "#'&Np%1p%2p%3p%4p%5p%6p'2p'3g012XS10g013;S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g013YQ10Q11Q15!sE%:O1S1;pB1000S1<Q1<g014;S1=Q!s%$g015Jg0!sD$>g00X^S1?Q1:O1g016cg018DS1@f8f7f6f5f4f3O6g019Wg01:YS1Ag005[S1B!u&27CS1CQ!uD4Q!s;,C!s+'!uQ&DO1!s$1S1EO1S1F!s<3GQ!t<1!sk$CQ!sO5H!sO7!s+%EO!t;4Ig01;fS1Jp,3memp,1Sp,1pg00:HS1Kg00A:p,2dsO1!s~$!wQ$LO2S1Mf8f1O;g004bS1Np,1Sf4O2Q1Ng008FS1Of5g00DhS1Pg00EHS1QQ1:f4O2O1O2Q1Op,1S!t{=!uX+!s2%!vN&R!u93!u?'SO2S1TO2f3Q1@f<f;f:f9f8f7O6g004GS1Ug01=9S1VQ1Af<g009?S1Wp,1p!uR&3O1g00P\S1Xg00P=S1Y!s8$KAS1ZQ1>f;O2g01>=S1[!s5&O7Q1UQ!sy,<@S1\!sy-!u/,]Q1X!s%$Y!s6%^Q!sz%:O2Q!su%:!su5=GS1_!su']Q!s[+9!s[+9!s[&g01?PS1`!s`'BZS1a!s`%p,2zp!we$8O6!sQ%@\S1b!sQ$!sC$f8O4!s?%AfS1c!s<,3!s<%C;S1df=f<f8O3g01DRS1e!w$'O4O2!s$,Q1@f>g01EfS1ff=g01FiS1gf8O1f7O3!w_'O6f0!u^&>Q!wK3!vE'!uc&=O2S1h!uf&!s3$i!vF/?Q!w8,!vA%hQ!sH4!vc7<!vc+<!w@+`!sV&!vY4;!vY$Q!vT%?!v>%;!vT$Q1c!s7,3!s7$df@f?!s4%ef>!vW$;!vE3!tk'@!u54!tk$>!tk+>!y,1@!uC4!ue-`!sH&!u54<!u5/@!t|%<!u5+!s7+!u5'Af@!s4%ef?!u7%!u5/Q1@fBQ1ffAQ1gf<O1f;O3!ui$>f=!xH-B!uQ9@O2S1j!uT&!s3$k!uW/C!uW4jQ!sH+`!sH&!uW4?!uW/C!uF%?!uW+!s7+!uW'DfC!s4%efB!ud$?!uW1!t['D!yQ9A!wd+A!yQ1D!ti6@!ti/D!tX%@!ti+!s7+!ti'EfD!s4%efC!tk%!ti,Q1@fFQ1ffEQ1gf@O1f?O3!uC$BfA!w@-F!u,9C!u,+C!u,1G!u,6C!u,/G!tt%C!u,+!s7+!u,'HfG!s4%efF!u:$C!u,/!t7'H!t76D!t7/H!s~%D!t7+!s7+!t7'IfH!s4%efG!t9%!t7'Q1@fJQ1ffIQ1gfDO1fCO3!tg$FfE!v<%!tS$J!tS6F!tS/K!tB%G!tS+!s7+!tS'LfK!s4%efJ!t`$G!tS,!sl'L!s[%H!sl+!s7+!sl'MfL!s4%efK!sn%!sl%Q1@fNQ1ffMQ1gfHO1fGO3!tB$JfI!u?%!t0$N!sw%J!t0+O!s7%K!t0+PfO!s4%efN!t=$K!t0'!sV$P!sV%L!sV+QfP!s4%efO!sX%O4!t^%RQ1ffQQ1gfLO1fKO3!t&$NfM!t^%cfR!sr%N!sr+TfSfO!sr%R!t#$O!sr%!sC$UfTfP!sC%S!sE%O4Q1@fVQ1ffUQ1gfPO1fOO3!sm$RfQ!t5%dfWfVfR!s_%V!sl$SO4g002j!t#$UQ1Np,1Kp,2spO2!s4$2spg005>S1l!{t$B!#??,C!#Bj-m!#?2&nO1S1oO2S1pO2O2S1q!t'+g007hS1rp,!#?X$sQ1NQ1TQ1pO2S1tO2S1u!sS%g008cS1vQ1r!#;$'O2S1w!sX$O!#;<,KQ1]g00:eS1x!#BJ%O2S1yO2S1z!t$&{O2S1|!tU+!s{$\!s{,}!s{'!#6o'!sd$~!sd%20O2S21!sd1_!sd+22!sd'_!ta2>NS23!ta+O2S24!sx&5O2S26!sx/g00?lS27!s}'!sz&!s7'Q1MO2S28Q!vr&29!t]1a!t],:!t]'!s:&!#DR3m!#D#,2;O2S2<!te&=O2S2>!te2CaS2!#=8$!t-%@!ti'!s;'!t;$PQ1QQ1>g00EhS2Ag00GDS2B!ut'!s`$CO1S2Dg00H]S2EQ!sD-S2FO2S2GO2!tX&HO2S2I!tU/J;S2J!tU-KQ1v!tU$!s;'!#7L$g00LTS2L!t+1!v[$N!t++OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2W!}#&qQ2WQ1@f[Q1ffZQ1gfUO1fTO3fYfXfWfV!|m%!sM%UQ1uQ2VQ1@f_Q1ff^Q1gfYO1fXO3f]f\f[fZ!sV%!sM%UQ1|Q2UQ1@fcQ1ffbQ1gf]O1f\O3faf`f_f^!sV%!sM%UQ21Q2TQ1@fgQ1fffQ1gfaO1f`O3fefdfcfb!sV$!sM&UQ26Q2SQ1@fkQ1ffjQ1gfeO1fdO3fifhfgff!sV%!sM%UQ29Q2RQ1@foQ1ffnQ1gfiO1fhO3fmflfkfj!sV%!sM%UQ2>Q2QQ1@fsQ1ffrQ1gfmO1flO3fqfpfofn!sV%!sM%UQ2IQ2PQ1@fwQ1ffvQ1gfqO1fpO3fuftfsfr!sV%IQ2PfQQ1efxfwfvfu!#H6%0aQS2XQ1>!#=/%yO2Q1y!#68$!s>/xO2Q!~r,!sE4wO2Q!}V,!sE+=Q2LfvO1Q2M!sZ0!{K,Q2Afv!~1$1S2YQ2E!s4%Q2!#;$&!}J$!s=+1NQ2DQ2YO!#F@/@f|Q1ff{Q1gfvO1fuO3fzfyfxfw!ut%!tx-{O2S2Z!uZ22Z!uS?z!uS>y!uSCy!uS'[Q2E!s4%!uS5y!uS/[!uS1!tZ1|!wN;2Z!tr<z!trCz!tr'\Q2E!s4%!tr5z!tr/\!wE0p+01AQ1fp+01@Q1gfzO1fyO3f~f}f|f{!wK4~O2S2]!u?:]!u?<}!u?C}!u?'^Q2E!s4%!u?5}!u?/^!w1<!uC$!xh>~!t[C~!t['_Q2E!s4%!t[5~!t[/_!vr2E!vr&DQ1gf~O1f}O3p+01Cp+01B!w<$!tt%!v~2!sE$!u1=!sE%!u4A!sJ&!u7%`Q2E!s7+!u:4!s@,!u=&`!vp3!tC'C!tCFC!tC'a!t%&C!tC<C!tC/a!vX0I!vX&HQ1g!sQ&!tu%!v^$Gp+01Fp+01!sn$D!v^+!tw'E!twFF!tw'b!t]&F!tw<F!tw/b!z+4!t%4G!t%'c!sg&G!t%<G!t%/c!ux-M!ux&L!ux&G!ux%F!ux%Kp+01Jp+01Ip+01H!yX/!t]4I!t]%!t@&I!tZ<J!tZ-!si2!sA$!s&$2!s\3K!s\=K!s\'!uJ&Q!uJ&P!uJ&K!uJ%J!uJ%Op+01Np+01Mp+01L!#>#$!t8-M!t8=N!t8'g01GnS2d!#Qu$!t>&S!t>&N!t>%MO3S2e!#[sAp+01RO2S2f!#RG$!s6+g!#Va,Q2e!#W@7!uc$O2S2h!sc,!s6$iO7S!#K#%!sf+_!sf9PO2!sc,PO2O7S2k!s`$`!s`'!#Q22!vd$O6S2l!sN$b!sN%!sE%!sA$4S2m!sA$c!s>13S2n!s>$dp+01TQ2e!s>+oQ1!s3$R!u:$!tZ$!sr+pO2S2qO2S2rO2S2sO2S2tO2S2uO2g00NdS2v!vt,^g00Q;S2wg00QfS2x!sA-O2Q1v!wO,]O2S2yg00R>S2zg00RcS2{!x]$x!xi$vg00SBS2|!sj,!#eM'SdS2}!{p$!s9%O2S2~!vy$]Q!s?&]O2S30O<g00T>S31!yb$:!y2%2S32O1S33!z:&1PQ3!yq$S34Q!sQ&!z5'P!s>%5O1S36!sV-!s7$7O2S38Q31Q2CO1S39!{3'DO2S3:g00TcS3;!xf$oO2S3<Q!#OJ%!tm$=!sv'o!v;&rQ1pO2!#nJ%3>!s/'?!sN'!s\$@g00UKS3Ag00UgS3B!t,%f1O3pB0000i202HapB0120S3CQ3@Q3A!si'!t-+pB1!sF$Df1Q2}g00VKg00W1!t7'O2Q3=eS3EO1S3FQ3>g00WRS3Gg00X2S3HO1Q1?Q3H!wX$Y>S3IQ1>!s3%\S3J!s3'Z:S3Kg00Z^S3L!s;'[IS3Mg00[hS3NQ3Ng00\HS3Og00\hS3P!#LI$]SS3Q!xU13Rg00^6S3SQ!sA&!v2$TO4g00^]S3UO7g00_=Q!t;&Q3OO2S3Vg00__f0f2!uc%`QS3Wg00a1S3XO2Q2XQ!s6%kf0f!ur$XO3dg00bW!t4$rf1O3O4S3Yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2yf0i247__arith!s<$4i256__sat3!s6$5i26!s6%2!s6$6!s<'75cstr1!s5$7i28!s5$0!s5$8i294cstr!s4$9O4Q2w!|J$^!#mS&!s%2^O1S3ZO1S3[O1S3\O1S3]O1S3!s?$_O1S3`!zF&!#XG'4O1S3aO1S3bO2S3cQ2zQ!}\1Q2|!}/&30Q3`Q3b!}8&!sX%dO<Q33Q34Q36Q38Q39Q3:Q3<Q3?Q3CQ3DQ!yr$Q3GQ!yh/Q!yc&Q!y^&Q3K!x?,MQ!yJ$Q3OQ!y@$Q3TQ!x~+!tE%eO4Q3UO7Q3VQ3Y!wq%!we%!w\&3cf!ve%4!w1%!w=/!w4%!w'%!v{'!yv$c6S3fg00d>S3gg00dZ!y2$>O2S3h!#4U&g00e:!#\E$1Sp,2spp,1p!#7g%2dsO6S3ig00fN!sc%!|~$rO4S3jO4S3kQ3gQ3hQ1^Q3iQ3jO4O2g01HIS3lQ!#D{$T!#:vES!#9Q-SO2p!#<l/EQ!#5g-NO2S3mO1S3n!#57,!s7$oO2S3p!#5j2Q!}A%qO1S3r!sY-q!s>%s!xTzRg00meS3tQ3R!xNC1N!v:,!#3C&!x`CS3u!xc/S3vQ3nQ3pQ3rQ!uK=p-0!tl$!uQ1g00jVS3wQ1>f!v3$xQ!#5i+k4S3y!u`7g00oQS3z!u|9!v;@!#5c$rO2S3{Q3Sg00mBS3|!s<$3O2S3}!vQ&g0105S3~!ss7f3O6S40O7g00nLS41Q3N!w]D{Q3tQ!t,+S42O8!w];i2:4__x1pB012:i2;4__p!s4%;!vf&1U!#;P$f0O2f!#D;%1r!vb$43!#:X,:!s+$;f0Q1{!{v+ffO3!xRA!xO/!xLC;!#5_&7O1S44O2S45Q!#=K'44!#=K+lQ1]!s7$S46!#=V'47!s/'8!#<q%!#=A$44!#=A+!#=;%49!#=;/!sk,!#=;%4:Q3FQ47f4Q3EO1S4;!z7,!s%$g00fnS4<Q3Hg00gNS4=g00h:S4!sD&hcS4?!sR$^O2S4@Q!s?$Q!s:&!$#P%2S4A!s9'YO2S4BO3S4CO3S4Dg00iLS4EO2!{Q'O3S4F!{V/8S4G!y$$!{\$2O2S4Hf1Q!s;%!sA/3O2S4If3!~^'O4S4J!s5/O4!~q,y!{sV!{]%!$&-%2S4Kg01IYS4Lg00nnS4MQ!#9+%!sO$3aO2O3S4N!{%+OQ!{a+!tM:!}Y:!|d95O6S4P!u&@g00l<S4!#:a$}Q4NO3S4RQ3tg01J@S4S!u$&11Q1n!wB%T!t}&O7Q!}_H!t',!uu%RQ4KO3O3S4UQ3tQ!t1,8O3S4V!v'+WO8!~0=!~$'<4__x2!s4$<i2=4__x!sB%=!~<1!s%$2XQ1>f!#mP%f2O2O3Q1Uf4!{e$O!s?+!y=$XO2!#lt&4Y!sG&2!sG$!#7}$f3O2O2!|A1!#3&0<!s+$=!#36+w!#]l+!#;w+]O2!#3M+PfiO!#3=$4i2>!#Bx$!#3G$>!#3_4i2?!sH%!#3{$?!sN-!#3uOF!~20!|i,!|O04Hf2!|6,f!#<1'!|@F!#9LV!#8&$!|]%4O2S4Z!#<g'!{Q94O6S4[!zQ/!}vV4Z!#9I/!sr+42!zIE!zA%!z3%S4\!z6-UQ43f2O2Q1Nf2!#9G$]!#9T%2!ySB;S4^f0Q1t!#T1&Vfj!#A?$!xx%!#9eGS4_!xqB45Q48Q49Q!#8>&Q!#873!y-6Hf1Q4J!xo\!#4GA!#3=&!xr%RO2S4`!#?T&SO2S4aO3S4bQ3tQ!#4@7!xmW!#4W'KO3S4c!t&$b!x{3!siA!s[%!#4s&!yMP!#4`%S4d!w?01Uf3!#4-+!uq$e!#4H%!#4f&!yt%Of3!sF&f!sA+2!#4{$g!#4VKS4hf0Q1s!$@E$P!#H{+XO2!#]y$Yfm!#IR$6!zA->!zG:!#4C;S4i!zSB!uw,!zA+<Q3HQ4=!#?&/3\O2S4j!s:1[O2S4k!s:'@Q4AO3S4lO3S4mO3S4nQ4EO2!sw4!sl2ZO2S4oQ!#?t$pO3Q!#?l2qO3!#6'7!#?T$4O2S4r!#65-S4s!#?~76O2S4tf6!sP/uf3!sD&5O2S4v!#@'Eg00kXS4w!{`\!|z%mO2S4xQ!|o%y!#H31z!soBR!{f$x!}GL!#A%E!u/LC!#BV'{Q4ZO3S4|!t\$y!u4+}!t;ax!su${!su+~!#8p+!w;WU!su0!sSB|!wO150!#3d$S51!#3kPi2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$BQ!}84g011aS5!#3c&4!#3u$53f0O2S5!#A}&0!#A}%5O2S55O2f4O2O2S56!#B^%!#A|$]f6!#B^$!sq%!sT%7Q1Of6!s}$O2S58Q1Nf7!sA%9Q!tF/!#Be+5O2O2f6!#5H'6f7!tA%S5:!#5I3!#5UB@!s+$A!s+$Bf0!#C6+!#5e3TO2O1S5;p+01U!#CT+Y!#CT-6fL!#XM'PO:!#6,,!#5s-!#[70@i2C3Ap!x,%CQ2dQ2jQ2uQ!#id,3Z!#_X&!s7+!#iZ1B!$8?,5<O2S5=!#_#9!#iX0Q2~Q3ZQ5<!#_1%!sb%>!#_1~!#_1'R!#_1+!tE%?!{~+!#Ya95=!#_1P!vT&3ZQ!#bN&5<!#`E$5@!v=9!v&%5>!#b>%!#b3~!#b3+5?!v$$!#b$C5@!#b$RQ3fQ!#`v'3Z!#`v+Q!#`q-!#sz02fQ2gp!#`S/A!#JoF!#e/dtQ3T!uzC1N!tu$]!#_JD!v&/S5A!#_G\Q!#_8+!#FoR2Q40!#Jt1!#7^E;S5B!#]:,N!#]:-!#]06S5Cf0Q20!x8+fb!#]3m!#JIG!#B5/g01JcS5D!s1%KL!sK$]O2S5EQ4@O3Q4C!#B945!#Q<8!y[&f2Q4J!#Q<Q!#<K?KQ4L!#Z\,RO1O2S5G!#<['H!#Z6Y!#LRI!#Xi'TQ5GO3O3S5I!#LG;!svQ!#Ya%5J!#K^/S5K!#KaV!#YC6f2O3Q!#Xp,4X!#XdMS5Lf0Q1}!#Xg6\O2!{%,Lfe!#K6`Q4_Q!#K9e!#J@&!{5$Q5EQ4kO3Q4lO3!{&'4qO3S5M!#Y;8rf2Q4u!zx$!{713Q4vO4S5N!{0E!#EA9!#HhB!yh&!#HhL!{[E!#GuD!#GHa!zt&!#GH'!#Fs+O!z}V@!#Fc$!#F[:Q!#Ew+f6O3Q58Q!#EK055!#E?%!#E/bS5P!#E23!#Dx3X!{e/6fH!#Dx9!{W<O@i2D3Ap!#8I$DQ2dQ2kQ2t!#Dx/[!#Dx2[!#Dx1LO2S5Q!#DkL[Q1L!$/0&!sb$R!#Dk~!#Dk6!tE%S!#AtCQ!#DkX[!#Dk'1L!#Dk%T!#Dk9!v&$5R!#Dk~!#Dk4S!#DkIT!#Dk`[!#Dk9!$9#02hQ2i!#Dk+f|Q!#BXHQ5BQ!#@T$5!sy+f^!#@T~!#@T5!#?i9!#7^3IO4!#j9[!#?{NDO1S5UO2S5!#=\+W!#?~~!#?~0V!#?-$X!#?~:!#?8XQ5Lf0Q2!$Jn,!#5X+[O2!xl,Hfa!#>?~!#>?;!#=`:!xt04Q4t!xt4!#=b~X!#=bR!y?,!#<%e5Pf0!ww,!#:]8W!x'/6fD!#:]9>i2E!#ts$!x3%E!x#5O@i2F3Ap!sW%FQ2dQ2lQ2s!#:g/]!#:g2]!#Xa4!|O$YO2S5Z!#:oL]Q5Y!#X\&!sb$[!#X\~!#X\7!tE$\!#7xCZ!#:oX]!#X\+Y!#:o%]!#:o9!v&$5[!#:o~!#:o4\!#:oI]!#:o`]!$:T/L5!#:q+!$L86P!#:s,x!$Ld$!sT?O6e!#;=P=!so+fV!#;=O2:e!#;A_!#X;l0!#9XI!{K%2;O2O3S5^!#RUW!s]&!#vt+!#YMF!#YJ'f1!#i/'2;O2S5_!#v]1!s=$!$532!$7n+2:!wt,Y!wt0!#:CT1!$rr/g01MGO2S5`!tL$eQ4_!#[G$!z=$!s7$i!sY%!s7$Q3oO2S5a!sS&!#;1L!#RD+m!#uo8kQ!#uV5O3S5b!#ZEBrO4S5cf1Q4I!#;U[!y_G!#A]$DO2S5d!#ti$5e!#p@/!yXG5d!#<@K!tbF4KQ4{O3S5f!t&$!#4q'!t$_5d!{P$K!sr3!#SdW^!sr1!sSAf!vl0!#T6$!#?-T!z50!#Sb$4ff0!|z%5_!$5k%1NQ4gQ53!s1$f5f3O2!#T7+3!}E$!%A|%Q57!sZ%!#T8Lf0!#@@0!}q'6!#@1,7!}{-Ei2G!#@1$!s<%G!}m6!tk%5`!}N&!s3$a!$~,,O2eO>i2H3Ap!~`%HQ2dQ2mQ2r!#@U/_!#@U2_!#@U45O1S5gO2S5h!#@UL_Q5g!#@U&!sb$i!#@U~!#@U7!tE$j!#=^Ch!#@UX_!#@U+g!#@U%k!#@U9!v&$5i!#@U~!#@U4j!#@UIk!#@U`_!#@U/NPQ1=Q2MQ1=!$hC/U!$hC%P!$1H$OO3S5l!%'%-!$TL6!#}{$m!%;b%!s3$nO7i2I1!$`A$Ig01Nn!$oO+PO1!tF+!tC%!t/=5mQ5nO7!sn%ftQ2Mf:O6!sb,T!sb>2N!ta%Q2MO2S5oO7!#W8+U!s^A5op!#CS'f0!$VZ/OO2S5pO1S5q!#<a$Q1PQ5!%-S$5r!$VW2!#mG%sO1S5t!sV-!%4S$5uQ!$TP0Q5qQ5rQ5tQ5u!#D;D!%/c,fR!#D<O!t5A!#XSC!{X3!#=y%H!$CDe4[!#<0AcQ3S!#D774W!$B$N!$A}-f!#6I$Of0f!w\$v!#Cm2!$,+,2!$Hk4!#9C0;f0Q2KQ2N!wc-UO4!wc-!#D'T!y+G4\Q!$CY1Wfk!zA%5!tK-!y0xQ4dQ!$=u:Y!$=u&Zfn!}h$!#ZLa!toA!#ZC2!#E]3s!#Yw~!$C,'!#Yw551!#YSZ!uK42Q!$5i$5v!$5X$!#A6&!$4K$wQ1Of5!$5A%Q1Nf6f4!#A]0!{5-!$6@%xf5!sm+5f6O2S5y!#AuR!#o/$!#A{%!xp/U!xp'V!{|17!#6b'QO!xL%4i2J!#B0$9!s6$Ji2K7!s6$1!#;C$K!y#5O@i2L2Zi!s4$L!#9Y+!#8v$b!#:z+T!#:z%O!t[%NO3S5z!$yF'PO4ei2M3Ap!s~%MQ2dQ2nQ2q!#Bf/^!#Bf2^!#Bf4mO1S5{O2S5|!#BfL^Q5{!#Bf&!sb$}!#Bf~!#Bf7!tE$~!#?oC|!#BfX^!#Bf+{!#Bf$60!#Bf9!v&$5}!#Bf~!#Bf4~!#BfH60!#Bf`^!#p-8!%Gs,!#?t137!wo$g!$/L$OJf0O1g01O!$T]%1Q1rO4i2N1ipB012Np!#\o+pQ!$l_H!#?8+H!tW,!#?8Q!#ped!s%%!#V_2oQ4D!#V_3!#k@=!#Vf05Q4vO4f5!#kF,2!sU1r!sC0!s2-!$&j,!s+0I!sW;!sc1!#r@_!$]</2Q5UO1O2S61!z[&S62!#W+h61O3Q4L!$L[35!t>%3!tQ,3aO1O2O3S64!tS+5!#sjY!$_O97O6S66!#aSI64O3S67!#aK:!$fa$!#o4_;!z[6!$;j$4!%&<$1>Q1Of2f5O2Q5w!$fo$7!#<2%2Q57O2!#Du,5x!$4i6!$+EH;f0Q2@!%8^%ZO1Q2F!%8\5ZO!%;7%!}w+<f@fUO9!}{-!#ur~!#ur-!~%9!$XJ$]O2S68Q4n!$5-'!sM168!#b18!~RL8!$X+%8O2O4f4!~Y<!sL%7O2f8!sJ-8!~`Et!sW;!$6k%!#E3{!{V&!#x+L!#3-D!}{-!$UF$!#xP`i2O4__x!#T^$Oi2P4__x8!s4$PQ!y>;!#FN'1Of0Q5y!$U/&!|}&8!|}/3!%wc$Of7f8O2S69!$U?$5y!s:$!#Fs,8!$6O$!#FS'!#Fs-6O2O2f!}W$NQ69!$U@$!$6v=!$6|I!s+$O!s+$Pf0!}f&V!}f'!#b:0!}r1V!}r46f8f<!#=a'PO=!}|-Gi2Q!#GL$!}\%Q!}n5O@Q1cQ!#F]/3ei2R3Ap!~V%RQ2dQ2oQ2pg01QEQ1AQ1GQ1HQ1IQ!&$\2Q!%Er$Sp+01Lp+01JO<!%zx$RKS6:!sb/!sN%!s^&!sV$O8!sQ%SWS6;!#@}%S!#QX&L!%|#&TbS6!ue$LO1!s8%V:S6=!sV-p!sV0WDS6>!tw,+01SO3!sA%XLS6?!t4+g01YQS6!%r~%!s?&!%e+/3Q19g00MnS6A!y~$;!s{%f0O1Q41Q1:O1S6BO3O1S6CQ!sK++01Uf1O1Q!sB%!y=%i2S1x!xp$!zG$O!%TV/!vI5T!vI/M!vI$Q!vD+T!vD'M!%n_$!v?%M!v?$Q!v:+T!se,!sL%!v51T!uo/!sx$Q!v'1T!v'4Q!u\2V!u\4!uW5!%Gk%VQ5lp+01QO3f0!uf6V!uf/O!uf2W!#{\+!uf-P!uf2W!se'P!uf8W!uR/W!uf6W!ufDY!ufH!u/-X!u/'Q!u//Q!u/2X!u/'Q!u/8X!ts/X!u/6X!u/DZ!u/D!wm&Z!#Rp%Y!#Rp%T!#Rp$S!%QI$U!x'%!uT'Z!uT'S!uT/T!uT2[!uT'T!uT8[!u@/[!uT6[!uTD]!uTF!tl'U!tl2\!tl'U!tl8\!tX/\!tl6\!tlD^!tlB!w@&^!w@&]!w@&X!w@%W!w@%Y!w@%!u9$W!u92_!u9'X!u98_!t}/_!u96_!u9Da!u9D!t]-`!t]'Y!t]8`!tI/`!t]6`!t]Db!t]@!vn&b!vn&a!vn&\!vn%[!vn%]!vn%!u&'b!u&'[!u&8c!tn/c!u&6c!u&De!u&B!tB4d!t-/d!tB6d!tBDf!tB>!vD&f!vD&e!vD&`!vD%_!vD%a!vD%!tg1f!tS/g!tg6g!tgDi!tg@!sn'h!t&6h!t&Dj!t&<!ui&j!ui&i!ui&d!ui%c!ui%e!ui%!t;$j!tO6k!tODm!tO>!sl'l!slDn!sl:!u;&n!u;&m!u;&h!u;%g!u;%i!u;-n!t9C21!t9:g01ZZ!sG$p+020!ut$!v5%+01lp+01I!#uU/jO2S6DO1S6E!#t}+!s7%FO2S6G!#uX2m!#VJ$HO1S6I!sY-H!s>%J!#o7L22p!%i~&m!#o:O6EQ6GQ6IQ!t<8!#o:T24!#iH%25p!%ha&o!#o=a1!$kK%!w=$!$-v$vf0!$7#%l!#jn/k!%ft$S6KO2O2g01\4!xr$f1!wp0lO2S6LO1S6M!w=-L!sa%N!wm3o!s>%OO1S6P!sV-O!s>%Q!wm;p-0!#Xw2!#`Q5!s/%@Q4B!$cV,!$8Y4C!$8Y66R!#UQC4I!#U>-S6S!#UM/!s21!sd6r!#U|1!s2,1!#`aO!%?6V!#_G$6O2S6TQ!%'<M{Q3S!#^M%6TQ6!vG$UO!$9[g6!%+m$!%9V4!#bIV`Q3tQ6TO!$9MI!#aQ86O6!sX<z!tc[!w0Qb!vz,66!$:E\!#b9$i2T4__p!%J<$T!|Q6!~i$f2!~f,4gO!#b$&wQ4e!s1$!#x?%6VQ52f7Q5!%tT%f4f3!s]%3Q53O2O2f8O!#wpT;!s+$Tf0!t#+!%,V+8!t-%8Q1z!te$!sH,\!sH4~!sH2_!sH324!sH1!#:h&!sH-8!sj2a!sH4<!#?<&1N!#Y<,!tT,!&9e/!#Ys/25O!%x5'!s$/!ss%g00NGS6W!%c=&K!vl%!s|%!s=+2FR!s['!#8t,3O2O1S6Xp+024p,1Sf8!#{:$n!#6o$!#ep-!#sNB3i2U2Hx!yG$U!s+$Sg01]Kg01^U!#8<$1p+01kQ6FO3e!#;9A!#<O$!#7Z/F!#e6K4Q4r!#e/3!#61-!$H_F!#o$g3}!#o$'5f!#4\3!#6u?}Q3t!s[,!$EGc!#c0$3!#c0-1f4O2Q4gO3!~%$Q5w!$zXG@!#ap&23!#lX923!zo%fUfY!#?[/!#A=B19!#?I,g01_iS6YQ18f0O2S6!%7Q%6ZQ!#?>$f7f1Q6MQ6NQ6PQ!#>?<!u~0!#=B35cf1Q6S!#<'x!#7n%!$K-H4K!#;x+4`Q5dO3S6[!#;xi[!tW$!zS'4aO3S6\!#<-f!zg%4`!sr4z!sr\!vMO!u;+!$NUg1UQ4]Q1vf1!#:n0!$;j$!#l%'!$NA%UQ6VQ1vf4Q4fO!$NGQQ!#6t%Q!{G%8O2p,1S!#6|/7!|HO!|E$,1S!sv&1O2S6!$g/%6]!&jj&6@!#8S$eO2!#7N-O;i2V3_H!%FI$Vi2W3_H!%Fd$Wf1f0O2n20110!s#$12!s/&i2X1H!sK$Xi2Y2MS!s2$Y!sW=!sR'Z3_H!wU%Z!sSE[3_H!t{%[!sSE\3_H!%nY$\!sSE]3_H!s3%]!sSE^2_!ub%^!sR'1!sR6212XfjO4!s$/!&5{%!&14&!&1#36ei2_3Hol!t,$_i2`3Hao!s3$`!tf+0!tf;a4Eout!s4$a!sTEb3Ein!s3$b!sSEc2Lh!s2$c!v=Ed2Lp!s2$d!sREe2Lw!s2$e!sR?2!sR$f3HIN!sS$fi2g4HOUT!s4$g!u5Eh5Hstrm!s5$h!tdEi3HPB!s3$i!sSEj3HHD!s3$j!sSEk3HPV!s3$k!sSEl2HW!s2$l!sREm2H!}&%m!sREn3Hs!wh%n!w<Eo2HC!sR$oi2p2HM!s2$p!w9Eq2Z!zw%q!sRC!s+$L!sxEr2Zs!s2$r!sREs2C!zn%s!sREt2C!v+%t!vYEu2C!zn%u!vXEv3Hb!#4/$vi2w3Hb!sl%wi2x2H!yu%xi2y2HR!s2$yi2z1!v'%zi2{2b!uc%{i2|1b!s1$|i2}2s!~?%}i2~2hd!s2$~i302pvpB0130i311!tq$31i321!{Z$32i332m!t[$33o").
Qed.

Lemma RZ_st_PB : forall m1 m w pv hd st (b : Z) bs X,
  RZ m1 m w pv hd st -> BRm m X ->
  PB <= b -> b + Z.of_nat (length bs) <= PB + PBL ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKit6u ()) [] "#''~p%1p%2p%3p%4p%5p%6p'2p'3g012XS10g013;S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g013YQ10Q11Q15!sE%:O1S1;pB1000S1<Q1<g014;S1=Q!s%$g015Jg0!sD$>g00X^S1?Q1:O1g016cg018DS1@f8f7f6f5f4f3O6g019Wg01:YS1Ag005[S1B!u&27CS1CQ!uD4Q!s;,C!s+'!uQ&DO1!s$1S1EO1S1F!s<3GQ!t<1!sk$CQ!sO5H!sO7!s+%EO!t;4Ig01;fS1Jp,3memp,1Sp,1pg00:HS1Kg00A:S1Lp,2dsO1!t%$!wT$MO2S1Nf8f1O;g004bS1Og00?lS1Pp,1pO1f4O2Q!s;$8FS1Qf5g00DhS1Rg00EHS1SQ1:f4O2O1O2Q1QQ!s^'Q1NO2S1TO2f3Q1@f<f;f:f9f8f7O6g004GS1Ug01=9S1VQ1Af<g009?S1W!sf'B!v|$g00P\S1Xg00P=S1Y!s8$KAS1ZQ1>f;O2g01>=S1[!s5&O7Q1UQ!sy,<@S1\!sy-2!wz+]Q1X!s%$Y!s6%^Q!sz%:O2Q!su%:!su5=GS1_!su']Q!s[+9!s[+9!s[&g01?PS1`!s`'BZS1a!s`%p,2zpp,1Sf8O6!sQ%@\S1b!sQ$!sC$f8O4!s?%AfS1c!s<,3!s<%C;S1df=f<f8O3g01DRS1e!w$'O4O2!s$,Q1@f>g01EfS1ff=g01FiS1gf8O1f7O3!w_'O6f0!u^&>Q!wK3!vE'!uc&=O2S1h!uf&!s3$i!vF/?Q!w8,!vA%hQ!sH4!vc7<!vc+<!w@+`!sV&!vY4;!vY$Q!vT%?!v>%;!vT$Q1c!s7,3!s7$df@f?!s4%ef>!vW$;!vE3!tk'@!u54!tk$>!tk+>!y,1@!uC4!ue-`!sH&!u54<!u5/@!t|%<!u5+!s7+!u5'Af@!s4%ef?!u7%!u5/Q1@fBQ1ffAQ1gf<O1f;O3!ui$>f=!xH-B!uQ9@O2S1j!uT&!s3$k!uW/C!uW4jQ!sH+`!sH&!uW4?!uW/C!uF%?!uW+!s7+!uW'DfC!s4%efB!ud$?!uW1!t['D!yQ9A!wd+A!yQ1D!ti6@!ti/D!tX%@!ti+!s7+!ti'EfD!s4%efC!tk%!ti,Q1@fFQ1ffEQ1gf@O1f?O3!uC$BfA!w@-F!u,9C!u,+C!u,1G!u,6C!u,/G!tt%C!u,+!s7+!u,'HfG!s4%efF!u:$C!u,/!t7'H!t76D!t7/H!s~%D!t7+!s7+!t7'IfH!s4%efG!t9%!t7'Q1@fJQ1ffIQ1gfDO1fCO3!tg$FfE!v<%!tS$J!tS6F!tS/K!tB%G!tS+!s7+!tS'LfK!s4%efJ!t`$G!tS,!sl'L!s[%H!sl+!s7+!sl'MfL!s4%efK!sn%!sl%Q1@fNQ1ffMQ1gfHO1fGO3!tB$JfI!u?%!t0$N!sw%J!t0+O!s7%K!t0+PfO!s4%efN!t=$K!t0'!sV$P!sV%L!sV+QfP!s4%efO!sX%O4!t^%RQ1ffQQ1gfLO1fKO3!t&$NfM!t^%cfR!sr%N!sr+TfSfO!sr%R!t#$O!sr%!sC$UfTfP!sC%S!sE%O4Q1@fVQ1ffUQ1gfPO1fOO3!sm$RfQ!t5%dfWfVfR!s_%V!sl$SO4g002j!t#$UQ1Op,1Kp,2spO2!s4$2spg005>S1l!{t$B!#A<&!s%+!#=9%m!#@n&nO1S1oO2S1pO2O2S1q!t'+g007hS1rp,1S!t-$Q1Qp,1S!#Av<2!t7-!#>M+sO1S1t!#B92!s$$2S1uQ!tH'v!tH%g008cS1wQ1r!#;u'O2S1x!tP%!#<1,KQ1]g00:eS1y!#B_%O2S1zO2S1{!s}$S1|O2S1}!uJ+!s{$\!s{,~!s{'!#7d'zO2S20!sd%21O2S22!sd1_!sd+23!sd'_!ta2>NS24!ta+O2S25!sx&6O2S27!sx1P!sx,8!s:$T!sS&9O2S2:!sS1a!sS,;!tM'!s:&!w_4mO1S2<!w4'S2=O2S2>!t'&?O2S2@!t'/g00CaS2A!{D$!t1%B!t1&!s;+!t>$RQ1SQ1>g00EhS2Cg00GDS2D!ug'!s`$EO1S2Fg00H]S2GQ!sD-S2HO2S2IO2!tX&JO2S2K!tU/J;S2L!tU-MQ1w!tU$!s;'!#84$g00LTS2N!t+1OO2S2P!t++QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2Y!}g&qQ2YQ1@f[Q1ffZQ1gfUO1fTO3fYfXfWfV!}U%!sM%UQ1vQ2XQ1@f_Q1ff^Q1gfYO1fXO3f]f\f[fZ!sV%!sM%UQ1}Q2WQ1@fcQ1ffbQ1gf]O1f\O3faf`f_f^!sV%!sM%UQ22Q2VQ1@fgQ1fffQ1gfaO1f`O3fefdfcfb!sV$!sM&UQ27Q2UQ1@fkQ1ffjQ1gfeO1fdO3fifhfgff!sV%!sM%UQ2:Q2TQ1@foQ1ffnQ1gfiO1fhO3fmflfkfj!sV%!sM%UQ2@Q2SQ1@fsQ1ffrQ1gfmO1flO3fqfpfofn!sV%!sM%UQ2KQ2RQ1@fwQ1ffvQ1gfqO1fpO3fuftfsfr!sV%KQ2RfQQ1efxfwfvfu!#Hv%0aQS2ZQ1>!#=o%yO2Q1z!#6x$!s>/xO2Q!~e,!sE4wO2Q!}I,!sE+=Q2NfvO1Q2O!sZ0!{K,Q2Cfv!}|$1S2[Q2G!s4%Q2I!#8L%!}M$!s=+1OQ2FQ2[O!#G$/@f|Q1ff{Q1gfvO1fuO3fzfyfxfw!ut%!tx-{O2S2\!uZ22\!uS?z!uS>y!uSCy!uS']Q2G!s4%!uS5y!uS/]!uS1!tZ1|!wN;2\!tr<z!trCz!tr'^Q2G!s4%!tr5z!tr/^!wE0p+01AQ1fp+01@Q1gfzO1fyO3f~f}f|f{!wK4~O2S2_!u?:_!u?<}!u?C}!u?'`Q2G!s4%!u?5}!u?/`!w1<!uC$!xh>~!t[C~!t['aQ2G!s4%!t[5~!t[/a!vr2E!vr&DQ1gf~O1f}O3p+01Cp+01B!w<$!tt%!v~2!sE$!u1=!sE%!u4A!sJ&!u7%bQ2G!s7+!u:4!s@,!u=&b!vp3!tC'C!tCFC!tC'c!t%&C!tC<C!tC/c!vX0I!vX&HQ1g!sQ&!tu%!v^$!sd$Fp+01Ep+01D!v^+!tw'E!twFF!tw'd!t]&F!tw<F!tw/d!z+4!t%4G!t%'e!sg&G!t%<G!t%/e!ux-M!ux&L!ux&G!ux%F!ux%Kp+01Jp+01Ip+01H!yX/!t]4I!t]%!t@&I!tZ<J!tZ-!si2!sA$!s&$2!s\3K!s\=K!s\'!uJ&Q!uJ&P!uJ&K!uJ%J!uJ%Op+01!x,$Mp+01L!#>#$!t8-M!t8=N!t8'g01GnS2f!#R]$!t>&S!t>&N!t>%MO3S2g!#\[Ap+01RO2S2!#\^%!s6+!#\?-Q2g!#X$7!uc$O2S2j!sc,!s6$kO7S2l!sf1_!sf9PO2!sc,PO2O7S2m!s`$`!s`'!#Qr2!vd$O6S2n!sN$b!sN%!sE%!sA$4S2o!sA$c!s>13S2p!s>$dp+01TQ2g!s>+qQ1e!ur$!u:$!tZ$!sr+rO2S2sO2S2tO2S2uO2S2vO2S2wO2g00NdS2x!uJ$X!s%'^O1S2yO1S2zO1S2{g00Q;S2|g00QfS2}Q1^Q2{O2Q1w!#N`&sO1S2~O2S30g00R>S31g00RcS32!xn$}!xz$wg00SBS33!t>$]g00SdS34!{w$]O2Q2{Q2~Q!s7%!st%5O<g00T>S36!ya$:!y1%2S37O1S3!#K1$rQ1RQ37O1O2S39Q!sQ&!z4'P!s>%:O1S3;!sV-!s7$<O2S3=Q36Q2EO1S3>!{2'FO2S3?g00TcS3@!u]$oO2S3AQ!#O<%]O2S3B!sv'o!v+&rQ1pO2!#nT%3C!s/'D!sN'!s\$Eg00UKS3Fg00UgS3G!t,%f1O3pB0000i202HapB0120S3HQ3EQ3F!si'!t-+pB1!sF$If1Q34g00VKg00W1!t7'O2Q3BeS3JO1S3KQ3Cg00WRS3Lg00X2S3MO1Q1?Q3MO1g00Y>S3NQ1>!s3%\S3O!s3'Z:S3Pg00Z^S3Q!s;'[IS3Rg00[hS3SQ3Sg00\HS3Tg00\hS3U!#LH$]SS3V!xM'S3Wg00^6S3XQ!s<%!xR%YO4g00^]S3ZO7g00_=Q!t6&Q3TO2S3[g00__f0f2!u^%`QS3\g00a1S3!yM$ZQ!s6%kf0f!um$]O3dg00bW!tJ$rf1O3O4S3^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q30f0i247__arith!s<$4i256__sat3!s6$5i26!s6%2!s6$6!s<'75cstr1!s5$7i28!s5$0!s5$8i294cstr!s4$9O4Q2|Q2}Q2{!}=-XQ2{O1S3_O1S3`O1S3aO1S3b!z%%2~!#Xi&4O1S3cO1S3dO2S3eQ31Q!},1Q33!|j'5Q3bQ3d!|s&!sX%fO<Q38Q39Q3;Q3=Q3>Q3?Q3AQ3DQ3HQ3IQ!yU$Q3LQ!yK/Q!yF&Q!yA&Q3P!x#,RQ!y,$Q3TQ!x{$Q3YQ!xf+!tE%gO4Q3ZO7Q3[Q3^!wY%!wM%!wD'ef!vM%4!vq%!v}/!vt%!vk%!vc'S3h!ya$c6S3ig00d>S3jg00d!#<a$>O2S3kQ1^g00e:!#\e$1Sp,2spp,1p!#7G%2dsO6S3lg00fN!s^%!|_$rO4S3mO4Q3jQ3kQ2{Q3lQ3mO4S3nO2g01HIS3oQ!#D[$T!#:VES!#91-SO2p!#<L/EQ!#5H-NO2S3pO1S3q!#4p,!s7$rO2S3s!#5K2Q!#5K$tO1S3u!sY-t!s>%v!xRz!~J%!uh%O2S3wg00meS3xQ3w!x\C1O!vJ,!sh'!xnCS3y!xq/S3zQ3qQ3sQ3uQ!u[=p-0!t|$!ua1g00jVS3{Q1>f!u3$|Q!#5Z+k4S3}!up7g00oQS3~!v49!vKFrO2S40Q3Xg00mBS41!s<$3O2S42!vQ&g0105S43!ss7f3O6S44O7g00nLS45Q3S!wmC40Q3xQ!t,+S46O8!w];i2:4__x1pB012:i2;4__p!s4%;!vf&1U!#;A$f0O2f!#D'%1r!vb$47!#:I,:!s+$;f0Q1|!|-+ffO3!xRA!xO/!xLC@!#?v&7O1S48O2S49Q!#=<'48!#=<+lQ1]!s7$S4:!#=G'4!$+~&4<!#<b%!#=2$48!#=2+!#=+%4=!#=+/!sk,!#=+%4>Q3KQ4;f4Q3JO1S4?!z7,!s%$g00fnS4@Q3Mg00gNS4Ag00h:S4B!sD%hcS4C!sR$^O2S4DQ!s?$Q!s:&!$$$%2S4E!s9'YO2S4FO3S4GO3S4Hg00iLS4IO2!{Q'O3S4J!{V/8S4K!zJ$!{\$2O2S4Lf1Q!s;&!~Y%f3Q!sK/!zX$Mf3!sE'O4O4O4!~~,}!{pU!{Z&!#k4%2S4Ng01IYS4Og00nnS4P!tM$W!sO'tO2S4QO3S4R!{%+SQ!{a+!tP:!}Y9!|d:5O6S4!u,Ag00l<S4!u8%2Q4RO3S4VQ3xg01J@S4W!u'&11Q1n!wB%X!t}&O7Q!}_I!t'+!ux%wQ4NO3O3S4Y!}x$!t1+8O3S4Z!v'+[O8!~0=!~$'<4__x2!s4$<i2=4__x!sB%=!~<1!s%$2ZQ1>f!#m3%f2O2O3Q1Uf4!{e$Q!s?+!y3$\O2!#ov&4]!sG&2!sG$!#7}$f3O2O2!|A1!#3&0<!s+$=!#36+x!#]\+!#</+]O2!#3M+PfiO!#3=$4i2>!#Bn$!#3G$>!#3_4i2?!sH%!#3{$?!sN-!#3uOK!~20!|i,!|?&!s+&Lf2!|;,f!#<A'!|CF!#9LU!#8&%!|7%4O2S4^!#<g&!{Q:4O6S4_!zQ/!}yW^!#9I/!sr+46!zIE!zA%!z3%S4`!z6-UQ47f2O2Q1Of!#9Q-2!yPB;S4af0Q29!#tF'p+01VfZ!#AQ$!xz%!#9gGS4b!xsB49Q4<Q4=Q!#8@&Q!#893!y3>!#6b&2!#6\%!wx$cO4S4d!#7-'4Mf4!#6l-!yMZ!xm:6O6!#43G!yh%sO!#4;&!s7&DO2S4e!#@[&MO2S4f!#4Q$g!y$$!#5I6!yvW!#5`'NO3S4h!t&$g!z+3!siA!s[%!#5|&!zVP=i2@4__x4!s4$@!zj'i!xT3!#5i,2Q1Kf3!v1&jO2S4k!#5l%!#62&!{@%Qf3Q1Kf4!sP$O2S4l!sH+2!#6N$m!#6%J@!{c'nf0Q28Q!$Bq,!$An'R!#Js+XO2!|#%Yf]!#KJ$7!|#->!|,:!#6';S4o!|9B!vH0!|#+@Q3MQ4A!#@m/2{O2S4p!s:1yO2S4qQ!#@q$rO3Q4IO2S4s!si4!s^2zO2S4t!s:'DQ4EO3S4uO3S4vO3S4wQ!#AZ0O3!#7n8!#A;,6O2S4x!}M/S4y!#85-S4z!#A~A7O2S4{f5!#A~Og00kXS4|!|OVV!#8f,mO2S4}!#NO'!}/F}!~T15O2Q!~F'~!#Jk050!~IE!#C4E!#4@K!$2-%2S51Q4^O3S52!t_$~!t_+3!t;a}Q3xQ51!su+4!#:{+!wNWY!su0!sSA!uA&!vz,5!#4f$S5!#<EP!#CX$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x7!s4$!#Jn$!s%3g011aS57!#4L%0!#Cz%6O2O2!$O/%Q1Qf4Q1Kf5!#5O$58O2S59f0O2S5:O2S5;!#Dy%!#D?$]f7!#Dy$!s`%f5O2S5<Q1Qf6Q1Kf7!#5k%O2S5=Q1Of7!sH%>Q!tT+4!#E/-5!tY$6!tY+6!|t$5?f4O2S5@!#6C3!#6OHA!s+$B!s+$Cf0!#Ea-!#6_@TO2O1S5Ap+01U!#F6+Y!#F6-6fL!#[?'PO;!#7#,!#6m-!#^#0@i2D3Ap!x\%DQ2fQ2lQ2wQ2xQ2yQ2{!#b'&y!#kl+B!$;?,5B!#eO$5C!#a`9yQ5B!#aW%5B!#k]+5!#a]~!#a]'V!tE+3XQ3Y!|6+!#[|95C!#aZPQ3hO4Q3i!#`U&y!#`U&Q3nO2Q!#`P-!#s902hQ2ip!#`2/A!#J>F!v,bWQ3xQ3W!u}C1O!tu$]!#^qD!v,/S5D!#^n\Q!#^_+!#E`R6Q44!#JC1!#4zE;S5E!#\a,O!#\a-!#\W6S5Ff0Q21!x8+fb!#\Zm!#InF!#@#0g01JcS5G!s1%KL!sK$]O2S5HQ4DO3Q4G!#@c%!#ZN,5I!#?s>!#?@+MO4S5J!#Px[!#:Q?NQ4O!#ZC,DO1S5KO2S5L!#:7'M!#YuZT!#XPPWQ5LO3O3S5N!#J};!svQ!#YH%5O!#J</S5P!#<PU!#Y&7f2O3Q!#XW,4\!#XKMS5Qf0Q1~!#XN6\O2!{A,Lfe!#XN&!s+$!#I5SQ4bQ!#I8_!#HV<!{Y$Q5HQ4tO3Q4uO3!{N4O3S5R!{P>4xf4Q4{O4!{H2!{n3!#H&$5O2S5SO4S5T!{bE!#CLV!z<&!#Gi'!#FsF!|2E!#F$D!#ESa!{K%!#ES+!#D~+U!#D~V!#Dv$!#Dn$!#Df=Q!#C{+f7O3Q5=Q!#CH4]!#CC,!#C0hS5V!#C3B!#By3X!|a/6fH!#By9!|S<O@i2E3Ap!#9]$EQ2fQ2mQ2vQ2xQ2z!#By,z!#By+M!#Bl%W!#Bl9zQ1M!#Bl%1M!#Bl~!#Bl54f!#BdIW!#Bd`z!#Bd<!$6702jQ2k!#Bd+f|Q!#@QHQ5EQ!#>M$6!sy+f^!#>M~!#>M5!#=b9!#a:+5J!#=My2<O2S5!#;s&S5Y!#=E~!#=E0X!#8'$Z!#=E:!#<WXQ5Qf0Q23!$Gd+!}{,[O2!xR,Hfa!#;^~!#;^>!#:o:yf2!xh27Q4{O4!xj$!#:P{Z!#:PU!y=,!#8ok5Vf0!w{/!#7;EW!x>/6fD!#7;9>i2F!#r4$!xF%F!x:5O@i2G3Ap!sW%GQ2fQ2nQ2uQ2xQ2{Q3_!$6E+3_O!$5}-DO1S5[O2S5\!$5uB_Q5[!#SD&!sX$]!$5u~!$5u6!tE%^!#7[C\!#7[Q!v;%3_Q!$9:&5[!$71$5_!v39!v&%5]!$9&&!$8w~!$8w'5^!v$$!$8lC5_!uuQ!#:O%n!#:R%3_!#:R&O2g01L5!#:Q+!$I$6P!#:S,x!$IT$!sT?O6e!#:uP!%$S+fV!#:uO2;e!#:y_!#Ull4!#9RI!$D&%=O2O3S5`!#OnW!s]&!#rk+!#V~F!#V{'f1!#d2'2=O2S5a!#r91!s=$!$232!$4n+2;!wt,Y!wt0!#:=T1!$oe/g01MGO2S5b!tL$eQ4b!#Xx$!z=$!s7$o!sY%!s7$Q3rO2S5c!sS&!#;'O!#OT+v!#O3$!#Oe2tQ!#q\'!#OO0d!#;^2d!#;?%S5e!#;Bv!yP&e!#o&&}!#nz&5f!#j~/!yIHe!z$6!#o&\NQ51O3S5gQ3xQ5f!tW'!t$`e!tv$N!#Cs'h!#PB``!su0!sSBg!vo0!#Pl$!#>vZ!z/3!#P@$4lf0!|w%5a!$2h%1OQ4mQ59!s1$f5f3O2!#Pm+3!}B$!#n^&5<!sZ%!#PgRf0!#@9?!~''6!#@&,8!~5-Fi2H!#@&$!}s%H!~#6!u$%5b!}`&!s3$c!${2,O2eO>i2I3Ap!~r%IQ2fQ2oQ2t!#@N&a!#@N,a!#@N/5O1S5iO2S5j!#@NBaQ5i!#@N&!sX$k!#@N~!#@N7!tE$l!#=WCj!#@NXa!#@N+i!#@N%m!#@N9!v&$5k!#@N~!#@N4l!#@NIm!#@N`a!#@N/NPQ1=Q2OQ1=!$e+/U!$e+%P!$+Y$OO3S5n!%#j-!%Bb70O2S5o!%93%!s3$pO7i2J1!$]'$Jg01Nn!$l8+PO1!tF+!tC%!t/=5oQ5pO!#zF$JftQ2Of:O6!sb,T!sb>2P!ta%Q2OO2S5qO7!#Vi+U!s^A5qp!#CL'f0!$Sc/!sr$rO1S5s!#<Z$Q1RQ5r!$#{$t!$S`2R!s>%uO1S5v!sV-u!s>%wQ!$QI0Q5sQ5tQ5vQ5w!#D4D!%+L,fR!#D5O!t5A!#X+C!{X3!#=o%L!$@=e4_!#;6AhQ3X!#D074[!$>yN!$>v-f!#`%$Qf0f!w\$x!#Cf2!$#[,2!$Ed4!#9?0;f0Q2MQ2P!wc-UO4!wc-!#C|T!y+G4`Q!$@U6Wf[!zF%5!tP-!y5xQ4iQ!$9BIY!$9B&Zf^!}|$!$9B`!t~B1!#ZJ4!#Ej3z!#Z'`50!ztE!#Z-,!#^O-6!#Y_`!uT77Q5:Q1OQ5xf4!{--3!$/?$yQ1Qf5Q1Kf6!$0?'Q1Of6f4!#B$0!{\-!sm$S5zf5!st+5f6O2S5{!#B@X!s+$B!#BF8!y@/U!y@'V!|`17!#7F'QO9!yR%i2K!#BS$!s6%Ki2L7!s6$1!#<#$L!yO5O@i2M2Zi!s4$M!#:=+!#9Z$b!#;^+T!#;^%O!t[%NO3S5|!$vk'PO4ei2N3Ap!s~%NQ2fQ2pQ2s!#C1&`!#C1,`!#C1/mO1S5}O2S5~!#C1B`Q5}!#C1&}O2S60!#C1~!#C17!tE$1!#@:C~!#C1X`!#C1+}!#C1$62!#C19!v&$60!#C1~!#C1361!#C1H62!#C1``!#C1+!#p&-!%E#,!#@?13<!wo$j!$,A$OJf0O1g01Oj!|-%1Q1rO4i2O1ipB012Op!#]3+pQ!$i{H!#?[+J!tW,!#?[Q!$Rxg1!$Iz4qQ4H!#Vx3!$#D>!#kT/5Q5SO4!$H$-!#kw'!s+&c!sC/S63!$HT0f!t18M!sw0!s2:O!#rQa!$Z[-2Q5KO1O2S64!#Ua&65!#WZh64O3Q4O!$Go35!t>%6!tQ,3cO1O2O3S67!tS+8!#t'Z!$W#87O6S69!#arI67O3S6:!#aj:!$d$$!#<n_;!z^6!$9b$4!%#Q$1>Q1Qf2f5O2Q5y!$d6$!#<Q&2Q5<O2!#EC,5z!$2I6!#<;H;f0Q2B!%5m%ZO1Q2H!%5k5ZO!%8F%!}z+<f@fU!#<2&!s+$!#v3~!#v311!~/8CQ1>Q3_O2S6;Q4w!~:'!sM26;!#bP8!~XL6!$2^%9O2O4!$TL-!~_2!sL%8O2f9!sJ-9!~cE{!sW;f3Q5S!~^G!#EEY!{Y&!#EE5!t6:!#31D!}~-!$P]$!#xnfi2P4__x8!s4$Pi2Q4__x9!s4$QQ!yG>!#F`'1Qf0Q5?!#a$$!#Eq%rf9!}1/3!%vC$Qf8!xW$3!|v${Q1Qf7Q1Kf8!#G&/8!$3X$!}W'5!#G&-!$Qp$7!#G#'7!y%$5!#F|;!$43U!s+$P!s+$Qf0!~&&V!~&,!#br=!~E1V!~E46f8f<!#>7'PO>!~O-Hi2R!#Ga$!~/%R!~A5O@Q1cQ!#Fr/3ei2S3Ap!#3%$SQ2fQ2qQ2rg01QEQ1AQ1GQ1HQ1IQ!%~I2Q!$M#$Sp+01Lp+01JO<!%yB$RKS6<!sb/!sN%!s^&!sV$O8!sQ%SWS6=!#AS%S!#vH&L!%zI&TbS6>!s8%1!s8%V:S6?!sV-p!sV0WDS6@!tw,+01SO3!sA%XLS6!t4,g01YQS6B!%GQ$!s?&!&#P/3Q19g00MnS6C!zE$;!s{%f0O1Q45Q1:O1S6DO3O1S6EQ!sK++01Uf1O1Q!sB%!yR%i2T1x!y#$TO2!s$/!tL$!vI4T!vI/M!vI$Q!vD+T!vD'M!%m%$!v?%M!v?$Q!v:+T!se,!sL%!v51T!uo/!sx$Q!v'1T!v'4Q!u\2V!u\4!uW5!%EM%VQ5np+01QO3f0!uf6V!uf/O!uf2W!#|N+!uf-P!uf2W!se'P!uf8W!uR/W!uf6W!ufDY!ufH!u/-X!u/'Q!u//Q!u/2X!u/'Q!u/8X!ts/X!u/6X!u/DZ!u/D!wm&Z!#S,%Y!#S,%T!#S,$S!%O'$U!x'%!uT'Z!uT'S!uT/T!uT2[!uT'T!uT8[!u@/[!uT6[!uTD]!uTF!tl'U!tl2\!tl'U!tl8\!tX/\!tl6\!tlD^!tlB!w@&^!w@&]!w@&X!#a+%!w@%Y!w@%!$5n%!u91_!u9'X!u98_!t}/_!u96_!u9Da!u9D!t]-`!t]'Y!t]8`!tI/`!t]6`!t]Db!t]@!vn&b!vn&a!vn&\!vn%[!vn%]!vn%!u&'b!u&'[!u&8c!tn/c!u&6c!u&De!u&B!tB4d!t-/d!tB6d!tBDf!tB>!vD&f!vD&e!vD&`!vD%_!vD%a!vD%!tg1f!tS/g!tg6g!tgDi!tg@!sn'h!t&6h!t&Dj!t&<!ui&j!ui&i!ui&d!ui%c!ui%e!ui%!t;$j!tO6k!tODm!tO>!sl'l!slDn!sl:!u;&n!u;&m!u;&h!u;%g!u;%i!u;-n!t9C21!t9:g01ZZ!sG$p+020!ut$!v5%+01lp+01I!#vN/jO2S6FO1S6G!#uv+!s7%HO2S6I!#vQ2m!#Vu$JO1S6K!sY-J!s>%L!#p0Q22fv!s}%!#p0N6GQ6IQ6KQ!t>8!#p0c24!#in%25fyp+01o!#p0a1!$i|%!wK$!$/y$wf0!$8#%l!#k9/k!%dd$S6MO2O2g01\4!y$$f1!w~0lO2S6NO1S6O!wK-N!sa%P!w{3o!s>%QO1S6R!sV-!%PH$6S!w{;p-0!s%2Q!#V;Aq!%'A,F!$ar+!$9e5G!$9e66T!#V>=63f5Q4M!#``3!sP55S!#a7;!#{u,!%'UP!%=8X!#`&$6O2S6UQ!%#3M1Q3X!#_0%6UQ66O3S6VO!$:lg6!%,4$!tn%Q!$<V%5L!$<V&6!$tn'!#cE_QQ3xQ6U!sr3!#YI969!s@;!#bg98O6!sXR9!sXT:!sXT;!sX=!yTXQ!yIT!x++O!%D2;<O6O7!s$-!#e[ci2U4__p!%J}$Ui2V4__p!s`%Vi2W4__p!%<:$Wi2X4__p!%-S$Xi2Y4__p!%-S$Y!#3rD1UQ1Of3!#6>+5yO!#f9&<Q4k!s1$f3!#fk$7f8Q57f9Q57f:Q57f;Q57f<Q5!%s2$Of4f3!sn%3Q59O2O2f=O!#Oy,!#<C'!s+/!#g+C!s+$U!s+$V!s+$W!s+$X!s+$Yf0!tM+!$?m+!%WN$f8Q2>!#B%&1O!#\%,!sF+!&:40!#\`/25O!%x\'!sk-!$Z#'!t2,5!sE/\!sE40!sE/W!sE31{!sE,p!&Vs$!s@'u!s@,g00NGS6X!%eC&KO2!sO,!s=+2FR!tz'!#<g,3O2O1S6Yp+024!#=<5f8!$#b$n!#:t$!#_,-!#x7B3i2Z2Hx!z'$Z!s+$Tg01]Kg01^U!#<A$1p+01kQ6HO3e!#?JA!#@b$!#;P/J!#iqK4Q4c!#ij3!#:A/M!#:,D!#sfh2!#sf'5!%H0Q2Q3x!s[,!#3JV!~;1OQ1r!}I$2!#gb&!&ah$4mO3Q1Of2!~M$!}GG!#f:&23!#q>923!|=%fUfY!$h?/!#ENB19!#CN,g01_iS6ZQ18f0O2S6[!{K$Q6[Q!#CC$f3f1Q6OQ6PQ6RQ!#BD<!u~1>Q!#A;,!$SjD!#9N95h!x,BN!#?G+4eQ4}O3S6\!#?Gi\!#?G,!$mu&51!#?G']!#?Gg2!$U8/!sr,~!sr\!$S=H!vX%!u;+!$S=p!#;%&1!#6-$1!#;%01Qf1Q4j!s8&!#zu%!sY'4!sY%4!$8L$58!#:eXf0Q!#6|4!{J%8O2!#7-+!#7+-8!|PMO2!#6~-O;i2[3_H!#>N$[i2\2MP!s2$\f1f0O2n20110!s#$12!s/&i2]1H!sK$]i2^3_H!#?B$^!sX=!sS'_3_H!wV%_!sSE`3_H!t{%`!sSEa3_H!%p6$a!sSEb3_H!s3%b!sSEc2_!uc%c!sR'1!sR6212]fj!#L5$!s$'!&7H%!&2Y&!&2L36ei2d3Hol!t,$di2e3Hao!s3$e!tf+0!tf;f4Eout!s4$f!sTEg3Ein!s3$g!sSEh2Lh!s2$h!v=Ei2Lp!s2$i!sREj2Lw!s2$j!sR?2!sR$k3HIN!sS$ki2l4HOUT!s4$l!u5Em5Hstrm!s5$m!tdEn3HP!#|~$n!sSEo3HHD!s3$o!sSEp3HPV!s3$p!sSEq2HW!s2$q!sREr2HS!s2$r!sREs3Hs!wh%s!w<Et2HC!sR$ti2u2HM!s2$u!w9Ev2Z!zw%v!sRC!s+$M!sxEw2Zs!s2$w!sREx2C!zn%x!sREy2C!v+%y!vYEz2C!zn%z!vXE{3Hb!#4/${i2|3Hb!sl%|i2}2H!yu%}i2~2HR!s2$~i301XpB0130i312b!uc$31i321b!s1$2i332s!~?$33i342hd!s2$4i352pv!s2$5i361!tq$36i371!{Z$37i382m!t[$38o").
Qed.

Lemma RZ_st_frame : forall m1 m w pv hd st (b : Z) bs,
  RZ m1 m w pv hd st ->
  sp - K <= b -> b + Z.of_nat (length bs) <= sp - FR ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKit6u ()) [] "#&}\p%1p%2p%3p%4p%5p%6p'2p'3g012XS10g013;S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g013YQ10Q11Q15!sE%:O1S1;pB1000S1<Q1<g014;S1=Q!s%$g015Jg0!sD$>g00X^S1?Q1:O1g018DS1@f7f6f5f4f3f2O6g004bS1Ag00NGS1Bp,2spp,1KO2S1Cf2O2Q!sC$8FS1Df3g00DhS1Eg00EHS1FQ1:f2O2O1O2Q!sc+2FRO2O2f2Q1@f:f9f8!tB%!t<%GS1Gg01=9S1Hg01:YS1If:g009?S1Jp,1pO1g005[S1KQ13!s3$P\S1Lg00P=S1M!s8$KAS1NQ1>f9O2g01>=S1O!s5&O7Q1GQ1HQ!s~&<@S1P!s~%Q1K!wK$!wC&QQ1L!s%$M!s6%RQ!sz%8O2Q!su%8!su5=GS1S!su'QQ!s[+7!s[+7!s[&g01?PS1T!s`'BZS1U!s`%p,2zpp,1Sf6O6!sQ%@\S1V!sQ$!sC$f6O4!s?%AfS1W!s<,3!s<%C;S1Xf;f:f6O3g01DRS1Y!w2'O4O2!s$,Q1@f<g01EfS1Zf;g01FiS1[f6O1f5O3!wi'O6f0!u^&<Q!wP'Q!wK&!vE'!uc&;O2S1\!uf&!s3$]!vF/=Q!w8,!vA%\Q!sH4!vc7:!vc+:!w@+T!sV&!vY49!vY$Q!vT%=!v>%9!vT$Q1W!s7,3!s7$Xf>f=!s4%Yf<!vW$9!vE3!tk'>!u54!tk$<!tk+<!y,1>!uC4!ue-T!sH&!u54:!u5/>!t|%:!u5+!s7+!u5'?f>!s4%Yf=!u7%!u5/Q1@f@Q1Zf?Q1[f:O1f9O3!ui$<f;!xH-@!uQ9>O2S1^!uT&!s3$_!uW/A!uW4^Q!sH+T!sH&!uW4=!uW/A!uF%=!uW+!s7+!uW'BfA!s4%Yf@!ud$=!uW1!t['B!yQ9?!wd+?!yQ1B!ti6>!ti/B!tX%>!ti+!s7+!ti'CfB!s4%YfA!tk%!ti,Q1@fDQ1ZfCQ1[f>O1f=O3!uC$@f?!w@-D!u,9A!u,+A!u,1E!u,6A!u,/E!tt%A!u,+!s7+!u,'FfE!s4%YfD!u:$A!u,/!t7'F!t76B!t7/F!s~%B!t7+!s7+!t7'GfF!s4%YfE!t9%!t7'Q1@fHQ1ZfGQ1[fBO1fAO3!tg$DfC!v<%!tS$H!tS6D!tS/I!tB%E!tS+!s7+!tS'JfI!s4%YfH!t`$E!tS,!sl'J!s[%F!sl+!s7+!sl'KfJ!s4%YfI!sn%!sl%Q1@fLQ1ZfKQ1[fFO1fEO3!tB$HfG!u?%!t0$L!sw%H!t0+M!s7%I!t0+NfM!s4%YfL!t=$I!t0'!sV$N!sV%J!sV+OfN!s4%YfM!sX%O4!t^%PQ1ZfOQ1[fJO1fIO3!t&$LfK!t^%WfP!sr%L!sr+RfQfM!sr%P!t#$M!sr%!sC$SfRfN!sC%Q!sE%O4Q1@fTQ1ZfSQ1[fNO1fMO3!sm$PfO!t5%XfUfTfP!s_%T!sl$QO4g002j!t#$GQ1Ap,1Kp,2spO2S1`!s7$2spg005>S1a!{w$Kg007CS1bQ!s%0!#=A%cO1!s/%dO1S1eO2S1fO2S1gO2S1h!t6+g007hS1ip,1SO2Q1AQ1Dp,1S!#>7&!s%+b!s+1b!s2'!t=&j!t=%!s$42S1kQ1fO2O2S1l!tE%g008cS1mQ1i!#;}'O2S1n!tM%Q!#@c,:HS1oQ1Qg00:eS1pp,2ds!sT%qO2S1r!t&$S1sO2S1t!uL+!t$$P!t$,u!t$'!#7q'!sd$v!sd&wO2S1x!sd1S!sd,y!sd'!#4='!ta&>NS1z!ta+O2S1{!sx&|O2S1}!sx/g00?lS1~!s}'!sz'~!sz+g00A:!st&!wE$4O1S20!t#$21!vc'22!tv1U!tv+23!sz'!s:&!x24c!w_,S24O2S25!t~%26O2S27!t~2CaS28!{w$!t-%9!t-&!s;+!t;$EQ1FQ1>g00EhS2:g00GDS2;!v5'!s`$<O1S2=g00H]S2>Q!sD-S2?O2S2@O2!tX&AO2S2B!tU/J;S2C!tU-DQ1m!tU$!s;'!#8g$g00LTS2E!t+1FO2S2G!t++HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2P!~B&hQ2PQ1@fYQ1ZfXQ1[fSO1fRO3fWfVfUfT!~0%!sM%GQ1lQ2OQ1@f]Q1Zf\Q1[fWO1fVO3f[fZfYfX!sV%!sM%GQ1tQ2NQ1@faQ1Zf`Q1[f[O1fZO3f_f^f]f\!sV%!sM%GQ1xQ2MQ1@feQ1ZfdQ1[f_O1f^O3fcfbfaf`!sV%!sM%GQ1}Q2LQ1@fiQ1ZfhQ1[fcO1fbO3fgfffefd!sV%!sM%GQ22Q2KQ1@fmQ1ZflQ1[fgO1ffO3fkfjfifh!sV$!sM&GQ27Q2JQ1@fqQ1ZfpQ1[fkO1fjO3fofnfmfl!sV%!sM%GQ2BQ2IQ1@fuQ1ZftQ1[foO1fnO3fsfrfqfp!sV%BQ2IfQQ1Yfvfuftfs!#IQ%0aQS2QQ1>!#>J%wO2Q1q!#7S$!s>/vO2Q!#33+!sE4uO2Q!}o,!sE+=Q2EftO1Q2F!sZ0!{K,Q2:ft!~J$1S2RQ2>!s4%Q2@!#9#%!}J$!s=+1AQ2=Q2RO!#G[/@fzQ1ZfyQ1[ftO1fsO3fxfwfvfu!ut%!tx-yO2S2S!uZ22S!uS?x!uS>w!uSCw!uS'TQ2>!s4%!uS5w!uS/T!uS1!tZ1z!wN;2S!tr<x!trCx!tr'UQ2>!s4%!tr5x!tr/U!wE1~Q1Zf}Q1[fxO1fwO3f|f{fzfy!wE4|O2S2V!u9:V!u9<{!u9C{!u9'WQ2>!s4%!u95{!u9/W!w'=}!x_>|!tXC|!tX'XQ2>!s4%!tX5|!tX/X!vi-p+01CQ1Zp+01BQ1[f|O1f{O3p+01Ap+01@f~f}!vu3!s?$!u'=!sE%!u-A!sJ&!u1%YQ2>!s7+!u44!s@,!u7&Y!vg3!tC'A!tCFA!tC'Z!t%&A!tC<A!tC/Z!vR0G!vR&FQ1[!sQ&!tu%!vX$!t[$Dp+01Cp+01B!v^+!tw'C!twFD!tw'[!t]&D!tw<D!tw/[!y{4!t%4E!t%'\!sg&E!t%<E!t%/\!ux-K!ux&J!ux&E!ux%D!ux%Ip+01Hp+01Gp+01F!yX/!t]4G!t]%!t@&G!tZ<H!tZ-!si2!sA$!s&$2!s\3I!s\=I!s\'!uJ&O!uJ&N!uJ&I!uJ%H!uJ%Mp+01Lp+01Kp+01J!#<h$!t8-K!t8=L!t8'g01GnS2]!#S%$!t>&Q!t>&L!t>%KO3S2^!#]#Ap+01PO2S2_!#SS$!s6+`!#Wm,Q2^!#XL7!uc$O2S2a!sc,!s6$bO7S2c!sf1S!sf9NO2!sc,NO2O7S2d!s`$T!s`'!#R>2!vd$O6S2e!sN$V!sN%!sE%!sA$4S2f!sA$W!s>13S2g!s>$Xp+01RQ2^!s>+hQ1Y!ur$!u:$!tZ$!sr+iO2S2jO2S2kO2S2lO2S2mO2S2nO2g00NdS2oQ1MQ1Rg00Q;S2pg00QfS2q!s<%O2Q!#LS%QO2S2rg00R>S2sg00RcS2t!xN$q!xZ$mg00SBS2u!s`$ig00SdS2v!{W$!tU$w!v[$QQ!s:&!sw$xO<g00T>S2y!yD$!yA$KO2S2zO1S2{!yt&1EQ2zO1O2S2|Q!sQ&!yo'N!s>%}O1S2~!sV-}O1S30O2S31Q2yQ2<O1S32!zm'=O2S33g00TcS34!xH$eO2S35Q2r!sk'e!ut,fO2!#kF%36!s/'7!sN'QO2S38g00UKS39g00UgS3:!sz%f1O3pB0000i202HapB0120S3;Q38Q39!si'!t-+pB1!sF$<f1Q2vg00VKg00W1!t7'O2Q2reS3=O1S3>Q36g00WRS3?g00X2S3@O1Q1?Q3@O1g00Y>S3AQ1>!s3%\S3B!s3'Z:S3Cg00Z^S3D!s;'[IS3Eg00[hS3FQ3Fg00\HS3Gg00\hS3H!#Ki$]SS3I!xE+3Jg00^6S3KQ!s<&!v,$LO4g00^]S3MO7g00_=Q!t6&Q3GO2S3Ng00__f0f2!u^%`QS3Og00a1S3PO2Q2QQ!s6%kf0f2O2Q3PO3dg00bW!tJ%f1O3O4S3Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2rf0i247__arith!s<$4i256__sat3!s6$5i26!s6%2!s6$6!s<'75cstr1!s5$7i28!s5$0!s5$8i294cstr!s4$9O4Q2p!|'$R!#n1&!s%2RO1S3!s'$SO1S3TO1S3UO1S3VO1S3WO1S3X!zA&QQ1KQ1b!#SW$3YO1S3ZO2S3[Q2sQ!}=1Q2u!|w'xQ3XQ3Z!}$&!sX%\O<Q2{Q2|Q2~Q31Q32Q33Q35Q37Q3;Q3<Q!ym$Q3!y[%!yc'Q!y^&Q!yY&Q3C!x?,EQ!yE$Q3GQ!y;$Q3LQ!x~+!tE%]O4Q3MO7Q3NQ3Q!wq%!we%!w\&3[f!ve%4!w1%!w=/!w4%!w'%!v{'!yv$c6S3^g00d>S3_g00dZ!y2$>O2S3`Q1Mg00e:!#\v$1S!#u=&p!#74%2dsO6S3ag00fN!s^%!|t$iO4S3bO4S3cQ3_Q3`Q1RQ3aQ3bO4O2g01HIS3dQ!#=x$R!#:CEQ!#8v-QO2p!#<9/EQ!#5R-LO2S3eO1S3f!#4z+!s7%gO2S3h!#5U2OO1O2S3iO1S3j!sY-i!s>%k!xOz!~I%!uh%O2S3lg00meS3mQ3l!xYC1A!vJ,!sh'!xkCS3n!xn/S3oQ3fQ3hQ3jQ!u[=p-0!t|$!ua1g00jVS3pQ1>f!u3$qQ!#5o+k4S3r!up7g00oQS3s!v49!vK@JQ3Kg00mBS3!}a$13O2S3u!vF&g0105S3v!sh7f3O6S3wO7g00nLS3xQ3F!wbDJQ3mQ!t,+S3yO8!wR;i2:4__x1pB012:i2;4__p!s4%;!v[&1G!#;K$f0O2f!#Ce%1i!vW%z!#:S,:!s+$;f0Q1s!{{+ffO3!xGA!xD/!xAC4!#5_&7O1S3{O2S3|!#=F+3{!#=F+aQ1Q!s7$S3}!#=Q+~!s/&40!#<l%!#=<$3{!#=<+!#=6%41!#=6/!sk,!#=6%42!yw$~f4Q3=O1S43!z+,!s%$g00fnS44Q3@g00gNS45g00h:S46!sD%hcS47!sR$RO2S48Q!s?$Q!s:&!$$-%2S49!s9'MO2S4:O3S4;O3S4<g00iLS4=O2!{F'O3S4>!{K/8S4?!y$$!{Q$2O2S4@f1Q!s;%!sA/3O2S4Af3!~c'O4S4B!s5/O4!~v,r!{hV!{]%!#k2%2S4Cg01IYS4Dg00nnS4EQ!#9+%!sO$3YO2O3S4F!{%'4GQ!{a+!tM:!}N:!|d95O6S4H!u&@g00l<S4!#:a$uQ4FO3S4JQ3mg01J@S4K!u$&11Q1d!wB%L!t}&O7Q!}_H!t',!uu%lQ4CO3O3S4MQ3mQ!t1,8O3S4N!v'+OO8!~0=!~$'<4__x2!s4$<i2=4__x!sB%=!~<1!s%$2QQ1>f!#m+%f2O2O3Q1Gf4!{e$D!s?+!y=$PO2!#l7&4Q!sG&2!sG$!#7r$f3O2O2!|A1!#3&0<!s+$=!#36+n!#]5+!#;|+[O2!#3M+PfiO!#3=$4i2>!#Bx$!#3G$>!#3_4i2?!sH%!#3{$?!sN-!#3uO>!~22Q!|l,!|R'Bf1Q4@!|+Fs!|C\b!|C+RQ3m!s<'4O2S4S!#<X&4H!z2/!}WUg00l_S4T!uJ$SQ4RO3!#9:/!t&,y!z:E!z2%!z&/S4U!vf01GQ1Af1f2O2f3!#9H%Bf3!s6$!#9X+2!yWIS4Vf0Q1g!$9|'p+01Tfn!#BK$!yK&!y;5!x}5S4W!y$C|Q40Q41Q!#8M&Q!#8F&!uU1>Q44Q3@Q45!#7|/3RO2S4XQ4<O3Q!#7_2Y!yq3!#7P+!#7J$!x`$Z!#7;Q!#5lO6O6!zPHjO2S4[Q3mQ!#5I7!#8nU!#5`+CO3S4\!t&$!zL%[!zL$!zF4!|unJ!t<$R!t1+!v;97O6S4]!#8%K!u9%!#7Z&O8!|EQi2@4__x4!s4$@!|S%i2A4__p!#7y$AS4^!z56!#7Z%f3!#7H%!#7f&!$Br$Bf4!#7C%!#aW&!yk%_!$?n$!sQ$3!s9%`!#7f6!};=@!}A%!s+$AS4af0!$'u$FR!$DE%4bQ1`!$Cq+!#aS&:p+01VO2!#a+$Wfqp+01Sp,3HKFO9!}q->!}w:!#8&;S4c!~'A!vY4!}tDUO2S4d!s:1TO2S4e!s:'XQ49O3S4fO3S4gO3S4h!~F%!sw3!sl2SO2S4i!s:'8Q!#Cm$jO3S4k!#315lO3!#332!s+%Zf2!#33%6O2S4mO4S4n!#Cw78O2S4of5!#3S+f3!sA&7O2S4p!#3dEg00kXS4q!~M[!~?%!#3Z%cO2S4r!#DW,!$1}'4sO2S4tO3S4uQ4t!#:81S4v!t:B!~=%u!#4WK!#EBE!uRFRQ4SO3S4w!#4y,rQ4[!#4y'S4x!t6au!#4e/S4y!#5s}[!t4+z!#5v::O6O7S4{!tT+!y/XM!#721!sS@w!xx2|O7S4}!#6j$!#@5U@i2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__x7!s4$Di2E4__x8!s4$E!#7F$!#3W=g011aS4!#hl$DQ1Bf6f5O2S50f5O2f0O2S51!#7#%0!#H:%7O2O2Q5!$5R$52!#Hq%!#H7$Qf8!#Hq$!sX$4!sr%3Q1Bf8f6!sW%!#I1$Bf9f8O2!sG%5!#8E+8O2f<O2S56Q!td'f5!#I:-!sl$!#8e,7f8O2S57!sp%8!#8i9!#8uHB!s+$C!s+$D!s+$E!#95$f0Q4b!#J%+!#CW+!#9%3RO2O1S59p+01S!#JQ+W!#JQ-6fLp!#ow&P!#9I%>!#9I,!#97-!#b:0@i2F3Ap!yD%FQ2]Q2cQ2nQ!#p9$3R!#fV&MQ3!#p/,K!#4b,5:O2S5;!#es9MQ1iQ2wQ3RQ5:!#es%!sX%<!#es~!#es'J!#es+!tE%=!|~+!#`@95;!#esP!v@&3RQ!#i8&5:!#g/$5>!v39!v&%5<!#i$%!#hu~!#hu+5=!v$$!#hjC5>!#hjRQ3^Q!#ge'3!#ge,Q!#g`-!#z602_Q2`p!#gB/A!#QYF!#kqdmQ3L!uzC1A!tu$Q!#f%D!v&/S5?!#e~\Q!#eo+!#:rRyQ3w!#Qm1!#8\E;S5@!#c|,A!#c|-!#cr6S5Af0Q1w!x8+fb!#cun!#P|;Q!#F$9g01JcS5B!s1%KL!sK$QO2S5CQ48O3Q4;!#D}45D!#D{7!y[&f2Q4BO4f!yl+O!#a@`4CQ4D!#Cm,jO1O2S5E!#=[&5F!#@UY!#`]A!#_S3LQ5EO3O3S5G!#R$;!svQ!#`K%5H!#Oa/S5I!#Y%V!#`,6f2O3Q!#_Z,4P!#_NMS5Jf0Q1u!#_Q6ZO2!{%,Lfe!#Y+/!#N9SQ4WQ!#N<n!#MC&!{>$Q5CQ4eO3Q4fO3!{3'4lO3S5K!#M'<!s1&of6!#Y4-!#YW15O2S5Lf3Q4pO4S5M!{PE!#Fa9!#KYB!z0&!#KYL!{{E!#JkD!#J>D!#I2a!{^&!#I2'4|!#XF&S5N!#H]V!#HU$!#HM$!#HE$!#H=IQ!#GU+f8O3Q54Q55Q!#Fj4Q!#Fe,!#FRzS5O!#FU@!#FC3V!}C/6fH!#FC?!};<O@i2G3Ap!#:,$GQ2]Q2dQ2m!#FC&S!#FC,S!#FC'20O2S5P!#F6BSQ20!#F6%!sX%Q!#F6~!#F66!tE%R!#C?CP!#F6XS!#F6'20!#F6%S!#F69!v&$5Q!#F6~!#F64R!#F6IS!#F6`S!#F69!$@^02aQ2b!#F6+f|Q!#C{HQ5@Q!#Aw$|!sy+f^!#Aw~!#Aw5!#A49!#A:03Q4AO4f2!#^l,!#AFy4sO1S5TO2S5U!#?#'V!#AI~!#AI0U!#@Q$W!#AI:!#@[XQ!#?b$y!$RM+!#5E+YO2!xl,Hfa!#?b~!#?bD!#?':!x}04Q4o!x}$4m!xx$!#>i~W!#>iR!yC,!#<dvQ!#:m'z!#:mIU!xN/6fD!#:m?>i2H!#}Q$!x\%H!xP5O@i2I3Ap!sW%IQ2]Q2eQ2l!#:w&U!#:w,U!#Z<-!|i%XO2S5Y!#;#BUQ5X!#Z7&!sX$Z!#Z7~!#Z77!tE$[!#80CY!#;#XU!#Z7+X!#;#%\!#;#9!v&$5Z!#;#~!#;#4[!#;#I\!#;#`U!$Bv/L5!#;%+!$T#6N!#;',x!$TS$!sT?O6e!#;MO26!so+fV!#;MO23e!#;Q_!#Ynlw!#9hI!#CL%4O2O3S5]!#T0W!s]&!#|R+!#[$F!#Z}'f!#k7+24O2S5^!#{z1!s=$!$=P2!$@3+23!wt,Y!wt0!#:ST1!$zR/g01MGO2S5_!tL$eQ4W!#\z$!z=$!s7$c!sY%!s7$Q3gO2S5!#}H$e!#;AV!#Sw+g!#zM8eQ!#y~5O3S5a!#;t2!#yd+5L!$-%0S5b!#;jY!yhF!#v_%tQ4[O3S5c!s-$!#r|/!yaG5c!#<UK!tbGCQ4RO3S5d!#xQ,tQ4S!$-LL!u%@c!s}$C!srK!#xK\!$8t'!#xH98O6S5eO7S5f!#V?`]!uH2!sS@d!xM0!#Vi&!#@~e!#VX9!#wd-5f4O2S5gf4!#wd$Q1AQ5^Q5g!#3F,2f3O2S5h!#x<$4!s@+Bf7f6!$:V&!#h3&6O2f9O2S5i!#WJ+4Q24!#wa$!#W[&f6O2S5j!ss%!#WMc!#vm$!#CE:!#51&6!#C63;!#5A,Hi2J!#C6$!#5#$J!#535!uG%5_!#4l%!s3$`!%1',O2eO>i2K3Ap!#5~$KQ2]Q2fQ2k!#CZ&W!#CZ,W!#CZ-15O1S5kO2S5l!#CZBWQ5k!#CZ&!sX$m!#CZ~!#CZ7!tE$n!#@cCl!#CZXW!#CZ+k!#CZ%o!#CZ9!v&$5m!#CZ~!#CZ4n!#CZIo!#CZ`W!#CZ/NPQ1=Q2FQ1=!$s7/S!$s7%N!$91$MO3S5p!%5f-!%Q970O2S5q!%Gb%!s3$rO7i2L1!$k^$Lg01Nn!$zC+NO1!tF+!tC%!t/=5qQ5rO!$,6$LftQ2F!%Nk$!sb'R!sb>2G!ta%Q2FO2S5sO7!#ZM+S!s^A5sp!#FX'f0!$b%/MO2S5tO1S5!%>:$iQ1EQ5t!#qg$v!$a~2P!s>%wO1S5x!sV-w!s>%yQ!$_g0Q5uQ5vQ5xQ5y!#G@DH!u;,fR!#GAO!t5B!#[hB!{X3!#@u%@!#[FO!$GkO4!$GkB4\Q3K!#GT74O!#;EM!#;,-Gf!#6R$Df0f!wt$z!#G22!$29,2!$TM4!#9g0;f0Q2DQ2G!w{-UO4!w{-!#GHT!yDG4UQ!$O16Ufo!|N$!$O1N!yMYQ4^Q4a!#Xn%!$F+:W!$F+&Xfrp+01T!$F+f!t~A!#^/;!#I68!#]e}!$LE%!$B'M!#u-e!#dL:!$?q;9O6!|d/}!#E1kD!#E7>!#E:$!$=^$5z!$=P%Q1AQ4`!#Dd$5!#Dr,8f7O2f4!#Dr-7O2f:O2!#Do-!}l-!sc$f6!~1+6!sg'!#DxeD!#D~<!{`/S!{`'T!~z17p!%,S&Q!{r&<!{r%i2M!#E3$!|&%Mi2N7!s6$1!#>_$N!{o5O@i2O2Zi!s4$O!#<u+!#<:$V!#>>+R!#>>%M!ta%LO3S5{!%/V'NO4ei2P3Ap!s~%PQ2]Q2gQ2j!#Ei&V!#Ei,V!#Ei/cO1S5|O2S5}!#EiBVQ5|!#Ei&!sX$~!#Ei~!#Ei7|O2S60!#BrC}!#EiXV!#Ei+|!#Ei$61!#Ei9!v&$5~!#Ei~!#Ei360!#EiH61!#Ei`V!#vF8!%U[,!#Bw13!#_}$_!$7/$OJf0O1g01Ojp!$}H$Q1iO4i2Q1ipB012Qp!#bw+pQ!$zyH!#B;+A!tW,!#B;Q!#v}d!#5N%Y!#q+=!#q205Q5LO4!$Vw/2!sU1Z!sC0!s2-!$1g,!s+0A!sW;!sc1!#x5_!$|B%!#x5&5TO1O2S62!z8&S63!#\`h62O3Q4D!#e?&!t>%b!%}`$2S64!tQ,3YO1O2O3S65!tS+6!#<9Z]!tmG3uQ65O3S67!#fm:!$tH$!#<W_!#<K64_!%Fw'f!#YG$4`!$tO$7!#ZK&Q53O2!#Fs03!#<,-4O!$tB9!#;nH;f0Q29!%E{%XO1Q2?!%Ey5XO!%HT%!}E+<f@fU!#DIa!#{Xa!va&!$cX7VO2S68Q4h!$<7'!sM168!#g_8!~LL:!$<I%:O2O4f4!~S<!sL%9O2f:!sJ-6!~ZEo!sW0!$cU0!$cKG!#G0Z!{k&!#G0L!#3$D!}uE!#Gt~!#Gt;<!#Gt9!$$'ni2R4__x9!s4$Ri2S5__x1!%0[$S!~v<!{J3!#HL&1Df0Q57!$^}'!#H/%:!%DD$1>!~|$f;O2Q1Df9!z[$3Q1AQ5j!$^p$7!#Hw,:!zT$6!#Hw-9O2f?!#Hw-6!#3p-!sc$!&2+$!sC$8!sg'!$?FE!#I'T!$?L$R!s+$S!#4Y'4b!#4Y%T!#4Y&!#gM:!#4o0T!#4o36f8f<p!#gi2A!#5#,Ji2T!#I\$!#4_$T!#4q4O@Q1WQ!#Hm/3ei2U3Ap!#5Y$UQ2]Q2hQ2ifk!%QX&p+01!#AN$O3!&4+$`SS6!u-$RO1Q1Gp,3ROM!s6,g01WDS6:g01^US6;p!#aT+S!sL%!sn&XLS6!uJ$RQ1Cp,1KO3Q19g00MnS6=!y9$;p,3memf0O1Q3xQ1:O1S6>O3O1S6?Q!sK++01Tf1O1Q!sB%!x0%i2V1x!wQ$VO!%\6%!uH$TQ5!us$OO3f0Q!u@%T!u@2U!s6$Q6:Q!u6%Q!u6%V!sB%3!sB$!u1$U!u1/Q!tb2W!tb4!t]1!t?-V!t?2R!$w0%!sB%!t?-V!t??X!t?>!ut&X!#Nv%W!#Nv%!t7&Q!%[_$SO3f0!td,X!td2U!sS%!sg$Y!td/Y!td?[!td@!t,-V!t,%!tf$Z!t,/Z!t,?\!t,<!ui&\!ui&[!ui&!t5&U!ui%W!xu%!tR'X!sC%]!s_$!tR/]!tR?_!tR>!sg'^!sg?`!sg:!u9&`!u9&_!u9&Z!tt%Y!u9%[!u9%<!sP&!t4=c!t4:g01Z!t-$cp+01b!uw,!u-$f|!#iE/\O2S6@O1S6AQ!#hm'!s7%BO2S6C!#iH2_!#GZ$DO1S6E!sY-D!s>%F!#bgRdf~p+01a!#bgO6AQ6CQ6EQ!t>9!#bg]f!#Z,&gp+01B!ve%!#bjf1!$d+%!wK%0O2Q1mf0!$-,%^!tR0]!%ei$S6GO2O2g01\4p!yl%!x%0^O2S6HO1S6I!wN-H!sa%J!w~3a!s>%KO1S6L!sV-K!s>%M!w~;!$/CB!%'&'j!#Fm94i!$dO6O!#FmD5L!#F&-!#Ff1!s2,!sg8m!sa0!s2/!%7Pg!#R3?!#PZ$6O2S6NQ!$|gMRQ3K!#O{%6NQ64O3S6O!#G0K!#G~@O!$0<+3u!%%{$6PO!$/KI!u+@!sz+CO3S6QQ3mQ6N!t$3!$-w:!v}V!t1%!%'$+6R!vuG!uc+O7Q5e!%8IT!#H79!#Gf:GQ1Af4!%8-$m!#SN%O2S6S!#G7+!#SD%S6T!#G:%2f3!#FQ$S6UQ4~!#G@&B!%8K$!$-p$mf5!s8%6!#?\$f9!#T%Y!$-k,!t8&p,1S!#H/$mf8Q1kO2!#H[%!tU%!$~>&!sH,r!sH2P!sH4v!sH2S!sH4{!sH2~!sH321!sH2U!sH4!#lo%!sE$!#H1+!t2,!&8e/!#Hh0gO!%wD'!s$1!#75/eO2O1S6Vp+01fp,2FRf8!#Ik%sp!#kn$bp+01cO:!#8p,!#d=B3i2W2Hx!y]$W!s+$Vg01]K!#@H%^!#@H%Q6BO3e!#;7B>Q36!z@0!%M&4!#VL;4Q4Z!#6]@A!#6#D!#`8g3u!#`8'5d!#4K3!#6r?uQ3m!s[,!~:W!}w1AQ1if3!#R9-!}f$Q5hO3Q1Af2Q4`!$s$G@f0!#PD%e!#]w:e!zD%fIfM!#A;O19!#?8,g01_iS6WQ18f0O2S6!#mx%6XQ!#?,$f3f1Q6IQ6JQ6LQ!#>-be!#>-@!#>S';!$sU+!#>96!$F<D!#8qV!%Lt%!#<eT4[Q4tO3S6Y!#<eiYQ3mQ!#<Wh!#;>%[!srJ!$Dd,!va:!#<#H!#?v%Q!$|v$!v4'!$DE~!t>$SQ6TQ6UQ5i!#;N+!%<@$6Z!#[~$mf6Q1DQ6Z!#}[$!$CAkQ!#87-Q!|_%8O2!#8?7!$CB5!#8EB2!#8?-O;i2X3_H!s;%Xi2Y2MF!s2$Yf1f0O2n20110!s#$12!s/&i2Z1H!sK$Zi2[3_H!%m/$[!sX=!sS'\3_H!s3%\!sSE]2_!t4%]!sR?212ZfjO4!s$/!&3{%!&/4&!&/#36ei2^3Hol!t,$^i2_3Hao!s3$_!t:+0!tf;`4Eout!s4$`!sTEa3Ein!s3$a!sSEb2Lh!s2$b!v=Ec2Lp!s2$c!sREd2Lw!s2$d!viCi2e3HIN!sS$ei2f4HOUT!s4$f!u5Eg5Hstrm!s5$g!tdEh3HP!}A%h!sSEi3HH!#g|$i!sSEj3HPV!s3$j!sSEk2H!{t%k!sREl2H!#i-$l!sREm3Hs!wh%m!w<En2H!#4>$ni2o2HM!s2$o!w9Ep2Z!zw%p!sRC!s+$O!sxEq2Zs!s2$q!sREr2C!zn%r!sREs2C!v+%s!vYEt2C!zn%t!vXEu3Hb!#4/$ui2v3Hb!sl%vi2w2HR!s2$wi2x2b!uL%xi2y1b!s1$yi2z2s!~$%zi2{2hd!s2${i2|2pv!s2$|i2}1!tZ%}i2~1!{C%~i302m!tD$30o").
Qed.

(* [comment removed for export] *)
Lemma BR_st_far : forall m X (b : Z) bs,
  BRm m X -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (S + 5968 <= b \/ b + Z.of_nat (length bs) <= S) ->
  (PB + PBL <= b \/ b + Z.of_nat (length bs) <= PB) ->
  sub_franges Fd b (Z.of_nat (length bs)) ->
  BRm (wbytes m (zw b) bs) X.
Proof.
  intros m X b bs HB Hb0 Hb1 DS DP HF.
  apply (BR_st_other s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc Fd mem S p PBL BRH_d m X b bs HB Hb0 Hb1); [unfold ds6_SIZE, dsl_SIZE; exact DS | exact DP | exact HF].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma RZ_st_prev : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < ws -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (PV + 2 * i)) (Z_to_le_bytes 2 v)) w (arr_set pv i v') hd st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKit6u ()) [] "#'Z^p%1p%2p%3p%4p%5p%6p%7p'2p'3g012XS10g013;S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g013YQ10Q11Q15!sE%:O1S1;pB1000S1<Q1<g014;S1=Q!s%$g015Jg0!sD$>Q!s%$g018DS1?f8f7f6f5f4f3O6g004GS1@g004bS1Ag007hS1Bf3O2S1Cg008cS1Df3g00:eS1Ep,2dsO1O2O2g00aQS1F!t'%acS1Gf2g005>S1Hg005[S1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q1@g01=9S1Mg01:YS1Nf;g009?S1Op,1pO1!sz$3O1g00P\S1Pg00P=S1Q!s8$KAS1RQ1>f:O2g01>=S1S!s5&O7Q1@Q1MQ!sy&<@S1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5=GS1V!sh-!s['8!s[+8!s[&g01?PS1W!s`'BZS1X!s`%p,2zpp,1Sf7!uu'@\S1Y!sQ$!sC$f7O4!s?%AfS1Z!s<,3!s<%C;S1[f<f;f7O3g01DRS1\!vs'O4O2!s$,Q1?f=g01EfS1]f<g01FiS1^g008FS1_Q!v/'g00:HS1`Q1Jf7O2S1aO2O1g01bCS1bQ1Uf6!x/$;g01c@S1c!w&$f7f5O4f9f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?Q!xr%>f;f9O4f=f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$C!wj&Bf?f=O4fAf@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$G!vf&FfCfAO4fEfD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$K!ui&JfGfEO4fIfH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$O!u0&NfKfIO4fMfL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$S!t_&RfOfMO4fQfP!t_%[fVfUfQ!t1%U!t>$RO4g002j!tQ$@Q1Ap,1Kp,2spO2!s4$2spQ1H!}g$Ig007CS1hQ!s%0!#Bh%iO1!s/%jO1S1kO2S1lO2O2S1m!t'+Q1Bp,1S!t%$Q1_p,1SQ!#CV%!s%+h!s+1h!s2'!t5&n!t5%!s$42S1oQ!t@'p!t@'DQ1B!#>\'O2S1q!tH%!#>p,`!uR$!#E[+S1rO2S1s!ss$S1tO2S1u!u8/!wI+O2S1v!sv'!w]+rO2!sa&wO2S1x!sa1V!sa,y!sa'V!tY/g00>NS1z!#G;,S1{!sx&|O2S1}!sx/g00?lS1~!s}'!sz'~!sz+g00A:!st&!w3$4O1S20!t#$21!vQ'22!tv1X!tv+23!sz'!s:&!wx4i!wM,S24O2S25!t~%26O2S27!t~2CaS28!|#$!t-%9!t-&!s;+Q1_g00DhS2:g00EHS2;Q1>g00EhS2<g00GDS2=!v?'!sj$>O1S2?g00H]S2@Q!sD-S2AO2S2B!w\'2CO2S2D!t_/J;S2E!t_-F!yN$_Q!s;+!#:G$g00LTS2G!t+1HO2S2I!t++JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2R!~T&mQ2RQ1?fZQ1]fY!~B9T!~B0S!~B$X!~B&WfTfRO4fVfU!~B%!sw%@Q1pQ2QQ1?f^Q1]f]!t$9X!t$0W!t$$\!t$&[fXfVO4fZfY!t$%!sw%@Q1uQ2PQ1?fbQ1]fa!t$9\!t$0[!t$$`!t$&_f\fZO4f^f]!t$%!sw%@Q1xQ2OQ1?ffQ1]fe!t$9`!t$0_!t$$d!t$&cf`f^O4fbfa!t$%!sw%@Q1}Q2NQ1?fjQ1]fi!t$9d!t$0c!t$$h!t$&gfdfbO4fffe!t$%!sw%@Q22Q2MQ1?fnQ1]fm!t$9h!t$0g!t$$l!t$&kfhffO4fjfi!t$$!sw&@Q27Q2LQ1?frQ1]fq!t$9l!t$0k!t$$p!t$&oflfjO4fnfm!t$%!sw%@Q2DQ2KQ1?fvQ1]fu!t$9p!t$0o!t$$t!t$&sfpfnO4frfq!t$%DQ2KfQQ1\fwfvfuft!#=?%FQ1>!#Cm%xO2Q1r!#;P%!s>-wO2!#6},!sE4vO2Q!#5d+!sE+=Q2GfuO1Q2H!sZ0_Q2:Q2;Q1>Q2<fuO1O2O1S2SQ2@!s4%Q2!#DL&AQ1B!s=,1AQ2?Q2SO2!s$,Q1?f{Q1]fz!vA9u!vA0t!vA$y!vA&xfufsO4fwfv!yG%!uJ-zO2S2T!v+22T!u}?y!u}>x!u}Cx!u}'UQ2@!s4%!u}5x!u}/U!u}1!tZ1{!wx;2T!tr<y!trCy!tr'VQ2@!s4%!tr5y!tr/V!wo0p+01@Q1]f~!wr9y!wr0x!wr$}!wr&|fyfwO4f{fz!wr4}O2S2W!uf:W!uf<|!ufC|!uf'XQ2@!s4%!uf5|!uf/X!wX=~!y4>}!tXC}!tX'YQ2@!s4%!tX5}!tX/Y!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01B!wD%p+01Af}f{O4!x2$f~!wJ3!sH$!uX=!sE%!u[A!sJ&!u^%ZQ2@!s7+!ua4!s@,!ud&Z!w<3!tC'B!tCFB!tC'[!t%&B!tC<B!tC/[!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%F!w,,E!sP$p+01@!w3%Dp+01C!w6+!uO'D!uOFE!uO'\!u5&E!uO<E!uO/\!{$4!t%4F!t%']!sg&F!t%<F!t%/]!vP-L!vP&K!vP<F!vP3E!vP'J!vP,I!sP$!v2%!vP$Hp+01G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$!s&$2!s\3J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'N!uz,M!sP$!uB%!uz$Lp+01K!uz%!th-L!th=M!th'g01dSQ1PQ1UO1S2^g00Q;S2_g00QfS2`Q2^!#jE&!s%'2^O1S2aO1S2bO1S2cO1S2dO1S2eO2S2fQ1DQ1I!#Q@,2g!s6$5O1S2hO2S2ig00R>S2jg00RcS2k!tg$`Q2:Q1Dg00SBS2lQ2^Q2gg00SdS2m!sH$gO2S2nQ2eQ2hQ!s:&!sw$oO<S2pg00T>S2q!u`0NO1O2S2rO1!v:':Q2r!xr%qQ!#Kn$s!sA'?O2S2tg01elS2u!vG$Q!#o$$AQ!}^%M!s3'!s>$S2v!s4'G!xG&LO2O2!#qk$!s+%g00TcS2wQ1JQ1kO2S2x!#Re&JO2S2y!sh'kO2!s?'l!si'S2z!s/'{!sN'!s\$|g00UKS2}g00UgS2~!t,%f1O3pB0000i202HapB0120S30Q2|Q2}!si'l!tq-!sF$1Q!to&KO2S32Q!td,K!td,L!td+33!s/'4!t#&!tO&K!tO,!tI'5!sH'v!tA16Q!w$%S!w$2SO2Q!vu2U!vu6f2Q2mg00VKg00W1!v8'O2Q2yeS37O1S38Q33f5Q!s3%9Q2zg00WRS3:g00X2S3;O1g00X^S3<Q!s3&Y>S3=Q1>!s3%\S3>!s3'Z:S3?g00Z^S3@!s;'[IS3Ag00[hS3BQ3Bg00\HS3Cg00\hS3D!#Q\$]SS3E!{$+3Fg00^6S3GQ!s<&hO2S3HO4g00^]S3IO7g00_=Q!t6&Q3CO2S3Jg00__f!up+`QS3Kg00a1S3!v`$FQ!s6%kf0f2O2Q3LO3dg00bWQ1>Q1Bf1O3O4S3Mi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2if0i247__arith!s<$4i256__sat6!s6$5i26!s6%4!s6$6S3Ni27!s9%2!s9$7i28!s6%3!s6$8!sO%i29!s<%5!s6$9!su':!s<%7!s6$:i2;5cstr0!s5$;i2<4cstr!s4$<O4O2g01XLS3Op,3memg01f]!um$>g00d>S3Pg00dZ!s9%O2S3QQ2^g01g:!#_G$1Sp,2spp,1p!#fC%2dsO6g00fN!s[%!yy$BO4S3RO4S3SO3g01hG!sC&3SO3!#PS$[p+01T!{1$!~r$O3!#wZ$`SS3!s=$TO1Q1@p,3ROM!s6,g01WDS3Ug01^US3Vp+01PO1!{f$!sL%3Q1@Q3O!s3$g00NGS3W!u''!}n$X!s/$3Q19g00MnS3YQ1FQ1;!v1%f0!zq$nLS3ZQ1:O1S3[O3O1S3\Q!sP++01Vf1O1Q!sB%!|z%i2=1x!}n$=!#A</V!#:n%U!#:n;P!#:n2O!#:n&T!#:n+!vE$Pp+01N!#:n$Rp+01QO6f0Q!vP%V!vP2W!s6$Q3UQ!vF%S!vF%X!sB%!vF-WQ!v3-Q!u_2Y!u_4!uZ1!t?-X!t?2T!t?%Y!sB%!t?-X!t??Z!t?>!vq&Z!vq&Y!vq<T!vq3S!vq'X!vq,Wp!zB'R!vq%!u+$UO6f0!uK,Z!uK2W!uK%\p+01[!uK/[!uK?]!uK@!t,-X!t,%!uU$\!t,/\!t,?^!t,<!vP&^!vP&]!vP<X!vP3W!vP'\!vP,!}l$!yW$V!vP%Zp+01!#_P$!u9+Z!u9%_!tF$!u9/_!u9?a!u9>!sg'`!sg?b!sg:!ux&b!ux&a!ux<\!ux3[!ux'`!ux,!uL$!xk$Z!ux%^p+01!#aH$!ts%b!ts?e!ts:g01NPS3!#73$!#PL&bO2S3^!s9$!#|\%!u:&e!u:<`O2O2S3_!u=/_O2S3`O3S3a!$,IAp+01dO2S3b!#zy$!s6+c!$#e,Q3a!tG-JQ1Uf0!sU%!vD,c!tZ$!v=$O4S3dO2O7S3e!sj1!#|D03^!tB,!uo$f!#|C,!sV$!#y42p+01a!#y7,Q3a!sB%!s>$4S3g!sA$Z!s>13S3h!s>$!{2$fQ3a!s>&Q!xE%dQ3d!tR$!sm&!#5>$!s$'i2>1zpB012>g01GnS3i!w`0d!w`<_!w`%j!w`/^O2S3kO3S3l!w`FcO2S3m!vD,c!$/G/Q3l!w]2!vq+!w^,!uK$!{%$]O4S3n!w^%o!sk1!$$|5!v&%2!tJ,a!s`%p!wh-l!wh9`O6S3q!wk-l!wS+`O4S3r!wk'!s>/3S3s!wk,eQ3l!s>+t!wn&cQ3n!tX$!sp+uO2S3vO2S3wO2S3xO2S3yO2S3zO2g00NdS3{Q1UQ2^Q2_Q2`!s2%!#I0%J!#EM%|Q2jQ!#N&0Q2l!v#$J!#Md%1JO2S3}!#N9$Q2nO<Q!#Me1`O1O2S3~O1S4!#P|':Q3~!s>$41Q2sQ2t!#IQ%_!#M;$4!#IT,_!#IT4a!#IT5S43Q2xQ2{Q30Q31Q32Q34Q35Q!#JU'e!t&&4!t&,e!t&5g!t&85Q38Q33Q39Q2zQ3:Q3;O1Q!#I{%Q!#Iv%Q!#Iq%Q3?!#HW+AQ3B!s%$CQ3DQ1>!#I8%!vV$46Q3GQ3FO4Q3IO7Q3JQ3M!#H1$!#G}$!#Gt%3|f!#FC$!#GO$!#Ft$!#Gk$7!#G>-!#G4-!#G&$!#Fy$!#Fq&!xY&!#TO$2eO1S47!xa%!#Sw%h!#yQ$48O1S49O2S4:!xq9!x]'Q47Q49!xz&!sX%;O<Q40Q!xG+42Q!wa>44Q!v{pFQ!#M;'!t]%<!v{C4:!v{iO4g00c6S4=Q3PQ3QQ1Ug00e!#JK@S4>Q3RO4!sY&2^Q!s7&S4?O2g01HIS4@Q1N!{#&!#5n:3bQ3cQ3_Q3`p+01W!};3a!|{%AO1S4B!};,!s7%CO2S4D!}>0`!|:&E!|:,`!|:5b!|:8F!}>Bf!t&&G!t&,f!t&5h!sL&H!t,3I!}At!vj%O2S4Jg00meS4KQ4J!yNC1A!wL,!sh'!y`7S4L!ycSS4MQ4BQ!wZ+4EQ!vt>4GQ!v31p-0!uT$!v91g00jVS4NQ1>f!uc$OQ!#WQ+k4S4P!vH7g00oQS4Q!vd9!v{FBO2S4RQ3Gg00mBS4!#<r$3O2S4T!w%&g0105S4U!ss7f3O6S4VO7Q3ZQ3B!x@C4RQ4KQ!t$+S4WO8!x0;i2?4__x1pB012?i2@4__p!s4%@!va&1!$3F%f0O2f!#dI%1B!v]%X!#F1,?!s+$@f0Q1t!}[+f|O3!x}5!xzS!xwB!#_k%IQ17O1S4YO2S4Z!#_s+4Y!#_s+HQ1J!s7$S4[!#_~'4\!s/']!#_~/4Y!#_~34^!#aI/!sk,!#`-%4_!~K6!}}'`!~K,h!~K5j!#3O7a!{;,4\f8!#_|$4b!{H,!#ZK&fnS4cQ3;g00gNS4dg00h:S4e!sD%hcS4f!sR$UO2S4gQ!s?$Q!s:&!$T<%2S4h!s9'QO2S4iO3S4jO3S4kg00iLS4lO2!|b'O3S4m!|g/8S4n!s{$!s+$!#43%f2Q!|}%!{T$oO4f!#4N'O4S4p!#4S'!}19!{PB!|W%2!#4j'qg01IYS4rg00nnS4s!sL$6!sO-!#j}'4tO2S4uO3S4v!#5='!|m&!tZ:!~`:!}k:5O6S4w!u7@g00l<S4x!tt$TQ4vO3S4yQ4Kg01J@S4z!u5&11Q1j!w8%{!tz&O7S4|!~nJ!t-+!v,%JQ4qO3O3S4}Q4KQ!t4,8O3S4~!#3=&50O8!#3?<!#37&A4__x2!s4$Ai2B4__x!sB%B!#3K0!s%%FQ1>f!#|>&2O2S5!#{K$f!#Ef$_!sB+3O2S5!sG$3!$=1&5!sJ'2!sJ$!#9e$f3!sB%5!}A1!#4B0A!s+$B!#4N+q!$%>+!#L='22O2!#4e+fp+01@O!#4F$4i2C!#e+$!#4\$C!#4zWCi2D!sl%!sB%D!s+$!#58H!#;1B!w+,!~b&1hd!~A'gQ4iO3Q4!s7+iQ4gO3Q4!vu$!~+,!#>}'!}|&!}l$!v{$6!}j057!}jC!|6;W!|9;4O6S58!}7\!#;TFq!~B'4w!#<6Q!|L26!|L'59!}A'!|5D!|,%!{w%i2E4__p!|A%ES5:!x,0!#{l&f0O2S5;f!#|$-!wS%<f4!#<r&!{s%!|5%=!{dB@!s+$ES5>f0Q!$%g$k!$Ie-Q1w!s:&!#V1%fxp+01g!{i'!{YX!#CQ&5?Q3]Q2kQ1U!s+$!$Gn$!#Xc6a!~,%@Q2:f0O1O2S5A!~9$i2F1n!vR$FS5B!|=B4ZQ4]Q4^Q!#<}14`Q!#<?0Q!#<8&!#4U/!|R$!|?-!#;t%g01JcS5C!s1%KL!sT$JO2S5DQ4hO3!|v$S5E!|j&!|h<!|^$!|s&of3!|i,O4S5F!|k[w!#8SP!#;Z'nO2S5GO3O3!{T$!#9V+!#;Tp6O6S5H!trBqQ3GQ5G!tQ5!uQF59Q46!u;&~!}PW!#:O&!}N&I!y+31@f!$Oi%f0Q5!|A$!#6@$1@f5Q1Df2!#:T$J!}U&_Q5=!y6&K!#:<K!}\'L!$,k&p+01nO2Q1v!}d,!s:$!}_,{p+01jO7!}_-!#:@Y!s+$!#:6/S5MQ2;Q1:Q3`O2S5Ng01iPS5O!#gq,5PO6S5Q!~A/g011aS5R!~I'!$Vd-!#P>&!#a}&e!#dw$Q5@!vW%5A!$WP,O!#5~$F!#;fS!w},!~18fQ1>Q2bO2S5S!s:&!~7$Q5DQ4gO3S5T!~,&U!~,&S5V!sl3!sa+!su&aO2S5W!su4!sC%^O2S5XO3Q4hO3S5YO3S5ZO3S5[!#341!#<x4!#<~,4O2S5\f2!#<~-]!#3U'!#HB&3!sT&5O2S5^!#3_$_!#3_Ag00kXS5`!#<PU!#3a:iO2S5aO3S5b!}O&!s>%!#HR%2S5c!#HH'!~?FcQ!sn+!#R:'5d!#4WD!#3zB4rQ5b!#Iy`!#?-F!ur%!x/$e!umH5eQ3GQ5a!#Ih+5f!tn+!woX}!#@_+5c!wu,5e!#@_$g!wTOg!#6m+!wT,hO7O8S5i!#6wPi2G4__x4!s4$Gi2H4__x5!s4$HQ!~#2!#3Z&f0!#JH%!vo$jO2!#Aa$!#J?%5jO2S5k!#A|$lO2!#K@%!#JX$J!{~%mO!$?q+f5O2Q1Df5f6!#?g$n!t7,3!#K5-4!sE%oQ1_f5!st&!sY&p!#8F+pQ1JO!#8]%q!#8G3!#8M<G!s+$Hf0!#8:0i!#A_,!#64&mO2S5r!#Kw+9fa!#6K$!#81$4!#87RQ5NQ5PO6O@i2I3Ap!ws%IQ3iQ3oQ3zg01NnS5!yI$!tS$Q3nO2S5t!s1$e!ws$>g01ja!#f#%d!u'+p!#sn/!#{e$p+01R!#jA_!#8%9g01l6S5u!s1&_!s-%m@!#3y'vQ!#7+$j!#C,<!#BcD!#3YFG!#VTaW!t4BT!#Ac:!sw`!#M?'!#AtR!}\-!#U<$f2O3S5wQ1@Q4XQ1Df!#T[%Q1@Q5<Q5J!#AHB!{m/Q5rp+01jf!yU$fO5!{L-!#b3[!z<]!#h+8Q!#gu+!#RyU!#f^-!#f1>!wA-@S5x!#e|+5;f1O2Q!#ek6S5yf0Q1w!#Dc+w!#enh!va@!#NE:!#dD$!#y[$S5z!#Fg+g!#dD4i!sL&{!#dG15|!#O-7!~u;Q5T!~Q7S5}!x',p!~Tf4u!~TK!#`KI59!#L@/S5~!#LCW!v8/5wQ!#_2$5=!#K^KS60f0!#KK/!#^w+0O2S61!yq,afz!#V4/!#KSk!#8~e!y+3u!s+$v!#Tn+!#8b;7!y4aT!y4$!#6[&S62!xm+62!x>IQ!#6\-0f1O3Q5w!w|5f0Q5{Q4H!#>L$!~CfO<Q3^g01m^!$2R763O6Q3iQ3pQ3yQ3{Q2^Q2a!$&D+2aO!$&<&!y@%4!$&+A2aQ20!$Vf&!sX$5!$&+~!$&+N!t]%6!~A+!#{\964!$-%paQ!$,y'0!$'X$67!vc:!vZ$65!$,i%!$,^~!$,^D66Q3GQ!$,SD67!$,SjQ4=Q4?!$+v&a!$+v&O2Q!$+n-!$>e33f!$+d+O!#kP^!vNa46Q4KQ4!yuD1A!u1$J!$&I8!vVS!uf`5xQ!#?@$|!vu+ft!#~0~!#~0%!#f_TQ!#;E+}!#ef=!#Y=2oO4!#ex0!#>bf!#XT&4tO1O2S68!#8d'9!#JKZ!#f|S68O3O3S6:!#ft:!#?OXQ!#>f$y!$tS+Q61!y2,^fw!#>Yy5?Q!#ba0!#To'!%8g1Q3m!#bM3V!#bMr!#?P5!#bE35WO3Q5Y!#k@$lO2!sX&5V!#aA=!#`z,!zi16!#a$%6O2S6;!zs$!#a/$!znC!#\695d!#8&A!yN$!#`N'!#FnD!{AE!#]sa!#GO$!#]Z+!#\z$!{&VG!s+$Hi2J4__x6!s4$J!xO65RQ5l!#m#+m!#\q$!#\Z+f6O3Q!#\705jO2S6<Q5pO2Q!#[`V!s+$Jf0!|m-!#[pCkO2!}7,9fY!#DG$!|d%4!|pAi2K7__sat1!#9_$K!}%1!#[x+L3Ap!sr%LQ3iQ3qQ3x!#D:&c!#D:,cO!$GP,4tO1S6=O2S6>!#DBBcQ6=!#DB%!sX%?!#DB~!#DBN!t]%@!#@sC>!#DBpc!#DB'6=!#DB%A!vc:!vZ$6?!#DB~!#DBL@!#DBIA!#DBxc!#DB+g01L5!#DD+!$[S7!#DF+K!$W<$!sS?O6e!#B'g26!t/+fl!#B'g23e!#B/w!#^>lV!#@NI!#NF%4O2O3S6B!#@K:!zBAB!#~c1!#_PF!#_M'f1!#8B'24O2S6C!#~F'!$9x%24O2!$C`2!$F[+23!xL,o!xL0!#ACl!#A-%!t5&g01MGO2S6D!td$eQ5?!#_I%3_O2e!#Ak+5BQ5M!sc&3_Q2:!%,u$6EO2S6F!sc'!#8D$!#BI56D!#B3/X!#B3o!#B,'5Z!#Ad-!#B>+WQ!#}A+6G!#Az-S6H!#|@7!$E8+5\O4f1Q4oO4S6I!#AiY!{#GqQ4v!#v31!zjHq!#BFK!#z?\!#|{I5cQ3G!#cn+!#JP-!v6V!uV&!v<+!#z1'cO3S6JO3S6K!teH!si%6K!#z44!$1}WGQ!#Cq11AQ53f0!{E%6Cf!%9K+CQ1Df3!#xh$!#Cs+2!~e%6<!#xd'6<!#Tb$2O2!#eJGG!#xU>!#3H&9!#CT$!#Mj-!~{;Ki2M!#CT%!ux%M!#3:/!}z+3_!u[&F!}z0!~X+O>i2N3Ap!t6%NQ3iQ3rQ3w!#Cv&eQ2_Q2fQ2iQ2p!#?PTN!s}$!#AJWe!#^f+h!#AJ%L!#AJ9!%:&$o!#AJ~!#AJK3H!#AJIL!#AJxe!#^f,3]Q1=Q2HQ1=!$t5/fQ1^Q5@O!$sr,`O2S6MO3!%`n-!%~u70O2S6N!%tJ%!s3$OO7i2O1!%;-$OQ5s!%GZ+aO1!tJ+!tG%!t,=6NQ6OO7!sl%p+01GQ2HfLO6!se,e!se>2I!$t|%2HO2S6PO7!#a]+f!s^A6PQ5@Q6Mf0!$gK2b!#Zq$QO1S6!~j%BQ2:Q!s7%SO2S6T!yz&!#u\$!$q=$S6UQ!#u\'a!#u\4c!$Zz66V!z`<5zQ5|Q!$dcTQ6RQ!to+6UQ!t1D!#F>7J!v[,fh!#F?g!teA!#y^@!#y8%6W!w$,i!w$5k!w$8X!#b&>!~S3!$R7[58!#`LJqO3S6YQ3G!#`A80!$PWN!$PC-f!$cg$_f0f!z}$Z!#FR2!$4q,!#X3$!#F^7A!#Fd+FQ2I!xu-kO4!xu-!#Fhl!zn`:Q!$R+,l!$R+5!%%7+fyp+01h!$R+f!$R%JbO2O2S6[!$R%+6\!w=&012F!{zZ6WQ!{<7Q5IQ!$JS0oO!$JS4o!v-,|!|C$!$JSx!$JP%6MO2S6]Q!$JK'`O2S6^!#KB7!%sm0!$JD+2I!zl$6[!#@b%\!sM,!#K_,!y\S!#a@1!#J~,!$GMC!#eG[Y!#eG:5i!#ciZ!u>3!#cX'6Z!#cQ&!$@n&4O2S6_Q1Df4f5!#Fh,55Q1_f4Q5mO2S6`!#Fk+`!#FkQ!#cf$!#Fq2j!{~,!#3U/:p+01f!z<0!#Fc%!s+$Mi2P!#Fi%!v#%Pi2Q!s7&!#:,$Qi2R!s7&!se%R!z?06]Q6^!#ca$S2Zi!s<$S!#@0+fLO6Q3gei2T3Ap!{F%TQ3iQ3sQ3v!#G/&d!#d#,d!#d#-1iO1S6aO2S6b!#d#BdQ6a!#d#&!sX$c!#d#~!#d#O!t]$d!#F4Cb!#d#pd!#d#+a!#I[%e!vc:!vZ$6c!#d#~!#d#Ld!#I[Ie!#I[xd!$%C8!&+[,!#Fd14C!x_$P!$G#$OJ!%Q>$1Oj!#::$1Q1BO4i2U1ipB012U!#dY+CQ!%&Y`!#Dw+C!tn,!#Dwi!$#=|!s%%!#]+2XQ4kO!$fNA!${63!$ZT-of5!$#e+!s2/!#]H$!sQ/!sm05Q5^!sW1f5!sO05\!t$=O!$$ua!$WW-hQ12!$$x$1O2S6f!{g&S6g!#]aB!#_7H6fO3Q4r!s7'!$}?&48O1O2!$&J,!s6$O3S6h!tP+i!$&LZ!$hq87O6S6j!#IAI6hO3S6k!$&\;0!#zZ^!#IW3!#@8'_!%p}'f2!$W[$_!#]R$S6l!$|8$7!#Ij%!sA$!#>'&!#J++5o!$Cz6!#zWH@f0Q29!%oM%oO1Q2!%oK6oO!%rV%!~Y+RfVfk!#zP/!$+f~!$+f'!#5r,!#E#+6SO!$+l1!&<3,!$+mm!#3U7!$g1%cO2S6mQ5[!$+h0!sM+6m!#j&+!$+{=!~f+!#3y06;f8!~w-8!#3yK8!$,Z%8O2!s^1f3!s\1!sL$7O2!sJ0!#4/Q!#GmZk!$-6R!#4UC!#3M,!$c?$!}l`Ji2V4__x!#]l$Vi2W4__x8!s4$WQ!y>;!$,b01_!$bg&!#I=&AQ1B!&c3$!~\'3!&cw$_f7!wv$!$cQ,6O2Q1Df6f7O!#iH/4!#U[-!~u&_f6Q1aO2S6n!#Iq+n!#Iq$4!#Iq5!$-eO!s+$V!s+$Wf0!#3=%j!#3='!#j::!#3U1j!#3U39fMfQp+01eO<!w^$4!#3&9!#Jk%!s+$P!#3<0!$-y&Q3hei2X3Ap!#3{$XQ3iQ3tQ3ug01ZZ!t4$p!%Zc$jQ3kp+01`f}!#E]_!#W]0j!#W]5!#ML+f!s6$f!#W]y3_!#WB'!#W?-!$ZsX!#Z>1!#W?<mO!#W?4m!uh,z!x}$!#W?~Q3kO2S6o!#W?+^O2S6p!#W?0g01]KS6q!%hR%aO1!vN-!~h%!}B%!}-$3_!#sb$Df0Q6FO2O2g01\4p!%gm$g01o5S6!%]0$AQ5@!#`4$sQ1Df1Q1_Q5@Q!#}<$tO2S6uO2Q1@Q!sF11JO2S6v!#\C$wg01o\S6xQ6sQ6u!sQ3>f!%EF$=Q1JO1S6yO2S6zO2g020ES6{Q6sO1Q2j!#4/&D!sY0D!s=&6{!$f4$0O2O1i2Y1y!sH$Y!sN%S6|f1f1!#R:$f1O2Q6tQ6zg020c!#5;6_!t20!s19_!sS&!sz$g021!#<H%g021lQ1_!t[&4O2i2Z1m!s]$Z!wQ&5@Q5@!#Sp%5@O2Q6EQ6yg022P!#Pj%!t&&:Q2:!tO:2k!$Vv&!{}&!sI'UQ1JQ3}O<OBS6}O<O6f0O4Q6w!#mU2c!#GL$~O1S7!%`7,6!%`7$7!%`70!%UQ$S72!|',b!#iP4d!#iP67!#3x=!#L[0!%4M&!%-M3!#@+&6G!#Ld5!%445O3S74!#?i7!#?u1!$MF,f4!s2<!#?b01Q56!#>uF!$%UW!#Jx-5O2S75!%$936O2S76!u[%7!$&+T!t0$77Q46O3O!$'q~!$'q$76!tkH76!%##1!$'qB5H!s@;6j!s@;!#Mc98O6!sX<!unV75!w[[5Q5b!w[/!t~:9O6O7!s$&!#D0Z!%8J%i2[4__p!sR%[i2\4__p!%$k$\!}B<!#8h%=!#9=+5K!#fA&!#f7&!%5>%Rf6Q5Rf7Q5Rf8Q5!&]=$A!sF%Q1D!#O`%Q5!%sh%f9!s-%!#fFM!%9=%!s+$[!s+$\f0!t8+!$Jl+=!t?%=Q1{!#EB'!sH%~!sH321!sH2X!sH4!#Ej%!sE$!#Ct+!t2,!#O8-!#DS1nO!&Co'!s$'!t6'O!tz4s!sE,p,1S!s@-o!s_-3X!s?,!&1g'2FR!vi&!#@C/!#@[+f=f;!#@O$!#?k$!#C9_i2]3Hx!#b,$]O3i2^2Hx!y^$^!#:7%!#@,'`O1Q3jQ6EO3eQ6oQ6pO6!%&=h1>Q!%ZE+!#83&6!#PW?4!$<?$!#8>-!$_&O!#\IhT!#\I2q!$9L$7!$_U&!$D\H4TQ4KQ!s[+!$9Bc1C!#O'+1!%NJ$_!%D%$O3Q1Af2Q6l!$8nK!#Mj$k!#Z%:k!{}%fNfR!#Jat9!#FL'g01_iS79Q18f0O2S7:!|G$Q7:!#Eg%2:f1!}T'!&-</g!&-<9!vV$F!t2,3_Q!s{-!#H/$f2f1fCf1Q!#G~,Q!tS%1O2S7;O2S7<!sY$;Q6tO2S7!&1r%!s<,!#Gu$7>Q6xQ7<Q7=!sB-zO2Q6{Q7<!#GQ?6|Q7;Q7;!#Dg%7;!#G/&Q!#DV,7>Q70Q!#D+'72Q!#CFN!yU0!#Ba,!$F$D!#?HWy!$EH/!sSBq!#<X+4y!#A5~!#A5-!%&C,!sS@uQ3G!#[r8!tIWT!v6[TQ6J!v6-!#3Hd!#:w$_f0!%ZZ$7?!%pe$!#Og%7?!&Mi%O!#>{/!%6:'1A!#3u$Q1Df3Q5kO!$EeK!#;;%!#;2&!|{&!|c$!#Tl&!#;C%!#3se!s+$]O!#ej&!#;8'!#:z$O;Q!&::$!&:,+F!s5$b!&l}0!$#w-!s=-!s]$!&d5<a!&`G64C!#6m%aO!&\y:!s@%!&ZY$4CO!#?t,!u<&>f|Q5tQ!%%j$ue!#dY$!s$'!s@+!&>^$!&3k&!&3^16ei2_3HGR!sw$_i2`3_H!t+%`!#R~$n20110!s#$12!s/&i2a1!#c#$ai2b3_H!%wJ$b!sX=!sS'c3_H!s3%c!sSEd2_!t4%d!sR?2!sR$e2M!#x`$ei2f3Hol!s_$fi2g3Hao!s3$g!sl+0!t@;h4Eout!s4$h!sTEi3Ei!%a<$i!sSEj2Lh!s2$j!uoEk2Lp!s2$k!sREl2Lw!s2$l!vCEm3HIN!sS$mi2n4HOUT!s4$n!u5Eo5Hstr!#Xs$o!tdEp3HP!#3t$p!sSEq3HHD!s3$q!sSEr3HPV!s3$r!sSEs2HW!s2$s!sREt2HS!s2$t!sREu3Hs!wh%u!w<Ev2HC!sR$vi2w2HM!s2$w!w9Ex2Z!zw%x!sRC!s+$S!sxEy2Zs!s2$y!sREz2C!zn%z!sRE{2C!v+%{!vYE|2C!zn%|!vXE}2Ev!sR$}i2~2H!$,2$~i302HRpB0130i312v'!s2$1i321!sU$3!#4o$Ui332s!~+$33i342hd!s2$4i352p!sP%5i361!t^$3!$wB$Zi372m1!s8$7o").
Qed.

Lemma RZ_st_head : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) w pv (arr_set hd i v') st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKit6u ()) [] "#'[Up%1p%2p%3p%4p%5p%6p%7p'2p'3g012XS10g013;S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g013YQ10Q11Q15!sE%:O1S1;pB1000S1<Q1<g014;S1=Q!s%$g015Jg0!sD$>Q!s%$g018DS1?f8f7f6f5f4f3O6g004GS1@g004bS1Ag007hS1Bf3O2S1Cg008cS1Df3g00>NS1Ep,2dsO1O2O2g00aQS1F!t'%acS1Gf2g005>S1Hg005[S1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q1@g01=9S1Mg01:YS1Nf;g009?S1Op,1pO1!sz$3O1g00P\S1Pg00P=S1Q!s8$KAS1RQ1>f:O2g01>=S1S!s5&O7Q1@Q1MQ!sy&<@S1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5=GS1V!sh-!s['8!s[+8!s[&g01?PS1W!s`'BZS1X!s`%p,2zpp,1Sf7!uu'@\S1Y!sQ$!sC$f7O4!s?%AfS1Z!s<,3!s<%C;S1[f<f;f7O3g01DRS1\!vs'O4O2!s$,Q1?f=g01EfS1]f<g01FiS1^g008FS1_Q!uE'g00:HS1`Q1Jf7O2S1aO2O1g01bCS1bQ1Uf6!x/$;f:g01c@S1c!vB$f7f5O4f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?f>Q!xr%=f;f9O4f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$CfB!wj&Af?f=O4f@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$GfF!vf&EfCfAO4fD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$KfJ!ui&IfGfEO4fH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$OfN!u0&MfKfIO4fL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$SfR!t_&QfOfMO4fP!t_%[fVfUfQ!t1%U!t>$RO4g002j!tQ$@Q1Ap,1Kp,2spO2!s4$2spQ1H!}g$Ig007CS1hQ!s%0!#Bh%iO1!s/%jO1S1kO2S1lO2O2S1m!t'+Q1Bp,1S!t%$Q1_p,1SQ!#CV%!s%+h!s+1h!s2'!t5&nO1S1o!t:%!s$22S1pQ!tC'q!tC'DQ1B!#>_'O2S1r!tK%!#>s,`Q1Jg00:eS1s!#Ec'S1tO2S1u!sx$S1vO2S1w!u@/!#9h'O2S1x!s{'!#9|'!sd$y!sd&zO2S1{!sd1V!sd,|!sd'!xK0Q!#GA/!sp&}O2S1~!sp/g00?lS20!su'!sr&!s7'Q1`g00A:!sq&!w6$4O1S2!s|$S22!vQ'23!tn1X!tn+24!tn'!s:&!w{4i!wM,S25O2S26!t~%27O2S28!t~2CaS29!|&$!t-%:!u&'!s;'Q1_g00DhS2;g00EHS2<Q1>g00EhS2=g00GDS2>!v<'!sj$?O1S2@g00H]S2AQ!sD-S2BO2S2C!vb'2DO2S2E!t_/J;S2F!t_-G!yN$_Q!s;+!#:J$g00LTS2H!t+1IO2S2J!t++KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2S!~W&mQ2SQ1?fZQ1]fY!~E9T!~E0S!~E$XfW!~E&VfTfRO4fU!~E%!sw%@Q1qQ2RQ1?f^Q1]f]!t$9X!t$0W!t$$\f[!t$&ZfXfVO4fY!t$%!sw%@Q1wQ2QQ1?fbQ1]fa!t$9\!t$0[!t$$`f_!t$&^f\fZO4f]!t$%!sw%@Q1{Q2PQ1?ffQ1]fe!t$9`!t$0_!t$$dfc!t$&bf`f^O4fa!t$%!sw%@Q1~Q2OQ1?fjQ1]fi!t$9d!t$0c!t$$hfg!t$&ffdfbO4fe!t$%!sw%@Q23Q2NQ1?fnQ1]fm!t$9h!t$0g!t$$lfk!t$&jfhffO4fi!t$$!sw&@Q28Q2MQ1?frQ1]fq!t$9l!t$0k!t$$pfo!t$&nflfjO4fm!t$%!sw%@Q2EQ2LQ1?fvQ1]fu!t$9p!t$0o!t$$tfs!t$&rfpfnO4fq!t$%EQ2LfQQ1\fwfvfuft!#=B%FQ1>!#Cp%xO2Q1t!#;S%!s>-wO2Q!#6x+!sE4vO2!#5a,!sE+=Q2HfuO1Q2I!sZ0_Q2;Q2<Q1>Q2=fuO1O2O1S2TQ2A!s4%Q2!#C>&AQ1B!s=,1AQ2@Q2!|z%!s$&Q1?f{Q1]fz!vA9u!vA0t!vA$yfx!vA&wfufsO4fv!yG%!uJ-zO2S2U!v+22U!u}?y!u}>x!u}Cx!u}'VQ2A!s4%!u}5x!u}/V!u}1!tZ1{!wx;2U!tr<y!trCy!tr'WQ2A!s4%!tr5y!tr/W!wo0p+01@Q1]f~!wr9y!wr0x!wr$}f|!wr&{fyfwO4fz!wr4}O2S2X!uf:X!uf<|!ufC|!uf'YQ2A!s4%!uf5|!uf/Y!wX=~!y4>}!tXC}!tX'ZQ2A!s4%!tX5}!tX/Z!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01Bp+01A!wG%!x+$f}f{O4f~!wJ3!sN$!uX=!sE%!u[A!sJ&!u^%[Q2A!s7+!ua4!s@,!ud&[!w<3!tC'B!tCFB!tC'\!t%&B!tC<B!tC/\!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%Fp+01E!w,,Dp!wB'@O4p+01C!w6+!uO'D!uOFE!uO']!u5&E!uO<E!uO/]!{$4!t%4F!t%'^!sg&F!t%<F!t%/^!vP-L!vP&K!vP<F!vP3E!vP'!sE$I!vP,!v2$!ve$D!vP%G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$O1!vG+!s\-J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'Np+01M!uz,Lp!v7'H!uz%K!uz%!th-L!th=M!th'g01dS!#j&&UO1S2_O1S2`g00Q;S2ag00QfS2bQ2`!sL'!s%$2`O1S2cO1S2dO1S2eO1S2fO2S2gQ1DQ2!#K[$5O1S2hO2S2ig00R>S2jg00RcS2k!tZ$bQ2;Q1Dg00SBS2lQ2`Q21g00SdS2m!sH$1O2S2nQ2fQ2hQ!s:&!sw$oO<S2pg00T>S2q!uS0NO!s\$rO1!v,';Q2r!xe%qQ!#Ka$s!sA'@O2S2tg01elS2u!w'&L!vV%!}L%M!s3'!s>$S2v!s4'G!x:&LO2O2!#qa$!s+%g00TcS2wQ1JQ1kO2S2x!#RX&JO2S2y!sh'kO2!s?'l!si'S2z!s/'{!sN'!s\$|g00UKS2}g00UgS2~!t,%f1O3pB0000i202HapB0120S30Q2|Q2}!si'l!tq-!sF$1Q!to&KO2S32Q!td,K!td,L!td+33!s/'4!t#&!tO&K!tO,!tI'5!sH'v!tA16Q!w$%S!w$2SO2Q!vu2U!vu6f2Q2mg00VKg00W1!v8'O2Q2yeS37O1S38Q33f5Q!s3%9Q2zg00WRS3:g00X2S3;O1g00X^S3<Q!s3&Y>S3=Q1>!s3%\S3>!s3'Z:S3?g00Z^S3@!s;'[IS3Ag00[hS3BQ3Bg00\HS3Cg00\hS3D!#QO$]SS3E!{$+3Fg00^6S3GQ!s<&hO2S3HO4g00^]S3IO7g00_=Q!t6&Q3CO2S3Jg00__f!up+`QS3Kg00a1S3!v`$FQ!s6%kf0f2O2Q3LO3dg00bWQ1>Q1Bf1O3O4S3Mi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2if0i247__arith!s<$4i256__sat6!s6$5i26!s6%4!s6$6S3Ni27!s9%2!s9$7i28!s6%3!s6$8!sO%i29!s<%5!s6$9!su':!s<%7!s6$:i2;5cstr0!s5$;i2<4cstr!s4$<O4O2g01XLS3Op,3memg01f]!um$>g00d>S3Pg00dZ!s9%O2S3QQ2`g01g:!#_=$1Sp,2spp,1p!#f9%2dsO6g00fN!s[%!yy$BO4S3RO4S3SO3g01hG!sC&3SO3O3flQ1[p+01T!{1$!~r$O3!#wP$`SS3!s=$TO1Q1@p,3ROM!s6,g01WDS3Ug01^US3Vp+01PO1!{f$!sL%3Q1@Q3O!s3$g00NGS3W!u''!}n$X!s/$3Q19g00MnS3YQ1FQ1;!v1%f0!zq$nLS3ZQ1:O1S3[O3O1S3\Q!sP++01Vf1O1Q!sB%!|z%i2=1x!}n$=!#A//V!#:a%U!#:a;P!#:a2O!#:a&!v?%!#:a+R!sU$p+01N!#:a$QO6f0Q!vP%V!vP2W!s6$Q3UQ!vF%S!vF%X!sB%!vF-WQ!v3-Q!u_2Y!u_4!uZ1!t?-X!t?2T!t?%Y!sB%!t?-X!t??Z!t?>!vq&Z!vq&Y!vq<T!vq3S!vq'!uu%!vq,!tx%p+01R!vq%UO6f0!uK,Z!uK2W!uK%\p+01[!uK/[!uK?]!uK@!t,-X!t,%!uU$\!t,/\!t,?^!t,<!vP&^!vP&]!vP<X!vP3W!vP'!ua%!vP,Zp!ve'V!vP%!#_C$!u9+Z!u9%_!tF$!u9/_!u9?a!u9>!sg'`!sg?b!sg:!ux&b!ux&a!ux<\!ux3[!ux'`!u4%!ux+^p!v5'Z!ux%!#a;$!ts%b!ts?e!ts:g01NPS3!#73$!#P?&aO2S3^!s9$!#|R%!u:&e!u:<`O2O2S3_!u=/_O2S3`O3S3a!$,?Ap+01dO2S3b!#zo$!s6+c!$#[,Q3a!$$:7p+01cO2S3d!sc,!s6$e!sc3V!sc/f0!sU%!v|,bp!w9'^O4S3fO2O7S3g!sj$W!sj'!#y72!vN%!#y:+Q3a!sB%!s>$4S3h!sA$Z!s>13S3i!s>$[p+01fQ3a!s>&Q!xM%d!u;$Q3f!sm&!#5K$!s$'i2>1zpB012>g01GnS3j!wm0d!wm<_!wm%k!wm/^O2S3lO3S3m!wm=3dQ!vn2m!wS<bO2!wP,b!vd%n!s`1!wP0Q3^!wQ3!v,$!~#$]O4S3o!sk%p!wQ-m!wQ9`O6S3q!wT-m!w<+`O4S3r!wT'!s>/3S3s!wT,eQ3m!s>+t!wW&c!uB$Q3o!sp+uO2S3vO2S3wO2S3xO2S3yO2S3zO2g00NdS3{Q1UQ2`Q2aQ2b!s2%!#H~%J!#EC%|Q2jQ!#Mx0Q2l!vl$J!#MZ%1JO2S3}!#N/$Q2nO<Q!#M[1`O!sr$~O1S4!#Pe';Q3~!s>$41Q2sQ2t!#IG%_!#M1$4!#IJ,_!#IJ4a!#IJ5S43Q2xQ2{Q30Q31Q32Q34Q35Q!#JK'e!t&&4!t&,e!t&5g!t&85Q38Q33Q39Q2zQ3:Q3;O1Q!#Iq%Q!#Il%Q!#Ig%Q3?!#HM+AQ3B!s%$CQ3DQ1>!#I-%!vV$46Q3GQ3FO4Q3IO7Q3JQ3M!#H#$!#Gs$!#Gj%3|f!#F9$!#GE$!#Fj$!#Ga$7!#G4-!#G&-!#Fx$!#Fo$!#Fg&!xY&!#T0$2fO1S47!xa%!#Sm%h!#y:$48O1S49O2S4:!xq9!x]'Q47Q49!xz&!sX%;O<Q40Q!xG+42Q!wa>44Q!v{pFQ!#M1'!t]%<!v{C4:!v{iS4=O4g00c6S4>Q3PQ3QQ1Ug00e!#JD@S4?Q3RO4!sY&2`Q!s7&S4@O2g01HIS4AQ!#ZV$e!#5Z=bQ3cQ3_Q3`p+01W!}>3a!|~%BO1S4C!}>,!s7%DO2S4E!}A0`!|=&F!|=,`!|=5b!|=8G!}ABf!t&&H!t&,f!t&5h!sL&I!t,3J!}Dt!vj%O2S4Kg00meS4LQ4K!yQC1A!wL,!sh'!yc7S4M!yfSS4NQ4CQ!wZ+4FQ!vt>4HQ!v31p-0!uT$!v91g00jVS4OQ1>f!uc$PQ!#WJ+k4S4Q!vH7g00oQS4R!vd9!v{FBO2S4SQ3Gg00mBS4T!s<$3O2S4U!w%&g0105S4V!ss7f3O6S4WO7Q3ZQ3B!x@C4SQ4LQ!t$+S4XO8!x0;i2?4__x1pB012?i2@4__p!s4%@!va&1!$32%f0O2f!#d5%1B!v]%Y!#F&,?!s+$@f0Q1v!}[+f|O3!x}5!xzS!xwB!#_d%IQ17O1S4ZO2S4[!#_l+4Z!#_l+HQ1J!s7$S4\!#_w'4]!s/'^!#_w/4Z!#_w34_!#aB/!sk,!#`#%4`!~K6!}}'a!~K,h!~K5j!#3O7b!{;,4]f8!#_u$4c!{H,!#ZD&fnS4dQ3;g00gNS4eg00h:S4f!sD%hcS4g!sR$UO2S4hQ!s?$Q!s:&!$T'%2S4i!s9'QO2S4jO3S4kO3S4lg00iLS4mO2!|b'O3S4n!|g/8S4o!s{$!|m$2O2S4pf1Q!s;%!#4B%f3Q!sK/!{i$qf3!sE'O4S4rO4O4!#4j'!}H9!{gB!|n%2!#5%'sg01IYS4tg00nnS4u!sL$6!sO'oO2O3S4v!#5D'!|t&!tJ:!~g:!}r:5O6S4w!u#@g00l<S4x!td$UQ4vO3Q4Lg01J@S4y!tz&11Q1j!w<%z!tw&!~oL!t$+!uo%KQ4sO3O3S4{Q4LQ!t1,8O3S4|!#3>'}O8!#3@<!#38&A4__x2!s4$Ai2B4__x!sB%B!#3L0!s%%FQ1>f!#|'&!y9$~O3Q1@f!$<8%!sB+3O2S50O2S51!$<v&5!#4%$_f2!sJ$!#9f$f3!sB%3!}B1!#4C0A!s+$B!#4O+r!$%'+!#M-'22O2!#4f+fp+01@O!#4G$4i2C!#d~$!#4]$C!#4{WCi2D!sl%!sB%D!s+$!#59H!#;2B!w+,!~c&1hd!~B'hQ4jO3Q4e!s7'jQ4hO3Q4mO2!~,/!#>~'!}X&pf1!}N-5!}JD!{~;X!|%;4O6S55!}#\!#;KFs!~2'4w!#<,Q!|B26!|B'56!}4'!|'D!{{%!{m%i2E4__p!|7%ES57!w{0!#{O&f!{X$8f!#{c-!|5$59f4!#<i&!{i%!|'%:!{ZB@!s+$ES5;f0Q!$%V$k!$Ge-Q1}!s:&!#UI%ftp+01g!{_'!{OX!#CH&5<Q3]Q2kQ1U!s+$!$GQ$!#XF6a!}{%=Q2;f0O1O2S5>!~/$i2F1n!vR$FS5?!|3B4[Q4^Q4_Q!#<t14aQ!#<60Q!#</&!#4K/!|H$!|5-!#;k%g01JcS5@!s1%KL!sT$JO2S5AQ4iO3!|l$S5B!|`&!|^A4rO4S5C!|Y[w!#87P!#;$'nO2S5DO3O3!{B$!#975!#;2g6O6S5E!trBsQ3GQ5D!#:bW56Q46!u;&|!}>W!#:3&!}<&F!xr31@f!#LD$_f0Q4~O!$Ok&Q1@f5Q1Df2!#:8$G!}C&_Q5:!x|$!#9uK!}G'H!$,9&p+01nO2Q1|!}O,!s:$!}J,wp+01jO7!}J-!#9yY!s+$!#9o/S5IQ2<Q1:Q3`O2S5Jg01iPS5K!#gL,5LO6S5M!~+/g011aS5N!~4'!$V2-!#Ox&!#bO&e!#dE$Q5=!vT%5>!$Vv,O!#5i$F!#;GS!wz,!}w;gQ1>Q2cO2S5O!s:&!}}$Q5AQ4hO3S5P!}s&Q!}s&S5R!sl3!sa+!su&!vC$S!su4!sC%!vK$TO3!~w$S5UO3S5VO3S5W!~z2!~|5!s+-!#GR&4!#GL%6O2S5XO4f2!#<~+!#H#6!sS$5O2S5YO4S5Z!#GmCg00kXS5[!#<MU!#3p:!$]B'!$],$5\O1S5]O2S5^O3S5_O3S5`!}v$!sV%!sP&2S5a!#HM'!~fFa!tG4iO2S5b!#59'!#R\'5c!#5<D!#4_B4tQ5_!#J<`!#?YF!u?%4O2S5d!v'H5dQ3GQ5b!#6J'S5e!tn+!xEX{!#A2+!w&/5d!#A2$f!wjOf!#7R+!wT,gO7O8S5h!#7\Pi2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__x6!s4$IQ!~u5!#4S&f0!#Jz%!|1$iO2!#BE$!#Jq,Jf!wC$jO2S5k!#Bj$lO2S5m!#L#%!sL'!}G$nO!$@E+f5O2Q1Df5f6!#@X$o!tD,3!#Kt-4!sE%pQ1_f5Q5nO2S5q!#9B+qQ1JO!#9Y%r!#9F3!#9L<G!s+$H!s+$If0!#LL-!#9I-i!#BY,!#7C&m!#Ld-9fa!#7W$!#91$4!#9=@i2J7__sat1!#a%$J!#9N-Q5JQ5LO6O@i2K3Ap!xJ%KQ3jQ3nQ3zQ3{Q2_!#q5+!s2$!#ZG%I!#3H-s!#qB$5t!#kO9_Q5s!#kF%5sO2!#q?-!#kL~!#kL@E!t]+!#oFG5t!#oFi4=O4Q!#kD'2_!#ji&Q4@O2Q!#jd-!#xk03dQ3e!#jZ+S!#QE^!vYa46Q4LQ46!vQC1A!u1$J!#h?8!vYS!#h9tQ!#h&+!#S7U!#fk-!#f>>!#6%,@S5u!#f1+58f1O2Q!#ex6S5vf0Q1z!xr+fx!#e{~!#e{%!#N[TQ!#C_:5PQ4k!#N,3S5w!#B2E3Q4q!#B$3!s2+!#bU`!#>g$^!#>g`!#OJB!#At%!#a:R56!#MK/S5x!#MNW!#`[5f2O3S5yQ!#`,$5:!#LxKS5zf0Q1x!#_r61O2!z],bf{!#W6/!#LjkQ5<Q!#LE0!#=M'!#5w,`Q1JQ3b!#L13T!#L1{!#KL=!#K8'5SO3Q5U!#Fo$!#JzGOQ1>!#@o${!{f/S5|f1!|:86Q5XO4f3Q5Y!#kZF!#JfohQ5\!#J6$}!#IJ&!#J@+!#IJj}!}aJ!#G|a!}2%!#Gc+!#G'$!}6VG!#Fp$!#Fh<!#F#'f6O3Q!#E\0!#FU$~Q5qO2Q!#E4~!#E4-lO2S60!~%,9f]!#E7M!s+$!#E+;L3Ap!#:V$LQ3jQ3pQ3yg01NnS61!v/$R!{3$oO2S62!s1$g!vX$>g01ja!#A@%d!u'+p!$:6/^p!$GT&N!#Du_1!#:b8g01l6S63!s1&_!s-%m@!#Rl&64Q!#VF$k!#b5<!#a}D!{jGD!#:MaX!t4BU!#`}:!sw`!#lG'!#a6R!|;-yQ1@Q4YQ1Df!#sM%Q1@Q59Q5G!#:_Bf0!{a,Q60p+01jfZp+01fO5!{@-!#B%[!z0^5uQ!#Cg$}!#aw+s!#Cgh!td@!#Cg:!$%:$!$>T$S65!#c{+g!$%:4i!sL&6!$%=167!#DPA!#D&9!#:h&2!#C|$!#Cpp!#:H$5\O2S68!#C{~!#;m668O3S69O3S6:!#D?:!#CjXQ!#Bu$!#h\,!#7u+oO2!yk,]fv!#Buy!#6od!#Au163!s+$4!#qg+!#6S;!y0bU!y0$!#4L&S6;!wT+6;!wRI!{;'FQ1>f0f1O3Q5y!#474f0Q66Q4I!#<=$!~=fO<Q3^g01m^!$Nc76<O6Q3jQ3qQ3xQ3{Q2`Q2d!$G7+2dO!$G/,5\O1S6=O2S6>!$G#A2dQ6=!#Z_%!sX%?!$G#~!$G#N!t]%@!#W1B6>!$J|pdQ!$Jt&6=!$HS$6A!vc:!vZ$6?!$Jd%!$JY~!$JYD6@Q3GQ!$JND6A!vMi!#^$$4@!#^'&d!#^'&O2g01L5!#^&+!$Zs7!#^++K!$Vs$!sS?O6e!#^Q_!#='&27!t/+fl!#='g24e!#Ypw!#]elW!#:zI!$w6%5O2O3S6B!#X5W!s]&!#~Z+!#^wF!#^t'f1!#m@'25O2S6C!#~='!$9S%25!#~%2!#_='f0Q24!xL,o!xL0!#;bl1!%P?/g01MGO2S6D!td$eQ5!sH%BQ3_O2e!#X%+5?Q5I!sc&3_Q2;!%,:$6EO2S6F!sc'!#Ms$!#X_56D!#XI/X!#XIo!#=C'5V!#=,$!#XK2SQ!#}8+6G!#X8-S6H!#D#A5{!#{s$qO4S6I!#Wj}sQ69!#uE1!zjHs!#M15!#yQr!#|KI5aQ3GQ!#FK'!#Dy-!v6V!uV&!v<'!#yC+aO3S6JO3S6K!teH!si%6K!#yF4!$1tWGQ!z;/!{F%51f0O2S6L!{S$Cf!%8n+CQ1Df3!#w_$!#YE+2!~h%5~!#wb+~!#nK$2O2!#d,GG!#PR-p!#Y51!#3K&9!#Cd$!#H4-!~~;Ji2M!#w4%!u{%M!#3=/!}}+3_!u%%6F!}}0!~[+O>i2N3Ap!t6%NQ3jQ3rQ3w!#Cy&fQ2aQ2gQ2iQ2p!#?STN!s}$!#AMWf!#AM'2h!#AM%M!#AM9!%9Z$o!#AM~!#AMK3H!#AMIM!#AMxf!#AM+Q3]Q1=Q2IQ1=!$sX/fQ1^Q5=O!$s=,`O2S6NO3!%`9-!%~C7!|F$O!%sp%!s3$PO7i2O1!%:^$OQ61!%F}+aO1!tJ+!tG%!t,=6OQ6PO7!sl%p+01GQ2IfLO6!se,e!se>2J!$s|%2IO2S6QO7!#{F+f!s^A6QQ5=Q6Nf0!$g&2b!#`+$RO1S6S!#<X%2;Q!s7%TO2S6U!yz&!#XE$!$pw$S6V!#XE+a!#XE4c!$ZY66W!z`<65Q67Q!$dBTQ6SQ!to+6VQ!t1D!#FA7K!v[,fh!#FBg!teA!#\G@!#[y&X!w$,i!w$5k!w$8Y!#\D>!~S3!$Qw[55!#Z{JsO3S6ZQ3G!$H18}!$P?N!$P'-f!$/}$_f0f!z}$[!#FU2!$3h,!$BI$!#Fa7A!#Fg+GQ2J!xu-kO4!xu-!#Fkl!zn`7Q!$Ql,l!$Ql5l!#]b+!$e>$!$Qlf!$QiJbO2O2S6\!$Qi+6]!w=&012F!{zZ6XQ!{<7Q5FQ!$JP0oO!$JP4o!v-,x!|C$!$JPx!$JM%6NO2S6^Q!$JH'`O2S6_!#KE7!%s80!$JA+2!%JS$6\!#@b%]!sM,!#Kb,!y\S!#DM-1>Q!#K%35|f1Q!$GEE!#G\:5c!#G_AZ!#I&/!#HU-h!#y&Z!uK35NQ5l!vR$[!~Q&!$?r'4O2S6`Q1Df4f5!#Fu,53Q1_f4Q5iO2S6a!#Fx'6a!#FxQ!s+$H!#F~2j!|3,!#3b/:p+01f!zI0!#xg-Mi2P!#Fv%!v#%Pi2Q!s7&!#::$Qi2R!s7&!se%R!zL06^Q6_!#yH$S2Zi!s<$S!#@=+fLO6Q3hei2T3Ap!{S%TQ3jQ3sQ3v!#G<&e!#d7,e!#d7-1iO1S6bO2S6c!#d7BeQ6b!#d7&!sX$d!#d7~!#d7O!t]$e!#FACc!#d7pe!#d7+b!#Ih%f!vc:!vZ$6d!#d7~!#d7Le!#IhIf!#Ihxe!#Ih,!$C9,!&+3,!#Fq14!x_%P!$#l$OJ!%P{$1Oj!#:G$1Q1BO4i2U1ipB012U!#di+CQ!%&E`!#E++D!tn,!#E+i!$?6|!s%%!#]<2TQ4lO!$fCB!#z52!$6_-qf5!$?=,!s2-!$ZM,!sm75Q5Y!sW1f5!sO05{!t$=O!#uGa!$Vy-hQ5]!#@Y$g!{b&S6h!$6g`!#_B'gO3Q4t!s7'!$[s&48O1O2!tN,!s6%O3S6i!tP+j!#}'Z!$hs87O6S6k!#III6iO3S6l!#iB:!${i$!$7n_@!zX66`!%pP'f2!$VZ$_!#]Z$S6m!${v$7!#Ir%!sA$!#=~&!#J4+5p!$Be6!$81H@f0Q2:!%nx%oO1Q2B!%nv5oO!%r%%!~T+RfVfk!$8#/!$C/~!$C/'!#5m,!#E/+6TO!$C51!&;^,!$C6m!#3P7!$g3%dO2S6nQ5W!#3[&!$$c2n!#j5+!$CDC5{!#3t15Xf8!~r-8!#3tK8!$D8%8O2!s^1!%0j+!s+%!sL$7O2!sJ0!#4&Q!#GhZl!#Gh:!t6:!#4UD!#3M,!$b\$!$B\`i2V4__x!#]t$Vi2W4__x8!s4$WQ!y>;!#I''!$bk$_!$af&!#I8&AQ1B!&ba$!~\'3!&cM$_f7!wv$!$bP,6O2Q1Df6f7O!#iP/4!#Uc-!~u&_f6Q1aO2S6o!#Il+o!#Il$4!#Il5!#34NI!s+$V!s+$Wf0!#3=%j!#3='!#jB:!#3U1j!#3U39fMfQp+01eO<!w^$4!#3&9!#Jf%!s+$P!#3<0!$D[&Q3iei2X3Ap!#3{$XQ3jQ3tQ3ug01ZZ!t4$p+01dQ3kQ3lp+01`f}!$<u`!#We/j!#We5!#MG+fs!#M:$!#Wex3_!#WJ'!#WG-!$=dX!#ZF1!#WG<mO!#WG4!%[`+fv!x}$!#WG~Q3lO2S6p!#WG+^O2S6q!#WG0g01]KS6r!%h2%aO1!vN-!~h%!}B%!}-$3_f0!}-%0Q6FO2O2g01\4p!%gM$g01o5S6!%\Z$AQ5=!#`<$tQ1Df1Q1_Q5=Q!#}G$uO2S6vO2Q1@Q!sF11JO2S6w!#\K$xg01o\S6yQ6tQ6v!sQ3>f!%E,$!s\$1S6zO2S6{O2g020ES6|Q6tO1Q2j!#4/&D!sY0D!s=&6|!$G$$0O2O1i2Y1y!sH$Y!sN%S6}f1f1!#R5$f1O2Q6uQ6{g020c!#5;6_!t20!s19_!sS&!sz$g021!$R&%g021lQ1_!t[&4O2i2Z1m!s]$Z!wQ&5=Q5!$8|&5=O2Q6EQ6zg022P!#Pe%!t&&;Q2;!tO:2k!&->&!{}&!sI'UQ1JQ3}O<OBS6~O<O6f0O4Q6x!#m]2cO1O2S70O1S7!&-Y,7!#a?$72!#mZ/!%U8$S73!|',b!#iX4d!#iX674!#3x<!#LV0!%4=&!s%+!w]0!#?`$6G!#Lb5!%4#5O3S75!$dz=!#?x'4!#>W,!s21!sO&q!s=/!s?/!s+%p!s\0!$Hl,O!#krZ!#ILFT!s+$8O2S76!$\f36O2S77!uz%8!$&YS!t0%78Q46O3O!$+F~!$+F$77!tkH77!tk$!%'$'n!ze%9O!$+VJ5E!s@;6k!s@;!#N=98O6!sXR9!sX>!vXV76!xE[!yD-79O3!xP/!u1::O6O7!s$+!#EIZ!%9e%i2[4__p!sR%[i2\4__p!%%I$\i2]4__p!%%I$]!~i?1@Q6L!#:`$1_Q51!&6w%!#:&%!#g]%!%M'$7:Q5Nf6Q5Nf7Q5Nf8Q5Nf9Q5N!#;#$f3!%%w$Df!$/o$O2f:O!%ts'!#DuK!%:p%!s+$[!s+$\!s+$]f0!t9+!&eK'!&|l$Df=Q22!#Fv'!#G9$X!sH46O!#j6+!#E-+!sF+!#PJ/!#Ee1!|0$!#P:$O!#j}/T!t431y!sE/O!sE4u!sE,p,1S!s@-p!s_-3X!s?,!&2v'2FR!vj&!#Ar$!$T>+!#A|&=f;!#A~$!#A0$!#Dh_i2^3Hx!#cW$^O3i2_2Hx!yf$_!#;f%!#A\'`O1Q3kQ6EO3eQ6pQ6qO6!$dTh1>Q!%[[+!#8u+!%;+@5{!#9v13!#9@N!#]xhU!#]x2s!$;-$7;!#3n'!$F>F4UQ4LQ!s[+!$:|c1C!#PZ+1!%Oi$_!%EZ$O3Q1Af2Q6m!$:MK!#OA$k!#[X:k!|B%fNfR!#L8t9!#G{'g01_iS7<Q18f0O2S7!|G%Q7=!#G>%2;f1!}q'!&/K/g!&/K9!vV$F!t2,3_Q!s{-!#I^$f2f1fCf1Q!#IU,Q!tS%1O2S7>O2S7?!sY$>Q6uO2S7@!~<%!s<,!#IL$7AQ6yQ7?Q7!sB/{O2Q6|Q7?!#I$?6}Q7>Q7!#Ga%Q7>!#H^&Q!#F,,7AQ71Q!#E['73Q!#DuN!yU0!#D5,!$GbD!#<{V!$cC%s!#<{G!%Oa$!$D<%:!#BB~!#BB-!$fZ,!u@@8Q3G!#]I8!tIWU!v6Z4UQ6J!v6-!#3Hd!#:w$_f0!%[y$7B!%q{$!#Q>%7B!#?#+7:!#>W%2f3!sI%3Q5kO!$G6K!#;,2!|m%!}@$!#;7&!#;5%!#3ee!s+$^O!#g3&!#;&'!#:l$O;Q!&;;$!&;-+F!s5$b!&mq13d!&i67!$%S-!s=,!$A<-!&a;34D!#6_%aO!&]m:!s@%!&[M$4D!#@%&!#>b%B012>f|Q62Q!$f&$ue!#ez$!s$'!s@+!&?_$!&4v&!&4i16ei2`3HGR!sw$`i2a3_H!t+%a!#TG$n20110!s#$12!s/&i2b1!#dH$bi2c3_H!%xR$c!sX=!sS'd3_H!s3%d!sSEe2_!t4%e!sR?2!sR$f2M!y7%fi2g3Hol!s_$gi2h3Hao!s3$h!sl+0!t@;i4Eout!s4$i!sTEj3Ei!%bM$j!sSEk2Lh!s2$k!uoEl2Lp!s2$l!sREm2Lw!s2$m!vCEn3HIN!sS$ni2o4HOUT!s4$o!u5Ep5Hstr!#Z<$p!tdEq3HP!#3f$q!sSEr3HHD!s3$r!sSEs3HPV!s3$s!sSEt2HW!s2$t!sREu2HS!s2$u!sREv3Hs!wh%v!w<Ew2HC!sR$wi2x2HM!s2$x!w9Ey2Z!zw%y!sRC!s+$S!sxEz2Zs!s2$z!sRE{2C!zn%{!sRE|2C!v+%|!vYE}2C!zn%}!vXE~2Ev!sR$~i302HipB0130i312HR!s2$1i322v'!s2$2i331!sU$3!#;2$Ui342s!~+$34i352hd!s2$5i362p!sP%6i371!t^$3!#r;$Zi382m1!s8$8o").
Qed.

(* [comment removed for export] *)
Lemma RZ_st_strm : forall m1 m w pv hd st st' (o : Z) (n : nat) v,
  RZ m1 m w pv hd st ->
  zsl_scalars s6u_segs (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) strm zp S st' ->
  cs_input st' = cs_input st -> cs_out_rev st' = cs_out_rev st ->
  Z.of_nat (length (cs_out_rev st')) + cs_avail_out st' = OLEN0 + AV0 -> 0 <= cs_avail_out st' ->
  0 <= o -> o + Z.of_nat n <= 112 ->
  RZ m1 (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) w pv hd st'.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKit6u ()) [] "#'&Np%1p%2p%3p%4p%5p%6p'2p'3g012XS10g013;S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g013YQ10Q11Q15!sE%:O1S1;pB1000S1<Q1<g014;S1=Q!s%$g015JS1>Q1>g0!sJ$?g00RcS1@Q1?g018DS1Af9f8f7f6f5f4O6g01?PS1Bg01:YS1Cg01EfS1Df9g01FiS1Eg008FS1Fg00BZS1Gp,1pO1f3O2O1g01bCS1Hf2f1O2O3Q!sE'p,2zpp,1S!t2%0aQS1I!tq$0LTS1Jf5O1Q1Jf6O1O3Q1Ig00X^S1KQ1?O1g00EhS1Lf6O1Q1Lf7!sK&Q1?Q!tV$DhS1Mg00EHS1N!s<$!sK%!t`$0H]S1O!s6%Q1FQ1MQ!sK'g00GDS1Pp,2dsO1O1O2S1QO1S1RQ1OQ!s?-S1SO2S1TO3g004bS1Ug007hS1VQ1Of8!t&%UQ1Vf8O2S1W!s3$Ff9Q1M!sD%g005[S1X!xl27CS1YQ1YQ!xr'ZO1S1[!tZ$!s6$\O2f7Q1AfAf@f?f>f=f<!v`$4GS1]g01=9S1^Q1CfAg009?S1_!w8%Q1X!s{$g00P\S1`g00P=S1a!s8$KAS1bQ1?f@O2g01>=S1c!s5&O7Q1]Q!sy,<@S1d!sy-2!ty+eQ1`!s%$a!s6%fQ!sz%?O2Q!su%?!su5=GS1g!su'eQ!s[+>!s[+>!s[+B!s[$!yZ6=O6Q!us$@\S1h!sL$!sC$f=O4!s?%AfS1i!s<,3!s<%C;S1jfBfAf=O3g01DRS1k!vv'O4O2!s$,Q1AfCQ1DfBQ1E!yM$!{O'<O2O1Q1Hf;f:O2O3!w`&=O6f0!u_&CQ!wL3!vF'!ud&BO2S1l!ug&!s3$m!vG/DQ!w9,!vB%lQ!sH4!vd7A!vd+A!vd1D!vd6@!vd$Q!v_%D!vI%@!v_$Q1i!s7,3!s7$jfEfD!s4%kfC!vb$@!vP3!tk'E!u54!tk$C!tk+C!y-1E!uC4!ue-B!sH&!u54A!u5/E!t|%A!u5+!s7+!u5'FfE!s4%kfD!u7%!u5/Q1AfGQ1DfF!x]3@!x]'!zX%3!u~$CfA!x]-G!uf9EO2S1n!ui&!s3$o!ul/H!ul4nQ!sH+B!sH&!ul4D!ul/H!u[%D!ul+!s7+!ul'IfH!s4%kfG!uy$D!ul1!t['I!yf9F!wy+F!yf1I!ti6E!ti/I!tX%E!ti+!s7+!ti'JfI!s4%kfH!tk%!ti,Q1AfKQ1DfJ!wU3D!wU'CfB!wU$I!sd$E!wU-K!uB9H!uB+H!uB1L!uB6H!uB/L!u1%H!uB+!s7+!uB'MfL!s4%kfK!uO$H!uB/!t7'M!t76I!t7/M!s~%I!t7+!s7+!t7'NfM!s4%kfL!t9%!t7'Q1AfOQ1DfN!vQ3H!vQ'G!x4$3!t|$KfI!vQ%!th$O!th6K!th/P!tW%L!th+!s7+!th'QfP!s4%kfO!tu$L!th,!sl'Q!s[%M!sl+!s7+!sl'RfQ!s4%kfP!sn%!sl%Q1AfSQ1DfR!uT3L!uT'KfJ!uT$Q!s`$M!uT%!tE$S!t4%O!tE+T!s7%P!tE+UfT!s4%kfS!tR$P!tE'!sV$U!sV%Q!sV+VfU!s4%kfT!sX%O4!ts%WQ1DfV!ts3P!ts'OfN!ts$U!s^$Q!ts%ifW!t/%S!t/+YfXfT!t/%W!t<$T!t/%!sC$ZfYfU!sC%X!sE%O4Q1Af[Q1DfZ!tJ3T!tJ'SfR!tJ$Y!s\$U!tJ%jf\f[fW!st%[!t%$XO4g002j!t<$]Q1Up,1Kp,2spO2!s4$2spg005>S1p!|p$XQ!#@R%YQ!#@N$q!#>O$rO1S1sO2S1tO2O2S1u!sy+Q1Vp,1S!sw$Q1Fp,1SQ!#AS0!st$!s+/Y!s2'!#?e%vO1S1w!#A`&!s$02S1xQ!tC'y!tC%g008cS1zQ1V!#=4'O2S1{!tP%!s:+g00:HS1|Q1eg00:eS1}!#D4&2S1~O2S20!t&$S21O2S22!uJ/!#8W'O2S23!t$'!#8k'!sd$4!sd&5O2S26!sd1g!sd,7!sd'!#4z'!ta&>NS28!ta+O2S29!sx&:O2S2;!sx/g00?lS2<!s}'!sz&!s7'Q1|g00A:!st&!wH$4O1S2=!t#%>!vc'2?!tv1G!tv,@!tv'!s:&Q1\O2!t_&AO2S2B!t_2CaS2C!{V$!sg%D!tc'!s;'Q1T!sh+EO2S2F!se/J;S2G!se-HQ1z!se$!s;'!#8=$Q1J!#I6/2IO2S2J!t#+KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2S!}+&uQ2SQ1Af`Q1Df_!|r3Y!|r'XfW!|r$^f]f\fZ!|r%!sb%]Q1yQ2RQ1AfdQ1Dfc!sk3]!sk'\f[!sk$bfaf`f^!sk%!sb%]Q22Q2QQ1AfhQ1Dfg!sk3a!sk'`f_!sk$ffefdfb!sk$!sb&]Q26Q2PQ1AflQ1Dfk!sk3e!sk'dfc!sk$jfifhff!sk%!sb%]Q2;Q2OQ1AfpQ1Dfo!sk3i!sk'hfg!sk$nfmflfj!sk%!sb%]Q2?Q2NQ1AftQ1Dfs!sk3m!sk'lfk!sk$rfqfpfn!sk%!sb%]Q2BQ2MQ1AfxQ1Dfw!sk3q!sk'pfo!sk$vfuftfr!sk%!sb%]Q2FQ2LQ1Af|Q1Df{!sk3u!sk'tfs!sk$zfyfxfv!sk%FQ2LfQQ1kf}f|f{fz!#9b%!#QZ$bQ1?f~O2Q1~!#80%!s>-}O2Q!#3j+!sE4|O2Q!~N,!sE+=Q1Jf{O1Q2I!sZ0!#R>/f{!#Rc$S2TQ1O!s4%Q1T!sW&!~%%!s=+UQ1RQ2TO!#II/Ap+01BQ1Dp+01A!v23z!v2'yfxO2O3p+01@f~f}f{!zs%!u>,!sf$O2S2U!u{22U!ut>!sw$!uw>~!uwC~!uw'!u`$~!uw9~!uw/V!uw1!t]4B!wu;2U!tu;!u<%!txA!sJ&!t{%WQ1O!s7+!t~4!s@-!u%%W!wx4F!wx&E!wx3~!wx'}f|!wx'!sP$C!uR$!t%%!x%6DO2S2X!uo:X!uo?C!uoFC!uo'Y!uU&C!uo<C!uo/Y!wp@E!yO=!uI%!tgED!tg'Z!tM&D!tg<D!tg/Z!wV2J!wV&I!wV2!uH%!wY%!wG+A!w_'!s9$Gp+01F!t0%!w_6G!u[AG!u[FG!u['[!uA&G!u[<G!u[/[!wB3!tC'H!tCFH!tC'\!t%&H!tC<H!tC/\!vv0N!vv&M!vv6G!vv-!v^$E!vv'!tO$Kp+0!t}'!vv'!u7'J!u7FK!u7']!tu&K!u7<K!u7/]!zn4!t%4L!t%'^!sg&L!t%<L!t%/^!v8-R!v8&Q!v86K!v8-!uf$I!v8'Pp+0!t#%N!t+%!z0-!tu4N!tu%!tX&N!tr<O!tr-!si2!sA$!s&$2!s\3P!s\=P!s\'!ub&V!ub&U!ub6O!ub-!uJ$M!ub'Tp+01Sp+01R!s{%!ub$!tP-R!tP=S!tP'g01dS!#d6&!s%%fO1S2_O1S2`O1S2aO1S2bg00Q;S2cg00QfS2dQ2b!sV&2bO1S2eO1S2fO2S2gQ1z!#Ly&!#g='2hO1S2i!s>$5O1S2jO2S2kg00R>S2lQ1@Q1?Q2d!tv$zg00SBS2mQ2bQ2ig00SdS2n!sH$iO2S2oQ2fQ2jQ!s:&!sr$pO<S2qg00T>S2rp+01QO1!v,'M!s6&O2Q2r!v#0UO1O2S2sO1S2t!sU+Q2!#ME$2uQ2tQ2u!s\$QO1S2v!sJ'RO2S2wg00TcS2xQ1eQ1sO2S2yQ!#Na%eO2S2z!sU'sO2!s?'tO2!#oY%2{!s/'|!sN'!s\$}g00UKS2~g00UgS30!t,%f1O3pB0000i202HapB0120S31Q2}Q2~!si'!t-+pB1!sF$2f1Q2ng00VKg00W1!t7'O2Q2zeS33O1S34Q2{g00WRS35g00X2S36O1Q1KQ36O1g00Y>S37!#o5&Y\S38!s3'Z:S39g00Z^S3:!s;'[IS3;g00[hS3<Q3<g00\HS3=g00\hS3>Q1?g00]SS3?!xG+3@g00^6S3AQ!s<&jO2S3BO4g00^]S3CO7g00_=Q!t6&Q3=O2S3Dg00__f0f2!u^%`QS3Eg00a1S3FO2Q1IQ!s6%kf0f2O2Q3FO3dg00bW!xx$Vf1O3O4S3Gi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2kf0i247__arith!s<$4i256__sat4!s6$5i26!s6%3!s6$6!s<'75cstr2!s5$7S3Hi28!s8$1!s8$8i29!s5$0!s5$9i2:4cstr!s4$:O4!}r$XLS3Ip,3memg01f]!uE$?g00d>S3Jg00dZ!s9%O2S3KQ2bg01g:!#X^$1Sp,2spp,1p!#^s%2dsO6g00f!|/%?!y?$VO4S3LO4S3MO3g01hG!sC&3MO3O3flQ1jp+01Zp+01Y!|b%3!#nm$`SS3N!sB$O1Q1]p,3ROM!s6,g01WDS3Og01^US3Pp+01V!#5L$[!sL%3Q1]Q3I!s3$g00NGS3Q!u''KO2S3R!s/$3Q19g00MnS3SQ1IQ1;!v1%f0!zI$nLS3TQ1:O1S3UO!{T$VQ!sP++01\f1O1Q!sB%!|I%i2;1x!|N$;!#=F/\!#7P%[!#7P5U!#7P,!#7B$!#7P&!v9,X!uZ%6f0Q!v8%\!v82]!s6$Q3OQ!v-%Y!t&%^!sB%!v--]Q!us-Q!uG2_!uG4!uB1!t?-^!t?2Z!t?%_!sB%!t?-^!t??`!t?>!vY&`!vY&_!vY6Y!vY-!vA$W!vY'!uo%p+01\!tl%6f0!u3,`!u32]!su%bp+01a!u3/a!u3?c!u3@!t,-^!t,%c!t2$!t,/b!t,?d!t,<!v8&d!v8&c!v86]!v8-!ux$[!v8'!u[%p+01`!tj%!yk$!ty'`!se%e!t-$!ty/e!ty?g!ty>!sg'f!sg?h!sg:!u`&h!u`&g!u`6a!u`-!uH$_!u`'f!u@,p!w@$!u`$!t[$h!t[?k!t[:g01GnS3W!#p}$!ta&j!ta6dO2S3X!td+!xf&2S3YO3S3Z!#{kAp+01iO2S3[!#qm$!s6+\!#vD,Q3Z!#v{7!uS$O2S3]!sc,!s6$^O7S3_!sf1g!sf9gO2!sc,gO2O7S3`!s`$B!s`'!uc'!#pC&!w0$O6S3a!sN$h!sN%!sE%!sA$4S3b!sA$i!s>13S3c!s>$j!w@$Q3Z!s>+dQ1k!ur$!u:$!tZ$!sr+eO2S3fO2S3gO2S3!uX$!vB$jO2g00NdS3kQ1fQ2bQ2cQ2d!s2%!#B&%e!#>t%lQ!#Dp3Q2m!v%$e!#DR%1eO2!#D|$Q2oO<Q!#DP$cO!#DP0cO1O2S3m!#DS2g!s>%nO1S3o!#DS+!s7%pO2S3qQ3oQ3qQ2vQ2wQ2yQ2|Q31Q32Q34Q2{Q35Q!#B,-Q!#B$%Q!#A{%Q39!#@a+;Q3<!s%$=Q3>Q1?!#AB%1!vJ$rQ3AQ3@O4Q3CO7Q3DQ3G!#@;$!#@/$!#?~%3lf!#>u$!#?i%!#?_-!#?V$!#?J$!#?A$!#?9&!w&&!#IQ$2fO1S3!#F6%!#I1%Y!#j}$3tO1S3uO2S3v!wB9!w1'Q3sQ3u!wK&!sX%w!wE03m!vX&!v^~3@Q!#E$'!tR%x!v^Dv!v^WS3yO4g00c6S3zQ3JQ3KQ1fg00e!#BQ@S3{Q3LO4!sY&2bQ!s7&S3|O2g01HIS3}Q!#]z$k!#3}EjO2S3~!~[,jO2!#522eO2S40!#50%d!wU%2S4!sB$W!wg&d!|-2d!{n$4!#M[3h!s>%3O1S44!|-,!s7%5O2S46Q44Q46!|-~!v''O2S47g00meS48Q47!xXC1U!ve,!sh'!xjCS49!xm5S4:!vU-42!uh&!un@p-0!u7$!ut1g00jVS4;Q1?f!uF$<Q!#N'+k4S4=!v'7g00oQS4>!vG9!v^FVO2S4?Q3Ag00mBS4!~3$13O2S4A!vd&g0105S4B!ss7f3O6S4!w1$TQ3<!w{C4?Q48Q!t$+S4DO8!wk;i2<4__x1pB012<i2=4__p!s4%=!va&1]!#Se$f0O2f!#XE&V!v]%E!#>;,<!s+$=f0Q21!|W+fyO3!x`A!x]5!xZO!#Uv%XQ17O1S4FO2S4GQ!#Us'4F!#Us+pQ1e!s7$S4H!#U~'4I!s/'J!#UA%!#Ui$4F!#Ui+!#Uc%4K!#Uc/!sk,!#Uc%4LQ34Q4If4Q3!}U$M!zE,!#PJ&fnS4NQ36g00gNS4Og00h:S4P!sD%hcS4Q!sR$fO2S4RQ!s?$Q!s:&!$AD%2S4S!s9'aO2S4TO3S4UO3S4Vg00iLS4WO2!{_'O3S4X!{d/8S4Y!s{$!{j$2O2S4Zf1Q!s;&!s+$!#3$%f3!sK&!zf$[O4S4\f3!sD'O4O4!#3J'!|E9!zdB!{k%2!#3a']g01IYS4^g00nnS4_!tZ$r!sO'YQ2hO1S4`O2S4aO3S4b!#4/'!{|&!tU:!}o:!|z:5O6S4c!u2@g00l<S4d!u=$AQ4bO3Q48g01J@S4e!u,&11Q1r!wG%f!tw&!}wL!t$+!uz$47Q4]O3O3S4g!~8$!t1+8O3S4h!~F+iO8!~H=!~@'>4__x2!s4$>i2?4__x!sB%?!~T1!s%%IQ1?f!$,7%f2O2O3Q1]f!#:$$F!s?+!y8$jO2!$+B&4k!sG&2!sG$!#8K$f3O2O2!|F1!#3B0>!s+$?!#3N'1{!#s\+!#<p'25O2!#3e+cf|O!#3U$4i2@!#[R$!s6%@!#3w4i2A!sH%!s<%A!sN-!#45a!#9i-1?Q!}%,!|g'Zf!#<h'O4S4l!|IC!zr;D!zu;4O6S4m!{sE!#90F]!|g3!s[G!zr+]O3S4n!{Y'!zPD!zH%!z:%S4o!z=-!#lc%f0O2S4pf2!#9q'!s0+!yy$!z<%q!ylB=S4rf0Q2Ap+01m!#{<+i!xR%!y$%!#:CMS4sg01NPS4tQ1@!sk$Q1!$4_'!#D?0fO2S4uQ1Mf0!#5A$v!{l$i2B1n!uo$B!z&O4GQ4JQ4KQ!#9g&Q!#9`3!z?:4[!#7ZD!z7;c!#4aI!#A$%\O2S4wO3S4x!y4$!#5Y5!z_X!t5%]!#8c+!#94&yO3S4z!t:$w!z}Q!sy%nQ4yO3!sf$h!zzW!#6<%S4!wO11]f!$=B%f0!$:]+!z~%4q!s8&!yJ$4qf4!#5uMS4|f0Q2@!#J^%o!z$$20!{?,l!z8%6!{?-@!{E:!#5_B1NQ1:Q4!w-$}g01iPS4~!#LK/50O6S51Q!{s0g011aS5!uW'!#Mr+!#8a'!#Mm+kO2S5!#8o%u!v=&v!$B',O2!|7U!wK,!{}+NQ36Q4O!#B7/2aO2S54!s:1_O2S55Q4TO3S56O3Q4WO2S57!si3!s^3`O2S58!s:'RQ4SO3S59O3S5:O3S5;Q!#B|0O3!}_3!#B|,4O2S5<f2!#Bv16!sE&6O2S5=O4S5>O4!#CJ+!sB$5O2S5?!#C5-S5@!~\Dg00kXS5A!}O\!#@A&!#C=+[O2S5BO3S5CO3S5D!|p$y!}X+!szFyQ4w!}P&!#LA'5E!#3Ob]Q4^Q5C!#DqI!tvG!uf%!wz$F!s4'vO2S5G!u4&!#4F&S5H!#=<e5F!su+I!su+!x%Xg!#=V,yQ5FO3S5J!whN5JQ!uZ+!wh,K!#6?$S5L!#6FPi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__x6!s4$EQ!~?5!#3s&f0!#Ep%!{n$MO2!#>r'Ff2Q1\O2f0O2S5NO2S5O!#Fe%!#F'$ef6!#Fe$!sS$5!|t%P!#:p$5Q!#?h%!s;$R!t=,4!#Ff-5!#8/$Ff6f7O2S5!$QA'Q5Sf8O2!~6%T!#863!#8BBC!s+$D!s+$Ef0!#GB-M!#6B$1p+01l!#8R'!#GZ+1!#GZ-7f_p!#oL&cO:!#8o$i2F!#GB$!#8O$Fi2G!s6%!#8Y$G!#8k;4}Q50O6O@i2H3Ap!xF%HQ3WQ3_Q3jQ3kQ2_!#h4+!s2$!#TC%X!$-E,5U!#hA$5V!#c}9_Q5U!#ct%5U!#hA:!#cz~!#cz'?!tR+!#gWG5V!#gWW3yO4Q!#cr'2_!#c?&Q3|O2Q!#c:-!#oJ03[Q3\Q40Q!#bO$S!#L5S!v<brQ48Q3r!v4C1U!t~$e!#aID!v<5S5W!#aFiQ!#a7+!#NHU!#9//D!#5;G=S5X!#_>+4pf1O2Q!#_,6S5Yf0Q25!xM+fu!#_0~!#JuI!#A3/g01JcS5Z!s1%KL!sK$eO2S5[Q4RO3Q4U!#Ao%!#\|,5\!#A#7!#@j&2Q4\O4!#S3-!#\S`!#=}$B!#=}I!#LkY!#@d%!#[,a3r!#[,&5]!#KN/S5^!#KQV!#Zg6f2O3Q!#Z<,4j!#K9N5_f0Q23!#Z364O2!zh,_fx!#K>g4sQ!#Jr2!#<a'!#5M,|Q1eQ3~!#J[3d!#J[v!#Iy=!{p$Q5[Q58O3Q59O3!{e4O3S5`!{g85<f2!#H{-a!#IG'5?f3Q5>!#eGF!#I0oqO2S5b!u;%!#I&-!#HJj!#f=J!#GTD!#G#a!|}%!#Fq+!#F9+c!}-VC!#F%$!#Ey<!#EE'f6O3Q5QQ!#Dw05MO2Q5SO2Q!#DQbS5d!#DTP0!}{/7f[!#DT4!s+$F!s+$!#D@GI3Ap!#:T$IQ3WQ3`Q3iQ3kQ2`!#D@,`!#D@'2=!#D3%e!#D39`!sI$!$Jz$=!#D3~!#D3H!tR$!#D3He!#D3f`!#D3<!$3o03]Q3^!#D3+OQ!#AhUQ5XQ!#?k$:!t,+fq!#?k~!#?kH!#?$9!s+0[!#XH-!s20!#6c,!#?Lq!#65%6O2S5f!#?W~!#7Z65f!#7O'!#?m5!#?#XQ!#>-$7!$a;+!#31+3O2!y',[ft!#>-~!#>-%!$zK/Q3[!#>-3g!#>-p!#=?3!#=&,!#=P/=f6!yk-5!z79!#=S~!#=S5Y!%HX$2S5g!#=X|g!{L3!#;we5df0!z//!#:RA1o!zG/7fW!#:RdJ3Ap!s[%JQ3WQ3aQ3hp+01`!s4$bQ3gQ3kQ2bQ2fQ2cQ2gQ2kQ2q!#9w<3H!t?5!$=h+fQ!$=`'j!$;J$5h!#;D9!$_@$p!$=P%!$=E~!$=E:BQ3AQ!$=:D5h!#;4V!#;1%|!#;4&f!#;4&O2!~s$!$ja&gO1!s3$!$JA,lQ1EQ4uO!$J-&!$Ms%2O3S5i!%'F-!%Fq70O2S5j!%<p%!s3$kO7i2K1!$`V$KS5l!tO&2IQ5lg01NnS5m!t`9!t]%!tA=5jQ5kO7!t$%p+01GQ2IfLO6!se,k!se>2J!tv%Q2IO2S5nO7Q!tX/h!tX&I!s90f0O3!t?,aQ2IfMO6!sL0g!$nV%S5o!#?>+m!tWA5n!#{02gO2!wH&!$P$$O2S5pf1!ze&fO!$@C0f!#4P$q!$@C2j!s>%rO1S5s!sX+Q5r!s>%tQ5sQ5tQ!$>%6!t8-5q!sN&!s+%!#@tCK!uc,ff!#@u[!tHH!#@uC!#]=3!$+_[m!#7pAnQ3A!#}58i!$'@N!$'=-f!#f\$Ff0f!wv$u!#{:,!$2S'!#jJ%2!$224!$'>1f0Q2HQ2J!wd-iO4!wd-!#?TZ!y@T4oQ!$+r,o!#|Y+k!so%5!tc-!yII!#@y'f!$+j;hO2S5v!$+j+5w!vL&!#@o,!z2_Q4{Q!$#1/21!$#1$2!uV,n!tW%!$#1l5pO2S5xQ!$#+$!#31+yO6!v22!#D,'!#47,!#~}+2J!yU$5v!ys%5w!sM,!#D43!vCH!#D11!#[0'5:!#Zg$!#[A28Q!#~['!#}j=5af1Q!#|mE!#D1:5E!}{D!#Cf-!#Bo-L!#BmZ!v%352Q5N!w'$u!}k&!#WW%!#va$z!$-I+Vf5O2!#Wx+3!~M/4O2O2S5{Q5P!#uk+Pf7O2!$=t$!#X7Rf0!#9A%m!|<%n!#DP+!#38/9p!$-+&eO!zO%4i2L!#u7$!zY%Li2M7!s6$1!#@I$M!{&<5xQ5y!#DZ$N4Ein'!s>$Ni2O2Zi!s2$O!#<C+!#=p$J!z@&p+01`O6!$`M%!#@J$kQ1EQ40O1Q41O3S5|!$`J'fO4ei2P3Ap!tO%PQ3WQ3cQ3f!#EX&e!$[^+2eO!$[V-ZO1S5}O2S5~!$[NA2eQ5}!#vX&}O2S60!$[N~!$[NC!tR%1!#E:C~!$_-^e!#HD'5}!#HD$62!vF:!v=$60!#HD~!#HD@61!#HDH62!#HDfe!#HD1!%oN$!$eE+!s8,^Q1CQ5i!%M4-!#H,2!%-Y%f0O2O1S63!xZ$J!#s7$OJS64!$xV$235S65!$JI$35!t,$O3Q1VO4i2Q1ipB012QO7i2R1l!s3$R!#^:-!tN=3p!t?+Q!t:%Q!t5$!$^[+!t=2!t8%!#^w+CQ!$\%U!#E%+E!tj,fe!#^x~!#^xH!#:s1!#:b%5Q4V!#:b3!#_I=5<!#X2/2!sC0!#wn&5Q5?!#X[0!$9Y,!sK,4[!$U^d!$J]$!$Ud&4`O1O2S66!|<&S6!$D`i66O3S68Q4^!$7W0ZO2!s1'5O2O3S69!#a3a!$N_87O6S6:!#[UI69!#aC<!$U=$!#ZE_=!ym6!#>9$4O2S6;Q!%=-&f2f5O2Q1Ff3!sA%<!$UW$!%\0%f2Q5zO!$FR-5{!#z,6!#oWH=f0Q2D!%;h$22O1Q1S!%;f42!%=j$1!}P-OfSfhO9!}T-!#cGw!#4U,!#F@+45!#cM2!%\o,!#cNh1!~T7!$EE%bO2S6=Q5;!~_'!sM26=!#F_G!~w+!~k9!$EG&8O2O4f8!~r85?f3!sc'!sS$7O2!sQ1!#Ge|!#ds'!~6/2Q1vO1S6>O2S6!s<+w!~A%@!#e%1!~KE!#45a!#4#$6@!#eH3L!~'dEi2S4__x!#]%$Si2T4__x8!s4$TQ!yf;!#J-'1Ff0Q5P!$AY$O2Q1W!~\,3f9!~\%7f8O2S6A!$AN$5S!#JL-7!#JL-5!#JL-6!sw$6A!#JI'6Af9O2!$AW$!#{`=!#{fI!s+$S!s+$Tf0!%H$%n!#3>,p!#hI8!%H>0n!#3V$S6B!#3Y,7fKf!su$!#hY%=!#3c,!#hYK!t/&!#JU%_O6Q1iQ!#J=/3ei2U3Ap!#4R$UQ3WQ3dQ3eg023Tp!%'t,!#Si$g01Z!s5$kp+01jQ3XQ3Y!sE$f}!#FRT!#X]0!v?,fh!so%!#X]]c!#X]+40!#XJ'!#XG4!t|H!#XGJ1n!w/%!#Zw2e!#XGm3YO2S6C!#XG%!%3|'6D!#XG-c!$XJ$]KS6E!%8B%gO1!v$-!~4%B!zB$]Q1UQ40f0O2Q1zf0!vR+p!#9$$O2S6FO2O2g01\4p!%7o$!v]&eO!#ef0e!sU%G!#ef2i!s>%HO1S6I!sX+Q6H!s>%JQ6IQ6J!y?;p-0!s%5Q!#::=55!$XN,T!$5\+!#Ys4!$>_5O3S6K!#F<=!#:2&4!s<'[f4!#9\+S6LO4!s7/!sN,!sd25a!$##0O!$dHZ!#:9Fa!#:3+6>!w;%MO3S6NQ!$X\MyQ3!#;%&6N!#xv+!sw'OO3!#:kK!u&F6MQ6OO!$W_0!s}a?Q48Q6M!#;H3!#>38!#Gl96O6!sX;6:!srR8!sr=!sX:9!sXT:!sXT;!sX>!z@Wa!yzZ4aQ4w!yj/!t~:<O6O7!s$0!#@_\=i2V4__p!#8t$Vi2W4__p!sZ%Wi2X4__p!#U:$Xi2Y4__p!$[_$Yi2Z4__p!$[_$Zi2[4__p!#AG$[!#4nD!$sp%Ff1f2O2S6P!#74/6P!#cb$!#@T$6<!$[Q$6QQ6;Q52f7Q52f8Q52f9Q52f:Q52f!s?$<Q5!%bX%f4f3!sw%3!$[s%!%h9%f=!s-%!s$'!#A>Q=!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[f0!uV&!#@l+9!t[%9!#LD1!#M~00O!%dn'O!%dp&!&'c&!sh,2>!sE-!$'N'!sE,9!sE/d!sE44!sE/_!sE40!sE,p,1S!u/-x!s_-3R!s?,!%W''2FR!u1'!#h/8f9f8p!#g|+>!#>b,!#_`H3i2\2Hx!y{$\!s+$;Q!#>/'fO1Q3X!%F;,3eQ6CQ6DO6!#C0T!#<Z/X!$SFB!#;58<!#;^0!#Nx$!$x^E!#YuhAQ66O3Q4^Q4z!#8O2!sfAAQ48!s[,!#3`V!~I1UQ1V!}D%!#LS&1!$vv$qO3Q1Uf2Q6<!$RmGC!#K956BfKfO!#EF/!#G`W9!#DF&ug01_iS6RQ18f0O2S6S!{P$Q6SQ1FQ!%#;$1!}\+!%Si-m!%Si9!v3$B!t2-0Q!s{-!#EB$f2f1fC!#E>/6G!#DT%!#DZ?!w20!#CN9!zi35<!zW5!s?$6L!s?1!#C#}A!#B-%3tO2S6TO3S6U!z7$]!#;~H]!#Bz,UQ6?!#BjqT!sy$!#BjsT!sr4!v`WA!vG0S6V!vJH!#ot&!#>nZQ!#=W70!#=W$W!%E>$zf1Q1FQ6W!#=W'!#=L$!#='$3!~V$1zf4!#{,%\!#<sR!#z\4!}_%9O!$&[,!#9[-7!~wSO!#az&!#9W'!#9:$O!~A$^O6Q5m!#rA1e!#rA-!%|M&63!#4Z%fO!%|9&!sw$Rp+01]!#WO0^!$8h%!%}-6fO!%}--e!ss+!$=67!&#l&53Q1~O3S6X!s:,3~!&1g-S6Y!sA-[!&,L-S6Z!sA'=f0!&%q43p!t[&gO!%~c:!%[j$6[!s;$RQ3pO2S6!x[&!xa'012K!#v,A]Q!u7%!tz%!te-!$<i,!tm4!w?+!tm1!t[+63O2!tX4RQ3W!vF-!&:2/3[!vW1]!sA-]!vW1^Q1]Q5o!vM9!xw,S6_!vP3!$=/$6`Q6\O2S6aO2S6bO2S6cO2S6dO2fXQ3WQ6]Q6dfT!s1$^Q6cfPQ3WQ5oQ6bfL!s<$_Q6af0!s1$`Q6\!z+%!#j+5!#9E@!$;TT6V!#5&'6V!#3cH!#3Q&U!$:U$Q1U!#J,$!~a5f0Q6BQ1RfJ!#xa/6i2]!$,h$!t+%]!~?-!#}J3!s$'!#aZ5!$,B1i2^5Esum!$,|$^Q3ee!sg/O4!%l/%!#aa&!%fJ36ei2_3HGR!u^$_i2`3_H!z#%`f1f0O2n20110!s#$12!s/&i2a1H!sK$ai2b3_H!%U'$b!sX=!sS'c3_H!s3%c!sSEd2_!t4%d!sR?2!sR$e2M!vl%ei2f3Ho!$#1$fi2g3Hao!s3$g!sl+0!t@;h4Eout!s4$h!sTEi3Ei!%BB$i!sSEj2Lh!s2$j!uoEk2Lp!s2$k!sREl2Lw!s2$l!vCEm3HIN!sS$mi2n4HOUT!s4$n!u5Eo5Hstrm!s5$o!tdEp3HPB!s3$p!sSEq3HH!#nm$q!sSEr3HPV!s3$r!sSEs2HW!s2$s!sREt2HS!s2$t!sREu3Hs!wh%u!w<Ev2H!#Wh$vi2w2HM!s2$w!w9Ex2Z!zw%x!sRC!s+$O!sxEy2Zs!s2$y!sREz2C!zn%z!sRE{2C!v+%{!vYE|2C!zn%|!vXE}3Ho!#3a$}i2~3Ho!sl%~i304Hao'pB013!s:%^i314Eor!s:%!s[%Ni323Hz!s9%2i332HR!s2$3i341v!s1$!#[x$Bi351!w3$35i363st!s[%6i372s!~o$37i382hd!s2$8i392p!sh%9i3:1!uI$3:i3;1!|2$3;i3<2m!tV$3<o").
Qed.

Lemma BR_st_strm : forall m X (o : Z) (n : nat) v,
  BRm m X -> 0 <= o -> o + Z.of_nat n <= 112 ->
  BRm (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) X.
Proof.
  intros m X o n v HB Ho0 Ho1.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 6%nat A; lia | apartF 5%nat 6%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_prev : forall m X i v,
  BRm m X -> 0 <= i < ws -> BRm (wbytes m (zw (PV + 2 * i)) (Z_to_le_bytes 2 v)) X.
Proof.
  intros m X i v HB Hi.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 3%nat A; lia | apartF 3%nat 5%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_head : forall m X i v,
  BRm m X -> 0 <= i < hs -> BRm (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) X.
Proof.
  intros m X i v HB Hi.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 4%nat A; lia | apartF 4%nat 5%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_frame : forall m X (b : Z) bs,
  BRm m X -> sp - K <= b -> b + Z.of_nat (length bs) <= sp ->
  BRm (wbytes m (zw b) bs) X.
Proof.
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
  pose proof BRH_d as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6u_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply HFS_d; cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_ins_h : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof. scalar_head (dsl_upd_ins_h s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_block_start : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 v)) (set_block_start s v).
Proof. scalar_head (dsl_upd_block_start s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_match_length : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 160)) (Z_to_le_bytes 4 v)) (set_match_length s v).
Proof. scalar_head (dsl_upd_match_length s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_strstart : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof. scalar_head (dsl_upd_strstart s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_lookahead : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof. scalar_head (dsl_upd_lookahead s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_insert : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5932)) (Z_to_le_bytes 4 v)) (set_insert s v).
Proof. scalar_head (dsl_upd_insert s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_prev_length : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 184)) (Z_to_le_bytes 4 v)) (set_prev_length s v).
Proof. scalar_head (dsl_upd_prev_length s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_prev_match : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 164)) (Z_to_le_bytes 4 v)) (set_prev_match s v).
Proof. scalar_head (dsl_upd_prev_match s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_match_available : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 168)) (Z_to_le_bytes 4 v)) (set_match_available s v).
Proof. scalar_head (dsl_upd_match_available s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
(* 1.4 (      ): CLEAR_HASH zeroes slid (int, 5960; `sw zero,28(s3)`).
                     (the slid landing, p17): slid is the layout's cell 59 now, so the store updates the model
   state (DSLayout.dsl_upd_slid's new statement): STATEMENT CHANGE, `set_slid s v` (and DI_st_slid's `set_slid X v`) *)
Lemma BR_st_slid : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5960)) (Z_to_le_bytes 4 v)) (set_slid s v).
Proof. scalar_head (dsl_upd_slid s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_sym_next' : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5900)) (Z_to_le_bytes 4 v)) (set_sym_next s v).
Proof. intros m s v HB. apply (BR_st_sym_next s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc Fd mem S p PBL BRH_d HFS_d). exact HB. Qed.
Lemma BR_st_pending' : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (set_pending s v).
Proof. intros m s v HB. apply (BR_st_pending s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc Fd mem S p PBL BRH_d). exact HB. Qed.

Lemma dsR_upd_pending_out : forall m0 S0 p0 s v,
  ds6u_scalars m0 S0 p0 s -> 0 <= S0 -> S0 + ds6_SIZE <= 2 ^ 64 ->
  ds6u_scalars (wbytes m0 (zw (S0 + 32)) (Z_to_le_bytes 8 (p_pending_buf p0 + v))) S0 p0 (set_pending_out s v).
Proof.
  intros m0 S0 p0 s v H HS0 HS1. unfold ds6u_scalars in *.
  pose proof (fields_write_field s6u_segs m0 S0 _ _ ds6_SIZE 4 32 8%nat (p_pending_buf p0 + v) H eq_refl
                ltac:(vm_compute; reflexivity) ds6u_layout_within HS0 HS1) as H'.
  replace (ds6u_vals (set_pending_out s v) p0 S0) with (list_upd (ds6u_vals s p0 S0) 4 (p_pending_buf p0 + v)) by (destruct s; reflexivity).
  exact H'.
Qed.

Lemma BR_st_pending_out : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 32)) (Z_to_le_bytes 8 (PB + v))) (set_pending_out s v).
Proof. scalar_head dsR_upd_pending_out. Qed.

(* [comment removed for export] *)
Lemma BR_st_fc' : forall m s t i v,
  BRm m s -> 0 <= i < tsize t ->
  BRm (wbytes m (zw (S + toff t + 4 * i)) (Z_to_le_bytes 2 v)) (set_tree_fc s t (arr_set (tree_fc s t) i (wrap16 v))).
Proof. intros m s t i v HB Hi. apply (BR_st_fc s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc Fd mem S p PBL BRH_d HFS_d); assumption. Qed.

Lemma BR_st_pb' : forall m s (a i c : Z),
  BRm m s -> a = PB + i -> 0 <= i < PBL ->
  BRm (wbytes m (zw a) (Z_to_le_bytes 1 c)) (set_pending_buf s (arr_set (ds_pending_buf s) i (wrap8 c))).
Proof. intros m s a i c HB Ha Hi. apply (BR_st_pb s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc Fd mem S p PBL BRH_d); assumption. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac di_scalar BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply RZ_st_S; [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3 ] ].

(* [comment removed for export] *)
Lemma DI_st_ins_h : forall m1 m X v a, DI m1 m X -> a = S + 128 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_ins_h X v).
Proof. di_scalar BR_st_ins_h. Qed.
Lemma DI_st_block_start : forall m1 m X v a, DI m1 m X -> a = S + 152 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_block_start X v).
Proof. di_scalar BR_st_block_start. Qed.
Lemma DI_st_match_length : forall m1 m X v a, DI m1 m X -> a = S + 160 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_match_length X v).
Proof. di_scalar BR_st_match_length. Qed.
Lemma DI_st_strstart : forall m1 m X v a, DI m1 m X -> a = S + 172 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_strstart X v).
Proof. di_scalar BR_st_strstart. Qed.
Lemma DI_st_lookahead : forall m1 m X v a, DI m1 m X -> a = S + 180 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_lookahead X v).
Proof. di_scalar BR_st_lookahead. Qed.
Lemma DI_st_insert : forall m1 m X v a, DI m1 m X -> a = S + 5932 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_insert X v).
Proof. di_scalar BR_st_insert. Qed.
Lemma DI_st_slid : forall m1 m X v a, DI m1 m X -> a = S + 5960 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_slid X v).
Proof. di_scalar BR_st_slid. Qed.
Lemma DI_st_prev_length : forall m1 m X v a, DI m1 m X -> a = S + 184 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_prev_length X v).
Proof. di_scalar BR_st_prev_length. Qed.
Lemma DI_st_prev_match : forall m1 m X v a, DI m1 m X -> a = S + 164 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_prev_match X v).
Proof. di_scalar BR_st_prev_match. Qed.
Lemma DI_st_match_available : forall m1 m X v a, DI m1 m X -> a = S + 168 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_match_available X v).
Proof. di_scalar BR_st_match_available. Qed.
Lemma DI_st_sym_next : forall m1 m X v a, DI m1 m X -> a = S + 5900 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_sym_next X v).
Proof. di_scalar BR_st_sym_next'. Qed.
Lemma DI_st_pending : forall m1 m X v a, DI m1 m X -> a = S + 40 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof. di_scalar BR_st_pending'. Qed.
Lemma DI_st_pending_out' : forall m1 m X v a, DI m1 m X -> a = S + 32 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (PB + v))) (set_pending_out X v).
Proof. di_scalar BR_st_pending_out. Qed.
Lemma DI_st_pending_out : forall m1 m X v a pv, DI m1 m X -> a = S + 32 -> pv = PB + v ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 pv)) (set_pending_out X v).
Proof. intros m1 m X v a pv HDI Ha ->. apply DI_st_pending_out'; assumption. Qed.

Lemma DI_st_pb : forall m1 m X a i c c', DI m1 m X -> a = PB + i -> 0 <= i < PBL -> c' mod 2 ^ 8 = c mod 2 ^ 8 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 1 c)) (set_pending_buf X (arr_set (ds_pending_buf X) i (wrap8 c'))).
Proof.
  intros m1 m X a i c c' (HB & HR & HS3) Ha Hi Ec.
  rewrite (Z_to_le_bytes_mod_eq 1 c c') by (change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8); symmetry; exact Ec).
  split; [apply BR_st_pb'; assumption|].
  split; [dsred; subst a; eapply RZ_st_PB; [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3].
Qed.

Lemma DI_st_fc : forall m1 m X a t i v v', DI m1 m X -> a = S + toff t + 4 * i -> 0 <= i < tsize t -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v'))).
Proof.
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
Proof.
  intros m1 m X a i v v' (HB & HR & HS3) -> Hi Ev.
  split; [apply BR_st_prev; assumption|].
  split; [dsred; apply RZ_st_prev; assumption | dsred; exact HS3].
Qed.

Lemma DI_st_head : forall m1 m X a i v v', DI m1 m X -> a = HD + 2 * i -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_head X (arr_set (ds_head X) i v')).
Proof.
  intros m1 m X a i v v' (HB & HR & HS3) -> Hi Ev.
  split; [apply BR_st_head; assumption|].
  split; [dsred; apply RZ_st_head; assumption | dsred; exact HS3].
Qed.

Lemma DI_st_frame : forall m1 m X (a : Z) bs, DI m1 m X -> sp - K <= a -> a + Z.of_nat (length bs) <= sp - FR ->
  DI m1 (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  split; [apply BR_st_frame; [exact HB | lia | lia]|].
  split; [apply RZ_st_frame; assumption | exact HS3].
Qed.

Lemma BR_set_strm' : forall m X c, BRm m X -> BRm m (set_strm X c).
Proof. intros m X c H. exact H. Qed.

(* [comment removed for export] *)
Lemma DI_st_strm : forall m1 m X st' (o : Z) (n : nat) v,
  DI m1 m X ->
  zsl_scalars s6u_segs (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) strm zp S st' ->
  cs_input st' = cs_input (ds_strm X) -> cs_out_rev st' = cs_out_rev (ds_strm X) ->
  Z.of_nat (length (cs_out_rev st')) + cs_avail_out st' = OLEN0 + AV0 -> 0 <= cs_avail_out st' ->
  0 <= o -> o + Z.of_nat n <= 112 ->
  DI m1 (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) (set_strm X st').
Proof.
  intros m1 m X st' o n v (HB & HR & HS3) Hz Ein Eor Esum Hao Ho0 Ho1.
  split; [apply BR_set_strm'; apply BR_st_strm; [exact HB | lia | lia]|].
  split; [dsred; eapply RZ_st_strm; eassumption | dsred; exact HS3].
Qed.


(* [comment removed for export] *)
Lemma DI_eqst : forall m1 m s1 s2, DI m1 m s1 -> s1 = s2 -> DI m1 m s2.
Proof. intros m1 m s1 s2 H <-. exact H. Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Glue.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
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
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (Fd S p zp ds sp K) mem S p PBL).   (* [comment removed for export] *)
Local Abbreviation Fd := (Fd S p zp ds sp K).
Local Abbreviation GD := (GD S p zp ds sp K FR).
Local Abbreviation GDo := (GDo S p zp ds sp K FR).
Local Abbreviation RZ := (RZ ROM mem S p zp ds sp K FR).
Local Abbreviation RZmisc := (RZmisc ROM mem S p zp ds sp K FR).
Local Abbreviation CST := (CST ds).

Let HL : ZRH6u K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Let HKF : 0 <= FR <= K := dsh_K _ _ _ _ _ _ _ _ _ _ _ HH.

Let GDI : forall x, in_franges GD x -> IMG6U_LO <= x < IMG6U_HI -> False := GD_img _ _ _ _ _ _ _ _ _ _ _ HH.
Let GDoI : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> IMG6U_LO <= x < IMG6U_HI -> False
  := GDo_img _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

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
Proof.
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
  { unfold zsl_outA6u in *. eapply cells_agree_out; [exact Hag | intros x Hx; apply DO; lia | cbn; lia | lia | lia | exact Zo]. }
  split; [| exact HC].
  unfold RZmisc. split; [split; [exact (trees_rod_clear_agree R6u Fc m m' (proj1 HRC) Hag HM) | exact (got_agree6u Fc m m' (proj2 HRC) Hag HM)]|].
  split; [exact (rom_agree6u ROM Fc m m' HRL HRD Hag ltac:(intros x Hx; exact (GDoI st x (HG x Hx) ltac:(lia))))|].
  split; [eapply agree_out_trans; [exact HAG | eapply agree_out_weaken; [exact Hag | exact HG]]|].
  split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
  intros x Hx. apply HGR'. apply HGR. exact Hx.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition Fbits : franges := [(S, ds6_SIZE); (PB, PBL)].

(* [comment removed for export] *)
Lemma UBT_d : UBT S p.
Proof.
  pose proof (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH) as L.
  constructor; [exact (zrh_S8 _ _ _ _ _ _ _ L) | exact (zrh_S1 _ _ _ _ _ _ _ L) | exact (zrh_PB1 _ _ _ _ _ _ _ L)
              | exact (zrh_W _ _ _ _ _ _ _ L) | exact (zrh_strm1 _ _ _ _ _ _ _ L) | exact (zrh_strm8 _ _ _ _ _ _ _ L)].
Qed.

Lemma call_bits : forall regs m1 m X (ra' : word),
  DI m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_flush_bits X) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra' ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_flush_bits) : word) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ DI m1 m' (tr_flush_bits X)
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r)
    /\ agree_out Fbits m m'.
Proof.
  intros regs m1 m X ra' HDI Hret HBI Hroom P10 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  assert (HLc : BRH Fbits S p PBL).
  { pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (Ap1 & Ap2 & Ap3 & _). unfold BRH, Fbits.
    split; [exact Ap1|]. split; [exact Ap2|]. split; [exact Ap3|]. unfold ds6_SIZE, dsl_SIZE.
    split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|].
    apply sub_franges_later; apply sub_franges_here; lia. }
  destruct (TFBITS Fbits m m S p PBL X ra' regs HLc Hret (BR_self s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc _ Fbits _ _ _ _ _ _ HB) HBI Hroom UBT_d P10 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6U_TR_FLUSH_BITS in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc Fd Fbits mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Fbits. intros x [Hx|[Hx|[]]]; cbn in Hx; apply in_Fd; unfold ds6_SIZE, dsl_SIZE in Hx; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|]. split; [| split; [exact Hfr | exact Hag]].
  pose proof (tr_flush_bits_nobits X) as En. unfold ds_nobits, ds_sizes in En.
  injection En as Ew Ep Eh Est Esz1 Esz2 Esz3 _ _.
  split; [exact HB2|]. split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
  rewrite Ew, Ep, Eh, Est.
  eapply (RZ_agree m1 m m' _ _ _ _ Fbits HR Hag); try exact HGR'.
  - unfold Fbits. intros x [Hx|[Hx|[]]]; cbn in Hx; apply in_GDo; unfold ds6_SIZE, dsl_SIZE in Hx; lia.
  - unfold Fbits. intros x [Hx|[Hx|[]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx].
  - apartF 1%nat 2%nat Ap12. apartF 2%nat 5%nat Ap25. unfold Fbits, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 3%nat Ap13. apartF 3%nat 5%nat Ap35. unfold Fbits, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 4%nat Ap14. apartF 4%nat 5%nat Ap45. unfold Fbits, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 6%nat Ap16. apartF 5%nat 6%nat Ap56. unfold Fbits, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 8%nat Ap18. apartF 5%nat 8%nat Ap58. unfold Fbits, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 7%nat Ap17. apartF 5%nat 7%nat Ap57. unfold Fbits, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fbytes_nth_mod : forall f k a j, (j < k)%nat -> bnth (fbytes f a k) j = (f (a + Z.of_nat j)) mod 2 ^ 8.
Proof.
  induction k as [|k IH]; intros a j Hj; [lia|].
  destruct j as [|j].
  - cbn [fbytes bnth nth]. unfold bnth. cbn [nth]. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    change (2 ^ Z.of_N 8) with (2 ^ 8). rewrite Z.add_0_r. reflexivity.
  - cbn [fbytes]. unfold bnth. cbn [nth]. fold (bnth (fbytes f (a + 1) k) j).
    rewrite IH by lia. f_equal. f_equal. lia.
Qed.

Lemma cs_output_emit : forall st l, cs_output (cs_emit st l) = cs_output st ++ l.
Proof.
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
  /\ cells s6u_segs M' W 1 1 (arr_len (ds_window X)) (arr_get (ds_window X))
  /\ cells s6u_segs M' PV 2 2 (arr_len (ds_prev X)) (arr_get (ds_prev X))
  /\ cells s6u_segs M' HD 2 2 (arr_len (ds_head X)) (arr_get (ds_head X))
  /\ zsl_scalars s6u_segs M' strm zp S st /\ zsl_input s6u_segs M' zp st /\ zsl_outA6u M' zp st
  /\ (forall st', Z.of_nat (length (cs_out_rev st')) = Z.of_nat (length (cs_out_rev st)) + Z.of_nat (length bs) -> RZmisc m1 M' st')
  /\ RZmisc M' M' st.
Proof.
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
  split; [unfold zsl_outA6u in *; apply cells_write_other; try lia; exact Zo|].
  split.
  { intros st' Eol'.
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); [ | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply HGR; apply M7; lia].
    eapply RZmisc_mono; [exact HM | lia]. }
  unfold RZmisc.
  split; [split; [apply (trees_rod_clear_wr R6u _ _ (proj1 HRC)) | apply (rom_clear_wr _ _ _ _ (proj2 HRC))];
         (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply HGR; apply M7; lia | lia | lia])|].
  split.
  { refine (rom_agree6u ROM [(OUTB + olen, Z.of_nat (length bs))] m _ HRL HRD _ _).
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
Proof.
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
Proof.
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
  pose proof (memcpy_dst_cells6u m (OUTB + olen) (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n)) as Cnew0. fold M0 in Cnew0.
  (* [comment removed for export] *)
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit s6u_segs M0 strm zp S (ds_strm X) l Zs0 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB0 | lia | cbn; lia]).
  assert (HM1 : RZmisc m1 M1 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (zsl_upd_avail_out s6u_segs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : RZmisc m1 M2 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out s6u_segs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : RZmisc m1 M3 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (BR_st_pending_out _ _ _ _ _ _ _ _ _ _ _ HH M3 X (ds_pending_out X + len) HB3) as HB4.
  replace (PB + (ds_pending_out X + len)) with (PB + ds_pending_out X + len) in HB4 by lia. change (wbytes M3 _ _) with M4 in HB4.
  assert (Zs4 : zsl_scalars s6u_segs M4 strm zp S (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)))).
  { apartF 1%nat 6%nat A. apply zsl_scalars_frame; rewrite ?length_Z_to_le_bytes; unfold zsl_SIZE; first [exact Zs3 | lia | cbn; lia]. }
  assert (HM4 : RZmisc m1 M4 st').
  { pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB3) as (_ & _ & _ & _ & _ & MS3 & _ & _).
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM3 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply MS3; unfold ds6_SIZE, dsl_SIZE; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (BR_st_pending' _ _ _ _ _ _ _ _ _ _ _ HH M4 _ (ds_pending X - len) HB4) as HB5. change (wbytes M4 _ _) with M5 in HB5.
  assert (Zs5 : zsl_scalars s6u_segs M5 strm zp S (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)))).
  { apartF 1%nat 6%nat A. apply zsl_scalars_frame; rewrite ?length_Z_to_le_bytes; unfold zsl_SIZE; first [exact Zs4 | lia | cbn; lia]. }
  assert (HM5 : RZmisc m1 M5 st').
  { pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB4) as (_ & _ & _ & _ & _ & MS4 & _ & _).
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM4 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply MS4; unfold ds6_SIZE, dsl_SIZE; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells s6u_segs M0 P (Z.of_nat w) w nn f -> cells s6u_segs M5 P (Z.of_nat w) w nn f).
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
  assert (Zo5 : cells s6u_segs M5 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells s6u_segs M0 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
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
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cell_mod s6u_segs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 1%nat 7%nat Ap17. apartF 6%nat 7%nat Ap67.
    do 5 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  (* [comment removed for export] *)
  assert (HD5 : DI m1 M5 (set_pending (set_strm (set_pending_out X (ds_pending_out X + len))
                                         (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len))))
                               (ds_pending X - len))).
  { split; [exact HB5|]. split; [| dsred; exact HS3]. dsred. unfold RZ.
    rewrite Lw, Lp, Lh. split; [exact Cw5|]. split; [exact Cp5|]. split; [exact Ch5|]. split; [exact Zs5|].
    split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi5|].
    split; [unfold zsl_outA6u; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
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
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
           (mkst R ra' (wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n)) s6u_rom)
    /\ getr R 10 = zw (OUTB + olen)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X n ra' HDI Hret len olen Hpo0 Hpo1 Hla P1 P10 P11 P12.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs. mappedF 7%nat M7. apartF 5%nat 7%nat Ap57.
  destruct (MEMCPY m regs (OUTB + olen) (PB + ds_pending_out X) n (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n) ra'
              ltac:(apply (cells_rdn s6u_segs m PB PBL); [exact Hpb | lia | fold len; lia | lia | lia])
              ltac:(lia) ltac:(fold len; lia) ltac:(lia) ltac:(fold len; lia) ltac:(fold len; lia)
              ltac:(intros x Hx; apply HGR; apply M7; fold len in Hx; lia) Hret P1 P10 P11 P12)
    as (R & Hms & R10 & Hfr). symex_pc_lit_in Hms.
  exists R. split; [exact Hms|]. split; [exact R10 | exact Hfr].
Qed.

(* [comment removed for export] *)
Lemma DI_init : DI mem mem ds.
Proof.
  pose proof (dsh_zr _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsc & Har & Hlens & HwA & HpA & HhA & HbA & Hzs & Hzi & Hzo).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  mappedF 0%nat M0. mappedF 1%nat M1. mappedF 5%nat M5.
  split.
  { apply (BR_init s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc _ mem S p PBL ds Hsc Har Hlens HbA (wf_blen _ HWF)); [exact M1 | exact M5]. }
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
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKit6u ()) [] "#'t0p%1p%2p%3p%4p%5p%6p%7p'2g012XS10g013;S11g0069S12Q!s%1g006^S13O1O1S14O1S15O1!s4%6O1S17O1S18g013YQ10Q11Q!sG%S19O1S1:pB1000g016cg0000S1;g00X^S1<Q19O1g024oS1=p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf3f3f2O<g004GS1>g019WS1?g01:YS1@g005[S1A!u?27CS1BQ!uY4Q!s;,B!s+'!uf&CO1S1D!uf%!s$'S1EO1S1F!s<3GQ!t?1!sn$BQ!sO5H!sO7!s+%E!sR1O1S1Ig026=!v0>O6S1J!vV1g00:HS1Kg00A:S1L!sW$O1!tF$!x1$MO2S1Nf4f3O;Q1>g027KS1O!wJP4f4g028YS1Pf3!x6$:4S1Q!s2&;MS1R!s2%0GDS1Sf3O1O?!t;$0aQS1TQ!xw$:eS1Uf3O1Q1U!tu&O3Q1>Q!sG'>NS1V!sG%V!sG-TQ1;Q1L!s?%!uW'O3O2O2O2g004bS1Wg00NGS1X!u0&2FRO2S1Yf3O2Q!sD$8FS1Zf4g00DhS1[g00EHS1\Q19f3O2O1O2!sa$O2Q!z_Qg01EfS1]f7g01FiS1^f5O1f4O3S1_Q1_f6O<!|#%!s+%f0Q1?Q1@Q1GQ1HQ1IQ!xA3Q1Nf6f5!wu$Q!wpR7f7Q1Pf6O1Q1Q!s,%R!s,%Sf6!w\&!vp'U!s?%!wR6Q1V!sB%!wM76!wM7!tyV8f8Q1Pf7!ty%!s,$R!s,%Sf7!ty47!ty>7!ty;7!ty5Q1WQ1Yf7!s0&Zf8Q1[Q!xv%7!xv_Q1]f;Q1^f9O1f8O3S1`Q1`f:!xl5!vEQ:f:Q1Pf9!vE%!s,$R!s,%Sf9!vE4:!vE>:!vE;:!vE<:!vE+;!vE,:!vE0f3!uHS>f>Q1Pf=!uH%!s,$R!s,%Sf=!#3@'1=9S1aQ1@f?g009?S1bp,1pO!#51$!#3t$P\S1cg00P=S1d!s8$KAS1e!uM$Pf>O1O2g01>=S1f!s:/O7!v6$!t'+<@S1g!t'-2!#8c'hQ1c!s%$d!s6%iQ!t+&Q!sp%Q!t#&Q!t#9=GS1j!t#'hQ!se,R!se1R!se-g01?PS1k!sj'BZS1l!sj%!vp&1SQ1S!sX$6!sV%@\S1m!sV$!sH$!sD'4!sD%AfS1n!sA23!#8X$<fS1o!x&P?f?!sj'<g02>8S!sS$ds!v{&!v%&!uI&!sQ'5!#3'$!#31&!|fT@Q1^f>O1f=O3S1qQ1qf?O<f0!w1&AQ!y23!wz'!w6'Pf@!w6/!s5&!wu/BQ!xq,!wp/QfA!xW1A!s`6!xR:!s`0R!s`0k!s`&!xH7A!xH&Q!xC%B!x$+A!xC&Q1n!s<2!~G%!x9QBfB!se'<Q!x4-A!x4%!s,$!u'$!sL'!x42!uv'C!vX<B!vX1B!vX3C!vX<!s`0R!s`0k!s`&!vX7B!vX1C!vB+B!vX-!s<1!vXWCfC!se'!vX0B!vX%!s,$!u'$!sL'5!{d`DQ1^fBO1fAO3S1rQ1rfC!{d-E!wF<D!wF1D!wF3F!wF<E!wF1E!wF3F!wF9E!wF1F!w0+E!wF-!s<1!wFWFfF!se'!wF0E!wF%!s,$!u'$!sL'5!zv7G!ut<F!ut1F!ut3G!ut9F!ut1G!u^+F!ut-!s<1!utWGfG!se'!ut0F!ut%!s,$!u'$!sL'5!z:^HQ1^fFO1fEO3S1sQ1sfG!z:-I!vb<H!vb1H!vb3J!vb9I!vb1J!vL+I!vb-!s<1!vbWJfJ!se'!vb0I!vb%!s,$R!s,%!sL%5!yV0!u8$K!u89J!u81K!tz+J!u8-!s<1!u8WKfK!se'!u80J!u8%!s,$R!s,%!sL%5!xr\LQ1^fJO1fIO3S1tQ1tfK!xr%!u~$M!u~9L!u~1N!uh+M!u~-!s<1!u~WNfN!se'!u~0M!u~%!s,$R!s,%!sL%5!x6-!th$O!tR+N!th-!s<1!thWOfO!se'!th0N!th%!s,$R!s,%!sL%5!wfZPQ1^fNO1fMO3S1uQ1ufO!wf%!uV$Q!u@+P!uV-R!s<+Q!uVZRfR!se'!uV0Q!uV%!s,$R!s,%!sL%5!w>+nfS!tM+R!tMZSfS!se'!tM0R!tM%!s,$R!s,%!sL%5!v{XTQ1^fRO1fQO3S1vQ1vfS!v{%nfU!u;+T!u;ZVfVQ1SfU!u;3U!u;%!s,$R!s,%!sL%5!v`&!t5QWfWQ1SfV!t53V!t5%!s,$R!s,%!sL%5!vHVXQ1^fVO1fUO3S1wQ1wfW!vH%!t{QYfYQ1SfX!t{%>g01`SS1xfZO1Q1>!sq%!s3&g01WDS1yg02?GS1z!tuESfYO1O8fZfZ!#Ls%1XLS1{fZQ!#\&'1KO2S1|!s/$3Q18g00MnS1}Q1TQ1:!u<%f0O1g00nLS1~Q19O1S20O3O1S21Q!sP'f\f1O1Q!s?%!#UU$i201xpB1120!#45&!wT,!uJ$Q!s,%R!s,%SfZ!wTZ\Q1^fZO1fYO3S22Q22f[!#W1&f0Q1xf\!vn/]!s3$Q1yQ!vdI\!vd$]f]!{]&{f]Q!vQ-Q!u}/_!u}4!ux1!tR'^!tRR]!tR$^f^!tR+^!tR<`!tR>!wJ/!tR$Q!s,%R!s,%Sf^!wJZ`Q1^f^O1f]O3S23Q23f_!wJ,!ul&`!ulR`!ul$afa!ul+a!ul<c!ul@!tCNa!tC$bfb!tC+b!tC<d!tC<!w//b!w/%!s,$R!s,%Sfb!w/ZdQ1^fbO1faO3S24Q24fc!{S/!u]Kc!u]$dfd!u]+e!u]<g!u]>!sa$f!sa<h!sa:!v>/f!v>%!s,$R!s,%Sff!v>ZhQ1^ffO1feO3S25Q25fg!v>/{fh!t{<k!t{Fi!t{%!s,$R!s,%SfiO1O5f!sN0j!sN%!s,$R!s,%Sfj!uK%!#c/'!#ZP&k!#J`$KQ1h!#cY,2S26!wd&!sU/Q!sU'!#d&7!#K[&!sJ&V!sJ2g014;S27g00LTS28Q1S!sQ$1Q!s2$!sT'1S29!s}0Z!#dB&;g00EhS2:!s`+O2O1S2;g00H]S2<!s>+S2=O2!s`/Q!s[$!t1+O2S2>O1S2?Q!s\$!tJ-@O2S2A!tO&Wg007hS2BQ!sw%WQ2?Q2;!#Kl&!#DxYmQ1^fkO1fjO3S2CQ2Cfl!#=Y$!wa1m!vf$!wO:n!wOFn!wO9Q27!w9%!sG$1Q!w6<!vT%!sL%!w1%D!vN%!s9%S2EO2Q!vK,Q2BQ!s9$!vF&D!vF1!u94o!u9Fo!u9Co!u9Ho!u9,F!u9&!s9$S2G!u95G!u9,F!xW`qQ1^foO1fnO3S2HQ2Hfp!xW5Qfq!v#Fr!v#Cr!v#Hr!v#,I!v#&!s9$S2J!v#5J!v#,I!x8>Rfs!tkCs!tkHs!tk,K!tk&!}L&L!tk5L!tk,K!wj^uQ1^fsO1frO3S2MQ2Mft!wj5Rfu!uYCv!uYHv!uY,N!uY&!s9$S2O!uY5O!uY,N!wD2!tE+w!tEHw!tE,P!tE&!s9$S2Q!tE5Q!tE,P!vv\yQ1^fwO1fvO3S2RQ2Rfx!vv'!u3+y!u3Hz!u3,S!u3&!s9$S2T!u35T!u3,S!zn4!t%4{!t%,U!t%&!s9$S2V!t%5V!t%,U!v4Z}Q1^f{O1fzO3S2WQ2Wf|!z+/!to4}!to'!tl&!s6&!ti3!sB$~!sB&!tr%!so2!sC&!s&$2!s`2p+01@!sc>!sF-!sJ%!unSp+01BQ1^!so&f~O3S2XQ2Xp+01A!uw%!t]1B!t]BC!t],g02@V!t_C5flushp,2ra!tl1p,2HHO<!v0$>Q1W!s?&spO2S2Y!s7$2spg005>S2ZQ1hQ1A!$3O&!s%+!#zf$2[!tc$1S2\O1S2]O2S2^O2S2_O2S2`!t1+Q2Bp,1S!uT%1Zp,1S!$4/<2!t5-!#{x'2aO1S2bO1S2c!tB%!s$02Q2^O2O2S2d!tC%g008cS2eQ2B!#wk'O2S2f!tP%!#x#+26O2S2g!sf$S2hO2S2i!u-/!#ok'O2S2j!sd'g!sd0k!sd&lO2S2m!sd1j!sd,n!sd'!#iQ'!#EZ$!#6`'2S2oO2S2p!sv&qO2S2r!sv/g00?lS2s!s{'!sx&!s7'Q1NO2S2t!v++u!t[1l!t[,v!t['!s:&!wV3!xI'!wD%w!w$&S2xO2S2y!tb2CaS2z!z;$!t'%{!tf'!s;'Q2AO2S2|!sk&}O2S2~!sh/J;S30!sh,31Q2eQ1ZQ!s;+!#:6%29O2S32!t]'33O2S34O2S35O2S36O2S37O2S38O2S3!sS$:O2S3;!~a%2`Q3;!~+YG!~+&EO1p+01DO3S3<Q3<p+01F!~/$!t'&>Q2dQ3:!t4YK!t4&I!t4%HO3S3=Q3=p+01J!t4%!t'%>Q2iQ39!t4YO!t4&M!t4%LO3S3>Q3>p+01N!t4%!t'%>Q2mQ38!t4YS!t4&Q!t4%PO3S3?Q3?p+01R!t4%!t'%>Q2rQ37!t4YW!t4&U!t4%TO3S3@Q3@p+01V!t4%!t'%>Q2uQ36!t4Y[!t4&Y!t4%XO3S3AQ3Ap+01Z!t4%!t'%>Q2yQ35!t4Y_!t4&]!t4%\O3S3BQ3Bp+01^!t4%!t'%>Q2~Q34!t4Yc!t4&a!t4%`O3S3CQ3Cp+01b!t4%~Q34g01GnS3D!$>UE!t#&f!t#&d!t#%cO3S3Ep+01e!$>rVQ3EQ3EQ1P!sh%1Q1Q!s0+R!s0+S!s0&O?S3F!t3$!#?>$U!sH+!$9l8!sE+!$9o5!sB+!$9r0S3GO2g02An!#<j`!vI$!t2$!vK$!vI$p+01_g00T>S3H!#>92e!#;&$S3IO1S3J!#7t&[Q3I!s>%KQ!s[&9!wE%2S3LO1S3M!sQ-!s7$NO2S3OQ3HQ2>O1S3P!sG&2?O2S3Qg00TcS3RQ1hQ2]O2S3SQ!#<2%hO2S3T!sU']O2!s?&2^O2!#Z]$S3U!s/'V!tF'!s\$Wg00UKS3Xg00UgS3Y!t,%f1O3pB0000i212HapB0121S3ZQ3WQ3X!t9'!t-+pB1!sF$[f1g00SdS3\g00VKg00W1!t<'O2Q3TeS3]O1S3^Q3Up-0!xC$!s%&g00fnS3_g00X2S3`g00gNS3ag00h:S3b!sI%hcS3c!sW$iO2S3dQ!s?$Q!s:&!$<e%2S3e!s9'!w9$fO3O3S3gg00iLS3hO2g00WRS3iQ3`O1O3S3jQ1<!s3$g00j8S3k!s}$k!tD%jVS3lQ1;f4O2S3mf2g00Y>S3nQ1;O1O4f1Q!sF%3O2S3oO4g00Y\S3p!sF$g00k4S3qg00Z^S3r!s;'[IS3sg00[hS3tQ3tg00\HS3ug00Z:S3vQ!sQ&Q3sQ!sG$Q!sB$\hS3w!tf%l_S3x!s1%mBS3y!uh$!tR$zQ!s4&!u$${O3S3|g00meS3}!sA'!#D[%2S3~!u$$^]S40O7Q1~Q3tO1Q3q!tP:oQS41!sB9105S42!sB7f6O6S43Q!uN9Q!uI$Q3{Q!tn,!#E9%2S44O4Q40O7S45!tn/!sp@x!s+$zQ44O3S46!s~$~!sn+7O8O8g00_=!sj,uO2S4!s;$_f0f2Q!{+$`QS49g00a1S4:O2Q1TQ!s6%kf0f2O2Q4:O3dg00bW!~x$Bf1O3O4S4;i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|{$5i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__p!s^%9!|c2Q1WQ1Xf0f3O2!t|$1>f5Q1Wf4f2O2S4<!#F#%Xf2!sI$4!~1-!~7'5!s+$6!s+$7!s+$8!s+$9!#M@&p,!$SB$4=!#6H$+01k!#L%'p+01`p,3HKFO7i2:7__arith!uk$:i2;6__sat5!s6$;i2<!s6%4!s6$<!s<'=5cstr1!s5$=i2>!s5$0!s5$>i2?4cstr!s4$?Q3JQ3KQ3MQ3OQ3PQ3QQ3SQ3VQ3ZQ3[Q3^Q3U!v=,!~_&!~Z'!~O%!~&&!v?$>f1Q3oO4Q!~&&!{{:!zJ@g00l<S4?!zO0@!zO2A!{=+4AO8Q48Q4;!yP%!yD%!y;%!y3%!y'%!x{%!xY1Zf0f!|@$B!x\%!s9$1f2O!xM$S4C!xF;f0!wt$!#R<&9p+01jO2O1S4D!x?%+01_O!w]%:!w]%!wi/!w`%!wW%!wO%OCQ3DQ3FQ3GQ3D!$8L$Q3E!$HGD!#<F&!$HJ+!s8+!$?q,!sq$!$@T8!sg4!s8,O7S4E!sj1!$:+8!sj4R!sj0!#@^$k!sj'!$4|5!sU'6S4G!sS$m!sS%!sJ$!sF-4S4H!sF$n!sC63S4I!sC$o!#B}V!sm+<S4J!#qK,!s=&!#C<A5S4KO2S4LO2S4MO2S4NO2S4OO2S4PO2g02CES4Q!#BO`Q1dQ1ig00Q;S4Rg00QfS4S!s<%O2Q3Tg00R>S4!s-$cS4!}q$4SQ1[Q2eg00SBS4VQ1dQ2BQ3!#By$BO2S4W!x:$h!s:&1hO2S4XO<!~{H!~r4!#=|$!~`,!~IA]SS4Y!tX,Zg00^6S4[Q!s<%!tZ%\!~V&!~F;Q3Tf0!|zN4Q4R!v6$i!$V}&!s%2iO1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4c!#Dh$!#\D+4O1S4dO1S4eO2S4fQ4TQ!wH1Q4V!w/&4XQ4cQ4e!w8&!sX%g!w8~!w8'Q4\Q!v{+!tE%h!v{C4f!v{QO@g00c6S4ig00d>S4jg00dZ!x=$;O2S4kQ1dg00e:!{D%1S!{Q'!{q-O6S4lg00fNS4m!sa%Q2BQ2BO4S4nO4S4oQ4jQ4kQ1iQ4lQ4nO4O2g01HIS4pQ1@p+01g!#6=Hf!#6=3!s8$p!#LH/UQ!#L>4f!#L>%4qO1S4r!#Kk+!s7%sO2S4t!#LA/!w8$uO1S4v!sT-u!sl%w!xaz!|X%A!#DN'xQ3}Q4x!xfC1W!vT,!sc'!xxCS4y!x{/S4zQ4rQ4tQ4vQ!uV=!#Be%!u\4lQ1;!#=7${!#?8B!#H08!v7BZQ4[Q3z!v#+!#HX83O6S4|!#GpJ4ZQ3}!s{,S4}!#@-G!#Ea'>!#QF$f0O2f!#je&B!u{%~!#?u39f0Q2h!{L+fMO3!wfA!wc/!w`CR!#53&6O1S50O2S51Q!#SA'50!#SA+ZQ1h!s7$S52!#SL'53!s/'4!#Rg%!#S7$50!#S7+!#S1%55!#S1/!sk,!#S1%56Q3^Q53f4Q3]O1S57!#Ro2!#QG+Q!#QB,!|6'f2Q3o!#Q-$!#Q:&S58!yiZ!y<:5O6S59!y2B!#FS%g00nnS5:!s:$\!#O#&CO2S5;O3S5<O3Q3}g01J@S5=!sL&11Q2\O1O3S5>!ys&O7S5?!#Q7A!t`B4g01IYS5@Q5<!{n'!{NI!#Ho&!u=&xQ44O3O3S5AQ3}Q!u,,7O3S5B!{u'5CO8!#I#N!#Nf6>f3!#I5&!#n9$f!#x|$!#mC%5D!#^?$f!$53%f3O2S5EO!s['!s=%!#5$$f!$qC$!z00!#O0<!|}$f!#_p+!#9<-20!#9<$!}A'PfqO6!}C%i2@!#Ne$7!s6$@!}S5i2A!sH%!sX%A!sN-!}iP!#6K%!#R523_Q3`Q3a!#[E/4]O2S5FQ3gO3Q3hO2Q!#Z~+5G!|]C!s6%mf4!|a,!|o%!#OdE!#7RV3~!#X9/2aO1O2S5H!#7b'3!#Z%C!#XPF5H!{,$!#7i/!s}C!#3-P7O6S5I!}LC!#RM/!tQ-4}O8!|OV8!|U%i2B4__p!#Xu$BS5J!yB61>Q1W!#X-+!#X>%4f2!#:-&>f7Q1Wf3f4!$#v$WQ2B!|q%K!|Q2!#XaC!s+$BS5Lf0Q4=Q2_!#Lb1+01lfUp+01a!#Xb%9!|`%!|P5!|:5S5M!|=B51Q54Q55Q!#9V&Q!#9OE!#X2$!{u03!s6'of3!#9X-NO4!{s\!#9AB!{p%2bO2S5OQ3}Q!#8c,!#8``@!st$O!#8[P!s[%!#84&!#81VS5P!#846f!#7}&Q4C!#7f&!z+%Q!#7\KS5Rf0Q2Y!#ZR4nO2!#rA$ofXp+01c!#7Y&!s+$@!y}:!#7E;S5S!z1A!|{4!#7KC`O2S5T!s:1_O2S5U!s:&5F!sC'dQ3e!#<p$VO3S5WO3S5X!#8$%!t&1!sw3^O2S5YQ3fO3S5Z!#8]5[O3!#8_8!#a7,7O2S5\!#8_-f2!sA&6O2S5]!#8n$!#9E55!sM&8O2S5^O4!|T1_O4S5`!|UBg00kXS5a!{VV!#@V$!#iv$!#9U$DO2S5bQ!#Bj$c!s-$!#IJ05d!#ARP!#Ci'5O2S5eO3S5!w1$g!|D$c!#CT,h!#CTaQ5@Q5f!#:WI!u:G~Q3{O3S5i!ty$b!ux+j!#<[fb!#4u&aO2S5k!w,&!#fd'5l!#<ip:O6!teA5k!u\$;!tO+mO7S5n!tT+!yvW!#G5$!uK+!sSBi!z#2oO7S5p!#>2$!#>6Vi2C4__x!s@%Ci2D4__x!sH%Di2E4__x!sP%Ei2F4__x!#>h$F!#7:$!#4]=g011aS5q!#7:$Q1Xf7f!{D$rf5O2f0!#jm'!#Hq&!~b$sO2Q5r!#Ht$t!#Ht17O2!#Hq'4!sr%uf9O2S5!$7I$Xf:f7O2!s@%wQ1>f<Q1Wf8f9!sv%xQ!t\'f5!#IX-6O2O2!%?6,7f8!sl'y!#963!#@MNC!s+$D!s+$E!s+$F!#9f$f0Q4=!#9c%!#JI&!#h=+!#m8%!#\p/l!#JZ06fmp+01_p!#rl,>!#:7,!#_c<@i2G1!#:>$GQ3DQ4EQ4PQ!#hFf4]!#dc&dQ4!$%m+!#d'%!$@'$5zO2S5{!#d$9dQ2BQ4WQ4]Q5z!#d$%!sX%|!#d$~!#d$'Z!#d$+!tE%}!#J['!#^@95{!#g}W4]Q!#gE&5z!#e<$5~!v39!v&%5|!#g5%!#g&~!#g&+5}!v$$!#fwC5~!#fwRQ4iQ!#eo'4]!#eo+Q!#ej-!#t6<f!#t63!#e`5Q!#RdF!#jDc3}Q!#n6D1W!u;$h!#dGD!vH/S60!#dD]!#d:[4}Q!#cM/!#bxJS61!#b{+!#OU$!#b{&!#bq6S62f0Q2l!xV+fI!#btm!#NrG!#Gp1!$4e%g01JcS63!s1%KL!sT$hO2S64Q3eO3Q!$4g$!#F{265!wA+!#ajD!#_ucQ5@!#?g+!#_pX\!#_p&66!#NT/S67!#_bc!#_B+f3!#_7,5E!#_'MS68f0Q2j!#_-4Q!#_-,!yS'Lfm!#NS`Q5MQ!#NVm!#MR'!y_$Q64Q5UO3Q5V!yR,5[O3S69!yM,!#L+BQ!#Inhe!xW+:!suC!#I6D!#HKD!#G?a6!$8s0Q5o!#V7$O8S6;!#]z[C!#FZ$!#FR$!#FJIQ!#Eb+f7O3Q5vQ5wQ!#E#05s!#Ds%!#DczS6<!#DfOQ!#Df,!|:'6fi!#DfZ!s-$!#Da$FQ4O!#Dah^!#Da,^!#Da+MO2S6=!#DTB^Q1M!$,h&!sX$>!#DT~!#DT6!tE%?!#>CB6=!#DTX^!#DT'1M!#DT$6@!#DT9!v&$6>!#DT~!#DT36?!#DTH6@!#DT`^!#DT9!$8x<f!$8x3!#DT5MQ!#BDHQ61Q!#@@$q!tB+fE!#@@~!#@@5!#?J,!#^_-5Nf2!#_5,!#z],!#g|y!#]$%!#gqL!#9`,!#?DXQ!#>K$n!$V~+!xY/!#>K&!w^'Hfi!#>K~!#>KD!#=l,!#cP/m!#uj'5\f6!#uj15_!wwE!#<09!#bHT5H!#?o$!#b7/!#?DfH!#Ek2!#=<vQ!#;L0V!#;LBR!#;L,!y;'6fe!#;LeGQ4N!#;Lh`!#;L,`!#Y//CO1S6AO2S6B!#;TB`Q6A!#;T%!sX%C!#;T~!#;T6!tE%D!#8]CB!#;TX`!#;T'6A!#;T%E!#;T9!v&$6C!#;T~!#;T4D!#;TIE!#;T``!$?s/L5!#;V+!$Ld9f!#to$!#;?+I!$M@$!s\DO6e!#;fPx!st+f=!#;fO2ve!#;j_!#XPl|!#6LI!$Jq%wO2O3S6F!#;[;!yH@F!#{Z1!#YbF!#Y_'f1!#j^'2wO2S6G!#{N&!$Vd%!s=$!$;12!$=l,v!wt,@!wt0!#;zT1!${g/g01MGS6HO2S6I!tO$eQ5!$k#%!zH$!s7$S!s\%!s7$Q3NO2S6J!sS&!#<kU!#T2'5W!#zo8UQ!#zV5O3S6K!#zV>!#yv%4Q5]!#zL$!#yl'6Lf!$]505O2S6M!#z8-!#=j[!zAG!#z,-2Q1CO1O2S6NQ5kO3S6OQ!#v''!$3k'!zJF6O!#>Oi!tr$44Q3~O3S6P!t&$N!#>]2!t$W!un%6NQ3{!uV%!$hZ'!s}C!#xXP8O6S6Q!tZB{!}v$k!vR5!#X<WF!uE1!sSAP!xJ0!#Xf&!#BKe!#XU9!#wn-5f4O2S6Rf4!#wn+6GQ6R!#4+&5Qf6!s0&r!&<m$>f9Q1Wf6f7!$AD$!#Y,&4Q2w!#vj$!#Y>&f6O2S6S!$8J$!#Y7c!#vh,!#DP5!#5U&6!#D<3;!#5e,!#:U<!u=%6I!#5'%!s3$!%ul+O2O2e!#E-%!#D`$HQ4M!#D`hb!#D`,b!#D`/5O1S6TO2S6U!#D`BbQ6T!#D`&!sX$V!#D`~!#D`7!tE$W!#AiCU!#D`Xb!#D`+T!#D`%X!#D`9!v&$6V!#D`~!#D`4W!#D`IX!#D``b!#D`/NPQ27Q29Q27!$k<%!%,i$h!%,i%!#D]&O3!%8a-!$]s6f0O2S6Y!#Y^$!s3%ZO7i2H1!%$0$Hg01Nn!%H`'!#E+&1S6[!tK+!tH%!t7=6YQ6ZO!#4[$Hp+01EQ29f[O6!se,g!se>3!#[L&29O2S6\O7!#\0+h!s^A6\p!%,T'f0!$`&5g!$`&%6]O1S6^Q!$_T'6]!s>%_!$`#/fO2S6`O1S6a!sQ-`!sQ%bQ!$]m0Q6^Q6_Q6aQ6b!#HFC3!wp-f9!#HGO!t5A!#]/C!{e4k!|g$>!$XV/6c!#H[Z!#=184!$6cB4@Q4[!#H]75C!#;hM!#;P->f2Q2eQ4B!#H22!$2e,2!$U?4!#:C09f0Q3!yr$!wu,<!$wi/!#HHT!y>G5JQ!$Lo>mfVp+01b!$LoT!yUYQ5PQ!$GV;o!$GV%20fYp+01d!#`\a!tp@!#`V;!#J3:mf2Q!$E=?5\!$E30!#`e|@!#`OQ!#wvf!}^Q9O6S6dQ5m!}7/p!#F#kE!#F,>!#F016!#N\$e!$>x&S6fQ1WQ4BQ6e!~,-3!#FW$g!$=b'Xf8f6!$WM&>f:Q1W!$=t$!#FB0!~c-5O2O2!#F|&1Z!#Fp$!#FKiE!#FQ<!|Q/kO2O1S6hp+01l!#3t07p+01`p!$X=,<!|l-!#c}=i2I2Zi!s4$IQ6[!#<o$m!#>{+g!#>{%e!#>{$dO3S6i!tD$!#>7,4e!sg$!#G2$IQ4L!#G2ha!#G2,a!#G2-2[O1S6jO2S6k!#G2BaQ6j!#G2&!sX$l!#G2~!#G27!tE$m!#D;Ck!#G2Xa!#G2+j!#G2%n!#G29!v&$6l!#G2~!#G24m!#G2In!#G2`a!#yB8!%Y5+!#D824s!v>$j!$7z$OJ!&2U$1Oj!#D4-Q2BO4i2J1ipB012Jp!#eF/AQ!$zCH!#dw+}!t_,!#CWQ!#y`d!#6<%!$kfI!#;^&5!#y|,5!#u41!#_>5o!sW;f5!sO06M!t$=!#{&\I!#fcJ!s/%!#_K&4!%KR$6o!%H?+4dO1S6p!#g+$qO3S6rQ!$dYn!$~%$!%IU'5!tO%s!t+&S6t!#`5h6sO3Q5@Q6q!t$+u!#G[/!#=Ha!#=<7!%F8$!#i8$6g!$v\'Q5K!%Uu%6gQ6S!$>B'3!#<U-4O!$vS9!#<>H9f0Q2{Q2@Q!&'+'!$#1%1Q!%l~3!s>%!%p6$!}L+<f]fa!#GR/!$#P~!$#P7!s%%!$fS8aO2S6vQ5X!#ii'!sM16v!#j,8!$$JB!s+&lQ1;f9O2f:!}S-6!~UD5^!sW0!#GU+!t&4:!t&2:!~WQ!#G{Y!}s&!#G{L!}6E!|V-!#Hg~!#HgO<O6!#Hd:!$'6ni2K4__x9!s4$Ki2L5__x1!%0`$L!~u=!s%15qQ!#Hz$!$`w$Z!$_t$S6wO2!#I2,2Bf8O2!%{/'f3f9O2Q1Zf:f;!$a'&6S!s;%!$`w%8!#Hu&>f?Q1Wf!&u'$!#IM,6!#3v-7O2O2!t2%WQ6w!$a%$!#IG=!#ISZ!$C1$K!s+$L!#4Y'4=!#4Y11lO1O1!#iM:!%zo3l!#4o56fYf!%j$$p!#in,A!#5#,!#J,=Q1nQ!#IV43!#IV-JQ4KQ3DQ1xQ3EO!&K-+!s4$S6xQ1!&ESL!#Jx%O8S6y!%L{$O3S6z!si${Q3E!&@H'S6{!&@K1!#cc9f1O4!&@`5S6|O2S6}O2S6~O2Q3Dg02DYS70!u,$g02F3S71!s3'GIg02H!#a^$Q3Eg02IhQ70!t7&Q71!s0&fxO3g02JCp!#b0&!s'$!%h^$g02KO!sY'18!$XQ$!ts$g01_iS72Q17f0O2S73!#I7$73Q6J!zO$nf1!#[HF!#{yA!#{h'!%0w,!sB2Y!$xZ,!$Wj6O3S74!#931!#{h-!#De%3!#C]+!#8|,S75!#CT]!#7x?!%$H$!$p&I3~Q4[!#AK%5OQ6NO3S76!#CPh76Q!%1hN!tvA|Q!%%w8!vVP6QQ!%eT/!#9::!vSN46!$[_$!vP'S7!#z6~!s%%>Q4<Q2ef2Q5uO2O2S78!#8<%1O2S79!#8?%2f5!#8?$S7:!#z,,4!sY%!$bW&1X!$rw%7<f6!|{$f6Q1ZQ7<!#Zw$O2S7=!#89c!#7y%!#ZR-l!%+U&m!#5J$!~S%8O2!#5]%sp!#ZZ$ap!#f$,;!#7S,!#RgB2i2M2Hx!vi$M!s+$0!#U'G!#gbAkfTp!#95,!%5SN7>!tOB!#geVm!vf'nfW!vI$!%0=a7?O8S7@O5g02LYp!#87%Q1A!&5S0B!&5q62Q6p!&1P+O1S7A!s5/O1!sm4!s2$!sL3g02Me!#9L:Q7@O6O4Q3DQ6xQ6~g02N@!#<W&_Q4kQ!%WB&p+01d!vJ0cO2O1S7BO4Q3iQ4kO1S7CO3S7D!u^'p,3HRLftg02OWQ!s>&p!#:]3PfS7E!sE'O2Q7>Q7?g02R3!tC%7BQ7C!s1+!%l>I!$=%>!#4>?z!#6g0!#3~?!v9$Wf0f0O2!}u%f!w-$kO1!yM-!#YjB!%n`L!uK3!#uq-!#l\D4@!uKH!#6K$!#5v&WQ4BQ4B!uV'!#4M$f0!#D\&O2!u_MO7O9!%dB$0NS7F!yw6eQ3NO4Q7CO3f0O2g02SB!#36$!#f^+!%_/3p,2HL!#@WB!%D66!s%$!#?]3!#?X0!#]?36!#Qh/!#?`$!%Af<!s6&6!#Qw&]!#RD0!#QB]!%K%W!%J{'bO1O2S7G!#@lY7G!%5-&cO2O3S7!$T%&O7g010Y!sm7O5!#A9bH!#A9m!%~L&6o!$=]$7G!#ADc!#Uq@o!$<L/!$=BD77Q6d!$<FoB012B!{n<5qQ78g012;S7IO2Q79Q7:Q7!s?%=f;!$;Sf!s+$Bf0Q5q!#Km%,1Sf7!#A_$7!&JM%g02TTS7J!#Af$!sQ+!%3B+!sV+2g!sH2g!sH4k!sH2j!sH4p!sH1!&H-&!sH-t!sj2l!sH36I!sj2!#S''!sk,|!sI$7!&\Y,!s7$4=Q!#vg%p,2FRf7!#C6+6p!#vjWQ!#6W3!#R<&4!#6o2,1SQ7J!s>4!&MH/!sC5g!sC?!$j1&2o!sC5!&L%-!s`5!&Kc&6H!s`6!&J{-!#8m$!s$1f1O2eQ7Fg01g!%q&@!sP$O:!#FF-O8Q3DQ6zQ6}Q7EQ6yQ3EO2!s:${Q6|g02U!#C@%!vg%!&A11flO6!#V3$g02Vep!#qq&!#V1,f1fmf1f0O2O5!tH0!#8Q&4Jefj!s4'!#8e&F!sm$ZO4O4i2N3HIN!s\$Ni2O4HOUT!s4$O!s~%n20010!s#$12!s/&i2P1H!sK$Pi2Q5Hstrm!s5$Q!sZ+1!sZ3!sU'R3HPB!s3$R!sSES3HH!#3k$S!sSET3HPV!s3$T!sSEU2HW!s2$U!sREV2HS!s2$V!sREW3Hsp!s3$W!sS?2!sS$X3Hol!sS$Xi2Y3Hao!s3$Y!w@=!t5'Z4Eout!s4$Z!sTE[3Ein!s3$[!u8E\2Lh!s2$\!sRE]2L!uc%]!sRE^2Lw!s2$^!v7E_2H!#9X$_i2`3HGR!s3$`i2a2M!$jL$a!t?Eb3HAG!s3$b!sSEc3HR!z$%c!sSEd3HR!tn%d!sSC!wcEe2Z!xe%e!sRC!s+$I!sxEf2Zs!s2$f!sREg2C!x\%g!umEh2C!x\%h!sREi2C!x\%i!x\Ej3Ha!&>S$ji2k3Ha!sl%ki2l3HS!&?1$li2m2H!xv%m!uMEn2H!#3k$n!sR'1!sR<o2b!vM%!wM%Hi2p1X!s1$pi2q1!#50$qo").
Qed.

(* [comment removed for export] *)
Lemma top_keep : forall m1 m X a (w : nat) v,
  DI m1 m X -> cell s6u_segs m1 a w v -> sp - FR <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m a w v.
Proof.
  intros m1 m X a w v (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _) Hc Ha0 Ha1.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  apply (cell_agree_out s6u_segs (GDo (ds_strm X)) m1 m a w v HAG); [| lia | lia | exact Hc].
  intros x Hx Hin. exact (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH _ x Hin ltac:(lia) ltac:(lia)).
Qed.

End Glue.
End FXG.
