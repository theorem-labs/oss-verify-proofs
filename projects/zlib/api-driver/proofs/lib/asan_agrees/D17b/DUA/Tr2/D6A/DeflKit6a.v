(*                          (            ,        row 33): r2 port of         D17b/D6A/DeflKit6a.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DeflKit6a. *)
(*                    (ASan deflate kit): D6U/DeflKit6u carried to the dsl ASan image (D6A/Segs6a, DUA/AddrA) by
                      a rename of the image; ASan-specific parts are hand edits marked [A]. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: the UBSan twin's names, re-pointed to           by                           *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflKit6a () := KReplay.lz_vm "##~{I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E16MemRel:in_frangesC>!snT4D17b3DUA3Tr23D6A9DeflKit6a3FXG4Walk2GD!t$z<region_facts!vB,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3powK!w>?2!sD=8positive!sKI3!sKG1!t[@1!u>=add!uw>t!yTY8DSLayout8p_window!tO=mulC:!t3T8ZlibSpec6zmodel<DeflateState9ds_w_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_out!zV<6of_natC!#3>09Datatypes6length!vIs:cs_out_rev!t%s7ds!vW%!zFscs_avail!vn$!w\a5zp_in!tpf6ZIface7arr_len!ujs8cs_inpu!y63!#9N%no!yo=3sub!#;8y8apart_ijK!zt;3nat!#8z-!sE72C4!u1&9micromega;ZifyClasses;rew_iff!zb$!uu2Peano2lt!siB5mkrelI!tU@!#=-34Znat5Nat2Z6inj_ltK!wC72eq!#;64!sb-9is_nonneg!wi<>pow_po!sN'!#>z74True!#>{=:pow!sf9!u^,:comparison!sp>7!sL%e!w|<4list01I!w:5:ZM!wE,!s|$!z'$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1I!|{;0!tZA=!tZ0C!yQ<4find!#95X:FillWinMem5apar!#7<,5Lists7ListDef3nth!u~=prod!#MFW3D6S@DeflBlkApi6_free:zr_!#KH$sK!tAA1!~8B2K!~8M2!z@D5Psatz06!sOK!tLO1!#3>?3!sD@2!#3>E8!sJF6!}]E3!sIE4!sIE2!~KI3!xL<6option!so8!t:25!uoF!sJG3!sJF!wOG7!~l9or!#9Q3!s@%5False00I45stdpp9bitvector;definitions2bv!#46-!#R#3N02I!vkC0!#Dkl3arrI!#Dgq5cstrm00!#YDzRZ!#L@<modulo!#[V_5cellsC<!u3e6Segs6a8s6a_segs!#Ijqge!#KQb;zsl_scalars!sqb9zsl!#JM%!vXf<!#9`,a:zsl_outA6a!yiz6RZmisc!t+z3CSTC8!t%T7CatExec6wbyte!wfZ:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tO%!z|qset!#P1zmapped_i!#Bg59SatDivModCZ_mod!#L,%!#MD&!#3>^6!tE%!#YD;3fst!#BWj3ZRF!t7=snd!};t5rod6a!v?`9!s7$_ou!xg{3GDo!#WS78eq_ind_r!#ST73and01!uQ`Acells_write_other!#AoH!#N-E7!#ErM3!tDD!#Fo%5!sOK7!#4g]D!#au$_!#3L0!wH76!wf%!|+_Slow6_1!|+$;!wT$16_set!u_K!#G3>3Pol!#n<A3!#5tl;!#`^%_s!#=vcA!#=v,_frame!swb8zsl_SIZE!#B`<to_nat!#oUs!#gZ$p!#3B{9!#>A$_st!~g`;sub!#yD~alk6in_GDo!#b]A7!#cH%!sMB9and_morph!#678!#d2$fl!smB6mkapp!#e+B3inj!sI68ZifyInst7Inj_Z_Z!#e0DappC!#M}?;bv_unsigned".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
Lemma memcpy_dst_cells6a : forall (m : word -> option byte) (dst : Z) (bs : list byte),
  0 <= dst -> dst + Z.of_nat (length bs) <= 2 ^ 64 ->
  cells s6a_segs (wbytes m (zw dst) bs) dst 1 1 (Z.of_nat (length bs)) (fun i => bnth bs (Z.to_nat i)).
Proof. exact (memcpy_dst_cells s6a_segs). Qed.

(* [comment removed for export] *)
Lemma rom_agree6a : forall (ROM : (word -> option byte) -> Prop) F m m',
  rom_local6a ROM -> ROM m -> agree_out F m m' -> (forall x, in_franges F x -> IMG6A_LO <= x < IMG6A_HI -> False) -> ROM m'.
Proof.
  intros ROM F m m' HL Hc Hag HF. apply (proj1 HL m m' Hc). intros x Hx. apply Hag. intros Hin. exact (HF _ Hin Hx).
Qed.

(* [comment removed for export] *)
(* [A] U's got_agree6u is not carried: rod6a has no .got window yet (D6A/DeflBlkApi6a). *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record DKH (ROM : (word -> option byte) -> Prop) (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
           (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z) : Prop := {
  dsh_L : ZRH6a K mem S sp p zp ds;
  dsh_ret : ret_ok ra;
  dsh_zr : ZR6a mem S p zp ds;
  dsh_flush : 0 <= flush <= 5;
  dsh_wf : DWF ds;
  dsh_rom : ROM mem;
  dsh_roml : rom_local6a ROM;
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

Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6a ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Let HKF : 0 <= FR <= K := dsh_K _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Definition Fd : franges := ZRF K S sp p zp ds.
(* [comment removed for export] *)
Definition GD : franges := (sp - K, K - FR) :: tl Fd.
(* [comment removed for export] *)
Definition GDo (st : cstrm) : franges :=
  [(sp - K, K - FR); (S, ds6_SIZE); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (PB, PBL); (strm, zsl_SIZE);
   (OUTB, Z.of_nat (length (cs_out_rev st)))].

Local Abbreviation BRm := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc Fd mem S p PBL).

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
  ltac2:(KReplay.run1z (kr_t_DeflKit6a ()) [] "#%ixp%1p%2p%3p'2g0000S10g000Ng001Vf0O2g0030g004TS11Q11g004oS12p,1Kp,2spO2Q12!s0$g005Kg005hS13g006FS14g006kS15O1O1S16Q!s@$7PS17Q!s%0!sG&8O1S19O1!s4%:O2S1;O2O2S1<Q!tN$Q12g0085S1=p,1S!tL$g008SS1>p,1SQ13Q14!s%-7!s+17!s2'!t?&?O1S1@!t?%!s$1S1AO2Q!tM'BQ!uu'90S1CQ1=g009LS1Dp,1pO1!tW$Q1>Q!s7'g00:TS1EQ16g00;1S1Fp,2dsO1O2S1G!t%-H!uP+!s|%<KS1I!s|3!s7&Q!s`0J!s`2=QS1K!s`3!s7&Q!tY'>WS1L!tY+!st-M!st2@4S1N!st3N!st+g00AAS1O!sq&!w?-!vy&PO1S1Q!t10R!t12B`S1S!t13!s7&!x84!y2$T!we,U!t#-V!t#2CfS1Wp,2z!t$0!s8'Q1>g00DlS1Xg00ELQ!{\$Elg00GGS1Y!v<'!wq$ZO1S1[g00H_Q!sA-S1\!uQ0]!tM/J<S1^!tM-C!tM$!s8'g00KA!tB%LS!sz/!sw0_O2S1`O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fO2!tD$<Q1fg00MlS1g!|2+NES1h!}O$p,2FRO2S1if3!t\$f3!}q&O2O1f0!sg%!s_$BQ1eQ!sk'Q1if7!sW%7!sW2!sN%1Q1HQ1d!sW0;!sW%;!sW2!sN%1Q1JQ1c!sW0?!sW%?!sW2!sN%1Q1MQ1b!sW0C!sW%C!sW2!sN%1Q1RQ1a!sW0!|A$CfG!sW2!sN%1Q1VQ1`!sW0K!sW%K!sW2!sN%1Q1]Q1_!sW0O!sW%O!sW2]Q1_g00NbS1jg00PBS1kg00PaS1lQ1k!xx$Q@S1mg00QkS1nQ1kQ!sA&!yM&=!{m$5!zI%og00RCS1pg00RhS1qQ10Q1nQ1XQ1Cg00SGS1r!sj$=g00SiS1s!sH$=O2S1t!t$'!sx'Q!sD&!t-,uO<g00TCQ!{[%v!{6%Q1[O2S1wg00ThQ16Q!#7>$x!tn'6O2S1y!sR':!u/,;O2pB1000S1z!s/'{!sN'!s\$|g00UPS1}g00Ul!t&%f1O3pB0000i202HapB0120S1~Q1|Q1}!sf'!t'+pB1120S20f1Q1sg00VPg00W6!t4'O2Q1yeO1S21Q1zg00WWS22g00X7S23!wJ$XcS24Q!s3&YCS25Q10!s3%aS26!s3'Z?S27g00ZcS28!s;'[NS29g00[mS2:Q2:g00\MS2;g00\mS2<!~F%]XS2=!wR+2>g00^;S2?Q!s<&!wJ+2@O4g00^bS2AO7g00_BQ!t;&Q2;O2S2Bg00_df0f2!ue%`VS2Cg00a6S2DO2g00aVQ!s8$b0f0f2O2Q2DO3dg00b\!tQ%f1O3O4S2Ei214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1of0i247__arith!s<$4i256__sat1!s6$5i26!s6%0!s6$6!s<'74cstr!s4$7O4Q1m!zy$!zR'l!s%=kO1O1S2FO1S2GO1S2HO1S2IO1S2JO1S2KO1S2LO1S2M!z;&!{G'3Q17Q1PO1S2NO1S2OO2S2PQ1pQ!|J1Q1r!|+5uQ2MQ2O!|5&!sb%QO<Q1vQ1wQ1xQ1{Q1~Q20Q!yp$Q22!yY$Q!ya&Q!y\&Q!yW&Q27!x8,9Q!yC$Q2;Q!y9$Q2@Q!x|+!t9%RO4Q2AO7Q2BQ2E!wh%!w\%!wS&2Pf!w$%4!w$%!w4/!w+'!yc$c;S2Sg00dBS2Tg00d^!ur$0O2S2UQ1kg00e>!#CW$1S!#9$%1pp,2zp!#:9$6S2Vg00fQ!s^%!|h$=O4S2WO4S2XQ2TQ2U!v_+2VQ2WO4O2Q1jQ1kQ2F!xZ'kQ2F!}E$!wH:k!t$$t!sX$6!#4M&6O2S2Y!w>|>!w>,!t9%Z!w>C1y!w>E!uh&2FQ!zR+6!xF&[!us9!uj%2Y!z3&!z$~Z!uh$!yuE[!yuGQ2SQ!xp+2F!xk5G!xk-G!#:s/!#Il'2\O2S2]!y'CGQ2\!}C'!sX$^!y'~!y'+!t9%_!vLD]!y'MG!y'+2\!y'&`!y':!uj$2^!y'~!y'&_!y'J`!y'UG!y'5H!y'-H!y',QO2S2a!xvCHQ1Q!~{'!sX$b!~{~!~{,!t9$c!v?Da!xvMH!~{,Q!xv&d!xv:!uj$2b!xv~!xv&c!xvJd!xvUH!xv5I!xv-I!~{0?O1S2eO2S2f!x~CIQ2e!~v'!sX$g!~v~!~v,!t9$h!vGDf!x~MI!~v,e!x~&i!x~:!uj$2g!x~~!x~&h!x~Ji!x~UI!x~5J!x~-J!x~04!#8~-jO1S2kO2S2l!y3CJQ2k!y3'!sX$m!y3~!y3,!t9$n!vTDl!y3MJ!y3,k!y3&o!y3:!uj$2m!y3~!y3&n!y3Jo!y3UJ!y35K!y3-K!y308O1S2pO2S2q!x~CKQ2p!x~'!sX$r!x~~!x~,!t9$s!vGDq!x~MK!x~,p!x~&t!x~:!uj$2r!x~~!x~&s!x~Jt!x~UK!x~/!u33p-0p-!#K`$!s%Ng00g1S2uQ23g00gQS2vg00h=S2w!sD%hfS2x!uO$IO2S2yQ!s?$Q!s:&GO2!s71FO2!s1&!#Za'O3O3S2zO3g00iOS2{O2S2|Q!tB$Q2v!sf1KO2S2}Q2zO3Q!sP%~!sP:MO2S30!sP-31!sP9!#SG$2MO1S32O1O2S33!s]/4!s]932O2S35!sP/6!tY:LO2S37!sP/8!sP:JO2S39!sP/:!sP&!s/,!sb'!t=+!tp+!uX,!v35!w_2H!wN,kO2O3S3;!tA+<!su'<!su3!t/+!tA,6!te3!tA+39Q!s{-=!sN'=!u>X|!s/4!uP+}!t5/>!txN!tbY!t1,!vF4!tLQ!xHX!t1+!v05!tLG!wc,7!vT/?!tb=?!tbN!v0Z!t1+!wV5!tLO!y:6~!tL~!tL%!t1,!|DY!w@a!|-?!~a430!xa/@!tbs@!tG3!v0?!tLG!wVP!tL4!|-?!tL|!{pH!w@|!~zH!tL>!#4HX!urk!#7<X!urF!z4H!tLa!{Zc!w@a!~dG!tL5!~v,5!~v/A!tbOA!tbE!v0Q!tL5!wV>!tLF!{pQ!tLj!{pZ!w@j!~dZ!sw+!#42F!ur}!#6~F!urX!z4H!tLa!{Zc!w@a!~dH1!tLs!#A>a!w@b!#A>E!z4,!tL|!{ZH!w@|!~NH!tL>!#3tX!urk!#6hX!#Ira!tLj!{Zc!w@a!~NP!#>'+3!#>'-B!tbaB!tb<!v0H!tL>!wVG!tL=!{pH!tLs!{pQ!w@s!~dQ!tL5!#42O!urt!#6~O!urO!z4H!tLa!{Zc!w@a!~dH@!tLs!#A$X!w@k!#I\X!tLs!{ZH!w@|!~NH!tL>!#3tX!urk!#6hX!#I\X!tLs!{Zc!w@a!~NZ!#VhX!urk!#Y\X!~Nk!tLj!{ZZ!w@j!~NZ!sw+!#3tF!ur}!#6hF!urX!z4H!tLa!{Zc!w@a!~NH1!tLs!#@ja!w@b!#IFa!tLj!{ZH!w@|!~NH!tL>!#3tX!urk!#6hX!#IFa!tLj!{Zc!w@a!{Z0!$3-$O3!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$`Q!$s=+j;S3CQ10Q!s+4g00jYS3DQ10f@O2f8!$G|&O4f4Q!s>%<O2O4f2!s]'!s:$:O2f6!s2&>O2O4O4f1!t,1!sB$9O2f5!s2&=!sn$3!sF0;O2f7!s2&?!sn%O4Q!$u,+k7S3E!$IM6g00k[S3F!$Ii8!$J$=g00l?S3G!s1&bS3H!s1%mES3IQ10Q15O2S3JQ!s4&PO2S3KO3S3LQ!s-%Mg00mhS3N!sI'TO2S3O!$Jy'!$KN>!tG$Q3O!s/'!sg%9O2!s1'!%+~$PO1S3P!$Hu'3QQ3NQ3L!t1&O7g00nOS3RQ2:O1Q!vA9Q!v<VQ3MQ!uN,7Q2j!$Hh$S!uSOS!$bu&U!$Fa$T!u32Q!u-~!u-$@O2S3U!u%OUg00o1S3V!w[-4!ut&Q2c!wK%W!u>~!u>72NO2S3X!u>OXQ!u9%2Z!yf-?!y^,Y!u9~!u973!|L$Z!u9OZ!u948!y]%[O3S3\!wJ~!wJ8jO2S3]!u7O]Q!ty%^!{]~!{]8?O2S3_!tyO_!}`'A!w%%`!u%hg00oTS3a!sB9108S3b!sB7fBO6!u,B!#4F&!%,h%3cQ2?!uC'LQ3H!s/$K!{b-!sN&dO3O3!uM-!w19!u%9!taB_!vR$c!w=I!t~%`!tXy]!tXU^!tXyZ!tXU\!tXyX!tXUY!tXyU!tXUW!tXyS!tXUT!tXyO!tXUQ!tX+g010\!sW7O5O7!s$1!#4vC!u39!#4U9C!#4UCd!uN$K!#6F3g011@!v]m!#5E$JQ3dO3!vhUJ!tm+O6O8!s$3!$j@:i284__x1pB0128i294__x2!s4$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A5__x10!s5$Ai2B!s5$!t\%Bi2C!s5$!t]%Ci2D!s5$!t^%Di2E!s5$!t_%Ei2F!s5$!t`%Fi2G!s5$!ta%Gi2H4__p!t#%Hi2I4__p!s~%I!$lAZ11dS3e!%No&hf0f3O2S3ff3O2f=O!%O1%f=Q1>f>f?O2O2Q3f!s,%!s]-1f4O2S3gf4!s]3UO2Q3g!sW42f5O2S3hf5O2f<!sW+<Q1Ef!%-X$O2Q3h!s^43f6O2S3if6O2!%Lj$!s^$;!%Su$f<!sW%i!s^44f7O2S3jf7!s^8:!sW%j!s^45f8O2S3kf8O2f:!s^+:!s^&;!sW%k!s^46f9O2S3lf9!s^3AO2Q3l!sW+1fGQ1Cf9!s^&7!sS%hf:f8O2!s$%!sN%Q12f;f9O2!sU'f;!#AZ$!sH0<!sH0<!tu&=O2S3m!sR3>!sR0>Q!sH5?!sH0?!st&@!tg5A!sO0AQ1EfB!x4&!sO1C!sO0C!#NN$!sH0D!sH0DQ1>fEfF!sp'g012>S3n!s6'!t0+11fIQ12f9!wZ&!%P:%hf9f:!xa'C!v_%O2Q3n!%L;'!s+Y128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0!%N@$!%VS%!uK%!%Dc&KO2f]O2Q1\Q1[!%Yf-!%Zr'!%[u+!%\8'!%\{&!%]A,!%^+'!%^r&!%_='!%Ey$1Kf]!tO$!tG$f4f5f6f7f8f9f:f\p,3HKFOK!$zB$i2J7!%KU$8!s7$Ji2K!s7&9!s7$!sN%7i2L4Ap07!s4$Li2M4Ap0!$zt$Mi2N4Ap0!$z|$Ni2O4Ap0!${D$Oi2P4Ap03!s4$Pi2Q4Ap0!#8W$Qi2R4Ap0!#8k$Ri2S3HINpB012Si2T4HOUT!s4$Tf1f0O2n20010!s#$12!s/&i2U1H!sK$Ui2V5Hstrm!s5$V!sZ+1!sZ3!sU'W3HPB!s3$W!sSEX3HHD!s3$X!sSEY3HPV!s3$Y!sSEZ2HW!s2$Z!sRE[2HS!s2$[!sRE\3Hsp!s3$\!sS?2!sS$]2Hx!sR$]i2^1!s1%^o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma GD_img : forall x, in_franges GD x -> IMG6A_LO <= x < IMG6A_HI -> False.
Proof. intros x Hx Hi. exact (zrh_img _ _ _ _ _ _ _ HL x (GD_Fd x Hx) Hi). Qed.

Lemma GDo_img : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  IMG6A_LO <= x < IMG6A_HI -> False.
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
  rod6a m /\ ROM m /\ agree_out (GDo st) m1 m /\ mapped m (sp - K) K /\ (forall x, mem x <> None -> m x <> None).

(* [comment removed for export] *)
Definition RZ (m1 m : word -> option byte) (w pv hd : arr) (st : cstrm) : Prop :=
  cells s6a_segs m W 1 1 (arr_len w) (arr_get w)
  /\ cells s6a_segs m PV 2 2 (arr_len pv) (arr_get pv)
  /\ cells s6a_segs m HD 2 2 (arr_len hd) (arr_get hd)
  /\ zsl_scalars s6a_segs m strm zp S st /\ zsl_input s6a_segs m zp st /\ zsl_outA6a m zp st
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
  split; [apply (trees_rod_clear_wr R6a _ _ HRC);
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
  intros m1 m w pv hd st b bs X HR HB Hb0 Hb1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [apartF 1%nat 2%nat Ap2; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 1%nat 3%nat Ap3; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 1%nat 4%nat Ap4; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 1%nat 6%nat Ap5; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 1%nat 8%nat Ap8; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 1%nat 7%nat Ap6; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _).
  apply RZmisc_st; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply MS; unfold ds6_SIZE, dsl_SIZE; lia].
Qed.

Lemma RZ_st_PB : forall m1 m w pv hd st (b : Z) bs X,
  RZ m1 m w pv hd st -> BRm m X ->
  PB <= b -> b + Z.of_nat (length bs) <= PB + PBL ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof.
  intros m1 m w pv hd st b bs X HR HB Hb0 Hb1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [apartF 2%nat 5%nat Ap2; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 3%nat 5%nat Ap3; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 4%nat 5%nat Ap4; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 5%nat 6%nat Ap5; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 5%nat 8%nat Ap8; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 5%nat 7%nat Ap6; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & _ & MP & _).
  apply RZmisc_st; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply MP; lia].
Qed.

Lemma RZ_st_frame : forall m1 m w pv hd st (b : Z) bs,
  RZ m1 m w pv hd st ->
  sp - K <= b -> b + Z.of_nat (length bs) <= sp - FR ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof.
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
  split; [apartF 0%nat 7%nat Ap6; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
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
Proof.
  intros m X b bs HB Hb0 Hb1 DS DP HF.
  apply (BR_st_other s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc Fd mem S p PBL BRH_d m X b bs HB Hb0 Hb1); [unfold ds6_SIZE, dsl_SIZE; exact DS | exact DP | exact HF].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma RZ_st_prev : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < ws -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (PV + 2 * i)) (Z_to_le_bytes 2 v)) w (arr_set pv i v') hd st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKit6a ()) [] "#'Z^p%1p%2p%3p%4p%5p%6p%7p'2p'3g012[S10g013>S11g006FS12Q!s%1g006kS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g013\Q10Q11Q15!sE%:O1S1;pB1000S1<Q1<g014>S1=Q!s%$g015Lg0!sD$>Q!s%$g016dS1?f8f7f6f5f4f3O6g004TS1@g004oS1Ag0085S1Bf3O2S1Cg0090S1Df3g00;1S1Ep,2dsO1O2O2g00aVS1F!t'%8>S1Gf2g005KS1Hg005hS1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q1@g018^S1Mg019aS1Nf;g009LS1Op,1pO1!sz$3O1g00PaS1Pg00PBS1Q!s8$KAS1RQ1>f:O2g01;5S1S!s5&O7Q1@Q1MQ!sy&<KS1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5=QS1V!sh-!s['8!s[+8!s[&g01<GS1W!s`'B`S1X!s`%p,2zpp,1Sf7!uu'=RS1Y!sQ$!sC$f7O4!s?%>[S1Z!s<,3!s<%@7S1[f<f;f7O3g01AUS1\!vs'O4O2!s$,Q1?f=g01C0S1]f<g01D2S1^g008SS1_Q!v/'g00:TS1`Q1Jf7O2S1aO2O1g01E6S1bQ1Uf6!x/$;g01F3S1c!w&$f7f5O4f9f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?Q!xr%>f;f9O4f=f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$C!wj&Bf?f=O4fAf@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$G!vf&FfCfAO4fEfD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$K!ui&JfGfEO4fIfH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$O!u0&NfKfIO4fMfL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$S!t_&RfOfMO4fQfP!t_%[fVfUfQ!t1%U!t>$RO4g0030!tQ$@Q1Ap,1Kp,2spO2!s4$2spQ1H!}g$Ig007PS1hQ!s%0!#Bh%iO1!s/%jO1S1kO2S1lO2O2S1m!t'+Q1Bp,1S!t%$Q1_p,1SQ!#CV%!s%+h!s+1h!s2'!t5&n!t5%!s$42S1oQ!t@'p!t@'DQ1B!#>\'O2S1q!tH%!#>p,`!uR$!#E[+S1rO2S1s!ss$S1tO2S1u!u8/!wI+O2S1v!sv'!w]+rO2!sa&wO2S1x!sa1V!sa,y!sa'V!tY/g00>WS1z!#G;,S1{!sx&|O2S1}!sx/g00@4S1~!s}'!sz'~!sz+g00AA!st&!w3$4O1S20!t#$21!vQ'22!tv1X!tv+23!sz'!s:&!wx4i!wM,S24O2S25!t~%26O2S27!t~2CfS28!|#$!t-%9!t-&!s;+Q1_g00DlS2:g00ELS2;Q1>g00ElS2<g00GGS2=!v?'!sj$>O1S2?g00H_S2@Q!sD-S2AO2S2B!w\'2CO2S2D!t_/J<S2E!t_-F!yN$_Q!s;+!#:G$g00LSS2G!t+1HO2S2I!t++JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2R!~T&mQ2RQ1?fZQ1]fY!~B9T!~B0S!~B$X!~B&WfTfRO4fVfU!~B%!sw%@Q1pQ2QQ1?f^Q1]f]!t$9X!t$0W!t$$\!t$&[fXfVO4fZfY!t$%!sw%@Q1uQ2PQ1?fbQ1]fa!t$9\!t$0[!t$$`!t$&_f\fZO4f^f]!t$%!sw%@Q1xQ2OQ1?ffQ1]fe!t$9`!t$0_!t$$d!t$&cf`f^O4fbfa!t$%!sw%@Q1}Q2NQ1?fjQ1]fi!t$9d!t$0c!t$$h!t$&gfdfbO4fffe!t$%!sw%@Q22Q2MQ1?fnQ1]fm!t$9h!t$0g!t$$l!t$&kfhffO4fjfi!t$$!sw&@Q27Q2LQ1?frQ1]fq!t$9l!t$0k!t$$p!t$&oflfjO4fnfm!t$%!sw%@Q2DQ2KQ1?fvQ1]fu!t$9p!t$0o!t$$t!t$&sfpfnO4frfq!t$%DQ2KfQQ1\fwfvfuft!#=?%FQ1>!#Cm%xO2Q1r!#;P%!s>-wO2!#6},!sE4vO2Q!#5d+!sE+=Q2GfuO1Q2H!sZ0_Q2:Q2;Q1>Q2<fuO1O2O1S2SQ2@!s4%Q2!#DL&AQ1B!s=,1AQ2?Q2SO2!s$,Q1?f{Q1]fz!vA9u!vA0t!vA$y!vA&xfufsO4fwfv!yG%!uJ-zO2S2T!v+22T!u}?y!u}>x!u}Cx!u}'UQ2@!s4%!u}5x!u}/U!u}1!tZ1{!wx;2T!tr<y!trCy!tr'VQ2@!s4%!tr5y!tr/V!wo0p+01@Q1]f~!wr9y!wr0x!wr$}!wr&|fyfwO4f{fz!wr4}O2S2W!uf:W!uf<|!ufC|!uf'XQ2@!s4%!uf5|!uf/X!wX=~!y4>}!tXC}!tX'YQ2@!s4%!tX5}!tX/Y!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01B!wD%p+01Af}f{O4!x2$f~!wJ3!sH$!uX=!sE%!u[A!sJ&!u^%ZQ2@!s7+!ua4!s@,!ud&Z!w<3!tC'B!tCFB!tC'[!t%&B!tC<B!tC/[!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%F!w,,E!sP$p+01@!w3%Dp+01C!w6+!uO'D!uOFE!uO'\!u5&E!uO<E!uO/\!{$4!t%4F!t%']!sg&F!t%<F!t%/]!vP-L!vP&K!vP<F!vP3E!vP'J!vP,I!sP$!v2%!vP$Hp+01G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$!s&$2!s\3J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'N!uz,M!sP$!uB%!uz$Lp+01K!uz%!th-L!th=M!th'g01GEQ1PQ1UO1S2^g00Q@S2_g00QkS2`Q2^!#jE&!s%'2^O1S2aO1S2bO1S2cO1S2dO1S2eO2S2fQ1DQ1I!#Q@,2g!s6$5O1S2hO2S2ig00RCS2jg00RhS2k!tg$`Q2:Q1Dg00SGS2lQ2^Q2gg00SiS2m!sH$gO2S2nQ2eQ2hQ!s:&!sw$oO<S2pg00TCS2q!u`0NO1O2S2rO1!v:':Q2r!xr%qQ!#Kn$s!sA'?O2S2tg01HeS2u!vG$Q!#o$$AQ!}^%M!s3'!s>$S2v!s4'G!xG&LO2O2!#qk$!s+%g00ThS2wQ1JQ1kO2S2x!#Re&JO2S2y!sh'kO2!s?'l!si'S2z!s/'{!sN'!s\$|g00UPS2}g00UlS2~!t,%f1O3pB0000i202HapB0120S30Q2|Q2}!si'l!tq-!sF$1Q!to&KO2S32Q!td,K!td,L!td+33!s/'4!t#&!tO&K!tO,!tI'5!sH'v!tA16Q!w$%S!w$2SO2Q!vu2U!vu6f2Q2mg00VPg00W6!v8'O2Q2yeS37O1S38Q33f5Q!s3%9Q2zg00WWS3:g00X7S3;O1g00XcS3<Q!s3&YCS3=Q1>!s3%aS3>!s3'Z?S3?g00ZcS3@!s;'[NS3Ag00[mS3BQ3Bg00\MS3Cg00\mS3D!#Q\$]XS3E!{$+3Fg00^;S3GQ!s<&hO2S3HO4g00^bS3IO7g00_BQ!t6&Q3CO2S3Jg00_df!up+`VS3Kg00a6S3!v`$FQ!s6$b0f0f2O2Q3LO3dg00b\Q1>Q1Bf1O3O4S3Mi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2if0i247__arith!s<$4i256__sat6!s6$5i26!s6%4!s6$6S3Ni27!s9%2!s9$7i28!s6%3!s6$8!sO%i29!s<%5!s6$9!su':!s<%7!s6$:i2;5cstr0!s5$;i2<4cstr!s4$<O4O2g01IVS3Op,3memg01JZ!um$>g00dBS3Pg00d^!s9%O2S3QQ2^g01K7!#_G$1Sp,2spp,1p!#fC%2dsO6g00fQ!s[%!yy$BO4S3RO4S3SO3g01LC!sC&3SO3!#PS$[p+01T!{1$!~r$O3!#wZ$L`S3!s=$TO1Q1@p,3ROM!s6,g01N7S3Ug01O>S3Vp+01PO1!{f$!sL%3Q1@Q3O!s3$g00NES3W!u''!}n$X!s/$3Q19g00MlS3YQ1FQ1;!v1%f0!zq$nOS3ZQ1:O1S3[O3O1S3\Q!sP++01Vf1O1Q!sB%!|z%i2=1x!}n$=!#A</V!#:n%U!#:n;P!#:n2O!#:n&T!#:n+!vE$Pp+01N!#:n$Rp+01QO6f0Q!vP%V!vP2W!s6$Q3UQ!vF%S!vF%X!sB%!vF-WQ!v3-Q!u_2Y!u_4!uZ1!t?-X!t?2T!t?%Y!sB%!t?-X!t??Z!t?>!vq&Z!vq&Y!vq<T!vq3S!vq'X!vq,Wp!zB'R!vq%!u+$UO6f0!uK,Z!uK2W!uK%\p+01[!uK/[!uK?]!uK@!t,-X!t,%!uU$\!t,/\!t,?^!t,<!vP&^!vP&]!vP<X!vP3W!vP'\!vP,!}l$!yW$V!vP%Zp+01!#_P$!u9+Z!u9%_!tF$!u9/_!u9?a!u9>!sg'`!sg?b!sg:!ux&b!ux&a!ux<\!ux3[!ux'`!ux,!uL$!xk$Z!ux%^p+01!#aH$!ts%b!ts?e!ts:g01PYS3]Q!#PL-bO2S3!#73$!#|\%!u:&e!u:<`O2O2S3_!u=/_O2S3`O3S3a!$,IAp+01dO2S3b!#zy$!s6+c!$#e,Q3a!tG-JQ1Uf0!sU%!vD,c!tZ$!v=$O4S3dO2O7S3e!sj1!#|D03^!tB,!uo$f!#|C,!sV$!#y42p+01a!#y7,Q3a!sB%!s>$4S3g!sA$Z!s>13S3h!s>$!{2$fQ3a!s>&Q!xE%dQ3d!tR$!sm&!#5>$!s$'i2>1zpB012>g01Q7S3i!w`0d!w`<_!w`%j!w`/^O2S3kO3S3l!w`FcO2S3m!vD,c!$/G/Q3l!w]2!vq+!w^,!uK$!{%$]O4S3n!w^%o!sk1!$$|5!v&%2!tJ,a!s`%p!wh-l!wh9`O6S3q!wk-l!wS+`O4S3r!wk'!s>/3S3s!wk,eQ3l!s>+t!wn&cQ3n!tX$!sp+uO2S3vO2S3wO2S3xO2S3yO2S3zO2g00NbS3{Q1UQ2^Q2_Q2`!s2%!#I0%J!#EM%|Q2jQ!#N&0Q2l!v#$J!#Md%1JO2S3}!#N9$Q2nO<Q!#Me1`O1O2S3~O1S4!#P|':Q3~!s>$41Q2sQ2t!#IQ%_!#M;$4!#IT,_!#IT4a!#IT5S43Q2xQ2{Q30Q31Q32Q34Q35Q!#JU'e!t&&4!t&,e!t&5g!t&85Q38Q33Q39Q2zQ3:Q3;O1Q!#I{%Q!#Iv%Q!#Iq%Q3?!#HW+AQ3B!s%$CQ3DQ1>!#I8%!vV$46Q3GQ3FO4Q3IO7Q3JQ3M!#H1$!#G}$!#Gt%3|f!#FC$!#GO$!#Ft$!#Gk$7!#G>-!#G4-!#G&$!#Fy$!#Fq&!xY&!#TO$2eO1S47!xa%!#Sw%h!#yQ$48O1S49O2S4:!xq9!x]'Q47Q49!xz&!sX%;O<Q40Q!xG+42Q!wa>44Q!v{pFQ!#M;'!t]%<!v{C4:!v{iO4g00c;S4=Q3PQ3QQ1Ug00e>!#JK?S4>Q3RO4!sY&2^Q!s7&S4?O2g01QRS4@Q1N!{#&!#5n:3bQ3cQ3_Q3`p+01W!};3a!|{%AO1S4B!};,!s7%CO2S4D!}>0`!|:&E!|:,`!|:5b!|:8F!}>Bf!t&&G!t&,f!t&5h!sL&H!t,3I!}At!vj%O2S4Jg00mhS4KQ4J!yNC1A!wL,!sh'!y`7S4L!ycSS4MQ4BQ!wZ+4EQ!vt>4GQ!v31p-0!uT$!v91g00jYS4NQ1>f!uc$OQ!#WQ+k7S4P!vH7g00oTS4Q!vd9!v{FBO2S4RQ3Gg00mES4!#<r$3O2S4T!w%&g0108S4U!ss7f3O6S4VO7Q3ZQ3B!x@C4RQ4KQ!t$+S4WO8!x0;i2?4__x1pB012?i2@4__p!s4%@!va&1!$3F%f0O2f!#dI%1B!v]%X!#F1,?!s+$@f0Q1t!}[+f|O3!x}5!xzS!xwB!#_k%IQ17O1S4YO2S4Z!#_s+4Y!#_s+HQ1J!s7$S4[!#_~'4\!s/']!#_~/4Y!#_~34^!#aI/!sk,!#`-%4_!~K6!}}'`!~K,h!~K5j!#3O7a!{;,4\f8!#_|$4b!{H,!#ZK&g1S4cQ3;g00gQS4dg00h=S4e!sD%hfS4f!sR$UO2S4gQ!s?$Q!s:&!$T<%2S4h!s9'QO2S4iO3S4jO3S4kg00iOS4lO2!|b'O3S4m!|g/;S4n!s{$!s+$!#43%f2Q!|}%!{T$oO4f!#4N'O4S4p!#4S'!}19!{PB!|W%2!#4j'qg01RaS4rg00o1S4s!sL$6!sO-!#j}'4tO2S4uO3S4v!#5='!|m&!tZ:!~`:!}k:5O6S4w!u7@g00l?S4x!tt$TQ4vO3S4yQ4Kg01SHS4z!u5&11Q1j!w8%{!tz&O7S4|!~nJ!t-+!v,%JQ4qO3O3S4}Q4KQ!t4,8O3S4~!#3=&50O8!#3?<!#37&A4__x2!s4$Ai2B4__x!sB%B!#3K0!s%%FQ1>f!#|>&2O2S5!#{K$f!#Ef$_!sB+3O2S5!sG$3!$=1&5!sJ'2!sJ$!#9e$f3!sB%5!}A1!#4B0A!s+$B!#4N+q!$%>+!#L='22O2!#4e+fp+01@O!#4F$4i2C!#e+$!#4\$C!#4zWCi2D!sl%!sB%D!s+$!#58H!#;1B!w+,!~b&1Sk!~A'gQ4iO3Q4d!s7'iQ4gO3Q4!vu$!~+,!#>}'!}|&!}l$!v{$6!}j057!}jC!|6;W!|9;4O6S58!}7\!#;TFq!~B'4w!#<6Q!|L26!|L'59!}A'!|5D!|,%!{w%i2E4__p!|A%ES5:!x,0!#{l&f0O2S5;f!#|$-!wS%<f4!#<r&!{s%!|5%=!{dB@!s+$ES5>f0Q!$%g$k!$Ie-Q1w!s:&!#V1%fxp+01g!{i'!{YX!#CQ&5?Q3]Q2kQ1U!s+$!$Gn$!#Xc6a!~,%@Q2:f0O1O2S5A!~9$i2F1n!vR$FS5B!|=B4ZQ4]Q4^Q!#<}14`Q!#<?0Q!#<8&!#4U/!|R$!|?-!#;t%g01TWS5C!s1%U@!sT$JO2S5DQ4hO3!|v$S5E!|j&!|h<!|^$!|s&of3!|i,O4S5F!|k[w!#8SP!#;Z'nO2S5GO3O3!{T$!#9V+!#;Tp6O6S5H!trBqQ3GQ5G!tQ5!uQF59Q46!u;&~!}PW!#:O&!}N&I!y+31@f!$Oi%f0Q5!|A$!#6@$1@f5Q1Df2!#:T$J!}U&_Q5=!y6&K!#:<K!}\'L!$,k&p+01nO2Q1v!}d,!s:$!}_,{p+01jO7!}_-!#:@Y!s+$!#:6/S5MQ2;Q1:Q3`O2S5Ng01UiS5O!#gq,5PO6S5Q!~A/g011dS5R!~I'!$Vd-!#P>&!#a}&e!#dw$Q5@!vW%5A!$WP,O!#5~$F!#;fS!w},!~18fQ1>Q2bO2S5S!s:&!~7$Q5DQ4gO3S5T!~,&U!~,&S5V!sl3!sa+!su&aO2S5W!su4!sC%^O2S5XO3Q4hO3S5YO3S5ZO3S5[!#341!#<x4!#<~,4O2S5\f2!#<~-]!#3U'!#HB&3!sT&5O2S5^!#3_$_!#3_Ag00k[S5`!#<PU!#3a:iO2S5aO3S5b!}O&!s>%!#HR%2S5c!#HH'!~?FcQ!sn+!#R:'5d!#4WD!#3zB4rQ5b!#Iy`!#?-F!ur%!x/$e!umH5eQ3GQ5a!#Ih+5f!tn+!woX}!#@_+5c!wu,5e!#@_$g!wTOg!#6m+!wT,hO7O8S5i!#6wPi2G4__x4!s4$Gi2H4__x5!s4$HQ!~#2!#3Z&f0!#JH%!vo$jO2!#Aa$!#J?%5jO2S5k!#A|$lO2!#K@%!#JX$J!{~%mO!$?q+f5O2Q1Df5f6!#?g$n!t7,3!#K5-4!sE%oQ1_f5!st&!sY&p!#8F+pQ1JO!#8]%q!#8G3!#8M<G!s+$Hf0!#8:0i!#A_,!#64&mO2S5r!#Kw+9fa!#6K$!#81$4!#87RQ5NQ5PO6O@i2I3Ap!ws%IQ3iQ3oQ3zg01W9S5!yI$!tS$Q3nO2S5t!s1$e!ws$>g01WU!#f#%d!u'+p!#sn/!#{e$p+01R!#jA_!#8%9g01XiS5u!s1%YR!s-%Z3!#3y'vQ!#7+$j!#C,<!#BcD!#3YFG!#VTaW!t4BT!#Ac:!sw`!#M?'!#AtR!}\-!#U<$f2O3S5wQ1@Q4XQ1Df!#T[%Q1@Q5<Q5J!#AHB!{m/Q5rp+01jf!yU$fO5!{L-!#b3[!z<]!#h+8Q!#gu+!#RyU!#f^-!#f1>!wA-@S5x!#e|+5;f1O2Q!#ek6S5yf0Q1w!#Dc+w!#enh!va@!#NE:!#dD$!#y[$S5z!#Fg+g!#dD4i!sL&{!#dG15|!#O-7!~u;Q5T!~Q7S5}!x',p!~Tf4u!~TK!#`KI59!#L@/S5~!#LCW!v8/5wQ!#_2$5=!#K^KS60f0!#KK/!#^w+0O2S61!yq,afz!#V4/!#KSk!#8~e!y+3u!s+$v!#Tn+!#8b;7!y4aT!y4$!#6[&S62!xm+62!x>IQ!#6\-0f1O3Q5w!w|5f0Q5{Q4H!#>L$!~CfO<Q3^g01ZQ!$2R763O6Q3iQ3pQ3yQ3{Q2^Q2a!$&D+2aO!$&<&!y@%4!$&+A2aQ20!$Vf&!sX$5!$&+~!$&+N!t]%6!~A+!#{\964!$-%paQ!$,y'0!$'X$67!vc:!vZ$65!$,i%!$,^~!$,^D66Q3GQ!$,SD67!$,SjQ4=Q4?!$+v&a!$+v&O2Q!$+n-!$>e33f!$+d+O!#kP^!vNa46Q4KQ4!yuD1A!u1$J!$&I8!vVS!uf`5xQ!#?@$|!vu+ft!#~0~!#~0%!#f_TQ!#;E+}!#ef=!#Y=2oO4!#ex0!#>bf!#XT&4tO1O2S68!#8d'9!#JKZ!#f|S68O3O3S6:!#ft:!#?OXQ!#>f$y!$tS+Q61!y2,^fw!#>Yy5?Q!#ba0!#To'!%8g1Q3m!#bM3V!#bMr!#?P5!#bE35WO3Q5Y!#k@$lO2!sX&5V!#aA=!#`z,!zi16!#a$%6O2S6;!zs$!#a/$!znC!#\695d!#8&A!yN$!#`N'!#FnD!{AE!#]sa!#GO$!#]Z+!#\z$!{&VG!s+$Hi2J4__x6!s4$J!xO65RQ5l!#m#+m!#\q$!#\Z+f6O3Q!#\705jO2S6<Q5pO2Q!#[`V!s+$Jf0!|m-!#[pCkO2!}7,9fY!#DG$!|d%4!|pAi2K7__sat1!#9_$K!}%1!#[x+L3Ap!sr%LQ3iQ3qQ3x!#D:&c!#D:,cO!$GP,4tO1S6=O2S6>!#DBBcQ6=!#DB%!sX%?!#DB~!#DBN!t]%@!#@sC>!#DBpc!#DB'6=!#DB%A!vc:!vZ$6?!#DB~!#DBL@!#DBIA!#DBxc!#DB+g01[g!#DD+!$[S7!#DF+K!$W<$!sS?O6e!#B'g26!t/+fl!#B'g23e!#B/w!#^>lV!#@NI!#NF%4O2O3S6B!#@K:!zBAB!#~c1!#_PF!#_M'f1!#8B'24O2S6C!#~F'!$9x%24O2!$C`2!$F[+23!xL,o!xL0!#ACl!#A-%!t5&g01]8O2S6D!td$eQ5?!#_I%3_O2e!#Ak+5BQ5M!sc&3_Q2:!%,u$6EO2S6F!sc'!#8D$!#BI56D!#B3/X!#B3o!#B,'5Z!#Ad-!#B>+WQ!#}A+6G!#Az-S6H!#|@7!$E8+5\O4f1Q4oO4S6I!#AiY!{#GqQ4v!#v31!zjHq!#BFK!#z?\!#|{I5cQ3G!#cn+!#JP-!v6V!uV&!v<+!#z1'cO3S6JO3S6K!teH!si%6K!#z44!$1}WGQ!#Cq11AQ53f0!{E%6Cf!%9K+CQ1Df3!#xh$!#Cs+2!~e%6<!#xd'6<!#Tb$2O2!#eJGG!#xU>!#3H&9!#CT$!#Mj-!~{;Ki2M!#CT%!ux%M!#3:/!}z+3_!u[&F!}z0!~X+O>i2N3Ap!t6%NQ3iQ3rQ3w!#Cv&eQ2_Q2fQ2iQ2p!#?PTN!s}$!#AJWe!#^f+h!#AJ%L!#AJ9!%:&$o!#AJ~!#AJK3H!#AJIL!#AJxe!#^f,3]Q1=Q2HQ1=!$t5/fQ1^Q5@O!$sr,`O2S6MO3!%`n-!%~u70O2S6N!%tJ%!s3$OO7i2O1!%;-$OQ5s!%GZ+aO1!tJ+!tG%!t,=6NQ6OO7!sl%p+01GQ2HfLO6!se,e!se>2I!$t|%2HO2S6PO7!#a]+f!s^A6PQ5@Q6Mf0!$gK2b!#Zq$QO1S6!~j%BQ2:Q!s7%SO2S6T!yz&!#u\$!$q=$S6UQ!#u\'a!#u\4c!$Zz66V!z`<5zQ5|Q!$dcTQ6RQ!to+6UQ!t1D!#F>7J!v[,fh!#F?g!teA!#y^@!#y8%6W!w$,i!w$5k!w$8X!#b&>!~S3!$R7[58!#`LJqO3S6YQ3G!#`A80!$PWN!$PC-f!$cg$_f0f!z}$Z!#FR2!$4q,!#X3$!#F^7A!#Fd+FQ2I!xu-kO4!xu-!#Fhl!zn`:Q!$R+,l!$R+5!%%7+fyp+01h!$R+f!$R%JbO2O2S6[!$R%+6\!w=&012F!{zZ6WQ!{<7Q5IQ!$JS0oO!$JS4o!v-,|!|C$!$JSx!$JP%6MO2S6]Q!$JK'`O2S6^!#KB7!%sm0!$JD+2I!zl$6[!#@b%\!sM,!#K_,!y\S!#a@1!#J~,!$GMC!#eG[Y!#eG:5i!#ciZ!u>3!#cX'6Z!#cQ&!$@n&4O2S6_Q1Df4f5!#Fh,55Q1_f4Q5mO2S6`!#Fk+`!#FkQ!#cf$!#Fq2j!{~,!#3U/:p+01f!z<0!#Fc%!s+$Mi2P!#Fi%!v#%Pi2Q!s7&!#:,$Qi2R!s7&!se%R!z?06]Q6^!#ca$S2Zi!s<$S!#@0+fLO6Q3gei2T3Ap!{F%TQ3iQ3sQ3v!#G/&d!#d#,d!#d#-1iO1S6aO2S6b!#d#BdQ6a!#d#&!sX$c!#d#~!#d#O!t]$d!#F4Cb!#d#pd!#d#+a!#I[%e!vc:!vZ$6c!#d#~!#d#Ld!#I[Ie!#I[xd!$%C8!&+[,!#Fd14C!x_$P!$G#$^@!%Q>$1^`!#::$1Q1BO4i2U1ipB012U!#dY+CQ!%&Y`!#Dw+C!tn,!#Dwi!$#=|!s%%!#]+2XQ4kO!$fNA!${63!$ZT-of5!$#e+!s2/!#]H$!sQ/!sm05Q5^!sW1f5!sO05\!t$=O!$$ua!$WW-hQ12!$$x$1O2S6f!{g&S6g!#]aB!#_7H6fO3Q4r!s7'!$}?&48O1O2!$&J,!s6$O3S6h!tP+i!$&LZ!$hq87O6S6j!#IAI6hO3S6k!$&\;0!#zZ^!#IW3!#@8'_!%p}'f2!$W[$_!#]R$S6l!$|8$7!#Ij%!sA$!#>'&!#J++5o!$Cz6!#zWH@f0Q29!%oM%oO1Q2!%oK6oO!%rV%!~Y+RfVfk!#zP/!$+f~!$+f'!#5r,!#E#+6SO!$+l1!&<3,!$+mm!#3U7!$g1%cO2S6mQ5[!$+h0!sM+6m!#j&+!$+{=!~f+!#3y06;f8!~w-8!#3yK8!$,Z%8O2!s^1f3!s\1!sL$7O2!sJ0!#4/Q!#GmZk!$-6R!#4UC!#3M,!$c?$!}l`Ji2V4__x!#]l$Vi2W4__x8!s4$WQ!y>;!$,b01_!$bg&!#I=&AQ1B!&c3$!~\'3!&cw$_f7!wv$!$cQ,6O2Q1Df6f7O!#iH/4!#U[-!~u&_f6Q1aO2S6n!#Iq+n!#Iq$4!#Iq5!$-eO!s+$V!s+$Wf0!#3=%j!#3='!#j::!#3U1j!#3U39fMfQp+01eO<!w^$4!#3&9!#Jk%!s+$P!#3<0!$-y&Q3hei2X3Ap!#3{$XQ3iQ3tQ3ug01`:!t4$p!%Zc$jQ3kp+01`f}!#E]_!#W]0j!#W]5!#ML+f!s6$f!#W]y3_!#WB'!#W?-!$ZsX!#Z>1!#W?<mO!#W?4m!uh,z!x}$!#W?~Q3kO2S6o!#W?+^O2S6p!#W?0g01a[S6q!%hR%aO1!vN-!~h%!}B%!}-$3_!#sb$Df0Q6FO2O2g01b!%a-$f1g01dBS6!%]0$AQ5@!#`4$sQ1Df1Q1_Q5@Q!#}<$tO2S6uO2Q1@Q!sF11JO2S6v!#\C$wg01diS6xQ6sQ6u!sQ3>f!%EF$=Q1JO1S6yO2S6z!tb$eRS6{Q6sO1Q2j!#4/&D!sY0D!s=&6{!$f4$0O2O1i2Y1y!sH$Y!sN%S6|f1f1!#R:$f1O2Q6tQ6zg01f0!#5;6_!t20!s19_!sS&!sz$g01fV!s7%g01g9Q1_!t[&4O2i2Z1m!s]$Z!wQ&5@Q5@!#Sp%5@O2Q6EQ6yg01g!xB%!tW'2:Q2:!tO:2k!$Vv&!{}&!sI'UQ1JQ3}O<OBS6}O<O6f0O4Q6w!#mU2c!#GL$~O1S7!%`7,6!%`7$7!%`70!%UQ$S72!|',b!#iP4d!#iP67!#3x=!#L[0!%4M&!%-M3!#@+&6G!#Ld5!%445O3S74!#?i7!#?u1!$MF,f4!s2<!#?b01Q56!#>uF!$%UW!#Jx-5O2S75!%$936O2S76!u[%7!$&+T!t0$77Q46O3O!$'q~!$'q$76!tkH76!%##1!$'qB5H!s@;6j!s@;!#Mc98O6!sX<!unV75!w[[5Q5b!w[/!t~:9O6O7!s$&!#D0Z!%8J%i2[4__p!sR%[i2\4__p!%$k$\!}B<!#8h%=!#9=+5K!#fA&!#f7&!%5>%Rf6Q5Rf7Q5Rf8Q5!&]=$A!sF%Q1D!#O`%Q5!%sh%f9!s-%!#fFM!%9=%!s+$[!s+$\f0!t8+!$Jl+=!t?%=Q1{!#EB'!sH%~!sH321!sH2X!sH4!#Ej%!sE$!#Ct+!t2,!#O8-!#DS1nO!&Co'!s$'!t6'O!tz4s!sE,p,1S!s@-o!s_-3X!s?,!&1g'2FR!vi&!#@C/!#@[+f=f;!#@O$!#?k$!#C9_i2]3Hx!#b,$]O3i2^2Hx!y^$^!#:7%!#@,'`O1Q3jQ6EO3eQ6oQ6pO6!%&=h1>Q!%ZE+!#83&6!#PW?4!$<?$!#8>-!$_&O!#\IhT!#\I2q!$9L$7!$_U&!$D\H4TQ4KQ!s[+!$9Bc1C!#O'+1!%NJ$_!%D%$O3Q1Af2Q6l!$8nK!#Mj$k!#Z%:k!{}%fNfR!#Jat9!#FL'g01hBS79Q18f0O2S7:!|G$Q7:!#Eg%2:f1!}T'!&-</g!&-<9!vV$F!t2,3_Q!s{-!#H/$f2f1fCf1Q!#G~,Q!tS%1O2S7;O2S7<!sY$;Q6tO2S7!&1r%!s<,!#Gu$7>Q6xQ7<Q7=!sB-zO2Q6{Q7<!#GQ?6|Q7;Q7;!#Dg%7;!#G/&Q!#DV,7>Q70Q!#D+'72Q!#CFN!yU0!#Ba,!$F$D!#?HWy!$EH/!sSBq!#<X+4y!#A5~!#A5-!%&C,!sS@uQ3G!#[r8!tIWT!v6[TQ6J!v6-!#3Hd!#:w$_f0!%ZZ$7?!%pe$!#Og%7?!&Mi%O!#>{/!%6:'1A!#3u$Q1Df3Q5kO!$EeK!#;;%!#;2&!|{&!|c$!#Tl&!#;C%!#3se!s+$]O!#ej&!#;8'!#:z$O;Q!&::$!&:,+F!s5$b!&l}0!$#w-!s=-!s]$!&d5<a!&`G64C!#6m%aO!&\y:!s@%!&ZY$4CO!#?t,!u<&>f|Q5tQ!%%j$ue!#dY$!s$'!s@+!&>^$!&3k&!&3^16ei2_3HGR!sw$_i2`3_H!t+%`!#R~$n20110!s#$12!s/&i2a1!#c#$ai2b3_H!%wJ$b!sX=!sS'c3_H!s3%c!sSEd2_!t4%d!sR?2!sR$e2M!#x`$ei2f3Hol!s_$fi2g3Hao!s3$g!sl+0!t@;h4Eout!s4$h!sTEi3Ei!%a<$i!sSEj2Lh!s2$j!uoEk2Lp!s2$k!sREl2Lw!s2$l!vCEm3HIN!sS$mi2n4HOUT!s4$n!u5Eo5Hstr!#Xs$o!tdEp3HP!#3t$p!sSEq3HHD!s3$q!sSEr3HPV!s3$r!sSEs2HW!s2$s!sREt2HS!s2$t!sREu3Hs!wh%u!w<Ev2HC!sR$vi2w2HM!s2$w!w9Ex2Z!zw%x!sRC!s+$S!sxEy2Zs!s2$y!sREz2C!zn%z!sRE{2C!v+%{!vYE|2C!zn%|!vXE}2Ev!sR$}i2~2H!$,2$~i302HRpB0130i312v'!s2$1i321!sU$3!#4o$Ui332s!~+$33i342hd!s2$4i352p!sP%5i361!t^$3!$wB$Zi372m1!s8$7o").
Qed.

Lemma RZ_st_head : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) w pv (arr_set hd i v') st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKit6a ()) [] "#'[Up%1p%2p%3p%4p%5p%6p%7p'2p'3g012[S10g013>S11g006FS12Q!s%1g006kS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g013\Q10Q11Q15!sE%:O1S1;pB1000S1<Q1<g014>S1=Q!s%$g015Lg0!sD$>Q!s%$g016dS1?f8f7f6f5f4f3O6g004TS1@g004oS1Ag0085S1Bf3O2S1Cg0090S1Df3g00>WS1Ep,2dsO1O2O2g00aVS1F!t'%8>S1Gf2g005KS1Hg005hS1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q1@g018^S1Mg019aS1Nf;g009LS1Op,1pO1!sz$3O1g00PaS1Pg00PBS1Q!s8$KAS1RQ1>f:O2g01;5S1S!s5&O7Q1@Q1MQ!sy&<KS1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5=QS1V!sh-!s['8!s[+8!s[&g01<GS1W!s`'B`S1X!s`%p,2zpp,1Sf7!uu'=RS1Y!sQ$!sC$f7O4!s?%>[S1Z!s<,3!s<%@7S1[f<f;f7O3g01AUS1\!vs'O4O2!s$,Q1?f=g01C0S1]f<g01D2S1^g008SS1_Q!uE'g00:TS1`Q1Jf7O2S1aO2O1g01E6S1bQ1Uf6!x/$;f:g01F3S1c!vB$f7f5O4f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?f>Q!xr%=f;f9O4f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$CfB!wj&Af?f=O4f@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$GfF!vf&EfCfAO4fD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$KfJ!ui&IfGfEO4fH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$OfN!u0&MfKfIO4fL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$SfR!t_&QfOfMO4fP!t_%[fVfUfQ!t1%U!t>$RO4g0030!tQ$@Q1Ap,1Kp,2spO2!s4$2spQ1H!}g$Ig007PS1hQ!s%0!#Bh%iO1!s/%jO1S1kO2S1lO2O2S1m!t'+Q1Bp,1S!t%$Q1_p,1SQ!#CV%!s%+h!s+1h!s2'!t5&nO1S1o!t:%!s$22S1pQ!tC'q!tC'DQ1B!#>_'O2S1r!tK%!#>s,`Q1Jg00;1S1s!#Ec'S1tO2S1u!sx$S1vO2S1w!u@/!#9h'O2S1x!s{'!#9|'!sd$y!sd&zO2S1{!sd1V!sd,|!sd'!xK0Q!#GA/!sp&}O2S1~!sp/g00@4S20!su'!sr&!s7'Q1`g00AA!sq&!w6$4O1S2!s|$S22!vQ'23!tn1X!tn+24!tn'!s:&!w{4i!wM,S25O2S26!t~%27O2S28!t~2CfS29!|&$!t-%:!u&'!s;'Q1_g00DlS2;g00ELS2<Q1>g00ElS2=g00GGS2>!v<'!sj$?O1S2@g00H_S2AQ!sD-S2BO2S2C!vb'2DO2S2E!t_/J<S2F!t_-G!yN$_Q!s;+!#:J$g00LSS2H!t+1IO2S2J!t++KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2S!~W&mQ2SQ1?fZQ1]fY!~E9T!~E0S!~E$XfW!~E&VfTfRO4fU!~E%!sw%@Q1qQ2RQ1?f^Q1]f]!t$9X!t$0W!t$$\f[!t$&ZfXfVO4fY!t$%!sw%@Q1wQ2QQ1?fbQ1]fa!t$9\!t$0[!t$$`f_!t$&^f\fZO4f]!t$%!sw%@Q1{Q2PQ1?ffQ1]fe!t$9`!t$0_!t$$dfc!t$&bf`f^O4fa!t$%!sw%@Q1~Q2OQ1?fjQ1]fi!t$9d!t$0c!t$$hfg!t$&ffdfbO4fe!t$%!sw%@Q23Q2NQ1?fnQ1]fm!t$9h!t$0g!t$$lfk!t$&jfhffO4fi!t$$!sw&@Q28Q2MQ1?frQ1]fq!t$9l!t$0k!t$$pfo!t$&nflfjO4fm!t$%!sw%@Q2EQ2LQ1?fvQ1]fu!t$9p!t$0o!t$$tfs!t$&rfpfnO4fq!t$%EQ2LfQQ1\fwfvfuft!#=B%FQ1>!#Cp%xO2Q1t!#;S%!s>-wO2Q!#6x+!sE4vO2!#5a,!sE+=Q2HfuO1Q2I!sZ0_Q2;Q2<Q1>Q2=fuO1O2O1S2TQ2A!s4%Q2!#C>&AQ1B!s=,1AQ2@Q2!|z%!s$&Q1?f{Q1]fz!vA9u!vA0t!vA$yfx!vA&wfufsO4fv!yG%!uJ-zO2S2U!v+22U!u}?y!u}>x!u}Cx!u}'VQ2A!s4%!u}5x!u}/V!u}1!tZ1{!wx;2U!tr<y!trCy!tr'WQ2A!s4%!tr5y!tr/W!wo0p+01@Q1]f~!wr9y!wr0x!wr$}f|!wr&{fyfwO4fz!wr4}O2S2X!uf:X!uf<|!ufC|!uf'YQ2A!s4%!uf5|!uf/Y!wX=~!y4>}!tXC}!tX'ZQ2A!s4%!tX5}!tX/Z!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01Bp+01A!wG%!x+$f}f{O4f~!wJ3!sN$!uX=!sE%!u[A!sJ&!u^%[Q2A!s7+!ua4!s@,!ud&[!w<3!tC'B!tCFB!tC'\!t%&B!tC<B!tC/\!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%Fp+01E!w,,Dp!wB'@O4p+01C!w6+!uO'D!uOFE!uO']!u5&E!uO<E!uO/]!{$4!t%4F!t%'^!sg&F!t%<F!t%/^!vP-L!vP&K!vP<F!vP3E!vP'!sE$I!vP,!v2$!ve$D!vP%G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$O1!vG+!s\-J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'Np+01M!uz,Lp!v7'H!uz%K!uz%!th-L!th=M!th'g01GE!#j&&UO1S2_O1S2`g00Q@S2ag00QkS2bQ2`!sL'!s%$2`O1S2cO1S2dO1S2eO1S2fO2S2gQ1DQ2!#K[$5O1S2hO2S2ig00RCS2jg00RhS2k!tZ$bQ2;Q1Dg00SGS2lQ2`Q21g00SiS2m!sH$1O2S2nQ2fQ2hQ!s:&!sw$oO<S2pg00TCS2q!uS0NO!s\$rO1!v,';Q2r!xe%qQ!#Ka$s!sA'@O2S2tg01HeS2u!w'&L!vV%!}L%M!s3'!s>$S2v!s4'G!x:&LO2O2!#qa$!s+%g00ThS2wQ1JQ1kO2S2x!#RX&JO2S2y!sh'kO2!s?'l!si'S2z!s/'{!sN'!s\$|g00UPS2}g00UlS2~!t,%f1O3pB0000i202HapB0120S30Q2|Q2}!si'l!tq-!sF$1Q!to&KO2S32Q!td,K!td,L!td+33!s/'4!t#&!tO&K!tO,!tI'5!sH'v!tA16Q!w$%S!w$2SO2Q!vu2U!vu6f2Q2mg00VPg00W6!v8'O2Q2yeS37O1S38Q33f5Q!s3%9Q2zg00WWS3:g00X7S3;O1g00XcS3<Q!s3&YCS3=Q1>!s3%aS3>!s3'Z?S3?g00ZcS3@!s;'[NS3Ag00[mS3BQ3Bg00\MS3Cg00\mS3D!#QO$]XS3E!{$+3Fg00^;S3GQ!s<&hO2S3HO4g00^bS3IO7g00_BQ!t6&Q3CO2S3Jg00_df!up+`VS3Kg00a6S3!v`$FQ!s6$b0f0f2O2Q3LO3dg00b\Q1>Q1Bf1O3O4S3Mi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2if0i247__arith!s<$4i256__sat6!s6$5i26!s6%4!s6$6S3Ni27!s9%2!s9$7i28!s6%3!s6$8!sO%i29!s<%5!s6$9!su':!s<%7!s6$:i2;5cstr0!s5$;i2<4cstr!s4$<O4O2g01IVS3Op,3memg01JZ!um$>g00dBS3Pg00d^!s9%O2S3QQ2`g01K7!#_=$1Sp,2spp,1p!#f9%2dsO6g00fQ!s[%!yy$BO4S3RO4S3SO3g01LC!sC&3SO3O3flQ1[p+01T!{1$!~r$O3!#wP$L`S3!s=$TO1Q1@p,3ROM!s6,g01N7S3Ug01O>S3Vp+01PO1!{f$!sL%3Q1@Q3O!s3$g00NES3W!u''!}n$X!s/$3Q19g00MlS3YQ1FQ1;!v1%f0!zq$nOS3ZQ1:O1S3[O3O1S3\Q!sP++01Vf1O1Q!sB%!|z%i2=1x!}n$=!#A//V!#:a%U!#:a;P!#:a2O!#:a&!v?%!#:a+R!sU$p+01N!#:a$QO6f0Q!vP%V!vP2W!s6$Q3UQ!vF%S!vF%X!sB%!vF-WQ!v3-Q!u_2Y!u_4!uZ1!t?-X!t?2T!t?%Y!sB%!t?-X!t??Z!t?>!vq&Z!vq&Y!vq<T!vq3S!vq'!uu%!vq,!tx%p+01R!vq%UO6f0!uK,Z!uK2W!uK%\p+01[!uK/[!uK?]!uK@!t,-X!t,%!uU$\!t,/\!t,?^!t,<!vP&^!vP&]!vP<X!vP3W!vP'!ua%!vP,Zp!ve'V!vP%!#_C$!u9+Z!u9%_!tF$!u9/_!u9?a!u9>!sg'`!sg?b!sg:!ux&b!ux&a!ux<\!ux3[!ux'`!u4%!ux+^p!v5'Z!ux%!#a;$!ts%b!ts?e!ts:g01PYS3]Q!#P?-aO2S3!#73$!#|R%!u:&e!u:<`O2O2S3_!u=/_O2S3`O3S3a!$,?Ap+01dO2S3b!#zo$!s6+c!$#[,Q3a!$$:7p+01cO2S3d!sc,!s6$e!sc3V!sc/f0!sU%!v|,bp!w9'^O4S3fO2O7S3g!sj$W!sj'!#y72!vN%!#y:+Q3a!sB%!s>$4S3h!sA$Z!s>13S3i!s>$[p+01fQ3a!s>&Q!xM%d!u;$Q3f!sm&!#5K$!s$'i2>1zpB012>g01Q7S3j!wm0d!wm<_!wm%k!wm/^O2S3lO3S3m!wm=3dQ!vn2m!wS<bO2!wP,b!vd%n!s`1!wP0Q3^!wQ3!v,$!~#$]O4S3o!sk%p!wQ-m!wQ9`O6S3q!wT-m!w<+`O4S3r!wT'!s>/3S3s!wT,eQ3m!s>+t!wW&c!uB$Q3o!sp+uO2S3vO2S3wO2S3xO2S3yO2S3zO2g00NbS3{Q1UQ2`Q2aQ2b!s2%!#H~%J!#EC%|Q2jQ!#Mx0Q2l!vl$J!#MZ%1JO2S3}!#N/$Q2nO<Q!#M[1`O!sr$~O1S4!#Pe';Q3~!s>$41Q2sQ2t!#IG%_!#M1$4!#IJ,_!#IJ4a!#IJ5S43Q2xQ2{Q30Q31Q32Q34Q35Q!#JK'e!t&&4!t&,e!t&5g!t&85Q38Q33Q39Q2zQ3:Q3;O1Q!#Iq%Q!#Il%Q!#Ig%Q3?!#HM+AQ3B!s%$CQ3DQ1>!#I-%!vV$46Q3GQ3FO4Q3IO7Q3JQ3M!#H#$!#Gs$!#Gj%3|f!#F9$!#GE$!#Fj$!#Ga$7!#G4-!#G&-!#Fx$!#Fo$!#Fg&!xY&!#T0$2fO1S47!xa%!#Sm%h!#y:$48O1S49O2S4:!xq9!x]'Q47Q49!xz&!sX%;O<Q40Q!xG+42Q!wa>44Q!v{pFQ!#M1'!t]%<!v{C4:!v{iS4=O4g00c;S4>Q3PQ3QQ1Ug00e>!#JD?S4?Q3RO4!sY&2`Q!s7&S4@O2g01QRS4AQ!#ZV$e!#5Z=bQ3cQ3_Q3`p+01W!}>3a!|~%BO1S4C!}>,!s7%DO2S4E!}A0`!|=&F!|=,`!|=5b!|=8G!}ABf!t&&H!t&,f!t&5h!sL&I!t,3J!}Dt!vj%O2S4Kg00mhS4LQ4K!yQC1A!wL,!sh'!yc7S4M!yfSS4NQ4CQ!wZ+4FQ!vt>4HQ!v31p-0!uT$!v91g00jYS4OQ1>f!uc$PQ!#WJ+k7S4Q!vH7g00oTS4R!vd9!v{FBO2S4SQ3Gg00mES4T!s<$3O2S4U!w%&g0108S4V!ss7f3O6S4WO7Q3ZQ3B!x@C4SQ4LQ!t$+S4XO8!x0;i2?4__x1pB012?i2@4__p!s4%@!va&1!$32%f0O2f!#d5%1B!v]%Y!#F&,?!s+$@f0Q1v!}[+f|O3!x}5!xzS!xwB!#_d%IQ17O1S4ZO2S4[!#_l+4Z!#_l+HQ1J!s7$S4\!#_w'4]!s/'^!#_w/4Z!#_w34_!#aB/!sk,!#`#%4`!~K6!}}'a!~K,h!~K5j!#3O7b!{;,4]f8!#_u$4c!{H,!#ZD&g1S4dQ3;g00gQS4eg00h=S4f!sD%hfS4g!sR$UO2S4hQ!s?$Q!s:&!$T'%2S4i!s9'QO2S4jO3S4kO3S4lg00iOS4mO2!|b'O3S4n!|g/;S4o!s{$!|m$2O2S4pf1Q!s;%!#4B%f3Q!sK/!{i$qf3!sE'O4S4rO4O4!#4j'!}H9!{gB!|n%2!#5%'sg01RaS4tg00o1S4u!sL$6!sO'oO2O3S4v!#5D'!|t&!tJ:!~g:!}r:5O6S4w!u#@g00l?S4x!td$UQ4vO3Q4Lg01SHS4y!tz&11Q1j!w<%z!tw&!~oL!t$+!uo%KQ4sO3O3S4{Q4LQ!t1,8O3S4|!#3>'}O8!#3@<!#38&A4__x2!s4$Ai2B4__x!sB%B!#3L0!s%%FQ1>f!#|'&!y9$~O3Q1@f!$<8%!sB+3O2S50O2S51!$<v&5!#4%$_f2!sJ$!#9f$f3!sB%3!}B1!#4C0A!s+$B!#4O+r!$%'+!#M-'22O2!#4f+fp+01@O!#4G$4i2C!#d~$!#4]$C!#4{WCi2D!sl%!sB%D!s+$!#59H!#;2B!w+,!~c&1Sk!~B'hQ4jO3Q4e!s7'jQ4hO3Q4mO2!~,/!#>~'!}X&pf1!}N-5!}JD!{~;X!|%;4O6S55!}#\!#;KFs!~2'4w!#<,Q!|B26!|B'56!}4'!|'D!{{%!{m%i2E4__p!|7%ES57!w{0!#{O&f!{X$8f!#{c-!|5$59f4!#<i&!{i%!|'%:!{ZB@!s+$ES5;f0Q!$%V$k!$Ge-Q1}!s:&!#UI%ftp+01g!{_'!{OX!#CH&5<Q3]Q2kQ1U!s+$!$GQ$!#XF6a!}{%=Q2;f0O1O2S5>!~/$i2F1n!vR$FS5?!|3B4[Q4^Q4_Q!#<t14aQ!#<60Q!#</&!#4K/!|H$!|5-!#;k%g01TWS5@!s1%U@!sT$JO2S5AQ4iO3!|l$S5B!|`&!|^A4rO4S5C!|Y[w!#87P!#;$'nO2S5DO3O3!{B$!#975!#;2g6O6S5E!trBsQ3GQ5D!#:bW56Q46!u;&|!}>W!#:3&!}<&F!xr31@f!#LD$_f0Q4~O!$Ok&Q1@f5Q1Df2!#:8$G!}C&_Q5:!x|$!#9uK!}G'H!$,9&p+01nO2Q1|!}O,!s:$!}J,wp+01jO7!}J-!#9yY!s+$!#9o/S5IQ2<Q1:Q3`O2S5Jg01UiS5K!#gL,5LO6S5M!~+/g011dS5N!~4'!$V2-!#Ox&!#bO&e!#dE$Q5=!vT%5>!$Vv,O!#5i$F!#;GS!wz,!}w;gQ1>Q2cO2S5O!s:&!}}$Q5AQ4hO3S5P!}s&Q!}s&S5R!sl3!sa+!su&!vC$S!su4!sC%!vK$TO3!~w$S5UO3S5VO3S5W!~z2!~|5!s+-!#GR&4!#GL%6O2S5XO4f2!#<~+!#H#6!sS$5O2S5YO4S5Z!#GmCg00k[S5[!#<MU!#3p:!$]B'!$],$5\O1S5]O2S5^O3S5_O3S5`!}v$!sV%!sP&2S5a!#HM'!~fFa!tG4iO2S5b!#59'!#R\'5c!#5<D!#4_B4tQ5_!#J<`!#?YF!u?%4O2S5d!v'H5dQ3GQ5b!#6J'S5e!tn+!xEX{!#A2+!w&/5d!#A2$f!wjOf!#7R+!wT,gO7O8S5h!#7\Pi2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__x6!s4$IQ!~u5!#4S&f0!#Jz%!|1$iO2!#BE$!#Jq,Jf!wC$jO2S5k!#Bj$lO2S5m!#L#%!sL'!}G$nO!$@E+f5O2Q1Df5f6!#@X$o!tD,3!#Kt-4!sE%pQ1_f5Q5nO2S5q!#9B+qQ1JO!#9Y%r!#9F3!#9L<G!s+$H!s+$If0!#LL-!#9I-i!#BY,!#7C&m!#Ld-9fa!#7W$!#91$4!#9=@i2J7__sat1!#a%$J!#9N-Q5JQ5LO6O@i2K3Ap!xJ%KQ3jQ3nQ3zQ3{Q2_!#q5+!s2$!#ZG%I!#3H-s!#qB$5t!#kO9_Q5s!#kF%5sO2!#q?-!#kL~!#kL@E!t]+!#oFG5t!#oFi4=O4Q!#kD'2_!#ji&Q4@O2Q!#jd-!#xk03dQ3e!#jZ+S!#QE^!vYa46Q4LQ46!vQC1A!u1$J!#h?8!vYS!#h9tQ!#h&+!#S7U!#fk-!#f>>!#6%,@S5u!#f1+58f1O2Q!#ex6S5vf0Q1z!xr+fx!#e{~!#e{%!#N[TQ!#C_:5PQ4k!#N,3S5w!#B2E3Q4q!#B$3!s2+!#bU`!#>g$^!#>g`!#OJB!#At%!#a:R56!#MK/S5x!#MNW!#`[5f2O3S5yQ!#`,$5:!#LxKS5zf0Q1x!#_r61O2!z],bf{!#W6/!#LjkQ5<Q!#LE0!#=M'!#5w,`Q1JQ3b!#L13T!#L1{!#KL=!#K8'5SO3Q5U!#Fo$!#JzGOQ1>!#@o${!{f/S5|f1!|:86Q5XO4f3Q5Y!#kZF!#JfohQ5\!#J6$}!#IJ&!#J@+!#IJj}!}aJ!#G|a!}2%!#Gc+!#G'$!}6VG!#Fp$!#Fh<!#F#'f6O3Q!#E\0!#FU$~Q5qO2Q!#E4~!#E4-lO2S60!~%,9f]!#E7M!s+$!#E+;L3Ap!#:V$LQ3jQ3pQ3yg01W9S61!v/$R!{3$oO2S62!s1$g!vX$>g01WU!#A@%d!u'+p!$:6/^p!$GT&N!#Du_1!#:b8g01XiS63!s1%YR!s-%Z3!#Rl&64Q!#VF$k!#b5<!#a}D!{jGD!#:MaX!t4BU!#`}:!sw`!#lG'!#a6R!|;-yQ1@Q4YQ1Df!#sM%Q1@Q59Q5G!#:_Bf0!{a,Q60p+01jfZp+01fO5!{@-!#B%[!z0^5uQ!#Cg$}!#aw+s!#Cgh!td@!#Cg:!$%:$!$>T$S65!#c{+g!$%:4i!sL&6!$%=167!#DPA!#D&9!#:h&2!#C|$!#Cpp!#:H$5\O2S68!#C{~!#;m668O3S69O3S6:!#D?:!#CjXQ!#Bu$!#h\,!#7u+oO2!yk,]fv!#Buy!#6od!#Au163!s+$4!#qg+!#6S;!y0bU!y0$!#4L&S6;!wT+6;!wRI!{;'FQ1>f0f1O3Q5y!#474f0Q66Q4I!#<=$!~=fO<Q3^g01ZQ!$Nc76<O6Q3jQ3qQ3xQ3{Q2`Q2d!$G7+2dO!$G/,5\O1S6=O2S6>!$G#A2dQ6=!#Z_%!sX%?!$G#~!$G#N!t]%@!#W1B6>!$J|pdQ!$Jt&6=!$HS$6A!vc:!vZ$6?!$Jd%!$JY~!$JYD6@Q3GQ!$JND6A!vMi!#^$$4@!#^'&d!#^'&O2g01[g!#^&+!$Zs7!#^++K!$Vs$!sS?O6e!#^Q_!#='&27!t/+fl!#='g24e!#Ypw!#]elW!#:zI!$w6%5O2O3S6B!#X5W!s]&!#~Z+!#^wF!#^t'f1!#m@'25O2S6C!#~='!$9S%25!#~%2!#_='f0Q24!xL,o!xL0!#;bl1!%P?/g01]8O2S6D!td$eQ5!sH%BQ3_O2e!#X%+5?Q5I!sc&3_Q2;!%,:$6EO2S6F!sc'!#Ms$!#X_56D!#XI/X!#XIo!#=C'5V!#=,$!#XK2SQ!#}8+6G!#X8-S6H!#D#A5{!#{s$qO4S6I!#Wj}sQ69!#uE1!zjHs!#M15!#yQr!#|KI5aQ3GQ!#FK'!#Dy-!v6V!uV&!v<'!#yC+aO3S6JO3S6K!teH!si%6K!#yF4!$1tWGQ!z;/!{F%51f0O2S6L!{S$Cf!%8n+CQ1Df3!#w_$!#YE+2!~h%5~!#wb+~!#nK$2O2!#d,GG!#PR-p!#Y51!#3K&9!#Cd$!#H4-!~~;Ji2M!#w4%!u{%M!#3=/!}}+3_!u%%6F!}}0!~[+O>i2N3Ap!t6%NQ3jQ3rQ3w!#Cy&fQ2aQ2gQ2iQ2p!#?STN!s}$!#AMWf!#AM'2h!#AM%M!#AM9!%9Z$o!#AM~!#AMK3H!#AMIM!#AMxf!#AM+Q3]Q1=Q2IQ1=!$sX/fQ1^Q5=O!$s=,`O2S6NO3!%`9-!%~C7!|F$O!%sp%!s3$PO7i2O1!%:^$OQ61!%F}+aO1!tJ+!tG%!t,=6OQ6PO7!sl%p+01GQ2IfLO6!se,e!se>2J!$s|%2IO2S6QO7!#{F+f!s^A6QQ5=Q6Nf0!$g&2b!#`+$RO1S6S!#<X%2;Q!s7%TO2S6U!yz&!#XE$!$pw$S6V!#XE+a!#XE4c!$ZY66W!z`<65Q67Q!$dBTQ6SQ!to+6VQ!t1D!#FA7K!v[,fh!#FBg!teA!#\G@!#[y&X!w$,i!w$5k!w$8Y!#\D>!~S3!$Qw[55!#Z{JsO3S6ZQ3G!$H18}!$P?N!$P'-f!$/}$_f0f!z}$[!#FU2!$3h,!$BI$!#Fa7A!#Fg+GQ2J!xu-kO4!xu-!#Fkl!zn`7Q!$Ql,l!$Ql5l!#]b+!$e>$!$Qlf!$QiJbO2O2S6\!$Qi+6]!w=&012F!{zZ6XQ!{<7Q5FQ!$JP0oO!$JP4o!v-,x!|C$!$JPx!$JM%6NO2S6^Q!$JH'`O2S6_!#KE7!%s80!$JA+2!%JS$6\!#@b%]!sM,!#Kb,!y\S!#DM-1>Q!#K%35|f1Q!$GEE!#G\:5c!#G_AZ!#I&/!#HU-h!#y&Z!uK35NQ5l!vR$[!~Q&!$?r'4O2S6`Q1Df4f5!#Fu,53Q1_f4Q5iO2S6a!#Fx'6a!#FxQ!s+$H!#F~2j!|3,!#3b/:p+01f!zI0!#xg-Mi2P!#Fv%!v#%Pi2Q!s7&!#::$Qi2R!s7&!se%R!zL06^Q6_!#yH$S2Zi!s<$S!#@=+fLO6Q3hei2T3Ap!{S%TQ3jQ3sQ3v!#G<&e!#d7,e!#d7-1iO1S6bO2S6c!#d7BeQ6b!#d7&!sX$d!#d7~!#d7O!t]$e!#FACc!#d7pe!#d7+b!#Ih%f!vc:!vZ$6d!#d7~!#d7Le!#IhIf!#Ihxe!#Ih,!$C9,!&+3,!#Fq14!x_%P!$#l$^@!%P{$1^`!#:G$1Q1BO4i2U1ipB012U!#di+CQ!%&E`!#E++D!tn,!#E+i!$?6|!s%%!#]<2TQ4lO!$fCB!#z52!$6_-qf5!$?=,!s2-!$ZM,!sm75Q5Y!sW1f5!sO05{!t$=O!#uGa!$Vy-hQ5]!#@Y$g!{b&S6h!$6g`!#_B'gO3Q4t!s7'!$[s&48O1O2!tN,!s6%O3S6i!tP+j!#}'Z!$hs87O6S6k!#III6iO3S6l!#iB:!${i$!$7n_@!zX66`!%pP'f2!$VZ$_!#]Z$S6m!${v$7!#Ir%!sA$!#=~&!#J4+5p!$Be6!$81H@f0Q2:!%nx%oO1Q2B!%nv5oO!%r%%!~T+RfVfk!$8#/!$C/~!$C/'!#5m,!#E/+6TO!$C51!&;^,!$C6m!#3P7!$g3%dO2S6nQ5W!#3[&!$$c2n!#j5+!$CDC5{!#3t15Xf8!~r-8!#3tK8!$D8%8O2!s^1!%0j+!s+%!sL$7O2!sJ0!#4&Q!#GhZl!#Gh:!t6:!#4UD!#3M,!$b\$!$B\`i2V4__x!#]t$Vi2W4__x8!s4$WQ!y>;!#I''!$bk$_!$af&!#I8&AQ1B!&ba$!~\'3!&cM$_f7!wv$!$bP,6O2Q1Df6f7O!#iP/4!#Uc-!~u&_f6Q1aO2S6o!#Il+o!#Il$4!#Il5!#34NI!s+$V!s+$Wf0!#3=%j!#3='!#jB:!#3U1j!#3U39fMfQp+01eO<!w^$4!#3&9!#Jf%!s+$P!#3<0!$D[&Q3iei2X3Ap!#3{$XQ3jQ3tQ3ug01`:!t4$p+01dQ3kQ3lp+01`f}!$<u`!#We/j!#We5!#MG+fs!#M:$!#Wex3_!#WJ'!#WG-!$=dX!#ZF1!#WG<mO!#WG4!%[`+fv!x}$!#WG~Q3lO2S6p!#WG+^O2S6q!#WG0g01a[S6r!%h2%aO1!vN-!~h%!}B%!}-$3_f0!}-%0Q6FO2O2g01bdp!%gM$g01dBS6!%\Z$AQ5=!#`<$tQ1Df1Q1_Q5=Q!#}G$uO2S6vO2Q1@Q!sF11JO2S6w!#\K$xg01diS6yQ6tQ6v!sQ3>f!%E,$!s\$1S6zO2S6{!tb$eRS6|Q6tO1Q2j!#4/&D!sY0D!s=&6|!$G$$0O2O1i2Y1y!sH$Y!sN%S6}f1f1!#R5$f1O2Q6uQ6{g01f0!#5;6_!t20!s19_!sS&!sz$g01fV!s7%g01g9Q1_!t[&4O2i2Z1m!s]$Z!wQ&5=Q5!$8|&5=O2Q6EQ6zg01g!xB%!tW'2;Q2;!tO:2k!&->&!{}&!sI'UQ1JQ3}O<OBS6~O<O6f0O4Q6x!#m]2cO1O2S70O1S7!&-Y,7!#a?$72!#mZ/!%U8$S73!|',b!#iX4d!#iX674!#3x<!#LV0!%4=&!s%+!w]0!#?`$6G!#Lb5!%4#5O3S75!$dz=!#?x'4!#>W,!s21!sO&q!s=/!s?/!s+%p!s\0!$Hl,O!#krZ!#ILFT!s+$8O2S76!$\f36O2S77!uz%8!$&YS!t0%78Q46O3O!$+F~!$+F$77!tkH77!tk$!%'$'n!ze%9O!$+VJ5E!s@;6k!s@;!#N=98O6!sXR9!sX>!vXV76!xE[!yD-79O3!xP/!u1::O6O7!s$+!#EIZ!%9e%i2[4__p!sR%[i2\4__p!%%I$\i2]4__p!%%I$]!~i?1@Q6L!#:`$1_Q51!&6w%!#:&%!#g]%!%M'$7:Q5Nf6Q5Nf7Q5Nf8Q5Nf9Q5N!#;#$f3!%%w$Df!$/o$O2f:O!%ts'!#DuK!%:p%!s+$[!s+$\!s+$]f0!t9+!&eK'!&|l$Df=Q22!#Fv'!#G9$X!sH46O!#j6+!#E-+!sF+!#PJ/!#Ee1!|0$!#P:$O!#j}/T!t431y!sE/O!sE4u!sE,p,1S!s@-p!s_-3X!s?,!&2v'2FR!vj&!#Ar$!$T>+!#A|&=f;!#A~$!#A0$!#Dh_i2^3Hx!#cW$^O3i2_2Hx!yf$_!#;f%!#A\'`O1Q3kQ6EO3eQ6pQ6qO6!$dTh1>Q!%[[+!#8u+!%;+@5{!#9v13!#9@N!#]xhU!#]x2s!$;-$7;!#3n'!$F>F4UQ4LQ!s[+!$:|c1C!#PZ+1!%Oi$_!%EZ$O3Q1Af2Q6m!$:MK!#OA$k!#[X:k!|B%fNfR!#L8t9!#G{'g01hBS7<Q18f0O2S7!|G%Q7=!#G>%2;f1!}q'!&/K/g!&/K9!vV$F!t2,3_Q!s{-!#I^$f2f1fCf1Q!#IU,Q!tS%1O2S7>O2S7?!sY$>Q6uO2S7@!~<%!s<,!#IL$7AQ6yQ7?Q7!sB/{O2Q6|Q7?!#I$?6}Q7>Q7!#Ga%Q7>!#H^&Q!#F,,7AQ71Q!#E['73Q!#DuN!yU0!#D5,!$GbD!#<{V!$cC%s!#<{G!%Oa$!$D<%:!#BB~!#BB-!$fZ,!u@@8Q3G!#]I8!tIWU!v6Z4UQ6J!v6-!#3Hd!#:w$_f0!%[y$7B!%q{$!#Q>%7B!#?#+7:!#>W%2f3!sI%3Q5kO!$G6K!#;,2!|m%!}@$!#;7&!#;5%!#3ee!s+$^O!#g3&!#;&'!#:l$O;Q!&;;$!&;-+F!s5$b!&mq13d!&i67!$%S-!s=,!$A<-!&a;34D!#6_%aO!&]m:!s@%!&[M$4D!#@%&!#>b%B012>f|Q62Q!$f&$ue!#ez$!s$'!s@+!&?_$!&4v&!&4i16ei2`3HGR!sw$`i2a3_H!t+%a!#TG$n20110!s#$12!s/&i2b1!#dH$bi2c3_H!%xR$c!sX=!sS'd3_H!s3%d!sSEe2_!t4%e!sR?2!sR$f2M!y7%fi2g3Hol!s_$gi2h3Hao!s3$h!sl+0!t@;i4Eout!s4$i!sTEj3Ei!%bM$j!sSEk2Lh!s2$k!uoEl2Lp!s2$l!sREm2Lw!s2$m!vCEn3HIN!sS$ni2o4HOUT!s4$o!u5Ep5Hstr!#Z<$p!tdEq3HP!#3f$q!sSEr3HHD!s3$r!sSEs3HPV!s3$s!sSEt2HW!s2$t!sREu2HS!s2$u!sREv3Hs!wh%v!w<Ew2HC!sR$wi2x2HM!s2$x!w9Ey2Z!zw%y!sRC!s+$S!sxEz2Zs!s2$z!sRE{2C!zn%{!sRE|2C!v+%|!vYE}2C!zn%}!vXE~2Ev!sR$~i302HipB0130i312HR!s2$1i322v'!s2$2i331!sU$3!#;2$Ui342s!~+$34i352hd!s2$5i362p!sP%6i371!t^$3!#r;$Zi382m1!s8$8o").
Qed.

(* [comment removed for export] *)
Lemma RZ_st_strm : forall m1 m w pv hd st st' (o : Z) (n : nat) v,
  RZ m1 m w pv hd st ->
  zsl_scalars s6a_segs (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) strm zp S st' ->
  cs_input st' = cs_input st -> cs_out_rev st' = cs_out_rev st ->
  Z.of_nat (length (cs_out_rev st')) + cs_avail_out st' = OLEN0 + AV0 -> 0 <= cs_avail_out st' ->
  0 <= o -> o + Z.of_nat n <= 112 ->
  RZ m1 (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) w pv hd st'.
Proof.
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
  split; [apartF 6%nat 7%nat Ap6; unfold zsl_outA6a, cs_output in *; rewrite Eor'; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Zo|].
  split; [eapply RZmisc_eqo; [| exact Eor'];
          apply RZmisc_st; rewrite ?length_Z_to_le_bytes; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply HGR; apply M6; lia]|].
  unfold CST. rewrite Eor' in Esum'. rewrite Ein', Eor'. repeat (split; [first [assumption | lia]|]). lia.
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
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply HFS_d; cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_ins_h : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof. scalar_head (dsl_upd_ins_h s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_block_start : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 v)) (set_block_start s v).
Proof. scalar_head (dsl_upd_block_start s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_match_length : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 160)) (Z_to_le_bytes 4 v)) (set_match_length s v).
Proof. scalar_head (dsl_upd_match_length s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_strstart : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof. scalar_head (dsl_upd_strstart s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_lookahead : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof. scalar_head (dsl_upd_lookahead s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_insert : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5932)) (Z_to_le_bytes 4 v)) (set_insert s v).
Proof. scalar_head (dsl_upd_insert s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
(* zlib 1.4 (mmap-port           ; the     's              ): slid, int at S + 5960 (deflate()'s CLEAR_HASH,
   +0x26f0 `sw zero,0(a0)`) *)
Lemma BR_st_slid : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5960)) (Z_to_le_bytes 4 v)) (set_slid s v).
Proof. scalar_head (dsl_upd_slid s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_prev_length : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 184)) (Z_to_le_bytes 4 v)) (set_prev_length s v).
Proof. scalar_head (dsl_upd_prev_length s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_prev_match : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 164)) (Z_to_le_bytes 4 v)) (set_prev_match s v).
Proof. scalar_head (dsl_upd_prev_match s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_match_available : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 168)) (Z_to_le_bytes 4 v)) (set_match_available s v).
Proof. scalar_head (dsl_upd_match_available s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_sym_next' : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5900)) (Z_to_le_bytes 4 v)) (set_sym_next s v).
Proof. intros m s v HB. apply (BR_st_sym_next s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc Fd mem S p PBL BRH_d HFS_d). exact HB. Qed.
Lemma BR_st_pending' : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (set_pending s v).
Proof. intros m s v HB. apply (BR_st_pending s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc Fd mem S p PBL BRH_d). exact HB. Qed.

Lemma dsR_upd_pending_out : forall m0 S0 p0 s v,
  ds6a_scalars m0 S0 p0 s -> 0 <= S0 -> S0 + ds6_SIZE <= 2 ^ 64 ->
  ds6a_scalars (wbytes m0 (zw (S0 + 32)) (Z_to_le_bytes 8 (p_pending_buf p0 + v))) S0 p0 (set_pending_out s v).
Proof.
  intros m0 S0 p0 s v H HS0 HS1. unfold ds6a_scalars in *.
  pose proof (fields_write_field s6a_segs m0 S0 _ _ ds6_SIZE 4 32 8%nat (p_pending_buf p0 + v) H eq_refl
                ltac:(vm_compute; reflexivity) ds6a_layout_within HS0 HS1) as H'.
  replace (ds6a_vals (set_pending_out s v) p0 S0) with (list_upd (ds6a_vals s p0 S0) 4 (p_pending_buf p0 + v)) by (destruct s; reflexivity).
  exact H'.
Qed.

Lemma BR_st_pending_out : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 32)) (Z_to_le_bytes 8 (PB + v))) (set_pending_out s v).
Proof. scalar_head dsR_upd_pending_out. Qed.

(* [comment removed for export] *)
Lemma BR_st_fc' : forall m s t i v,
  BRm m s -> 0 <= i < tsize t ->
  BRm (wbytes m (zw (S + toff t + 4 * i)) (Z_to_le_bytes 2 v)) (set_tree_fc s t (arr_set (tree_fc s t) i (wrap16 v))).
Proof. intros m s t i v HB Hi. apply (BR_st_fc s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc Fd mem S p PBL BRH_d HFS_d); assumption. Qed.

Lemma BR_st_pb' : forall m s (a i c : Z),
  BRm m s -> a = PB + i -> 0 <= i < PBL ->
  BRm (wbytes m (zw a) (Z_to_le_bytes 1 c)) (set_pending_buf s (arr_set (ds_pending_buf s) i (wrap8 c))).
Proof. intros m s a i c HB Ha Hi. apply (BR_st_pb s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc Fd mem S p PBL BRH_d); assumption. Qed.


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
  zsl_scalars s6a_segs (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) strm zp S st' ->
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
(* [A] the callee hypotheses (tr_flush_bits_run6a, asan_memcpy_run6a) live in D6A/DeflKitA6a's sections *)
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
Local Abbreviation BRm := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc (Fd S p zp ds sp K) mem S p PBL).   (* [comment removed for export] *)
Local Abbreviation Fd := (Fd S p zp ds sp K).
Local Abbreviation GD := (GD S p zp ds sp K FR).
Local Abbreviation GDo := (GDo S p zp ds sp K FR).
Local Abbreviation RZ := (RZ ROM mem S p zp ds sp K FR).
Local Abbreviation RZmisc := (RZmisc ROM mem S p zp ds sp K FR).
Local Abbreviation CST := (CST ds).

Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6a ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Let HKF : 0 <= FR <= K := dsh_K _ _ _ _ _ _ _ _ _ _ _ HH.

Let GDI : forall x, in_franges GD x -> IMG6A_LO <= x < IMG6A_HI -> False := GD_img _ _ _ _ _ _ _ _ _ _ _ HH.
Let GDoI : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> IMG6A_LO <= x < IMG6A_HI -> False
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
  { unfold zsl_outA6a in *. eapply cells_agree_out; [exact Hag | intros x Hx; apply DO; lia | cbn; lia | lia | lia | exact Zo]. }
  split; [| exact HC].
  unfold RZmisc. split; [exact (trees_rod_clear_agree R6a Fc m m' HRC Hag HM)|].
  split; [exact (rom_agree6a ROM Fc m m' HRL HRD Hag ltac:(intros x Hx; exact (GDoI st x (HG x Hx) ltac:(lia))))|].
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

(* [A] call_bits: D6A/DeflKitA6a.call_bits6a *)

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
  /\ cells s6a_segs M' W 1 1 (arr_len (ds_window X)) (arr_get (ds_window X))
  /\ cells s6a_segs M' PV 2 2 (arr_len (ds_prev X)) (arr_get (ds_prev X))
  /\ cells s6a_segs M' HD 2 2 (arr_len (ds_head X)) (arr_get (ds_head X))
  /\ zsl_scalars s6a_segs M' strm zp S st /\ zsl_input s6a_segs M' zp st /\ zsl_outA6a M' zp st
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
  split; [unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split.
  { intros st' Eol'.
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); [ | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply HGR; apply M7; lia].
    eapply RZmisc_mono; [exact HM | lia]. }
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC);
         (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply HGR; apply M7; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(OUTB + olen, Z.of_nat (length bs))] m _ HRL HRD _ _).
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
  pose proof (memcpy_dst_cells6a m (OUTB + olen) (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n)) as Cnew0. fold M0 in Cnew0.
  (* [comment removed for export] *)
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit s6a_segs M0 strm zp S (ds_strm X) l Zs0 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB0 | lia | cbn; lia]).
  assert (HM1 : RZmisc m1 M1 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (zsl_upd_avail_out s6a_segs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : RZmisc m1 M2 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out s6a_segs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : RZmisc m1 M3 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (BR_st_pending_out _ _ _ _ _ _ _ _ _ _ _ HH M3 X (ds_pending_out X + len) HB3) as HB4.
  replace (PB + (ds_pending_out X + len)) with (PB + ds_pending_out X + len) in HB4 by lia. change (wbytes M3 _ _) with M4 in HB4.
  assert (Zs4 : zsl_scalars s6a_segs M4 strm zp S (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)))).
  { apartF 1%nat 6%nat A. apply zsl_scalars_frame; rewrite ?length_Z_to_le_bytes; unfold zsl_SIZE; first [exact Zs3 | lia | cbn; lia]. }
  assert (HM4 : RZmisc m1 M4 st').
  { pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB3) as (_ & _ & _ & _ & _ & MS3 & _ & _).
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM3 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply MS3; unfold ds6_SIZE, dsl_SIZE; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (BR_st_pending' _ _ _ _ _ _ _ _ _ _ _ HH M4 _ (ds_pending X - len) HB4) as HB5. change (wbytes M4 _ _) with M5 in HB5.
  assert (Zs5 : zsl_scalars s6a_segs M5 strm zp S (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)))).
  { apartF 1%nat 6%nat A. apply zsl_scalars_frame; rewrite ?length_Z_to_le_bytes; unfold zsl_SIZE; first [exact Zs4 | lia | cbn; lia]. }
  assert (HM5 : RZmisc m1 M5 st').
  { pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB4) as (_ & _ & _ & _ & _ & MS4 & _ & _).
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM4 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply MS4; unfold ds6_SIZE, dsl_SIZE; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells s6a_segs M0 P (Z.of_nat w) w nn f -> cells s6a_segs M5 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartF 1%nat 2%nat Ap12. apartF 1%nat 3%nat Ap13. apartF 1%nat 4%nat Ap14. apartF 1%nat 8%nat Ap18.
    apartF 2%nat 6%nat Ap26. apartF 3%nat 6%nat Ap36. apartF 4%nat 6%nat Ap46. apartF 6%nat 8%nat Ap68.
    (*                   speed split (proof only): the four cases one sentence each, the same tactic on each *)
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]].
    - cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 5 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc).
    - cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 5 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc).
    - cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 5 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc).
    - cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 5 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof HC as HC'. pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'. pose proof Zi0 as Zi0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'. unfold zsl_input in Zi0'. rewrite Ein in Zi0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw5.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp5.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; left; auto) Ch0') as Ch5.
  pose proof (OTH INP ILEN _ 1%nat ltac:(lia) ltac:(right; right; right; auto) Zi0') as Zi5.
  (* [comment removed for export] *)
  assert (Zo5 : cells s6a_segs M5 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells s6a_segs M0 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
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
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cell_mod s6a_segs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 1%nat 7%nat Ap17. apartF 6%nat 7%nat Ap67.
    do 5 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  (* [comment removed for export] *)
  assert (HD5 : DI m1 M5 (set_pending (set_strm (set_pending_out X (ds_pending_out X + len))
                                         (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len))))
                               (ds_pending X - len))).
  { split; [exact HB5|]. split; [| dsred; exact HS3]. dsred. unfold RZ.
    rewrite Lw, Lp, Lh. split; [exact Cw5|]. split; [exact Cp5|]. split; [exact Ch5|]. split; [exact Zs5|].
    split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi5|].
    split; [unfold zsl_outA6a; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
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
(* [A] call_mc: D6A/DeflKitA6a.call_amc6a (flush_pending calls __asan_memcpy on ASan) *)

(* [comment removed for export] *)
Lemma DI_init : DI mem mem ds.
Proof.
  pose proof (dsh_zr _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsc & Har & Hlens & HwA & HpA & HhA & HbA & Hzs & Hzi & Hzo).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  mappedF 0%nat M0. mappedF 1%nat M1. mappedF 5%nat M5.
  split.
  { apply (BR_init s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc _ mem S p PBL ds Hsc Har Hlens HbA (wf_blen _ HWF)); [exact M1 | exact M5]. }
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
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [apply agree_out_refl|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* [comment removed for export] *)
Lemma top_keep : forall m1 m X a (w : nat) v,
  DI m1 m X -> cell s6a_segs m1 a w v -> sp - FR <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v.
Proof.
  intros m1 m X a w v (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _) Hc Ha0 Ha1.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  apply (cell_agree_out s6a_segs (GDo (ds_strm X)) m1 m a w v HAG); [| lia | lia | exact Hc].
  intros x Hx Hin. exact (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH _ x Hin ltac:(lia) ltac:(lia)).
Qed.

End Glue.
End FXG.
