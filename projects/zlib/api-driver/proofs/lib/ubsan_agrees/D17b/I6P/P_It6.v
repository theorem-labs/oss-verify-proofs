(*                    (P callee kits,          ): I6SF/S_It6 carried to the dsl plain image (Src_zlib_checksum_fuzzer_dsl, AddrP)
   by                  (inflate_table is efl <-> P relocation-only). *)
(* I6SF (       ,           ): the FLUSH side's copy of          , on IK6P (the flush image's table addresses).
   I6S/S_It0 / 3 / 4 / 5 / 6 are shared with the dsl side (I6U/T_It1 .. T_It7), which needs IK6, so they stay on IK6 and
   the flush cone (I6S/S_It7, J6S/Itab6) uses these copies. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.I6P Require Import Base.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK Require Import ZTac ZMem ZCall ZCallL ZArr ZArr4. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.IK6P Require Import IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.I6P Require Import P_It0 P_It1 P_It3.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_It6 () := KReplay.lz_vm "#%i9I4ELinuxProcessSemantics5Riscv7Prelude4tree00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4list!sF?prod!t+?8positive00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees2IK4ZMem3mem!uf;?!s<25State5Model!tD]TSet!s'$!ur25Logic2eq!v4>6option00I45stdpp9bitvector;definitions2bv00K!w_=N02K!vwF!sKH3C!v\P8m_haltedK!uZC2C:!w#U4D17b3I6P5P_It15pregs!so\4IK6P6ISpecs3cty!xaZ5ZStep6zget_l!t[a5IDefs3kT0!v<e03mxA!t]j1!t]hn!t]jA7!t]f5rootAC56Stdlib6ZArith6BinInt1Z2le!|p>Z02!#4D^6mem_wr!u<`:i6p_code_06R_segs!uB<3sub!~JG1!uJ\Arr7mem_arr!tT=add!uhW8ZlibSpec6zmodel6ZIface7arr_get!xyf6work1A!x^@3!t6f4cntA!yN_!w&$u64!w&=mul!w&g8Inftrees7lbase_a!s{p6lext!szr7d!twwd!tw\!xi136cregsNK!#Af@!#6ee35s!#;ZZ!u}3;ItableModel7itm_st!#:5f4tbl!{l[5ZCall5mpost!}e@!vhg4cmem!sngs!sni5spure!#Gy<bool00!{gp=it_not_enough!yks8itm_us!#D[=!uJ%2!#HZ^8realizes!#Cd_4zcfg!shbupd!#3Pfpregs6!sp\!#B$06!wAB1I!~Oe3itc!#Lc3!#L}$3and00!#Bc=t!u^g6N_LENS!sqg7N_CODES!tejWORKI!|df<Inflate!#NB$codetype00K!t&}1!t&~3!#3pf@!#4s&Coverage7it_room!#TG8or!zG>6modulo!xdg:STATE_SIZE!sug9DEXT_ADDR!tkhROM_LO_ALL!v&<4land!#4,hSP!sniG!snjT!snjA0!snj1!snj2!snj3!snj4!snj5!sn\!#<?+;xaddr_facts!teg4ZSEP!tff3EXA!smf2NE!t[gBS!t[g8rt!w/&<!src63FXG5S7IT69spure_st0K!#?K;!#X&_;!#X&%_extC!t176eq_sy!#I[e08tblA!#W~Z!#R|<t_coun!s{q5t_tbl!x8p6ne_powI4!#9r%9micromega:ZM!s1';!#:/$!t:$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Nx<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A1!v}<8B!u#&C!yN@CZ!sT$Checker_sound!#3772eq!t<8!sr-=!sr0C!y|<4findC!uO<negb!#`[<leb!#Xv_<mpost_stab!#iD-!#\i72K!uf@!}&02!xbD5Psatz06!sOK!xj=3nat!sEC1!u2N1!#36?3!sD@!{uF3!#8m78eq_ind_!#j;=pow!t+E7!#W$_8two64_eq!yk`:wb!yh&2!sna!z[%refl!sn`6framed!#Z:aget!sh`9zget_zupd!#;Vo8ty_cases!#=Oo8it_match!#DGfisL!smiD!#VO}2!#C<;in!yQa8zu_opimmK!$'9C1!#9c74True01C!se@4BvWfK!$1-?5Instr5aluop!#iua!#yQ,ERF_i!vq%_!~S$_x3a0!t+mE!t+~ERD!t+7!#I~ZTac;zu_branch_b!#<><prod01!wtG;!ss&cond!wz~_x3a4!wz~!t+p!wz6!#{6=eqb!}u`7alookup!sk`5zco!#3Ma5zrd!$2[]!xpG8!xp~!t+pD!t+~!v88c!v8~!t+p!v86c!#3nS2!vj~3b!#8j~!t+pD!t+7!#8jZMem5zu_sd!vz~3b!#7j~!t+p!vz64!#<f^?zadd_assoc_fold!#Ac@9bv_sign!#J3[!x>$Bstore_ok_of_!$<^$!#N_D4!#U`5;ZifyClasses;rew_iff_rev!#ss<of_nat!sqB5mkrel!#P}8!t0%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#Tw?0!$JKJ>Riscv!sE+8!wr'!#<r_3w6!zd]Arr=!#gL&frame!uAK6BvBase=Z_to_le_bytes!#_;H5!zOE!#aGF6!sJF3!#5q`disj!#^D;6lengthC8!t0U7CatExec6w!vU$!ts_=!$AR%!x+&!sp^<!#34$!soe>!ta'!{E$!#9R~3b!#DL~!t+pD!t+~!v88!#DL~!t+pD!t+~!v87c!#Cr~!t+pD!t+~!v88!#C0~!t+p!v864!#<3_6zu_ja!#R$~3c!#4Z~!t+p!v|68!#{vpinit_!$-5g3kT!$WJe34EXAn!t^j!$fae34BS!t^Y!#j\?extr!$V~qit_base!}3`2w!#^L`4zalu!}q~3c!#<;~!t+p!}q6c!#LP'!#Np%:!s,%_dec;Z_lt_le_dec!#LR16Specif7sum!$Sh$!#ZPS5!wY~3d!#=\~!t+pD!t+7!$%s<t!$&8<6ltb_l!#x@`=mod_small!$e$?8leb_sp!y+4!#Lm+8BoolSpec!$J^>ltb_ge!xv~3d!#@B~!t+pD!t+~!v88!#?V~!t+p!v868!{K`8zu_auip!#Jf~3d!#8c~!t+pD!t+~!v87e!#7B~!t+pD!t+~!v88!#4\~!t+pD!t+~!v88!#4\~!t+pD!t+~!v88!#3n~!t+pD!t+~!v87f!#3n~!t+pD!t+~!v88!#3n~!t+p!v86!#El<6shift!#ZD~3f!#46~!t+pD!t+~!v88!#46~!t+pD!t+~!v8640!#46~!t+pD!t+~!v88!#46~!t+pD!t+~!v88!#3n~!t+pD!t+~!v88!#3n~!t+pD!t+~!v871!#3n~!t+pD!t+~!v88!#3n~!t+pD!t+~!v88!#3n~!t+pD!t+~!v88!#3n~!t+pD!t+~!v872!#3n~!t+pD!t+~!v88!#3n~!t+p!v864".
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Section S7IT6.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 192 zc.

#[local] Abbreviation PR := (pregs p lens_ofs codes pb sp vgp vtp (cty ty)).
#[local] Abbreviation PR6 := (pregs6 lens_ofs p pb sp vgp vtp).
#[local] Abbreviation cA := (arr_get (cntA lf lens_ofs codes)).
#[local] Abbreviation cntAr := (cntA lf lens_ofs codes).
#[local] Abbreviation mx := (mxA lf lens_ofs codes).
#[local] Abbreviation mn := (mnA lf lens_ofs codes).
#[local] Abbreviation rt := (rootA lf lens_ofs codes bits).
#[local] Abbreviation work1Ar := (work1A lf lens_ofs codes wf).
#[local] Abbreviation X := (itm_ctx ty (lensA lf) lens_ofs nx (rootA lf lens_ofs codes bits) (mxA lf lens_ofs codes)).
#[local] Abbreviation CR := (cregsN ty lf lens_ofs codes bits p pb sp vgp vtp).
#[local] Abbreviation CRB := (cregsB ty lf lens_ofs codes bits p pb sp vgp vtp).
#[local] Abbreviation SR := (sregs p).
#[local] Abbreviation CM := (cmem ty lf lens_ofs codes nx wf p sp).
#[local] Abbreviation SM := (smem p sp).
#[local] Abbreviation SP := (spure lf lens_ofs codes nx bits wf).
#[local] Abbreviation st0 := (itm_st0 (mnA lf lens_ofs codes) nx (rootA lf lens_ofs codes bits) (cntA lf lens_ofs codes) (tblA cf) (work1A lf lens_ofs codes wf)).

Ltac xaddr := pose proof (xaddr_facts _ _ _ _ _ _ _ _ _ _ _ _ _ C) as (XS1 & XS2 & XA1 & XA2 & XB1 & XB2 & XN).

(* [comment removed for export] *)
Definition pregs3 (R : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l R l kSP = sp + -192 /\ zget_l R l kGP = vgp /\ zget_l R l kTP = vtp.
Ltac close_pregs3 := unfold pregs3; split_conj; zreg.

Lemma ne_pow : forall k, 1 <= k <= 15 ->
  it_not_enough ty (itm_used k) = match ty with CODES => false | _ => negb (k <=? 9) end.
Proof using C zc ret sp pb p wf cf bits nx codes lens_ofs lf.
  intros k Hk. rewrite itm_used_pow2 by lia_std. unfold it_not_enough, ENOUGH_LENS, ENOUGH_DISTS.
  assert (E : forall b : bool, (if b then true else false) = b) by (destruct b; reflexivity).
  destruct ty; [reflexivity| |].
  - destruct (Z.leb_spec k 9); cbn [negb].
    + apply Z.ltb_ge. assert (2 ^ k <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 9) with 512 in *. lia_std.
    + apply Z.ltb_lt. assert (2 ^ 10 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 10) with 1024 in *. lia_std.
  - destruct (Z.leb_spec k 9); cbn [negb].
    + apply Z.ltb_ge. assert (2 ^ k <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 9) with 512 in *. lia_std.
    + apply Z.ltb_lt. assert (2 ^ 10 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 10) with 1024 in *. lia_std.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma init_s : forall Rb l M MD T,
  m_halted MD = None -> PR6 Rb l -> zget_l Rb l kT0 = mx -> zget_l Rb l kT1 = mn -> zget_l Rb l kA7 = rt ->
  zget_l Rb l kA0 = it_match ty -> zget_l Rb l kT3 = EXAn ty p -> zget_l Rb l kT2 = BSAn ty p ->
  1 <= mx -> CM M -> SM st0 M ->
  (forall R', CR R' [] -> SR st0 R' [] -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x470)) (zupd R' []) M MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x43c)) (zupd Rb l) M MD) T.
Proof using C zc ret.
  intros Rb l M MD T Hh HP LT0 LT1 LA7 LA2 LT3 LT4 Hmx HM HSM K.
  pose proof C as C'. open_itc C'. open_pregs6 HP. open_cmem HM. zkeys. clear Hprom HtyC HtyD Hpb.
  pose proof (rt_facts _ _ _ _ _ _ _ _ _ _ _ _ _ C Hmx) as (RT1 & RT2 & RT3). pose proof (pow2_le15 rt ltac:(lia)) as PRT.
  zrebase.
  zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd.            (* [comment removed for export] *)
  zstep Rfd.                                              (* [comment removed for export] *)
  zstep Rfd.                                              (* [comment removed for export] *)
  zstep Rfd. zsetreg (2 ^ rt) ltac:(symmetry; apply sllw_1; lia).          (* [comment removed for export] *)
  zstep Rfd. zsetreg (2 ^ rt - 1) ltac:(rewrite OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.ZCall.swrap32_small by lia; lia). (* [comment removed for export] *)
  zstep Rfd. zstep Rfd. zstep Rfd.                       (* [comment removed for export] *)
  zstep Rfd. zsetreg (2 ^ rt) ltac:(symmetry; apply sllw_1; lia).          (* [comment removed for export] *)
  zstep Rfd. zsetreg (-1) ltac:(reflexivity).                               (* [comment removed for export] *)
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
  - close_cregs.
  - unfold sregs. cbn [t_sym t_len t_drop t_used t_huff t_next t_curr t_low itm_st0]. rewrite itm_used_pow2 by lia.
    unfold lowS. cbn [Z.eqb Pos.eqb]. split_conj; zreg.
Qed.

Ltac kfix := unfold EXAn, BSAn, EXA, BSA; match goal with H : ty = _ |- _ => rewrite H end; cbv iota; kauto.
Lemma ty_cases :
  (ty = CODES /\ cty ty = 0 /\ it_match ty = 20 /\ EXA ty p = p + 808 /\ BSA ty p = p + 808 /\ NE ty = 288 /\ isL ty = 0 /\ isD ty = 0)
  \/ (ty = LENS /\ cty ty = 1 /\ it_match ty = 257 /\ EXA ty p = AddrP.d_inflate_table__lext /\ BSA ty p = AddrP.d_inflate_table__lbase /\ NE ty = 31 /\ isL ty = 1 /\ isD ty = 0)
  \/ (ty = DISTS /\ cty ty = 2 /\ it_match ty = 0 /\ EXA ty p = AddrP.d_inflate_table__dext /\ BSA ty p = AddrP.d_inflate_table__dbase /\ NE ty = 32 /\ isL ty = 0 /\ isD ty = 1).
Proof using C zc ret sp pb wf cf bits nx codes lens_ofs lf. destruct ty; [left | right; left | right; right]; repeat split; reflexivity. Qed.

Lemma spure_st0 : 1 <= mx -> SP st0.
Proof using C zc ret sp pb p ty.
  intros Hmx. pose proof C as C'. open_itc C'. unfold spure. cbn [t_work t_low t_drop t_next t_count t_tbl itm_st0]. split_conj.
  - reflexivity.
  - unfold ZSEP. left. reflexivity.
  - unfold ZSEP. left. reflexivity.
  - lia_std.
  - lia_std.
  - intros j Hj. pose proof (cA_range _ _ _ _ _ _ _ _ _ _ _ _ _ C j). lia_std.
  - intros j Hj. rewrite tblA_get. apply Hcf. exact Hj.
  - rewrite cntA_eq. apply cntK_len.
  - unfold tblA. apply arr_len_init.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma switch_s : forall Rb l M MD T,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kT0 = mx -> zget_l Rb l kT1 = mn -> zget_l Rb l kA7 = rt -> 1 <= mx ->
  mem_wr R_segs M (sp - 192) 192 -> mem_wr R_segs M p 7176 ->
  mem_arr 2 R_segs M (p + 168) 320 lf -> mem_arr 2 R_segs M (p + 808) 288 (arr_get work1Ar) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA -> mem_arr 4 R_segs M (p + 1384) 1444 cf ->
  mem_u64 R_segs M (p + 160) (p + 1384 + 4 * nx) ->
  mem_arr 2 R_segs M AddrP.d_inflate_table__lbase 31 (arr_get lbase_a) -> mem_arr 2 R_segs M AddrP.d_inflate_table__lext 31 (arr_get lext_a) ->
  mem_arr 2 R_segs M AddrP.d_inflate_table__dbase 32 (arr_get dbase_a) -> mem_arr 2 R_segs M AddrP.d_inflate_table__dext 32 (arr_get dext_a) ->
  (forall R' M', CR R' [] -> SR st0 R' [] -> mpost R_segs M M' (sp + -184) (sp + -168) 0 0 ->
     CM M' -> SM st0 M' -> SP st0 -> it_not_enough ty (itm_used rt) = false ->
     OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x470)) (zupd R' []) M' MD) T) ->
  (forall R' M', PR6 R' [] -> zget_l R' [] kA6 = 1 -> mpost R_segs M M' (sp + -184) (sp + -168) 0 0 ->
     it_not_enough ty (itm_used rt) = true ->
     OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd R' []) M' MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x3a0)) (zupd Rb l) M MD) T.
Proof using C zc ret.
  ltac2:(KReplay.run1z (kr_t_P_It6 ()) [] "#2FXp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3g0000S10g000]S11O1g001;S12g001[g002;S13Q11O2S14O1S15g002`S16g003`g004Vg005WS17g0061S18g006SS19g0076S1:g007TS1;Q!s%1g0089S1<O1O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1C!th$8^f!tq%9US1DQ1CO1O3g00:7p,1pp,8lens_ofsp,5codesp,2pbp,2spp,3vg!s+$tpg00;@S1Ep,2tyO1f5f4O:Q17Q11g00<IS1Ff6f5g00=M!t-$>Up,2lf!t/6O3S1GO3!sc%Q1Ff7f6g00?\!s^$@d!s^?H!s^/8f7g00Ak!s^$C3!s^;p,4bitsO4S1I!sQ$D<S1Jg00DXS1KQ1<O1Q1GO2g00E6S1Lg00F9S1Mf8g00GHS1N!v+$Q1KQ!wV7GeS1OQ!wY'PO1S1QO1S1R!s7%SO1S1TO1S1UO2S1VQ1UO4Q1LQ1Mf9p,1!s~2O!t25!s;$!t0,WO1S1XO1S1Y!s7%ZO1!s$/S1[O4g00HJS1\!t''!sb&]Q1Mf:g00INS1^!tL;O!sY/_O1S1`O1S1a!s7%bO1S1cO1S1dO2S1e!v67!sV$fO1S1g!s[%hO1S1iO1S1j!wm$O6Q1\Q!t^%;Q!tY@Q!uU3kO2S1l!tE7OQ!{y%mO1S1nO1S1oO1S1pO1S1qO1S1rO1S1sg00IkS1t!zz%K>!yO=2wfO4S1uO2S1v!u&/<!u&$2spg00LHS1w!tT1!}J$x!u#'yO1S1zO2S1{!u+$!}c$|Q!tO'Lf!{X?}O2S1~!tJ&K!uW%20Q1Mf=!vVA!wu%2!vY/22O2S23!sW-O!s]4_O1S24O1S25!s^,6!s/'7p,2cfO6g00MnS28Q1Mf>!tV/hO1S29O2S2:Q1^Q23g00O2S2;Q20p,2nxO!tR$<O4!vk,?!t_'O!{f1O!s;-OQ1o!tS'=O1!s$3S2>!sk$!sP%WO1S2?O1S2@O1S2A!w1+OOO2S2B!x8/@!v+7!s5'2!w4$C!t<5DQ!s|-PdO2S2E!s|/A!uI-!sy2!st6F!sT$!tz$G!s|+R8O2S2H!s|/B!s|:!s%2OQ1n!t33!t=/IQ!t5-SMO2S2JO6Q10Q11O1Q16g00TaS2Kp,2ty!#6UA!#9<$!#9%6f1g00UkS2LQ1!yg$MO<g00VKS2Np,1pg00WTQ1H!y,$Q1IQ1}g00XlS2O!y|%1Q1uO6S2Pf2Q2MO4g00Z4S2QQ1MfGf2!}9'Q!}42!z|%R!uf,SO2S2T!sU0cO1S2UO2S2Vg00[7S2WQ2WO7g00[US2X!upB2nx!~{$!us&spf3O9S2Yg00\]S2Z!s>+Q2Pf4!u0$]e!suB!vl&2wfQ2PO7S2[Q17g00^nS2\g00_N!tc$g00`iQ1IO1O2S2]g00bBS2^O3g00bbS2_Q1Mg00cgS2`p,2fxQ1M!#6&3!|w8!s2+mO1S2aO1S2bO1S2!vJ$d!vi%e!yf5g00diS2ff8Q2MO2f7fKO6fJO3pB1000!s+Gi202M'pB1120i212R!s2%1!zQ1ekS2g!v^0!z8=Q2MO8!#>h+2Q2Mg00g5O!#5S$<O1O3Q!y`%Hf2Q2TQ2VQ!xr&Q17Q2\Q!vz$h=S2hO3Q!vu$Q!vp8O!vp7!zG%c!vL5!s$%Q2ff5!vM%4fIO6fH!vM@12!s+%1p,1Cg00h]S2i!zaG!yj'cf!zm/!vP,retQ1Up,2zcO>Q!szt!vU?!zJ5!s+$!z#'j!vG%S2kO1S2lO1S2m!v\'S2nQ2ffIfHO2fGfFO6fEO3f0!#5#$ifS2oQ1JQ2Wf0O2S2pg00jAS2qf0g00j]S2rO2O2Q!sL'!uf$f1O1O2Q2q!s4+!tz7!s%2AO1S2sO1S2tO1S2uO1S2v!xV/S2wO1S2xO2O2!{Q'21i!x;$2Q11Q2oQ2pQ!ti&khS2y!ti3c!ti0c!tiK!s%42wO1!s$AS2zO1!tx,!ts:m4!tp3w!tp0!s4%Q!uj/!sp'!sV%!yn+O!s9$1^!#A/62Q2rO!sY+!s;+1J!s3'Q1!s6$!tk/!sN,O2S2{!sS$2lf!t01f1O2O1S2|Q1KQ!#>b$}!wb,31s!t{$3!#6y$n?S2~!#6t&o[S30O3S3!tB$!tX/KQ2a!uw%o!#3y$!|3&!wm$WO1S32O3!tz${!uH$|Q3!v:13!vJ,Q17Q!tB+117S33O3S34!t?/2G!sT,J!#4~&!#LT&!vC%!tN%2}!vb,2nx!w7,2nxg012S!#O4%O2Q2yO2g0140S35!u;'2pb!#Ca-!sO$!#N>&!sD4!y~%OQ!#Fu&!sS%O2!#P2&14JS36!sU%|O2Q2WO3Q2q!tj$1p!ti,1pg014jO2S37!#4G$!u+,zcQ1UO2p,2s!sX+g0169!tP$AO1S38O2S39!s_,!#Ny<!s%?!{p$!s$>S3:O1S3;!uU'Q36!t7&!uQ+35Q1JQ37g017G!t{%39!ua%!v3-8V!#60&!#@R$<!vW%!s;%O3!|u-!s7$!|r%!sW%!~aU1;Q3:!uOA!s$%S3<!~C+!#<1&zfyg0194S3=O3!#B&/TO1S3>O2S3?!u$&!sZ1:<S3@O3!#=7$!sH8;DS3A!sH%t!sH9<LS3BO3Q!#W#'!sL8=TS3C!tl$Q1eQ2;Q1]!#3v/O2S3D!s`8>\S3EO3!#N7+!sJ6?dS3FO3Q2:!sE8@lS3GO3!|#$!#WL-!sD%B4S3HO3Q1lO!~L$!s$,!#;k4!#:}${fzO2fyfxO6fwO3ft!sy,|f{Q!wM$!w84}f|Q!w3<!sC$!w-;!sC$!w%?!sG$CO3Q!va4!s@$!v\=!sE$!vW8!s@$!vR7!s?$!vM;!sg-~f}!ue=!sC$!ue;!sC$!ue?!sG$!ue8!s@$!ue=!sE$!ue8!s@$!ue7!s?$!ue7!y2:p+01@f~O2f}f|O6f{!#A4$!su&p+01A!sI$!v:<p+01B!sN$!v@<!sI/!vF>!sM/!vL7!sF/!vR<!sK/!vX7!sF/!v^6!sE/!vd9!sq1C!sW$!up@!sI'!upB!sM'!up;!sF'!up@!sK'!up;!sF'!up:!sE'!up5!yT>D!s`$O2p!vY+O6p+01@!y`4E!sU$!vK@!sN%!vKD!sM'!vK;!sF'!vK@!sK'!vK;!sF'!vK:!sE'!vK7!so1G!sU$!uKD!sM'!uK;!sF'!uK@!sK'!uK;!sF'!uK:!sE'!uK3!xn>H!s^$!xn%!v2%!xn%D!xn4I!sU$!u~DJ!sR$!u~=!sF'!u~@!sK'!u~;!sF'!u~:!sE'!u~5!sm1K!sS$!tz=!sF'!tz@!sK'!tz;!sF'!tz:!sE'!tz1!wx>L!s\$!wx%!u_%!wx%H!wx4M!sU$!uU=N!sK$!uUB!sK'!uU;!sF'!uU:!sE'!uU3!sk1O!sQ$!tXB!sK'!tX;!sF'!tX:!sE'!tX/!w,>P!sZ$!w,%!u;%!w,%L!w,4Q!sU$!u3BR!sP$!u3=!sF'!u3:!sE'!u31!si1S!sO$!t1=!sF'!t1:!sE'!t1,!v<>T!sX$!v<%!tj%!v<%P!v<4U!sU$!td=V!sK$!td<!sE'!td/!sg1W!sM$!sg<!sE'!sg'!uK>X!sV$!uK%!tF%!uK%T!uK4Y!sU$!tB<Z!sJ$!tB,g01C<!#_9ip,2zcp,1CO>Q2og01DKS3I!#Pt%!#rf9!s%5PO1S3J!#OY8KO2S3Lg01ET!u&&1pO2S3M!#Sp&Q3M!#Mj$g01F[S3N!#V<'S3OO2S3PQ!#Wp$O1S3QQ2oQ!to+!s~$Ga!s~0R!s~,RQ!sg%S!sg-T!x_$JQ2WQ3MO2S3U!s7&3P!#U4%S3V!sJ-RO2S3W!sJ'S!sJ+XQ2o!#Vf$Q!u$-!sK$!s5'Q1!#P&%YO2S3ZO2S3[O2S3\O2S3]O2S3^!z>%3QQ3^!y`>]p+01\!y`%[!y$$!y`%Y!y`$!sd&oQ3TQ3]!sm>ap+01`!sm%_p+01^!sm%]!sm%!sd%oQ3UQ3\!sm>ep+01d!sm%cp+01b!sm%a!sm%!sd%oQ3VQ3[!sm>ip+01h!sm%gp+01f!sm%e!sm%!sd%oQ3WQ3Z!sm>mp+01l!sm%kp+01j!sm%i!sm%!sd%oQ3XQ3Y!sm=21p+020!sm%op+01n!sm%m!sm%XQ3Yg01Hh!},s!u$%?!yc$!yy$!#_]%Q1I!{-&IQ2}!y]%_!sL-H!sG/1G!sG%`!sg0HO2S3aO2S3b!y}&_Q3b!uz>6p+025!uz$24p+023!uz$22!uz%!sd%oQ3`Q3a!sm>:p+029!sm%8p+027!sm%6!sm%`Q3ag01J!t0&1Q2[Q1!#z',0Q1{Q1|Q1~O6S3cQ1\Q!$#~$1Q23Q!#~h'S3dg01KKS3e!sb,2!sb-!s_,2!s_%!#z9$Q!#xT'O2S3fO6f1g01Kf!u9$0!sR'!sI$Q3ff0Q!#g2/Q27O2O2g01LnQ11!sy3f1O3!#jl'g01MJ!s4'2O4i242_HpB0124i251j!s1$5O9O4!xD$!u;4!#|8$1NVQ2PO1O2!uJ<g01Ok!sK+O2eQ!#xy12O4S3gei261B!tD$6i271A!s1$7i282Mq!s2$8Q16Q3cQ3dQ3g!#s338g01Q>!z/$1Q2Lg01RRS3hO1Q12Q3h!uh$S>S3iQ11f!v}$jg01S\S3kQ!$:-$1T:S3lg01T^S3m!s;'UIS3ng01UhS3oQ3og01VHS3pg01VhS3qQ!sQ&Q3nQ!sG$Q!sB$WLS3r!sB:X0S3s!v8%X[S3!wl$!#wG&2g01Y>S3ug01YeS3v!sC$<O2S3wO4g01ZHS3xO7Q!t+9Q!t#$Q3wQ3uQ!t$%!}W$4Q3xO7O7S3yQ1DQ3oO1Q3yO8g01Zh!so,pO2S3zg01[Jf0f2g01\<S3{Q2\Q2hO2S3|Q17Q2\g01\Vf0f2O2Q2hO!{T$]B!t<$Wf1O3O4S3}i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!xZ$<!{@&!#39+f0O2Q1Jf0!#3x'~!sG2!#;$$f!uh&!#n%-<f0Q1If8O2i2=7__arith!tD$=!#he$2\Q2]Q2~Q2\p,2tyQ2^g01]aS40g01^?!ym$K!#~c$41O2S42O1S43Q43i2>2tyn0112>00030!s#$S44O3g01^\Q1Mp+02>!#|]-!xB$1g01_fS45Q3hg01`FS46g01a2S47!sD%a[S48!s1%bDS49Q49g01bcS4:O1O1S4;O2S4<Q!sV$Q!sQ$Q49Q!sD$2!s6':O2S4=O3!t]$cBS4>O2S4?Q2L!{|$O3S4@!|1-cnS4A!tB%dLS4B!y/$f1Q!s;$!s+&!|R%2O2S4Cf2Q!sK&O4!s2/O4S4DQ!|j&Q3l!zk9!{&>g01djS4E!t?$!{/%IO2S4F!s4&38O2O3!{M$!|2%mO2S4G!{P&S4H!{N,!tKUQ!tF%4G!t;&1UO2S4I!t>&w!t3+J!t3,!}E@!u6%WO2S4KQ3u!t,&3w!s@'SO2O3S4L!t#+MO8O8Q3zQ3}!|M%!|A%!|8%!|0%i2?4__x2!s4$?S4N!tw$1!#E5%2I!v@$S4Of!zn$P!s>%f2!uB$!s:%Q!#Du%!s=$!tR$2!#6U3<!s+$?S4Rf0!#>V%2spf{f|O4!|P%g01eMS4S!wz%ekQ1]!tI&T!t]&2Vf0O2i2@1z!t{$@!uj$!z>%!z9'Q3j!yD_!#5H/3;!#5H'S4U!wiI!wX3U!wX%VQ3ug01fH!x5,1]O2S4WQ1BO3S4X!#6Y&!wtB!v%%f0!tk$S4Y!wU&!t8%Q4T!#4^2!w,%zO2!w'%Q3<g01fkS4ZO6!vZ4!}+&!v_,!u`@!z@%K!u/&!u,;!y2&2WO2f0!tS&!xS$Q!xF%2p!x:&!t[gX!t[I4T!t[-3<Q4ZO6O:g01h1Q16!$4I$p+02?f0!$4L0i2A1M!t~$A!s?05g01i9!s\'!sA06g01jAS4[!t$0@!t$5B1X!t$$B!sj$O2!#E?%!s5$AO2!$75'!v[%1Fp+02C!sH$Q1nO3!s;$7Q11f0Q1IO3!vt%p+02:g01kES4\!sx&!s[%O2Q1nO2S4]g01lGS4^!sw2O6!#TN%4]!sw$!tG0D!sS$Q1W!tG2H!tG/<Q!tB+!sV%O2Q1WO2S4_Q!t=%!sm-!t=,_!sm$!t=0E!sS$Q1P!t=2G!t=/>!t=,!sV%O2Q1PO2S4`!t=&!sm-!t=,`!sm$!t=0!tB%Q1?!t=2l!t='S4af[!t=,!sV%O2Q1?O2S4b!t=&!sm-!t=,b!#YH$!t=/G!sS$Q2!t=1!#Xs%!t?'cf]!t?,!sX%O2Q2!t?$d!t?&!so-!t?,d!#Yd&!tA/H!sU$Q1X!uX12:!t?,efb!t?,!sV%O2Q1XO2S4f!t?&!sm-!t?,f!#]J$!t=/I!sS$Q3J!uX2!#a0&!tB%fg!t?,!sX%O2Q3JO2S4g!t?&!so-!t?,g!#ay,!tD/J!sX$Q1Q!u[13D!u[,hfl!tB,!sV%O2Q1QO2S4i!tB&!sm-!tB,i!#gD$!t=/K!sS$Q24!yL2!#lf+!u]&q!tA,!sZ%O2Q24O2S4j!tA&!sq-!tA,j!#mY/!tH/L!sZ$Q1_!v}2!#sx$!ub'kfv!tG,!sY%O2Q1_O2S4l!tG&!sp-!tG,l!#tj'!tC/M!sV$Q1=!tC4g!tC-mf{!tC,!sY%O2Q1=O2S4n!tC&!sp-!tC,n!#|i'!tC/N!sV$Q1!$Z0%!xF1?!tE,op+01A!tH,!s^%O2!s`+2S4p!tM&!sz3!tR,p!sz$g01mNQ35Q2oQ!$9v%!sE$!wT+Q2WO3S4q!sA+g01ndS4r!#^a'KQ1fO1S4sO3S4t!si,3M!~l$S4u!s:-R!s:&v!s:-!#_T-3S4w!t9-20:S4x!tY1y!sC+1AS4z!sC1{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53!ue&!$;V-22HS54O3S55!uz7!#Q/&3S56!sF,!uz1OQ2sO1S57O1S58O3S59!v&02DO3S5:!v&02>O3S5;!v&72AO3S5<!t<-x!t\6=Q!uh$5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5D!xL$4!uP8]O3S5E!uK7!vo$5F!u;1IO3S5G!u;1FO3S5H!u;8GO3S5IQ2oQ!w}'Q!wx,!u>-JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2Q35Q53Q5R!$55:>Q2M!#]R$O!{h$!#]R$MO3f0Q53!v%$1Q5!$5t;@!se+Qp+02P!se%OO3S5Sf0!sb'oQ4qQ51!sk;D!sk+Up+02T!sk%S!tR$!s_&oQ4tQ50!sh;H!sh+Yp+02X!sh%W!sh%!s_%oQ4uQ4~!sh;L!sh+]p+02\!sh%[!sh%!s_%oQ4vQ4}!sh;P!sh+ap+02`!sh%_!sh%!s_%oQ4wQ4|!sh;T!sh+ep+02d!sh%c!sh%!s_%!y1$4{!sh;X!sh+ip+02h!sh%g!sh%yQ4{g023dS5T!{>2!#69%Q4\f\!#9w$5Uf0!#:E'RQ2WfE!#5d+\f[!sL$!{\$g024@S5V!tY-f\Q!#7q$mp+02lp+02kg025FS5WQ1:!$_J$5X!~h&1!$d+1!#q20!$O00!#pz/5Yg025iS5Zg026ES5[Q5XQ5YO2dO3S5\g026hS5]Q!tD&_O1S5^!tD$QO1S5_Q5ZQ5[Q5^Q5_!s[&`Q5WQ5^Q2W!sC,2W!sC&a!sp'!se$bQ1]!sK'bQ1]!sK&cg027TS5dg0292S5eg02:PS5fp+02jg02;nS5g!vL%2^Q!$Wk1!$Se,5hf\Q45Q14g02=6S5iQ13Q11Q3JQ1]O4Q2MO3S5j!w/2!u7$!vz5;!w17!$Xz4e!w4;!s$/S5k!uo'XQ5k!uo&lg02=VS5m!va&1K!$n@$5n!w--n!sS&oQ!w1%1:Q3JO1S5!#vv$bO1S5q!sV'pQ5q!sV&rg02>HS5sg02?fS5tg02ADS5u!vt$!#>X%!#^F%!#b-$2BbS5vQ36f0Q3<O2S5wQ36Q1]!s4$O2S5xQ2^!#>g'5yQ!#bu%^O2S5z!sm%Q5v!s|$]O2!sS$eQ!|#$6!sD,36Q18!tE$1g02C?S5{Q5j!|S&|f0Q5Ui2C1xi2D1en10112C00021012D0!ti%!sk/Q!sf%3JO2S5}f0!}J%3JO2!sc:!th+!un'DDS5~Q5mQ2\!v3$!{3$1Ff\!tf&3n01!#b2$20000!sM83J!sM3O3!t5/Q!t0$g02EGS60!sZ%5oO3Q!s3+`O3!sY+!~{-1!#|K02lO1S6!yo,62!se$!{9I!$kE7OQ2t!zx>63!zx,63!ys%64Q!#3'$5^Q1|!zk,1|!sF&5Q!~Y%5b!#<u&!~V-!#k,&!sP$6g02FJS67g02GhS68g02IFS69!ze%!~V=!uz/:!~V'Q!~Q+1x!t7+4S6;Q5jO3S6<!~YX!s%8!~n+S!tR%=!vb=!s$,S6>!vl->!uz&?Q5mQ5oQ65!t^$pQ2G!~/,2G!sL&@g02JdS6Ag02LBS6Bg02M`S6C!~/:Q5vQ!}x&!wI&!}}&6D!}}-Q!}o3!wd'!}tEQ5{Q6<!}o%6E!}o$!}$:S6F!s_61xO2S6G!}h'1x!}hJQ!}c:!tZ%!}<2S6H!sP81x!}fG!}T%6<!}a$S6I!s6+65!}d/!zc:!|n+kO1S6JO1S6K!xx,L!sp$!zO[O!s87!s+%TO1!s$IS6M!zL-M!y~$g02O>S6NQ5o!}z'!$1W02?!se,O!ze,6O!se'P0g02QNg02Rl!zY;40!z\,2W!y:&PO2O1!zY8!sU%!#d9%!sJ&!zY2!sI%6FQ!sm-!x9-6NQ!xw,h!xw0<!yI5Q!xz56NQ!xm-5aO3S6R!sM'g02TJS6S!#7[5OQ!xb/T!xbT!y`2bO!x:<U!x:-U!#3:%V!#7K&]!#7K,!#BV%6W!#7K0>O1S6X!#7N+6X!sN&YQ2Tg02ULg02Vjg02XH!xF/3?Q!#G5'1^f0!s_$Q2T!#>g'6Z!xp'TQ!#Vr,!sH,Q3{!sE%O2S6[Q1^Q3?!sl$g02YfS6\!$$6$3>Q6XQ2S!sU&1^!s8%O2O2O5O6S6]!#3O%!#WN'6^fP!#HS'1^!#4/3!sO'f0Q6^!#4&5!u@+e!sj,!#3S7!#XN&!#>g1!sf7!#3H'!#J$$[2S6_!w5$YO2S6`!sW'g02[ZS6a!#ik%mQ1VQ1UQ2TQ49!s%4;O1S6bO1S6cO1S6d!y%'!#M+$Q!#rIA!#xP?2\i!xS$wQ4IO3S6fQ3uQ!#u|'!#q#FQ1Nf0!#we$6g!y8%2SO2S6hO2!#py/O1!#mm$S6ig02]LS6j!#vH&Tg02^7S6kQ6eO1S6lO2S6m!xA$V!t%&nO2S6o!sW+!wB$S6pQ6n!y^$^WS6q!xl&1J!#_V$B012C!s4%!ub%_<Q1Jf1f0O2O1i2E1y!sJ$E!sP%S6rQ6mQ6pg02_ZS6s!su'!s%/^!t%0!s19^!sS&!{-$g02`@!tP+`cQ1^!tP&4O2i2F1m!s]$Fi2G1n!s1$GS6tQ2T!u[$[Q6lQ6Xg02aGg02alS6u!t\,6kQ6k!tT:6u!|V&6kf0O1O2!s>'eQ6X!sA'XO2O<S6vOBQ6nQ6n!s>'!w3$wO!$+Q$!yqY!#}v&L!#wz%!wv%xO3S6y!#}6+6f!z6&z!z0P^Q6h!sx&{!s4$g!y<&|!z2:O4Q6oeS6}O9Q!#J5&bKS6~!}6'g02cKS70Q2TO1S71Q6eO4Q2hO3S72eQ!s&&g02dLS73Q1MQ1]!}o%!%3}$2J!{+%eVS74Q6e!$#q$75p+02Zp-0!wx&45Q3hQ4?Q4@O3S76!#wy+!$'PC!#|U-!sH:!$&oC!$&+-!$5m7!s=;4M!x[BLg02fSS77!#~_&<O2S78!$5++79!tA<!t#?!yC%!so+S7:!u0R!#{bFF!z;+!sS@FQ77Q!uJ0;!tDY!|$%Fg02g:S7!{<$4W!$%M&GO2O3S7=O3S7>!us2?g02g]S7@!t+7g02hAS7A!sB7f4O6S7B!tfA!t=%!#8K'!s$-8!$/RD!s+$?i2H4__p!$8p$HS7C!{a-YQ1JQ4Of2O2S7D!$&|%3!$/S$!s:$EQ!$Ev'!$/Y$3!#9@$7FO2Q2qQ7F!#LQ&7!#gj$!~h$7F!~h%7H!z3&I!sm02I!sc%2I!sc+J!sc,2I!$PI$!w=$S7KO2S7L!sn&MQ35f5Q1JQ7LQ7FO!$ei'!$1:3!$1@1!s+$HS7Nf0Q1JQ6p!$5n$7O!$1T+p+01j!$K9'lO6!#4U$g02heS7PQ2TQ6kg02igS7QQ19Q1:Q1>O1O1S7RQ75O2O1S7SQ2IQ7KO4S7TeO:!$D1'g02jGS7U!#4O$71Q75O3S7V!#4Z'O6Q!#4s-nQ2F!s?$HQ2TQ!#4c$\!x$,!#4U~!#4UY!#3T<!#3#v!}P&FO2S7W!#32G7W!#323X!#32]7WQ!~o%Y!~o2ZQ!~j9Q!~JDY!~Jd!~B'[!~B07DQ!~#%!}Z%!}D3!~%&2!~%,\!}D-FQ!}9%!#bq$S7^!}9,]!}9X_!}9,!x+$`!}91!}4%!$TV$!}9&Q!}4%7S!t\&4S7a!|j/Q!|e%n!|e'!|I+!|b2oQ!%Mc$2E!|b,^!|b~!|b~!|b~2DO2S7b!|bIb!|b4c!|b_bQ!#<i2A!#<i$dO3S7e!|x2f!|x\e!|xlg!|xOD!|x&D!|x+h!|x-D!#;>&AO2S7iO2S7j!}'&k!}',j!}'Xl!}',!xM$m!}'1!|~%!$^b&!}'3DQ7iO4S7n!}'6o!}',!|j&!}'130Q2>!s?$B!}',`!}'~!}'~!}'~2>O2S7o!}'Io!}'4p!}'_oQ!|m%q!|m2r!|m\q!|mls!|mO>!|m&>!|m+t!|m->Q!|b%u!|b&v!|b,u!|bXw!|b,!x+$x!|b1!|]%p+01o!|b6>!|b&y!|b530!|b,!|I&!|b+20p+03!$de-!|d,c!vJ,1!#R5'6!$X6/6bO2S7z!s:'<Q!$X2$S7{Q4>O2!s[:dO2Q7{O3!sJ$S7|!sM&!s/+!sV3cO2!s7&7z!t0&!t,%!$Y4'!s$%S7}!~[,!$Xx$C!$Y'73O2f3!$Y$,3!$Y$/7~!#3>~!#3>6l!|z[!$Yk%!%HL%2S80!#TJ&K!$Z6&!$Z'+81!t@aKQ77Q80!su+2!#5O~!#5OT!v0%!ux+22O2O3S83!#5ZG83!#5Z284!#5Z]83!#?_%!tZ&0O2!s1'7O2!zj$85!#5u086!#5u;!#UE85O6S8!uMC5!#68?!#UILI4__x!#lZ$I!#6J%88!~~1!#UR&3O2S89!#5|$f4!#UR+8:!s:+3KO2f5O2S8;!${f$!s3%<Q!#Us15!#Us$8=!#7/$8=!#7/&8>!#7/+8=!#kk$3<O2S8?!sj36!xx$S8@!sj&@!sj+A!sj-@Q2;Q2!$qr$S8BO2S8C!sx&DQ35f8Q1JQ8CQ8=!#7~C!#82<I!#88%8E!#88+!vL$F!$x:&p!#8<'!#87$p+020p!$yr&2O9!#8F33Q8BO4S8G!#8F%20!#8F+1!#8F+!$ul,!#B+/!$ud+!#8F+eQ!#B%~!#B%~!#B%q!$bl11z!#3X$H!#3XHH!#3X3I!#3X^H!#L921|!#3P&J!#3P1K!#3P:!t6@!#e]$!uTKJ!#BqcS8LQ!#BhI!#a{$zO2S8M!}}&M!}}+N!}}-!%2D%!v:$S8OO2S8P!}}&Q!%2-%7HQ8!%2v%8P!#C-OS8!$kD/!}W2O5!}R31{Q8OO4S8S!#Br52!#`B'8T!%#x-!}S/3Q1lQ1sQ1v!}S,g!#6s/!#A#,!#@D~!#@DN!#?LD!#>w~!#>we1k!~E%U!{oIU!~E4V!~E_U!~E4s!~E'W!~E2X!~E;!#>TCW!#>Tg!#>L0Y!#>L289Q8:Q8;Q!#=n$!#=I$!#=661kO2S8Z!~7&Z!~7+[!~7-Z!~7'sO2S8\O2S8!#aw%8^!#=6+]!#=6i!#b1+1lO2S8`!#=63!#=+-p+023p+024!#=641lQ8\O4S8!#b?533!~b,b!~I+!~b24Q1eQ!&90%!~d,i!~d~!~d~!~d~!~dtd!~d%c!~dIc!~d4d!~d_c!~d4j!~d'!#c;18f!~d\e!~dvg!~d]dO2S8h!~d&h!~d+i!~d-h!~d'jO2S8!s'$k!~d&l!~d,k!~djm!~d,eO2S8n!~d5!~_3p+025!~d6eQ8jO4S8o!~d64!~d,p!~K-O6g02kJS8q!$->$35!~]%Q2:Q2<p+02f!~c~!~c~!~c~!~cs29!~c%r!~cIr!~c4s!~c_rQ6xO3S8t!~P2u!~P\t!~Pvv!~P\29O2S8w!~P&w!~P+x!~P-w!$+#$8y!~E&z!~E,y!~Ej{!#T;+:O2S8|!~E5!~@3p+026!#T;5:Q6XO4S8}eO8Q28!~B,5!~B,~!}w%O4g02lTS90!~=&6!#=t%,1pQ1[p+02lO7!&S3$!sk&6!sk+91!sM&O4Q!sg+7!~~&1VQ1!#z^$!sf27!sf,2!$Ak%4fip+038!sa%fh!x:&!$=f=!#Ph:!{MWL!zM0!#QTF4V!zz+!#^U:3O6S93!$>dB!z|%!ue&!$wT%JQ6hQ6h!#P&$6{!$E~%UO2S94O2!%<]$!y]-Hf0!{7,2T!s]&p!$QW$!&1_&!y9%S95O5Q!%43039!%432!tb$A!ws&8!ws,6O2g02m]S97!sa'!s_$WQ4NQ4!#QJ227p+028!%=n&!x=B!#8nD7:!~tCS9!%Ez$!%;T%!%;W%SO2!#_~+!}:/S99!$BX%!|U%!vB&O6!|@09!uv,:!ud%O4!sA&:!sA,;Q1CQ18Q7RO1!t2%S9<!$di=6JO1S9!$`6'S9>fjQ6<f0!s~$!tF%!$df;Y!$Ss/9?!$Ss+9?O2dO3!$d@+32!$Ss+32!$SK$9@!$Ss+!$p8+b!$p8'9Ag02nhg030Fg031d!xu%!uC8OQ!u;/Bfj!$d&3>!vP%6<O3S9C!uWI!&_4/S9D!uW-D!uW21K!v-$S9E!u_,9E!u?&FQ5aQ9Ag033Bg034`g036>!uE%!$Xp7!s%2OQ2jO1S9GO1S9HO1S9IO1S9!x&$!$Y@+9L!um6OQ1XO1S9M!uu%9CO3S9N!uuF!$Ya4!tW%!&\9$9O!s,%P!v@/!tV'Q!vF-Q!uy&RQ!$YR/|!$ir,!$j?%9S!&Ts7!&\i,9TO2S9Ug037\g039:g03:X!ve%!$Yn91|O2Q9U!$Yn'9V!sP&9U!sP+f0!sH-!$O4%9UO2S9WQ!$Yn$!sl$!$Yi,1|Q9T!$Yi/1|O2!$Yi%9XQ4\fj!$Y@+S9Yf^!$Yi:9NQ!$Yi-9Y!$Yi5!u;+!$Yi<j!so/!$Yi01!sf860!sZ%6WO3Q!$Yd$9SO2S9Z!sR+6a!%aQ%VQ1UQ9UQ6ef!yk$!$R<Z!$Xw%!#gk09TO2O3S9[!#;<'!$R'E!$Y'&!y$%\!$Y':9]Q!$X~'9UQ6lO2S9^!$TY$9_!s?-XO2S9`!s?$Q!$Xa<6rQ9^Q9`Q!$X5^6tQ9!vl$9W!$WN$Q!$VI,!$V>h9[!#GO$9aQ3uQ!$U}S9\!v/&bQ!$Ur>9_eS9c!$Ur&Q6~!yD%7!|\$1S9d!$Ue,9eeQ!s&'!#Zk&f0!$U]+9UQ75f=!$3|~!$3|c!#M[\!{B+S9f!sVA9[!#MH29g!tGX!xi%!#M:+9h!#PD;!$T>;7?!$3f[>!um0!#Mn2!$3fM9i!$3f8!#op0!~e%j!#MO$9j!#MO&9k!#MO+9j!{;&l!#MO$9mQ2oQ!$R5$!$Ql09j!#M[C!$3p29n!#MI$9`!$Ql$9o!#EX08p+029p+02:!$3p-9UQ!$QE,9p!#XZ1f0Q9d!#C^%q!$Q=6f1!$Q:+!|P~!|Pl!{2=!z]>!$Oi;!$O-b!z]hr!z]9!z8%!yz&\!s+$!$NU/!yzWs!yz,FO2S9t!yz1!yu%p+02;!yz6!$NU%9u!yz31!yz'!$NR6f2!$NO+!yw~!yw~!ywF!$L~;!$L,b!ywhv!ywFh!s+$!$KI/!ywWw!yw,DO2S9!$Ae0!yr&p+02<!yw6!$KI%9!$Ae2f2!yw,!$KF4f!$Ax+!yw~!yw~!ywG!#>y;!$I7b!ywhz!ywFt!s+$!$H^/!ywW{!yw,>O2S9|!yw1!yr%p+02=!yw6!$H^%9}!yw33!yw,!$H[4f4!$HX-!yy4!#m=~!#m=~!#m=D!zhW!$C$<!$B&<!$AgH!zh<!#k%W9~!#k%A!$A%09TO2S:0!#DL$:!%;D&S:!&&h'^Q:0!$A%,:2Q2oQ!$@\$!$@;0:0!{[D!{g=!#j~&:3!{m,3O2S:4!#j~4!{l%p+02>p+02?p+02@!#j~-!{{&!$@;%:5!$@;1f4!{{,!$@86f5!$@5+!{{&!#6s~!#6s~!#6s8!$>Y<!$=cY!#Mg$!$=cO!#7E_S:6!#7<A!$=>$!$<u'9l!$<u-!#7ENS:7!#jQ2!z9-!$<u-!z4%!$<u&:8!#7125!z4+!$<o5f6!$<l+!#7/~!#7/~!#7/~!#7/-!$;8;!$:Bb!#7/p:9!#7/A!#6b$!#6O%[!s+$!$9T/!#6Oh:!#6O'1lO2S:;!#6O4!#6E,p+02Ap+02B!#6O4!$9T&:<!{A36!{A,!$9N4f7!$9K-!{C~!{C~!{C~!{C2!$7o;!$6yb!{Cr=!{COi!s+$!$63/!{Ci>!{C,eO2S:?!{C5!{>3p+02C!{C6!$63%:@!{C37!{C,!$6,,Q8qQ1Mf8!{7%!#yj$f9Q!#N[~!#N[~!#N[8!$5d>!#>f\!&@A+:A!$'MF!#gH+:B!#>lXCQ!#O&A!$U]&!#>l'7FO2S:DQ!$Tq$9jO2S:E!#>rLF!#>r2!#6W-!#>r3!%J[$4!$1}-f8!#Ez+!$$]%!z/%9!z/':Q2<f>!#6F~!#6F~!#6F~!s|$!$;R;!$:ob!#6FqG!#6FNx!s+$!$:4/!#6FhH!#N4+:O2S:I!#6F4!#6<,p!&=d&E!#N45!$:4%:J!{509!{5,!$:-$!$9@$f:!{5%!$9W%f>!$9;,f:!sZ'!$9u1f;!{j&1VQ1U!sZ1;!#7S+!$9i%xf<!#?[%!|;'!$9f~!$9f2!#}P,!#5oE!$9f,!$9K]9\!#LX$9bQ!$9AD9U!sS&`!$9A7:K!$9A4H!$9A;f<!wE'O2Q97Q1Mf=Q9UQ!%e`%1Q!&V5+!#;_F!#4-N9f!#8]L!$g0'PQ!&R-09T!|S6!#7},M!#7}2!&CY$!$;Dk9h!$;DC:NQ!$;D39T!$;D;:O!$;D,EO!$;D4f=!|@+!wo$O4Q7Uf>!s;,<!$8b;!$5s+:PfyQ!$5O&I!y:$!$8F<!$5X1!$5^4i!$5M4!s$3S:!$5],:Q!$8}+!%mZ'bQ4s!$5]+4s!$5]$:Rg03<6g03=Tg03?2p+03Gg03@PS:!$8z9OQ9JO1S:!%oL'S:Ufy!$8Z224Q4sO4Q9NO3S:V!v%@O!ur-!uu5!s%@9M!tP%WO1!s$KS:X!vJ-!%k&$Q!&/O+aO1S:YQ1KQ:WO1S:Z!sS&:YQ:Z!vT&[g03ATg03C2g03DP!vT'EnS:\fyQ!uf1!sD$Q!$5f+F!sH$!'Gn+S:]Q2o!sD3!'Aw,S:^!sG6!';^,S:_!sG6!'1=&S:`!sD6!'&>&S:a!sD6!'$7+S:b!sC3!'$5&S:cO2S:dO2S:eO2S:fO2S:gO2!$;g+4o!$:X%3?O2S:hQ4\fy!$:L,:ifm!$:L':i!v-&jeQ:j!vN+!$:_,:V!$:_/:i!%zN6?O3eQ:]eQ3eQ:^Q:g!t]%!vl%Q4m!t`%!v{&2S:k!tc&=O2S:lfn!t^,l!wH,meQ:m!ta;=!t\%l!t\5!sg'eQ:^!t_%_Q:f!t_,tpQ4k!t_,t!t_$n!t_&_O2S:ofo!t_,o!x`,peQ:p!t_;_!t_%o!t_9t!t_%_!t_%`Q:e!ww'DQ4h!ww'DO2S:q!tY&QO2S:rfq!tY,r!yr&seQ:s!tV;Q!tV%r!wm7D!tS$`!tS%aQ:d!%tS&:Q4e!%t@&:O2S:t!tS&XO2S:ufs!tS,u!{%&veQ:v!tS;X!tS%u!tS62:!tS$a!tS%bQ:c!wa'2pbQ4c!w`'2pbO2S:w!tW%2!{2$xft!tW,x!|<+yeQ:y!tY:2?!tY%x!w^7!sf$eQ:b!wT'1lQ4a!$D#&lO2S:z!v#&!tN${fu!tN,{!}G&|eQ:|!v#;!tL&{!$C|6l!tJ$ceO4!s$,Q!'o\JyQ:VO8efvfwfxQ4SQ2~Q30Q2~!#3@+zQ:V!'CR$4rf0!&Ug'>!uV&4rQ30O1O!']m&4s!s9+3S:}eQ:}!vr;4!uL$!w_%4!&-@7!sp+!#7%3BO3S:~!t9-;0eQ;0ep,2tyfg!v~,~!&Lg+O3e!uY=g03GBS;1O3!sA$1f0Q2W!s1+1lQ2DQ2I!&u@3;2Q;2!s<0101S;3!vD22W!v?+!#EA$3S;4eQ;4eS;5!v=99M!v=,9M!v=82W!v85;!v'$6!t2&7eQ;7!v34;6g03HJ!s=$!'6Z%;8!v<CIRS;9!v<=>Q2F!v<5:Q;:!v<5;!v<+!us;1>!us,1>!usM9O3S;<!us&=eQ;=!us5<g03JZ!us0>O3ep+03B!}w,1!#y-$L!'-]$!#NB%S;?!s<-!#O4'S;@!s=$!'+U&1!#_G/S;A!sD3!#h&'S;BQ2o!#FB$f1!#Pa&S;C!s<0T!&Sb+O4S;D!sC/9U!&V?+O4S;E!t:1f0!&Td+g03KbS;F!s5$Q1uO2S;GO!'1V,1Q3R!sU0M8S;H!sU/IO6!#TT-!#K'$012@!vW3!vG%!v6%!uv%!u`%!uP%!u9%!tz3Q1l!&Va,!ti2!u?/Q!tVEs!tVaf0!tN3!s;&!tGC!#P/$!tGJ!x2,f0!'301!y;'!tT5!s<$!tU$S;J!tXe!y{,!tR'!yp-2WO4S;KQ!t7=!#35'!t7N!#N[$2oQ;K!uj9Ff0!z-&L!ut8H!sF+M!wU:>Q3e!}]&!$W@%!v~&!s9%!}p-N!tQ00!}p2O!sD3!}p-P!uL,0!}p,Q!s<0!ub%S;R!s</!vw+S!t+8;FQ3!uV'TO6S;U!sJ6H!sJ,VO6S;WO2S;XO2S;YO2S;ZO2S;[O2S;\O2S;]O2f3Q3eQ;NQ;]f4!s1$OQ;\f7!s1$PQ;[f8!s1$QQ;Zf5!s1$RQ;Yf6!s1$SQ;Xf1!s1$UQ;Wf8f8!#?V-O4O4!#6f+!#4['fNO6!#4L+fOO6!}z,fSO6Q3RfWO6Q3Mf[O6Q!+5ZU0O9ef}f0f9f:O3!&yd'!+9>c0Q2MO<S;^Q!+9/$Q2P!+2@$4S;_p+039f2f3f1f0f5!#9&84!#9&+`!s<-!z8-a!xl04!z82b!sD3!z8-c!yd,4!z8,d!s<0!#9&1e!sC/!#9&2f!t:1!#6i0!#4//4!#8p/Q!#8^M!u{$!uj%!uR%!u<%!u+%!tm%!tV3!#8^>4!#8^Z!tVY!#8^34!#8^S!tGF!wf,!#8^34!#8^74!#8^1g!tXe!yW,!#8^04!#4e+hQ!t7=!#8^/!t7J!#8^+h!uj9L!uj8!#8JE!#j['S;!%4~$!s<%!};-j!t@0!#{`0S;k!sD3!};-l!u;,!#lz'S;m!s<0!#8M&n!s</!vf+o!t+8!#8B$p!s?6VO6S;qO2S;rO2S;sO2S;tO2S;uO2S;vO2S;wO2!#7X%jQ;w!#8+%kQ;vf:!s1$lQ;uf;!s1$mQ;t!#8B%nQ;sf9!s1$oQ;r!#8n%pQ;qf;f;!#878j!#87/Q!#87/R!#87/V!#87$Z!#87$^O6Q2Yep+01Af3f<f=O3p+01B!yT$\Q44Q2\Q17Q2\f0Q2^O3i2J1b!xH$JS;!#Q[32\!z+$!sS%Q43Q43!#KM4y!&R:+>S;zQ5z!u;,2]p+01@O6O9i2K3HS'!sN$Ki2L3HC!s3%L!s+$1OA!&o341^Q:UQ:ZO2S;{Q2f!#SY$2!#a}%O6p+03HO3e!s`5!sU'2\Q15Q2hQ:V!$w>3<!t-&20O2S;|O4Q:V!$qo/101!t;H!sm%6_Q:YQ:[O2O2!tK$g03NMS;}Q5aQ;|!t'$!su6O@!sw9P!tf&~!u?%!#go41^Q2WQ4sO2!#gw%!v7I~!v70^Q9N!t&5g03OMS<0Q5]!&V[2yQ9N!&V[41Q4sO3!tV&!v`V!td';}Q5oQ!tG%60!t;%5a!$uu':RO2O3!uc;OBi2M2M!$p,$Mi2N2H!'=$$Ni2O3HAG!s3$Oi2P2W!'Oa$Pi2Q2W!'O[$Qi2R5Hnex!'O[$Ri2S1H!s1$Si2T5Hlens!s5$Ti2U5Hwork!s5$Ui2V4Hcn!s]%Vi2W4Htbl!s4$Wi2X3Hlb!s3$Xi2Y3Hle!s3$Yi2Z3Hd!s@%Zi2[3Hd!s@%[!x}89L!x}%<1Q2ffjQ9NO2S<2Q9qp+03:!u{%9!vz8<1Q<2!$iB+!&Ht$!xC1j!xC9O2O3!t,X!$zx&5aO3!sk6OD!uZ9B!uZ&3!uZ%!zU29M!{Y&2WO2S<4!%&%%!xw'!tsA!sy&!{\,C!t,6!{W8jQ9C!{W72W!{W%C!{W;!t_H;}Q9F!{W,!t;$!{W-9AO2S<5O3!ua;OB!vi9>!vi&6!vi81>Q!v^$6<!v^K6!v^26<!sz7!v^9!&bl7!v^'6!z46!t_N;}Q9@!v^/!&cL%Q!vS$!uV:OBi2\2M!~{%\!~B%!~z%!~t%!~n%!~e%!~Q%!~H%!~@%!~8%!~1%!~&%!}{%!}t>6T!wU&7Q2ff\Q6<O2S<8Q7Vp+02l!'&|$k!u_97Q<8Q!&FR-!|p%Q!|f&!sdYR!sd6!}L:6!#4$$Q<8p!&f^'!s[+S<9eQ!s&-!sj;:!sj@:eQ!s&-!sj;2!vb&;!vb%!&uo5!%0X$!&rH&S<<O4S<=!&uz$<>!'/6$m!vRE!t/&!{R+5!|N5x!{R9\Q5j!{R7!tb'3O4!t\$!{W3!tgQ;}Q65!{Z,!&|U$!#3:+66O2S<?O3!t9$!t'9!#3=95h!w&&@!t8%5j!se8S<AeQ!s&-!wx:2n!st&B!wx83J!wx']O2!'-D&<C!v+LB!wm22M!t06!wm:2M!wm8]!wh$2M!&vB3!tbR;}Q5`!wh/2M!wh/5cO2S<DO3!t9$!wh;i2]3LA!#4S$]i2^2EDpB012^i2_2E!#G\$_!&e&$n20!t~'12!s/&!sF$Si2`2EN!s2$`!sREa2E!'oN$a!sREb2E!'V\$b!sR+1!sR;c2E!'X2$c!sREd2E!s2%d!sREe3Et!&iB$e!sSCf0O1Q5RQ35Q5DQ5QQ5Sf0Q!'C'$55Q5C!x<5!';Q$B!';Q'Sp+02R!wi%QO3S<Ef0!sb'oQ56Q5B!sk;F!sk+Wp+02V!sk%UO3S<Ff0!sb'oQ59Q5A!sk;J!sk+[p+02!+$[$2YO3S<Gf0!sb'oQ5:Q5@!sk;N!sk+_p+02!+$Y$2]O3S<Hf0!sb'oQ5;Q5?!sk;R!sk+cp+02!+$W$2aO3S<If0!sb'oQ5<Q5>!sk;V!sk+gp+02!+$U$2eO3S<Jf0!sb'oQ5=!'@7=Z!sk+kp+02!+$S$2iO3S<Kf0!sb&!'@5>^!''o$<L!'@5+S<MfT!#7Z&!'@=0]!sT&N!#7y+Q!'@@0^!'@@%op+02np+02mQ5\Q5]Q5`Q5aQ5cQ5dQ5eQ!'=^$l!'&D15hf^!'4f%!sh0l!'/r%5`Q5rQ5sQ5tQ!':R$l!#_l&!'3W&y!'-z/!s='!'9p,!ub$!'-z:|f0Q<L!'9VG!'9K%^!'9K@S<O!'-dD^!'9IH^!'9I:S<P!'-d8^!'9G-^!'9G+S<Q!'9J462!wC8!'7}$!'7c$66Q67Q68Q!'70$!x,-h!sh$:f^!'%@%!sh0!'4y,6@Q6AQ6BQ!'4P$!x,31!'+z&6DQ2h!%LA+|!xA6!'4B+h!xFC6E!xFL!'4%&^!'4%Bh!xCD!'4%7!sM8!'3~8h!x@8!'3~%!s3+!'3{&hO!'>a:OQ!$B6,<R!wj8!$DxYr!s~,SO!$AR:<T!$AR+<T!$@}$<U!$Dy3!'>L,4!'>G%<Vg03POg03Qmg03SK!yJ$g03TiQ4!+4\$S<Wg03UPS<XQ2q!s<,!$I3$I!sq$S<ZO2S<[Q<XQ<YQ<!+8$51!'7F39IO1S<\O1S<]!uA,^Q2ff`!$Eo61O4S<_!%Z=$<!+;6$31p+030!#7<$oO3f0Q<Y!|B2<^faQ<`p+03!sY-!%Wy?!we;!wh/!wt12!wa:!s$=S<a!w{-a!wU&bg03V0S<c!x$$!%[}'xO1S<d!%[}+<d!sV&e!sK$!+pa1!'4\'S<f!sZ'pQ<f!sZ&gg03VbS<hg03X@S<ig03Y^S<!#4G$!#36&I!#31'g03[<S<kQ36Q4!&yy$Q5wO2S<l!#3I-!s^4Q<kQ41f0O2S<m!sP/!~f%2o!sM+!#B;$S<n!sL$Q2qf!'}>$<o!$Om$Q2q!sI%!sX,!sG&p!s~&1000S<qQ<!s{-3f2O2S<r!sI-g03[Y!sq%f0!#ET/!s-%!#CS$F!s+$G!tv&<qpB1!s;$112Gf0!{h%!u8$!'}_qtQ11!|]&sQ77!+&M,<t!$Sd'<t!$SdB!ti$q!wA+u!s3&!s~$v!$S^-f0Q1I!vC%w!sg$=O3!s-$SQ36Q1!&x$$S<xg03\9!uj]y!$dIB!$\p@!&_H$w!$\pG3w!%R{1!vJG!+5e'2Wf!,#~$f!'I'&!vL5m!$V|'2S<y!#;U'!{Q$Q<xO2S<z!#8y%4\fa!'zP$<{f`O6S<|!sT,!'Hf1<`!$AI,a!#D4%}!#A]G!sc$1n!sc$<{!#A^=~!#;72<c!#;r2a!tW&!#bk3!sM61n!#Vg33S=0!t3660!sX%!#<D&!s3$<eO3O3S=1!sW%p+02]Q2f!sC$O2S=2p+032Q!$=},Q=2Q2M!$T0,=!+U}/!sE'!$T1-=4!sH7!$T2-=5!sH7!$T3'=6!sE7!$T4'=7!sE7!$T5,=8!sD4!$T6'=9O2S=:O2S=;O2S=<O2S==!$T6'!w-+!%f1&S=>Q4!#7F&!$TT$!$TI$a!sJ+2S=?fUO6S=@Q!$B:4!ss-2f0Q=?!yC5S=A!$T9%!se%=>!s5&4\Q=!'t:-=BQ4^!to2!#L8'!tC/!'tV,2S=Cf0Q=B!tF41!t4&=3eQ3eQ=4Q==!u}3=O3S=DQ4m!s?%!$Uo+!$Ua$a!$Ua$=EfVO6S=F!uv:!$UK$=E!$Sj8!$UK$!uq&D!s8,!ut&!t/$G!uo,=!uj>!sR$Hf0Q=G!ue5!t$,=4!uh%5Q=<!uh3_O3S=IQ4k!uh,!$Vx$!$Vj$a!$Vj$=JfWO6S=K!uh:!$VT$=J!uh9t!uh/I!s8,!uh&!t/$L!uh,_!uh>!sR$Mf0Q=L!uh9!t$%=5!uh%6Q=;!uh3QO3S=NQ4h!{L'DQ4hQ!$Wv$a!$Wv$=OfYO6S=P!ue:!$Wc$=O!#5_6D!ub-N!s5&!u_&!t%$Q!u_,Q!u_>!sR$Rf0Q=Q!{07!s}$=6!u\%7Q=:!u\3XO3S=SQ4!$V1&!$Y2$!$Y#$a!$Y#$=Tf[O6S=U!u\:!$Xl$=T!$M26:!u\-S!s5&!u\&!t%$V!u\,X!u\>!sR$Wf0Q=V!u\6!s}%=7!u\%8Q=9!u\22?O3S=XQ4!$Z;2!$Z-$a!$Z-$=Yf\O6S=Z!u^9!$Yq%=!%uI5!$Yq'!u`&X!s7+!ub%!t,%[!ub+!+3%/!ub2!sR%\f0Q=[!zy7!t#&=8e!x93!u[$]Q4a!s?'lQ4aQ!$[9$a!$[9$=^f]O6S=_!x9:!uY&!'Rg6!$Z~$!uW&]!s5&!x9&!t%$`!x9,!uU>!sR%af0Q=`!x96!s}%=9!$\4W!#:t$O!v85xO3S=b!s9$7!$V$%!#]i&!#^E%=!$`7%!#pa,=d!vC:x!#AR+1xO2S=!'na6!t/+!vR+b!s:/!vW&!se$f!vW,x!vW>!sR$gf0Q=f!vW7!t>3!#={'1xO!,O`,efbQ!$577!#M%&JS=h!sH$~Q54!$52+;y!sI,>S=ig03]D!#Sy'=jg03]fS=kQ<ZQ<YQ42O3S=lQ42Q2\Q!s=+!sr%!+TS2Q40f1O1!s,&!$642O3S=m!s`&40f2O!#C+$i2f2NEpB112ff1Q<Z!t'=Q2h!t+$!s-$!t,7n!%$V9!&y0%!+SE2!s6<3j!zo%S=o!#N<`v!t\$!|9$pQ3uQ<s!#N<&=q!$}YB!t$@!#O3$=p!su+r!${q+3!$~-I!%%X&1Jf0!xm&sQ<vf3!$}}9Hf0!x,+!wQ%2hO3Q1If2f6!$~$&!t$$f!#n~,!yD?Q2^!x?&^!x?9tQ3|!sx3n200212J!#JC%110!#Sy%ffO1i2g2b!#t-$g!s+$JS=u!$=2$MO6Q2]fdO6O6!#xJ7<^Q<fO2Q!#JE%p+031O6!#[S$3S=veQ=ve!s`;6_Q5p!#Y/%<fQ5Z!+{p%!ss8!slB<g!sa>ODi2h3BIG!v0$h!w&%Z!#kY1!#]69<bQ!#[L$<eQ<gQ<hQ<iQ!#ZB;Q<l!'l1-!sF6m!sF/!#5;$!#Yx+n!sC$!'_l$2O2S=w!#Yo%1Jf0!+aU$!sO%p!sl&1000S=xQ=w!s@'r!s@-g03^J!#Y]C!'`n%!t[&=x!zw$!#3d$C!#Y]~w!~<2!#WF+=y!#V-F=s!+d[$!}=%z!}2/Q!#Y?3<xQ!#U}-z!#p2&!#Uh$={!s?'~!#mv/=0!s51!'pg&!'oR9!#dn,=|!yd86V!&;c%!'mm%3^jg03`Hg03af!yj/3?Q6ZQ6]Q!#PW$Q!#:w%^Q=AQ!'k^B=>!#V51!'kO9aQ<`!&8d%!'k?'Q!'k:&32!'k:+!'jh$iQ6iQ!'aY+Q!'aT&!&r-$!&2`+=}eQ!s&'!&|^0!'aB,!&fK%_Q7CQ7Nf0Q!'UU2!&se-!%my'!'Tu/Q8T!'T`933!'T`5aQ7[Q7_f0Q!'LU1!'#L/!t9+!&i'08b!'L7934!'L75cQ7gQ7lf0Q!'Cc1!&^s-!t9,!'CR08p!'CE:5!'CE5eQ7sQ7wf0Q!';:1!&kb/!t9+!%xB08~!':t:6!':t7hQ88Q8Ef0Q!''=5!&U{3p+027!%Br'!''+191!'&w<7!'&w5jQ8LQ!&y{3!&W:/5S=~!t;'!&ym092!&y]:8!$VM'!t9,lQ8YQ8_f0Q!&oc6!uR-p!&2N'!u\,!yM19!%dw+!tG29!&oB7nQ8gQ8mf0Q!&eH6!tD3p+02:!tI,!&e709:!%Ux5p+03:Q!&dz1kQ8vQ8{f0Q!&[F6!t>3p+02;!tC,!&[5,9;!%Gu0p+03;Q!&Zx131!&Z81;!&R0&p!&Zu4<Q!&Zu033!sc2<!'1\'!%H/&np+03=!s^%fmQ!&V{6>!%D`8S>0!s|&=!s|'!%Df&!s\$Q!&Vv=!%{Q%4S>!&Ak%Q98Q!&UB/;O2S>!&UE8>!'3q+!&UB/?!s>+!&U-?<\O1S>3!#9p'>4foQ<`!$FL$?!t/%!%A5\!s%-57O1!s$KS>5!#vT+>5!%AI758!#{N+58!#uk$>6g03cDg03dbg03f@!wV$g03g^S>7!#<c7!uq/8fo!#zP558O4Q<`O3S>9!v5@!u{8!#z5:O!s%?2@O!v>B!,eh=S>;!v[-;!v8&<!+F@+1fO1S>=Q1KQ>:O1S>!+;]&>=Q>!+;]%>?g03hdg03jBg03k`!{@%!vc8!uS-9HO1S>@O1S>AO1S>B!tc,C!v{53J!#{80!yt2OQ1q!sb%DO1S>E!u_24Q>9O3S>F!w[U!xk+!ve@G!ve-!+>F%>HQ65Q!v;$m>g03n\g040:!v;%!$,'9!u{/I!u{5!+Ab%!tj5!uf6FO3S>J!}RR!vz5!s>2!s82!s+$2RO1S>K!v,/L!t^2!s$>S>!+:z,>M!}v+9F!zD&!+5L$>LO1S>N!}~,>N!w,&Og041Xg0436g044T!z<&JQ15!s+&!#5$<!z8%!&\^'S>Qfq!$Y}52DO4Q>JO3S>Rf2p+03Ap+03@!vpC!vj;!vd86!tP%!$1j;!s$5S>!$1|,>T!vY,@!+Ex&!vY%SO1S>U!vY-!+9l%>Vg0462g047Pg048n!#8Z$>R!vY$R!vY<OQ!vQ/Wfs!$Yp52>O4Q>RO3S>Xf4p+03Cp+03B!zCN2u!uo=Y!uo-!+Xd%>Z!$@b+66g04:Lg04;jg04=H!wz$Q>X!uP$!s+$!&dQ=OQ!#4E$[O1S>\!tC,]fu!#4E9<O1O4S>^Q>XO3S>_f6p+03Ep+03D!$3>?!x{5!sJ'!+Kn&S>`!u};O1S>!$2q,>!$2q$Q6WQ5`Q9SQ9Ug04>fg04@Dg04Ab!wM$Q>_Q15!#Oc+9VQ!&b<$v!tH$!#em$>bfj!#Or-!#dU->_!sO/cf0Q>b!#er6!&b?Dvf0!sq+!$<[1S>d!&bA:vf0Q6WO3S>eQ!&b8+i2i2zLpB212i!&bD%6!&bD/9Q9]Q!&\J36Q!&\B/>feQ!s&+_!yD,!%}k'8!&\N04Q6e!xp+2S>gfEQ9iQ9nf0Q!&T_2Ep!%^x+!&?q06kQ7QQ7RQ>gO2O1S>h!&To&!%w;28Q9dQ>gO3!&Ti79!&Ti/!t[%rQ9sf0Q!&O@2!+}'+H!t[2>h!&O@&!tK39!tK,!&O=5:!&O=/!tK%vQ9wf0Q!&Il2!tF%p+02I!tK6!&Il$!tK3:!tK,!&Ii5;!&Ii/!tK%zQ9{f0Q!&D@2!tF%p+02J!tK6>!tK8;!tK,!&D=5<!&D=1!tM%~Q:3f0Q!&<x6!tL%p!+{K&Lp+02M!%mj1>h!&<x&!&<u2<!t[,!&<u7=!&<u/!t[$:6Q!&764!tO-O5S>i!tM3!&79%!v&3=!tM+!&766>!#RE+!tK+9Q::f0Q!&0Q6!uv-p!+zE&O!v$5!&0Q%!tY3>!tY,!#RZ4f?!&0N1!t[%=Q:>f0Q!&%i6!tV3p+02P!t[6!&%i$!t[3?!t[,!&%f4@!tO%!#N6$fAQ:CQ!%{s4!uy/5S>j!x~4!%{v5@!x{,!%{v/A!t?':Q2<fFQ:GQ:Hf0Q!%u96!ud-p!+uF&R!zM6:!tM5A!tM,!%u6/!}=&!#Sp%fF!%tZ-B!sZ'!#T61fC!u&&!%u6$!sZ0C!v{,!#T,$p+01FfD!xF&FQ!%qg6U!#T,:kQ7UfD!sy'!%qj'EQ9U!#7s&Q:LQ!%o^4Sp+02TO4S>!$|=$=Q:NQ!%n&/RO2S>m!#T+3fE!u7+!t2,!%n2$F!s@,<Q!%kS7OQ!#?l-np+01GQ>_!#IR$V!u`$!#L:6O!#?9,;!s%6<!#EAAS>o!#?C,o!#E5%aQ5WQ!%jW$1pO1S>p!sK&:YQ>p!#Bi%qg04C@g04D^g04F<p+03T!#<?/:\p+01IQ>_!#Gw$Xp+03W!uG$!$=X-!sK'!$=Z,>r!$<0-!sG,!$=\->s!sJ9!$=^->t!sJ9!$=`'>u!sG9!$=b'>v!sG9!$=d,>w!sF6!$=f'>xO2S>yO2S>zO2S>{O2S>|!%jv1:hQ4!vK&!#BU,}f|!#B~'>}!v8&~eQ>~eS?!,mk'!#C<&!#C+$!$DL7?O3eQ>reQ3eQ>sQ>|!$13&!$;s/!tN&=O2S?1f}!tI+?!$:7'S?2eQ?2eS?3!tL3!#Db%!$<7$?1!$<7>>s!tW%tQ>{Q!$:b6!tW&_O2S?4f~!tW,4!xG+?5eQ?5eS?6!tW:!$:~$?4!$:~>>t!tW%uQ>zQ!$9Q3!tT&QO2S?7p!--\$!tW'7!yT%?8eQ?8eS?9!tT:!$9m$?7!$9m;>u!tQ%vQ>y!$8F4!tQ&XO2S?:p+01C!tQ,:!z^%?;eQ?;eS?<!tQ:!$8b$?:!$8b;>v!tQ%wQ>x!$7;6!tS%2?O2S?=p+01D!tS,=!{j'?>eQ?>eS??!tU9!$7Y%?=!$7Y=>we!$6-4!uy&!tL$@p!-,:$!tL'@!|p%?AeQ?AeS?B!uy:!tJ&@!$6J;>x!$5<W!~L'O8ep!-/%&Gp+01H!$1m2!~{+J!~{$!%jY>54!%jY,58!s9+3S?CeQ?Ce!w#:!$P6&!wu&4O2S?D!uh6!sv+!#7#6BO3S?E!tB/FeQ?F!%d`%!%p2+!sJ$!%P=&!%gL'!ue:;1O3Q!%iv4D!%iv+D!,;8$?GeQ?G!uW:!%is'!t|%9MO2S?H!{<7D!uR8;!uE$I!t8&JeQ?J!uM5IQ!%il-!uF;9O3Q!%i$,!uF&>!uF,>!,=D$?KeQ?K!uF:!%iF'!{H&>O2S?!$jI62>!uF99O3S?M!t8&NeQ?N!uF5MQ!%i?'Q!#3e&D!s+$oQ!%Ln$!%L]$!%LE$!%L/$!%Kw3!%V4-?OQ!%K~0!%V4-?PQ!%L,/!%V4=3!%V4JS?!u/+>!u/H!tp%!tY3Q2D!tZ=!%V73S?R!t\9!tY'A!tYa!%V:33Q2>!%V:F1!$qf+!tLJ!wq,f0O4S?S!v652A!t\6!s<$!%VB$?T!v%?W!yeR!tU%U!tj1!#_G,?VQ!t?=!}K+!t?D!%Sg$?V!ue9L!ue8!%V=E!'T]'S?!-+U$!s<%!%V=+?X!t@02!%V=0?Y!sD3!%V=+?Z!v2,2!%V='?[!s<0!%V=%?\!s</!v^1]!t12!ui&FQ54!%gE$?^O6S?_!sJ0!uw%H!sJ,`O6S?aO2S?bO2S?cO2S?dO2S?eO2S?fO2S?gO2!%g=$?XQ?g!%Vc$?YQ?f!%V7$?ZQ?e!%Vc$?[Q?d!%Vy$?\Q?c!%Vc$?]Q?b!%hS$?_Q?af>f=O!%VX7t!%VX/[!%VX/\!%VX/`!%VX$d!%VX$h!%giX2O9S?hep+01Mf2f;f<O3S?i!%gr';^Q!%fq$Hf2f5f1f0f7!#6\2!y/%6!yE,j!s<-!yE-!%\>06!yE2l!sD3!yE-!|f-6!yE,n!s<0!#7c1o!sC/!#7c2p!t:1!#7c=6!#7cLq!#7c2!u~%!um%!uU%!u?%!u/%!tp%!tY3!#7c>6!#7c5r!t\9!#7c2!tYZ!#7c36!#7cW!tLG!wq,!#64$s!v65!#7c36!#7c1t!v%?W!t[H!ye,!tU%u!tj1!#4'-vQ!t?=!#7c-!t?K!%g/'?v!ur9L!ur8!#7pE5!}Q,!,\4$!s<%!}Q-x!t@05!}Q2y!sD3!}Q-z!u;,5!}Q,{!s<0!#7p&|!s</!vk1}!t12!ui%!#7e$~!s?0!ul$?`O6S@0O2S@1O2S@2O2S@3O2S@4O2S@5O2S@6O2!#6{%xQ@6!#7O%yQ@5f<!s1$zQ@4f=!s1${Q@3!#7e%|Q@2!%gJ$?}Q@1!#89%~Q@0fAf@!#7Z8w!#7Z/^!#7Z/_!#7Z/c!#7Z$g!#7Z$k!#7ZX5O9S@7ep+01Pf5f>f?O3S@8p+01QQ!$Y]'!%gS'54Q;zQ=jQ!$Xh4!$X13!$L/$!$X''=nQ5!,|f$fi2j2H!+v=$j!$S1&=t!$Wi9!$W0D!$UY,!sH;q!$U{\<uQ=z!$UqI^!un&!$Uq$`!$Uq5j!$Tw6000!%FH$!w=$!'Ta%!$Tt&@9!y/,!%k$$OO6O9!st$K!s+$!%jr'!sX$i!$Si7>nQ>pO2S@:!,iH$1HQ>_O2f1p+03W!$Sk$VO!$TN6!sX-!%N<%hf0!$$d3<!t3&2!|V$;O4f0!%Mn4!t<F!sl%!%j|$>qO!%j|$!tL%!%jz$@;f0O3!sr6!us%O@!s-$M!s+$N!s+$!%[-:!%[L$!%[4M!t0%!u&9]!up&<Q2ffv!vz$Q!&rG'!#{P$!#Q~03J!$e[&v!,Te$@!#[&5!%d}&F!u]%E!wg9!tB%f!tN$>!tD2!$#<5!%B152S@?!t8I!t/4!$#[%5`O3O2S@@!sm4!vT%OD!v\?W!v\&AQ2fft!%U06<O4S@BQ>X!xj$5p+03D!t2%C!ty9!sq&!%V/&!zq5!%V-:tf0Q!%Zt@!{A7S@C!tdN!%V11tf0!%cN%?O3!{E%S@D!sv4!vh&B!vh?Q!vh&EQ2ffr!$3C5!$-/2R!$l},r!$kj$@F!#YE5>UO2!$3}%O2f!xS$B!ti%A!ua9!tP&!wG=!%gj2!zb'rf0!%DP5S@GQ>U!wE;!t_N!%gk1rf0Q65O3S@H!%ZO%>VO2!wM'!s~4!wJGI!wJ&IQ2ffp!$;:5!wJ3J!~l-p!~l&!%#H5Q>N!wJ%J!#5W+@!ti%?!ui9!tP&!wJ=!%on2!wJ'p!#3-7S@KQ>N!wJ<!t_M!%oo1p!#3G%S@L!wJ'O!wJ-!s~3!wJ'!wD9C!wD&MQ2f!$Cm8^Q>Cg04GZS@NQ1wQ1fO1Q5_O2S@O!w#%FO3S@PO!%mc%?!tI%>!uI9!t6&!w&'Q>FQ@P!v:-!%s',!soH!%fo$!u@%@NQ6_Q>=Q>?O2!tq&QO2!to$!s{6!&#D9>8!v1&R!v18!%eq$>8Q!ut'9O3S@S!u'IR!ut39Q@S!utWR!ut+5`!t^'!ua$9!uaP4!ua&T!ua8!&&#'58!ua$<`!t'8!tm6T!u^2<!%M'6!#9F7oQ<`!#9G41Q58O3!tQ&!vNWT!vN,!&%z,!t;$!%hK,>6O2O3!u^;!#4u%!%uk~!%uk&=|!w_&UQ=2Q8Tp!$ruB!sO%!+[q-!&$Z6a!v{9!#An&!t0W!%AV'!&$],!$t4/!uV8<^!%uK$!$vA8@VeQ!s&-ODi2k2O!#I4$kf0O1i2l1ln200112301021112l!s'$!vs$3!tC9R!vs&WQ2ff^!{T<41O2O4S@X!%{j%p!%X\'!tq$2m!v>9!s|&2!%~E<!{Z;^!%~E941!%~E;!tbQ!{]2^!%~H'!{]%<VO2S@Y!%~S'!t'7!#9696:Q2G!&7:$^!%}Q$@Z!se6S@[eQ@[e!sj;!${\-2G!${\+!ss8!slB6@!sa>!zN7!%y2$^Q!%{M&!t=E!sX'2!%{MT^!%{M8S@\!#GZ-!%{P;!tjM!%{P1^!%{P&S@]Q!%{H1!xZG!%{=$^Q5jO2S@^!s]6S@_eQ!s&-!w18B!w1&C!tH8S@`e!s[=2!%zlT!sR$!%zlT!te4a!te>!#Kd1!tA$!#Ke$!%zd0!s{4b!#9H&]pB012^!s+$!%zTC!s+$`!sLHa!sLH!%zBC!s+$c!sLHd!sLH!%z/I!-|F$4Q5PQ<Ef0!s1&2oQ5EQ5OQ!%xl$!s1$2oQ5FQ5NQ!%x;$!s1$2oQ5GQ5MQ!%wb$!s1$2oQ5HQ5LQ!%w1$!s1$2oQ5IQ5KQ!%vX$!s1$!-7i$5JQ<Kf0!s1&!%v#2!%u_$]!%uZ,<N!yn$!%uKkhQ!%uK`]!s+$7Q2\Q5x!%<|+!%p?1]!%uU%!%p54<O!%X^/<P!s51Q!s5&!$cZ=[O1S@!/fX'S@d!uB8!%l\-<Vg04H:g04IXg04K6!v2&!$a38!t&/e!#=h'<_!&4E$@f!t83!%t\0g04LTg04N2g04OP!t8%<WQ!%lyO!tY'9GO1S@gO1S@hO1S@iO1S@j!tm,kQ!%m1,6;Q@fO3S@l!%lxK@kfaQ@lp!%lx\!$HS1!s+1!+F$6!s$=S@m!$H^+@m!$H9$@n!%8C+!%lG4!+G8$!sc%!$IC'pQ@!$IC$S@pg04PnS@qg04RLS@rg04SjS@s!v2$Q!%b]=@l!$9M&!%bSK@l!%bSF@tQ!%bSE!tM%!#Ku2!sM7!%bS7@uQ!%bS9@l!%bS,@l!%bS&@vQ!%bS2@lO2S@wp!%bS3@wQ!%bS/@!#ss$!sE2!$Ku-@y!sH7!$Ks-@z!sH7!$Kq'@{!sE7!$Ko'@|!sE7!$Km,@}!sD4!$Kk'@~O2SA0O2SA1O2SA2O2SA3!%bS0@l!$Kb'3SA4Q4oQ!%b-7!sN-2!%b-9!%b'/A4!%b'+@w!sb,SA5!%NM$!tG/O!$If3=Cf0QA5!t34!%as&@xeQ3eQ@yQA3!uE3=O3SA6Q4mQ!%aP7!sI%2!%aPIA6p!%aP-@w!$Ma$A7!u<,!%aP7=Hf0QA!$JA4!%aE,@y!u:%zQA!wY4_O3SA8Q4kQ!%`z7!sI%2!%`zIA8p!%`z-@w!$ND$A9!u:,!%`z7=Mf0QA9!u:9!su%@z!u:%{QA1!u:3QO3SA:Q4hQ!%`O7!sI%2!%`OFA:!%`O+@w!$N|$A;!u4,!%`O7=Rf0QA;!yY7!sr$@{!u1%|QA0!u13XO3SA<Q4eQ!%_|7!sI%2!%_|FA<!%_|+@w!$O\$A=!u1,!%_|7=Wf0QA!#qh4!%_q&@|!u1%}Q@~!u122?O3SA>Q4cQ!%_O7!sI%2!%_OHA>!%_O-@w!$P>$A?!u5+!%_O8=\f0QA?!yN7!st&@}e!w93!u-$@Q4aQ!%^|7!sI%2!%^|FA@!%^|+@w!$Pt$AA!w9,!u&9af0QAA!w96!sr%@~!%^qX@w!%^q4@l!%^q$ABQ=cQ!%^F7!sI%!ue$!%^<GAB!s:/!uo&xO2SAC!uo,!%^<7=gf0QAC!uo7!%^15!#9Y$!%^1=!%]s'33Q=iQ!%U;K@kQ@oO2Q!#=,%!#]x1ADeQADe!s`;!#X]-@o!#X],!ss7!slB@p!sa>O!&Le$!%U49!#EJ9!#Co-@pQ@qQ@rQ!#C/&!%O|'@t!%Om/@u!s51vQ!&>a3!#IP/!#Ga+AE!tT8!%'D;g!#F$/AF!#F$+AF!%<B19Ag04UHg04Vfg04XD!u:%!%&o:OQ@iO1SAG!t+,Hfa!#`t52WO4Q@lO3SAI!u-3!+fi'!%%M&Ybg04[@g04\!#YM$!|i&!%%G'!%R+2!|f/AI!#@UD!%%5Ea!so/!#FJ2!%%39!sZ$6WO3Q!+dC2p!%Rh,9U!%Rh'!%%'5!sP%!%%-/AJeQ!s&'!%Rh9!'h?$+02_!%$p:!%Rh7!+V@3!tL+75O3SAK!%RxE!tI+a!%$^;!tD%p!%Rx/!+Pg3!s}%9!+Pj<p!%S,0!tF+c!%$Y;!%S,69!,eu6!+;C,!%S:C!tF+e!%$T;!tA%p!%S:/!+E]3!s}%9!+E`<p!%SG2!tH+h!%$O?!%SG@!+>83!t5%9!+>;>p!%ST0!tV+j!%$J$Q!%S7'!+8/3!s`%9!+82<p!%SD0!t%+l!%$$?!%SD@!+1B3!t3%9!+1E<p!%SQ2!tV+n!%#{?!tQ3p!%SQ/!+&U3!t5%9!+&X;p+03!'sC%!%S^-!$~]>!%S^@!'t_0!t,&!'tb6p+03!'t0%p!%Sk>9d!%Sk<!'tn,p!%Sk79d!%Sk7!'tw$m!$~d'!%SG,9d!%SG5!'q2$:LQ:MQ!%S/':NQ:OQ!%Ry;9!'l}3p+03?!s>,<!%LA8OQ!#:y-LfoQAI!%HE/!%Mf$>?g04^<g04_Zg04a8p!%M<BOQ@hO1SAMO1SAN!t1,O!%M4G!s2'>D!s\%!#]A04QAIO3SAQ!tx1!%Ky'4bVg04d4g04eRp!%Ky>!th/R!%KyGOQ!t[5QO3SAS!%Ktx!%&%1R!tJ/SA!-_kKO1SA!-ZY,AU!%Kq:ATO1SAV!%H>+AV!#`=$AWg04g0g04hNg04il!vw%ASQ15!s+&!#g=<!xu%X!tZ,Y!%Kq8IO4QASO3SAZ!%Kqz!s5+!%O[/A[O1!s$KSA\!vh-\!%L$:A[O1SA!-z%,A!-^Q%A^g04kJg04lhg04nF!}a%AZ!vh$Z!vh<OQ!v`/_!%L$8FO4QAZO3SA`!%L$/!%K#3odg051Bg052`!w0$QA`!tO$!s+$!,0R@OQ@!#HA%SAa!ta,b!%K%'>^QA`O3SAc!%JkW!s5$!%JY?Ad!wI-d!%JY-!%s8%54>g055\g057:!u~$QAcQ!%JY-!%s>$!%JJ>Ac!tY$!#a'%e!%JJ:!%s=6>d!s=9e!%sJ,pB!%Ie52T!%Ie$!%sJ5f6!%sG0AfeQ!s&+c!x&,!%Ie62T!%?$$!%sM9!%IU:2TQ!%IE>71!%IEG!tK+!%s_9!tF%p!%IE2!tK&!%IE:!tK+!%IE@!tK+!%sq9!%IE9!tK&!%IE:!tK+!%IE@!tK+!%t'9!%IE9!tK&!%IE:!tK+!%IEB!tM'!%t=>!%IEC!t[&!%IE:!t[+!%IEB!t[+LQ8RQ!%I$-!t0%!%I$;!t0'!%I$A!t-+!%tD=!%I$C!tY&!%I$:!tY+!%I$B!t[+!%tV=!%I$C!t[&!%I$:!t[+!%I$6!tO$!#D=$fA!#5%%!,|\~!,|\~!,|\1!+DI?!+=c9:BQ:A!+JfV!vY&!,y6:!+Jo'35Q:EQ:D!$lF-1!$cV-!$c\0?Q!%M8-!xW%!,;}$!%M82!xT'!#IP&!%M8&!xO%!%M8&!%z9>!%M8C!~@&!%M87!~=+!%M81!tM$p!%M88!sZ&p!%M83!u&%!%M87!{3+!%M80!|V%F!%z?'!%Ll&!sU&!%Ll,2!'#J'!%yr$Q!%LT'98Q99Q!%LF8!uU+!sd+!%LF&!w>+!%LF;!#A1-gp+01GQAc!%LFb!s%,!#IRGSAh!#A?,h!%LU5RO1SAi!%LU+Ai!#E\%jg058Xg05:6g05;Tp+03T!#?//!%LU&Ac!%LUEAc!$#\,Ak!#~2-!sG,!$#^-Al!sJ9!$#`-Am!sJ9!$#b'An!sG9!$#d'Ao!sG9!$#f,Ap!sF6!$#h'AqO2SArO2SAsO2SAtO2SAuO2Q!%Ko4!#DQ$!%Ko<AkeQ3eQAlQAuQ!%K07Ac!%K0HAl!sp%mQAtQ!%JI7Ac!%JIHAm!sp%nQAsQ!%Ie7Ac!%IeEAn!sm%oQArQ!%I%7Ac!%I%EAo!sm%pQAqQ!%HA7Ac!%HAGApeQ!%G]7Ac!%G]EAq!%G]]Ac!%G];33!%BV4Ac!+38A3!%G],2W!s9+3SAveQA!+8_7Ac!$56&!%GP:!si%!}z7BO3SAw!t5/xeQAx!%Ba3!sJ$!%0t&!%E0'!uX:!%GP9I!uO,I!/YM$AyeQAy!uJ:!%GP%!%GC8I!uE8;!u8$z!t'&{eQA{!u@5z!%GC/!u9;!%GC8F!u9,F!/[L$A|eQA|!u9:!%GC%!%G68F!u999O3SA}!t'&~eQA~!u95}!%G65IQ!%E9+F!s+$!%C^ZI!%4T2!%DuBG!t=a!%Du6F!'t1P!tGG!%Da3IQ2G!tH6!s<$!%3|$B0!tL>1!%FCNU!s2$oQ!sx=!zJ+2!%LBM!#@T+!t,%!uX8L!uX8!%3b?!%DD$!%D3$!%Cs$!%C]$!%CM3!tO+SB1Q!%CR02WO4SB2!tb0!#x2&;FQ33!%C%$B3O6SB4!sJ0!tp%H!sJ,5O6SB!wX$7O2SB8O2SB9O2SB:O2SB;O2SB<!%CM,B<!%CM'B;!%CM'B:!%CM'B9!%CM$B1QB8!%CB$B2QB7!%3[$B4QB6f@f?O!%2q7!%CM^?heQ!%BaIIQ!%?]+!~/'!%>&X!~/5!%?AAG!t=a!%?A6!~/Q!tGH!%?,3!~/66!~/2=!tL>1!%@gN!%>{2!{T%>Q!t0=!~?/!%>vK!~?0B>!uh9L!uh8!~?Aw!t=$x!s+$y!s+$z!s+$!%=t2!~?-?Q!%=y0!ui%!+Cg05!tb&!~4%A!s?0!te$!~%%BO2SBCO2SBDO2SBEO2SBFO2SBGO2SBH!%=t,BH!%=t'BG!%=t'BF!%=t'BE!~4%B?QBD!~U%B@QBC!%>#$BAQBBfCfB!~%9!%=t^@7eQ!%=0<33Q;zQ!%8{hAgQAiO2SBI!%6{'Ac!%7eG!sX-2!%8{AAg!$oc$BJ!%8{^Ag!%8{%AjO!%8{4BJ!%8{~!%8{ZAb!up&KQ2ffv!vz$!%6T$!$ts'!#C^1!%,5%!%8q[BK!%7_'71Q!%8:G!sY2!%7~WA_!u_&LQ!%7~,@BQA!$zn$!%6/DBLQ!%6WGBLQ!%6/XAY!tq&MQ!%6/HAZ!$Df&!%5}7A!'iU$AZO!%5}H!tF'2!%5}D@GQA]!%5W]!t9'!%5W-!%5K'A^!%5K`A!$zi%BNQ!%5KHAS!{<+!%5A6AV!vf%SO!%5AH!tF'2!%5AD@KQAV!%4s]!t9'!%4s-!%4g'AW!%4gZAO!v`&OQ!%4g<AO!%1\&AQO3SB!%4RH!sy'!$t^'AQQB!%4RV!so'!%4R'AO!%1\$AQO!%1\MA!+-^%BQQ!%4?<AL!ua+IO3SBR!tpIQ!ua3IQBR!uaWQQ!%4?0AL!ua&I!ua:!xL$!%0Z~!%0Z&AH!v]&S!$eD$AIO2SBTQAKp!$NFBBSQBT!$E?/!%0d8AIQ!%0dY!t0:!$Hm&!%0dPAE!u`&U!u`%!$LG4<4!$LG%!$nv$!$Q@D!sq'!y7+@l!s}7!$}R6!$U:$!+2;;@l!%7p4!tbQ!%/<1!t>$!+-^+!u\=!#3X9@k!%4B$!$UH8BVeQ!s&-!$T#%k!%WF&!%47O@e!wn&!%47/<=Q@fO!%3vKB!%3v2@f!#5[5!%&49@fQ!+&iA@f!%-?ZB!%3{+!%-?0@f!%Nu+!ua>!we;d!vS&X!vS/@X!%/-=!tj6XQ!%1oB!{5+@\!%7#&!%1C\!t>'!zi/@]Q@Y!%16S!+,X$5qO2Q!%148BYeQBYe!s`;!$]%-5q!$]%,^!u@I!sl0r!sa>ODQ@`eQ@aeQ!%/H~!%/H~!%/H~!%/H,n21!sD'!'9T%1!sFFi2m1o!vs$mi2n3LS!#;x$ni2o3LG!s3%oi2p3LT!s3%!+HQ$]i2q3LA!$KH$qi2r3LA!$KF$ri2s3LA!'2S$si2t3LA!%e`$ti2u3LA!,L\$ui2v3LT!';:$vi2w3LT!st%wi2x3LA7!s3$xi2y1!#=O$y!s+$Oi2z3HS!#=\$z!s+$fi2{3HS!#PW${i2|3H!u<&|i2}3RT!#lE$}i2~3RT!#Xe$~!xXCi303RT1pB0130!sS?2!sS$12XN!sR$1i323XB!t4$32!t4E33XB!t4%3!sSE43XA!t$%4!sSE53XA!t$%5!yUCi363XS!t$%6!sS'1!sS<73XS!t$%7!sS?212S!~X52!1%{%!11]&2p!18,'!~T$1WO3e!t8$u!s+$t!}JHs!sLHr!||Hq!sLH]!sLHp!sLHo!sLHn!sL=i385Hret!x1%8i394Hret!s4$9i3:5Hprom!s5$:i3;5Hspal!s5$;i3<4Hsp!s`%<i3=5Hz!sR'=i3>3Hsp!s3$>i3?6Hpcei!s`%?i3@3Hp!tp$3@i3A4H!s{'Ai3B3Hpb!s3$Bi3C5Hro!sz&Ci3D3Hnx!s3$Di3E6Hbits!tN%Ei3F5!s6$!s5$Fi3G4HtyD!s4$Gi3H4HtyC!s4$Hi3I7Hlens15!s7$Ii3J7Hcode!ss&Ji3K6!s7%!s6$Ki3L5Hof!sE&Li3M4Hof!sC%Mi3N3Hwf!s3$Ni3O3Hc!s3%Oi3P3Hl!s3%PfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f!~^%Ii3Q4C_lfi3R4C_cfi3S4C_wfi3T5C_ofsi3U6!s/$2i3V7C_!u&$i3W8!s1&2i3X8C_!uc%i3Y5C_tyCi3Z!s/$Di3[6C_bitsi3\7!s0%2i3]4C_nxi3^6C_roomi3_4C_pbi3`5C_pali3a4C_p0i3b7C_!xH$i3c4C_spi3d6C_zromi3e5C_sp2i3f6C_s!s^$g6C_p!sC$h5C_reti3i6!s/$2n>0!s#0!zi'I113Q13R13S13T13U13V13W13X13Y13Z13[13\13]13^13_13`13a13b13c13d13e13f13g13h13ii3j2C'pB213ji3k5KFAIL!wg$ki3l5KBODY!s5$!zN$2[!s+$Z!s+$!s>$2!+AF$R!s+$W!s+$V!s+$U!s+$T!s+$Q!s+$Pi3m3Hm!zn%!0%@$!s2$2w!s+$vi3n2HP!sD$ni3o2Hh!s2$oi3p1!sn$3pi3q2M!{&%!13K$!13]$li3r2R!|3%ro").
Qed.

(* [comment removed for export] *)
Lemma entry_write2 : forall M base n f i lo a0 a2,
  mem_arr 4 R_segs M base i f ->
  mem_arr 4 R_segs M (base + 4 * (i + 1)) (n - (i + 1)) (fun j => f (i + 1 + j)) ->
  mem_u16 R_segs M a0 lo -> mem_u16 R_segs M a2 0 ->
  a0 = base + 4 * i -> a2 = a0 + 2 -> 0 <= i < n -> base + 4 * n <= OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.ZStep.two64 -> 0 <= base -> 0 <= lo < 65536 ->
  mem_arr 4 R_segs M base n (zfupd f i lo).
Proof using.
  intros M base n f i lo a0 a2 H1 H2 Hlo Hhi -> -> Hi Hn Hb Rlo.
  eapply mem_arr4_fill; [exact H1 | | exact H2 | lia | lia].
  change 4%nat with (2 + 2)%nat. rewrite Z_to_le_bytes_add. unfold mem_u16 in *.
  apply mem_is_app; [exact Hlo | | rewrite two64_eq in *; lia | rewrite !length_Z_to_le_bytes; cbn; rewrite two64_eq in *; lia].
  rewrite length_Z_to_le_bytes. change (Z.of_nat 2) with 2.
  replace (Z.shiftr lo (8 * 2)) with 0 by (rewrite Z.shiftr_div_pow2 by lia; symmetry; apply Z.div_small; lia). exact Hhi.
Qed.

(* [comment removed for export] *)
Definition slots (M : mem) (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z) : Prop :=
  mem_u64 R_segs M (sp + -8) v1 /\ mem_u64 R_segs M (sp + -16) v8 /\ mem_u64 R_segs M (sp + -24) v9 /\
  mem_u64 R_segs M (sp + -32) v18 /\ mem_u64 R_segs M (sp + -40) v19 /\ mem_u64 R_segs M (sp + -48) v20 /\
  mem_u64 R_segs M (sp + -56) v21 /\ mem_u64 R_segs M (sp + -64) v22 /\ mem_u64 R_segs M (sp + -72) v23 /\
  mem_u64 R_segs M (sp + -80) v24 /\ mem_u64 R_segs M (sp + -88) v25 /\ mem_u64 R_segs M (sp + -96) v26 /\
  mem_u64 R_segs M (sp + -104) v27.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma epilogue_s : forall Rb l M MD T v v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27,
  m_halted MD = None -> zget_l Rb l kSP = sp + -192 -> zget_l Rb l kA6 = v ->
  slots M v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 -> Z.land v1 (-2) = v1 -> 0 <= v1 < OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.ZStep.two64 ->
  (forall R', zget_l R' [] kA0 = v -> zget_l R' [] kSP = sp -> zget_l R' [] kRA = v1 ->
     zget_l R' [] kS0 = v8 -> zget_l R' [] kS1 = v9 -> zget_l R' [] kS2 = v18 -> zget_l R' [] kS3 = v19 ->
     zget_l R' [] kS4 = v20 -> zget_l R' [] kS5 = v21 -> zget_l R' [] kS6 = v22 -> zget_l R' [] kS7 = v23 ->
     zget_l R' [] kS8 = v24 -> zget_l R' [] kS9 = v25 -> zget_l R' [] kS10 = v26 -> zget_l R' [] kS11 = v27 ->
     zget_l R' [] kGP = zget_l Rb l kGP -> zget_l R' [] kTP = zget_l Rb l kTP ->
     OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs v1 (zupd R' []) M MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd Rb l) M MD) T.
Proof using C zc ret pb p wf cf bits nx codes lens_ofs lf ty.
  intros Rb l M MD T v v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 Hh LSP LA6 HSL Hev Hv1 K.
  remember (zget_l Rb l kGP) as vgp' eqn:EG. remember (zget_l Rb l kTP) as vtp' eqn:ET. symmetry in EG, ET.
  pose proof C as C'. open_itc C'. zkeys. clear Hprom HtyC HtyD Hpb Hlf Hcf Hwf Hlens15.
  unfold slots in HSL. destruct HSL as (M1 & M8 & M9 & M18 & M19 & M20 & M21 & M22 & M23 & M24 & M25 & M26 & M27).
  zrebase.
  zstep Rfd.                                       (* [comment removed for export] *)
  do 13 (zstep Rfd).                               (* [comment removed for export] *)
  zstep Rfd.                                       (* [comment removed for export] *)
  zret Rfd.                                        (* [comment removed for export] *)
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
  all: zreg.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma setbits_s : forall Rb l M MD T rv,
  m_halted MD = None -> pregs3 Rb l -> zget_l Rb l kA4 = pb -> zget_l Rb l kA7 = rv -> mem_wr R_segs M p 7176 ->
  (forall R' M', pregs3 R' [] -> zget_l R' [] kA6 = 0 -> mpost R_segs M M' pb (pb + 4) 0 0 -> mem_u32 R_segs M' pb rv ->
     OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd R' []) M' MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x66c)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx codes lens_ofs lf ty.
  intros Rb l M MD T rv Hh HP LA4 LA7 Wp K.
  pose proof C as C'. open_itc C'. unfold pregs3 in HP. destruct HP as (LSP & LGP & LTP). zkeys. clear Hprom HtyC HtyD Hlf Hcf Hwf Hlens15. unfold ZSEP in Hpb.
  pose proof (mpost_stable R_segs M pb (pb + 4) 0 0 ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(rewrite two64_eq; lia)) as HST.
  assert (HAG : framed (fun X => mpost R_segs M X pb (pb + 4) 0 0) M) by (apply mpost_refl).
  zrebase.
  zstep Rfd.                                       (* [comment removed for export] *)
  zstep Rfd.                                       (* [comment removed for export] *)
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (K Rx Mx) end.
  all: try kauto. all: try close_pregs3. all: exact HAG.
Qed.

Lemma it_room_ge : 128 <= it_room ty.
Proof using C zc ret sp pb p wf cf bits nx codes lens_ofs lf. destruct ty; cbn; unfold ENOUGH_LENS, ENOUGH_DISTS; lia_std. Qed.
Definition rsT : list (Z * Z) := [(p + 1384, 5776); (p + 160, 8); (pb, 4)].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma break_tail_s : forall st Rb l M MD T,
  m_halted MD = None -> CR Rb l -> SR st Rb l -> zget_l Rb l kS8 = t_len st - t_drop st ->
  CM M -> SM st M -> SP st ->
  0 <= t_len st - t_drop st <= 15 -> 0 <= t_used st < 65536 -> 0 <= t_huff st ->
  (t_huff st <> 0 -> 0 <= t_next st + t_huff st < 1444) ->
  (forall R' M', pregs3 R' [] -> zget_l R' [] kA6 = 0 -> mpostL R_segs M M' rsT ->
     mem_arr 4 R_segs M' (p + 1384) 1444
       (arr_get (if negb (t_huff st =? 0) then arr_set (t_tbl st) (t_next st + t_huff st) (code_pack 64 (t_len st - t_drop st) 0)
                 else t_tbl st)) ->
     mem_u64 R_segs M' (p + 160) (p + 1384 + 4 * (nx + t_used st)) -> mem_u32 R_segs M' pb rt ->
     mem_wr R_segs M' (sp - 192) 192 -> mem_wr R_segs M' p 7176 ->
     mem_arr 2 R_segs M' (p + 168) 320 lf -> mem_arr 2 R_segs M' (p + 808) 288 (arr_get work1Ar) ->
     OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd R' []) M' MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x638)) (zupd Rb l) M MD) T.
Proof using C zc ret cf.
  intros st Rb l M MD T Hh HC HS LS8 HM HSM HP Hhb Hused Hhuff Hfit K.
  pose proof C as C'. open_itc C'. open_cmem HM. open_smem HSM. open_spure HP. zkeys. xaddr.
  clear Hprom HtyC HtyD Hlf Hcf Hwf Hlens15 LOWR DROPR.
  (* [comment removed for export] *)
  assert (J80 : forall RJ MJ, CRB RJ [] -> zget_l RJ [] kT5 = t_used st ->
            mpost R_segs M MJ (p + 1384) (p + 7160) 0 0 ->
            mem_arr 4 R_segs MJ (p + 1384) 1444
              (arr_get (if negb (t_huff st =? 0) then arr_set (t_tbl st) (t_next st + t_huff st) (code_pack 64 (t_len st - t_drop st) 0)
                        else t_tbl st)) ->
            mem_wr R_segs MJ (sp - 192) 192 -> mem_wr R_segs MJ p 7176 ->
            mem_arr 2 R_segs MJ (p + 168) 320 lf -> mem_arr 2 R_segs MJ (p + 808) 288 (arr_get work1Ar) ->
            mem_u64 R_segs MJ (p + 160) (p + 1384 + 4 * nx) ->
            OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x658)) (zupd RJ []) MJ MD) T).
  { intros RJ MJ HCJ JT5 HPO HtblJ WfJ WpJ HlensJ HworkJ HnextJ.
    clear Hcnt Htbl Wf Wp Hlens Hwork Hnext HslD HslL Hext Hbase. open_cregsB HCJ. zkeys.
    pose proof (mpost_stable R_segs MJ (p + 160) (p + 168) 0 0 ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(rewrite two64_eq; lia)) as HST.
    assert (HAG : framed (fun X => mpost R_segs MJ X (p + 160) (p + 168) 0 0) MJ) by (apply mpost_refl).
    zrebase.
    zstep Rfd.                                         (* [comment removed for export] *)
    zstep Rfd. zstep Rfd. zsetreg (4 * t_used st) ltac:(symmetry; apply zext32_x4; lia).   (* [comment removed for export] *)
    zstep Rfd. zsetreg (p + 1384 + 4 * (nx + t_used st)) ltac:(lia).
    zstep Rfd.                                         (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (setbits_s Rx [] Mx MD T rt Hh) end.
    all: try kauto. all: try close_pregs3.
    intros R' M' HP' LA6 HPO2 Hbits'.
    destruct HPO2 as [HA2 HW2].
    eapply K; try eassumption.
    - (* [comment removed for export] *)
      pose proof (framed_mpostL_trans2 R_segs M M MJ rsT _ _ _ _ (mpostL_refl R_segs M rsT) HPO ltac:(left; cbn; left; lia) ltac:(right; lia)) as F1.
      pose proof (framed_mpostL_trans2 R_segs M MJ _ rsT _ _ _ _ F1 HAG ltac:(left; cbn; right; left; lia) ltac:(right; lia)) as F2.
      exact (framed_mpostL_trans2 R_segs M _ M' rsT _ _ _ _ F2 (conj HA2 HW2) ltac:(left; cbn; right; right; left; lia) ltac:(right; lia)).
    - eapply mem_arr_magree; [exact HA2 | eassumption | unfold ZSEP in Hpb; lia | lia].
    - eapply mem_u64_magree; [exact HA2 | eassumption | lia | rewrite two64_eq; lia | unfold ZSEP in Hpb; lia | lia].
    - apply HW2. assumption.
    - apply HW2. assumption.
    - eapply mem_arr_magree; [exact HA2 | eassumption | unfold ZSEP in Hpb; lia | lia].
    - eapply mem_arr_magree; [exact HA2 | eassumption | unfold ZSEP in Hpb; lia | lia]. }
  pose proof (mpost_stable R_segs M (p + 1384) (p + 7160) 0 0 ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(rewrite two64_eq; lia)) as HST.
  assert (HAG : framed (fun X => mpost R_segs M X (p + 1384) (p + 7160) 0 0) M) by (apply mpost_refl).
  open_cregs HC. open_sregs HS. zkeys. zrebase.
  destruct (Z.eq_dec (t_huff st) 0) as [H0|HN0].
  - zbr Rfd true.                                      (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (J80 Rx M) end.
    all: try kauto. all: try assumption.
    rewrite H0. cbn [Z.eqb negb]. exact Htbl.
  - zbr Rfd false.
    specialize (Hfit HN0).
    destruct (arr4_hole R_segs M (p + 1384) 1444 (arr_get (t_tbl st)) (t_next st + t_huff st) Htbl ltac:(lia)) as [HT1 HT2]. clear Htbl.
    zstep Rfd. zstep Rfd. zsetreg (4 * t_huff st) ltac:(symmetry; apply zext32_x4; lia).   (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    zstep Rfd.                                         (* [comment removed for export] *)
    match goal with
    | Ho : mem_u8 _ ?Mc _ 64, Hb : mem_u8 _ _ _ (t_len st - t_drop st), Hv : mem_u16 _ _ _ 0 |- _ =>
      pose proof (entry_write Mc (p + 1384) 1444 (arr_get (t_tbl st)) (t_next st + t_huff st) _ _ _ _ _ _ HT1 HT2 Ho Hb Hv
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Htbl;
      clear Ho Hb Hv HT1 HT2
    end.
    apply mem_arr_arr_set in Htbl; [| rewrite TL; lia].
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (J80 Rx Mx) end.
    all: try kauto. all: try assumption.
    destruct (Z.eqb_spec (t_huff st) 0); [lia|]. cbn [negb]. exact Htbl.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma max0_s : forall Rb l M MD T,
  m_halted MD = None -> PR Rb l -> mx = 0 ->
  mem_wr R_segs M p 7176 -> mem_arr 4 R_segs M (p + 1384) 1444 cf -> mem_u64 R_segs M (p + 160) (p + 1384 + 4 * nx) ->
  mem_wr R_segs M (sp - 192) 192 -> mem_arr 2 R_segs M (p + 168) 320 lf -> mem_arr 2 R_segs M (p + 808) 288 wf ->
  (forall R' M', pregs3 R' [] -> zget_l R' [] kA6 = 0 -> mpostL R_segs M M' rsT ->
     mem_arr 4 R_segs M' (p + 1384) 1444 (arr_get (arr_set (arr_set (tblA cf) nx (code_pack 64 1 0)) (nx + 1) (code_pack 64 1 0))) ->
     mem_u64 R_segs M' (p + 160) (p + 1384 + 4 * (nx + 2)) -> mem_u32 R_segs M' pb 1 ->
     mem_wr R_segs M' (sp - 192) 192 -> mem_wr R_segs M' p 7176 ->
     mem_arr 2 R_segs M' (p + 168) 320 lf -> mem_arr 2 R_segs M' (p + 808) 288 wf ->
     OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd R' []) M' MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x6d8)) (zupd Rb l) M MD) T.
Proof using C zc ret bits.
  intros Rb l M MD T Hh HP Hmx0 Wp Htbl Hnext Wf Hlens Hwork K.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys. clear Hprom HtyC HtyD Hlf Hwf Hlens15.
  pose proof it_room_ge as HRG.
  assert (Htbl' : mem_arr 4 R_segs M (p + 1384) 1444 (arr_get (tblA cf))).
  { eapply mem_arr_ext; [exact Htbl|]. intros j _. symmetry. apply tblA_get. }
  clear Htbl.
  pose proof (mpostL_stable R_segs M rsT ltac:(cbn; unfold ZSEP in Hpb; rewrite two64_eq; lia)) as HST.
  assert (HAG : framed (fun X => mpostL R_segs M X rsT) M) by (apply mpostL_refl).
  destruct (arr4_hole R_segs M (p + 1384) 1444 (arr_get (tblA cf)) nx Htbl' ltac:(lia)) as [HT1 HT2]. clear Htbl'.
  zrebase.
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  match goal with
  | Hlo : mem_u16 _ ?Mc _ 320, Hhi : mem_u16 _ _ _ 0 |- _ =>
    pose proof (entry_write2 Mc (p + 1384) 1444 (arr_get (tblA cf)) nx 320 _ _ HT1 HT2 Hlo Hhi
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(lia)) as Htbl;
    clear Hlo Hhi HT1 HT2
  end.
  apply mem_arr_arr_set in Htbl; [| unfold tblA; rewrite arr_len_init; cbv [N_CODES]; lia].
  destruct (arr4_hole R_segs _ (p + 1384) 1444 _ (nx + 1) Htbl ltac:(lia)) as [HT1 HT2]. clear Htbl.
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  match goal with
  | Hlo : mem_u16 _ ?Mc _ 320, Hhi : mem_u16 _ _ _ 0 |- _ =>
    pose proof (entry_write2 Mc (p + 1384) 1444 _ (nx + 1) 320 _ _ HT1 HT2 Hlo Hhi
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(lia)) as Htbl;
    clear Hlo Hhi HT1 HT2
  end.
  apply mem_arr_arr_set in Htbl; [| rewrite arr_len_set; unfold tblA; rewrite arr_len_init; cbv [N_CODES]; lia].
  zstep Rfd.                                           (* [comment removed for export] *)
  zstep Rfd.                                           (* [comment removed for export] *)
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (setbits_s Rx [] Mx MD T 1 Hh) end.
  all: try kauto. all: try close_pregs3.
  intros R' M' HP' LA6 HPO2 Hbits'. destruct HPO2 as [HA2 HW2].
  eapply K; try eassumption.
  - exact (framed_mpostL_trans2 R_segs M _ M' rsT _ _ _ _ HAG (conj HA2 HW2) ltac:(left; cbn; right; right; left; lia) ltac:(right; lia)).
  - eapply mem_arr_magree; [exact HA2 | | unfold ZSEP in Hpb; lia | lia].
    change (code_pack 64 1 0) with 320. exact Htbl.
  - eapply mem_u64_magree; [exact HA2 | | lia | rewrite two64_eq; lia | unfold ZSEP in Hpb; lia | lia].
    match goal with H : mem_u64 _ _ (p + 160) ?v |- _ => replace (p + 1384 + 4 * (nx + 2)) with v by lia; exact H end.
  - apply HW2. assumption.
  - apply HW2. assumption.
  - eapply mem_arr_magree; [exact HA2 | eassumption | unfold ZSEP in Hpb; lia | lia].
  - eapply mem_arr_magree; [exact HA2 | eassumption | unfold ZSEP in Hpb; lia | lia].
Qed.
End S7IT6.
End FXG.
