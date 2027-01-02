(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK Require Import ZTac ZMem ZCall ZCallL ZArr ZArr4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.IK6 Require Import IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S Require Import S_It0 S_It3_free S_It4_free S_It5_free S_It6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6U Require Import Base T_It1 T_It2 T_It3 T_It4 T_It5 T_It6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ItCovPre ItCovStep ItCovLoop.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_T_It7 () := KReplay.lz_vm "#$@~C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive03C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3I6S5S_It03mxAI!t?+4Init5Logic2eq00!s@29Datatypes4bool00!tT\8ZlibSpec6zmodel;ItableModel:itm_reject!t-l8Inftrees=it_left_check!vdk4cntAK!vKA2!uCynot_enough!wSx8itm_used!vIk5rootAI!stcU5T_It23itc00!|@G!|eH1!{q83and00C<!u%h73FXG5U7IT72PW!wzx7itm_st0!#3&lnA!|8ltbl!ssl6work1!yc]!|g<4ItSt00!t#l<InflateState8codetype00K!t/~ype01!#9|=!#6[l6ZIface7arr_getI!#:|>0!#5\t5t_sym!xsu6ItStep!u%w7it_step!~]}ctx!#7XklensAK!v~|1!#AE?1!u=cK65IDefs6N_LENS!suk7N_CODES!tmnWORK!}g<3add!#35~yp!#E+^!t/3@!xS'Coverage7it_room!#EB8or00!up<6modulo!w/k:STATE_SIZE!syk9DEXT_ADDR!tslROM_LO_ALL!v6<4land!|J@3!#Ei<list01I4!t&&9micromega:ZM!s1';!t?%!u=$!#J&>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op203!spE1K!urA!sF=6option!tZ8!ut35!wG<8B!sJ&C!z8@CZ!sT$Checker_sou!{P/!#Q\11!#N7A1!t:A=!t:0C!zf<4findC!tS78eq_ind_r!|}B!vY7!|};!xaE5Psatz06!sOK2!tl<3nat!sEC1!u2N1!~i@3!sD@1!{QI5!{QE3!zgF!#Y=k9lensA_get!sxd!#R8%:mxmn_facts!#>R<ltb!#Dqw=!#UL&_pow2!tN=pow!{x86!{x%!#Hbt5ItCtx!#MOm!t$3!#MH<3su!w3m8ItCovPre7N_range!t$u1N!szl!#OG-len!#Jwkwork!#Uck9!st$!tn$!zQ75proj1!w,u?!#b++_specI!#</B0!tRu5count!s~vkraft!#>QC!|B=8ltb!v4A8BoolSpec00C!#<+;andb!sD<3or!}No!~m&<!#M'&_eq!tJ=4negb!#38<eqb!#L^74True!#Gx3!zf&False!#cZ-!s_41!{G89!s_$_ind!#@R'4Bool!s'$;andb_true_r!#N#<ltb_ge!#<ID7!#K<=N!#@I7!sg24!#=|H1!u{83a!#HS$!sA62ex0!~Bm9!{n$Loop2IS!s|rStep5N_pos!#:it!#cD$!u~w3IS!zt92ex!#`iy!#9f^!wA=2Lf!t|u6t_huff!t}rMath2h!t}v7t_!#9-p!t~,4rem!w#ywork!t#l!#@f%4znth!#<+t1W!uxxdrop!#59vdr!t}xcurr!t}wcu!t}xnext!t}wnx!t}x!#}0_!t}>us!t}u5t_low!t|w!#gC]!t|?min!~tu9sort_spec!#FP<snd!#5:r3ar!~>v7it_sor!#JA<4prod!#?qm!#7X&p!uEq!wb&4offs!z_rStep7W!#U;q!{b,4tri!#8]v9trip_pos!#Peu3max!~ewNF!~extbl!t|v6newbl!#@Zs7arr_se!#:bv4FILL!s~wLINK".
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section U7IT7.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6U.T_It2.itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 208 zc.

#[local] Abbreviation PR := (pregs p lens_ofs codes pb sp vgp vtp (cty ty)).
#[local] Abbreviation cA := (arr_get (cntA lf lens_ofs codes)).
#[local] Abbreviation cntAr := (cntA lf lens_ofs codes).
#[local] Abbreviation mx := (mxA lf lens_ofs codes).
#[local] Abbreviation mn := (mnA lf lens_ofs codes).
#[local] Abbreviation rt := (rootA lf lens_ofs codes bits).
#[local] Abbreviation offsAr := (offsA lf lens_ofs codes).
#[local] Abbreviation work1Ar := (work1A lf lens_ofs codes wf).
#[local] Abbreviation X := (itm_ctx ty (lensA lf) lens_ofs nx (rootA lf lens_ofs codes bits) (mxA lf lens_ofs codes)).
#[local] Abbreviation st0 := (itm_st0 (mnA lf lens_ofs codes) nx (rootA lf lens_ofs codes bits) (cntA lf lens_ofs codes) (tblA cf) (work1A lf lens_ofs codes wf)).

(* [comment removed for export] *)
Definition FP : list (Z * Z) := [(sp - 208, 208); (p + 144, 8); (pb, 4); (p + 792, 576); (p + 1368, 5776)].
Definition FPS : list (Z * Z) := [(sp + -208, 104); (p + 144, 8); (pb, 4); (p + 792, 576); (p + 1368, 5776)].

(* [comment removed for export] *)
Definition pf (M : mem) : Prop :=
  mem_wr R_segs M p 7160 /\ mem_arr 2 R_segs M (p + 152) 320 lf /\ mem_arr 4 R_segs M (p + 1368) 1444 cf /\
  mem_arr 2 R_segs M (p + 792) 288 wf /\ mem_u64 R_segs M (p + 144) (p + 1368 + 4 * nx) /\ mem_u32 R_segs M pb bits /\
  mem_arr 2 R_segs M AddrU.d_inflate_table__lbase 31 (arr_get lbase_a) /\ mem_arr 2 R_segs M AddrU.d_inflate_table__lext 31 (arr_get lext_a) /\
  mem_arr 2 R_segs M AddrU.d_inflate_table__dbase 32 (arr_get dbase_a) /\ mem_arr 2 R_segs M AddrU.d_inflate_table__dext 32 (arr_get dext_a).
Ltac open_pf H :=
  unfold pf in H;
  let a := fresh "Wp" in let b := fresh "Hlens" in let c := fresh "Htabl" in let d := fresh "Hwork" in
  let e := fresh "Hnext" in let f := fresh "Hbcell" in let g := fresh "Hlb" in let h := fresh "Hle" in
  let i := fresh "Hdb" in let j := fresh "Hde" in
  destruct H as (a & b & c & d & e & f & g & h & i & j).

Lemma pf_frame : forall M M' lo hi, pf M -> mpost R_segs M M' lo hi 0 0 -> zc <= lo -> pf M'.   (* [comment removed for export] *)
Proof using C ret sp codes lens_ofs ty.
  intros M M' lo hi HP [HA HW] Hlo. pose proof C as C'. open_itc C'. unfold ZSEP in Hpb. open_pf HP. unfold pf. split_conj.
  - apply HW. exact Wp.
  - eapply mem_arr_magree; [exact HA | exact Hlens | lia_std | lia_std].
  - eapply mem_arr_magree; [exact HA | exact Htabl | lia_std | lia_std].
  - eapply mem_arr_magree; [exact HA | exact Hwork | lia_std | lia_std].
  - eapply mem_u64_magree; [exact HA | exact Hnext | lia_std | rewrite two64_eq; lia_std | lia_std | lia_std].
  - eapply mem_u32_magree; [exact HA | exact Hbcell | lia_std | rewrite two64_eq; lia_std | lia_std | lia_std].
  - eapply mem_arr_magree; [exact HA | exact Hlb | lia_std | lia_std].
  - eapply mem_arr_magree; [exact HA | exact Hle | lia_std | lia_std].
  - eapply mem_arr_magree; [exact HA | exact Hdb | lia_std | lia_std].
  - eapply mem_arr_magree; [exact HA | exact Hde | lia_std | lia_std].
Qed.

(* [comment removed for export] *)
Lemma slots_fps : forall M M' v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27,
  slots_t sp M v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 -> mpostL R_segs M M' FPS ->
  slots_t sp M' v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27.
Proof using C zc ret wf cf bits nx codes lens_ofs lf ty.
  intros M M' v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 HS [HA HW]. pose proof C as C'. open_itc C'. unfold ZSEP in Hpb.
  unfold slots_t in *. destr_conj HS. split_conj.
  all: eapply mem_u64_magreeL; [exact HA | eassumption | lia_std | rewrite two64_eq; lia_std | cbn; lia_std].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma acc2 : forall M0 M M' a1 b1 a2 b2,
  framed (fun X => mpostL R_segs M0 X FPS) M -> mpost R_segs M M' a1 b1 a2 b2 ->
  in_some a1 (b1 - a1) FPS \/ b1 <= a1 -> in_some a2 (b2 - a2) FPS \/ b2 <= a2 ->
  framed (fun X => mpostL R_segs M0 X FPS) M'.
Proof using. intros. eapply framed_mpostL_trans2; eassumption. Qed.
Lemma accL : forall M0 M M', framed (fun X => mpostL R_segs M0 X FPS) M -> mpostL R_segs M M' (rsL p sp) ->
  framed (fun X => mpostL R_segs M0 X FPS) M'.
Proof using.
  intros M0 M M' HF HP. eapply framed_mpostL_trans; [exact HF | exact HP |].
  intros x Hx. cbn in *. lia_std.
Qed.
Lemma accT : forall M0 M M', framed (fun X => mpostL R_segs M0 X FPS) M -> mpostL R_segs M M' (rsT p pb) ->
  framed (fun X => mpostL R_segs M0 X FPS) M'.
Proof using.
  intros M0 M M' HF HP. eapply framed_mpostL_trans; [exact HF | exact HP |].
  intros x Hx. cbn in *. lia_std.
Qed.

(* [comment removed for export] *)
Lemma safe_sort : mx <> 0 -> itm_reject ty mx (it_left_check cntAr) = false ->
  it_sort_ok (lensA lf) lens_ofs codes offsAr 288 = true /\
  (it_not_enough ty (itm_used rt) = false -> it_loop_ok (Z.to_nat (codes + 1)) X 288 320 1444 st0 = true).
Proof using C zc ret sp pb p.
  intros Hmx Hrj.
  pose proof (it_safe_sort ty (lensA lf) lens_ofs codes (tblA cf) nx bits (workA wf) (it_safe_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ (itc_old _ _ _ _ _ _ _ _ _ _ _ _ _ _ C))) as S.
  cbv zeta in S. unfold mxA, cntA, rootA, mnA, mxA, cntA, offsA, work1A, offsA, cntA in *.
  specialize (S Hmx Hrj). destruct S as [S1 S2].
  unfold workA, lensA, tblA in S1, S2 |- *. rewrite !arr_len_init in S1, S2. cbv [N_WORK N_LENS N_CODES] in S1, S2 |- *.
  split; [exact S1 | intros Hne; exact (proj2 (proj2 (S2 Hne)))].
Qed.

Lemma fin_fp : forall M M1 M', mpost R_segs M M1 (sp + -208) sp 0 0 -> mpostL R_segs M1 M' FPS -> mpostL R_segs M M' FP.
Proof using C zc ret wf cf bits nx codes lens_ofs lf ty.
  intros M M1 M' HP [HA HW]. pose proof C as C'. open_itc C'.
  pose proof (framed_mpostL_trans2 R_segs M M M1 FP _ _ _ _ (mpostL_refl R_segs M FP) HP ltac:(left; cbn; left; lia_std) ltac:(right; lia_std)) as [A1 W1].
  split; [| intros a n Hw; apply HW; apply W1; exact Hw].
  intros x Hx. rewrite (HA x); [apply A1; exact Hx|]. cbn in Hx |- *. lia_std.
Qed.

Lemma cA_zero : codes = 0 -> forall j, arr_get cntAr j = 0.
Proof using. intros Hc j. rewrite cntA_eq, Hc. unfold cntK. rewrite itm_count_k_0 by lia_std. apply it_zero_count_spec. Qed.

Lemma tbl_max0_range : forall j, 0 <= j < 1444 ->
  0 <= arr_get (arr_set (arr_set (tblA cf) nx (code_pack 64 1 0)) (nx + 1) (code_pack 64 1 0)) j < 4294967296.
Proof using C zc ret sp pb p wf bits codes lens_ofs lf ty.
  intros j Hj. pose proof C as C'. open_itc C'.
  rewrite !arr_get_set. destruct (_ && _); [apply code_pack_range|]. destruct (_ && _); [apply code_pack_range|].
  rewrite tblA_get. apply Hcf. exact Hj.
Qed.
Lemma tbl_brk_range : forall st, (forall j, 0 <= j < 1444 -> 0 <= arr_get (t_tbl st) j < 4294967296) ->
  forall j, 0 <= j < 1444 ->
  0 <= arr_get (if negb (t_huff st =? 0) then arr_set (t_tbl st) (t_next st + t_huff st) (code_pack 64 (t_len st - t_drop st) 0) else t_tbl st) j < 4294967296.
Proof using.
  intros st H j Hj. destruct (negb _); [|apply H; exact Hj]. rewrite arr_get_set. destruct (_ && _); [apply code_pack_range | apply H; exact Hj].
Qed.
Lemma tblA_range : forall j, 0 <= j < 1444 -> 0 <= arr_get (tblA cf) j < 4294967296.
Proof using C zc ret sp pb p wf bits nx codes lens_ofs lf ty. intros j Hj. pose proof C as C'. open_itc C'. rewrite tblA_get. apply Hcf. exact Hj. Qed.
Lemma workA_range : forall j, 0 <= j < 288 -> 0 <= arr_get (workA wf) j < 65536.
Proof using C zc ret sp pb p cf bits nx codes lens_ofs lf ty. intros j Hj. pose proof C as C'. open_itc C'. rewrite workA_get. apply Hwf. exact Hj. Qed.
Definition PW (s : ItSt) : Prop :=
  ty = CODES -> exists j, 0 <= j < ItCovPre.N (lensA lf) lens_ofs codes /\ ItCovLoop.IS ty (lensA lf) lens_ofs codes rt nx j s.
Lemma codes_inv : 1 <= mx -> itm_reject ty mx (it_left_check cntAr) = false -> it_not_enough ty (itm_used rt) = false ->
  PW st0 /\ (forall s, PW s -> ty = CODES -> arr_get work1Ar (t_sym s) < 20) /\
  (forall s s', PW s -> it_step X s = ItCont s' -> PW s').
Proof using C zc ret sp pb p cf.
  ltac2:(KReplay.run1z (kr_t_T_It7 ()) [] "#%JUp%1p%2p%3p%4p'2p'3g0000S10g000LS11g000jS12O1g001Op,2lfp,8lens_ofsp,5codesO3S13O2g002[S14g0035S15g003US16p,2tyQ13g0055S17g006U!sr?8O1S19O3g007bS1:O3Q14Q!sw$8BS1;!sw$g009bg00;@!sq;p,4bitsO4S1<O1S1=O2Q1:O3p,1Cg00<NS1>!sq$!sg=2nx!sl&p,2cfp,2wfp,1pp,2pbp,2spp,3retQ!vJ$=\S1?Q!s%'g00>AS1@!s4$@Q12O1!s$1S1Ap,2zcO>Q!tWn!sz%g00>fS1Bg00?AS!uf$@Vg00B3!w??D!t7$Q1<Q18g00C?S1E!t>$!xo$DL!tn>wfO4S1FO6S1GO1S1HQ!tK$E[S1IQ1Cf0O1Q!y1$G4S1J!x0'HUS1KO3S1Lg00J6S1Mg00JRS1Ng00KjS1OQ1Fg00LHS1Pf2O1O3Q11!w%'!vy%!vv+S1QO1S1RO2pB1000!s+%i201spB1120S1SQ1I!s%$Cf1!t_'M`S1Tg00O;S1Ug00PU!tl'R2S1V!uj$O1!ul0!vC'3O6S1Wf2!{b$S@S1Xf1O1O3S1YQ1Cf2O1!tX112s'!tY$1!t_'ZO2S1[O2S1\f0Q1OQ1BQ!}6$T[S1]f0O2S1^Q1Mf0g00U9S1_O2O2!sL%Q1]!tk$!tB$2Q1M!s4+!vB-!s%M!vf$S1`!s,%aO1S1bO1S1c!zv3!sG%dO1S1eO2!w4'i221i!uM$2!u>'!u/+VHS1f!u/3c!u/0c!u/]d!to7!t{1gO1!tx,!ts:WX!tp3w!tp0!s4%Q!uj/!sp'!sV%!y7+O2!x2%XgS1h!|y72Q1_O!s^+!s;'S1iQ10!s6'!v%7@Q1`O1S1j!uT1kO2S1l!uG1!s},O2S1m!t#$2lfQ!t_0f1O2S1nO1S1o!t>$@!s%'!x{&pO1S1qO1S1r!uj00Q1L!vH%!t}0@Q!ti%S1!uE$t!sI$4Q1O!#4j%!sK$!sz$uO3!t~$m!u{$oQ1u!t-1O2S1v!s9'!sj$!#3:'YDO3!tG3bO1!sS,0!s9$2O1!#8O&2!sU$!tP&r!w?,2nx!s3&h!s3$g00Ze!t5$!xd%f!~6$\GS1w!u='2pb!sT$1p!wf1q!wV+2!#:L%!sS;@!sS$S1x!sV,O2!sX%g00\aS1y!sX+!};$zO2Q1]O3Q1M!u+$1p!u',1pg00]AO2S1{!#9B$!uF,zcQ1AO2p,2s!sX+g00^T!t%$cO!xj$|!s\,!sO$!}7UgO1!s$?S1}!vk%4!x^$y!t4&!uK,w!th${g00_f!tu&|!u[%!v5-a9!#:}$g00aW!tE$!#8D$2!s=%O3!}m-!s7$!}j%!#=1%!uHR!s%%}!uNA!s$&!ts$Og00b5S1~g00bUS20O1g00cAS21Q!s3'aS22Q1O!}$$23g00d?S24Q1O!sE$d]S25g00eAS26!s;'elS27g00fKS28Q28g00fkS29g00gKS2:Q!sQ&Q27Q!sG$Q!sB%oS2;!tc%hZS2<!w>$2O2S2=g00i=S2>g00idS2?!sA$kO2S2@O4g00jGS2AO7S2Bg00jgS2CQ28O1Q25!t:7Q!tQ9Q!tL$Q!t+&]O2S2DQ2>Q2=O4Q!t,%EQ!t$&g00kIS2F!sn9EQ2BO7O8O8g00km!sK,9O2S2Gg00lOf0f2g00mAS2H!#DQ$m[S2I!yR&5g00n;f0f2O2Q2IO3dg00ng!th%f1O3O4S2Ji234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB01!ta$Q10f0!vg$!zB%!xS%K!zR+f!wD$LQ10f2!w6&M!#@30pB1126!#7\+fCfDO3i277__arith!tH$7!sx$iQ1l!z4$Q1mg00oFS2N!s4$o!#8P,!t_$rO2S2OO2i281z!t|$8fKQ1n!sN$O!y9%odS2PQ20g010DS2Qg0110S2R!sD$11YS2S!s1%2BS2TQ!s%$g012aS2UO1O1S2VO1S2WO2Q!s[$Q!sV$Q2VO2S2X!s4'UO2S2YO3O3g013@S2ZO2Q!tF$Q2Q!s_1TQ2WO1!su3TQ!t=$2Q2YO3S2[O3Q!sj$1~!|p$O3O3Q!||+13lS2\!s^$!s+%!}0$3O2f2g014JS2]!y_$O4f1Q!s2+Q!}E&!{T<F!{kV!{`%!}:%!#4d%2S2^!{p&!scB^g014hS2_!sh'`O2S2`!sc&O7Q!}V^g015OS2a!t7$=Q2`O3!ty$!}l%!#611Q!#5H+S2bO2S2c!u8+!tQB!~I+!v^_!tt+^O3S2d!v\IdQ2_Q!tw+!#3N$O8Q2GQ2J!~H%!~<%!~3%!~'%i294__x2!s4$9i2:4__x3!s4$:Q!|D'Q1BQ2KQ1Mf1!~8%e!#<M&f1f3O2Q2bO2Q2L!~^+Q1hf3f4O2S2fO2Q1MQ2f!sK$!~c4!~i+!s+$9!s+$:!~u-2!#CC/fHfIO6!~y%O!#F8+Q1o!t4%1o!#F+%fEf2f1!#=|&!#D432O2O1Q1rO2p-!#KK$!|d%!|`'Q23!|'D!wQ@=!yq-rO2S2g!#8Y'h!yXD!#8k:g0162S2i!sE7f3O6!z[/!#9W<hO7S2j!y0G;4__p!#8C$;!vF&2!xz&f!#JW%!#82'!u[$k!#826!s+$;f0!#Nm&!wQ24O2O1S2l!x#$Q2l!yy$!tW%7i2<2H0!s2$<i2=1H!s1$=Q1!#8M$!#Q`&Q1nO3S2mg016!s:%Q1nO2O6i2>2Hs!u7$>!s+$!xZ%m!yO,2m!{0%2m!u9$!#Ha0g017h!#WMip,2zcp,1CfgO?!tN$B!#I-,Q1D!|`&DQ13O!|r$n!sI'3!v|&o!s]6<O2S2p!s9$<!sM&qO2S2r!sO'D!sJ&s!#Ef&<Q15!#5d$9;S2t!#JD'3O2!s2,n010!s#$2000!vS%5!xm$tQ1Df0O2f0Q1D!sL1i2?1r!wg$?O3S2uO2S2vO2S2wO2S2x!yF&nQ2xQ1\f0!s1'BQ2oQ2w!s:&!s1%BQ2rQ2v!s:&!s1%BQ2sQ2u!s:&sQ2u!}q'!}t6!#;K,!vj$y!#;=-S2z!~;g!#:q&S2{!~0[!~$94O6S2|!#;pB!tR$!#3\+}!~[F{Q2}!#8d$!~XA!#8Z$!~V01!#Cy$!#Cn$~Q1Bf3Q2k!#7%&f2f3O2S30Q10f3!|X3!#816;f0Q2p!zL$Df2f6O5!#Cv+2sQ2qO2g019X!sH$!#7EW!#<jV!#>I'!#@D$31!#I<032Q2h!w-/j!vhC!sv$!}h/f0O2S33Q2OO2S34!#6K$Q10f1!#4-46f0Q1<f7O2!#;7+!}z%=g01;;S35!#@F&!#Wc$36!~K%37O3g01;XS38!sV%!s+$4!}{$!#gr$f0O!#gA%!#GK$xQ37f0O6!sL1Q37!sM&Q!#H@$37!sp%g01<4S39g01=NS3:!#ig%!#aq@g01>hS3;f!v++O2O7Q!sdJQ3;!tM$!wd,<O7S3=!u9'Q2HQ39Q3=O2Q1=f1!uB%39Q1WQ3=O3S3>eQ3>g01?E!t::!#?Y%FfEO5!#8q'g01@_!sW@O3S3?O2S3@Q10Q3?!#\w-!vV&1k!|P%Q3?!xp%A!u'%p-0!|o,!#J<2XQ!#Il5S3B!#5=2!s+%yf2Q!#I\7S3C!|;[|!#5_G!#HmM!#5^O5O6!tNB`!tN$@!tN6B!#5<Pi2@4__p!#G+$@!w\01Bf2Q2~O2Q1Bf4Q2MO2Q2M!#53@!s+$@f0Q1iQ3@!#`F'3?f1fH!#F>&g01B3S3D!#<{$CKS3E!#ml$!{C$Fg01DY!s7'6!yR%Q3FO2Q1Lg01EkQ1tQ1vfZf!y-$i2A1E!u5$AQ1LQ1t!#aR&Lg01FF!{XAJfIO5!~5%GhS3G!w7%17g01HJ!{bBO1Q15Q!sZ'2tQ35Q36!#?r$3Hg01Ib!sh@Q1rO4S3IO2Q2C!sk$g01K:S3JQ1O!~S$HQ3IO2O2!#?U0S3KO3Q38!tI+19!s1,!#4s$!#w-'f0O3Q1:O3i2B1o!vD$Bp+01AQ3K!#5L-!sW+Q!t'$1:!t0%!#e`%Q1J!sO+f0!sL0i2C2ty!t#$Cf0Q1Kf2!s|-Q1K!sz1!yp&!sE,f0!vc3Hf1!v0,Q!v'-f!y5$L!v,3!t%&g01K\Q3H!#qX$1L>S3MQ1M!s8&!#Hz$3HO2!t2&2O2O3!s2&3O2!tS$!sV'4!sV%4!sV%!t{%!tp$!u+$!t|+f1!tt86O2S3N!tt3g01LbS3!#Dw$]f0!ts$M@S3Pg01M]!vG$KO2S3Qg01O<S3Rg01OZS3Sf6!#9',!#bd$2Ii2D2lci2E3lftn10112D00021012E00Q!#|7'Of7Q3HO3i2F3Hrj!}V$Ff1!u`&5!uV+2I!xc,!s4%5Q15p-0f0g01P7g01PSS3Ti2G1bn0112G!#F}+H1e!xp$Hg01Q0Q1:!yq$3Tg01QL!tU&8!tU$f0!#=j%=!sW$Fi2I1K!s1$I!#y,$0f5!w=0!vO&Q3NO2Q3PQ3QQ3RQ3Sf5!v44!u6-!s],!wY$7O2O2S3UQ!#ac$5!t'%f0!#>F+Gf0Q3Ug01QkQ3U!#3~$!tO%U!zw0B!vM'tf1!#?0'Q10!#Uu$!#4$$S3VQ2~!sO,!#T=%:O3S3W!#4K%3WQ3!#6C%g01RJ!st%f1n20!yM'1!v{$!v~$J1!|p%Ji2K1x!s1$K!t`&3V!xA$J!s+$!|\$!uk'9O2S3Xf1!tn$Q3XQ1]O!#b%$!#UHug01RjQ!#Dx'36!{F$SM!#p<$3S3Y!#\3J!#]^@Sk!t,$YQ2=!#][%D!t#4!t{Ag01TNQ!t^+!#;tD!vQ$0f0!zU&0Q3L!vi&!{>$2!{>$!#;\4f0f;f5f1O!sy%7!s+$F!{b'!s2%0!s+'!{c$n2002!|f%010211000!s'$f2O1i2L2b!#Ug$L!s+$G!|O'M2mm!s2$Mi2N2kk!s2$NQ3I!#8M%!tG-Fi2O2LC!s2$O!#;y,4!vs$I!u@-g01U5S3ZQ1HQ1[!#<:$UPS3[!{o-!#yv'Q3?!|o%\g01UjS3]!#FV>!#;C&<p,2nxf0Q1GO8O2i2P1j!tb$P!{&$Z!#E^'!#mo$3^!#uk$!t;&Q!t3O!sk$GO8S3_g01W@!#>R@KfJp+01B!#?b$!#Vo&3?!|L[32!#dFfD!#d8HDQ2_!#Nw+O7!{DG33Q1BQ!w#'f1!#NL53?f1!#NL&!{&%!#M-/!wSRg01XY!xH%Q!$3O-]!w4$@!s%sxO1!s$Y!#6M$18Q!$51'Q1FO<O8!vZ$8g01Z2!uoE!yg+Q1<f8!{\%6!sy-!#F|'f3O>Q1=f7O6Q3_eO4O4!}['He!{x$SQ1ZQ!$5{,Lf1f!#om$[IS3`!}S,3\!wZPf0f3O8O!#I|$PO2Q!sra4!sr,!yj$!#Op$FQ1Pf4!$7>$R!#_/$!t-Z6O8O2S3a!#45%!#kg%!#45'b!svQ1f7O8!tv38!tv0!#x'&3O2Q1Mf3!t9+c!t9Q4f:O8!#?+&OQ1Pf;O1f5!$$b%!$%7$1[cS3df;!xE$];S3e!ytA5O4!sf1^QS3f!sf&_jS3gQ!siBO3S3hf5!$-M$!tj'!#N]&a@S3if;!$'_$z!sH&OQ34!u:'!~e%if=O1f1O3g01bZS3jQ3?Q3hf7f1O4!#9L&i2Q1lpB112Q!sm'\!sm/g01d2S3k!sr-eKS3!$4]$]g01f`!u?Dmf1O4S3n!#=&,122!v>/h4S3o!v>&iMS3p!x&Cf5O!wi2jcS3q!si&l<S3r!siUmRS3s!si&nkS3t!yXI5O6!sn020AS3u!sn%21ZS3v!tYGS3w!sl130S3x!sl&4HS3y!uGQ!#^v,w!#G;'!#\5'25^S3z!yZ'0Q!s2%Q3HO2!s$;!}E3<!}E0!|K'=O1f7!zs0df>O1!{VCf8!|A0Q3f!s\%gQ3hf8!{m6Q3if>!{hE@!zt%Q!{c+:!{c/!{^>Q3k!sc,!zx;Q3o!tu%!znE8!z'0Q3q!s_%r!s_Ts!s_%!zZJ8!zZ0Q3u!sd%v!tEGS3{!sb0x!sb%y!u%Q!zF-{!zF3Q3z!x3'0!s2&!zAA2NQ1Of9!wl$!zL,!#YH$R!#:~%8g0276!z+AZfY!#=z,BO7g028Rg028oS3|Q3|g02:C!sj@g02;]!sP%<=Q1O!}^$=R!#5cA!tD,O4O4O3S3}Q3|!{B2f0O2Q3F!{=,!zX0f2f1O3S3~!zV6OQ3A!sp'~!{/'!u^+1O3S40!sZ1O2O2i2R5work'pB212R!|x4}!t]&S41!|::}!t&%2!ta4S43!td042Q!tP3S44O2S45!x@0;!#3a+41Q45Q1BQ43Q44!sL0?!sL-!sC$!#my%!tc'BO3S4!#P<$!t|-1FfCO3S47!#NI$!#kv&1OQ46O2Q!#:z&Q3mfBO4S48f1fBf>O!#_+&!sn-BO3Q48!#nP+!sa-CO4S4!zh&f0!z]1>i!z]AdfCf?O6!|6,49!#6~$49!ya+2O2fLfHO1Q1t!#gG+!#kW,!#k0E!#iFE!#t4$sO2!#V'J!#l+\_!#l+8!s]F!ts%R!ts+!#yL]1!uc$!#yJ%e!#E2$2Q!$W<2!#NC$!s+$!#y9+!#5%%!xr-FO4S4:O2!#5s'4:f1f2!#yV&!s+$<!#Nz%!zM$6i2S2W!u+%Si2T3_H0!ts$Ti2U2L!yX%U!#]0$n21!#]-+!s/&!sF$=i2V2_H!s2$V!sR'!#W]$!sR1!$-=$Pf?!~z$!v2%Vi2W4Hsy!#Wf$W!se=i2X3HIS!sM$Xi2Y2H!#V%$Y!sY+!tl:!#KK$!sL712K!tf'!u4%!#tG$!$/T'!$[B/YQ1Lf2f!{P$!#M0_5!#M|83a!s:%S4;!s;&4;!#M8_8O8!yo$Q!#L{T9O8!u[b:!u[/f0Q!#M<T<O8g02@D!#ScEXfWp+01Of>f9O1Q1<fE!sl%?f5f=!xh$@g02A\S4<!tRN5f=Q1U!#}9Gg02C9!#<yC<O7S4=f=O2O9Q38Q1TQ1UQ1Wf>O2!s3$4Q1Tf0Q1UQ4=f?O2S4>!#9$%2Q2N!#}x$Q39!sO%Q1Uf0f?O2Q!sL/H!s|&4=f>O2S4?O2Q1WfCO6Q1Xf=O1f;!#9M%T!s7&Q4?!#9G%TQ4>!s+$!vDO8f@f0O!#51$2f1Q1Xf>O1f0O6!snQ7f?!sb&O9Q1BQ1MQ1hf8!$%&,4@!#_h%!#Co%g02DOS4A!t3HQ4@O6!#D<'!#]CO4@f?!#Ta'3|Q3kf?O1!#I#%O3!s<%g02EeS4B!sA$15!s8%G=S4C!thG5g02HWS4!#Sw$2IoS4E!wJOQ4B!t[$8S4F!$]5&!#G`E!tI$O2g02KGS4G!v,KO6O4Q4F!#u4,100O3!#GZ%!#3?`A!#3?1!xu%:!xu,!xr1Q!xmK1hf;!yb/H!x|\HfB!x|2B!x|%C!x|,Q4B!s<$!xw$Q!xrGHO5Q!xm$Q!xhP;Q4B!tG$8S4I!xhPHO5O2Q!xcLH!xc%I!xc:!wVW<!wV/J!wV\JfC!wV2C!wV%D!wV1C!wVPJ!wVY<Q4B!tG$8S4K!wVPJ!wVQJ!wV%K!wV7!}9bE!}93!xGS>!#}-,!xDZ1hf?!y5/LfF!xS2F!xS%G!xS1F!xSPL!xSY?Q4B!tG$8S4M!xSPL!xSQL!xS%M!xS8!vqV@!vq/NfG!vq2G!vq%H!vq1G!vqPN!vqY@Q4B!tG$8S4O!vqPN!vqQN!vq%O!vq5!|DbI!#Fp2!wbRB!wb,fI!w_2J!w_%K!w_1J!w_O1hfC!xl/P!wnYCQ4B!tV$8S4Q!wnPP!wnQP!wn%Q!wn7[!wn_L!#tG-hfD!v3/R!$#Z/4R!#XS%R!$#WW4RfKO8!$Sn=!$SOa!$cl&31O3S4SQ2_!$S],4T!$^g[Q2|!$RmE!$$=D4S!#Za&4T!#Xq]MQ1hf!$Lc,!$5`$BQ2K!#w1$!$dc,2!x:/U!x'&Uf3O!$SWF1MfE!#E2$3?fEf:fA!#Y,&f1!#|u'Ti2Z4HIS'!s4$Z!#X;>!#Vy'V!sLCi2[1!#Vx$[!#XM>\2TP!t_$\!#Y@$!s2'012X!s+$!#XXo!%3W%ei2]3Hst!s;$]!s+$!#Xm$!$c`$0O4O4i2^2HK!sc$^i2_4HC19!s4$_i2`3HNw!s3$`i2a2NR!s2$ai2b3Hcx!s3$bi2c4Hf!$v,%ci2d4Hpo!s[%di2e5Hroo!sC%!$>a$Vi2f3MM!wX%f!uE21!v|5g3MM!#R~$g!sSEh3MM!~}%h!wS2!sS6i3MM!v#%i!sS?2!sS$j3Hl!#ih$ji2k3Hc!s3%ki2l5Hret!tD%li2m4Hre!w8%mi2n5Hpro!#^]$ni2o5Hspal!s5$oi2p4Hs!$N8%pi2q5Hz!sR'qi2r3Hsp!s3$ri2s6Hpcei!s`%si2t3Hp!u?%ti2u4H!s{'ui2v3Hpb!s3$vi2w!wF$!sz%wi2x3Hn!$>}$xi2y6Hbits!tN%yi2z5!s6$!s5$zi2{4HtyD!s4${i2|4HtyC!s4$|i2}7Hlens1!~[%}i2~7Hcode!ss&~i306!s7%pB0130i315Hof!sE%31i324Hof!sC%2i333Hwf!s3$3i343Hc!s3%4i353Hl!s3%5fHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2!x@$Ii364C_lfi374C_cfi384C_wfi395C_ofsi3:6!s/$2i3;7C_!u&$i3<8!s1&2i3=8C_!uc%i3>5C_tyCi3?!s/$Di3@6C_bitsi3A7!s0%2i3B4C_nxi3C6C_roomi3D4C_pbi3E5C_pali3F4C_p0i3G7C_!xH$i3H4C_spi3I6C_zromi3J5C_sp2i3K6C_s!s^$L6C_p!sC$M5C_reti3N6!s/$2n>0!s#0!{1'I113613713813913:13;13<13=13>13?13@13A13B13C13D13E13F13G13H13I13J13K13L13M13Ni3O2C!{b$3Oi3P3Hn!~5$3P!xg$Fi3Q4Hm!%%e$3Qo").
Qed.
End U7IT7.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
Ltac open_pf H :=
  unfold pf in H;
  let a := fresh "Wp" in let b := fresh "Hlens" in let c := fresh "Htabl" in let d := fresh "Hwork" in
  let e := fresh "Hnext" in let f := fresh "Hbcell" in let g := fresh "Hlb" in let h := fresh "Hle" in
  let i := fresh "Hdb" in let j := fresh "Hde" in
  destruct H as (a & b & c & d & e & f & g & h & i & j).
Ltac zkeys_all := cbv [kRA kSP kGP kTP kT0 kT1 kT2 kS0 kS1 kA0 kA1 kA2 kA3 kA4 kA5 kA6 kA7
                   kS2 kS3 kS4 kS5 kS6 kS7 kS8 kS9 kS10 kS11 kT3 kT4 kT5 kT6] in *.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Theorem itable_t : itable_spec_at R_segs A_ITABLE_T 208.
Proof using.
  unfold itable_spec_at, A_ITABLE_T.
  intros Rb l M MD T ty p lens_ofs codes nx bits pb sp ret zc lf cf wf.
  intros Hh LA0 LA1 LA2 LA3 LA4 LA5 LSP LRA Hret Hret2 Hpb Hpal Hp0 Hpceil Hsp Hzrom Hsp2 Hspal Hprom
         Wf0 Wp0 Hlens0 Htab0 Hwork0 Hnext0 Hbits0 Hlb0 Hle0 Hdb0 Hde0 Rlf Rcf Rwf
         Hofs Hofs2 Hc0 Hc288 Hl15 HtyC HtyD Hb1 Hb15 Hnx Hroom K.
  cbv [o_lens o_next o_work o_codes N_LENS N_CODES N_WORK STATE_SIZE LBASE_ADDR LEXT_ADDR DBASE_ADDR DEXT_ADDR
       o_lenbits o_distbits ROM_LO_ALL it_fp] in *.
  set (vgp := zget_l Rb l kGP). set (vtp := zget_l Rb l kTP).
  assert (C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6U.T_It2.itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 208 zc).
  { constructor; cbv [N_LENS N_CODES N_WORK STATE_SIZE o_lenbits o_distbits ROM_LO_ALL DEXT_ADDR]; try assumption; try lia_std. }
  pose proof (C192 _ _ _ _ _ _ _ _ _ _ _ _ _ C) as C192v.
  assert (PF0 : pf lf nx bits cf wf p pb M) by (unfold pf; split_conj; assumption).
  (* [comment removed for export] *)
  assert (FIN : forall R' M' rv (T' W' : arr) tab' b',
    resA ty lf lens_ofs codes nx bits cf wf = (rv, T', tab', b', W') ->
    zget_l R' [] kSP = sp + -208 -> zget_l R' [] kGP = vgp -> zget_l R' [] kTP = vtp -> zget_l R' [] kA6 = rv ->
    slots_t sp M' ret (zget_l Rb l kS0) (zget_l Rb l kS1) (zget_l Rb l kS2) (zget_l Rb l kS3) (zget_l Rb l kS4)
          (zget_l Rb l kS5) (zget_l Rb l kS6) (zget_l Rb l kS7) (zget_l Rb l kS8) (zget_l Rb l kS9)
          (zget_l Rb l kS10) (zget_l Rb l kS11) ->
    mpostL R_segs M M' (FP p pb sp) ->
    mem_arr 2 R_segs M' (p + 152) 320 lf -> mem_arr 4 R_segs M' (p + 1368) 1444 (arr_get T') -> mem_arr 2 R_segs M' (p + 792) 288 (arr_get W') ->
    (forall i, 0 <= i < 1444 -> 0 <= arr_get T' i < 4294967296) -> (forall i, 0 <= i < 288 -> 0 <= arr_get W' i < 65536) ->
    mem_u64 R_segs M' (p + 144) (p + 1368 + 4 * tab') -> mem_u32 R_segs M' pb b' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrU.f_inflate_table + 0x858)) (zupd R' []) M' MD) T).
  { intros R' M' rv T' W' tab' b' ER LSP' LGP' LTP' LA6' HSL HPL Hlens' Htab' Hwork' RT RW Hnext' Hbits'.
    eapply (epilogue_t ty lf lens_ofs codes nx bits cf wf p pb sp ret zc C R' [] M' MD T rv ret); try eassumption.
    intros R'' FA0 FSP FRA FS0 FS1 FS2 FS3 FS4 FS5 FS6 FS7 FS8 FS9 FS10 FS11 FGP FTP.
    assert (RES : it_ret (resA ty lf lens_ofs codes nx bits cf wf) = rv /\ it_tbl (resA ty lf lens_ofs codes nx bits cf wf) = T' /\
                  it_table (resA ty lf lens_ofs codes nx bits cf wf) = tab' /\ it_bits (resA ty lf lens_ofs codes nx bits cf wf) = b' /\
                  it_work (resA ty lf lens_ofs codes nx bits cf wf) = W').
    { rewrite ER. repeat split; reflexivity. }
    unfold resA, lensA, tblA, workA in RES. cbv [N_LENS N_CODES N_WORK] in RES. destruct RES as (E1 & E2 & E3 & E4 & E5).
    assert (RV3 : rv = 0 \/ rv = 1 \/ rv = -1).
    { pose proof (res_phases ty lf lens_ofs codes nx bits cf wf) as PH. rewrite ER in PH.
      destruct (mxA lf lens_ofs codes =? 0); [injection PH; intros; lia_std|].
      destruct (itm_reject _ _ _); [injection PH; intros; lia_std|].
      destruct (it_not_enough _ _); [injection PH; intros; lia_std|].
      destruct (it_loop _ _ _); injection PH; intros; lia_std. }
    eapply (K R'' M' (arr_get T') (arr_get W')); cbv zeta; rewrite ?E1, ?E2, ?E3, ?E4, ?E5; try assumption.
    all: try (intros; reflexivity).
    unfold kept_eq. cbv [zget_l alookup] in FSP, FS0, FS1, FS2, FS3, FS4, FS5, FS6, FS7, FS8, FS9, FS10, FS11, FGP, FTP.
    rewrite FSP, FGP, FTP, FS0, FS1, FS2, FS3, FS4, FS5, FS6, FS7, FS8, FS9, FS10, FS11. subst vgp vtp.
    repeat split; first [reflexivity | symmetry; assumption | assumption]. }
  pose proof (it_safe_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ (itc_old _ _ _ _ _ _ _ _ _ _ _ _ _ _ C)) as SAFE.
  (* [comment removed for export] *)
  eapply (it_prologue_t Rb l M MD T sp ret vgp vtp (zget_l Rb l kS0) (zget_l Rb l kS1) (cty ty) (p + 152 + 2 * lens_ofs) codes (p + 144) pb (p + 792)
            (zget_l Rb l kS2) (zget_l Rb l kS3) (zget_l Rb l kS4) (zget_l Rb l kS5) (zget_l Rb l kS6) (zget_l Rb l kS7)
            (zget_l Rb l kS8) (zget_l Rb l kS9) (zget_l Rb l kS10) (zget_l Rb l kS11) Hh); try assumption; try reflexivity; try lia.
  intros R1 M1 QSP QGP QTP QA0 QA1 QA2 QA3 QA4 QA5 HPO1 Wf1 S1 S8 S9 S18 S19 S20 S21 S22 S23 S24 S25 S26 S27 Hcnt0.
  assert (HSL1 : slots_t sp M1 ret (zget_l Rb l kS0) (zget_l Rb l kS1) (zget_l Rb l kS2) (zget_l Rb l kS3) (zget_l Rb l kS4)
          (zget_l Rb l kS5) (zget_l Rb l kS6) (zget_l Rb l kS7) (zget_l Rb l kS8) (zget_l Rb l kS9) (zget_l Rb l kS10) (zget_l Rb l kS11))
    by (unfold slots_t; split_conj; assumption).
  clear S1 S8 S9 S18 S19 S20 S21 S22 S23 S24 S25 S26 S27.
  pose proof (pf_frame _ _ _ _ _ _ _ _ _ _ _ _ _ C M M1 _ _ PF0 HPO1 ltac:(lia)) as PF1.
  assert (HAGS1 : framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) M1) by (apply mpostL_refl).
  assert (PR1 : pregs p lens_ofs codes pb sp vgp vtp (cty ty) R1 []) by (unfold pregs; split_conj; assumption).
  (* [comment removed for export] *)
  assert (KC : forall Mc, pf lf nx bits cf wf p pb Mc -> mem_wr R_segs Mc (sp - 208) 208 -> mem_arr 2 R_segs Mc (sp + -136) 16 (arr_get (cntA lf lens_ofs codes)) ->
            framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) Mc ->
            T_It2.Kleft ty lf lens_ofs codes bits p pb sp vgp vtp Mc MD T /\ T_It2.Kmax0 ty lf lens_ofs codes p pb sp vgp vtp Mc MD T).
  { intros Mc PFc Wfc Hcntc HAGc. pose proof PFc as PFc'. unfold pf in PFc'.
    destruct PFc' as (Wpc & Hlens1 & Htabl0 & Hwork1 & Hnext1 & Hbcell0 & Hlb1 & Hle1 & Hdb1 & Hde1). split.
    - (* [comment removed for export] *)
      apply (left_t ty lf lens_ofs codes nx bits cf wf p pb sp ret vgp vtp zc C Mc MD T Hh Hcntc).
      + (* [comment removed for export] *)
        unfold T_It2.Kneg. intros R' HP' LA6 Hrj Hmx1. open_pregs HP'.
        eapply (FIN R' Mc (-1) (tblA cf) (workA wf) nx bits); try eassumption.
        * rewrite res_phases. destruct (Z.eqb_spec (mxA lf lens_ofs codes) 0); [lia|]. rewrite Hrj. reflexivity.
        * eapply slots_fps; [exact C | exact HSL1 | exact HAGc].
        * eapply fin_fp; [exact C | exact HPO1 | exact HAGc].
        * eapply mem_arr_ext; [exact Htabl0|]. intros; symmetry; apply tblA_get.
        * eapply mem_arr_ext; [exact Hwork1|]. intros; symmetry; apply workA_get.
        * apply (tblA_range _ _ _ _ _ _ _ _ _ _ _ _ _ C).
        * apply (workA_range _ _ _ _ _ _ _ _ _ _ _ _ _ C).
      + (* [comment removed for export] *)
        apply (offs_t ty lf lens_ofs codes nx bits cf wf p pb sp ret vgp vtp zc C Mc MD T Hh Wfc).
        intros R3 M3 HP3 LT0 LT1 LA7 LT2x HPO3 Hoffs Hmx1 Hrj.
        assert (Hmx0 : mxA lf lens_ofs codes <> 0) by lia.
        destruct (safe_sort _ _ _ _ _ _ _ _ _ _ _ _ _ C Hmx0 Hrj) as [SOK LOOPOK].
        pose proof (pf_frame _ _ _ _ _ _ _ _ _ _ _ _ _ C Mc M3 _ _ PFc HPO3 ltac:(lia)) as PF3.
        destruct PF3 as (Wp3 & Hlens3 & Htab3 & Hwork3 & Hnext3 & Hbits3 & Hlb3 & Hle3 & Hdb3 & Hde3).
        assert (HAG3 : framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) M3) by (eapply acc2; [exact HAGc | exact HPO3 | left; cbn; left; lia | right; lia]).
        assert (Wf3 : mem_wr R_segs M3 (sp - 208) 208) by (destruct HPO3 as [_ HW]; apply HW; exact Wfc).
        eapply (sort_phase_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C R3 [] M3 MD T Hh HP3 LT0 LT1 LA7 LT2x Hmx1 SOK Wf3 Wp3 Hlens3 Hoffs Hwork3).
        intros R4 M4 HP4 LT0' LT1' LA7' HPO4 Wf4 Wp4 Hlens4 Hwork4.
        destruct HPO4 as [HA4 HW4]. unfold ZSEP in Hprom, Hpb.
        assert (HAG4 : framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) M4) by (eapply acc2; [exact HAG3 | exact (conj HA4 HW4) | left; cbn; left; lia | left; cbn; right; right; right; left; lia]).
        assert (Htab4 : mem_arr 4 R_segs M4 (p + 1368) 1444 cf) by (eapply mem_arr_magree; [exact HA4 | exact Htab3 | lia | lia]).
        assert (Hnext4 : mem_u64 R_segs M4 (p + 144) (p + 1368 + 4 * nx)) by (eapply mem_u64_magree; [exact HA4 | exact Hnext3 | lia | rewrite two64_eq; lia | lia | lia]).
        assert (Hbits4 : mem_u32 R_segs M4 pb bits) by (eapply mem_u32_magree; [exact HA4 | exact Hbits3 | lia | rewrite two64_eq; lia | lia | lia]).
        assert (Hlb4 : mem_arr 2 R_segs M4 AddrU.d_inflate_table__lbase 31 (arr_get lbase_a)) by (eapply mem_arr_magree; [exact HA4 | exact Hlb3 | lia | lia]).
        assert (Hle4 : mem_arr 2 R_segs M4 AddrU.d_inflate_table__lext 31 (arr_get lext_a)) by (eapply mem_arr_magree; [exact HA4 | exact Hle3 | lia | lia]).
        assert (Hdb4 : mem_arr 2 R_segs M4 AddrU.d_inflate_table__dbase 32 (arr_get dbase_a)) by (eapply mem_arr_magree; [exact HA4 | exact Hdb3 | lia | lia]).
        assert (Hde4 : mem_arr 2 R_segs M4 AddrU.d_inflate_table__dext 32 (arr_get dext_a)) by (eapply mem_arr_magree; [exact HA4 | exact Hde3 | lia | lia]).
        assert (Hcnt4 : mem_arr 2 R_segs M4 (sp + -136) 16 (arr_get (cntA lf lens_ofs codes))).
        { eapply mem_arr_magree; [exact HA4 | | lia | lia]. destruct HPO3 as [HA3 _]. eapply mem_arr_magree; [exact HA3 | exact Hcntc | lia | lia]. }
        clear HA4 HW4 Htab3 Hnext3 Hbits3 Hlb3 Hle3 Hdb3 Hde3 Hwork3 Hlens3 Wp3 Htabl0 Hnext1 Hbcell0 Hlb1 Hle1 Hdb1 Hde1 Hwork1 Hlens1 Wpc.
        eapply (switch_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C R4 [] M4 MD T Hh HP4 LT0' LT1' LA7' Hmx1 Wf4 Wp4 Hlens4 Hwork4 Hcnt4 Htab4 Hnext4 Hlb4 Hle4 Hdb4 Hde4).
        * (* [comment removed for export] *)
          intros R5 M5 HC5 HS5 L51 L52 HPO5 HM5 HSM5 HSP5 Hne.
          assert (HAG5 : framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) M5) by (eapply acc2; [exact HAG4 | exact HPO5 | left; cbn; left; lia | right; lia]).
          assert (Hbits5 : mem_u32 R_segs M5 pb bits).
          { destruct HPO5 as [HA5 _]. eapply mem_u32_magree; [exact HA5 | exact Hbits4 | lia | rewrite two64_eq; lia | lia | lia]. }
          specialize (LOOPOK Hne).
          destruct (codes_inv _ _ _ _ _ _ _ _ _ _ _ _ _ C Hmx1 Hrj Hne) as (PW0 & PWw & PWs).
          eapply (main_loop_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C _ (Z.to_nat (codes + 1)) _ R5 [] M5 M5 MD T LOOPOK Hmx1 Hh HC5 HS5 L51 L52 HM5 HSM5 HSP5 (mpostL_refl _ _ _) PW0 PWw PWs).
          -- (* [comment removed for export] *)
             intros st' R6 M6 HL HC6 HS6 L8 HPL6 HM6 HSM6 HSP6 Hfit B1 B2 B3.
             assert (HAG6 : framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) M6) by (eapply accL; [exact HAG5 | exact HPL6]).
             eapply (break_tail_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C st' R6 [] M6 MD T Hh HC6 HS6 L8 HM6 HSM6 HSP6 B1 B2 B3 Hfit).
             intros R7 M7 HP7 LA6 HPT7 Htbl7 Hnext7 Hbits7 Wf7 Wp7 Hlens7 Hwork7.
             assert (HAG7 : framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) M7) by (eapply accT; [exact HAG6 | exact HPT7]).
             unfold pregs3_t in HP7. destruct HP7 as (P1 & P2 & P3).
             pose proof HSP6 as HSP6'. unfold spure in HSP6'. destruct HSP6' as (WK6 & _ & _ & _ & _ & _ & HTR6 & _ & _).
             eapply (FIN R7 M7 0 _ (t_work st') (nx + t_used st') (rootA lf lens_ofs codes bits)); try eassumption.
             ++ rewrite res_phases. destruct (Z.eqb_spec (mxA lf lens_ofs codes) 0); [lia|]. rewrite Hrj, Hne.
                rewrite it_loop_is_n. replace (codes + 1) with (Z.of_nat (Z.to_nat (codes + 1))) by lia. rewrite HL. reflexivity.
             ++ eapply slots_fps; [exact C | exact HSL1 | exact HAG7].
             ++ eapply fin_fp; [exact C | exact HPO1 | exact HAG7].
             ++ rewrite WK6. exact Hwork7.
             ++ apply tbl_brk_range. exact HTR6.
             ++ rewrite WK6. apply (work1_range _ _ _ _ _ _ _ _ _ _ _ _ _ C192v).
          -- (* [comment removed for export] *)
             intros st' R6 M6 HL HC6 LA6 HPL6 HM6 HSM6 HW6 HTR6.
             assert (HAG6 : framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) M6) by (eapply accL; [exact HAG5 | exact HPL6]).
             unfold cregs_t in HC6. destruct HC6 as (HP6 & _). unfold pregs8 in HP6. destruct HP6 as (P1 & P2 & P3 & _).
             unfold cmem_t in HM6. destruct HM6 as (Wf6 & Wp6 & Hlens6 & Hwork6 & Hnext6 & _).
             unfold smem_t in HSM6. destruct HSM6 as (Hcnt6 & Htbl6).
             assert (Hbits6 : mem_u32 R_segs M6 pb bits).
             { destruct HPL6 as [HA6 _]. eapply mem_u32_magreeL; [exact HA6 | exact Hbits5 | lia | rewrite two64_eq; lia | cbn; lia]. }
             eapply (FIN R6 M6 1 (t_tbl st') (t_work st') nx bits); try eassumption.
             ++ rewrite res_phases. destruct (Z.eqb_spec (mxA lf lens_ofs codes) 0); [lia|]. rewrite Hrj, Hne.
                rewrite it_loop_is_n. replace (codes + 1) with (Z.of_nat (Z.to_nat (codes + 1))) by lia. rewrite HL. reflexivity.
             ++ eapply slots_fps; [exact C | exact HSL1 | exact HAG6].
             ++ eapply fin_fp; [exact C | exact HPO1 | exact HAG6].
             ++ rewrite HW6. exact Hwork6.
             ++ rewrite HW6. apply (work1_range _ _ _ _ _ _ _ _ _ _ _ _ _ C192v).
        * (* [comment removed for export] *)
          intros R5 M5 HP5 LA6 HPO5 Hne.
          assert (HAG5 : framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) M5) by (eapply acc2; [exact HAG4 | exact HPO5 | left; cbn; left; lia | right; lia]).
          destruct HPO5 as [HA5 HW5].
          unfold pregs8 in HP5. destruct HP5 as (P1 & P2 & P3 & _).
          eapply (FIN R5 M5 1 (tblA cf) (work1A lf lens_ofs codes wf) nx bits); try eassumption.
          -- rewrite res_phases. destruct (Z.eqb_spec (mxA lf lens_ofs codes) 0); [lia|]. rewrite Hrj, Hne. reflexivity.
          -- eapply slots_fps; [exact C | exact HSL1 | exact HAG5].
          -- eapply fin_fp; [exact C | exact HPO1 | exact HAG5].
          -- eapply mem_arr_magree; [exact HA5 | exact Hlens4 | lia | lia].
          -- eapply mem_arr_magree; [exact HA5 | | lia | lia]. eapply mem_arr_ext; [exact Htab4|]. intros; symmetry; apply tblA_get.
          -- eapply mem_arr_magree; [exact HA5 | exact Hwork4 | lia | lia].
          -- apply (tblA_range _ _ _ _ _ _ _ _ _ _ _ _ _ C).
          -- apply (work1_range _ _ _ _ _ _ _ _ _ _ _ _ _ C192v).
          -- eapply mem_u64_magree; [exact HA5 | exact Hnext4 | lia | rewrite two64_eq; lia | lia | lia].
          -- eapply mem_u32_magree; [exact HA5 | exact Hbits4 | lia | rewrite two64_eq; lia | lia | lia].
    - (* [comment removed for export] *)
      unfold T_It2.Kmax0. intros R' HP' Hmx0.
      eapply (max0_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C R' [] Mc MD T Hh HP' Hmx0 Wpc Htabl0 Hnext1 Wfc Hlens1 Hwork1).
      intros R2 M2 HP2 LA6 HPT2 Htbl2 Hnext2 Hbits2 Wf2 Wp2 Hlens2 Hwork2.
      assert (HAG2 : framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) M2) by (eapply accT; [exact HAGc | exact HPT2]).
      unfold pregs3_t in HP2. destruct HP2 as (P1 & P2 & P3).
      eapply (FIN R2 M2 0 _ (workA wf) (nx + 2) 1); try eassumption.
      + rewrite res_phases. rewrite Hmx0. reflexivity.
      + eapply slots_fps; [exact C | exact HSL1 | exact HAG2].
      + eapply fin_fp; [exact C | exact HPO1 | exact HAG2].
      + eapply mem_arr_ext; [exact Hwork2|]. intros; symmetry; apply workA_get.
      + apply (tbl_max0_range _ _ _ _ _ _ _ _ _ _ _ _ _ C).
      + apply (workA_range _ _ _ _ _ _ _ _ _ _ _ _ _ C). }
  (* [comment removed for export] *)
  pose proof PF1 as PF1'. unfold pf in PF1'. destruct PF1' as (Wp1 & HlensM1 & HtabM1 & HworkM1 & HnextM1 & HbitsM1 & _).
  destruct (Z.eq_dec codes 0) as [Cz|Cnz].
  - (* [comment removed for export] *)
    assert (HcntA : mem_arr 2 R_segs M1 (sp + -136) 16 (arr_get (cntA lf lens_ofs codes))).
    { eapply mem_arr_ext; [exact Hcnt0|]. intros; symmetry; apply cA_zero; exact Cz. }
    destruct (KC M1 PF1 Wf1 HcntA HAGS1) as [_ KM0].
    eapply (count_phase0_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C R1 [] M1 MD T _ Cz Hh PR1 eq_refl Hcnt0 HbitsM1 KM0).
  - eapply (count_phase_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C R1 [] M1 MD T ltac:(lia) Hh PR1 Wf1 HlensM1 Hcnt0).
    intros R2 M2 PR2 QA7 HPO2 Wf2 Hlens2 Hcnt2.
    pose proof (pf_frame _ _ _ _ _ _ _ _ _ _ _ _ _ C M1 M2 _ _ PF1 HPO2 ltac:(lia)) as PF2.
    assert (HAG2 : framed (fun Xm => mpostL R_segs M1 Xm (FPS p pb sp)) M2) by (eapply acc2; [exact HAGS1 | exact HPO2 | left; cbn; left; lia | right; lia]).
    destruct (KC M2 PF2 Wf2 Hcnt2 HAG2) as [KL KM0].
    pose proof PF2 as PF2'. unfold pf in PF2'. destruct PF2' as (_ & _ & _ & _ & _ & HbitsM2 & _).
    eapply (max_entry_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C R2 [] M2 MD T _ Hh PR2 QA7 Hcnt2 HbitsM2).
    + unfold T_It2.Kmax. intros R3 HP3 LA7 LT0 LT2 Hmx2.
      eapply (rootmin_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C R3 [] M2 MD T Hh HP3 LA7 LT0 LT2 Hmx2 Hcnt2 KL).
    + unfold T_It2.Klow. intros R3 HP3 LA7 LT2 HZ.
      eapply (maxlow_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C R3 [] M2 MD T Hh HP3 LA7 LT2 HZ Hcnt2 KL KM0).
Qed.
End FXG.
