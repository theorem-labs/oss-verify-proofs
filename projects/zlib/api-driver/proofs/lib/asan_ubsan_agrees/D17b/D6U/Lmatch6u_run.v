                                                  
(*                SPEED edition (             ,           ) of D17b/D6U/Lmatch6u_run.v md5                                  (              INDEX l.23): proof-only (    ): text-local symex_open / ob_* / prun_open / prun_main (prologue_step's four runs, one bullet each), body_step's and next_step's runs one per sentence, LINV_init's cell sweep one goal per sentence (cw_sweep), and cmp_round's Qed halved by ONE new lemma cmp_round_hi (its tail runs); statements, Proof using lines and imports unchanged. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*      step 3, text-local per     ;               for                every Section proof pinned by its suggested Proof using *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Lmatch6u_run () := KReplay.lz_vm "#$T\I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3D6U<Lmatch6u_run5svals00C<!s}p3FXG4Walk4LINV!uj25Logic3and00C9!tFZ2E16MemRel9!s7$_out!u;{2LF!tvf4cellC!x,d6Segs6u8s6u_segsC56Stdlib6ZArith6BinInt1Z3add!{<>Z!zoI1K!zo;3nat!sj/!sE71!tl=subC!{2q2v1!sxt8!sxt9!sxr3v18!syu!ttu20!syu1!syu2!syu3!syu4!syu5!syu6!syu7!#7/e6mapped!tke4DS6u9ds6u_SIZEC!#;,7not!#;F72eq!#?\-!#>L92C8!ttZ7CatExec6wbytes!vV_:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tU$K!#>I;1!xHf@!s7$_out_!ul&4!#9u%9micromega9SatDivModCZ_mod_nonneg!s,&!tS_8DSLayout6p_prev!#;B;2le!#=/?!#;|<6modulo!sF<>pow_pos!uD'!tP=t!#=0<pow!zp84True00!s_<:pow!tG&K!sf=!#?7<4list01I!wz5:ZM!s1';!tC%!wa$!#GR-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#E><!v>%!uvG!t5F3!wl<8B!sm&C!z]@CZ!sT$Checker_soundK!#8M:1!xc=bool!#8m=!sF%1!tZA=!tZ0C!{S<4find!#:[78eq_ind_rI!#I\?!~q=6of_nat!w?E7C!#;P;length!#;NcD!sn%_!#:,/!#9je;sub_frang!suhA!su-_later!xs=prod!#6NC2I!sfA!#T1f@!u'/here!szf?cell_write_sam!syg@!sy-other!zVE4!#CB8or!#9RA3!sD@!#4\F6!ugf=!#Fh$!#AC&!|Q\StoreOk<!sn%_grows!#D5:5Riscv7Prelude5bvmap!tH\8PropExec4getrK!#`UC1C!sI@4BvWf!#Cig8p_window!#Jd[8ZlibSpec6zmodel<DeflateState;ds_strstart!#DY?3!tNl6ZIface7arr_get!uNy9ds!vV'!#`:y8LINV_win!|Mf5cells!w$xlen!s~l;!v#%Model2wb!s~x8wb_range!#CXH1!#?576!#?5$!#Rm9x!#?-=3eqb!#ACA2I!#3kZ6CatSim6msteps00!#4\emkst!#V^d!#fi%7s6u_rom!#AY;4andb!vZ=ltb!{s_9!#UT$Tac6reg_in!t8<8eqb_spec!#?Y;7reflect!#L},!sk&:!s,%_dec;Z_lt_le_d!sp46Specif7sum!#GH25Lists7ListDef6Forall02I!~e_!up%8sideco!#nmc!st'c_denot!wZi3mkE!y/<3app!xijNoVals!u&jF0'K!w^o1K!#?s?5Instr;branch_!sX&!tN^!#^N,4expr03!stp2!stp1!w0p5!tjp>!w~T2!sXT!#XD6!#\>:2!#:|C5Psatz06!sOK!sxL4!#KR=3Pol!#JR7!u>;!#YnI!#[WF7!#=D75False!#5f`!#g|-ed!#L\f!#Kd$read_atC3!#J$$7tactics<f_equal_hel!#KWe3rdn!#l+C1!#jJR!u8%le_to_Z!#:zB1!#:+e9scs!#:,n=!tj%_of_rev!szi7pins_okI!#4%n!zylv!u\j8vb_go!#<Ra!tg-3vf1!thjf!thf!x=-rg!su$!#Bxe6region00K!srm!|dg7flat_ok!#Bw<snd!t6f6sok!t5@fs!~6j8!w{&!xrj;symex!#j=$!#U`z3lmC!zpjNoReads!y|f9sym_state01!{ggsentry00I!tip!#LVf3run!yCj!uZ$!ti%!$@k=N00!#a4@;bv_unsigned!sPA5bv_eq!~ggregs_ok!~Jh_reg!#7&jchang!#BT`!st-sr_pins!u\f5sr_i!#5qginv!w?i4s_pc!snf9mem!#BId!vF+_log!#w[;tra!wUh6sr_get!#z`9x!#`v99False_in!yvj:!#\f$_sub!t>85proj2!#y{<ltb_!$-o=!sF$ge!#dfk9!#ih%Lz7lm_cmpk!#jkx>ds_match_star!yla!#MX$>!s7$_out_refl!$;$i@ds6u!tx0!#>0y5m_pro".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Record svals : Type := SV { v1 : Z; v8 : Z; v9 : Z; v18 : Z; v19 : Z; v20 : Z; v21 : Z; v22 : Z;
                            v23 : Z; v24 : Z; v25 : Z; v26 : Z; v27 : Z }.

(* [comment removed for export] *)
Lemma lm_limit_eq : forall st ws, 0 <= st < 2 ^ 31 -> 262 <= ws < 2 ^ 31 ->
  Z.land (szwrap 32 ((if st <? (szwrap 32 (st - ws + 262)) mod 2 ^ 64 then 1 else 0) + -1))
         (szwrap 32 (st - ws + 262))
  = (if ws - 262 <? st then st - (ws - 262) else 0).
Proof using .
  intros st ws Hst Hws.
  rewrite (szwrap32_small (st - ws + 262)) by lia.
  destruct (Z.ltb_spec (ws - 262) st) as [C|C].
  - rewrite (Z.mod_small (st - ws + 262)) by lia.
    destruct (Z.ltb_spec st (st - ws + 262)); [lia|].
    rewrite szwrap32_small by lia. rewrite Z.land_m1_l. lia.
  - destruct (Z.eq_dec (st - ws + 262) 0) as [E|E].
    + rewrite E. apply Z.land_0_r.
    + rewrite zmod64_neg by lia.
      destruct (Z.ltb_spec st (st - ws + 262 + 2 ^ 64)); [|lia].
      rewrite szwrap32_small by lia. apply Z.land_0_l.
Qed.

Lemma lm_chain_eq : forall mc pl good, 0 <= mc < 2 ^ 31 ->
  zaluw ALU_SRL mc (Z.lxor (if pl <? good then 1 else 0) 1 * 2 ^ 1)
  = (if good <=? pl then Z.shiftr mc 2 else mc).
Proof using .
  intros mc pl good Hmc.
  destruct (Z.ltb_spec pl good); destruct (Z.leb_spec good pl); try lia.
  - change (Z.lxor 1 1 * 2 ^ 1) with 0. rewrite zaluw_srl_small by lia. apply Z.div_1_r.
  - change (Z.lxor 0 1 * 2 ^ 1) with 2. rewrite zaluw_srl_small by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma mod8_pos_ge : forall a, 0 < a -> a mod 8 = 0 -> 8 <= a.
Proof using . intros a Ha Hm. pose proof (Z.div_mod a 8 ltac:(lia)). assert (0 < a / 8) by lia. lia. Qed.

(* [comment removed for export] *)
Lemma even_plus_shl1 : forall p i, p mod 2 = 0 -> 0 <= p -> 0 <= i -> (p + i * 2 ^ 1) mod 2 ^ 1 = 0.
Proof using .
  intros p i Hp H0 Hi. change (2 ^ 1) with 2.
  rewrite Z.add_mod, Hp, Z.mod_mul by lia. reflexivity.
Qed.

(* [comment removed for export] *)
End FXG.
Ltac zw_ifs :=
  repeat match goal with
  | |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b)
  | |- context [if ?a <=? ?b then _ else _] => destruct (Z.leb_spec a b)
  | |- context [if ?a =? ?b then _ else _] => destruct (Z.eqb_spec a b)
  end.
Ltac zw_solve := first [ reflexivity | assumption | f_equal; first [lia | zw_ifs; lia] ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac szw_small :=
  repeat match goal with
  | |- context [szwrap 32 ?a] =>
      lazymatch a with context [szwrap _ _] => fail | _ => rewrite (szwrap32_small a) by lia end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
(* [comment removed for export] *)
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation w := (ds_window ds).
Local Abbreviation pv := (ds_prev ds).
Local Abbreviation WL := (arr_len (ds_window ds)).
Local Abbreviation PL := (arr_len (ds_prev ds)).
Local Abbreviation strstart := (ds_strstart ds).
Local Abbreviation strend := (ds_strstart ds + 258).

Hypothesis Hret : ret_ok ra.
Hypothesis Hsc : ds6u_scalars mem S p ds.
Hypothesis Hwin : ds6u_windowA mem p ds.
Hypothesis Hprev : ds6u_prevA mem p ds.
Hypothesis Hwb : forall i, 0 <= i < WL -> 0 <= arr_get w i < 256.
Hypothesis Hpb : forall i, 0 <= i < PL -> 0 <= arr_get pv i < 65536.
(* [comment removed for export] *)
Hypothesis HS : 0 <= S /\ S + ds6u_SIZE <= 2 ^ 63.
Hypothesis HW : 0 < W /\ W + WL <= 2 ^ 63.          (* [comment removed for export] *)
Hypothesis HPV : 0 < PV /\ PV + 2 * PL <= 2 ^ 63.    (* [comment removed for export] *)
Hypothesis HS8 : S mod 8 = 0.                         (* [comment removed for export] *)
Hypothesis HPV2 : PV mod 2 = 0.                       (* [comment removed for export] *)
Hypothesis Hsp : 112 <= sp /\ sp <= 2 ^ 63.
Hypothesis Hdisj_spS : sp <= S \/ S + ds6u_SIZE <= sp - 112.
Hypothesis Hdisj_spW : sp <= W \/ W + WL <= sp - 112.
Hypothesis Hdisj_spP : sp <= PV \/ PV + 2 * PL <= sp - 112.
Hypothesis Hdisj_SW : S + ds6u_SIZE <= W \/ W + WL <= S.
Hypothesis Hdisj_SP : S + ds6u_SIZE <= PV \/ PV + 2 * PL <= S.
Hypothesis Hmap_sp : mapped mem (sp - 112) 112.
Hypothesis Hmap_S : mapped mem S ds6u_SIZE.
(* [comment removed for export] *)
Hypothesis Hstr : 0 <= strstart /\ strstart + 258 < WL /\ WL <= 2 ^ 31.
Hypothesis Hwm : 0 <= ds_w_mask ds < PL /\ PL <= 2 ^ 31.
Hypothesis Hpl : 0 <= ds_prev_length ds <= 258.
Hypothesis Hnice : 0 <= ds_nice_match ds <= 258.
Hypothesis Hlook : 0 <= ds_lookahead ds < 2 ^ 31.
Hypothesis Hgood : 0 <= ds_good_match ds < 2 ^ 31.
Hypothesis Hchain : 0 <= ds_max_chain_length ds < 2 ^ 31.
Hypothesis Hwsz : 262 <= ds_w_size ds < 2 ^ 31.

(* [comment removed for export] *)
Definition LF : franges := [(sp - 112, 112); (S + 176, 4)].

(* [comment removed for export] *)
Definition LINV (m : word -> option byte) (ms : Z) (sv : svals) : Prop :=
  agree_out LF mem m
  /\ cell s6u_segs m (S + 176) 4 ms
  /\ cell s6u_segs m (sp - 112 + 104) 8 (v1 sv)
  /\ cell s6u_segs m (sp - 112 + 96) 8 (v8 sv)
  /\ cell s6u_segs m (sp - 112 + 88) 8 (v9 sv)
  /\ cell s6u_segs m (sp - 112 + 80) 8 (v18 sv)
  /\ cell s6u_segs m (sp - 112 + 72) 8 (v19 sv)
  /\ cell s6u_segs m (sp - 112 + 64) 8 (v20 sv)
  /\ cell s6u_segs m (sp - 112 + 56) 8 (v21 sv)
  /\ cell s6u_segs m (sp - 112 + 48) 8 (v22 sv)
  /\ cell s6u_segs m (sp - 112 + 40) 8 (v23 sv)
  /\ cell s6u_segs m (sp - 112 + 32) 8 (v24 sv)
  /\ cell s6u_segs m (sp - 112 + 24) 8 (v25 sv)
  /\ cell s6u_segs m (sp - 112 + 16) 8 (v26 sv)
  /\ cell s6u_segs m (sp - 112 + 8) 8 (v27 sv)
  /\ mapped m (sp - 112) 112 /\ mapped m S ds6u_SIZE
  /\ (forall x, mem x <> None -> m x <> None).

Lemma LINV_win : forall m ms sv, LINV m ms sv -> cells s6u_segs m W 1 1 WL (wb w).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hwb Hwin.
  intros m ms sv (Hag & _).
  assert (H0 : cells s6u_segs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (Hwin i Hi). }
  refine (cells_agree_out s6u_segs LF mem m W 1 1 WL (wb w) Hag _ _ _ _ H0); try lia.
  unfold LF. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6u_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

Lemma LINV_prev : forall m ms sv, LINV m ms sv -> cells s6u_segs m PV 2 2 PL (pb pv).
Proof using HPV Hchain Hdisj_SP Hdisj_spP Hgood Hlook Hpb Hprev.
  intros m ms sv (Hag & _).
  assert (H0 : cells s6u_segs mem PV 2 2 PL (pb pv)).
  { intros i Hi. unfold pb. rewrite Z.mod_small by (apply Hpb; lia). exact (Hprev i Hi). }
  refine (cells_agree_out s6u_segs LF mem m PV 2 2 PL (pb pv) Hag _ _ _ _ H0); try lia.
  unfold LF. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6u_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

(* [comment removed for export] *)
Lemma LINV_write_ms : forall m ms sv v,
  LINV m ms sv -> LINV (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 v)) v sv.
Proof using HS Hchain Hdisj_spS Hgood Hlook Hsp p.
  ltac2:(KReplay.run1z (kr_t_Lmatch6u_run ()) [] "#&W~p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<pB1000g002]S1=g003;Q!s-$4RS1>f3f2f1O3g005oS1?g006JS1@g007WS1Ap,3memf4O3Q!sC$92S1Bg00::S1Cf4g00;LS1Dp,1Sg00;iS1E!u:2<GS1FQ1F!s7$!uC&GO1S1HO1!s4%I!s,%JO2S1Kg00<lS1LQ!s%'g00=K!sQ%O1S1Mf3O5Q1?Q1BQ1Cf4Q1Dg00=jS1Np,2spQ!tO1Q!tJ&!tG&O!sm'P!s,%QO2S1R!sZ1F!s+'!sZ&S!tK'O1S1TO2S1UQ!tn-Q1M!sE,Vg00>GS1Wf2O1!tv3Q!t832Q!t'%S1XO1S1Y!s2%ZO2S1[Q!sr$?YS1\!sr?IO1S1]O2S1^!sX%@kS1_!tLKG!u-'`!s,%aO2S1b!so%B=S1c!soHFQ14!vB/dO2S1e!sl%CPS1f!sl?!{&$gO2S1h!sX%DcS1i!sX?PO1S1jO2S1k!sX%F6S1l!sX?YO1S1mO2S1n!sX%GIS1o!sX?`O1S1pO2S1q!sX%H\S1r!sX?!}G$sO2S1t!sX%IoS1u!sX?!xb$vO2S1w!sX%KBS1x!sX?!~X$yO2S1z!sX%LUS1{!sX?5O1S1|O2S1}!sX%MhS1~!sX+g00O;S20f4!sW$Q!~D$Q20f4!~/&PES21O3Q1:g00QVS22g00QoS23Q1<!~z&0O1g00RIS24Q1;O1S25O3O1S26Q22Q!sP$f6f1O1Q!s?%!#4?$i201xpB1120O2!s$AQ1>g00RkS27f5g00T3Q1KO1S28g00U=S29Q1Mf2O2O3f2f3O3f0Q1@Q!#4k'6!uM%!v<%7Q1KQ1Mf6!vQ/7Q1UQ1VQ1Wf5!vk17Q!}A$Q1\!s@6^!s@$_!s@6b!s@$c!s@6e!s@$f!s@6h!s@$i!s@6k!s@$l!s@6n!s@$o!s@6q!s@$r!s@6t!s@$u!s@6w!s@$x!s@6z!s@${!s@6}!s@$~!s@,20f7!yd27p,1SQ!y_&Q!y-/9!y-4!y%K!tQ'8!x>&7!tf/8!x>,6!u$18!x>,!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'6!x>-8!x>28!x><:!x>XQ1>Q27f9Q28Q!~'%6!~'$6f7!~'%!tk$:!xX&9!u$/;!xX,9!uB1;!xX,!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'9!xX-;!xX2;!xX<=!xXZ!tO'<!x#,:!ti1<!x#,!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#':!x#-<!x#2<!x#<>!x#V!}W&=!}W,:!}W$:f;!}W->!xA,<!u'1?!xA,=!s@4!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'=!xA-?!xA2?!xA<A!xAX!tM'@!wc,>!tg1@!wc,!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'>!wc-@!wc2@!wc<B!wcT!||&A!||,>!||$>f?!||-B!w},@!u%1C!w},A!s@4!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'A!w}-C!w}2C!w}<E!w}V!tK'D!wG,B!te1D!wG,!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'B!wG-D!wG2D!wG<F!wGR!|D&E!|D,B!|D$BfC!|D-F!wa,D!u#1G!wa,E!s@4!wa'!s@5!wa'!s@5!wa'!s@5!wa'!s@5!wa'!s@5!wa'!s@5!wa'!s@5!wa'!s@5!wa'E!wa-G!wa2G!wa<I!waT!tI'H!w',F!tc1H!w',!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''F!w'-H!w'2H!w'<J!w'P!{d&I!{d,F!{d$FfG!{d-J!wE,H!t}1K!wE,I!s@4!wE'!s@5!wE'!s@5!wE'!s@5!wE'!s@5!wE'!s@5!wE'!s@5!wE'!s@5!wE'I!wE-K!wE2K!wE<M!wER!tG'L!vg,J!ta1L!vg,!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'J!vg-L!vg2L!vg<N!vgN!{+&M!{+,J!{+$JfK!{+-N!w%,L!t{1O!w%,M!s@4!w%'!s@5!w%'!s@5!w%'!s@5!w%'!s@5!w%'!s@5!w%'!s@5!w%'M!w%-O!w%2O!w%<Q!w%P!tE'P!vK,N!t_1P!vK,!s@5!vK'!s@5!vK'!s@5!vK'!s@5!vK'!s@5!vK'!s@5!vK'N!vK-P!vK2P!vK<R!vKL!zL&Q!zL,N!zL$NfO!zL-R!ve,P!ty1S!ve,Q!s@4!ve'!s@5!ve'!s@5!ve'!s@5!ve'!s@5!ve'!s@5!ve'Q!ve-S!ve2S!ve<U!veN!tC'T!v/,R!t]1T!v/,!s@5!v/'!s@5!v/'!s@5!v/'!s@5!v/'!s@5!v/'R!v/-T!v/2T!v/<V!v/J!yl&U!yl,R!yl$RfS!yl-V!vI,T!tw1W!vI,U!s@4!vI'!s@5!vI'!s@5!vI'!s@5!vI'!s@5!vI'U!vI-W!vI2W!vI<Y!vIL!tA'X!uk,V!t[1X!uk,!s@5!uk'!s@5!uk'!s@5!uk'!s@5!uk'V!uk-X!uk2X!uk<Z!ukH!y4&Y!y4,V!y4$VfW!y4-Z!v,,X!tu1[!v,,Y!s@4!v,'!s@5!v,'!s@5!v,'!s@5!v,'Y!v,-[!v,2[!v,<]!v,J!t?'\!uO,Z!tY1\!uO,!s@5!uO'!s@5!uO'!s@5!uO'Z!uO-\!uO2\!uO<^!uOF!xT&]!xT,Z!xT$Zf[!xT-^!ui,\!ts1_!ui,]!s@4!ui'!s@5!ui'!s@5!ui']!ui-_!ui2_!ui<a!uiH!t='`!u3,^!tW1`!u3,!s@5!u3'!s@5!u3'^!u3-`!u32`!u3<b!u3D!wt&a!wt,^!wt$^f_!wt-b!uM,`!tq1c!uM,a!s@4!uM'!s@5!uM'a!uM-c!uM2c!uM<e!uMF!t;'d!to,b!tU1d!to,!s@5!to'b!to-d!to2d!to<f!toB!w<&e!w<,b!w<$bfc!w<-f!u1,d!to1g!u1,e!s@4!u1'e!u1-g!u12g!u1<i!u1D!t9'h!tS,f!tS1h!tS,f!tS-h!tS2h!tS<j!tS@!v\&i!v\,f!v\$ffg!v\-j!tm,h!tm1k!tm,i!tm-k!tm2k!tm<m!tmB!t7'l!t7,j!t7-l!t72l!t7<n!t7>!u|&m!u|,j!u|$jfk!u|-n!tQ,l!tQ-o!tQ2o!tQ<q!tQ@!sc$p!ss2p!ss<r!ss<!uD&q!uD,n!uD$nfo!uD$20fr!t52s!t5<u!t5>!sa$t!sa<v!sa:!tn&u!tn,r!tn$rfs!tn'v!s{<y!s{:g00V:S2:!$78-Q27fx!t4,uO2S2;O3S2<O3S2=!ys+Q2<!$+b%uO5S2>!s?1!#zJ&vO1O5S2?!sD1!#pj&!sD&@!sD1!#gj&!sD&A!sD1!#_J&!sD&B!sD1!#Wb&!sD&C!sD1!#PZ&!sD&D!sD1!#J2&!sD&E!sD1!#DB&!sD&F!sD1!#?2&!sD&G!sD1!#:Z&!sD&H!sD1!#6b&!sD&I!sD1!#3J&!sD&J!sD1!|j'!sD&K!yv%!sA$!zj%S2L!s:+!y6$!$HQ5!s+/H!$D[+!$De,2MO3S2N!yn2Q27fz!yA,wO2S2Of1O4!z%6S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2g00VU!$?,+xQ1KQ2;fqg00WiS2`g00XZS2ap,1pO1!ul'!$JT$2b!sf$YfS2cg00ZBS2dQ!sQ'O2Q2cQ2dQ2bO2S2e!s4%g00Z`S2f!sM+!sE$O2!uY+!$O,$[@S2gQ2b!t>$F!s%'O!tD%hO1S2iO1S2j!tN$[hS2k!t8,l!tF'jO2Q!s?$g00\DS2mQ2b!s<$S2n!t@1Q2eg00\aS2og00]=S2p!sR%f1O3pB0000i212HapB0121Q2eQ2o!t5'!sr/!sC$!#CM$1|!ux'p,1!wk$q!sX&!s@,Q2f!sR+!t`3!uu'!ue%rO2Q!uP,r!uP'Q!uK&rO2S2s!uK4!tt$!uA%r!uA,!u;7s!u;1g00]ai226__sat9pB2122i237!s6$10!s7$3i24!s7&1!s7$4i25!s7&2!s7$5i26!s7&3!s7$6i27!s7&4!s7$7S2tQ2op-0!$T^$^=S2ug00^]S2vO1g00_IS2wQ!s3'iS2xQ1=f1O2S2yg00`GS2zQ1=!sE$`eS2{g00aIS2|!s;'b4S2}g00bSS2~Q2~g00c3S30g00cSS31Q!sQ&Q2}Q!sG$Q!sB$d7S32!sB;[S33!u#%eFS34Q1=Q2dO2S35g00eiS36g00fPS37Q1=Q13O2S38O4g00g3S39O7g00gS!t+7f3O6S3:O7Q24Q2~O1Q!tT9Q!tO$Q35Q!t:$h7S3;!s7$8Q!t^%1JO2S3<O3S3=O4Q39O7O8g00hZ!su+30O2S3>g00i<f0f2g00ing00jHS3?g00jhS3@O2Q23Q!s6$kHf0f2O2Q3@O3dg00l!up&f1O3O4S3Ai284__ff!xJ$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!zP$;i2<4__p!s4%<!y%%Q1?!za%f0O2f!#3[+1Df1!uY&B!zy0;!s+$<f0Q2cQ!$ZR$Q2MO2!}^%,1Sp,2HSO3i2=7__arith!tZ$=i2>;liafast_de!t~%>S3Cg00lSS3Dg00m1S3EQ1MQ3E!t+%Q1Kg00mPS3Ff0O1O2S3G!}I&1gO2S3HO2i2?1n!uI$?S3IQ!{U-Q2u!{>$Q!{F&Q2yQ!{2&Q2{!xc9!zl8Q3:!y<B!y112MO2S3JO3!yR%n0S3K!sG$!sD%bO2S3LQ11Q2iO1O3S3M!yW'!zTK!t>%!sx'1EQ14O1S3NO2S3OO3S3PQ36Q!tD&LQ19O3S3Q!ze+Q3>Q3A!y[%!yO%!yF%!y>%!y62f1!wS%f0!xW,!y>%1DQ3BQ3NO2Q3H!y<;q!y'-!xx%!xi'Rg00nSQ1;Q2;O2S3Sg00o3!#CS&3TO6Q3DQ!y$'g010IS3UQ1AQ1KQ!y$&3!xh%g011Xg012mS3V!u,$=!#??%4g013Mg013m!s>%O2S3WQ!sL,KQ3NO4Q2uQ3WO1S3XO3!t-%Q1MO1S3Yg014M!sN%Q3X!s/$Y!y}%!yzB!x1A=!wh$!#3A&!wXA!t7$!wJ&!}K%ZQ3Z!w8$12;f0p,1SO1!v|/!sU$KQ1KO2e!t{f!ye%P!t{QQ3Z!y3$S3[Q3[!t|DD!vy%O2S3\!s4'NO2O2eO7O5Q!xh,YO3eQ3SQ3TO6O9Q2:Q2>Q2_g015aQ1C!#BB$1MfuQ3C!#4}&KO2eS3]Q3RQ2cQ3\!zo$eS3^O7!sg$?Q2^g0174S3_!sj&!#J9,!#C;%i!#3dy!wA@!~@%QO2S3`!wL$8!wL+:O7S3a!#:gM!#3?$g018HQ!#4_%`O3S3b!t5'TO2O3S3c!#30X!x5$Q!#9@&S3d!#9C'Q1Nf1!u<&e!t5$S3f!#9N;!$kJ$!#9G$2spp,3HspO3S3g!yK32dQ1U!{I+!#8E~!#8E78!vr$!#7d+S3h!#7gOc!w>'|O2S3iO3S3j!sy$!#7Q^f0!#7I%S3k!}?'f!t1&l!#7O=cQ1Q!w6$!w=4m!}b7UQ3FQ1VO1S3nO2S3o!|a%Q3]!#7\,IQ3^!}a'S3p!#7v18kS3q!}F$o!}X$S3r!s4$G!xC$O2!#8&$!#4m+!xJ5g019E!s>$xQ1=f2O2f!s:$c!w?$O4S3s!xjBg01:AS3t!}PV!xl%!#EX$!#Nr%2S3u!}U+!xoFuQ!#>e%Q3b!y\-v!y\,!tgWj!~I+!t0$<O3S3w!teOwQ!#?+$x!so$!~l+!zMDi2@4__x!x#%@!wy&!xQ$f0!#E3&1Df1!#?/$1Nf0!~r$!zk%y!sP%Q3lQ1Df2!#;/%z!#?Q+z!#9D%{Q3f!#O6/!{,'@!#9R$!z|&9Hdisj_spSO3S3|!{&03qQ!z&&\!z&&!#9H+=Q2:Q2@Q2]Q!#8Z'!#[O,!#8Z%!#3yc!#7^TQ!#7N+Z!#7N$}!#3,V!#7=-3e!sr$S3~!~t7Q!#6o8[!#6oe!#5~P}Q3iO3S40!#5s\!#5b+~!#5b$41!#5b9Q!#5F8[Q3nO2S42!#5>,!#5#/!z}&42!#4z$43!#4z&[!#4zHQ!#4ZCQ!~wb!v^&!~iJ!~[%}!~[L!~S1!~+'41Q!}z'3{Q3~!}o9Q!}V5!v^&\!v^&!}V3AQ2\!}V,!#ea,!}V&a!}V~!}VE]!}V$44!}Vg]O2S45!}VN^!}V~!}V844!}V&6!}Vf45!}V&7!}VQ^!}V&8!}VC8!}V&9!}V'^!}V~!}VQ6!}VT!yy,!}V[7!}V/45!}VM9!}V'^!}V7BQ2[!}V,!#os,!}V&]!}V~!}VEa!}V%:!}VgaO2S4;!}VNb!}V~!}V9:!}V&<!}Vg;!}V&=!}VQb!}V&>!}VC>!}V&?!}V'b!}V~!}VQ<!}VU:!}Vc=!}V0;!}VM?!}V'b!}V7CQ2Z!}V,!#z,,!}V&Y!}V~!}VEd!}V%@!}VgdO2S4A!}VNe!}V~!}V9@!}V&B!}VgA!}V&C!}VQe!}V&D!}VCD!}V&E!}V'e!}V~!}VQB!}VU@!}VcC!}V0A!}VME!}V'e!}V7DQ2Y!}V,!$+?,!}V&U!}V~!}VEg!}V%F!}VggO2S4G!}VNh!}V~!}V9F!}V&H!}VgG!}V&I!}VQh!}V&J!}VCJ!}V&K!}V'h!}V~!}VQH!}VUF!}VcI!}V0G!}VMK!}V'h!}V7EQ2X!}V,!$6Q,!}V&Q!}V~!}VEj!}V%L!}VgjO2S4M!}VNk!}V~!}V9L!}V&N!}VgM!}V&O!}VQk!}V&P!}VCP!}V&Q!}V'k!}V~!}VQN!}VUL!}VcO!}V0M!}VMQ!}V'k!}V7FQ2W!}V,!$@c,!}V&M!}V~!}VEm!}V%R!}VgmO2S4S!}VNn!}V~!}V9R!}V&T!}Vg!$<}$S4U!}VQn!}V&V!}VCV!}V&W!}V'n!}V~!}VQT!}VUR!}VcU!}V0S!}VMW!}V'n!}V7GQ2V!}V,!$Ju,!}V&I!}V~!}VEp!}V%X!}VgpO2S4Y!}VNq!}V~!}V9X!}V&Z!}VgY!}V&[!}VQq!}V&\!}VC\!}V&]!}V'q!}V~!}VQZ!}VUX!}Vc[!}V0Y!}VM]!}V'q!}V7HQ2U!}V,!$U/,!}V&E!}V~!}VEs!}V%^!}VgsO2S4_!}VNt!}V~!}V9^!}V&`!}Vg_!}V&a!}VQt!}V&b!}VCb!}V&c!}V't!}V~!}VQ`!}VU^!}Vca!}V0_!}VMc!}V't!}V7IQ2T!}V,!$_A,!}V&A!}V~!}VEv!}V%d!}VgvO2S4e!}VNw!}V~!}V9d!}V&f!}Vge!}V&g!}VQw!}V&h!}VCh!}V&i!}V'w!}V~!}VQf!}VUd!}Vcg!}V0e!}VMi!}V'w!}V7JQ2S!}V,!$iS,!}V&=!}V~!}VEy!}V%j!}VgyO2S4k!}VNz!}V~!}V9j!}V&l!}Vgk!}V&m!}VQz!}V&n!}VCn!}V&o!}V'z!}V~!}VQl!}VUj!}Vcm!}V0k!}VMo!}V'z!}V7KQ2R!}V,!$se,!}V&9!}V~!}V?!zf$p!}Ng!zc$q!}NN}!}N~!}N9p!uf&r!}Ngq!ui&s!}NQ}!}N&t!}NCt!}N&u!}N'}!}N~!}NQr!}NUp!}Ncs!}N0q!}NMu!}N'}!}N7LQ2Qg01:eS4vfx!$e[$Q28Q2;f5O6!sI$NQ2PQ4vfx!$mS%!sE&1O6!$}N$g01<6Q2OfzQ28f1f2f1f0O2O5i2A2Hx!uF$A!s+$0O4!s$CQ1?Q!%+<$!%+%$!%'i$!%'Q$!%'9$!%&y$!%&a$!%&I$!%&1$!%%q$!%%Y$!%%A$!%%%$!%$i$!%$Q%!%$C121O3Q2PO2!s$CeQ1>Q2<fufvO3ei2B3Hgr!uJ$Bi2C3Hm!zW%C!uq%n20110!s#$12!s/&i2D1H!sK$Di2E3Hm!$r6$E!sX=!sS'F3C27!s3$F!sSEG3C26!s3$G!sSEH3C25!s3$H!sSEI3C24!s3$I!sSEJ3C2!$lZ$J!sSEK3C2!v^%K!sSEL3C2!vY%L!sSEM3C2!s3%M!sSEN3C19!s3$N!sSEO3C18!s3$O!sSEP2C!t#%P!sREQ2C!s~%Q!sRER2C!v%%R!sRES3Hms!s3$S!sSET3Hag!s3$T!sSEU1v!s1$Ui2V2s!s2%Vi2W2!t>&Wi2X1m!s1$Xo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => wb w | _ => pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => pb_range pv x.

Let wb_eqI : forall i j, arr_get w i = arr_get w j -> wb w i = wb w j := wb_eqI w.
Let wb_neI : forall i j, 0 <= i < WL -> 0 <= j < WL -> arr_get w i <> arr_get w j -> wb w i <> wb w j
  := wb_neI w Hwb.
Let wb_get : forall i, 0 <= i < WL -> wb w i = arr_get w i := wb_get w Hwb.
Let pb_get : forall i, 0 <= i < PL -> pb pv i = arr_get pv i := pb_get pv Hpb.

(* [comment removed for export] *)
Definition lmX : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrU.f_longest_match + 0x12c)); (addr! (AddrU.f_longest_match + 0x1b4)); (addr! (AddrU.f_longest_match + 0x2ac)); (addr! (AddrU.f_longest_match + 0x2c8)); (addr! (AddrU.f_longest_match + 0x318)); (addr! (AddrU.f_longest_match + 0x35c))]
      [AV (EAdd (EVar 36) (EVar 33)) 0 1 0 (EVar 33);
       AV (EAdd (EAdd (EVar 36) (EVar 33)) (EVar 34)) 0 1 0 (EAdd (EVar 33) (EVar 34));
       AV (EAdd (EAdd (EVar 36) (EVar 33)) (ESx 32 (EAdd (EVar 34) (ELit (-1))))) 0 1 0
          (EAdd (EAdd (EVar 33) (EVar 34)) (ELit (-1)));
       AV (EAdd (EVar 36) (EVar 37)) 0 1 0 (EVar 37);
       AV (EAdd (EVar 46) (EAdd (EVar 36) (EVar 37))) 0 1 0 (EAdd (EVar 37) (EVar 46));
       AV (EAdd (EVar 34) (EAdd (EVar 36) (EVar 37))) 0 1 0 (EAdd (EVar 37) (EVar 34));
       AV (EAdd (ESx 32 (EAdd (EVar 34) (ELit (-1)))) (EAdd (EVar 36) (EVar 37))) 0 1 0
          (EAdd (EAdd (EVar 37) (EVar 34)) (ELit (-1)));
       AV (EAdd (EVar 40) (EShl (EAnd (EVar 33) (EVar 41)) 1)) 0 2 1 (EAnd (EVar 33) (EVar 41))].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac via1 Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.
Local Ltac via2 Hb Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Hb r eq_refl), (Ha r eq_refl); exact H end.

(* [comment removed for export] *)
Local Ltac sc_close :=
  unfold F1 in *; change (2 ^ 3) with 8 in *;
  szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  first [ lia
        | zcond_close
        | apply even_plus_shl1; [assumption | lia | lia]
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition m_pro (sv : svals) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes mem
    (zw (sp + -8)) (Z_to_le_bytes 8 (v1 sv)))
    (zw (sp + -16)) (Z_to_le_bytes 8 (v8 sv)))
    (zw (sp + -24)) (Z_to_le_bytes 8 (v9 sv)))
    (zw (sp + -32)) (Z_to_le_bytes 8 (v18 sv)))
    (zw (sp + -40)) (Z_to_le_bytes 8 (v19 sv)))
    (zw (sp + -48)) (Z_to_le_bytes 8 (v20 sv)))
    (zw (sp + -56)) (Z_to_le_bytes 8 (v21 sv)))
    (zw (sp + -64)) (Z_to_le_bytes 8 (v22 sv)))
    (zw (sp + -72)) (Z_to_le_bytes 8 (v23 sv)))
    (zw (sp + -80)) (Z_to_le_bytes 8 (v24 sv)))
    (zw (sp + -88)) (Z_to_le_bytes 8 (v25 sv)))
    (zw (sp + -96)) (Z_to_le_bytes 8 (v26 sv)))
    (zw (sp + -104)) (Z_to_le_bytes 8 (v27 sv)).

Definition sv_of (regs : bvmap 5 word) : svals :=
  SV (bv_unsigned (getr regs 1)) (bv_unsigned (getr regs 8)) (bv_unsigned (getr regs 9))
     (bv_unsigned (getr regs 18)) (bv_unsigned (getr regs 19)) (bv_unsigned (getr regs 20))
     (bv_unsigned (getr regs 21)) (bv_unsigned (getr regs 22)) (bv_unsigned (getr regs 23))
     (bv_unsigned (getr regs 24)) (bv_unsigned (getr regs 25)) (bv_unsigned (getr regs 26))
     (bv_unsigned (getr regs 27)).

Definition pro_clob : list reg := [2; 5; 6; 7; 8; 9; 12; 13; 14; 15; 16; 17; 19; 20; 28; 29; 30; 31]%bv.

Local Ltac prun dirs cur :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmX 90%nat dirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 34); RVal (EVar 47); RVal (EVar 44); RVal (EVar 35);
     RVal (EVar 48); RVal (EVar 43); RVal (EVar 41); RVal (EVar 40)]
    [(10, EVar 32); (11, EVar 33); (2, EVar 45)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
     (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
     (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]
    NoRegions
    [S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
     ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] NoVals F1 F0'
    (mkst regs ((waddr! AddrU.f_longest_match) : word) m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split; [exact Hms|];
      repeat lazymatch goal with
      | |- getr R ?r = _ /\ _ =>
          split; [ symex_reg HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?lm_limit_eq, ?lm_chain_eq by lia; rewrite ?wb_get by lia;
                   first [ zw_solve | f_equal; ltb_tf; zlit_logic; lia ] |]
      end;
      fr_weak Hfr ]
  end.

(*                SPEED edition (             ,           ; proof-only,     ): the open-assert method (         's Ifw1
            /            , as in this family's BuildTree6u_5 text-local copy): symex_open = E1/SymEx2Tac.symex word for word,
   except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals 1-5 (the main branch,
   symex_sound with R HR Hfr Hms, is finished in the same sentence); ob_sc .. ob_sok = the tactics symex runs in those
   branches, word for word, then prun's tail on their leftovers (sc_close); prun_main = prun's tail on the run goal, with
   its run-goal branch tried first (a failing sc_close on the run goal leaves no proof term). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); sc_close.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); sc_close.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); sc_close.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); sc_close.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); sc_close.
(* prun's run, over symex_open (the same arguments); R HR Hfr Hms are named by the caller *)
Local Ltac prun_open dirs cur R HR Hfr Hms :=
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex_open s6u_segs lmX 90%nat dirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 34); RVal (EVar 47); RVal (EVar 44); RVal (EVar 35);
     RVal (EVar 48); RVal (EVar 43); RVal (EVar 41); RVal (EVar 40)]
    [(10, EVar 32); (11, EVar 33); (2, EVar 45)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
     (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
     (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]
    NoRegions
    [S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
     ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] NoVals F1 F0'
    (mkst regs ((waddr! AddrU.f_longest_match) : word) m s6u_rom) R HR Hfr Hms
  end.
(* prun's tail on the run goal: its run-goal branch first, sc_close (prun's first branch) last *)
Local Ltac prun_main R HR Hfr Hms :=
  let A := fresh "A" in
  first
    [ exists R; split; [exact Hms|];
      repeat lazymatch goal with
      | |- getr R ?r = _ /\ _ =>
          split; [ symex_reg HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?lm_limit_eq, ?lm_chain_eq by lia; rewrite ?wb_get by lia;
                   first [ zw_solve | f_equal; ltb_tf; zlit_logic; lia ] |]
      end;
      fr_weak Hfr
    | sc_close ].

Lemma prologue_step : forall regs cur,
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 2 = zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
  let pl := ds_prev_length ds in
  let mc := ds_max_chain_length ds in
  let chain := if ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let nice := if ds_lookahead ds <? ds_nice_match ds then ds_lookahead ds else ds_nice_match ds in
  let limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0 in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_longest_match) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_longest_match + 0x12c)) : word) (m_pro (sv_of regs)) s6u_rom)
    /\ getr R 12 = zw pl /\ getr R 13 = zw W /\ getr R 14 = zw (W + strstart) /\ getr R 15 = zw (ds_lookahead ds)
    /\ getr R 16 = zw nice /\ getr R 17 = zw limit
    /\ getr R 5 = zw (W + strstart + 258) /\ getr R 6 = zw (ds_w_mask ds) /\ getr R 7 = zw PV
    /\ getr R 28 = zw chain /\ getr R 29 = zw (Z.lxor W (-1)) /\ getr R 30 = zw (-1) /\ getr R 31 = zw (-3)
    /\ getr R 8 = zw 1 /\ getr R 9 = zw 250
    /\ getr R 19 = zw (arr_get w (strstart + pl - 1)) /\ getr R 20 = zw (arr_get w (strstart + pl))
    /\ getr R 2 = zw (sp - 112)
    /\ (forall r : reg, reg_in r pro_clob = false -> getr R r = getr regs r).
Proof using HPV HS HS8 HW Hchain Hdisj_SW Hdisj_spS Hdisj_spW Hgood Hlook Hmap_sp Hnice Hpl Hsc Hsp Hstr Hwin Hwm Hwsz wb_get.
  intros regs cur H10 H11 H2 Hcur Hst1.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  assert (Hcw : cells s6u_segs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (Hwin i Hi). }
  pose proof (ds6u_max_chain_length _ _ _ _ Hsc) as F1_. pose proof (ds6u_window _ _ _ _ Hsc) as F2_.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as F3_. pose proof (ds6u_prev_length _ _ _ _ Hsc) as F4_.
  pose proof (ds6u_nice_match _ _ _ _ Hsc) as F5_. pose proof (ds6u_w_size _ _ _ _ Hsc) as F6_.
  pose proof (ds6u_prev _ _ _ _ Hsc) as F7_. pose proof (ds6u_w_mask _ _ _ _ Hsc) as F8_.
  pose proof (ds6u_good_match _ _ _ _ Hsc) as F9_. pose proof (ds6u_lookahead _ _ _ _ Hsc) as F10_.
  pose proof Hmap_sp as Hm1. unfold mapped in Hm1. unfold ds6u_SIZE in *.
  clear pb_get Hprev Hpb Hdisj_spP Hdisj_SP Hmap_S HPV2.
  cbn zeta.
  (*                 the 2 x 2 cases one bullet each (the same goal order); each run over symex_open, its five asserts
     as their own sentences (last goal first), then prun's tail on the run goal *)
  destruct (Z.eq_dec (ds_prev_length ds) 0) as [P0|P0]; [|assert (P1 : 1 <= ds_prev_length ds) by lia];
  destruct (Z_lt_le_dec (ds_nice_match ds) (ds_lookahead ds)) as [C3|C3].
  - prun_open [false; false; false; false; false; false; false; false; false; false; true] cur R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    prun_main R HR Hfr Hms.
  - prun_open [false; false; false; false; false; false; false; false; false; false; false] cur R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    prun_main R HR Hfr Hms.
  - prun_open [false; false; false; false; false; false; false; false; false; false; true] cur R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    prun_main R HR Hfr Hms.
  - prun_open [false; false; false; false; false; false; false; false; false; false; false] cur R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    prun_main R HR Hfr Hms.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac lrun dirs cur best se se1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in let B := fresh "B" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmX 40%nat dirs NoReads
    [(11, EVar 33); (12, EVar 34); (13, EVar 36); (14, EAdd (EVar 36) (EVar 37));
     (20, EVar 38); (19, EVar 39); (29, EXor (EVar 36) (ELit (-1))); (30, ELit (-1)); (31, ELit (-3))]
    [(33%nat, 2 ^ 31); (34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 256); (39%nat, 256)]
    NoRegions
    [0; cur; best; 0; W; strstart; se; se1] NoVals F1 F0'
    (mkst regs ((waddr! (AddrU.f_longest_match + 0x12c)) : word) m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split; [exact Hms|];
      split; [ first [ intros; discriminate
                     | intros _; symex_reg HR (22%bv : reg) as A; symex_reg HR (21%bv : reg) as B;
                       split; [rewrite A; zw_solve | rewrite B; zw_solve] ] |];
      fr_weak Hfr ]
  end.

Lemma body_step : forall regs m ms sv cur best se se1,
  LINV m ms sv ->
  getr regs 11 = zw cur -> getr regs 12 = zw best -> getr regs 13 = zw W ->
  getr regs 14 = zw (W + strstart) -> getr regs 20 = zw se -> getr regs 19 = zw se1 ->
  getr regs 29 = zw (Z.lxor W (-1)) -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  1 <= cur < strstart -> 0 <= best <= 258 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  let rej := negb (arr_get w (cur + best) =? se)
             || negb (arr_get w (cur + best - 1) =? se1)
             || negb (arr_get w cur =? arr_get w strstart)
             || negb (arr_get w (cur + 1) =? arr_get w (strstart + 1)) in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x12c)) : word) m s6u_rom)
          (mkst R (if rej then ((waddr! (AddrU.f_longest_match + 0x318)) : word) else ((waddr! (AddrU.f_longest_match + 0x1b4)) : word)) m s6u_rom)
    /\ (rej = false -> getr R 22 = zw 0 /\ getr R 21 = zw (W + cur))
    /\ (forall r : reg, reg_in r [21; 22; 23; 24]%bv = false -> getr R r = getr regs r).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hstr Hwin wb_get.
  intros regs m ms sv cur best se se1 HI H11 H12 H13 H14 H20 H19 H29 H30 H31 Hcur Hbest Hse Hse1.
  pose proof (LINV_win m ms sv HI) as Hcw.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  clear HI pb_get Hsc Hwin Hprev Hpb HS HPV HS8 HPV2 Hsp Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP
        Hmap_sp Hmap_S Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hret.
  pose proof (wb_get (cur + best) ltac:(lia)) as E1.
  pose proof (wb_get (cur + best + -1) ltac:(lia)) as E2. replace (cur + best + -1) with (cur + best - 1) in E2 at 2 by lia.
  pose proof (wb_get cur ltac:(lia)) as E3. pose proof (wb_get strstart ltac:(lia)) as E4.
  pose proof (wb_get (cur + 1) ltac:(lia)) as E5. pose proof (wb_get (strstart + 1) ltac:(lia)) as E6.
  cbn zeta.
  (* best_len 0 (prev_length 0) or not: the offset best - 1 is -1 or >= 0, which the UBSan pointer checks see *)
  (*                 the same case tree first (2 x 5 leaves, in the same order), then one run per sentence, last goal
     first (each lrun closes its goal) *)
  destruct (Z.eq_dec best 0) as [B0|B0]; [|assert (B1 : 1 <= best) by lia];
  (destruct (Z.eqb_spec (arr_get w (cur + best)) se) as [C1|C1]; cbn [negb orb];
   [ destruct (Z.eqb_spec (arr_get w (cur + best - 1)) se1) as [C2|C2]; cbn [negb orb];
     [ destruct (Z.eqb_spec (arr_get w cur) (arr_get w strstart)) as [C3|C3]; cbn [negb orb];
       [ destruct (Z.eqb_spec (arr_get w (cur + 1)) (arr_get w (strstart + 1))) as [C4|C4]; cbn [negb orb]
       | ]
     | ]
   | ]).
  10: lrun [false; false; false; true] cur best se se1.
  9: lrun [false; false; false; false; false; false; false; true] cur best se se1.
  8: lrun [false; false; false; false; false; false; false; false; true] cur best se se1.
  7: lrun [false; false; false; false; false; false; false; false; false; false; false; true] cur best se se1.
  6: lrun [false; false; false; false; false; false; false; false; false; false; false; false; false; false] cur best se se1.
  5: lrun [false; false; false; true] cur best se se1.
  4: lrun [false; false; false; false; false; false; false; true] cur best se se1.
  3: lrun [false; false; false; false; false; false; false; false; true] cur best se se1.
  2: lrun [false; false; false; false; false; false; false; false; false; false; false; true] cur best se se1.
  1: lrun [false; false; false; false; false; false; false; false; false; false; false; false; false; false] cur best se se1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition lmC : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrU.f_longest_match + 0x12c)); (addr! (AddrU.f_longest_match + 0x1b4)); (addr! (AddrU.f_longest_match + 0x2ac)); (addr! (AddrU.f_longest_match + 0x2c8)); (addr! (AddrU.f_longest_match + 0x318)); (addr! (AddrU.f_longest_match + 0x35c))]
      [AV (EAdd (EAdd (EVar 32) (EVar 33)) (EVar 35)) 0 1 0 (EAdd (EVar 33) (EVar 35));
       AV (EAdd (EAdd (EVar 32) (EVar 34)) (EVar 35)) 0 1 0 (EAdd (EVar 34) (EVar 35))].

Local Ltac norm_idx :=
  repeat match goal with
  | |- context [?x + Zpos ?a + Zpos ?b] =>
      let c := eval vm_compute in (Zpos a + Zpos b) in
      replace (x + Zpos a + Zpos b) with (x + c) by lia
  end.

Local Ltac crun dirs k cur :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A22 := fresh "A22" in let A26 := fresh "A26" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmC 80%nat dirs NoReads
     [(14, EAdd (EVar 32) (EVar 33)); (21, EAdd (EVar 32) (EVar 34)); (22, EVar 35);
      (9, ELit 250); (30, ELit (-1)); (31, ELit (-3))]
     [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] NoRegions
     [W; strstart; cur; k] NoVals F1 F0' (mkst regs ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | symex_reg HR (22%bv : reg) as A22; symex_reg HR (26%bv : reg) as A26;
      eexists R, _, _, _; split; [reflexivity|]; ltb_tf;
      split; [exact Hms|];
      split; [first [intros; discriminate | intros _; split; [rewrite A22; zw_solve | apply Hfr; reflexivity]] |];
      split; [first [intros; discriminate | intros _; rewrite A26; zw_solve] |];
      fr_weak Hfr ]
  end.

(*                 cmp_round's tail (bytes +9 / +10 and the two end runs) as its own lemma, so each Qed checks about half
   of the ten runs (cmp_round's Qed was 2.5 s u): cmp_round's premises + the six equal bytes +3 .. +8, its conclusion; the
   proof is cmp_round's, with the first six destructs' unequal branches refuted by those premises *)
Lemma cmp_round_hi : forall regs m ms sv k cur,
  LINV m ms sv ->
  getr regs 14 = zw (W + strstart) -> getr regs 21 = zw (W + cur) -> getr regs 22 = zw k ->
  getr regs 9 = zw 250 -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  arr_get w (strstart + k + 3) = arr_get w (cur + k + 3) ->
  arr_get w (strstart + k + 4) = arr_get w (cur + k + 4) ->
  arr_get w (strstart + k + 5) = arr_get w (cur + k + 5) ->
  arr_get w (strstart + k + 6) = arr_get w (cur + k + 6) ->
  arr_get w (strstart + k + 7) = arr_get w (cur + k + 7) ->
  arr_get w (strstart + k + 8) = arr_get w (cur + k + 8) ->
  exists R sc' mt' (ok : bool),
    lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) m s6u_rom)
              (mkst R (if ok && (sc' <? strend) then ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) else ((waddr! (AddrU.f_longest_match + 0x2ac)) : word)) m s6u_rom)
    /\ (ok && (sc' <? strend) = true -> getr R 22 = zw (k + 8) /\ getr R 21 = getr regs 21)
    /\ (ok && (sc' <? strend) = false -> getr R 26 = zw (W + sc'))
    /\ (forall r : reg, reg_in r [1; 18; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hstr Hwin wb_neI.
  ltac2:(KReplay.run1z (kr_t_Lmatch6u_run ()) [] "#:yqp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3g01=Dg000SS10g00<GS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g002;S1>Q!ss&8!sP%?O1pB1000g002]S1@g003;Q1@Q!s1$4Rf4f3f2O3g00QoS1A!sq$1>0S1Bf6g01?7S1CQ!tx$;iS1D!tf$1!s%$!tl&E!s,%Fg00]aS1Gg01?ZS1HQ15Q1FO2dO3O2g00T3S1Ig00;LS1Jg01@=S1Kp,1pO1g01AKS1Lp,2dsO1O2S1MO1S1NO3Q!ta$Q1Bf7Q!tW$Q1D!tL$2Q!vb%O!tM%PQ1GQ!tC&P!tC$S1QO2Q1IQ1JQ!t7'f2O2O1!s|/8!s|-!uP%!s|$R!s|%S!s|-S!s|&T!s|$f4!sn19!tl1!wy$UO1S1V!si-V!v+&!td$!t?+!vo+EO1S1WO1S1XO1S1YO1!tT%ZO1S1[!t</:!u+1W!sN%\!t9-\!t9,g01BmS1]!wx+^!sq/;!sq-!tE$_!sl-_!u#/]!xd/`O1S1a!yN$5oS1bg00YfS1cg00ZBS1df8O2S1eQ1cf8!tu'2Q!uJ,fO2O2Q1bQ1eg00[hS1gf8Q!xq-O2!tr$@g01CKS1h!s1%DcS1i!sJ&!xG$J!sZ,f:O2!wF'!tt&jO2O3Q!sc$Q!s^2f9!sV%!sI$!v/&@!sQ9!t1-;!t1&!xN$k!t+>:!sQ%k!t+P<!t+&!zA$l!t+>;!sQ%l!t+P=!t+&2!v@/mO1S1n!t9><!s^%n!t9P>!t9&!{8$o!t+>=!sQ%o!t+P?!t+&8O1S1p!t+>>!sQ%!sI$O3g01FCfCfBfAf>O4g01Gdg00::S1qfC!#3&'!t%$3O1g00<lS1rg00=KS1sO1g01Hm!t60O2S1tg01JES1u!s=-1S1vO7!sQ$bQ1cQ1df0O2S1wQ1gf0Q1tO2O2S1xg01K]!s^,f1O2pB0000i201jpB0120!sl$x!so+Q!t7/f!tP$yO2Q1gQ1y!|w-:!tT%zO1S1{O2O2!#8U$pB1120g00[@S1|!sV'!xz&}!|L'!~f$~O1S20O2S21!t+$dQ1}O2S22!tV&20!tE&dg00\DS23Q1}!s<$S24!t>-000S25!u3'!si$6g00\aS27g00]=S28!s`%f1O3!uu'12Ha!uv$1S29Q26Q27!tF'!t'/!sF$:Q1|Q1}Q1_O2S2;Q!tq+1_!tq'Q!tl%!sH%<!tl3=!t/&!tW%1_!tW,!tQ'>!tQ1<!tQ3?Q1Gi226__sat2pB2122i23!s6%3!s6$3i24!s6%4!s6$4i25!s6%5!s6$5S2@!t1$!#=2%^=S2Ag00^]S2B!zM$_IS2CQ!s3%19ES2D!sP%_iS2EQ1@f2O2S2Ff!sE$cS2GQ1@O1O4S2Hg00`GS2I!s8$g00d7S2Jg00aIS2K!s;'b4S2Lg00bSS2MQ2Mg00c3S2Ng00d[S2O!t<%h7S2PQ1@Q!s+$g00fPS2Q!u,$3O2S2RQ!s4&!yo&2S2SO3S2Tg00eFS2U!sC$jO2S2VO3S2Wg01M;S2XQ!s}-Q2TQ!sP&!yH$YO3!s6'D!s}+ZO3O4g00g3S2[O7g00hZQ!uE&Q2NO2S2\g00i<f0f2g00inS2]g00jHS2^g00jhS2!y#$`Q1AQ!s9$kHf0f2O2Q2_O3dg00l4!tC$df1O3O4S2ai264__ff!wz$6i278__varmap!s8$7i285__wit!s5$8i294__x1!y_$9i2:4__x2!s4$:S2b!x\%!#5N&JQ1Jf0!~3$2c!vB&d!#5U%2c!v%$!uv,O3!z;$9!s+$:S2ef0fD!#<0-i2;7__arith!tZ$;i2<;liafast_de!t~%<!tJ/!#6b,BO2S2f!tR$!tO'f!tO4g01MbS2g!sg7CO2S2h!sg&@g01N>S2iQ1=Q1=Q2i!uo&!s//2^Q2^Q1bQ1Ag013mS2jQ2j!sF%O2S2kQ2^O2S2l!sP$lg01NXS2m!#8J2f4O3S2n!#9<:JfGfHO2S2o!uE2S2pO3O2!t'%Q!s~5Q1Jf4!sU/qO3S2r!t672p!sN/s!s}CQ2q!sV/tO3S2u!sN8s!sN/v!s~Et!sV/wO3S2x!sN8v!sN/y!s~Ew!sV/zO3S2{!sN8y!sN/|!s~Ez!sV/}O3S2~!sN8|!sN-30!s~E}!sV/1O3S32!sN730!sN/3!s~D31!sV/4O3S35!sN83!sN/6!#M#$12mS37Q!{=$Q3!#8F%Q34Q36O4S38Q2_O4Q!sH,8g01O5S39O4n010!s#$20101Q!sl61Q33O4Q!sSH2}Q30!sSLzQ2|!sSLwQ2y!sS70!sS7tQ2v!sSLqQ2s!sSJf4Q2p!sRK2f1O4f0O4S3:O3Q1bg01OUS3;Q1qg01P^S3<p,2fxfLQ1CQ1;!xH$2!#O+,2!#O>,!s;+!s%%9!#Ll$O1S3=!s1'!s$/S3>Q1GO3S3?fKg01QeS3@O5Q!tA'3Q2^!#TO$S6S3Af0g01STS3Bf2!#6{/!tb'1!#D6%O1S3CO2S3DO2O2S3EQ3?!u472!s211Q!tu;F!tu&G!vn-000S3HfKQ3@O5!vY$!#<D$Q3EQ2_O3S3I!s:&!#Q/$4!#Q/&S!ss&JO2S3K!#T`$fI!#I,$!#Sj/!sX+P!sX&LO2S3MQ1BfMQ3LO2O3!#Bv&!tL039O3S3N!so6!vE+mO1S3!#VI$3!t+'!#V=53O2O1S3RO3!#Di%3SQ16Q15O1S3T!#?+&1T1S3U!wd$3MS3VQ3T!t?-3O1!t/&WQ!sB32Q1U!tS%X!sJ&Y!sJ&3J!sS41Q!#WM%3Z!sS$!st72!uQ&[!sO%\!sO91Q!sG']!sG/3Q!sP7!vD&^!sP%2AQ3TO1S3_O3!s$'S3`!s/'aO2!wE&!xh-5f1O2S3cQ1BfNf!#@Y&000i2=1rpB112=O2!s$%i2>2okpB012>O2i2?3mt'!s5$?O2i2@3sc!s5%@O2i2A1R!s3$AO2i2B1z!s3$BQ!#H#$2bQ2ef0fEfDO!#Hq$;!#A94fBf!|8$d!#A1-3d!#A13Q!#A+,fCfDO2S3e!#@|&Q!#@wKQ!#@\&!#9X9!#B1/IO2S3!#Br$S3gO3Q2n!#:?Bg!#9o-hO3Q2r!sYCh!sY/iO3Q2u!sYCi!sY/jO3Q2x!sYCj!sY/kO3Q2{!sYCk!sY/lO3Q2~!sYCl!sY/mO3Q32!sYCm!sY/nO3Q35O2!#<Q6nQ34O4S3o!#=?2o!#;cH3mQ31!#<8J3lQ2}!sSLkQ2z!sSLjQ2w!#<eJ3iQ2t!sSLhQ2q!sSLgf4!sR:!#<v$Q3;Q1q!#;Q'MQ3?fLQ!#;e13H!s:&!sY&!#9h,!#9P'J!#9P2!#98$N!#9853SQ3TQ!#4i'!#4`$O!#4`-!#4[0!#4U&!#4N&!#4G&!#4B&!#4=/!un%2AQ2BO1Q!#U/%Q2HQ!#TT%Q2J!#R'+LQ2M!s%$NQ2OQ!#S+5kO2S3pO3S3qQ!#SQ+WQ!#S'$Q2[O7Q2\Q2a!#Qn$!#Qb$!#QY$!#QQ$!#QI%3r!tg&!#5j'2c!t+&s!s4$d!#5\-!#Q8/3tf0fF!#Q8-!#6c:!#5&,DO2S3u!t0$!#6k&u!#6E%!#6k8!sb-EO2S3v!sb&!#6szJO2S3w!#6s%x!#bI;I!sO%y!sO&z!#JZ0!#QE83!#L]-3{!sY2!#Ph73{!sY/!#Mh1!#PC83!#MC/}!sY2!#Ov73!#MF/~!sY2!#OQ73~!sY-4!#NQ1!#O+84!#N+-41!sY1!#N_84!#N/-4!}d$!#3R61Q42O4S43!#7A143!#K~I}Q41!#M$M4!#MULwQ3~!#M$M3}!#M$M3|!#M$L3{!#7@KxQ3z!#7ANNQ3?fM!#7A5M!#7ABK!#7A8O!#7AJP!#7Ai3rQ3tf0fGfF!#DX=DfEO2S44!#4k-44!#4k?fEfFO2S45!#4c~O1fKO2S46!#4:$47!#4c;J!sO%8!sO&9!#X?C46!#8Z$4:!#ETF4:!}d/;!#ETF4;!sY/<!#ETF4<!sY/=!#ETF4=!sY/>!#ETF4>!sY/?!#ETF4?!sY/@!#ET&!|p54@Q31O4S4A!#4^2A!#3\H4?!#DLM4>!#DLM4=!#DLM4<!#DLM4;!#DLM4:!#DL;!sR57Q49!#4^NOQ3?fN!#4^5N!#4^BL!#4^8P!#4^JQ!#Dy~!#Dy[lO2S4BO3S4C!#Dy+3q!#DyS4D!tg&!#Dy/!t+$EQ1JQ3s!#Dy;4Ff0fH!#DyQFO2S4G!t0$!sB&4G!#6f%!#DyCGO2S4H!sb&!#7<zLO2S4I!#6k%J!#7<;K!sO%K!sO&L!#7<DI!#7<%M!sz94K!sF&N!#ElF4N!#4e-O!#ElF4O!sY/P!#ElF4P!sY/Q!#ElF4Q!sY/R!#ElF4R!sY/S!#ElGS!sY/T!#E992}Q4TO4S4U!#7Y2U!#DdLS!#DdM4R!#DdM4Q!#DdM4P!#DdL4O!#7+KMQ4N!sSLJQ4L!#7YNPQ3?fO!#7Y5O!#7YBM!#7Y8Q!#7YJR!#7Yi4DQ4Ff0fIfH!#E9=F!#4G$V!#5'/V!#5'=2o!#4r~O1fMO2S4W!#4I%X!#4r;L!sO%Y!sO&Z!#4rDW!#4R%[!#4r9Y!sF&\!sqHlO2S4]!#E{G]!~N/^!#E{G^!sY/_!#E{G_!sY/`!#E{G`!sY/a!#E{Ga!sY/b!#E{&!}#6bQ2}O4S4c!#4m2c!#DFIa!#DsN`!#DsN_!#DsN^!#DsN]!#DsM[Q4\!sSLXQ4Z!#4mNQQ3?fP!#4m5P!#4mBN!#4m8R!#4mJS!#EH~!#EH[nO2S4dO3S4e!#EH+4C!#EHTf!tg&!#EH/!t+$g!|-$E!#EH<hf0fJ!#EHQHO2S4i!t0$!sB&4i!#6~%!#7C63f!sQ&!#7CzNO2S4j!#6r%k!#7C;M!sO%l!sO&m!#6PDj!#6{%n!#7C9l!sF&o!sqHlO2S4p!sq=!sF$q!#F&G!$5O-4r!#F&Gr!sY/s!#F&G!$65-4t!#F&G!$68-4u!#F&Gu!sY/v!#EO:zQ4vO4S4w!#7`2w!#DzLu!#DzNt!#DzN!$0bM4r!#6^KpQ4!#84LnQ4o!sSLkQ4m!#7`NRQ3?fQ!#7`5Q!#7`BO!#7`8S!#7`JT!#EOjfQ4hf0fKfJ!#EO=HfIO2S4x!#52/x!#52>y!#52~O1fOO2S4!#pm%4z!#52;N!sO%{!sO&!$>rD4y!#4j%}!#4?9{!sF&~!sqHlO2S50!sq=!sF$1!sqHnO2S52!#FBF5!$E]-53!#FBF5!$?9-54!#FBF5!$F<-55!#FBF55!sY/6!#FB&!}?556Q2zO4S57!#5,157!#5,H55!#E:M54!#E:M53!#E:M52!#E:L50Q51!#4XK}Q4!#s?K4zQ4|!#5,NSQ3?fR!#5,5R!#5,BP!#5,8T!#5,JU!#Eg~!#Eg[oO2S58O3S59!#Eg,e!#EgS5:!tg&!#Eg/!t+$;!~E$g!#Eg;5<f0fL!#EgD3w!sw$!#6-%3w!#7,%!#7J646!sQ&!#7JzPO2S5=!#6y$5>!#7J;O!sO%?!sO&@!#5dC5=!#7&$5A!sz95?!sF&B!sqHlO2S5C!sq=!sF$D!sqHnO2S5E!sq=!sF$F!#FIF5F!#6%-G!#FIF5G!sY/H!#FIF5H!sY/I!#FIF5I!sY/J!#En:wQ5JO4S5K!#7g2K!#4520!#EA:5I!#EAM5H!#EAL5G!#7:KEQ5F!sSLCQ5D!sSLAQ5B!sSL>Q5@!#7gNTQ3?fS!#7g5S!#7gBQ!#7g8U!#7gJV!#7gi5:Q5<f0fMfL!#5A:48!#5A-48!#5A>K!#5A~O1fQO2S5L!#4p%M!#5A;P!sO%N!sO&O!#3[DL!#4y%P!#3[9N!sF&Q!sqHlO2S5R!sq=!sF$S!sqHnO2S5T!sq=!sF$U!sqHoO2S5V!#FXGV!#4'-W!#FXGW!sY/X!#FXGX!sY/Y!#FX&!}N6YQ2wO4S5Z!#5<2Z!#5<H5X!#EPNW!#EPNV!#EPMTQ5U!sSLRQ5S!sSLPQ5!#t'K5MQ5O!#5<NUQ3?fT!#5<5T!#5<BR!#5<8V!#5<JW!#E}~!#E}[pO2S5[O3S5\!#E}+59!#E}T]!tg&!#E}/!t+$^!|-$;!#E}<_f0fN!#E}D4!$_w$!#6F%4I!#7E%!#7b7W!sQ&!#7bzRO2S5`!#79%aO3S5b!#7e9Q!sR%!$vJ%5dO3S5eO2S5f!#3V@`!#7K%g!#6,9!$M%%5h!#6,D`!#7K%i!sq=!sF$j!sqHnO2S5k!sq=!sF$l!sqHoO2S5m!sq=!sF$n!#FyGn!#6}-o!#FyGo!sY/p!#FyG!$vS-5q!#FF:tQ5qO4S5r!#802r!#FFIqQ5p!#EqM!#c2K5mQ5n!sSLkQ5l!sSLiQ5j!sSLgQ5h!sSLaQ5d!#80NVQ3?fU!#805U!#80BS!#808W!#80JX!#FFj]Q5_f0fOfN!#5b;Y!#5b/Y!#5b>l!#5b~O1fSO2S5s!#56%t!#FF;R!sO%!$YQ$S5vO3O2S5w!#3'@s!#5<%!$XD95!$ZU$S5!$~oD5s!#5<%z!sq=!sF${!sqHnO2S5|!sq=!sF$}!sqHoO2S5~!sq=oO2S60!sqHpO2S61!#G<F6!$Wm-62!#G<F6!#gI-63!#G<&!}i563Q2tO4S64!#5W164!#5WH62!#F4M61!#F4M~Q60!sSL|Q5!$XJK5zQ5!$WvK5xQ5!%#{K5tQ5v!#5WNWQ3?fV!#5W5V!#5WBT!#5W8X!#5WJY!#Fa~!#Fa[VO2S65O3S66!#Fa,\!#FaS6!tg'!#Fa/!t+$8!}7$^!#Fa;69f0fP!#FaEj!sw$!#60$!s4$p!#7};y!sQ&!#7}zTO2S6:!#7T$6;O3S6<!#8$9S!sR%!#f4%6>O3S6?!#3SB:!#7`$6@!#5O86!#f-%6A!#5OC6:!#7`$6B!sq=!sF$C!sqHnO2S6D!sq=!sF$E!sqHoO2S6F!sq=!sF$G!sqHpO2S6H!sq=!sF$I!#GQF6!#ec-6J!#GQF6J!sY/K!#Fv:qQ6KO4S6L!#8E2L!#8EGf4Q6J!#8DKHQ6!#fjK6FQ6!#f>K6DQ6E!sSLBQ6C!sSL@Q6A!sSL;Q6>!#8ENXQ3?fW!#8E5W!#8EBU!#8E8Y!#8EJZ!#8Ei67Q69f0fQfP!#5w;{!#5w/{!#5w=5?!#5w~O1fUO2S6M!#5K%NO3S6O!#5w9T!sR%P!sR&QO3S6R!~SCM!#5W%S!~S:P!sF&T!#3FDM!#5W%U!sq=!sF$V!sqHnO2S6W!sq=!sF$X!sqHoO2S6Y!sq=!sF$Z!sqHpO2S6[!sq=!sF$\!sqHVO2S6!$NxG6!$Nx-6!$Nx'!~+6!$JD$S6_!#5r2_!#G9I!$JXM6[Q6!$JXK6YQ6Z!sSLWQ6X!sSLUQ6V!sSLSQ6T!sSLNQ6Q!#5rNYQ3?fX!#5r5X!#5rBV!#5r8Z!#5rJ[!#G9~!#G9[DQ1OO1S6`O2S6aO3S6b!#GA+66!#GATc!to&!#GA-!t+%d!|6$8!#GA<ef0fR!#GAD5=!sw$!#6P$Q5=!#8'%!#8H7L!sQ&!#8HzVO2S6!%@T%6!#ew91JfU!sO%!%\0$S6i!#4'Df!#7z%j!#4v9h!sF&k!sqHlO2S6l!sq=!sF$m!sqHnO2S6n!sq=!sF$o!sqHoO2S6p!sq=!sF$q!sqHpO2S6r!sq=!sF$s!sqH!wp$t!sq=!sF$u!#H-G!$M[-6!$M[9f4Q6vO4S6!$MZ26w!#8^ItQ6!$MZK6rQ6!$M,JQ6pQ6!#YsLnQ6!#hMK6lQ6m!sSLjQ6k!sSLgQ6i!#8_NZQ3?fY!#8_5Y!#8_BW!#8_8[!#8_J\!#GSjcQ6ef0fSfR!#61;N!#61/N!#61>c!#61~O1fWO2S6x!#5`%y!#61;V!sO%z!sO&!#ebD6x!#5i%|O3S6}!sI8z!sI&~O3S70O2S71!szDlO2S72!~n:z!sF&3!tmHnO2S74!sq=!sF$5!sqHoO2S76!sq=!sF$7!sqHpO2S78!sq=!sF$9!sqHVO2S7:!sq=!sF$;!sqG6`O2S7<!#HI&!~G57<f4O4S7=!#6517=!#65H7:Q7;!#3\J78Q79!sSL6Q77!sSL4Q75!sSL2Q73!#5`K|Q6!$NcK6yQ6{!#65N[Q3?fZ!#655Z!#65BX!#658\!#65J]!#65bg01U>S7>Q5bQ5eO2g01U`S7?!#6,%!s<%3Q5fO2Q!#tD$!sB+6<Q6?O3!#5pUf5Q!#5xKZO2S7!%Re%7AO3S7B!#5{9Y!sR%C!sR&DO3S7E!|kB7!%5l%7!#bm97C!sF&!#bmD7!$p=%7H!sq=!sF$I!sqHoO2S7J!sq=!sF$K!sqHpO2S7L!sq=!sF$M!sqHVO2S7N!sq=!sF$O!sqG!#5&$P!sq<!sF%Q!#DV8Q7PQ7QO4S7R!#5H2R!#5HINQ7!%/YK7LQ7M!sSLJQ7K!sSLHQ7!#f-K7FQ7!#f-K7AQ7!$LqK!xL&!%j6%7C!s1$!sc&S7S!#5[G^Q3?f]!#5[5]!#5[B[!#5[8_!#5[J`!#5[:S7T!#5^Df1!#4~&OQ6RO3S7Up,6wb_eqI!#Gh$f0!th&@!&<Q/Q6gO2!s82iO2O3Q7>Q6}Q70O2!#6+,!s7$3Q71O2!#5NFXO!&DS&!#5E9W!sI-!|}%!t:+!t&CY!t&CX!sI-!#80~!t\$_O2S7!%5_$S7WO3S7X!te:^!sR%Y!sR&ZO3S7[!#3qBV!#6u%\!#3q9Y!sF&]!#4dDV!#6u%^!sq=!sF$_!sqHpO2S7`!sq=!sF$a!sqHVO2S7b!sq=!sF$c!sqG!#6u$d!sq<!sF%e!#7=:dQ7eO4S7f!#7=2f!#7=IbQ7c!#59K`Q7a!sSL^Q7_!sSL\Q7]!sSLWQ7Z!#6hN!%=}&!wb%k!#6h,g!#6hGcQ3?fb!#6h5b!#6hB`!#6h8d!#6hJe!#6h<h!#6hM7BQ7EO3S7i!#6h+!~t3[!#4/%S7j!~\&Z!s:-k!#7::7j!#7:27k!#7:&!#47B\O!&S@&S7l!#419[!sL0m!#80-7lQ7mO3Q2m!s1&2!#88H]!sw+!tB:\!sI-!#88Q^!t&C]!sI-!#88~!t\$dO2S7n!#6n%oO3S7p!te:c!sR%q!sR&rO3S7s!#4lBn!#6}%!#c697q!sF&u!#5_Dn!#6}%v!sq=!sF$w!sqHVO2S7x!sq=!sF$y!sqG!#6}$z!sq<!sF%{!#7E:zQ7{O4S7|!#7E2|!#7EIxQ7!$<PK7vQ7!$~7K7tQ7!#f7K7oQ7r!#6pNn!{H$!w5'l!#6p,}!#6pGhQ3?fg!#6p5g!#6pBe!#6p8i!#6pJj!#6p<~!#6pNXQ7[O3S80!#6p<`!~g&S8!}<'_!s:-2!#6p:81!#6p282!#6pJaO!&aw&S8!#4P:`!sL04!#6p-83Q84!#6p$!s1%!#6pIb!sw+!tB:a!sI-!#6pQc!t&Cb!sI-!#6p~!t\$iO2S85!#5N$86O3S87!te:h!sR%!$r#$S89O3S8:!#4?A85!#5]$8;!ud988!sF&<!#52C8!&ok$S8=!sq=!sF$>!sqG6`O2S8?!sq<!sF%@!#5}98?Q8@O4S8!%ql28A!#5}H8=Q8>!#4NJ8;Q8<!sSL6Q89!#5PM85!z$$!v`'n!#5P+8B!#5PGmQ3?fl!#5P5l!#5PBj!#5P8n!#5PJo!#5P;8C!#5PNpQ7sO3S8D!#5P<e!}G&S8E!{t&d!s:-F!#5P;E!#5P3F!#5PJfO!&oC&S8G!}I:e!sL0H!#5P/GQ8H!#5P%!s1$!#5PIg!sw+!tB:f!sI-!#5PQh!t&Cg!sI-!#5P~!t\$!x%$!$oA$S8JO3S8K!te:m!sR%!%xA$S8MO3S8N!#3jBI!#4=%O!#3j9L!sF&P!#4]DI!#4=%Q!sq<!sF%R!#4]:QQ8RO4S8S!#4]2S!#4]IOQ8!%mAJQ8JQ8M!#40N!$sW&!v3%o!#40,T!#40GrQ3?fq!#405q!#40Bo!#408s!#40Jt!#40<U!#40M87Q8:O3S8V!#40<j!|#&S8W!zT&i!s:-X!#40;W!#403X!#40JkO!&{G&S8Y!|%:j!sL0Z!#40/YQ8Z!#40%!s1$!#40Il!sw+!tB:k!sI-!#40Qm!t&Cl!sI-!#40~!t\$sO2S8[!~f&\O3S8]!te:r!sR%^!sR&_O3S8`!#3=B[!~u&a!#3=9^!sF&b!#3=:aQ8bO4S8!%m@28c!#3=I\Q8_!~hO!#lV$!tk&!wK$!~h'd!~hHwQ3?fv!~h6v!~hCt!~h9x!~hKy!~h=e!~hOKQ8NO3S8f!~h=o!z_&S8g!y4&n!s:-h!~h<!#nJ38h!~hK!w[$V!~B%i!za:o!sL0j!~h0iQ8j!~h&!s1$!~hJq!sw+!tB:p!sI-!~hRr!t&Cq!sI-!~h~!~h%xO2S8k!}F&lO3S8!sZ:fw!sR%!#[/%8oO3S8p!}u9lQ8oO4S8q!}u3q!}uI1JQ8k!ux$!s1$!#]=$!~,:!}E8|Q3?f{!}E6{!}ECy!}E9}!}EK~!$-t\!}B,]Q8`O3S8r!}B=t!y9&S8s!wf&s!s:-t!}B<s!}B4t!|F%u!}EGuO2S8v!xp$O3S8w!yA:t!sO%x!sO+y!}K0wQ8y!}K&!s1$!}KJvO2!sw&!tE:u!sI-!}KRw!t&Cv!sI-!}K[!{O8!tU0}O2S8z!|p&{!tI&|!s=%|!s=&}O4S8~!|h3~!|h8!|'7p+01BQ3?p+01A!{u$S90!|40!s@,!|7>~!|78p+01C!|:Jp+01Df1O2S91!|@cmQ8pO3S92!|@=y!x-&S93!vw&x!s:-4!|@;93!|@394!{;$95g01VCQ1Jf!wx&96Q3CO2g01VjS97Q1gQ!s9&Q1cQ3CQ96!{R$!sA%1Jf{!s^&8!sK08O2!yvQ!ynD!x?$!ua&!sB%p+01@!s=/O!%'@&!yI;E!yI&D!yI&9!yI4D!yIB!z7%!yL;F!yLNG!yL%:!yLZ0!wE&!|`&9;!w}'WJS9<g01WkS9=g01Y9S9>Q1q!vG$g01ZES9!u{$Bg01[OS9!w3$3V!w9$!'Gp&!s5&!wB'!s6%f|!s-&}Q2AQ1@O1!&yn&g01[lS9AO3p,2F1g01]9S9BO4S9CO3S9Dg01^CS9EQ39g01_QS9Fg01`CS9GQ9Gg01aQS9HQ1r!s%~1rQ1!'IY$9IO1S9JO1S9KO1S9LO1S9MO1S9NO1S9OO1S9PO1S9QO1S9RO1S9SO1S9TO1S9UO1S9VO1S9WO1S9XO1S9YO1S9ZO1S9[O1S9\O1S9]O1S9^O1S9_O1S9`O1S9aO1S9bO1S9cO1S9dO1S9eO1S9fO1S9gO1S9hQ!u~%!s4%iO1S9jO2S9kQ!v>+!s<%lO1S9mO1S9nO2S9og01b_S9!%C2$1!'/$3!s%~!s%d~!'-j6!s$~1S9q!s/'rO1S9sO4S9tQ3VQ9=Q!zd$Q9FQ!zZ$Q9n!s+$!w^$!w;%uO2S9vO2Q9pQ1}O1S9wO2S9xQ!wC,1Q!t0,yO1S9zO4S9{!t0%g01cmS9|!s~$vQ!x-%}Q1j!za'g01e;S9~Q1s!tS'u!sM%:0!t3$jO1S:1O2O2S:2O4S:3!u2'|Q9o!sp-Q!sk0j!sk&4Q!sc'5O4S:6!uo/g01fIS:7Q:5Q!t&%8!v67o!si$S:9Q!uQ$::!sK7}!sK&;!sK&<!tt-}Q1k!tt5!uV&kO1S:=!tq%>O4S:?!uV1!s`74Q!sX'@O4S:A!t_0:7Q:@Q!sr%B!uF:=O2S:C!ty&D!uF:!sK$E!sK&F!uF1l!uF<lO1S:G!tl%HO4S:I!uF1l!uF9!sX&JO4S:K!uF4JQ!sr%L!uF:GO2S:M!ty&N!uF:!sK$O!sK&P!uF1n!uF<nO1S:Q!tl%RO4S:S!uF1n!uF9!sX&TO4S:U!uF4TQ!sr%V!uF:QO2S:W!ty&X!uF:!sK$Y!sK&Z!uF1o!uF<oO1S:[!tl%\O4S:]!uF1o!uF9!sX&^O4S:_!uF4^Q!sr%`!uF:[O2S:a!ty&b!uF:!sK$c!sK&d!uF1p!uF<pO1S:e!tl%fO4S:g!uF1p!uF9!sX&hO4S:i!uF4hQ!sr%j!uF:eO2S:k!ty&l!uF:!sK$m!sK&n!uF1V!uF<VO1S:o!tl%pO4S:q!uF1V!uF9!sX&rO4S:s!uF4rQ!sr%t!uF:oO2S:u!ty&v!uF:!sK$w!sK&x!td06`!td89pQ6`O1S:y!tl%!s`${!v$0!s`80Q!sX'|O4S:}!uF4zQ!s@%~!s@,2_g01g;S;0!t~$nQ9wO2S;1!vs$ZO1S;2O4S;3Q2AQ9=O1O3S;4O3S;5O3S;6O3S;7O3S;8O3S;9O3S;:O3S;;O3S;<O3S;=O3S;>O3S;?O3S;@O3S;AO3S;BO3S;CO3S;DO3S;EO3S;FO3S;GO3S;HO3S;IO3S;JO3S;KO3S;LO3S;MO3S;NO3S;OO3S;PO3S;QO3S;RO3S;SO3S;TO3S;UO3S;VO3S;WO3S;XO3S;YO3S;ZO3S;[!$n'$p-0!s%%!#Jo&!#Fh&2Bg01gmS;\g01hYS;]!'X7$iBS;^Q1@Q9JO2S;_Q!s?$Q!s:&IO2S;`!s:0!wl&O2S;ag01ik!sn%jT!sC$!'qn%2!sS'sO2S;b!'BJ';cg01k5S;dO2!%%Y&O3S;e!%%^+DQ1@!s+'EQ1@f4O2S;ff2Q!'aY+;gf1!sD&3O2S;hO4S;iQ!'ah+`eS;j!%&D8!%&[E!'aH$!'n5%2S;kQ6aO3S;lg01kaS;m!%&{%3CO2S;n!%&]%S;og00RIS;pQ2MO1Q!tP9g00cSS;q!sB:gSS;r!sB7f6O6S;sQ!s`9!uNHSQ;nO3Q;m!uY'7O2S;t!u6+uQ!tI:7O6S;vO7O7S;wQ!uVA!to;!t%:8O6S;x!u5HRQ;tO3g00eiS;yg00n0S;z!sA$YQ10!#Gz$3S;{!uG+|O7S;}!u#'g01lHS;~!v^\TQ;kO3S<0Q2X!xq&9r!#T1$[O7O6S<1O8O8O8!%0XFi2C4__x3!s4$Ci2D4__x4!s4$Di2E4__p!'e^$Ei2F4__p!#Rf$Fi2G4__p!s^%G!~N9!#S,$!#Xq%<2!zg%<3Q1bf5Q1b!sF+3CO2!|n$<4f6O2O2S<5Q1bf8Q1c!sH$f5O2Q2!sH$6O2S<7!#Y`&JQ1Jf3!sb%8f5O2S<9Q9rO3g01llS<:!#U7$S<;!#U@'!s+/!%2s'!s+$C!s+$D!s+$E!s+$F!s+$G!#UH%d!#TS'O2S<<!tk$tQ2<O2S<=!'pL&!#Tf&O2S<>Q1tp+0!#T}/!+&4+p,4Hstrp,2HWO:S<?!$}&-g00QVS<!%56%g01mIS<AQ9CQ9oO2Q!s1&sO2O3O1S<BeQ!#Vh+!sA$tO4S<CeQ9<Q9=Q9DQ9{Q;Z!#7D1!ww4!#7J%Q;\!#7#0KO2S<DQ;cO3Q!#631<E!#631!#5l$!#68,5O2f3!#65+O4S<F!%9<'!#5v]R!#5f$<GQ;mQ!#5V+<H!~y[v!tEA;k!#4b,!z1$I!}&'7S<J!tD[x!#6J]<IQ;nO3S<K!uz$!#6B'<L!#5?:9O6S<M!u%%N!#6Bp:O6S<O!#8QJtO3Q;yQ!#5}+<PO7!t_,!#5u\!y3'!t9,kO3S<QO3Q!'ui$!#63'yO2S<R!#66,S!#66$!#68H!#60$!#6$&H4__x5!s4$H!#6-$!#5~$!#5v$i2I4__p!#6V$I!}6?!#5j$0!#62%T!#62%UQ1bf6Q1gf3f5O!+1|$f8!#6B+!#gM$!#5W$Vf9!#6B$WQ1bf;!#6B%4f6!#6B'XO2!#6?/4Q1Jf5!#6y$!'ZS$9yO3Q!#6<+Y!#6<7!#6BBH!#6H4!s+$If0Q<<Q<=Q<>!+'o%~O2S<Z!#5}-tf~!#6&'p+01@f2fu!#61/=!%42/!#6%&!#5q&x!#5|+zO2S<[!#6#$\!#6#3{O4S<]!#6#,:3Q;Yg01nSS<^!sQ+!+-h+tQ1vg00=jS<_!#jH&!'cu,|O2f}O2S<!&'3%<a!#9,/bQ<ap,2F1Q1sQ1JQ8|!sM&cO2S<dfl!#Gg>!#7F4<D!#7O&`Q;bO3S<e!#7I&!#7p8LO2S<f!s:'!#H6'a!sd&gO3!#813O3S<h!#83'!#7bD;o!#3^Y!~<A!%Jg$dO2S<iQ;yQ2S!#3@'j!saBSQ;mQ!#7T'S<kO7S<l!ttw!ti%;k!t9+mQ;vO7S<n!t<C!#74-!tG[g018HS<oQ!#8o+0Q2VO3S<pQ2RO3S<q!%M|'!st@q!#9F/O7S<rO8S<s!#5uX!#5m:!{L<<3Q1!+7k&2O2S<tQ1g!#D6$S<uO2S<v!sG,4O2S<wf7O2S<xQ1bf9!#5o+7!#5o$6O2f:!#5l$y!s_+Q!}v-f4f5!sN%S<!%>J%<{!t$%|O2Q1gQ<|f7!sh%}!#5m&~!#5gdf0!#5^'!#DX%fO2S=0!#5a/!#5V$!#5f+f2fufv!#5c%O<S=1!#5a-S=2fkQ<bQ=2O2!%T{/1!%T~5!#C-$Ff1Q;hO4S=3!%U6H<p!'^p,RQ<q!%TmO!y2%S=4!xc-!#:-+Q2c!xc$=5!wO%=6!#;Y$<_Q=6f0O2O!%U%1!w/%S=7f0!vI3O3S=8!v<19g01odS=!&]=%!#73&O1Q1vQ<cQ<bQ2!&>Z%!#yA&vO2S=;!vjC!vZK2WQ2XQ!}\/!s+/;k!}`$Q2SO3S=<!}u$Q;k!v~X=!v~32!{[12f0O2f1O2S=>!w2$f!vz<?f0!#<~1~O3S=@!vz/O8S=AO=Q2iQ2CQ1?O1S=BQ=B!#}b&>Q=BO1S=Cg020AS=D!#<L%B!#}w$Q<AQ!#{f$CQ!#{aM}!s-&~!#{a2Q!#{\'Q9BO4S=EQ9}O2S=F!%1;$1!#\3'4g021GQ=Bf0O2S=G!$'Q&g021iS=Hf0O1Q<AQ=EQ:!v@$O2i2J2bs!w/$JO2S=I!#??2:3O4S=J!#??-6Q;XQ!#?:;!w`-Mf!tv$!'FL%=L!#?$-=MQ=L!#?$/!#4^%=NO2S=O!#?$\_Q<e!#>=+!sM3fQ<g!#>Y6=P!#>Y~!#>YG!#<c$!#=v+=Q!sVBIQ;m!#>~+O7S=R!#=5Cn!#OFs;uQ!#NH%=S!t'+<rO8S=T!#<V~!#<V95O2Q1gf5!~b$2S=UQ!#<<34!#<<2=VQ!#;U'=W!#;Um=0f~!#Y4?!#;H1X!#820YfkQ=MQ=Y!#;H'=4Q!#8n'!sw6O3S=Z!sj1[Q!#8q8=N!t%$!#8]&==Q!#5s4!#[N,3S=\!#5{2]!#5{$!#5s-=CQ!#5f6=EQ9oO2S=^!#4b3Q!#4V+Q!#4Q05!$4w&!#4K&_!#4K36O4S=`!#4K-8Q;WfV!#M[/:5!#M['!#5M$!sm48O4eS=a!sm-:Q;V!#4/>!#k&,!#jI+!#35]!#g-D}!#VS_!#@w$!#U|-=b!}S^!}MF<3Q<5Q!#cj-<9!#80%c!#TG1=d!}%R!|{0Q!#bQ0!#SI2:9O2Q!#S>%=e!xi4:O4S=f!yX/<Q;U!#b?D!#af,!#8~};vQ<kO7S=g!#N6N!t1P<OQ;|O7S=h!sg+!y1'!#7`mB!#[wB!#jn$6Q<uO2S=iQ!#[=03!#[=+=!yY$k!xR'{!yb3l!yb8!#['g!#Zy1!#L>6!#Zy0S=m!zY@;!zY-n!zY4<O4S=o!zY/?Q;T!#BXC<!&]X%=p!#BN/qQ=p!#ZP2!sM$rO2S=s!#BNC!#Y2q!#W^D!#Vj~!#Vj+Q!#Ve13pO3S=t!#Ve$=u!#VeG=u!#Ve2=vO8S=w!#A5~!#A50<vQ<xQ!#Ul4<!%l2%=xf!|K$!+fn%=y!#U\%=z!|F'{!|@eQ!#Tp2|fkQ=qQ=|!#TpD!#Q+J=t!#T`/=u!#P`W}!v^-!#:=&=!'}0$S=~!#TV+~!#TV=>0Q!#TB1>1!#BJ:r!u}$!#T%k!+7O$!zx/=<!zx$!#ShY>2!v-33s!yW&=>!v4$!#SX;>3Q!#SD3>4!#DGH=F!%LK$!#D<G>!#D<1>5!#6/3?O4S>6!#6/-AQ;S!#6/C=!'p2%>7!#6/->8Q>7!#QW2!sM$9O2S>:!#6/C!#P`q!#OBf!#N_,=vO8S>;!#4P~!#4P0!#NG$=VQ!#3y'><!#3yf!#MI0>=fkQ>8Q>=!#MI+}Q>0Q!#M,1>>!}a:>9Q>8!}a,>2Q>3Q!#Li3>?!{HJ^!{HN@!{H3@!{H4AO4S>A!{H/BQ;RfQ!#?=0@!#L^+>!#L^7BO4eS>B!sm-DQ;Q!#L^~!#L^~!#L^6!#8u$!#L^->C!#L^~!#L^:kO2S>D!#Ez1>E!{_R!#L^OC!#E'+>F!xi4DO4S>G!yX/FQ;P!#L^~!#L^7!#L?f!#Kx,!xK'!#Kx~!#Kx5!#Kn$!#KS'=x!xW3H!xW8!#KS[Q!#JnAE!xi-!#fH4FO4S>!#fH/IQ;O!#JnGlO2S>K!#;e/LQ>K!#Jn2!sM$MO2S>N!#Jn~!#Jn~!#Jnr4BO3S>O!#Jn$>P!#JnG>P!#Jn2>QO8S>R!#Jn~!#JnL!xT$Sf4O2S>T!#Jn$>T!#Jn%>U!{a'V!#=sf!#Jn0>WfkQ>LQ>W!#Jnl>O!#Jn/>P!#GfWX!v^-!#Jn-!vI$Y!#Jn'>Y!#Jn>Z!#Jn3!#f::>MQ>L!#Jnm!+=D$!#Jn14B!#Jn\\!v-34E!#Jn,l!#Jn>]!#Jn5^!#JnLl!#BLJH!#BL2!#h+4IO4S>!#h+/KQ;N!#JnG!xg$!$5I/>bQ>a!#Jn2!sM$cO2S>d!#Jn~!#Jn~!#Jn%!#4P$e!#Jn~!#Jn9!#3y+f!#3yf!#Jn1gfkQ>bQ>g!#3y'>XQ>Z!#Jn3h!}a;cQ>b!#Jn,\Q>]!#Jn5i!#JnL!{HLJ!{H3j!{H4KO4S>k!{H/LQ;MfL!#?=0J!#Jn+H!#Jn7LO4eS>l!sm-NQ;L!#Jn~!#Jn~!#Jn6!#8u$!#Jn/m!#Jn~!#Jn:lO2S>n!#E=2o!{_R!#JnOM!#E',p!xi4NO4S>q!yX/PQ;K!#Jn~!#Jn~!#Jn'm!#Jn~!#JnJ>S!xW3r!xW8!#Jn{O!xi-s!xi4PO4S>t!xi/SQ;J!#JnGnO2S>u!#;e/vQ>u!#Jn2!sM$wO2S>x!#Jn~!#Jn~!#JnsdO3S>y!#Jn%z!#JnHz!#Jn3{O8S>|!#Jn~!#JnL!xT$}!#Jn$~!#Jn%~!#Jn%?!{F&S?1!#=sf!#Jn0?2fkQ>vQ?2!#Jnmy!#Jn0z!#GfV?3!v^-!#Jn-nO2S?4!#Jn'?4!#Jn=?5!#Jn2?6!#@3:wQ>v!#Jnne!#Jn6d!#Jn[?7!v-34g!#Jn,n!#Jn=?8!#Jn4?9!#JnLn!#BLJR!#BL1?:!#6/3SO4S?;!#6/-UQ;I!#JnG!xg$<!#6/-?=Q?<!#Jn2!sM$>O2S??!#Jn~!#Jn~!#Jn&{O8S?@!#Jn~!#Jn9!#3y+A!#3yf!#Jn0?BfkQ?=Q?B!#3y'?3Q?5!#Jn2?C!}a:?>Q?=!}a,?7Q?8!#Jn4?D!#JnL!{HLT!{H3E!{H4UO4S?F!{H/VQ;HfG!#?=0T!#Jn+R!#Jn7VO4eS?G!sm-XQ;G!#Jn~!#Jn~!#Jn7y!#Jn2?H!#Jn~!#Jn:nO2S?I!#E=1?J!{_R!#JnOW!#E'+?K!xi4XO4S?L!yX/ZQ;F!#Jn~!#Jn~!#Jn&!xK'!#Jn~!#JnE}!xW3M!xW8!#Jn{Y!xi-N!xi4ZO4S?O!xi/]Q;E!#JnGoO2S?P!#;e/QQ?P!#Jn2!sM$RO2S?S!#Jn~!#Jn~!#Jnr58O3S?T!#Jn$?U!#JnG?U!#Jn2?VO8S?W!#Jn~!#JnL!xT$Xf4O2S?Y!#Jn$?Y!#Jn&Z!{a'[!#=sf!#Jn1\fkQ?QQ?\!#Jnl?T!#Jn/?U!#GfW]!v^-!#Jn-!vI$^!#Jn+^!#Jn>_!#Jn3`!#@3:RQ?Q!#Jnm!+Gq$!#Jn158!#Jn\a!v-35;!#Jn,o!#Jn>b!#Jn5c!#JnLo!#BLJ\!#BL2d!#6/3]O4S?e!#6/-_Q;D!#JnG!xg$f!#6//gQ?f!#Jn2!sM$hO2S?i!#Jn~!#Jn~!#Jn%!#4P$j!#Jn~!#Jn:!#3y'k!#3yf!#Jn1lfkQ?gQ?l!#Jn+]Q?_!#Jn3m!}a;hQ?g!#Jn,aQ?b!#Jn5n!#JnL!{HL^!{H3o!{H4_O4S?p!{H/`Q;CfB!#?=0^!#Jn+\!#Jn7`O4eS?q!sm-bQ;B!#Jn~!#Jn~!#Jn6!#8u$!#Jn/r!#Jn~!#Jn:oO2S?s!#E=2t!{_R!#JnOa!#E',u!xi4bO4S?v!yX/dQ;A!#Jn~!#Jn~!#Jn'r!#Jn~!#JnJ?X!xW3w!xW8!#Jn{c!xi-x!xi4dO4S?y!xi/gQ;@!#JnGpO2S?z!#;e/{Q?z!#Jn2!sM$|O2S?}!#Jn~!#Jn~!#Jns[O3S?~!#Jn$@0!#JnG@0!#Jn2@1O8S@2!#Jn~!#JnLpO2S@!%R|$@4!#Jn$@4!#Jn%@5!{a&@6!#=sf!#Jn0@7fkQ?{Q@7!#Jnm~!#Jn/@0!#GfV@8!v^-!#Jn-!vI$9!#Jn'@9!#Jn=@:!#Jn2@;!#@3:|Q?{!#Jnn\!#Jn6[!#Jn[@<!v-35^!#Jn,p!#Jn=@=!#Jn4@>!#JnLp!#BLJf!#BL1@?!#6/3gO4S@@!#6/-iQ;?!#JnG!xg$A!#6/-@BQ@A!#Jn2!sM$CO2S@D!#Jn~!#Jn~!#Jn%!#4P$E!#Jn~!#Jn9!#3y+F!#3yf!#Jn0@GfkQ@BQ@G!#3y'@8Q@:!#Jn2@H!}a:@CQ@B!}a,@<Q@=!#Jn4@I!#JnL!{HLh!{H3J!{H4iO4S@K!{H/jQ;>f=!#?=0h!#Jn+f!#Jn7jO4eS@L!sm-lQ;=!#Jn~!#Jn~!#Jn7~!#Jn2@M!#Jn~!#Jn:pO2S@N!#E=1@O!{_R!#JnOk!#E'+@P!xi4lO4S@Q!yX/nQ;<!#Jn~!#Jn~!#Jn&!xK'!#Jn~!#JnD@3!xW3R!xW8!#Jn{m!xi-S!xi4nO4S@T!xi/qQ;;!#JnGVO2S@U!#;e/VQ@U!#Jn2!sM$WO2S@X!#Jn~!#Jn~!#Jnr65O3S@Y!#Jn%Z!#JnHZ!#Jn3[O8S@\!#Jn~!#JnL!xT$]!#Jn$^!#Jn%^!#Jn&_!{a'`!#=sf!#Jn1afkQ@VQ@a!#Jnl@Y!#Jn0Z!#GfWb!v^-!#Jn-!vI$c!#Jn+c!#Jn>d!#Jn3e!#@3:WQ@V!#Jnm!+Po$!#Jn165!#Jn\f!v-368!#Jn,V!#Jn>g!#Jn5h!#JnLV!#BLJp!#BL2i!#6/3qO4S@j!#6/-sQ;:!#JnG!xg$k!#6//lQ@k!#Jn2!sM$mO2S@n!#Jn~!#Jn~!#Jn&[O8S@o!#Jn~!#Jn:!#3y'p!#3yf!#Jn1qfkQ@lQ@q!#Jn+bQ@d!#Jn3r!}a;mQ@l!#Jn,fQ@g!#Jn5s!#JnL!{HLr!{H3t!{H4sO4S@u!{H/tQ;9f8!#?=0r!#Jn+p!#Jn7tO4eS@v!sm-vQ;8!#Jn~!#Jn~!#Jn6!#8u$!#Jn/w!#Jn~!#Jn:VO2S@!$|U2@y!{_R!#JnOu!#E',z!xi4vO4S@{!yX/xQ;7!#Jn~!#Jn~!#Jn'w!#Jn~!#JnK]!xW3|!xW8!#Jn{w!xi-}!xi4xO4S@~!xi/{Q;6!#;eF6`O2SA0!#;e-A1QA0!#;e'8{O2SA2!#;Z~!#;Z~!#;Z%!#JclaO3SA3!#Jc$A4!#JcGA4!#Jc2A5O8SA6!#=9~!#=99!#Jc4!xp%7f4O2SA8!#Jc$A8!#Jc%A9!{V&A:!#=htA;fkQA1QA;!#JclA3!#Jc/A4!#G[VA!#kK3!#Jc$!vI%=!#Jc'A=!#Jc=A>!#@$2A?!#@$98{QA1!#Jcnb!#Jc6a!#Jc[A@!v-36d!#Jc+6`!#Jc=AA!#BA4AB!#BAK6`!#BAJz!#BA1AC!#5|3{O4SAD!#5|-}Q;5!#YlF!xg%E!#5|/FQAE!#5|+}O2SAG!#Ya~!#Ya~!#Ya%!#4E$H!#X&~!#X&9!#3n+I!#3nf!#WS0AJfkQAFQAJ!#3n'A<QA>!#U;2AK!}V;}QAF!}V,A@QAA!#Rz4AL!#RzK!{=M|!{=3M!{=4}O4SAN!{=/~Q;4f3!#?#0z!#JX+|!#JX7~O4eSAO!sm,!&cQ+!#4F+!#4@2!&Ov$!{v$P!{5C!&O,,!#4l?!#7c'2YO3SAQQ!&^V'1ZO2SA!#Ip'!zaB!us$U!%{o%1!/A9$AS!sk$!yn/!&3i&2O2SAT!xB/Q1g!vQ&;!uX$U!s4'!sQ$VO2!vb3;3O4eg022fSAW!vd%O2SAXO6!s$sg023GSAY!tL/!&hx%tQ;[O3O4SAZeQAZg024TSA[!sB$!t|'BQ=EO3SA\!s[&;!&{:&!&ig'!&j2'!&jm'!&kX'!&l-'!&l\'!&m#'!&mb'!&nM'!&n{'!&oQ'!&ot'!&pW'!&qB'!&qp'!&rF'!&ri'!&sL'!&t7'!&te'!&u;'!&u^'!&vA'!&w+'!&wZ'!&x0'!&xS'!&y6'!&yy'!&zO'!&z}'!&{H'!&|''!&|n'!&}D'!&}r'!&~B'!'#0+!&nQ't!|a'!&5%&!s$_SA]!s3/^O3SA_O3SA`f0O4Q!y4+BQ=EQA`O4SAaeQAag00V:SA!&7i$<!'<#&!/-^&!/4D%AcO2SAdQ!/au$!sR33LO2SAe!#5$%!#;]&f~O2SAfO1O3SAg!s\6JO2SAhQ1I!}%$!sN%i!sN5!tX&V!tX&jO2SAkQ1[O3SAl!sU<!/1M$SAmO2SAnQ1!v-$o!sU<_!sU&pO2SAqQ1aO3SArQ27O2SAsO2SAtO2SAuO2SAvO2f|QAbQAgQAvf{!s1$iQAufz!s1$lQAtfy!s1$oQAsfx!s1$rQ27fwQ1GO4!s$,!t^,AdQ1IQ<!&;i&D!&;iN!}]$!'<_$@Q!&;lAAwQ9kO!';j%!tK+e!tK&AwQ9v!sD4h!sD-n!sD4k!sD,;2!sD4n!sb-p!&qp'1SAx!sQ4q!sQ1`O1SAy!sL&27O2!s$,SAzeQAzeg025hSA{QAw!yj&V!/LM$g0276SA|O2SA}!'@G%A|Q1FQ9kO4Q3VQ!s=0PQ9v!s=6SQ9n!s=6VQ;2!s=6\QAx!s=6_QAyO4Q2AQA}!~H1SA~O3SB0eSB1QB0QAb!#NO+!#E2,B!/Yf$!xq'24O2SB3O2SB!yU%bQ<>!sH$!y++2<O2SB5O2SB6!sI&!s|$!|v%2SB7Q1g!yD&!sQ$8O2SB9!sQ3AO2SB:!sQ&A!sQ&;O2SB<!|#%B=O2SB>O2QAbQB2QB3Q21Q25Q29Q2:Q2;Q2=Q2>Q2?!#Cw%!#>o2!#>eD!#TYZmQ2!#>X&SB?!&cY:3O6SB@!&bv,!#UYE!s~-A!#G>GE!#Fl&!&<U$d!&Hc&!&=-%!xQ$B!#FZ3Ef0!&+R$!#KM-!&+Z&B!/e1+!&&p$!/^M$;i2K7!/^]$!+l0$Ki2L!s7&!sH%Li2M!s7&!/^p$Mi2N!s7&!/^q$NSBD!x4>!#I35!&EG=!&]R'<gO3SBEO3SBF!&mz4BG!#Dq+!&Qg+!&n,%f!&ms1BH!yJZ!&DeH!&Zz'!&h|-!t6P!&|+_;k!&|++!&F?&Q!&{[$!t][!&{=BT!&kn/!{sK2R!vL$!s]+!#k:iSBI!#P19!&FF&3O2SBJ!&jJ$2O!&jJ%!&yf,3!&jr$BKf2O2SBL!&in&!&yf-3!|W&!&G9$3Q!/j{2!#PxE!#Pr/SBM!&5f,p+01E!&5h/!#AJ+{!&xe0!#K#,K!}W%!}L%!}A%O4QAbQB6QB>QAbQ<>QB5!#6`~!#6`-BAQ!#5p/!#5CJSBN!#5F,wf1O2Q!#556SBOf0!w|&3D!#52$<=O2!'VU,!&Iu%3!vCA!v/B!#4O-BEQ;dO2SBP!#4'-Q!#4'2!#3s$f1Q2FO4!v]Z!#9g94O6!~{^2R!&x]$BR!#4X/SBS!sdA;k!~A$!'-C-X!ur%T!si+U!~YS!sb-V!~XNE!~7-bf2!}n,0!&Q3$!#;_$f!#@S$!}X'!#@a&W!}O:Ef0Q<>!|w$!yT34!|qCSBX!|t$9QB=!s/$7QB8!yk;QBNQ!zw%g!~D2O2!s7$f{!zn^!#5J/!zt,F!#;v3Y!zq3!#;q$h!#;q-!z~x5O6SBZ!#8hGt!#<6~!#<6Dt!#<6'!|6+Q!{K2BV!#:RU!#:L%SB[!#:C3bf3Q1g!/uC$!#:5,BLQ1cf2!{702Q!/{x2!#9c9!#9]%SB\!{I&!#Hk&E!#6%-!&HC%E!#9U'O7!{]C!{Q$<Q27!s/$:QB;!{ZEcp+01FQ1f!{S%Ff|!#7Ca!#:Ll@!zREy!#an&fO2SB]!#4l'^!y%2!#;+H_!#;+'f1Q1cf0Q!06>%!#4S5ESB`!#IE%!x&$FO2SBa!vaJO4!#V2,!#Na-g028DSBb!#V0%E!#V0M!#Ob$!s1+A!#V32SBc!#V62BdQ9gO2SBe!#xc$Be!#Ax'!#Qm,BbQBdQ9iO2SBf!sO&f!{`&!sO7lO2SBg!sO&g!sO>mO2SBh!sO&h!sO'!#Ul+SBieQBieg029NSBjQBd!#Uc$g00m1SBkQ!#RX$lQ37Q!s4$Q9gQ24!#T_$!s=0iQ2<!s=6l!s=9m!s=%2AQBlO1SBm!vb,nO2SBoeSBpQBoQA!$Dz$!#Sf&!#mi%f0O2SBq!uO&qQ!02w$SBri2O1x!yT$O!s[$!sa4!#mD$!sf%s!sf&!-k[$2!s%:z!'eC3BtO1SBu!tA%v!t<%SBw!vv$Q1@p,3HF0f0O1QBreQBre!{d$OQAbQ!sL$!sJ'1!sJ%veQBv!sJ'!zs%SBx!u52g02:]SBy!zu&G!zuRB!s1,C!#^&BBz!w$%3SB{!v@&{Q!06y'!vx5QByQBz!vy-3SB!&~]%B|Q!vF%!s_&!z8%SB}eQB}eg02;hSB~!uJ&F!uJRA!uU/!uJBC0!zA31sQ1{!zX5!u<&QBuO4Q!zU%SC1O2SC2eSC3QC2QAbg02=7SC4!#gB%FQBzQ37g02>ESC5Q2^g02?QSC6Q!'i}%DQ1RO1SC7O3SC8!+9{$C!s'$:Q1bQ!sp3Q!sk$QC6!'is%!s^%;!s^&<O4SC=!#\:$C>!|0$!#^;$!'642!v8$!#9k$CO2SC!-Xu$O2SC@!#Xs%C?QC7O2!09J&DQ1:O1SCAO2SCBO2SCC!#W{M!#B>,!$&C,!#:0P<jQBZO7SCD!#A5Y<mQ;s!#As[B?Q;v!#]oP<p!#;Y&CEO8O8SCF!#ATZ!s+$GSC!#~,7bQBBf3!#85$BJ!&tF$!#^Y&!xB$Hf7O!0>m&=cO2SC!#~E/SCJ!#AiF!s+$GSCKf0QBC!#@K%H!#><$CL!#I7%G!#I7-SCM!sJ$!s?&!#Ta&}f~!#T\$9!#@zM!0A4$!z>%N!0A4+CA!#3U$1dQCB!#D/0SCO!0A%/CA!0A%3CP!0A%/!sh0!sF$Q!{?8!$&L5!#_X,!$C+~!$C+Y!#IVE<0!#CT%C7O2!'JI%!#R>';O3SC!#e}'CS!$Cz~!$CzEc!$;b%C7O2!w{$SCT!#\\7!#\bB!$Cv;!'GX3p+01IO2SCU!#JC3J!sB$!{E,<p+01@!'Ga;!{O6i2P!#gY%!vd%Pi2Q!s7&!vo%Q!#F#%!#7s&<AQBz!'0k$CV!#7a%!#7^&V!v5,O2SCWeg02@]SCXQBzQC8O2SCYeQ2^p-0g02AhSCZ!#9K&9O3SC[g02BESC\!#9o,g02COSC]!sO0^O4Q!s|&^O2!+C-/1SC_eQC:eQAbQC=!#M'%!#:&/M!#9r'`!#9r'a!u:'`!xI/b!#U7J!}=1!#iMD!$FC,!#7@U!#eB/SCc!#e98!#e/&1!wi$!#6gA!#d7/SCd!#6g$CLp+01G!#6l%!''a4!#6MWCNQCOQCPQ!#599!vt1Y!$W&~!$W&@!#3s&!$V<~!$V<$!#3\$9!z9/e!#3VQ!#3P/!#3J/!#30$!x,7<!#i7N!s+$P!s+$!~r:oO2SCf!~r2f!~r1ge!}o';O2SCh!~m&Q!~h,<O3SCiQ!~c0Q!~^,!sE$j!~^,j!~^5keQC=e!#K{%g02ClSCl!#FJ/VQ2j!sw%O2SCmQC9Q3VQCmQC<Q2AQCmO1SCn!#H5$oO4SCpeQCpg02E;SCqp,2fxQ1qg02FMSC!+:|R!s%|9!u,$sO1!s$ySCt!vX$^Q39!s/~!s/~!s/C2_Q2AQ2^O!$7'MSCu!s/'vO3SCwg02GiSCxQA~QBnQCo!#6<$!#PNJC!s1,D!#Zi3CyQ9!%:N%9BQ3>!0E;%3>!0mj&;Q3>!0pV$Cz!#Fy$3@g02I7SC{Q9pQ3>O1SC|Q3VQA|Q9H!#Pe$!s4%:r!s=,9IO1SC}!s7-JO1SC~!s7-KO1SD0!s7-LO1SD1!s7-MO1SD2!s7-NO1SD3!s7-OO1SD!$05$|Q;!sQ/QO1SD5!s7-RO1SD6!s7-SO1SD7!s7-TO1SD8!s7'k!s@-VO1SD9!s7-WO1SD:!s7-XO1SD;!s7&:z!s@-ZO1SD<!s7-[O1SD=!s7'v!s/'GQ9nQ:eO!u;';!vu+!w4+!vm':u!s/'w!s~-cO!vZ/d!s4+Ax!s/'yQ2AQA|!z\/SD>!s,%?O3!s$SSD@Q2Ag02JFSDAO1QCsQ!#^P2g!#\s?!s%~!s%<Bt!#4TADB!sGA!s$ESDCO1!#b'71DQDBO1SDD!#b37!s=8m!s=81!#`m&!t:$1SDE!#[<<!sB79I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=%!#j]+!s$cSDFQ3VQC5QC8!s/';Q2AQC5!#5c$SDGQ2A!#C[%C5O2O1SDH!sH'Q3VQ!0ib$2jQA|Q1@O2SDIQBkO2SDJQA|O2SDKQ37Q!s4$!s/$IQBkQ37!sV%!+>,$O4!}I'O4Q:|!up%!s^Bo!s^4z!s^J1V!s^1r!s^H}!s^4p!t>Kp!s^1h!t>K!s^2f!t>Ko!s^1^!t>K!s^2\!t>Kn!s^1T!t>K!s^2R!t>Kl!s^1J!t>K!s^2H!t>Kk!s^1@!t>K!s^2>!t>Kj!s^15!t>K!s^22!#vp$DK!#HD@SDL!s,%MO9SDNQA`Q2]Q2jg02KRSDOQ2C!$Y5$2SDP!tH$!s9+Q!sU$O4SDQO2Q1AQDPg02LaSDRQ1qQCrQCtQ2_QCwQCxg02MhSDSQ3>!#I8$g00nSSDTQ1@QCyO2QCoO5SDUQ!$ZN&8QDQO3dQ2`g02O:SDVQ16f0O1Q16f1O1Q1!$R4$6f2O1f1!+ll+g02OXSDW!$@K$Q!s/$1O2O3SDX!#UH$!$f#%DWf!$5c$!s/$0O2!sh&6f3O1!sA$3!#hF%DYQDX!sB&4O1!1>z$!sB%g02PBf2!tO%f0n20!#S=&12!s-%0i2R2b!$gx$Ri2S2b!+=e$Si2T1n!s1$TSDZQ!uW4DYpB112R!s+$S!s+$TSD[f0Q1;Q3?Q1I!#K?$D\!'p}%3>O!+,m&DW!sK%!uT$Q1;QD\O2O3dO4i2U1HpB212USD]!1A?$!u4$LQ!+nr'1bg02PfSD^!#wU%I!#wUQD!s1,E!#wUBD_g02R1SD`QDNO1SDa!x:%bQ!0hj&Q!0he$2S;SDbg02TIQA~g02UWO2SDcQDaO2O!0f0%Dd!$\l'!xL%SDe!$\x%K!s5%fO3SDg!#[B,!uf&V`SDh!#Wv%HQD_QDNO4!+pU4IQ!#Oj$H!+pU$Di!+pU'0!$YS%!uG$WjSDj!uG&kO2O1g02Y2SDlQD_!se$g02Z?SDm!sJ&nO3!+q4%!$'4$!y-$AO!+sO,1bQ!wV+J!wVRE!s1,F!wVDoQ!wI0!vp+!vg+L!vg%pO3SDq!vg2Q!vb+IQDo!vb:J!+t9%I!vb&r!vb5oQ!vU%QDlQDo!sv&!vC9Q!+vjtJO2SDs!+vm1I!s@+t!+vpHN!u]&!0PP$SDu!+vp3M!+vpEK!+vp;O!+vpMP!wz%v!#4f&!ww%!ve%SDw!vj&!+vs=SD!wd$!zF1L!zFRG!s1,H!zFDy!zFC!0q<%SDz!zC<KQDy!zC:L!wd&!0xI$SD{!zC5y!zC/y!sv&!zC3!v/0M!v/RH!s1,I!v/D|QDaf1!v/51B!#;%$SD}!y0'!s5%~O3SE0!v;<LQD|!v;:M!v;&!0hf$SE1!v;+1!v;'|!v;/|!sv&!v;1!}PvNO2SE!,%?2M!s@+3!}PIR!uU&!/v>$SE4!}P4Q!}PFO!}P<S!}PN!/va;SE5!}MFE6f0!z>,O!z>RJ!s1,K!z>CE7QDaf3!z>86!z/$E8!uJ&R!s5%9O3SE:!z><O!u'&P!u'RK!s1,L!u'D;!{H:P!xq&!0BZ$SE<!xq+4!{H&E;!{H-E;!sS%!{H3!v%57!ur%=!xy'!#4S%E>!u~<P!u~&Q!u~RL!s1,M!u~D?!u~:Q!u~&!07k$SE@!u~+5!u~'?!u~/!sS&!u~0!~FvRO2SEA!~F2Q!s@+B!~FIV!uS&!/CN$SEC!~F4U!~FF!/Ck&SED!~I5!/Cq$SEE!~LIX!y4%F!~O7!~LGGf0!z/39!sy%H!t0&U!s5%IO3SEJ!z2<S!z2&T!z2RO!s1,P!z2DK!z2:T!w]&!/gM$SEL!w]+8!z2'K!z2/K!sS%!z21!uD/T!uD&U!uDRP!s1,Q!uDDM!uD:U!uD&!/[U$SEN!uD+9!uD'M!uD/M!sS%!uD-!|NvVO2SEO!|N2U!s@+P!|NIZ!uQ&!-dQ$SEQ!|N4Y!|NFW!#;n;[!#;nM!-dt;SER!|HGSf0!yG,V!yG&W!yGRR!s1,S!yGDT!yG:X!vt&!/0t$SEU!vt+<Q!%,x-X!tkRS!s1,T!tkDV!zQ/V!t]%!zQ/!u+4Y!u+&!-|-$SEW!u++=QD\!s@,O3SEXf!$B/$O!sm&!sS0!uY/Y!uYRT!s1,U!uYDYQC|!uY+Y!tp%2AQDAO1O3SEZ!ua1!{C->!uG&!{C'!z2%ef0O1QEXQD]!zZ&CzQD\O3g00lSSE[Q1<QD\!zs$!v[3\!v[&[!v[&\!t:+@!%@^$!s?%O3i2V1b!vZ$VSE]f1Q3?f0O6!sx5[!sx&!u<%SE^!sx+?!s@0O3g02[HSE_!#8}%@Q1TQ3TeSE`O2SEa!wV0\!wVRW!s1,X!wVDbg02[fSEcQD@QE`!}t$1!#3,+!-af&SEdf<QE`O1SEeQ2]Q1<QEdO2O6!w=&EaQEdO3Q!uI+A!%8r%3!1uf,3!1uf%Ef!uc%gO2SEh!uc0]!ucRX!s1,Y!ucDiQ!u^&g!u^/Q!$@x'YO2SE!/I2$O1SEkf=QEgO1SEl!ui'k!ui/hQEk!x9$]0SEm!#8|r^!,P&3]!s=/!#8vCb!z1&a!z1$!#8s3a!#8sE_!#8s;c!#8sMdf!,_dYSEnfBQEm!voj]!,VV&Eo!vr,\!s@/!vrDa!vr&`!vr1E!vr&`!vr:1BfF!%C?$Ep!v|,^!v|3!sM%LO2SEq!vZ&b!w-7N!sV0QO2Q!1On,Er!wL01Bf!,TG$Es!x%'!wUSSEt!vm7Z!vm+u!wj0!waW\!sr+v!wa,[!s@/O!/\s2!su+Ev!1Xw&!w{:`!w{&_!w{1D!tu$<Q3Af0Q3BQEvQ!1W<%EwQ3?Q!1VQ2!si,!t6%!#i}$EwQ2_!s7+!w7%E!xZ&x!xZ,]!xZ6E!xZ&y!w_&a!xZ6!t3+39!sa2QO2SEzQ!%J[0QEo!t4%!sh&!xx2F!xx%{!ys'!xxKSE|!w],Y!xk1}QEm!xbX[!si+~!t',Z!s@/O4SF0!xe2F0!xX>_!xX&^!#<n$F!#^`+C!x[3~!x[$SF2O2SF3!x^;^!x^4F3!x^5!%NS%F4!x^,\!#;~&F5!w~/!%O[%F6!wH&`!s6&7O3O2SF8!xg3F3!xg2D!xg%F9!xg4v!t=%:O3SF;!xm9E!xm$F<!z-'!s5%=!xp1SF>!xs1SF?Q2_QA!xK=EuQE}O4SF@!ws$SFAQFAO3SFB!wl8^!wl&!-kn$SF!#UW+B!wl+Q2_!wm$u!wm&!s'$E!wm;]!wm5E!wm5C!wm&F!wm,!-lx&SFGO3SFH!sS0!w`$I!vK&!-m3$SFJO3SFKO2SFL!ws4E!ws2C!ws&M!ws4~O2SFNO1O3SFO!ws9!,kK$FP!y@'!s5%Q!ws3R!wq%SFSQ2]Q2lQFAO2SFTQE[Q!$Hv%^!wL,!{x5f0!{bLf!}B$3Q!ze4f0!uo%!z6+!yY'!#GZ%FUQA!tP+!x\/!xv/O3SFV!vk,2_!t;$SFWQ!w0'SFX!sF039O3SFYQ!v`'SFZQFRO2SF[O2SF\f2QAbQFXQF[QFW!s2$HQFKQ!#J3$FG!w/$A!uz%F5O!,<c$V!#Cp%FGO2QFFf2O6f;Q3L!v|$^Q39!uP$4i2W2_!$dR$!t$%ZQFRQFYQ2g!w=,2^p-0f0Q27Q<:n0112V!w#'i2X1!$y%$XQ1GQ39f0O6Q<:g02]JSF]QF;f0O2i2Y2H0pB212Y!$j2$!y=%f<f1g02]iSF^f1Q3aQ3aQ2`f0O5O2i2Z2Hr!t'$Z!s+$=SF_!%&#+FVQF\O2eQFDg02_:SF!2#[%QFD!|C&g!#5v&!xW'g!}@'!sP'!2#}$!sE%g02_U!sG+!%v}-!%i`3!$`|C!%=eFS!&##$FaQ!,:@-!$jeH6bQ;mQB!%iuJ!s+$!%o5%!%<_%1!#:S$Fb!,r}%!-0D&1f!}=$!/MF%Fd!sR%3CO2SFeO!%jL/!s+$:!#Pr$\!#;[+fNO3SFf!$\J,<O4O6QFSe!%^9+i2[3A!ty&[i2\3A2!%Qk$\i2]3Hms!s3$]!$+{$i2^4__rc!s4$^!uC$]i2_4Hinv!s4$_f1f0O2n211!~]$1012!~f&!sF$Ui2`3Hf!yc%`!sSEa2H!1im$a!sRC!s+$A!sL'0!sL-12O!sL$212Xi2b4Hsok!s4$bi2c3Hfb!s3$ci2d3Hv!s3%di2e5Hpin!ut%ei2f4Hsc!sk%fi2g3Hs!u{%gi2h1L!tK$h!$1N$!,x,$;O2!%qk+!,jX+!%k~'!%lJ'!%hf'!%hx'!%i2'!%iD'!%iV'!%ih'!%iz'!%j4'!%jF'!%jX'!%jj'!%j|'!%k6'!%kH'!%kZ'!%kl'!%k~'!%l8'!%lJ'!%l\'!%ln'!%m$'!%m:'!%mL'!%m^'!%mp'!%n&'!%n<'!%nN'!%n`'!%nr'!%o+'!%o>'!%oP'!vb+!%ot'!,Zo,39Q;0Q;1Q;2O4SFgQ!,ZW+FhO3SFiO3SFjO3SFkO3SFlO3SFmO3SFnO3SFoO3SFpO3SFqO3SFrO3SFsO3SFtO3SFuO3SFvO3SFwO3SFxO3SFyO3SFzO3SF{O3SF|O3SF}O3SF~O3SG0O3SG1O3SG2O3SG3O3SG4O3SG5O3SG6O3SG7O3SG8O3SG9O3SG:O3SG;O3SG<O3SG=O3SG>O3SG?O3SG@!&>8A!&C~P!%Cw;!%L5E!%=P+GAO7SGB!%E5Zv!s@<uQ;xO7O7SGC!%+'ZM!+gc$G!%+l+!,S|N!s+$!$mp<B012ISGE!$z`<bf4!%EK$1fO2SGFO2SGG!,DS%bQ<!&~d&GH!+xP$<6O2SGIQ!,Rf`!s+$ISGJ!$nI-B7!+x6>v!$nL/;SG!$nC$!%|a&<BeQ!,Q\2G?!zI5!$}X6!&E^N!,N\^!%Dn/!y<U!s@:LQ<O!zA%L!ti[!%O$8;O6SGMQ!,Md/<!%&@yi2i4__p!,Le$iSGN!wzB!%MH$gf2f!%E0&f7!%Uc$!2WB'!,$=$<V!,$/%GOQ1bf<Q<XO2Q!,KNr!s+$iSGP!{62!,KPBu!{=2>!{:1\eQ!,Jo2G>!&9->bQ<aQ!,IrUf!%kX,bO3!%k>&BYO3SGQ!|,N!#7<@nQ;yQ;l!#7<'!&H:Dl!#7Y\!#8B$!,/v,!,EI~!,EI-!#B=$<!z3$TQ<v!z[+4!z[&SGUQ!,CyoB7!y}0p!,ClAGV!y}/SGW!,Cl$GWO2Q=9Q=AO=Q=IeQ!,9j2G=!z:>=MQ=LQ!,9+Uf!%rl6bO3SGX!zH+SGYQBQO3SGZ!zKN!yvE!&OTD!yW-!,6J~!,6J/GTQ=UQGUQ!,5_oB7!,5_OG[!y;1\!,5_$G\O2Q=[Q=]O=Q=_eQ!,2Z2G<Q!,1}1G;!#D@n!#CLD!#BiD!#BJ,!,1:mB!#BJ$]!u^<GGQGHQGIQ!,0|`!s+$ISG^Q!#A:1=eeQ!,0W2G:!#A:t!%CJD!#A:<!#7<$_!whD!#@ZZG!#Gu&`!xQ4!%C\sB!#@:$a!vzB!#@:&1f4O2SGbO2SGc!#8c'3!#HG%dO2SGeQ!#@5&=jO2SGfQ!,0[r!s+$iSGg!#@8@!#993!#@83SGh!z;1neQ!,092G9!#9#>qQ=pQ!,/]E!#?gO!#?:f!#8B-w!#8B~!#8B0<vQGUQ!,+tg!#=x2i!,+t$GiO2Q>1Q>4O=Q>5eQ!+~%2G8!ww>>8Q>7Q!+}ME!#=;~!#=;B!+|~~!+|~/!#=;'!+|rg!#<\2j!+|r$GjO2Q>>Q>?O=Q>@eQ!+zX2G7Q!+y{1G6!#<\~!#<\a!+y8mB!#<\$k!u^<!#<\'!+xz`!s+$ISGl!#<\2>FeQ!+xU2G5!#<\~!#<\:!#<=f!#;v,!+xX{B!#;v$m!v<BGcQ!#;O$GfQ!+xMr!s+$iSGnQ!#:]1>IeQ!+x$2G4!#5d>LQ>KQ!+wLE!#:]~!#:]B!+uF~!+uF/!#:]'!+tcg!#:]2o!+tc$GoO2Q>[Q>^O=Q>_eQ!+mp2G3!ww?bQ>aQ!+m<E!#:]~!#:]Ce!#:]~!#:]7f!#:]up!+la$GpO2Q>hQ>iO=Q>jeQ!+jG2G2Q!+ij1G1!#:]~!#:]bm!#:]rq!u^<!#:]+o!#:]fr!#:]3peQ!+hD2G0!#:]~!#:]~!#:]-m!#:]~SGs!v<B!#:]/r!#:]xt!#:]3seQ!+go2F~!#5d>vQ>uQ!+g;E!#:]~!#:]C|!#:]~!#:]6!+dRg!#:]2u!+dR$GuO2Q?6Q?9O=Q?:eQ!+]_2F}!ww>?=Q?<Q!+]'E!#:]~!#:]B!+\\~!+\\/!#:]'!+\Pg!#:]2v!+\P$GvO2Q?CQ?DO=Q?EeQ!+Z62F|Q!+YY1F{!#:]~!#:]a!+XnmB!#:]$w!u^<!#:]'!+XX`!s+$ISGx!#:]2?KeQ!+X32Fz!#:]~!#:]~!#:],!+X6{B!#:]$y!v<B!#:]-!+X'r!s+$iSGz!#:]2?NeQ!+W^2Fy!#5d>QQ?PQ!+W&E!#:]~!#:]B!+T|~!+T|/!#:]+[!#:]u{!+TA$G{O2Q?`Q?cO=Q?deQ!+MN2Fx!ww?gQ?fQ!+LrE!#:]~!#:]Cj!#:]~!#:]7k!#:]u|!+L?$G|O2Q?mQ?nO=Q?oeQ!+I}2FwQ!+IH1Fv!#:]~!#:]br!#:]r}!u^<!#:]+t!#:]f~!#:]3ueQ!+Gz2Fu!#:]~!#:]~!#:]-r!#:]~SH0!v<B!#:]/w!#:]wH1!#:]3xeQ!+GM2Ft!#5d>{Q?zQ!+FqE!#:]~!#:]B!+Dk~!+Dk/!#:]'!+D0g!#:]1H2!+D0$H2O2Q@;Q@>O=Q@?eQ!+==2Fs!ww>@BQ@AQ!+<aE!#:]~!#:]B!+<:~!+<:/!#:]'!+<-g!#:]1H3!+<-$H3O2Q@HQ@IO=Q@JeQ!+9l2FrQ!+971Fq!#:]~!#:]a!+8LmB012ISH4!u^<!#:]'!+86`!s+$ISH5!#:]2@PeQ!+7i2Fp!#:]~!#:]~!#:],!+7l{B!#:]$6!v<B!#:]-!+7ar!s+$iSH7!#:]2@SeQ!+7<2Fo!#5d>VQ@UQ!+6`E!#:]~!#:]C\!#:]~!#:]7`!#:]u8!+3w$H8O2Q@eQ@hO=Q@ieQ!+,+2Fn!ww?lQ@kQ!++PE!#:]~!#:]Co!#:]~!#:]7p!#:]u9!+'u$H9O2Q@rQ@sO=Q@teQ!+%[2FmQ!+$~1Fl!#:]~!#:]bw!#:]r:!u^<!#:]+y!#:]f;!#:]3zeQ!+#X2Fk!#:]~!#:]~!#:]-w!#:]~SH<!v<B!#:]/|!#:]x=!#:]3}eQ!+#'2Fj!#5d=A1QA0Q!'~ZE!#5d~!#5dB!'|T~!'|T/!#5d'!'{qg!#5d2>!'{q$H>O2QA?QABO=QACeQ!'t~2Fi!ww?FQAEQ!'tUE!#?V~!#?VB!'t-~!'t-/!#?V'!'szg!#?V2?!'sz$H?O2QAKQALO=QAMeQ!'q`2FhQ!'q'-!$y}+!wi%Q1!'62V!$f}E<G!%-;OARQ;yQAQ!%-;I!w%$!$eV$T!&a\%ZQAS!%,b0Q!'p}2cQAVQAU!'pg4FgO4eQ!'pWvQ!'pR9G@O3O4SH@eQH@Q!'pM$!'p='FgQA_O3SHA!'k/5HAO4SHBeQHBQ!'`t$!'2l$!''G&QC:Q!'%q$C@Q!'$sB!zl,!'$pO!}IE!'$s[B?!'$s0CEO8SHC!}hV!}\'!u_2GTQ1bQ<tf4!%k[$CHf6O2Q!'#8&SHD!}^F!}R&!&oF%!&~c7:f}!$Y9$!'~C-!&o<b!#3p8!&}RO!#@{~!#@{7!&|\{B!#@{$E!v<B!#@{-!&|Ur!s+$iSHF!&|^7JO2SHGQ!&|aDp+!0-\&!$xu;!&pZDCWeQCYeQ!&zX6CaQ!&y}?!ye;!&yzD!#B,O!}~X!#Ka&!#KC2!}~%wQ1gf4!'M7%!}rH!#KH%!}r$p!&z7?!}y{!w41Y!#P;~!#P;@!&z:m!}I$SHH!u^<!#P;'!&z3`!}-%SH!'-`/HG!&z?=!|f5;!x=A!s+$!|f-geQCheQ!&x`0Q!&wt$Q!&wo+!&Oi%3!&t:~!&t:R!s/w!&u3S!s$'SHJQ!&u$3!&t;3!&sy+Q!&st%FO1SHKQ!&o='1!%oL%!&st-!&sl'!&sd'!&s\'!&sT'!&sL'!&sD'!&s<4!&s4'!&s+'!&r|'!&rt4!&rl'!&rd'!&r\4!&rT'!&rL4:!sn'!&rD=!/z>%yO2Q!&q[$!s$USHL!%y=&QCsQDFQDGQ!&c^,DMO9SHMQHAQ2]Q!&XE3!s@$O4SHN!&XE&Q!&X@1!xE%!&Wr/HN!&Wr$Q!&Sy<QD^QD_QD`QHMO1SHOf0O3SHPQ1!&Rh1QDbQDcQHOO!&RT'HQQ!&R10SHRQ!&0/-HQD_QHMO4SHS!%YT%!&Qp7QDj!tM&T!%|h&!&Qf%QDm!s@&U!&#K%SHV!&QdBDoQ!u>%!u;&HQQ!&P@B!ts%W!ts'!&P%7!tk%SHX!&P+-HUO3SH!%~1&!tf/Q!&L%0Dy!tc5!&J`AHM!&+6'!&JF8!vM-!&JF%!vE+!&JF1D|QHO!&I<,HQQ!&HqB!v1%Z!&$v&!&HZ7!v1'[!&H]-!v1%\!tU-Q!&D]&E7QHO!&CS,HQQ!&C0?E;!u{/!&Ad8!u{,!&Ad&!u{2!t:-!&AD>E?!ui&]!t='!&?{7!ui'^!&?~-!ui%!%q2&O2Q!&;x&HQQ!&;U?EK!tC&`!tC'!&:47!uZ-!&:4%!uZ0!s{0TQEM!vT0!&8h7!u='a!&8k-!u=%!1Fr'!&4k2ET!s~0!&3G4EV!tx/!&2=%!tx-!s`'!&1N1!#9Q$cp!&2'-Hd!&2'DEYQHK!t=$!&0d?!t$%!&0d6HdQDZQ!&cc'GQHc!&c[&FO!&c[1G!&c['Hc!&c[%pB212USHe!%j2&!'17$F!'17,!4}&$SHfQHcO3SHg!%fZ%HcQ!&0v$G!&0v,!&0\0Gp!&0\,!&-4%!&0F'EbQEcQHLQE`O2SHhO!&+Z5XO2SHi!%mV&HjQ!&/>'Hj!&/>0Hj!t0,!&-k&!&,a$HLQEgO2SHk!t0-Ej!%uS$1SHlQ!&,P'Hl!&,P0HlO3Q!&,K$!&%\,EtQ!%||'E|Q!%wC'!%qy'FBQFSQ!%m5'39Q!%kc<!vA$!%kc'HmQ!%kC'39!%kc$Hn!%kc+Ho!sF0!#:a$p!%kc+Hq!%kc$HrO2SHs!%kc$HoQHrQHn!%jU%39Q!%jU,<:Q27!%jU0!zr$XQ1GQ2_f0O6SHtQ<:QF]QF8f0O!%d8$!%jH&AbQ!tC$QHp!y-&!x12!%yx'HuO1!%l|/:!%l|'!+W3%!sb%IQHuQFN!/]`&!%%c%Q1IO2SHv!#bK+!s%%!+dmi!'Th%QQ6aO3!+apVHw!#Kj,!}'$!+dm&FdO!+ah8Hx!%hl$]!#K15O!'q0-<O8QFMf1O6!t;$WQ!%n$-HmQHs!%n$$Q!%m{-!%u|$cQ3DQE~!%m{+!s7%u!%m{-39!%m{,`5!%m{~!%m{&!#fX$Fa!#fXOBRQ;yQ6b!%mmWcQ3CQFb!#fa$Fe!w\$!#P@4Q!%m0B!s>$!#oX$!+fk$!%ls%!s+$!%lk%!s+$_!%kbG`!sLH!%lVi!s+$!%lG%!s+$d!s+$e!s+$!un%g!sp$hf0O1i2j1si2k1ln200112j01021112k!s'$!sV$ji2l3Ew!#W|$li2m2E!wD%m!+`i$@Q92O1!0h$$neIQ93Q94!#r1-!|C-!%Ng&BP!s/&GY!z5'!#KC$y!#\;M!#g:9!/_EI!%th'7SHz!#hMY!/x$F!%gX,O7SH{!t9Z!+,d<BS!+B?%SH|!t',q!}gU!'kM$!}2+!%xNF!+ED,SH}!#[ee!#ej5!'[\+0O2O2SH~Q1bQ<tQGFO2SI0QGHQ1!'U0-!1I\%I1!%yL$I1!0,j$SI2!#\31!#\9I!%RK&fzQ1tf{!%y^,qfr!%R:&!'\<-<!{dB!+K2-BE!/iH<GX!/iH6I3!|2eBA!+--D!0#y,O7SI4!zwC!{Av!zmAK!+5t0!{k&I5!#gg+!zP|!56t%f3!yo%6QI0!%oD'!&$l$5!0C}'!%oR%I7Q!z?c!%fu0{fz!z?<f0O5Q<@Q95O1!#}e&>Q1qf}Q9?f~!&OAMfy!s-&z!&O;BI8O3SI9!%~3~!%~3~!%~3~!%~3n9EQ2_!0Z5-I:!%~&,I;O3SI<O3SI=O3SI>O3SI?O3SI@O3SIAO3SIBO3SICO3SIDO3SIEO3SIFO3SIGO3SIHO3SIIO3SIJO3SIKO3SILO3SIMO3SINO3SIOO3SIPO3SIQO3SIRO3SISO3SITO3SIUO3SIVO3SIWO3SIXO3SIYO3SIZO3SI[O3SI\O3SI]O3SI^O3SI_O3SI`O3SIa!#Eg%GEQ!%wm01cQ1df|O2SIbQ1tf|!#q86s!%wt1Ic!#7;/!,9<-I8!'fz$Id!s4'!0K3%e!|7+I8Q9tO4!$/G&I9Q9{QI`!tp'NQ!%qO0I!+U7&{O2SIe!}b2!ts,|fr!tw2>!tt@!0>$%I8!0>$$If!tt5{!tt0:3QI_!$66$f}!$632!,+3$!s%&!ta'yO2f!t&$g!/l7$Ih!#Kj+2SIiQIh!~F%1!15d&y!sV%!4#~%IkO2fi!#;;;1@Q!#:R,!$#ZD!%qV[<m!%a@$I!%r?]!%{W<!&&r%Im!t'+<r!$$8jSIn!vW91bQBBQGbO2SIo!#AB%GdO2SIp!%`{%bQ<Vf8!#9Y$q!#A?+<_Q=cf3O2SIr!#A>%r!0V|%Is!#9}Q!$$_/SIt!#:-8|!{L/!{J,O:SIu!{H/SIvfhQIiQIv!#Q7'!/{E%!sj0O3SIw!|%0!,-N8IkQIi!/{7<f|f{O3SIx!sq/O8!,-\<f~!#X,%!&d9'@!#;vNz!s-&{!#;v2SIy!#;y3!+#|%I{!/|,IIz!01X'!yO$J!$9T'!~i%:3!~i16QI^!~iEM!~+%!0Hy%I}!~\0~QI}!~\1!#G#,zO2SJ0!s^%J1!~dC!#OD,!$3@E!$+YC!~EE!$$m,!}bnJ2!}b<!$,7&!1%;$J3Q!}]-1gQBKf5O2!}d&J4Q!}@bJ5!#Ka'{!#;[;!}@0J6!}@0J7fhQI~QJ7!}@5!#]G7SJ8!}HFJ1QI~!}H?!t&,O3SJ9!}PWI!'}S%J:!|IN5!|I?6!|I18QI]fS!#<z/!0,G&I8!0,G0!sg&8!sg1:QI\!#>k&]QG^Q!#?u@:9O2Q!#=t5::!s}1<QI!0t4%QGaQ!%q%0IbQ!#?`2!#7<9!%p~&J;!tb@;!tb:<!tb1?QIZ!#3m@Ig!/^r$J!-{r/J=QJ<!#3c-I!4?<%J>!#?8~!#?85!#3RD!#>6,=v!#3Rl?!uU:oQIpQ!#=g1>Df3O2SJ@!#=g$J@!#=g%J!%F,_SJBQ!#=81JCfhQJ=QJC!~v,}Q>0Q!#=#GJ>QJ=!/k12!#<nUI{!/k'IIz!/sM3!zm1?!zm1AQIY!zmB!0%{%JD!zm0EQJD!zm/J0!sM&F!#;A~!#;Ab!zmoG!uU9!#;0$J4Q!zIcHQ!#:A2IfhQJEQJI!zI2!#:$HFQJE!zI3!#9gUJ:!zIN@!zI?A!zI1BQIXfN!#6s0@!#9\+>!#9\4B!sg1DQIW!#8]&kQGl!#9\BC!#7x9D!s}1FQI!0@v%QGmQGnQ!#8wAE!s}:F!s}1IQIU!#8wDlO2SJJ!}00KQJJ!#8w2!sM$L!#8w~!#8wb>Q!}0mM!#8wNn!#8w$N!#8w%N!#8w&O!}TaP!#8w3QfhQJKQJQ!}T+!/Y=$!#8wHLQJK!/Y:2!#8wYl!}TKH!}T?I!zm1KQIT!#8wD!zF$R!zm0SQJR!#8w2!sM$T!#8w~!#8wb!zmoU!#8wB!zIbV!#8w3WfhQJSQJW!zI2!#8wHTQJS!zI3!#8wY!zILJ!zI?K!zI1LQISfI!#6s0J!#8w+H!#8w4L!sg1NQIR!#7x&qQGr!#8wBM!#7x9N!s}1PQI!0,7%QGsQGt!#8wBO!s}:P!s}1SQIP!#8wDnO2SJX!}00YQJX!#8w2!sM$Z!#8w~!#8wc{!}0m[!#8wM?I!#8w$\!#8w%\!#8w&]!}Ta^!#8w3_fhQJYQJ_!}T+!/GF$!#8wHZQJY!/GC2!#8wYn!}TKR!}T?S!zm1UQIO!#8wD!zF$`!zm0aQJ`!#8w2!sM$b!#8w~!#8wc!zmnc!#8wB!zIbd!#8w3efhQJaQJe!zI2!#8wHbQJa!zI3!#8wY!zILT!zI?U!zI1VQINfD!#6s0T!#8w+R!#8w4V!sg1XQIM!#7x&wQGx!#8wBW!#7x9X!s}1ZQI!/s@%QGyQGz!#8wBY!s}:Z!s}1]QIK!#8wDoO2SJ!/5m/JgQJf!#8w2!sM$h!#8w~!#8wb?V!}0mi!#8wNs!#8w$j!#8w%j!#8w&!%h9_SJl!#8w3mfhQJgQJm!}T,]Q?_!#8wI!sb$!/5L1!#8wYo!}TK\!}T?]!zm1_QIJ!#8wD!zF$n!zm0oQJn!#8w2!sM$p!#8w~!#8wb!zmoq!#8wB!zIbr!#8w3sfhQJoQJs!zI2!#8wHpQJo!zI3!#8wY!zIL^!zI?_!zI1`QIIf?!#6s0^!#8w+\!#8w4`!sg1bQIH!#7x&}QG~!#8wBa!#7x9b!s}1dQI!/aI%QH0QH1!#8wBc!s}:d!s}1gQIF!#8wDpO2SJt!}00uQJt!#8w2!sM$v!#8w~!#8wb@1!}0mw!#8wM@N!#8w$x!#8w%x!#8w&y!}Taz!#8w3{fhQJuQJ{!}T+!-{X$!#8wHvQJu!-{U2!#8wYp!}TKf!}T?g!zm1iQIE!#8wD!zF$|!zm0}QJ|!#8w2!sM$~!#8w~!#8wb!zmnK0!#8wB!zIaK1!#8w2K2fhQJ}QK2!zI2!#8wH~QJ}!zI3!#8wY!zILh!zI?i!zI1jQIDf:!#6s0h!#8w+f!#8w4j!sg1lQIC!#7x&4QH5!#8wBk!#7x9l!s}1nQI!3eS&H6QH7!#8wBm!s}:n!s}1qQIA!#8wDVO2SK3!}0/K4QK3!#8w2!sM$5!#8w~!#8wc[!}0m6!#8wNxf3O2SK7!#8w$K7!#8w%K8!}Ta9!#8w2K:fhQK4QK:!}T,bQ@d!#8wHK5QK4!-i^2!#8wYV!}TKp!}T?q!zm1sQI@!#8wD!zF$;!zm0<QK;!#8w2!sM$=!#8w~!#8wc!zmn>!#8wA!zIc?!#8w3@fhQK<QK@!zI2!#8wGK=QK<!zI3!#8wY!zILr!zI?s!zI1tQI?f5!#6s0r!#8w+p!#8w4!$R~0:vQI>!#7x&:QH;!#8wBu!#7x9v!s}1xQI!/=[%QH<QH=!#8wBw!s}:x!s}1{QI<!}0D6`O2SKA!}00BQKA!}02!sM%C!}0~!}0dA5!}0k!},B!#8t-!,Cj$!v<%!$:\$KE!#9#%E!#9#&!&2M_!}Y4GfhQKBQK!/GO+!-X,$!}YICQKB!-X&2!}YY6`!}YKz!}Y?!$Zz1}QI;!#@kC!w5%H!zr0IQKH!#@k1!sM%J!#@k~!#@kb!zr~!zr$!#@h'!zCb!#@A2KfhQKIQKK!zC2!#@AHJQKI!zC3!#@AX!zCM|!zC?}!zC0!$h?+f0!#6z3z!#8~+!sy%!#7&0I:O4eQ!-[V$I9O2!%iJD!s$Q!%i5$!t:%!$jN%tQIaO3O4SKLeQKLQ!-[D,f~QIzO!$n\&I:QA^O3SKM!%j#+!sH$QKMO4SKNeQKNQ!-V$1AQAcO2SKO!-Ur7A!+$;$KP!wY&!}H'f{O2O1O3SKQ!sY6JO2SKRQ1If|!sK%S!sK5AjO2SKT!-U^$KU!sG6mO2SKV!-UP$KW!sG6pO2SKX!-UB$KY!,o,$KZO2SK[O2SK\O2SK]O2!-Ty$KQQK]!-Ty$KSQK\fw!s1$UQK[fv!s1$WQKZfu!s1$YQ27ft!-UB;KOQ!+DX-A!$_EN{!s-&|!$t=BK^!-U?5!wO%<AQK^!-U?5!w:$!sD'!-U?3KT!sD,!-U?4KV!sD,!-U24KX!sD-!-U&9K_eQK_eQA{QK^!wi&~O3SK`eQK`QAbQ!-RO$!-R2'IbQ1gf|!-8j$KaO2SK!-#_$!$nH&}O2SKcQ1gf}!sK&dO2SKe!xY&fO2SKg!-Qt-!-Li<QBIQ!-Ck3B!$Vi/!{C,x!,YZN!-Ck'KgQ!-:%$KbQKfQA!uW$Ka!-:%I!tZ-!,vg$BfxO!-1TYQB[Q!-3w3BO2SKh!uh0!t5&!$_E&7!u_G!wD$!s/$cQKd!-3zIC!-3z'Cfy!uL]_Q!-1>0C!szLO!-1;:QBbQ9C!-0%$Ki!#C`%i!-0%99C!-0%$K!#y|%Kj!-/X99C!-0%$Kk!sO&k!sO>mO2SKl!sO&l!-0%5KmeQKmeQBjQ9CQBnO2SKneQKnQ!-'c3QByQAw!-&T&Ko!s|&o!-&TBAw!#<R&!s_%p!s_&p!-&T7KqeQKqeQB~Q=EQC1O2SKreQKrQA!-#i,CQAwQC9O4SKsQ1!s?4<O4SKt!--i$!,l\1Afp!-^$%Ku!,by0Ku!,by+!y><CGQ!,yl0E!'Ud$Kv!|z&D!|z3E!s<&!~_'zf{!,jBkQHEQ!%uH9GO2SKwQBa!}L4Gp!-=@$!t_'|f}!%uB]1!v}-!-ev%}O2SKx!v{2x!,fv-eQCX!wo$8O2!,fp'[!,fb+!x4%!,r4%!s1%!,fT1eQKseQAbQ!xU$Q!,r17!xS$y!tV2y!xSGcQ!,oX&Kv!x,$p!-Te2!x<yHQ!%p\0Kw!wz'!tJ7}!%pY]!w}6oO2SKz!vM2z!w}8;!w}-i!w}3j!w},j!w}6t!%qn+l!s^0oO4SK{eQK{!%r%4Cv!%nn2EQBc!%nn7DQ3@QHMQKM!%jc:!#F0$|O!%jc9!t:%!,Cx,Q!,Cs$Bc!,Cs%!%j|,K|!%j|GC0!%fw3!#A2$!,2p'Hf1O2SK}!+Fx0Q!%`c-E!sm$M!+lF6F!ur&EQ3!+US-!%gM&C0!%_z,C0!sP%!%gM3pB!%ji8Bz!u3CI!+Si4!u00F!sj$!u08G!+GE%F!u09Bz!u0-B!uZ$F!u0;Q!+tztG!+b|3F!s=/O!3C^$!+_0<K!uT&J!uT1!+b|&J!%`h&1!+b|<H!+b|;L!+b|MM!yu%~O!+~;W!%o&'!%rr$!%r@$!%r,'!uf-I!uf&!,E9%L0Q!%q`+Q!%qO-1!yd6}QDp!y[5!%qG61QHXQ!%q#/!xjvK!xj4J!s=/!xjDO!v&&N!xj9N!xjFL!xj<P!xjN!6^4]!%qh$!%te$3!wy5E8QD~!wy6!%s754QH[Q!%ro0!ss3=Q!,Ck2Q!#3K-M!#Rp%N!+pJQI!s1,J!#RvBL1!%vo/!,Fu+!%r[&L1!#4>,L!y>$M!%q>1!zHuO!zH4N!s=/!zHDS!zH&!6$'$SL2!zK4R!zKFP!zK<!6$KHEI!zB\!y=0HQE9!z26!%wX58QH^Q!%w8-!ye/Q!ye&R!yeRM!s1,N!yeD3!%v'/!,C2+!%w'&L3!ye/3!tf%!%v'-!ycuSO2SL4!yf2R!s@+5!yiIW!yi&!5H4$SL6!yi4V!yiF!5HQ&SL7!yl5!5HW$SL8!#5<HYf1O2SL9!y{\!%|m+!%{s+<QHaQ!%{S+!sF&!%t-+=!%yO%!,<z&SL:!%zQ2!sS/!#`g-V!z6RQ!s1,R!z6D;!%{[&DlQL;p!,-2&!,,V$!uD1!x%-!%{m&!x%'!vg%!%{m$L:QHeQ!%zZ-1!,,C&!%}+,!,,%%!%}X&!v$$V!%{%3!%~s+!%{%&!5=L'!%{%2YQ!%zv8UO2!yR+<!%zs+L<!%zs0L<!%zs4!wE%Z!wERU!s1,V!wEBQ!%{o/!u%+V!#7U&1SL=!%{y+L=!%{y0L=!%{y'!~USF0!}l7!+j+,!}R'^!}R=!+r$,3MQ!+qi$!}3?!+pg2!}#I!,%#RF@!uP8!|j,!,$&&!4]l:EpQF!#r<&<QEqQFJ!uP1!,#71EsQ!+nD2!uPA!#6i6W!%}P&L>!+~zcY!sr+?!#7]+X!s@/!#7Z'!su4L?!+~zA]!#7t%!#B}$!vs+!+~z2L?!+~z&L@!+p^:\!wG-!%{g$L@!+tS1!+~p-Z!#?;2!+~f'^!+~f;L@!+t0-!+~\5uO!+~\:!+~S'_!#G:J!w3,V!xA1A!+~PZX!si+B!t',W!s@/O4SLC!x;2LC!x-3!,<x,!+~62LB!wo+D!wo;[!wo5D!wo2!+~%-Y!wo3!+}t']!wo+SLE!wr4D!wr/!+}g4L?!#5g$F!wu8!+}['^!wuCQ39Q!+}R=L>QL!5QC&SLGQLG!vh0!&62+!+}2,39!vi$>!vi+H!vi;Z!vi5H!vi3F!,>7$!s4&!+|^&!4yH+SLI!vZ4H!vZ0!+|N3LBO2SLJO1O3SLK!v]7!+|E&!4z-5SLL!v^%SLM!+|B%LG!#jL$!v36!&9?11bQHnQ!u$'SLN!s8$pQ!tT'SLOQLLO2SLPO2!&5Z$LNQLPQHnQ!&4z'LE!&4z6!s`$!&4z2Hi!|@&QO!&4p/!yM%!&4p6LQQLJQ!&4\'HwQ!&2K&Z!#dx5O!&2KHLM!&-G~!&-G~!&-GUi2n3N!&,o%ni2o2N!$2o$of0O1n10212V12=!&-R&X1112!&q[$!&u5$=i2p3Ew!#xF$pi2q2E7!sg$q!$0$$@Q8r!&-X-8sQ8t!$6%;!&-:O!&,ID!%|=D!&'uh6!&'uH6!&'u2L!+1|^!$7;<H~Q!&'Y71VO2SLS!#w>$LS!&'Y%L!&k$8!$7]<!$7W%!%^v'uQ1tfv!|~,flfm!&'YP!&&mO!&%|f!&$o,!wJz!&$^$I7Q!v}c!#w~/fvfu!v}<!&$?&8u!&$?1xQ9?fy!$3$Nt!s-&u!#Q9CUO3SLV!&$?~!&$?~!&$?~!&$?A!&#j+!3]A%LW!&#j,LXO3SLYO3SLZO3SL[O3SL\O3SL]O3SL^O3SL_O3SL`O3SLaO3SLbO3SLcO3SLdO3SLeO3SLfO3SLgO3SLhO3SLiO3SLjO3SLkO3SLlO3SLmO3SLnO3SLoO3SLpO3SLqO3SLrO3SLsO3SLtO3SLuO3SLvO3SLwO3SLxO3SLy!#<f%!&#Q9wO2SLzQ1tfw!#zv6n!&#Q1L{!#33/!$AL-LU!3K['LU!&#N3x!s;$!$SN,LVQ9{QLx!tm'!&#N2Lz!tp&vO2SL|!|q2!tp,wfm!tt2>!tq@x!tq,zO2SL}!tt5{!tt0:3QLw!$KR%x!}K,1!&#N<tO2fuO2SL~!%s8$M!0;p/M1QM0!$Ki-8!5Ke%M2O2fd!v-&InQ!%yw:w!uu/!us,O:SM!#As/SM4fcQM1QM4O!%o]2!sj/O3SM5!vR0!$H~8M2QM1!%oU=wfvO3SM!$Q^/!$I7?y!#E&%<AQ9?fz!#5SNu!s-&v!#5SBM7!$/'$M8!%pNIM7!%yq;!y4$!%yq-LVQ:6QLv!y4EM!y#$M!2r`%M:!y#0;QM:!y#0v!sM&<!y#-J2Q!%u^,v!}h<!y#1!3GD/SM>fcQM;QM>!y#5!#HZ7SM?!y/G<QM;!y/?!t&,O3SM@!y7WM7!$/<$MA!x6N5!x6?6!x618QLu!%c$-LU!%u^'LU!%u^1!sg%8!sg1:QL!#G[%!%u^%!#6&@:9O2Q!#4+5!%u^-LVQ:<QLs!s}'!%u^2LzQ!#5p2!~{:!%u^&MB!tb@;!tb:<!tb1?QLr!{ZAL~!%mH$MC!{P0DQMC!#5Q2!sM$E!{P/?QJBQ!#4z2FfcQMDQMFO!%j>0!#4iHEQMD!%j>2!#4XUM8!%j>IM7!%qa;!vp%?!vp1AQLq!vpAM!2YD%MG!vp0HQMG!#3B2!sM$I!vp/GQJHQ!~k3JfcQMHQMJ!vp3!~RHIQMH!vp4!~9UMA!vpN@!vp?A!vp1BQLp!%\7-LU!%n0'LU!%n01!sg%B!sg1DQLo!}/'kQGl!~-CC!|J:D!s}1FQLn!s}'mQGnQ!}IBE!s}:F!s}1IQLm!}IElO2SM!2Wn/MLQMK!}I3!sM$M!yW/MQJP!}I4NfcQMLQMNO!%bh0!}IIMQML!%bh2!}IZl!yWKH!yW?I!vp1KQLl!}IE!vI$O!vp0PQMO!}I3!sM$Q!vp/UQJV!}I4RfcQMPQMR!vp3!}IHQQMP!vp4!}IY!vpLJ!vp?K!vp1LQLk!%Ta-LU!%fZ'LU!%fZ1!sg%L!sg1NQLj!|J'qQGr!}ICM!|J:N!s}1PQL!$m0%!%fZ%!}IBO!s}:P!s}1SQLh!}IEnO2SMS!yW0TQMS!}I3!sM$U!yW/[QJ^!}I4VfcQMTQMVO!%[:0!}IIUQMT!%[:2!}IZn!yWKR!yW?S!vp1UQLg!}IE!vI$W!vp0XQMW!}I3!sM$Y!vp/cQJd!}I4ZfcQMXQMZ!vp3!}IHYQMX!vp4!}IY!vpLT!vp?U!vp1VQLf!%M3-LU!%_+'LU!%_+1!sg%V!sg1XQLe!|J'wQGx!}ICW!|J:X!s}1ZQL!w]'!%_+$!}IBY!s}:Z!s}1]QLc!}IEoO2SM[!yW0\QM[!}I3!sM$]!yW/iQJl!}I4^fcQM\QM^O!%Sd0!}II]QM\!%Sd2!}IZo!yWK\!yW?]!vp1_QLb!}IE!vI$_!vp0`QM_!}I3!sM$a!vp/qQJr!}I4bfcQM`QMb!vp3!}IHaQM`!vp4!}IY!vpL^!vp?_!vp1`QLa!%E]-LU!%WV'LU!%WV1!sg%`!sg1bQL!&_d'}QG~!}ICa!|J:b!s}1dQL_!s}&!%WV$!}IBc!s}:d!s}1gQL^!}IEpO2SMc!yW0dQMc!}I3!sM$e!yW/wQJz!}I4ffcQMdQMfO!%L60!}IIeQMd!%L62!}IZp!yWKf!yW?g!vp1iQL]!}IE!vI$g!vp0hQMg!}I3!sM$i!vp-K0QK1!}I4jfcQMhQMj!vp3!}IHiQMh!vp4!}IY!vpLh!vp?i!vp1jQL\!%>/-LU!%P$'LU!%P$1!sg%j!sg1lQL!&QC&!%P$$!}IBk!|J:l!s}1nQL!472%!%P$%!}IBm!s}:n!s}1qQLY!}IEVO2SM!1;%/MlQMk!}I3!sM$m!yW/6QK9!}I4nfcQMlQMnO!%D`0!}IImQM!16c3!}IZV!yWKp!yW?q!vp1sQLX!}IE!vI$o!vp0pQMo!}I3!sM$q!vp/>QK?!}I4rfcQMpQMr!vp3!}IHqQMp!vp4!}IY!vpLr!vp?s!vp0!#w/+!%6Z1LU!%HZ'LU!wk'!{U1LWO!%6Z'LV!%6Zj!%5^%!t0$!#y4%tQLyO3O4SMseQMs!%6P/yQM7!%6P'LWQA]O3SMt!%6P,yQM7QMtO4SMueQMuQ!%6P,f{!%6M$Mv!%6M3f{!$Ss$Mw!wI&!ye'f!%1~%SMx!sV3JO2SMyQ1Ifw!sH%z!sH2AjO2SM{!%6D$M|!sD3mO2SM}!%6A$M~!sD3pO2SN0!%6>$N1!%0c$N2O2SN3O2SN4O2SN5O2ftQAbQMxQN5fs!s1$zQN4fr!s1$|QN3fq!s1$~QN2fpQAbQ!ss$fo!%6>;MvQ!$P6&f{!#sdNv!s-&w!#sdBN6!%6;5!w@%<AQN6!%6;5!w-$!sD'!%6;3M{!sD,!%6;4M}!sD,!%6;4N0!sD-!%6;9N7eQN7eQA{QN6f{!%68$N8eQN8Q!%684LzQ1gfw!%5k$N9O2SN:!sA&!#}2$xO2SN;Q1gfx!sK&!s'$!0'r%N>O2SN?!%68Y!&jy0!%65,s!%65WN?!%65%N:QN>QA!uT$N9!%65E!&kN/2f|fsO!%6/eIb!#qo0|!&n>+!%5wGN!'y<&N;QN<!%5wEf}Q1fO2f}ftO!%5qbKc!smG!%5d@?f|!}JOw!s-&x!}JD@!%6e$N!0&b%NA!%6e9N@!%6e$NB!sO&B!%6<9N@!%6e$N!-;F%NC!sO>mO2SND!sO&D!%6e5NEeQNEeQBjQN@!%6e$NFeQNF!%6e8I8!%6e&NG!s|&G!%6eBI8!%6e/NH!s_&H!%6e7NIeQNIeQB~Q9?f}!w[Ox!s-&y!$_-BC1O2SNJeQNJQ!%7c&!%KD%!08K-}Q1jQ6`O3SN!7d&$SNLO4SNMQ1!s[=o!s[,N!s[&OO4SNP!%8C1IhO2Q1cQKH!%7~K=!~^$~!~^/p!,e372!/{/q!%T58!+2q~!+2qd!'[jB;yQ!00|+N!&Y:%!%WZgB!+3F2!vfB!+3C-1cQA7!06d3!$CPK!%X-/!s+$!+3K/!%7h/hQB:!#8C/p+0!%Pt&!ye+w!%J51!%<q_I8!$4l$NR!%7r0NR!$s<$!%7r,I8QNK!%7r,!/|c&NLO3!%7}$!}1%!/|]'NLO3SNS!%80$I8QNS!%804NMeQAbQ!}A$!}?-}!}?&A!%<jK=0f~p!,{C:!}8{!}21!+20~!+20ANQ!$L-e!|3/!u[;!+2,'1cQKD!{|=!$LHC!{p/!{j2!{]&!x77x!%@TiId!{U1Id!{U8N!{U7O!{U;OO3SNT!{U,T!{U6P!%@_0!%_F'CmQNL!s/'OQ!0+n%NUO4SNVeQNV!%@u5u!%@u+NU!{b%I!+0e4f~!+0b%!+0Z~!+0Zwp!s8'!+0Z<9n!tL'!tp'9oQ!/znWNWQ!+0<0!/mA$NK!s/'NQ!/mJ,!+0W/LO9SNXQMt!%Dr7!s@$O4SNYO!%Dr:u!%Dr8IyO2QNU!%Dr/NY!%DrGK^QD`QNXO1SNZ!/\W7!+0m%N!5mL$39O3SN[!#P6%!%C2'C!%C2A@QK^QNXO!%C25A!%E<%@!$sm0!#Q8&K^QDj!to&\O2!%$L$!%`<$@QDm!s@&]!%ELI9CQ!u]0!u@/!5S{2!u70A!sa$!u7,!5Ux,!tx'9CQ!tp,9C!s\%!th:Q!%19tBO!5^'$Q!$sE'A!s=/!%13CF!$x=%!%Id1!$~\&E!$~\<1I!t?&C!%7s;G!%7sG!%Ko2O!$v{7!s-&!%Dx6D^QAw!xP=!tZ%F!zjBC!sj$!zj8D!vB&C!zj9Aw!xp-!1=w$C!xp5!tw&BdQNZ!%F1,!tw,}Q!5Tx2!tn0D!sa$!zI-!5Vx+!+5W&Bd!tW-Bd!s\%!tW2!zAvF!zA4E!s=/!zA9!%HP,!z&'I!z&FG!z&<K!z&H!%J42!z&N!%Qt$NZ!%F;,!x'+!/UI'J!y|BG!%39%H!#S'%C!'Py3N!#60:H!zD&G!zD1!+9p&N^!xk-N^!sP%!xk3!u,3=QDf!t|>HQD_!t\/L!#5U+!%FC&D_!tE-!+A[&!tE0!z0fDs!yw+Dt!yk5!/f7F!%D$$!up,HQK~!up>KQDy!up/!+@~,!+;M&Dy!up/!+@~%!up11!+@R2!sx-!%L>,!%CH&D|!sx/!+@L%!sx-!vhfE!}a,E3!vh5!/_RF!+<r-NQE7!uK0!+AH+!+<r';!uK-!+AH&!uK/!s`&!%H9+!%A?&!8jo&SN_!%A?2!sS/!t5&?!%@5,!+A=&!%@59!%Gc,!%@5&!/co&!y#%!%@5$N_!%@5<!+AL+!%@5%!8=B&!tv$!%@53!%M=,!%@5&!%M='!%@52KQEcQNW!/DI-!uD$O1!%@&+!s9+!%@10!s=,!+<,4M!s}'!/Bh9Q!#7U&1SN`!%?9+N`!%?90N`!%?9[!zF0O!zF,P!zF6!/R&C!/@5nU!uq&SNa!#:b+T!s@/!#:b8!%F',!%>r&!7M,:!/?l-!7M03!/?b'!7M36!%?34!sR%!7M6S!w2$!#|<$SNb!%?'cT!vS+c!vS,S!s@/O!%?';Nc!%?'6!%IB,!%>l2Nc!%68&Nd!%68:!7`<-!#L6$Nd!%>l=U!%>l;Y!%>l;Nd!%>l@NaO!%>lCZ!%>lNEB!w&&e!%>`JL4!sX&f!s4$!2Iy$O4SNg!wS2Ng!wF3!%N|,!%>C2Nf!wF+h!wF;V!wF5h!%>C4!%TL,F6Q!%T?$SNi!w04h!%>&@Nc!#4X$jO!%>&9!%Tk@!%=yANbQNe!z}&SNkQNk!zf0!/<,7!%=y$Nb!vG+l!vG;U!vG5l!%=y5!/k++FIQ!/jw$SNm!vG4l!%=o@NfO2SNnO1O3SNo!vJ7PQ!/kN2SNp!vK%SNq!%=f%Nk!%=f/!+Ld4!uK/HnQ!tw'SNr!s8$pQ!tK'SNsQNpO2SNt!%=f&NrQNt!%=f/Ni!%=f6!s`$!+Kb;S!#4?'!+Kb1!y;%!%=p6NuQNnQ!+KNl!2Tz1!+KN+5O3!+KNU!t_,1A!t,$!2Tw%1JQF!7|/$O!+KS7!#?x$U!#dO5O!%@'?!/;/'Q!/;&$!9xW$!9zH&3YQ!9x&$!/;@-!s`$!/;:%!#}=%Nq!%@h~!%@h~!%@hWr3N!%@#%ri2s2N!%@#$sf!%@hKt3Ew!xw%ti2u2E!wT%uf!%@h&fO1QF]!#IrP8d!#@9$!6F:G0f_O1O2i2v2N!tK%v!u4Mw3Ew!$AX$wi2x2E!-|r$x!u4+V!u4WT!u4&!6T2F0f[!u4%y2N!tK%y!u4Mz3Ew!zb%zi2{2E!5LG${!u4+D!u4WB!u4&!6cJF0fW!u4%|2N!tK%|!u4M}3Ew!~/%}i2~2E!#5<$~!u4+0!u4V7}!u4%!6t&G0fS!u4$302N!tK$30!u4L313Ew2pB2131i322E!s}$32!u4'7i!u4Wg!u4&!7-&F0fO!u4%32N!tK%3!u4M43Ew1!u4$4i352E1!sg$5!u4+U!u4WS!u4&!7?zF0fK!u4%62N!tK%6!u4K!#;}%5!#9:$!7]n+f0O!#47$U!sH'L!sHD?Q1p!sH@4y!sHDlQ1o!sHAW!sHD!3wI$!sH?6!sHC3!9+1$!sH?f!sHC2oQ1k!tVAH!sHD!5D^$!tV?v!sHDe!:3|1!tx5h!sH=!ztOg02`UQ9O!6Ia04G!t+&!uE%}!#Ot$!#nC6fJQCzQ1<eSNvfI!#cb0!:@B%Q3EQNvQHfQ1<e!#{y0f!#g[:!:=@$!:k6$Q1Jf!#g_3!sG%QO2Q1BfK!s0$!#gc1!:>3/Ef!/lc/!#v'1!:=>8!:j$&!w$'dO!:<,03X!/wO,X!sF0T!sO1Z!sO-Z!so6!:l+,3\!sF6]!sF-]!sF/Ef!sO1^!sO-^!sO&_!#{U32!#K:-!6T_$L!&27\ei373HwrpB2137i383Hcw!s3$8i392Q6pB0139i3:2Q5!s2$:i3;2Q4!s2$;i3<2Q!#9t$<i3=2Q!#7r$=i3>2Q!#5p$>i3?4Hcur!s4$?i3@2Hk!s2$@i3A3H3!sM%Ai3B3H30!s3$Bi3C2H9!s2$Ci3D3H2!t#%Di3E3H2!sY%Ei3F3H1!tY%Fi3G2HI!s2$Gi3H3!t@'Hi3I1!t?%Ii3J2sv!s2$Ji3K2ms!s2$Ki3L1m!s1$Li3M4reg!s?%Mo").
Qed.

Lemma cmp_round : forall regs m ms sv k cur,
  LINV m ms sv ->
  getr regs 14 = zw (W + strstart) -> getr regs 21 = zw (W + cur) -> getr regs 22 = zw k ->
  getr regs 9 = zw 250 -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  exists R sc' mt' (ok : bool),
    lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) m s6u_rom)
              (mkst R (if ok && (sc' <? strend) then ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) else ((waddr! (AddrU.f_longest_match + 0x2ac)) : word)) m s6u_rom)
    /\ (ok && (sc' <? strend) = true -> getr R 22 = zw (k + 8) /\ getr R 21 = getr regs 21)
    /\ (ok && (sc' <? strend) = false -> getr R 26 = zw (W + sc'))
    /\ (forall r : reg, reg_in r [1; 18; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hstr Hwin wb_neI.
  intros regs m ms sv k cur HI H14 H21 H22 H9 H30 H31 Hk Hcur.
  (*                 bytes +3 .. +8 all equal: cmp_round_hi; otherwise the original walk, whose all-equal branch is now
     contradictory *)
  assert (DEC : (arr_get w (strstart + k + 3) = arr_get w (cur + k + 3) /\ arr_get w (strstart + k + 4) = arr_get w (cur + k + 4)
                 /\ arr_get w (strstart + k + 5) = arr_get w (cur + k + 5) /\ arr_get w (strstart + k + 6) = arr_get w (cur + k + 6)
                 /\ arr_get w (strstart + k + 7) = arr_get w (cur + k + 7) /\ arr_get w (strstart + k + 8) = arr_get w (cur + k + 8))
                \/ ~ (arr_get w (strstart + k + 3) = arr_get w (cur + k + 3) /\ arr_get w (strstart + k + 4) = arr_get w (cur + k + 4)
                 /\ arr_get w (strstart + k + 5) = arr_get w (cur + k + 5) /\ arr_get w (strstart + k + 6) = arr_get w (cur + k + 6)
                 /\ arr_get w (strstart + k + 7) = arr_get w (cur + k + 7) /\ arr_get w (strstart + k + 8) = arr_get w (cur + k + 8))).
  { destruct (Z.eq_dec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [D1|D1];
      [| right; intros (D & _); exact (D1 D)].
    destruct (Z.eq_dec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [D2|D2];
      [| right; intros (_ & D & _); exact (D2 D)].
    destruct (Z.eq_dec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [D3|D3];
      [| right; intros (_ & _ & D & _); exact (D3 D)].
    destruct (Z.eq_dec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [D4|D4];
      [| right; intros (_ & _ & _ & D & _); exact (D4 D)].
    destruct (Z.eq_dec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [D5|D5];
      [| right; intros (_ & _ & _ & _ & D & _); exact (D5 D)].
    destruct (Z.eq_dec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [D6|D6];
      [ left; exact (conj D1 (conj D2 (conj D3 (conj D4 (conj D5 D6)))))
      | right; intros (_ & _ & _ & _ & _ & D); exact (D6 D) ]. }
  destruct DEC as [(Q1 & Q2 & Q3 & Q4 & Q5 & Q6)|NOTALL0].
  { exact (cmp_round_hi regs m ms sv k cur HI H14 H21 H22 H9 H30 H31 Hk Hcur Q1 Q2 Q3 Q4 Q5 Q6). }
  (* kept behind a unit argument, so that lia does not case-split this negated conjunction in every run's side goals *)
  pose proof (fun _ : unit => NOTALL0) as NOTALL. clear NOTALL0.
  pose proof (LINV_win m ms sv HI) as Hcw.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  clear HI pb_get Hsc Hwin Hprev Hpb HS HPV HS8 HPV2 Hsp Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP
        Hmap_sp Hmap_S Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hret.
  cbn [lm_cmpk]. norm_idx.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [E1|N1].
  2: { pose proof (wb_neI (strstart + k + 3) (cur + k + 3) ltac:(lia) ltac:(lia) N1) as Nw1.
       crun [false; false; true] k cur. }
  pose proof (wb_eqI _ _ E1) as Ew1.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [E2|N2].
  2: { pose proof (wb_neI (strstart + k + 4) (cur + k + 4) ltac:(lia) ltac:(lia) N2) as Nw2.
       crun [false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E2) as Ew2.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [E3|N3].
  2: { pose proof (wb_neI (strstart + k + 5) (cur + k + 5) ltac:(lia) ltac:(lia) N3) as Nw3.
       crun [false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E3) as Ew3.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [E4|N4].
  2: { pose proof (wb_neI (strstart + k + 6) (cur + k + 6) ltac:(lia) ltac:(lia) N4) as Nw4.
       crun [false; false; false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E4) as Ew4.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [E5|N5].
  2: { pose proof (wb_neI (strstart + k + 7) (cur + k + 7) ltac:(lia) ltac:(lia) N5) as Nw5.
       crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E5) as Ew5.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [E6|N6].
  2: { pose proof (wb_neI (strstart + k + 8) (cur + k + 8) ltac:(lia) ltac:(lia) N6) as Nw6.
       crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
             false; false; false; true] k cur. }
  (*                 here bytes +3 .. +8 are all equal, which NOTALL refutes (the rest is cmp_round_hi) *)
  exfalso. exact (NOTALL tt (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 E6)))))).
Qed.

(* [comment removed for export] *)
Lemma cmp_loop : forall n regs m ms sv k cur,
  LINV m ms sv ->
  getr regs 14 = zw (W + strstart) -> getr regs 21 = zw (W + cur) -> getr regs 22 = zw k ->
  getr regs 9 = zw 250 -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  0 <= k <= 248 -> (256 - k) mod 8 = 0 -> 256 - k <= 8 * Z.of_nat n -> 0 <= cur < strstart ->
  let scan' := lm_cmp_loop n w (strstart + k + 2) (cur + k + 2) strend in
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_longest_match + 0x2ac)) : word) m s6u_rom)
    /\ getr R 26 = zw (W + scan')
    /\ (forall r : reg, reg_in r [1; 18; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hstr Hwin wb_neI.
  induction n as [|n IH]; intros regs m ms sv k cur HI H14 H21 H22 H9 H30 H31 Hk Hmod Hfuel Hcur; [lia|].
  destruct (cmp_round regs m ms sv k cur HI H14 H21 H22 H9 H30 H31 Hk Hcur)
    as (R1 & sc' & mt' & ok & Hck & Hms1 & HC & HX & Hfr1).
  pose proof (lm_cmpk_bound _ _ _ _ _ _ _ Hck) as Hb. change (Z.of_nat 8) with 8 in Hb.
  cbn zeta. cbn [lm_cmp_loop]. rewrite Hck.
  destruct ok.
  - destruct (lm_cmpk_true _ _ _ _ _ _ Hck) as [-> ->]. change (Z.of_nat 8) with 8 in *.
    destruct (Z_lt_le_dec (strstart + k + 2 + 8) strend) as [L|L].
    + (* [comment removed for export] *)
      rewrite (proj2 (Z.ltb_lt _ _) L) in Hms1, HC, HX |- *. cbn [andb] in Hms1, HC, HX |- *.
      destruct (HC eq_refl) as [A22 A21].
      assert (Hm8 : (256 - k - 8) mod 8 = 0) by (rewrite Zminus_mod, Hmod; reflexivity).
      pose proof (mod8_pos_ge (256 - k - 8) ltac:(lia) Hm8) as Hk8.
      destruct (IH R1 m ms sv (k + 8) cur HI ltac:(via1 Hfr1 H14) ltac:(rewrite A21; exact H21) A22
                  ltac:(via1 Hfr1 H9) ltac:(via1 Hfr1 H30) ltac:(via1 Hfr1 H31) ltac:(lia)
                  ltac:(replace (256 - (k + 8)) with (256 - k - 8) by lia; exact Hm8)
                  ltac:(lia) Hcur)
        as (R2 & Hms2 & B26 & Hfr2).
      replace (strstart + (k + 8) + 2) with (strstart + k + 2 + 8) in * by lia.
      replace (cur + (k + 8) + 2) with (cur + k + 2 + 8) in * by lia.
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact B26|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + rewrite (proj2 (Z.ltb_ge _ _) L) in Hms1, HC, HX |- *. cbn [andb] in Hms1, HC, HX |- *.
      exists R1. split; [exact Hms1|]. split; [exact (HX eq_refl) | exact Hfr1].
  - cbn [andb] in Hms1, HX.
    exists R1. split; [exact Hms1|]. split; [exact (HX eq_refl) | exact Hfr1].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac x1run dirs best len :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmX 20%nat dirs NoReads
    [(5, EAdd (EAdd (EVar 36) (EVar 37)) (ELit 258)); (26, EAdd (EAdd (EVar 36) (EVar 37)) (EVar 46));
     (12, EVar 34); (8, ELit 1)]
    [(34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (46%nat, 259)]
    NoRegions
    [0; 0; best; 0; W; strstart; 0; 0; 0; 0; 0; 0; 0; 0; len] NoVals F1 F0'
    (mkst regs ((waddr! (AddrU.f_longest_match + 0x2ac)) : word) m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split; [exact Hms|];
      split; [ first [ intros; discriminate
                     | intros _; symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; szw_small; lia ] |];
      fr_weak Hfr ]
  end.

Lemma x1_step : forall regs m best len,
  getr regs 5 = zw (W + strstart + 258) -> getr regs 26 = zw (W + strstart + len) ->
  getr regs 12 = zw best -> getr regs 8 = zw 1 ->
  0 <= best <= 258 -> 2 <= len <= 258 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x2ac)) : word) m s6u_rom)
          (mkst R (if best <? len then ((waddr! (AddrU.f_longest_match + 0x2c8)) : word) else ((waddr! (AddrU.f_longest_match + 0x318)) : word)) m s6u_rom)
    /\ (best <? len = true -> getr R 21 = zw len)
    /\ (forall r : reg, reg_in r [18; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HW Hstr.
  intros regs m best len H5 H26 H12 H8 Hbest Hlen.
  clear pb_get Hsc Hwin Hprev Hpb HS HPV HS8 HPV2 Hsp Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP
        Hmap_sp Hmap_S Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hret.
  destruct (Z.ltb_spec best len) as [C|C].
  - x1run [false; false; false] best len.
  - x1run [false; false; true] best len.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition clampv (b : Z) : Z := if b <=? ds_lookahead ds then b else ds_lookahead ds.

Local Ltac x2run dirs cur len nice :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in let B := fresh "B" in let C := fresh "C" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmX 30%nat dirs NoReads
    [(10, EVar 32); (11, EVar 33); (21, EVar 46); (16, EVar 43); (15, EVar 44);
     (14, EAdd (EVar 36) (EVar 37))]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31);
     (46%nat, 259)]
    NoRegions
    [S; cur; 0; 0; W; strstart; 0; 0; 0; 0; 0; nice; ds_lookahead ds; 0; len] NoVals F1 F0'
    (mkst regs ((waddr! (AddrU.f_longest_match + 0x2c8)) : word) m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split; [exact Hms|];
      symex_reg HR (12%bv : reg) as A; split; [rewrite A; unfold clampv; zw_solve|];
      split; [ first [ intros; discriminate
                     | intros _; symex_reg HR (19%bv : reg) as B; symex_reg HR (20%bv : reg) as C;
                       unfold F1 in B, C; rewrite wb_get in B by lia; rewrite wb_get in C by lia;
                       split; [rewrite B; zw_solve | rewrite C; zw_solve] ] |];
      fr_weak Hfr ]
  end.

Lemma x2_step : forall regs m ms sv cur len nice,
  LINV m ms sv ->
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 21 = zw len -> getr regs 16 = zw nice ->
  getr regs 15 = zw (ds_lookahead ds) -> getr regs 14 = zw (W + strstart) ->
  0 <= cur < 2 ^ 31 -> 2 <= len <= 258 -> 0 <= nice <= 258 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x2c8)) : word) m s6u_rom)
          (mkst R (if nice <=? len then ((waddr! (AddrU.f_longest_match + 0x35c)) : word) else ((waddr! (AddrU.f_longest_match + 0x318)) : word))
                  (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 cur)) s6u_rom)
    /\ getr R 12 = zw (if nice <=? len then clampv len else len)
    /\ (nice <=? len = false ->
        getr R 19 = zw (arr_get w (strstart + len - 1)) /\ getr R 20 = zw (arr_get w (strstart + len)))
    /\ (forall r : reg, reg_in r [12; 18; 19; 20]%bv = false -> getr R r = getr regs r).
Proof using HS HW Hchain Hdisj_SW Hdisj_spS Hdisj_spW Hgood Hlook Hsp Hstr Hwin wb_get.
  intros regs m ms sv cur len nice HI H10 H11 H21 H16 H15 H14 Hcur Hlen Hnice0.
  pose proof (LINV_win m ms sv HI) as Hcw.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  destruct HI as (Hag & Hms0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm1 & Hm2 & Hgr).
  unfold mapped in Hm1, Hm2.
  clear pb_get Hsc Hwin Hprev Hpb HPV HS8 HPV2 Hdisj_spW Hdisj_spP Hdisj_SP Hmap_sp Hmap_S Hwm Hpl Hnice
        Hgood Hchain Hwsz Hret.
  unfold ds6u_SIZE in *.
  destruct (Z.leb_spec nice len) as [C1|C1].
  - destruct (Z_lt_le_dec len (ds_lookahead ds)) as [C2|C2].
    + x2run [true; false] cur len nice.
    + x2run [true; true] cur len nice.
  - x2run [false; false; false; false; false] cur len nice.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* the chain counter: x28 holds szwrap 32 of the 32-bit count; addw -1 is wrap32 (count - 1) *)
Lemma lm_mod64_32 : forall a, (a mod 2 ^ 64) mod 2 ^ 32 = a mod 2 ^ 32.
Proof using Hchain Hgood Hlook S p.
  intros a. rewrite (Z.mod_eq a (2 ^ 64)) by lia.
  replace (a - 2 ^ 64 * (a / 2 ^ 64)) with (a + (- (2 ^ 32 * (a / 2 ^ 64))) * 2 ^ 32) by lia.
  apply Z_mod_plus_full.
Qed.

Lemma szw32_dec : forall c, szwrap 32 (szwrap 32 c mod 2 ^ 64 + -1) = szwrap 32 (wrap32 (c - 1)).
Proof using Hchain Hgood Hlook S p.
  intros c.
  rewrite <- (szwrap_mod 32 (szwrap 32 c mod 2 ^ 64 + -1)) by lia.
  rewrite <- (szwrap_mod 32 (wrap32 (c - 1))) by lia. f_equal.
  rewrite wrap32_mod, Z.mod_mod by lia.
  rewrite Z.add_mod by lia. rewrite lm_mod64_32, szwrap32_mod. rewrite <- Z.add_mod by lia.
  first [reflexivity | f_equal; lia].
Qed.

Lemma szw32_zero : forall d, 0 <= d < 2 ^ 32 ->
  (d = 0 -> szwrap 32 d mod 2 ^ 64 = 0 /\ szwrap 32 d = 0) /\
  (d <> 0 -> szwrap 32 d mod 2 ^ 64 <> 0 /\ szwrap 32 d <> 0).
Proof using HPV HS Hchain Hgood Hlook.
  intros d Hd. split; intros Hz.
  - subst d. split; reflexivity.
  - destruct (Z_lt_le_dec d (2 ^ 31)) as [Hl|Hl].
    + rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. lia.
    + assert (E : szwrap 32 d = d - 2 ^ 32).
      { rewrite <- (szwrap32_small (d - 2 ^ 32)) by lia.
        rewrite <- (szwrap_mod 32 d) by lia. rewrite <- (szwrap_mod 32 (d - 2 ^ 32)) by lia. f_equal.
        replace (d - 2 ^ 32) with (d + (-1) * 2 ^ 32) by lia. rewrite Z_mod_plus_full. reflexivity. }
      assert (E2 : (d - 2 ^ 32) mod 2 ^ 64 = d - 2 ^ 32 + 2 ^ 64).
      { replace (d - 2 ^ 32) with ((d - 2 ^ 32 + 2 ^ 64) + (-1) * 2 ^ 64) at 1 by lia.
        rewrite Z_mod_plus_full. apply Z.mod_small. lia. }
      rewrite E, E2. lia.
Qed.

(* the walk's fuel: lm_fuel gives 2^32 trips for a 0 count, else the count *)
Lemma lm_fuel_ge : forall c, 0 <= c -> (if c =? 0 then 4294967296 else c) <= Z.of_nat (lm_fuel c).
Proof using Hchain Hgood Hlook S p.
  intros c Hc. unfold lm_fuel. destruct (Z.eqb_spec c 0) as [E|E]; cbv beta iota.
  - rewrite positive_nat_Z. lia.
  - rewrite Z2Nat.id by lia. lia.
Qed.

Lemma lm_fuel_pos : forall c, 0 <= c -> (if c =? 0 then 4294967296 else c) <= Z.of_nat 0 -> False.
Proof using Hchain Hgood Hlook S p. intros c Hc. destruct (Z.eqb_spec c 0); intros Hf; cbv beta iota in Hf; lia. Qed.

Lemma lm_fuel_next : forall c c' n, 0 <= c < 2 ^ 32 -> 1 <= c' -> c' = wrap32 (c - 1) ->
  (if c =? 0 then 4294967296 else c) <= Z.of_nat (Datatypes.S n) ->
  (if c' =? 0 then 4294967296 else c') <= Z.of_nat n.
Proof using Hchain Hgood Hlook S p.
  intros c c' n Hc H1 -> Hf. rewrite Nat2Z.inj_succ in Hf.
  assert (H : wrap32 (c - 1) <= Z.of_nat n).
  { rewrite wrap32_mod. revert Hf. destruct (Z.eqb_spec c 0) as [E|E]; intros Hf; cbv beta iota in Hf.
    - subst c. change ((0 - 1) mod 2 ^ 32) with 4294967295. lia.
    - rewrite Z.mod_small by lia. lia. }
  destruct (Z.eqb_spec (wrap32 (c - 1)) 0); [lia | exact H].
Qed.

Local Ltac nrun dirs cur chain limit best Hpv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in let B := fresh "B" in let C := fresh "C" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmX 30%nat dirs NoReads
      [(11, EVar 33); (6, EVar 41); (7, EVar 40); (17, EVar 42); (28, EVar 35); (12, EVar 34); (15, EVar 44)]
      [(33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 64); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31);
       (42%nat, 2 ^ 31); (44%nat, 2 ^ 31)] NoRegions
      [0; cur; best; szwrap 32 chain mod 2 ^ 64; 0; 0; 0; 0; PV; ds_w_mask ds; limit; 0; ds_lookahead ds] NoVals F1 F0'
      (mkst regs ((waddr! (AddrU.f_longest_match + 0x318)) : word) m s6u_rom) R HR Hfr Hms;
  first [ unfold F1 in *; rewrite ?Hpv; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
        | sc_close
        | exists R; split; [exact Hms|];
          symex_reg HR (11%bv : reg) as A; unfold F1 in A; rewrite Hpv in A;
          symex_reg HR (28%bv : reg) as B;
          symex_reg HR (12%bv : reg) as C;
          split; [exact A|]; split; [rewrite B; first [assumption | exact (zw_mod _)]|]; split; [rewrite C; unfold clampv; zw_solve|]; fr_weak Hfr ]
  end.

Lemma next_step : forall regs m ms sv cur chain limit best,
  LINV m ms sv ->
  getr regs 11 = zw cur -> getr regs 6 = zw (ds_w_mask ds) -> getr regs 7 = zw PV ->
  getr regs 17 = zw limit -> getr regs 28 = zw (szwrap 32 chain) -> getr regs 12 = zw best -> getr regs 15 = zw (ds_lookahead ds) ->
  0 <= cur < 2 ^ 31 -> 0 <= chain < 2 ^ 32 -> 0 <= limit < 2 ^ 31 -> 0 <= best <= 258 ->
  let cur' := arr_get pv (Z.land cur (ds_w_mask ds)) in
  let cont := (limit <? cur') && negb (Z.eqb (wrap32 (chain - 1)) 0) in
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x318)) : word) m s6u_rom)
              (mkst R (if cont then ((waddr! (AddrU.f_longest_match + 0x12c)) : word) else ((waddr! (AddrU.f_longest_match + 0x35c)) : word)) m s6u_rom)
    /\ getr R 11 = zw cur'
    /\ getr R 28 = zw (szwrap 32 (if limit <? cur' then wrap32 (chain - 1) else chain))
    /\ getr R 12 = zw (if cont then best else clampv best)
    /\ (forall r : reg, reg_in r [11; 12; 18; 21; 28]%bv = false -> getr R r = getr regs r).
Proof using HPV HPV2 HS Hchain Hdisj_SP Hdisj_spP Hgood Hlook Hprev Hwm pb_get.
  intros regs m ms sv cur chain limit best HI H11 H6 H7 H17 H28 H12 H15 Hcur Hch Hlim Hbest.
  pose proof (LINV_prev m ms sv HI) as Hcp.
  pose proof (fun j (_ : 0 <= j < PL) => pb_range pv j) as Hpr.
  pose proof (land_upper_both cur (ds_w_mask ds) ltac:(lia) ltac:(lia)) as Hl.
  assert (Hidx : 0 <= Z.land cur (ds_w_mask ds) < PL) by lia.
  pose proof (pb_get (Z.land cur (ds_w_mask ds)) Hidx) as Hpv.
  pose proof (pb_range pv (Z.land cur (ds_w_mask ds))) as Hcr.
  assert (H28m : getr regs 28 = zw (szwrap 32 chain mod 2 ^ 64)) by (rewrite zw_mod; exact H28).
  pose proof (Z.mod_pos_bound (szwrap 32 chain) (2 ^ 64) ltac:(lia)) as Hvm.
  pose proof (szw32_zero (wrap32 (chain - 1)) (wrap32_range (chain - 1))) as Hsz.
  assert (Hdec64 : szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1) mod 2 ^ 64
                   = szwrap 32 (wrap32 (chain - 1)) mod 2 ^ 64) by (rewrite szw32_dec; reflexivity).
  assert (Hdec28 : zw (szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1)) = zw (szwrap 32 (wrap32 (chain - 1))))
    by (rewrite szw32_dec; reflexivity).
  clear HI Hsc Hwin Hprev HS HW HS8 Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP Hmap_sp Hmap_S
        Hpl Hnice Hgood Hchain Hwsz Hret Hstr.
  cbn zeta.
  destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [C1|C1]; cbn [andb negb].
  - destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [C2|C2]; cbn [negb].
    + destruct (Z_lt_le_dec best (ds_lookahead ds)).   (*                 one run per sentence *)
      2: nrun [false; false; false; false; false; false; false] cur chain limit best Hpv.
      1: nrun [false; false; false; false; false; false; true] cur chain limit best Hpv.
    + nrun [false; false; false; false; false; true] cur chain limit best Hpv.
  - destruct (Z_lt_le_dec best (ds_lookahead ds)).   (*                 one run per sentence *)
    2: nrun [false; false; false; false; true; false] cur chain limit best Hpv.
    1: nrun [false; false; false; false; true; true] cur chain limit best Hpv.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition sv_ok (sv : svals) : Prop :=
  0 <= v1 sv < 2 ^ 64 /\ 0 <= v8 sv < 2 ^ 64 /\ 0 <= v9 sv < 2 ^ 64 /\ 0 <= v18 sv < 2 ^ 64
  /\ 0 <= v19 sv < 2 ^ 64 /\ 0 <= v20 sv < 2 ^ 64 /\ 0 <= v21 sv < 2 ^ 64 /\ 0 <= v22 sv < 2 ^ 64
  /\ 0 <= v23 sv < 2 ^ 64 /\ 0 <= v24 sv < 2 ^ 64 /\ 0 <= v25 sv < 2 ^ 64 /\ 0 <= v26 sv < 2 ^ 64
  /\ 0 <= v27 sv < 2 ^ 64.

Lemma sv_of_ok : forall regs, sv_ok (sv_of regs).
Proof using .
  intros regs. unfold sv_ok, sv_of; cbn [v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27].
  repeat split; apply u64_range.
Qed.

Definition lmE : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 46%nat] [(addr! (AddrU.f_longest_match + 0x12c))] [].

Local Ltac erun resv sv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmE 20%nat NoDirs
    [RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh]
    [(12, EVar 34); (2, EVar 45)]
    [(34%nat, 2 ^ 31); (45%nat, 2 ^ 63)]
    NoRegions
    [0; 0; resv; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; sp - 112]
    [bv_unsigned ra; v8 sv; v9 sv; v18 sv; v19 sv; v20 sv; v21 sv; v22 sv; v23 sv; v24 sv; v25 sv; v26 sv; v27 sv] F1 F0'
    (mkst regs ((waddr! (AddrU.f_longest_match + 0x35c)) : word) m s6u_rom) R HR Hfr Hms;
  first
  [ sc_close
  | exists R; split; [exact Hms|];
    repeat lazymatch goal with
      | |- getr R ?r = _ /\ _ => split; [ symex_reg HR r as A; rewrite A; zw_solve |]
      end;
    fr_weak Hfr ]
  end.

Lemma exit_step : forall regs m ms sv resv,
  LINV m ms sv -> sv_ok sv -> v1 sv = bv_unsigned ra ->
  getr regs 12 = zw resv -> getr regs 2 = zw (sp - 112) -> 0 <= resv < 2 ^ 31 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x35c)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 10 = zw resv
    /\ getr R 8 = zw (v8 sv) /\ getr R 9 = zw (v9 sv) /\ getr R 18 = zw (v18 sv)
    /\ getr R 19 = zw (v19 sv) /\ getr R 20 = zw (v20 sv) /\ getr R 21 = zw (v21 sv)
    /\ getr R 22 = zw (v22 sv) /\ getr R 23 = zw (v23 sv) /\ getr R 24 = zw (v24 sv)
    /\ getr R 25 = zw (v25 sv) /\ getr R 26 = zw (v26 sv) /\ getr R 27 = zw (v27 sv)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
        getr R r = getr regs r).
Proof using HF0 HF1 Hret Hsp.
  intros regs m ms sv resv HI Hsv Hv1 H12 H2 Hresv.
  destruct HI as (Hag & Hms0 & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27 & Hm1 & Hm2 & Hgr).
  destruct Hsv as (R1 & R8 & R9 & R18 & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27).
  rewrite Hv1 in C1, R1.
  clear pb_get Hsc Hwin Hprev Hpb HS HW HPV HS8 HPV2 Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP Hmap_sp Hmap_S
        Hwm Hpl Hnice Hgood Hchain Hwsz Hstr Hlook.
  erun resv sv.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition trip_clob : list reg := [1; 11; 12; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28]%bv.

Lemma trip : forall regs m ms sv cur best chain se se1 nice limit,
  LINV m ms sv ->
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 12 = zw best -> getr regs 28 = zw (szwrap 32 chain) ->
  getr regs 13 = zw W -> getr regs 14 = zw (W + strstart) -> getr regs 5 = zw (W + strstart + 258) ->
  getr regs 20 = zw se -> getr regs 19 = zw se1 -> getr regs 7 = zw PV -> getr regs 6 = zw (ds_w_mask ds) ->
  getr regs 17 = zw limit -> getr regs 16 = zw nice -> getr regs 15 = zw (ds_lookahead ds) ->
  getr regs 29 = zw (Z.lxor W (-1)) -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  getr regs 8 = zw 1 -> getr regs 9 = zw 250 ->
  1 <= cur < strstart -> 0 <= best <= 258 -> 0 <= chain < 2 ^ 32 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  0 <= nice <= 258 -> 0 <= limit < 2 ^ 31 ->
  let '(s', best', se1', se', cur', chain', cont) :=
    longest_match_body (set_match_start ds ms) cur chain best nice limit se1 se in
  exists R m' ms',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x12c)) : word) m s6u_rom)
          (mkst R (if cont then ((waddr! (AddrU.f_longest_match + 0x12c)) : word) else ((waddr! (AddrU.f_longest_match + 0x35c)) : word)) m' s6u_rom)
    /\ LINV m' ms' sv /\ s' = set_match_start ds ms'
    /\ getr R 11 = zw cur' /\ getr R 12 = zw (if cont then best' else clampv best') /\ getr R 28 = zw (szwrap 32 chain')
    /\ (cont = true -> getr R 20 = zw se' /\ getr R 19 = zw se1')
    /\ 0 <= best' <= 258 /\ 0 <= se' < 256 /\ 0 <= se1' < 256 /\ 0 <= cur' < 2 ^ 31
    /\ (cont = true -> 1 <= chain' < 2 ^ 32 /\ chain' = wrap32 (chain - 1) /\ 1 <= cur')
    /\ (forall r : reg, reg_in r trip_clob = false -> getr R r = getr regs r).
Proof using HPV HPV2 HS HW Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hprev Hsp Hstr Hwin Hwm pb_get wb_get wb_neI.
  intros regs m ms sv cur best chain se se1 nice limit HI H10 H11 H12 H28 H13 H14 H5 H20 H19 H7 H6 H17 H16 H15
         H29 H30 H31 H8 H9 Hcur Hbest Hch Hse Hse1 Hnice0 Hlim.
  pose proof (body_step regs m ms sv cur best se se1 HI H11 H12 H13 H14 H20 H19 H29 H30 H31 Hcur Hbest Hse Hse1) as HB.
  cbn zeta in HB. destruct HB as (R1 & Hms1 & HC & Hfr1).
  unfold longest_match_body, MAX_MATCH. cbv zeta. rewrite ?sms_window, ?sms_strstart.
  pose proof (land_upper_both cur (ds_w_mask ds) ltac:(lia) ltac:(lia)) as Hl.
  assert (Hwm' : 0 <= Z.land cur (ds_w_mask ds) < PL) by lia.
  pose proof (Hpb _ Hwm') as Hcur'.
  destruct (negb (arr_get w (cur + best) =? se) || negb (arr_get w (cur + best - 1) =? se1)
            || negb (arr_get w cur =? arr_get w strstart)
            || negb (arr_get w (cur + 1) =? arr_get w (strstart + 1))) eqn:Hrej.
  - (* [comment removed for export] *)
    cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
    destruct (next_step R1 m ms sv cur chain limit best HI
                ltac:(via1 Hfr1 H11) ltac:(via1 Hfr1 H6) ltac:(via1 Hfr1 H7) ltac:(via1 Hfr1 H17)
                ltac:(via1 Hfr1 H28) ltac:(via1 Hfr1 H12) ltac:(via1 Hfr1 H15) ltac:(lia) Hch Hlim ltac:(lia))
      as (R2 & Hms2 & A11 & A28 & A12 & Hfr2).
        destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
      [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms2, A12 |- *; cbv beta iota zeta.
    all: exists R2, m, ms.
    all: split; [eapply msteps_trans; [exact Hms1 | exact Hms2] |].
    all: split; [exact HI|]. all: split; [reflexivity|].
    all: split; [exact A11|]. all: split; [exact A12|]. all: split; [exact A28|].
    all: split; [first [discriminate | intros _; split; [via2 Hfr2 Hfr1 H20 | via2 Hfr2 Hfr1 H19]] |].
    all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
    all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
    all: intros r Hr; rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
         rewrite (Hfr1 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity); reflexivity.
  - (* [comment removed for export] *)
    destruct (HC eq_refl) as [A22 A21].
    destruct (cmp_loop 33 R1 m ms sv 0 cur HI
                ltac:(via1 Hfr1 H14) ltac:(rewrite A21; f_equal; lia) A22 ltac:(via1 Hfr1 H9)
                ltac:(via1 Hfr1 H30) ltac:(via1 Hfr1 H31)
                ltac:(lia) ltac:(reflexivity) ltac:(change (Z.of_nat 33) with 33; lia) ltac:(lia))
      as (R2 & Hms2 & B26 & Hfr2).
    pose proof (lm_cmp_loop_bound 33 w (strstart + 0 + 2) (cur + 0 + 2) (strstart + 258) ltac:(lia)
                  ltac:(replace (strstart + 258 - (strstart + 0 + 2)) with 256 by lia; reflexivity)) as Hsc'.
    replace (strstart + 2) with (strstart + 0 + 2) by lia. replace (cur + 2) with (cur + 0 + 2) by lia.
    set (scan' := lm_cmp_loop 33 w (strstart + 0 + 2) (cur + 0 + 2) (strstart + 258)) in *.
    replace (258 - (strstart + 258 - scan')) with (scan' - strstart) by lia.
    cbn zeta in Hms2, B26.
    assert (Hfr21 : forall r : reg, reg_in r [1; 18; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R2 r = getr regs r).
    { intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity. }
    destruct (x1_step R2 m best (scan' - strstart) ltac:(via1 Hfr21 H5)
                ltac:(rewrite B26; f_equal; lia) ltac:(via1 Hfr21 H12) ltac:(via1 Hfr21 H8) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & C21 & Hfr3).
    assert (Hfr31 : forall r : reg, reg_in r [1; 18; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R3 r = getr regs r).
    { intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      apply Hfr21. exact Hr. }
    destruct (Z.ltb_spec best (scan' - strstart)) as [Cb|Cb]; cbn [andb negb] in Hms3, C21 |- *.
    + (* [comment removed for export] *)
      rewrite ?set_ms_twice.
      destruct (x2_step R3 m ms sv cur (scan' - strstart) nice HI
                  ltac:(via1 Hfr31 H10) ltac:(via1 Hfr31 H11) (C21 eq_refl) ltac:(via1 Hfr31 H16)
                  ltac:(via1 Hfr31 H15) ltac:(via1 Hfr31 H14) ltac:(lia) ltac:(lia) Hnice0)
        as (R4 & Hms4 & D12 & DE & Hfr4).
      set (m2 := wbytes m (zw (S + 176)) (Z_to_le_bytes 4 cur)) in *.
      pose proof (LINV_write_ms m ms sv cur HI) as HI2. fold m2 in HI2.
      assert (Hfr41 : forall r : reg, reg_in r [1; 12; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R4 r = getr regs r).
      { intros r Hr. rewrite (Hfr4 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
        apply Hfr31. eapply reg_in_sub; [| exact Hr]; reflexivity. }
      pose proof (Hwb (strstart + (scan' - strstart)) ltac:(lia)) as Hr1.
      pose proof (Hwb (strstart + (scan' - strstart) - 1) ltac:(lia)) as Hr2.
      destruct (Z.leb_spec nice (scan' - strstart)) as [Cn|Cn]; cbn [andb negb] in Hms4, D12, DE |- *.
      * (* [comment removed for export] *)
        cbv beta iota zeta.
        exists R4, m2, cur.
        split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]] |].
        split; [exact HI2|]. split; [reflexivity|].
        split; [via1 Hfr41 H11|]. split; [exact D12|]. split; [via1 Hfr41 H28|].
        split; [discriminate|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [discriminate|].
        intros r Hr; apply Hfr41; eapply reg_in_sub; [| exact Hr]; reflexivity.
      * (* [comment removed for export] *)
        destruct (DE eq_refl) as [D19 D20].
        cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
        destruct (next_step R4 m2 cur sv cur chain limit (scan' - strstart) HI2
                    ltac:(via1 Hfr41 H11) ltac:(via1 Hfr41 H6) ltac:(via1 Hfr41 H7) ltac:(via1 Hfr41 H17)
                    ltac:(via1 Hfr41 H28) D12 ltac:(via1 Hfr41 H15) ltac:(lia) Hch Hlim ltac:(lia))
          as (R5 & Hms5 & E11 & E28 & E12 & Hfr5).
                destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
          [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms5, E12 |- *; cbv beta iota zeta.
        all: exists R5, m2, cur.
        all: split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | eapply msteps_trans; [exact Hms4 | exact Hms5]]]] |].
        all: split; [exact HI2|]. all: split; [reflexivity|].
        all: split; [exact E11|]. all: split; [exact E12|]. all: split; [exact E28|].
        all: split; [first [discriminate | intros _; split; [via1 Hfr5 D20 | via1 Hfr5 D19]] |].
        all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
        all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
        all: intros r Hr; rewrite (Hfr5 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
             apply Hfr41; eapply reg_in_sub; [| exact Hr]; reflexivity.
    + (* [comment removed for export] *)
      cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
      destruct (next_step R3 m ms sv cur chain limit best HI
                  ltac:(via1 Hfr31 H11) ltac:(via1 Hfr31 H6) ltac:(via1 Hfr31 H7) ltac:(via1 Hfr31 H17)
                  ltac:(via1 Hfr31 H28) ltac:(via1 Hfr31 H12) ltac:(via1 Hfr31 H15) ltac:(lia) Hch Hlim ltac:(lia))
        as (R5 & Hms5 & E11 & E28 & E12 & Hfr5).
            destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
        [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms5, E12 |- *; cbv beta iota zeta.
      all: exists R5, m, ms.
      all: split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms5]]] |].
      all: split; [exact HI|]. all: split; [reflexivity|].
      all: split; [exact E11|]. all: split; [exact E12|]. all: split; [exact E28|].
      all: split; [first [discriminate | intros _; split; [via2 Hfr5 Hfr31 H20 | via2 Hfr5 Hfr31 H19]] |].
      all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
      all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
      all: intros r Hr; rewrite (Hfr5 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
           apply Hfr31; eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma chain_loop : forall n regs m ms sv cur best chain se se1 nice limit,
  LINV m ms sv ->
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 12 = zw best -> getr regs 28 = zw (szwrap 32 chain) ->
  getr regs 13 = zw W -> getr regs 14 = zw (W + strstart) -> getr regs 5 = zw (W + strstart + 258) ->
  getr regs 20 = zw se -> getr regs 19 = zw se1 -> getr regs 7 = zw PV -> getr regs 6 = zw (ds_w_mask ds) ->
  getr regs 17 = zw limit -> getr regs 16 = zw nice -> getr regs 15 = zw (ds_lookahead ds) ->
  getr regs 29 = zw (Z.lxor W (-1)) -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  getr regs 8 = zw 1 -> getr regs 9 = zw 250 ->
  1 <= cur -> 0 <= best <= 258 -> 0 <= chain < 2 ^ 32 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  0 <= nice <= 258 -> 0 <= limit < 2 ^ 31 -> (if chain =? 0 then 4294967296 else chain) <= Z.of_nat n ->
  Forall (fun c => 0 <= c < strstart) (lm_curs n (set_match_start ds ms) cur chain best nice limit se1 se) ->
  let '(s', best') := longest_match_loop n (set_match_start ds ms) cur chain best nice limit se1 se in
  exists R m' ms',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x12c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_longest_match + 0x35c)) : word) m' s6u_rom)
    /\ LINV m' ms' sv /\ s' = set_match_start ds ms'
    /\ getr R 12 = zw (clampv best') /\ 0 <= best' <= 258
    /\ (forall r : reg, reg_in r trip_clob = false -> getr R r = getr regs r).
Proof using HPV HPV2 HS HW Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hprev Hsp Hstr Hwin Hwm pb_get wb_get wb_neI.
  induction n as [|n IH]; intros regs m ms sv cur best chain se se1 nice limit HI H10 H11 H12 H28 H13 H14 H5 H20 H19
    H7 H6 H17 H16 H15 H29 H30 H31 H8 H9 Hcur1 Hbest Hch Hse Hse1 Hnice0 Hlim Hfuel Hcurs; [destruct (lm_fuel_pos chain ltac:(lia) Hfuel)|].
  cbn [lm_curs] in Hcurs. pose proof (Forall_inv Hcurs) as Hcur. cbn beta in Hcur.
  pose proof (Forall_inv_tail Hcurs) as Hcurs'. clear Hcurs.
  pose proof (trip regs m ms sv cur best chain se se1 nice limit HI H10 H11 H12 H28 H13 H14 H5 H20 H19
                H7 H6 H17 H16 H15 H29 H30 H31 H8 H9 ltac:(lia) Hbest Hch Hse Hse1 Hnice0 Hlim) as HT.
  cbn [longest_match_loop]. revert HT Hcurs'.
  destruct (longest_match_body (set_match_start ds ms) cur chain best nice limit se1 se)
    as [[[[[[s1 b1] se1'] se'] cur'] ch'] cont].
  intros HT Hcurs'.
  destruct HT as (R1 & m1 & ms1 & Hms1 & HI1 & -> & A11 & A12 & A28 & ASE & Hb1 & Hse' & Hse1' & Hcur'0 & Hch' & Hfr1).
  destruct cont.
  - specialize (Hch' eq_refl). destruct (ASE eq_refl) as [A20 A19].
    specialize (IH R1 m1 ms1 sv cur' b1 ch' se' se1' nice limit HI1
                  ltac:(via1 Hfr1 H10) A11 A12 A28 ltac:(via1 Hfr1 H13) ltac:(via1 Hfr1 H14) ltac:(via1 Hfr1 H5)
                  A20 A19 ltac:(via1 Hfr1 H7) ltac:(via1 Hfr1 H6) ltac:(via1 Hfr1 H17) ltac:(via1 Hfr1 H16)
                  ltac:(via1 Hfr1 H15) ltac:(via1 Hfr1 H29) ltac:(via1 Hfr1 H30) ltac:(via1 Hfr1 H31)
                  ltac:(via1 Hfr1 H8) ltac:(via1 Hfr1 H9)
                  ltac:(lia) Hb1 ltac:(lia) Hse' Hse1' Hnice0 Hlim
                  (lm_fuel_next chain ch' n Hch ltac:(lia) ltac:(lia) Hfuel) Hcurs').
    destruct (longest_match_loop n (set_match_start ds ms1) cur' ch' b1 nice limit se1' se') as [s' best'].
    destruct IH as (R2 & m2 & ms2 & Hms2 & HI2 & -> & B12 & Hb2 & Hfr2).
    exists R2, m2, ms2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] |].
    split; [exact HI2|]. split; [reflexivity|]. split; [exact B12|]. split; [exact Hb2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - exists R1, m1, ms1. split; [exact Hms1|]. split; [exact HI1|]. split; [reflexivity|].
    split; [exact A12|]. split; [exact Hb1|]. exact Hfr1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*                 LINV_init's cell sweep (its `all: try ..` tactic, word for word), applied one goal per sentence *)
Local Ltac cw_sweep :=
  try (repeat (first [ apply cell_write_same; lia
                     | apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia) ])).

Lemma LINV_init : forall sv, LINV (m_pro sv) (ds_match_start ds) sv.
Proof using HS Hchain Hdisj_spS Hgood Hlook Hmap_S Hmap_sp Hsc Hsp.
  ltac2:(KReplay.run1z (kr_t_Lmatch6u_run ()) [] "#/h6p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g003;g00WiS10g00XZS11p,1pO1g00;iS12g0011S13g001VS14O1O1S15O2g00YfS16g00ZBS17Q!s`'O2Q16Q17Q15O2S18!s4%g00Z`S19!sM+!sE$O2pB1000!s+%g00[@S1:Q15Q!tH$<GS1;Q!s%0!tO&<!s,%=O1S1>O1S1?!t`$[hS1@!tJ,A!tX'?O2Q!s?$g00\DS1B!t1$?O2S1C!tR1Q18g00\aS1Dg00]=S1E!sR%f1O3pB0000i202HapB0120Q18Q1D!t5'!sr/!sC$0p,1SQ12Q13!s%'!u7&FO1S1GO1S1H!vO'p,1SO2S1I!su'!s@+Q19!so%H!vQ3Q!vL'Q!v&%JO2Q!um,J!um'Q!uh&JO2S1K!uh4!u9$!u^%J!u^,!uX7K!uX1g00]ai216__sat9pB2121i227!s6$10!s7$2i23!s7&1!s7$3i24!s7&2!s7$4i25!s7&3!s7$5i26!s7&4!s7$6S1LQ!wY$2]S1Mg00^=S1Ng00^]S1O!zn$_IS1PQ!s3'iS1QQ1Mf1O2S1Rg00`GS1SQ1M!sE$d7S1Tg00aIS1U!s;'b4S1Vg00bSS1WQ1Wg00c3S1Xg00d[S1YQ!tG$h7S1Z!s1%fPS1[Q1MQ14O2S1\g00eFS1]!sD$1BmS1^Q!xS%_O2S1`O3S1ag01M;S1bQ!sl&18HS1c!sl$\Q!sb$!yG13Q!{T%O1S1d!s,%eO2S1fO3S1g!sX7;!s+'!z&&h!se%O1S1iO1S1jO2O3O4g00g3S1kO7g00hZQ!v#&Q1XO2S1lg00i<f0f2g00ing00jHS1mg00jhS1n!|}$QoS1oQ!s;$kHf0f2O2Q1nO3dg00l4!tf$7f1O3O4S1pi274__ff!x>$7i288__varmap!s8$8i295__wit!s5$9i2:4__x1!zD$:!sr$o!w<%;LS1qf0Q!vs%rQ1qg00=jS1sf0Q!v:%tQ!u[%!zd$:f0p,2spO1i2;7__arith!t3$;i2<;liafast_de!tW%<!t7%Q1q!s\$!t5&uQ1qQ1s!s9&!t3$v!t3$S1wO3g01MbS1x!s^$u!tu%5oS1yg006JS1zg007WS1{p,3memg00RkS1|Q!s%F!sX+T3S1}Q1uO1S1~g00U=S!}7$<lS21Q!s%7g00=K!xj+22!s1,3g00>GS24f2O1O2O3Q1}!ug,^!yV$GO1S25O1S26O2S27O1S28Q20Q!sd$?YS29!sd>3Q!z5%S2:O1S2;O2S2<O1S2=!si+@kS2>!si=!tJ%?O1S2@O2S2AO1S2B!sd+B=S2C!tOA!{q+!{n%2D!uu'EO1S2FO2S2!u[$H!s{+CPS2I!ta>!uB$JO1S2KO2S2LO1S2M!sd+DcS2N!sd;dO1S2OO2S2PO1S2Q!s\+F6S2R!tB>!ux$SO1S2TO2S2UO1S2V!sd+GIS2W!u}GF!xl,XO1S2YO2S2ZO1S2[!ss+H\S2\!tY>!vV$]O1S2^O2S2_O1S2`!sd+IoS2a!tYF2DO1S2b!t\'cO1S2dO2S2eO1S2f!sv+KBS2g!t\>!wN$hO1S2iO2S2jO1S2k!sd+LUS2l!sd;iO1S2mO2S2nO1S2o!s\+MhS2p!s\'S2qO3Q!}{$92S2rg00::S2sQ2q!st$!#=q'2c!uA%tO2S2uQ22g02b0S2vp,2dsO1O5Q1yQ2rQ!sb$f0Q23Q!}2&!s@0Q1qQ1vQ12Q!uN%wO2S2x!sT$9!sT@!vb$yO2S2z!sT$>!sT@!x0${O2S2|!sT$C!sT@!yD$}O2S2~!sT$I!sT@SO1S30O2S31!sT$N!sT?!{{$32O2S33!sT$R!t&@JO1S34O2S35!sT$W!sT@EO1S36O2S37!sT$\!sT@?O1S38O2S39!sT$a!sT@:O1S3:O2S3;!sT$g!sT@5O1S3<O2S3=!sT$l!sT=HO2S3>!sL$p!sL+g00O;S3?!sN$vQ1e!zT$Q!s7$!#E74!#>?-!|~%!|y&!s$1S3@O3g0000S3Ag000SS3B!x-&CO1S3Dg00QVS3EQ1og002;Q3AQ3BQ1G!se%FO1S3G!#:=$f0O1g00RIS3HQ!s@%IO3O1S3JQ!sg$Q3GQ!#;6NQ1~!}J%Q24f4!}{&!#9u&Q29!s:,!#9F%Q2>!s:,!#8t%Q2C!s:,!#83%Q2I!s:,!#7a%Q2N!s:,!#7?%Q2R!s:,!#6m%Q2W!s:,!#64%Q2\!s:,!#5b%Q2a!s:,!#4~%Q2g!s:,!#4T%Q2l!s:'S3KQ!#45&Q2p!s=%S3Lf1O4Q!vj%!#HF$i2=1xpB112=O2!s$Ci2>1zpB012>Q1LQ1DQ1MQ1NQ1OO1Q!#GR%Q1RQ!#G>%Q1T!#D3+VQ1W!s%$XQ1Y!s^$Z!#Ez/2!|i$MO3S3NQ!#FL&Q!#Eg'2wO2O3O4Q1kO7Q1lQ1!#B<$7!#Cs$!#Cj$!#Cb1Q1qf0!t#&O!{x$t!sn&!#CN1!#CC$!#C4/27Q2xO3Q!#Bb$27!su$yQ1zQ!#BS&!z>]3!z>63!z>63!z>63!z>63!z>63!z>63!z>63!z>63!z>63!z>63!z>6!s:+!z;-!s:&S3P!#3o$!#4S$3PQ2uQ22Q!#:u73PQ1u!vN-!sA0f!vT/!s[1!#:O'!sA6|!vb-!sA2~!vi-!sA1!#9n'!sA63!vw-!sA25!v~-!sA27!w,-!sA29!w4-!sA2;!w;-!sA2=!wB-!sA2>!wI-5!#83%3P!#8D13Pp,1SQ3@O3Q3DQ!#6bg5!{J65!{J65!{J65!{J65!{J65!{J65!{J65!{J65!{J65!{J65!{J6!s:&S3Q!{M0!s=$S3R!#6b3!#6]J!#6Xz;O2S3SO3S3T!#6X6yO!#6XZ!t#$U!#6X&!sn$!#6XE<Q2z!#6X+<!#6X8!#:^$3LO3S3V!#3=/V!#3=?V!#3=+4!sA42!}1%9!sA5!#3X%>!s[7!#3=&!sA6!#3=&!sA5!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&4!#3=-V!#3=2V!#3=t6!#3=56!#3=56!#3=56!#3=56!#3=56!#3=56!#3=56!#3=56!#3=56!#3=56!#3=5!s:&S3W!#3=/!s=$S3X!#3=~!#3=W@O2S3YO3S3Z!#3=6{!#3=[!t#$[!#3=&{!#3=IAQ2|!#3=+A!#3=9QQ2oQ3RO3S3\!#3=/\!#3=?\!#3=+5!sA4!#3='!sA6<!zO&!sA4!#3X%C!s[7!#3=&!sA5!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&5!#3=-\!#3=2\!#3=t7!#3=57!#3=57!#3=57!#3=57!#3=57!#3=57!#3=57!#3=57!#3=57!#3=57!#3=5!s:&S3]!#3=/!s=$S3^!#3=~!#3=WFO2S3_O3S3`!#3=6}!#3=[!t#$a!#3=&}!#3=IGQ2~!#3=+G!#3=9WQ2oQ3XO3S3b!#3=/b!#3=?b!#3=+6!sA4!#3='!sA6!#3=&!sA6A!zV&!sA4!#3X%I!s[6!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&6!#3=-b!#3=2b!#3=t8!#3=58!#3=58!#3=58!#3=58!#3=58!#3=58!#3=58!#3=58!#3=58!#3=58!#3=5!s:&S3c!#3=/!s=$S3d!#3=~!#3=WKO2S3eO3S3f!#3=530!#3=[!t#$g!#3=%!sn%!#3=ELQ31!#3=+L!#3=9]Q2oQ3^O3S3h!#3=/h!#3=?h!#3=+7!sA4!#3='!sA6!#3=&!sA6!#3=&!sA6G!z]&!sA4!#3X%N!s[6!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&7!#3=-h!#3=2h!#3=t9!#3=59!#3=59!#3=59!#3=59!#3=59!#3=59!#3=59!#3=59!#3=59!#3=59!#3=5!s:&S3i!#3=/!s=$S3j!#3=~!#3=WOO2S3kO3S3l!#3=62!#3=[!t#$m!#3=&2!#3=IPQ33!#3=+P!#3=9cQ2oQ3dO3S3n!#3=/n!#3=?n!#3=+8!sA4!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6L!zd&!sA4!#3X%R!s[6!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&8!#3=-n!#3=2n!#3=t:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5!s:&S3o!#3=/!s=$S3p!#3=~!#3=WTO2S3qO3S3r!#3=64!#3=[!t#$s!#3=&4!#3=IUQ35!#3=+U!#3=9iQ2oQ3jO3S3t!#3=/t!#3=?t!#3=+9!sA4!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6P!zk&!sA4!#3X%W!s[6!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&9!#3=-t!#3=2t!#3=t;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5!s:&S3u!#3=/!s=$S3v!#3=~!#3=WYO2S3wO3S3x!#3=66!#3=[!t#$y!#3=&6!#3=IZQ37!#3=+Z!#3=9oQ2oQ3pO3S3z!#3=/z!#3=?z!#3=+:!sA4!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6U!zr&!sA4!#3X%\!s[6!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&:!#3=-z!#3=2z!#3=t<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5!s:&S3{!#3=/!s=$S3|!#3=~!#3=W^O2S3}O3S3~!#3=68!#3=[^O2S40!#3=&8!#3=I_Q39!#3=+_!#3=9uQ2oQ3vO3S41!#3=-41!#3=>41!#3=+;!sA4!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6Z!zy&!sA4!#3X%a!s[6!#3='!sA6!#3=&!sA6!#3=&;!#3=,41!#3=141!#3=t=!|R$42O3S4!#3C0!s@&4O3S45!#3I/!s@&6O3S47!#3O/!s@&8O3S49!#3U/!s@&:O3S4;!#3[/!s@&<O3S4=!#3a/!s@&>O3S4?!#3g/!s@&@O3S4A!#3m/!s@&BO3S4C!#3s/!s@&DO3S4E!#3y/!s@&FO3S4G!#4#/!s@&HO3S4I!#4&/!s@&J!#4&~!#4&WdO2S4KO3S4L!#4&6:!#4&[!t#$M!#4&&:!#4&IeQ3;!#4&+e!#4&9{Q2oQ3|O3S4N!#4&/N!#4&?N!#4&+<!sA4!#4&'!sA6!#4&&!sA6!#4&&!sA6!#4&&!sA6!#4&&!sA6!#4&&!sA6!#4&&!sA6!#4&&!sA6_!{7&!sA4!#4E%g!s[6!#4&'!sA6!#4&&<!#4&-N!#4&2N!#4&t>O!#@A4!s:+!#3v,!s:+!#3p,!s:+!#3j,!s:+!#3d,!s:+!#3^,!s:+!#3X,!s:+!#3R,!s:+!#3L,!s:+!#3F,!s:+!#3@,!s:&S4O!#3=/!s=$S4P!#3=~!#3=WiO2S4QO3S4R!#3=6<!#3=[!t#$S!#3=&<!#3=IjQ3=!#3=+j!#3=8!#79$4JO3S4TO3S4U!{?-T!#3@4S4V!sG0!#3C'=!sD%W!se1!#3F&!sD&X!sD1!#3I&!sD&Y!sD1!#3L&!sD&Z!sD1!#3O&!sD&[!sD1!#3R&!sD&\!sD1!#3U&!sD&]!sD1!#3X&!sD&^!sD1!#3[&!sD&_!sD1!#3^&!sD&`!sD1e!{S&!sD&a!sD/f!#;v-!#3d-T!#3d+=!#3d-T!#3d&S4b!s:+!#3g'S4c!#3jk?!}#%dO3S4e!#3p/!s@&fO3S4g!#3v/!s@&hO3S4i!#3|/!s@&jO3S4k!#4&/!s@&lO3S4m!#40/!s@&nO3S4o!#46/!s@&pO3S4q!#4</!s@&rO3S4s!#4B/!s@&tO3S4u!#4H/!s@&vO3S4w!#4N/!s@&xO3S4y!#4T/!s@&zO3S4!#Mr0!s@&!#Mr:S4}O2S4~O2S50!#4`~!#4`<mO2S51O3S52!#4`51HO2S53!#4cY!t&$4!#4c%1H!#4cInQ3>!#4c+n!#4c9OQ2oQ4PO3S55!#@z-55!#@z>55!#4]+>!sA4!#4Z'!sA6!#4W&!sA6!#4T&!sA6!#4Q&!sA6!#4N&!sA6!#4K&!sA6!#4H&!sA6!#4E&!sA6!#4B&!sA6!#4?&!sA6j!{E&!sA4f!#<v-!#4<&55!#@z155!#@zt@O!#@z4!s:+!#4&,!s:+!#3|,!s:+!#3v,!s:+!#3p,!s:+!#3j,!s:+!#3d,!s:+!#3^,!s:+!#3X,!s:+!#3R,!s:+!#3L,!s:+!#3F,!s:$!#@tag00V:S56Q!#=o$!#=T$!#=<$!#<|$!#<d$!#<L$!#<4$!#;t$!#;\$!#;D$!#;+$!#:l$!#:T0!y>,!#:r$57!sD1n!uA&!sD&8Q50O2S59O2S5:O2S5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2g00VUS5F!~s,4IQ2nQ4JQ!s;0GQ2jQ4H!s;1EQ2eQ4F!s;1CQ2_Q4D!s;1AQ2ZQ4B!s;1?Q2UQ4@!s;1=Q2PQ4>!s;1;Q2LQ4<!s;19Q2GQ4:!s;17Q2AQ48!s;15Q2<Q46!s;13Q27Q44!s;/!|7'uQ42g02cU!s@+O2!#9$$p-0!#9'@g00`eS5G!#906g00cSS5H!#9L8!#9c?fg00eiS5IQ1\!#99%g00gS!sZ7f3O6S5JO7S5KQ3HQ1W!#:jC!#:B$7O2S5LQ5IQ1a!t3&O8!#:H@i2?4__p!%3]$?!v<'yQ16Q1ef0!}&$2S5M!%;7&qf1!%2`$5N!%;A/:!s+$?f0Q16!%#~%CO2!s0$p,3HspO3S5O!#;+-S5Pg00lSS5Qg00m1S5RQ23Q5R!t9$qQ1ug00mPS5Sf0O!tS$T!%=M%3!|F$UO2i2@1n!u0$@S5V!xOJQ!xJ9Q!xE:5J!wAB\Q5Ig00n0S5W!wR-5O2S5XQ3BQ1>O1O3S5Y!wY'7S5Z!xFJ!#?k$aQ53O3S5[Q5IQ!t4%5XQ3CO3S5\!xWJ!xO2f1Q16f0!wl$O2S5]!w<&5N!%BF$5U!xM<Q1e!#@C$!xM3^!xM1_g00nSS5`Q3FQ4!t4$ag00o3S5b!#:d%!#^4$5cO6Q5QQ!xo'g010IS5dQ1{Q1uQ!xo&3!xW%g014MS5e!#<R$g013Mg013m!uM$MO2S5fg012!s6&Q2uQ12Q1FO1S5gO4Q1NQ5f!wV%h!t'%Q23O1S5i!#E$eg!}10!#DQE6Q1tQ1r!w1$!#D<<6!ub$uO2e!tre!yZ%!#F[+fO3S5j!u$PqQ1r!#G6%k!#FQ&eO2S5l!u>Eq!w:$iO2S5!$:z$v!sb&nO2eO7Q!xc,iO3eQ5aQ5cO6O9!~:c!#6FI!#6;$3N!|bW!#5z026O2S5o!|S7Q!#5^2p!{c/!vE&27Q!#5O+q!}E&!#5?$r!v'c!#4'O3N!#4'%sQ5IQ!#3uX!#3d+o!#3d>Q!#3H2tQ!#3C%4O2S5uQ!#3>%!#mb&5v!#3>0!yT&!vY,!#39%Q!#34&Q5h!sD$!~Jl!y@+!~JK3O!~JG27!~Ji!wy%!~<S3O!~<&wQ!~1I!vq$O2S5xQ!}~1!s?%3eQ5uQ5v!}~~!}~:T!}~f;O2S5y!}~Hz!}~7<!}~-{!}~0|!}~~!}~6T!}~&}!}~gy!}~P~!}~'6O2S60!}~'!#xH&61!}~9<!}~@<!}~oT!}~SU!}~H<!}~i}!}~YU!}~%62!}~K<!}~%63!}~3<!}~&60Q61!}~~!}~:Z!}~f@O2S64!}~G65!}~7A!}~,66!}~/67!}~~!}~6Z!}~%68!}~f64!}~O69!}~'8O2S6:!}~'!$'-&6;!}~9A!}~@A!}~oZ!}~S[!}~HA!}~h!wy&!}~T[!}~&<!}~KA!}~&=!}~3A!}~':Q6;!}~~!}~:`!}~fFO2S6>!}~H?!}~7G!}~-@!}~0A!}~~!}~6`!}~&B!}~g>!}~PC!}~':O2S6D!}~'!$5l&6E!}~9G!}~@G!}~o`!}~Sa!}~HG!}~iB!}~Ya!}~&F!}~KG!}~&G!}~3G!}~'DQ6E!}~~!}~:f!}~fKO2S6H!}~HI!}~7L!}~-J!}~0K!}~~!}~6f!}~&L!}~gH!}~PM!}~'<O2S6N!}~'!$@R&6O!}~9L!}~@L!}~of!}~Sg!}~HL!}~iL!}~Yg!}~&P!}~KL!}~&Q!}~3L!}~'NQ6O!}~~!}~:l!}~fOO2S6R!}~HS!}~7P!}~-T!}~0U!}~~!}~6l!}~&V!}~gR!}~PW!}~'>O2S6X!}~'!$K8&6Y!}~9P!}~@P!}~ol!}~Sm!}~HP!}~iV!}~Ym!}~&Z!}~KP!}~&[!}~3P!}~'XQ6Y!}~~!}~:r!}~fTO2S6\!}~H]!}~7U!}~-^!}~0_!}~~!}~6r!}~&`!}~g\!}~Pa!}~'@O2S6b!}~'!$Uv&6c!}~9U!}~@U!}~or!}~Ss!}~HU!}~i`!}~Ys!}~&d!}~KU!}~&e!}~3U!}~'bQ6!#s~~!#s~9x!}~fYO2S6f!}~Hg!}~7Z!}~-h!}~0i!}~~!}~6x!}~&j!}~gf!}~Pk!}~'BO2S6l!}~'!$`\&6m!}~9Z!}~@Z!}~ox!}~Sy!}~HZ!}~ij!}~Y!#mk$S6n!}~KZ!}~&o!}~3Z!}~'lQ6m!}~~!}~:~!}~f^O2S6p!}~Hq!}~7_!}~-r!}~0s!}~~!}~6~!}~&t!}~gp!}~Pu!}~'DO2S6v!}~'!$kB&6w!}~9_!}~@_!}~o~!}~R40!}~H_!}~it!}~X40!}~&x!}~K_!}~&y!}~3_!}~'vQ6w!}~~!}~94L!}~fdO2S6z!}~H{!}~7e!}~-|!}~0}!}~~!}~54L!}~&~!}~gz!}~O70!}~'FO2S71!}~'!$v$&72!}~9e!}~@e!}~n!y@+!}~LM!}~He!}~i~!}~Y!$]L%73!}~Ke!}~%74!}~3e!}~&71Q72!}~~!}~:R!}~f!uO$5!}~G76!}~7j!}~,77!}~/78!}~~!}~6R!}~%79!}~f75!}~P:!}~'!ym$;!}~'!%$f&7<!}~9j!}~@j!}~oR!}~SS!}~Hj!}~h!wy&!}~T!&i_$S7=!}~Kj!}~&>!}~3j!}~';Q7<!}~~!}~952!}~fmO2S7?!}~H@!}~7n!}~-A!}~0B!}~~!}~552!}~&C!}~g?!}~PD!}~'JO2S7E!}~'!%3L&7F!}~9n!}~@n!}~n!y@+!}~K54!}~Hn!}~iC!}~X5!$6k$S7G!}~Kn!}~&H!}~3n!}~'EQ7F!}~$56Q4VQ5Eg0174S7IQ2sQ4I!$r`2!$g?%!sE&G!sE5jQ4H!sE'E!sE5eQ4F!sE'C!sE5_Q4D!sE'A!sE5ZQ4B!sE'?!sE5UQ4@!sE'=!sE5PQ4>!sE';!sE5LQ4<!sE'9!sE5GQ4:!sE'7!sE5AQ48!sE'!$v63!$hK%!sE&3!sE57Q44!sE%!$hO%!sH3!$h_&dg!$hv&1Sp,1p!sF$p,3HscO5!#4,b!$heU!$gS%!#4'&Q5JO7!#7xN!$|22tO2O3S7J!#4{V!$hC%7!$hC&!#8D/tO2S7K!#536!$bq%q!$va&2!$hG%1Sp,2HSO3!|g47Q2uO2eS7L!w8y!$gXC!vS13@!vS%MQ5IQ!$gK,!#9CN7J!ss&5g!ss%N!#9K\!$gB%!%$H$3@O2S7O!$gM%!#9d&K!t6$S7P!#9g9f0Q1I!wI?qQ2!$eQ$2!#9g$Q!so$eS7RQ5P!xg'!wk%!$#[-VQ5_Q16Q5m!sV'T!$aY&!#:N-g018kS7UQ16Q7Q!so$S7V!s_$T!xj$!#>2&!#8Y,!xn4g019E!s>$QQ1Mf2O2f!s:$c!wP$O4S7W!y6Bg01:AS7X!}MU!'%{%!&wP%2S7Y!}]1!#:<@!y_$!'%x$7YQ1f!%-2'O7S7!#@2+!tgW!yn%!z2&YQ1`O3S7[!teH!s[&[Q53O3Q5IQ!#3++!z^Di2A4__x!w|%!&G`$MQ!xN$f1f0!zV%7OQ1sf1Q1e!$~1$S7\!sI%Q7PQ1qf2!$te$7]!{,,]!#Ak$7KO2!{+6A!#=1%!{-%9Hdisj_spSO3S7!#B-/Q7UQ!yu&m!yu&!$i0+=Q7LQ7RQ5p!#4&&7!zw$_!zo-rQ5t!se$x!{='`!$^p&S7a!#Bh/!{;+27O2S7b!s]$q!{;LQ!zsDQ!y8q3MO3S7c!y8Oc!y8W!y01!xh326O2S7d!xh,d!xhAQ!xO6!w1%x!xO,!$cY%!xO+z!xO'<!x1$e!w~-|Q5~Q16Q63!xO'f!$YA&S7g!xO:<O2S7h!tD${!xO~!xOc!{v$i!xOOi!xOv;O2S7j!xO,j!xOUh!wh&!xO'!$^&&!xO'65!xO'A!x1$k!w~,67Q69!se$=!xO'l!$Sj&S7m!xO:AO2S7n!s]$6!xO~!xOcYO3S7o!xOOo!xOv@O2S7p!xO,p!xOU!w1%=!xO,!$XS%!xO+?!xO'G!x1$!#w=,6AQ6C!se$G!xO'r!$N;&S7s!xO:GO2S7t!s]$@!xO~!xOc_O3S7u!xOOu!xOvFO2S7v!xO,v!xOU!w1%G!xO,!$R|%!xO+!'J$&2L!x1$w!xO-KQ6M!se$!#Ea'x!$Hd&S7y!xO:LO2S7z!s]$J!xO~!xOceO3S7{!xOO{!xOvKO2S7|!xO,|!xOU!w1%Q!xO,!$MM%!xO+S!xO'P!x1$}!xO-UQ6W!se$[!xO'~!$C5&S80!xO:PO2S81!s]$T!xO~!xOckO3S82!xON82!xOvOO2S83!xO+83!xOT!w1&[!xO,!$Gv%!xO+]!xO'!x1$84!xO-_Q6a!se$e!xO&85!$=^&S86!xO:UO2S87!s]$^!xO~!xOcqO3S88!xOO8!xOvTO2S89!xO,9!xOU!w1%e!xO,!$BG%!xO+g!xO'Z!x1$:!xO-iQ6k!se$o!xO';!$8/&S8<!xO:ZO2S8=!s]$h!xO~!xOcwO3S8>!xOO>!xOvYO2S8?!xO,?!xOU!w1%o!xO,!$<p%!xO+q!xO'_!x1$!#qZ,6sQ6u!se$y!xO'A!$2X&S8B!xO:_O2S8!#Bz$r!xO~!xOc}O3S8D!xOOD!xOv^O2S8E!xO,E!xOU!w1%y!xO,!$7A%!xO+{!xO'e!x1$F!xO-}Q70!t^$4!xO'G!$,%&S8H!xO:eO2S8I!tD$|!xO~!xOb4KO3S8J!xOOJ!xOvdO2S8K!xO,K!xOUI!wh&!xO'!$1j&!xO'76!xO'j!x1$L!w~,78Q7:!se$>!xO'M!$#R&S8N!xO:jO2S8O!s4$7!xO~!xOcQO3S8P!xOOP!xOviO2S8Q!xO,Q!xOU!w1%>!xO,!$+;%!xO+@!xO'n!x1$R!xO-BQ7D!se$H!xO%!#yx&S8S!xL:nO2S8T!s4$A!xL~!xLb51O3S8U!xLOU!xLvmO2S8V!xL,V!xLU!w1%H!xL,!#~a%=Q56Q4WQ5!#}8'I!&#W/!#~Y2!sB1!#~V0!sB1!#~S0!sB1!#~P0!sB1!#~M0!sB1!#~J0!sB1!#~G0!sB1!#~D0!sB1!#~A0!sB1!#~>0!sB1!#~;0!sB17Q44g015aS8W!#~=+!sJ05PQ5_O7Q7SQ7TQ7_Q!#lA75m!#lA$8X!s4$qQ1!|99!#zC<!{lW!%Zl$!%Q<,!sS@s!|A$!%g@'!$-wE!uR&kQ3O!{;%5wQ1r!{3&!$-|;7UQ!u}&x!u}&!#k5/!vf%eQ!#jX75m!#jX$8Y!s4${!vf~!vf5T!vfI}!vf^U!vf%62!vfJ!u}$63!vf+!#iL,!vf%kQ!#ho75m!#ho$8Z!sg$6!vf~!vf5Z!vfH!%AE$!vfZ[!vf&<!vfJ!u}%=!vf,!#gc+!vf%qQ!#g-75m!#g-$8[!sg$@!vf~!vf5`!vfIB!vf^a!vf&F!vfJ!u}%G!vf,!#ez+!vf%wQ!#eE75m!#eE$8\!sg$J!vf~!vf5f!vfIL!vf^g!vf&P!vfJ!u}%Q!vf,!#d9+!vf%}Q!#c\75m!#c\%]!sg$T!vf~!vf5l!vfIV!vf^m!vf&Z!vfJ!u}%[!vf,!#bP+!vf$84Q!#as75m!#as%^!sg$^!vf~!vf5r!vfI`!vf^s!vf&d!vfJ!u}%e!vf,!#`g+!vf%:Q!#`275m!#`2%_!sg$h!vf~!vf5x!vfIj!vf^y!vf&n!vfJ!u}%o!vf,!#^~+!vf%@Q!#^I75m!#^I%`!sg$r!vf~!vf5~!vfIt!vf]4!$7L%6x!vfJ!u}%y!vf,!#]=+!vf%FQ!#\`75m!#\`%!#mb$|!vf~!vf4!$gl,!vf@~!vf^M!vf%73!vfJ!u}$74!vf+!#[T,!vf%LQ!#Zw75m!#Zw%b!sg$7!vf~!vf5R!vfH!$_5$!vfZS!vf&=!vfJ!u}%>!vf,!#Yk+!vf%RQ!#Y975m!#Y9%c!sg$A!vf~!vf45!#yIH!$Wu$!vfY54!vf&G!vfJ!u}%H!vf,!#X,/XQ5C!#X,+!&X@-!$W`3!sB0!$W]1!sB0!$WZ1!sB0!$WW1!sB0!$WT1!sB0!$WQ1!sB0!$WN1!sB0!$WK1!sB0!$WH1!sB0!$WE1!sB0<Q46Q8W!#X,%!sB05pQ5tO7Q7_Q7`!#Sy<x!#Sy%d!s4${Q27!za~!za+sQ!#SyR!&0f+!zaMw!#Sy-3O!zaG!u}$63!u}&!#Sy/!vf%!#Sy:x!#Sy%e!sg$6!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%=!vf,!#Sy+!vf%!#Sy:x!#Sy%f!sg$@!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%G!vf,!#Sy+!vf%!#Sy:x!#Sy%g!sg$J!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%Q!vf,!#Sy+!vf%!#Sy:x!#Sy%!$J@$T!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%[!vf,!#Sy+!vf$!#Sy;x!#Sy%i!sg$^!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%e!vf,!#Sy+!vf%!#Sy:x!#Sy%j!sg$h!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%o!vf,!#Sy+!vf%!#Sy:x!#Sy%!$9L$r!vf~!vf5!#SyN!vfY!#Sy,!vfI!u}%y!vf,!#Sy+!vf%!#Sy:x!#Sy%l!sg$|!vf~!vf4!#SyO!vfZ!#Sy+!vfI!u}$74!vf+!#Sy,!vf%!#Sy:x!#Sy%m!sg$7!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%>!vf,!#Sy+!vf%!#Sy:x!#Sy%nQ!$-4%!vf~!vf2!#SyO!vfY!#Sy,!vfI!u}%H!vf,!#Sy/YQ5B!#Sy,!'+u,!#Sy3!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0AQ48!#S]&5!sB15zQ5~O7Q7eQ7f!#Ou;63!#Ou%o!s4$6Q2<!zE~!zE+!#S0$!#OuOT!zET62!#Ou/U!zEG!u}%=!u}&!#Ou/!vf%!#Ou963!#Ou%p!s4$@!vf~!vf5!#OuO!vfY!#Ou,!vfH!u}%G!vf,!#Ou+!vf%!#Ou963!#Ou%q!s4$J!vf~!vf5!#OuO!vfY!#Ou,!vfH!u}%Q!vf,!#Ou+!vf%!#Ou963!#Ou%r!s4$T!vf~!vf5!#OuO!vfY!#Ou,!vfH!u}%[!vf,!#Ou+!vf$!#Ou:63!#Ou%s!s4$^!vf~!vf5!#OuO!vfY!#Ou,!vfH!u}%e!vf,!#Ou+!vf%!#Ou963!#Ou%!$oe$h!vf~!vf5!#OuO!vfY!#Ou,!vfH!u}%o!vf,!#Ou+!vf%!#Ou963!#Ou%!$\r$r!vf~!vf5!#OuO!vfX!#Ou-!vfH!$_q&!vf+!#Ou+!vf%!#Ou963!#Ou%v!s4$|!vf~!vf4!#OuP!vfY!#Ou,!vfH!u}$74!vf+!#Ou,!vf%!#Ou963!#Ou%wQ!#Ou%!vf~!vf3!#OuO!vfY!#Ou,!vfH!u}%>!vf,!#Ou+!vf%!#Ou963!#Ou%xQ!#Ou%!vf~!vf2!#OuP!vfX!#Ou-!vfH!u}%H!vf,!#Ou/ZQ5A!#Ou,!'UN,!#Ou3!sB0!#Ou1!sB0!#Ou1!sB0!#Ou1!sB0!#Ou1!sB0!#Ou1!sB0!#Ou1!sB0!#Ou1!sB0GQ4:!#OY&7!sB165Q69O7Q7kQ7l!#Kq<=!#Kq%y!s4$@Q2A!z%~!z%'!#O+%!#KqOZ!z%U<!#Kq/[!z%G!u}%G!u}&!#Kq/!vf%!#Kq:=!#Kq%!%0&'!vf~!vf3!#KqO!vfY!#Kq,!vfH!%-v'!vf'!#Kq+!vf%!#Kq:=!#Kq%{!s4$T!vf~!vf5!#KqO!vfY!#Kq,!vfH!u}%[!vf,!#Kq+!vf$!#Kq;=!#Kq%|!s4$^!vf~!vf5!#KqO!vfY!#Kq,!vfH!u}%e!vf,!#Kq+!vf%!#Kq:=!#Kq%}!s4$h!vf~!vf5!#KqO!vfY!#Kq,!vfH!u}%o!vf,!#Kq+!vf%!#Kq:=!#Kq%!%O|$r!vf~!vf5!#KqO!vfX!#Kq-!vfH!u}%y!vf,!#Kq+!vf%!#Kq:=!#Kq$90!s4$|!vf~!vf4!#KqP!vfY!#Kq,!vfG9!%&{&!vf'!#Kq,!vf%!#Kq:=!#Kq$91Q!#Kq%!vf~!vf3!#KqO!vfY!#Kq,!vfH!u}%>!vf,!#Kq+!vf%!#Kq:=!#Kq$9!t=%A!vf~!vf4!#KqP!vfX!#Kq-!vfH!sT%H!vf,!#Kq/[Q5@!#Kq,!'y{,!#Kq3!sB0!#Kq1!sB0!#Kq1!sB0!#Kq1!sB0!#Kq1!sB0!#Kq1!sB0!#Kq1!sB0LQ4<!#KU&9!sB16?Q6CO7Q7qQ7r!#Gm<G!#Gm$93!s4$JQ2G!ye~!ye+B!#GmT`!yeUF!#Gm/a!yeG!u}%!%YO$!#Gm1!vf%!#Gm:G!#Gm$94!s4$T!vf~!vf5!#GmO!vfY!#Gm,!vfH!u}%[!vf,!#Gm+!vf$!#Gm;G!#Gm$95!s4$^!vf~!vf5!#GmO!vfY!#Gm,!vfH!u}%e!vf,!#Gm+!vf%!#Gm:G!#Gm$96!s4$h!vf~!vf5!#GmO!vfY!#Gm,!vfH!u}%o!vf,!#Gm+!vf%!#Gm:G!#Gm$9!%Pd$r!vf~!vf5!#GmO!vfX!#Gm-!vfH!u}%y!vf,!#Gm+!vf%!#Gm:G!#Gm%8!s4$|!vf~!vf4!#GmP!vfY!#Gm,!vfH!u}$74!vf+!#Gm,!vf%!#Gm:G!#Gm%9Q!#Gm%!vf~!vf3!#GmO!vfY!#Gm,!vfH!u}%>!vf,!#Gm+!vf%!#Gm:G!#Gm%!%Jj$A!vf~!vf4!#GmP!vfX!#Gm-!vfH!u}%H!vf,!#Gm/\Q5?!#Gm,!+BL,!#Gm3!sB0!#Gm1!sB0!#Gm1!sB0!#Gm1!sB0!#Gm1!sB0!#Gm1!sB0PQ4>!#GQ&;!sB16IQ6MO7Q7wQ7x!#Ci<!%ks%9;!s4$TQ2L!yI~!yI+L!#CiTf!yIUP!#Ci/g!yIG!u}%[!u}&!#Ci/!vf$!#Ci;!%j2%9<!s4$^!vf~!vf5!#CiO!vfY!#Ci,!vfH!u}%e!vf,!#Ci+!vf%!#Ci:!%hI%9!%hI'!vf~!vf3!#CiO!vfY!#Ci,!vfH!%g='!vf'!#Ci+!vf%!#Ci:!%f`%9>!s4$r!vf~!vf5!#CiO!vfX!#Ci-!vfH!u}%y!vf,!#Ci+!vf%!#Ci:!%dw%9?!s4$|!vf~!vf4!#CiP!vfY!#Ci,!vfH!u}$74!vf+!#Ci,!vf%!#Ci:!%c6%9@Q!#Ci%!vf~!vf3!#CiO!vfY!#Ci,!vfH!u}%>!vf,!#Ci+!vf%!#Ci:!%aP%9AQ!#Ci%!vf~!vf2!#CiP!vfX!#Ci-!vfH!u}%H!vf,!#Ci/]Q5>!#Ci,!+^q,!#Ci3!sB0!#Ci1!sB0!#Ci1!sB0!#Ci1!sB0!#Ci1!sB0UQ4@!#CM&=!sB16SQ6WO7Q7}Q7~!#?e<[!#?e%B!s4$^Q2P!y,~!y,+V!#?eTl!y,UZ!#?e/m!y,G!u}%e!u}&!#?e/!vf%!#?e:[!#?e%!%wT$h!vf~!vf5!#?eO!vfY!#?e,!vfH!u}%o!vf,!#?e+!vf%!#?e:[!#?e%D!s4$r!vf~!vf5!#?eO!vfX!#?e-!vfH!u}%y!vf,!#?e+!vf%!#?e:[!#?e%E!s4$|!vf~!vf4!#?eP!vfY!#?e,!vfH!u}$74!vf+!#?e,!vf%!#?e:[!#?e%FQ!#?e%!vf~!vf3!#?eO!vfY!#?e,!vfH!u}%>!vf,!#?e+!vf%!#?e:[!#?e%GQ!#?e%!vf~!vf2!#?eP!vfX!#?e-!vfH!u}%H!vf,!#?e/^Q5=!#?e,!+w:,!#?e3!sB0!#?e1!sB0!#?e1!sB0!#?e1!sB0ZQ4B!#?I&?!sB16]Q6aO7Q84Q85!#;a<e!#;a%H!s4$hQ2U!xi~!xi+`!#;aTr!xiUd!#;a/s!xiG!u}%o!u}&!#;a-!vf&!#;a:e!#;a%!&6Y$r!vf~!vf5!#;aO!vfX!#;a-!vfH!u}%y!vf,!#;a'!vf&!#;a:e!#;a%J!s4$|!vf~!vf4!#;aP!vfY!#;a,!vfH!u}$74!vf+!#;a+!vf&!#;a:e!#;a%KQ!#;a%!vf~!vf3!#;aO!vfY!#;a,!vfH!u}%>!vf,!#;a'!vf&!#;a:e!#;a%LQ!#;a%!vf~!vf2!#;aP!vfX!#;a-!vfH!u}%H!vf,!#;a/_Q5<!#;a,!,3W,!#;a3!sB0!#;a1!sB0!#;a1!sB0_Q4D!#;E&A!sB16gQ6kO7Q8:Q8;!#7]<o!#7]%!&c4$rQ2Z!xM~!xM+j!#7]Tx!xMUn!#7]/y!xMG!u}%y!u}&!#7]/!vf%!#7]:o!#7]%NQ!#7]%!vf~!vf2!#7]P!vfY!#7],!vfH!u}$74!vf+!#7],!vf%!#7]:o!#7]%!&I7'!vf~!vf3!#7]O!vfY!#7],!vfH!&H''Z!#7]3!vf%!#7]:o!#7]%PQ!#7]%!vf~!vf2!#7]P!vfX!#7]-!vfH!u}%H!vf,!#7]/`Q5;!#7],!,Cp,!#7]3!sB0!#7]1!sB0eQ4F!#7A&C!sB16qQ6uO7Q8@Q8A!#3Y<y!#3Y%Q!#3Y&_!x1~!x1+t!#3YT~!x1Ux!#3Y-40!x1GQ!#3Y&_!#3Y3!vf%!#3Y:y!#3Y%R!#3Y&!vf~!vf3!#3YO!vfY!#3Y+!vfIR!#3Y&_!#3Y3!vf%!#3Y:y!#3Y%S!#3Y&!vf~!vf2!#3YP!vfX!#3Y,!vfIS!#3Y&_!#3Y6aQ5:!#3Y,!,P,,!#3Y3!sB0jQ4H!#3=&E!sB16{Q70O7Q8FQ8G!{U<74!{U&T!{U'e!wm~!wm+~!{UT!'ue+!wmL73!{U0M!wmGT!{U'e!{U4!vf%!{U:74!{U&U!{U'!vf~!vf2!{UP!vfY!{U/!vfHU!{U'e!{U657Q59!{U-!,Dh,!{U&!{9&G!sB176Q7:O7!{3$M!wQ=>!wQ&V!wQ'j!wQ~!wQ'!'j=%!wQPR!wQU=!wQ0S!wQGV!wQ'j!wQ78Q50!w5'IQ!,Hu-Q7@Q7DO7Q56Q4bQ4~g01:eS9WQ4I!'dh%2oQ4JQ9WQ4G!s8'kQ4H!s8$E!s8'fQ4F!s8$C!s8'`Q4D!s8$A!s8'[Q4B!s8$?!s8'VQ4@!s8$=!s8'QQ4>!s8$;!s8'MQ4<!s8$9!s8'HQ4:!s8$7!s8'BQ48!s8$!,QN%Q2=Q46!s8$3!s8'8Q44Q9W!&^~&!s;$1~Q42p,7Hmap_spO6!s$;!v=$cQ4}!sz$I!'Zh%!v9/!s9+!v:,!s9+!v;,!s9+!v<,!s9+!v=,!s9+!v>,!s9+!v?,!s9+!v@,!s9+!vA,!s9+!vB,!s9+!vC,!s9+!vD0!s<'!vE&6!vE$S!vD>3DQ3Jg01<6S9XQ4|Q4{Q2of1Q9XQ4zQ4yQ2k!s4&xQ4wQ2f!s4&vQ4uQ2`!s4&tQ4sQ2[!s4&rQ4qQ2V!s4&pQ4oQ2Q!s4&nQ4mQ2M!s4&lQ4kQ2H!s4&jQ4iQ2B!s4&hQ4gQ2=!s4&fQ4eQ28!s4&d!y''~f1f0O5!s$;i2B2Hx!}e$B!s+$=O4!s$CQ3>f0O6i2C1H!}f$CQ3=f0O6!s3';!s3/9!s3/7!s3/5!s3/3!s3/1!s3-2~!s3/|!s3/z!s3/x!s3-1w!s3,g004Rg02f?f0O1!'gE+f0O3ei2D2sv!uo$Do").
Qed.

Lemma ds6u_final : forall m' ms', agree_out LF mem m' -> cell s6u_segs m' (S + 176) 4 ms' ->
  ds6u_scalars m' S p (set_match_start ds ms').
Proof using HPV HS Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hsc Hstr Hwm.
  intros m' ms' Hag Hc. unfold ds6u_scalars, ds6u_SIZE in *.
  refine (fields_agree_field s6u_segs LF mem m' S ds6u_layout (ds6u_vals ds p S) ds6u_SIZE 28 176 4%nat ms'
           Hsc eq_refl ltac:(vm_compute; reflexivity) ds6u_layout_within Hag _ Hc ltac:(lia)
           ltac:(unfold ds6u_SIZE; lia)).
  unfold LF, ds6u_SIZE. cbn [in_franges]. intros x Hx HxS. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition lmatch_clob : list reg :=
  [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

(* lm_visited starts with cur, whatever the fuel *)
Lemma lm_visited_hd : forall s cur, exists l, lm_visited s cur = cur :: l.
Proof using .
  intros s cur. unfold lm_visited. cbv zeta.
  match goal with |- exists l, lm_curs ?n _ _ _ _ _ _ _ _ = _ => destruct n; eexists; reflexivity end.
Qed.

Theorem longest_match_correct : forall regs cur,
  reg_get regs 1 = ra -> reg_get regs 2 = zw sp -> reg_get regs 10 = zw S -> reg_get regs 11 = zw cur ->
  0 <= (if ds_good_match ds <=? ds_prev_length ds
        then Z.shiftr (ds_max_chain_length ds) 2 else ds_max_chain_length ds) ->
  1 <= cur < 2 ^ 31 ->
  Forall (fun c => 0 <= c < strstart) (lm_visited ds cur) ->
  exists regs' mem',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_longest_match) : word) mem s6u_rom) (mkst regs' ra mem' s6u_rom)
    /\ reg_get regs' 10 = zw (snd (longest_match ds cur))
    /\ reg_get regs' 2 = zw sp
    /\ reg_get regs' 8 = reg_get regs 8 /\ reg_get regs' 9 = reg_get regs 9
    /\ reg_get regs' 18 = reg_get regs 18 /\ reg_get regs' 19 = reg_get regs 19
    /\ reg_get regs' 20 = reg_get regs 20 /\ reg_get regs' 21 = reg_get regs 21
    /\ reg_get regs' 22 = reg_get regs 22 /\ reg_get regs' 23 = reg_get regs 23
    /\ reg_get regs' 24 = reg_get regs 24 /\ reg_get regs' 25 = reg_get regs 25
    /\ reg_get regs' 26 = reg_get regs 26 /\ reg_get regs' 27 = reg_get regs 27
    /\ (forall r : reg, reg_in r lmatch_clob = false -> getr regs' r = getr regs r)
    /\ ds6u_scalars mem' S p (fst (longest_match ds cur))
    /\ agree_out [(sp - 112, 112); (S + 176, 4)] mem mem'
    /\ (forall x, mem x <> None -> mem' x <> None).
Proof using HPV HPV2 HS HS8 HW Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hmap_S Hmap_sp Hnice Hpl Hprev Hret Hsc Hsp Hstr Hwin Hwm Hwsz pb_get wb_get wb_neI.
  intros regs cur H1 H2 H10 H11 Hch1 Hcur Hvis.
  change (getr regs 1 = ra) in H1. change (getr regs 2 = zw sp) in H2.
  change (getr regs 10 = zw S) in H10. change (getr regs 11 = zw cur) in H11.
  assert (Hst1 : 1 <= strstart).
  { destruct (lm_visited_hd ds cur) as [lv Elv]. pose proof Hvis as Hv. rewrite Elv in Hv.
    apply Forall_inv in Hv. cbn beta in Hv. lia. }
  destruct (prologue_step regs cur H10 H11 H2 ltac:(lia) Hst1)
    as (R1 & Hms1 & A12 & A13 & A14 & A15 & A16 & A17 & A5 & A6 & A7 & A28 & A29 & A30 & A31 & A8 & A9
        & A19 & A20 & A2 & Hfr1).
  pose proof (LINV_init (sv_of regs)) as HI1.
  unfold lm_visited, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL in Hvis. cbv zeta in Hvis.
  replace (ds_w_size ds - (258 + 3 + 1)) with (ds_w_size ds - 262) in Hvis by lia.
  unfold longest_match, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL. cbv zeta.
  replace (ds_w_size ds - (258 + 3 + 1)) with (ds_w_size ds - 262) by lia.
  set (chain := if ds_good_match ds <=? ds_prev_length ds
                then Z.shiftr (ds_max_chain_length ds) 2 else ds_max_chain_length ds) in *.
  set (nice := if ds_lookahead ds <? ds_nice_match ds then ds_lookahead ds else ds_nice_match ds) in *.
  set (limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0) in *.
  assert (Hchain' : 0 <= chain < 2 ^ 31).
  { subst chain. destruct (ds_good_match ds <=? ds_prev_length ds); [|lia].
    rewrite Z.shiftr_div_pow2 in * by lia. split; [exact Hch1|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hnice' : 0 <= nice <= 258) by (subst nice; destruct (Z.ltb_spec (ds_lookahead ds) (ds_nice_match ds)); lia).
  assert (Hlim' : 0 <= limit < 2 ^ 31) by (subst limit; destruct (Z.ltb_spec (ds_w_size ds - 262) strstart); lia).
  pose proof (Hwb (strstart + ds_prev_length ds) ltac:(lia)) as Hse.
  pose proof (Hwb (strstart + ds_prev_length ds - 1) ltac:(lia)) as Hse1.
  pose proof (chain_loop (lm_fuel chain) R1 _ (ds_match_start ds) _ cur (ds_prev_length ds) chain
                (arr_get w (strstart + ds_prev_length ds)) (arr_get w (strstart + ds_prev_length ds - 1))
                nice limit HI1
                ltac:(via1 Hfr1 H10) ltac:(via1 Hfr1 H11) A12 ltac:(rewrite szwrap32_small by lia; exact A28) A13 A14 A5 A20 A19 A7 A6 A17 A16 A15 A29 A30 A31 A8 A9
                ltac:(lia) Hpl ltac:(lia) Hse Hse1 Hnice' Hlim' (lm_fuel_ge chain ltac:(lia))) as HL.
  rewrite (set_ms_self ds) in HL. specialize (HL Hvis).
  rewrite lm_trips_fuel.
  destruct (longest_match_loop (lm_fuel chain) ds cur chain (ds_prev_length ds) nice limit
              (arr_get w (strstart + ds_prev_length ds - 1)) (arr_get w (strstart + ds_prev_length ds)))
    as [s' best'].
  destruct HL as (R2 & m2 & ms2 & Hms2 & HI2 & Es' & B12 & Hb2 & Hfr2).
  assert (Hcl : 0 <= clampv best' < 2 ^ 31) by (unfold clampv; destruct (Z.leb_spec best' (ds_lookahead ds)); lia).
  destruct (exit_step R2 m2 ms2 (sv_of regs) (clampv best') HI2 (sv_of_ok regs)
              ltac:(unfold sv_of; cbn [v1]; rewrite H1; reflexivity) B12 ltac:(via1 Hfr2 A2) Hcl)
    as (R3 & Hms3 & C10 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27 & C2 & Hfr3).
  exists R3, m2. rewrite Es'. rewrite !sms_lookahead.
  split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]] |].
  split.
  { change (reg_get R3 10) with (getr R3 10). rewrite C10. unfold clampv.
    destruct (best' <=? ds_lookahead ds); reflexivity. }
  split; [exact C2|].
  unfold sv_of in C8, C9, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27;
    cbn [v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27] in C8, C9, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27.
  rewrite zw_u in C8, C9, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27.
  split; [exact C8|]. split; [exact C9|]. split; [exact C18|]. split; [exact C19|].
  split; [exact C20|]. split; [exact C21|]. split; [exact C22|]. split; [exact C23|].
  split; [exact C24|]. split; [exact C25|]. split; [exact C26|]. split; [exact C27|].
  split.
  { intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
    rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity. }
  destruct HI2 as (Hag2 & Hcms2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hgr2).
  split.
  { replace (fst (if best' <=? ds_lookahead ds then (set_match_start ds ms2, best')
                  else (set_match_start ds ms2, ds_lookahead ds))) with (set_match_start ds ms2)
      by (destruct (best' <=? ds_lookahead ds); reflexivity).
    apply ds6u_final; assumption. }
  split; [exact Hag2 | exact Hgr2].
Qed.

End Walk.

(* [comment removed for export] *)
End FXG.
