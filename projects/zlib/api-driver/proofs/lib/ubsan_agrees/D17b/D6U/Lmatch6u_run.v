                                                  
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*      step 3, text-local per     ;               for                every Section proof pinned by its suggested Proof using *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Lmatch6u_run () := KReplay.lz_vm "#$_RI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3D6U<Lmatch6u_run5svals00C<!sxk3FXG4Walk4LINV!u`25Logic3and00C9!tAU2E16MemRel9!s7$_out!u1v2LF!tla4cellC!wl_6Segs6u8s6u_segsC56Stdlib6ZArith6BinInt1Z3add!zv>Z!zQI1K!zQ;3nat!sj/!sE71!tl=subC!zll2v1!sso8!sso9!ssm3v18!stp!tjp20!stp1!stp2!stp3!stp4!stp5!stp6!stp7!#6<`6mapped!ta`4DS6u9ds6u_SIZEC!#9~7not!#:?72eq!#>K-!#=;92C8!toU7CatExec6wbytes!vGZ:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tP$K!#=8;1!x4a@!s7$_out_!ub&!#8s:>pow_pos_nonneg!sN<2lt!#;0?!#9}<2le!#:A<pow!xt84True00!s_<:pow!u%'4!sJ&9micromega9SatDivModCZ_mod!sP&!uZC6modulo!wAZ8DSLayout6p_prevK!uN=!#>0<4list01I!uJ5:ZM!s1';!u-%!ti$!#F,-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#D7<!v>%!uvG!t5F3!wl<8B!sm&C!z]@CZ!sT$Checker_soundK!#89:1!xc=bool!#8Y=!sF%1!tZA=!tZ0C!{S<4find!#:G78eq_ind_rI!#HU?!#4Y<6of_nat!w?E7C!#;<;length!#;:^D!si%_!#9v/!#9[`;sub_frang!spcA!sp-_later!xd=prod!#6?C2I!sfA!#R_a@!t~/here!sua?cell_write_sam!stb@!st-other!z8E4!#Bh8or!#94A3!sD@!#4>F6!uba=!#F+$!#@s&!|-WStoreOk<!si%_grows!#C[:5Riscv7Prelude5bvmap!tCW8PropExec4getrK!#^[C1C!sI@4BvWf!#@Db8p_window!#IqV8ZlibSpec6zmodel<DeflateState;ds_strstart!#5|;8ltb_spec!}p<8BoolSpec!#6j=3ltb!#Jt9x00I!wqV6CatSim6msteps00!x]amkst!#]1f7s6u_rom!xcZ9!#L1$Tac6reg_in!#<SA!#?`,5Lists7ListDef6Forall02I!}}Z!tW%8sideco!#bx^!so'c_denot!v7d3mkE!#<~;3app!wAeNoVals!txeF0'K!wEj1K!#5P?5Instr;branch_!sX$2!tIZ!#SL,4expr0;!sok<!sok4!sok1!sok3!sok2!xVT!y0U4!#YVd6szwrap!#MXH!#W$<9mod_small!spI5!#43]Aux>!u+%32!tB'!#3L&!#Y,53!vCe2ed!#BGE7!#;]75False!#6t_!ug,64!ug3!#8{81!#82`9scs!#83i=!t`%_of_rev!sud7pins_okI!}\j0!#Bif6ZIface7arr_len!#Cds9ds!#Dg%K!#T8?!#]K/2!}?D5Psatz06!sOK2!tLN1!}'fv!yEe8vb_go!#>A\!t]-3vf1!t^ef!t^a!sp-rg!sp%!#DE`6region!#4M[!t_,;symex!#\y$!$$Bu3lmX!#3DdNoReads!#CR`9sym_state01!wDbsentry00I!t_k!#ISa3run!xxe!uK$!t_%!$1_=N00!#Sz@;bv_unsigned!sPA5bv_eq!uqa7regs_ok!sla6s_reg!~=e7changed!soesr_pins!uMa5sr_id!v9binv!v~d4s_pc!sia9mem!#@k_!v2+_log!#k<9x01!#ia;tra!wVc6sr_getC3!{|%7tactics<f_equal_hel!#SDd:!#W_$_sub!uB86!#k}$!sB89False!sE$!#ADr<ds_lookahea!#9`v8LINV_wi!#5_Z!#df%5cells!utg;!tu%Model2wb!sys8wb_rang!$#%=leb!w/v6clampv!#HPrge!#d1>e!#d1$!#tU'!sH&:!s,%_dec;Z_lt_le_d!#dX36Specif7sum!#v8&!#T`Q6!#7wd!#D#%!#@R`!#C~&!#P7a7flat_ok!#`U<sn!#9,bsok!t0@fst!$2@J>!w]$!sE+8store!#:2\!w[,>!#F{%!sv'!#M?4;ZifyClasses;rew_iff_rev!#V22Peano2le!$'P7!sk/5mkrel!{P34Znat5Nat2Z6inj_le!smB7!tZ&!sMB9and_morph!#:u8!uD%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v@Eapp!#~s<to_nat!|Vb!#I8%!#b^k8!sok=!#i#j3!sok5!uQk>!xB<4lxor!z`85proj2!x{=ltb_g!#~Ua=!#z~$read_at!#tu_3rdn!$B@C1!$@hR!tn%le_to_Z!v&<7add_0_r!#C@s>ds_match_!#zG$!w3`>!s7$_out!#4#$!$G4c@ds6u!tn0!#A%t5m_pro".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac szw_small :=
  repeat match goal with
  | |- context [szwrap 32 ?a] =>
      lazymatch a with context [szwrap _ _] => fail | _ => rewrite (szwrap32_small a) by lia end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
  ltac2:(KReplay.run1z (kr_t_Lmatch6u_run ()) [] "#&W~p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<pB1000g002]S1=g003;Q!s-$4MS1>f3f2f1O3g005eS1?g006@S1@g007HS1Ap,3memf4O3Q!sC$8^S1Bg009aS1Cf4g00:nS1Dp,1Sg00;KS1E!u:2;iS1FQ1F!s7$!uC&GO1S1HO1!s4%I!s,%JO2S1Kg00<NS1LQ!s%'g00<m!sQ%O1S1Mf3O5Q1?Q1BQ1Cf4Q1Dg00=LS1Np,2spQ!tO1Q!tJ&!tG&O!sm'P!s,%QO2S1R!sZ1F!s+'!sZ&S!tK'O1S1TO2S1UQ!tn-Q1M!sE,Vg00=iS1Wf2O1!tv3Q!t832Q!t'%S1XO1S1Y!s2%ZO2S1[Q!sr$?6S1\!sr?IO1S1]O2S1^!sX%@CS1_!tLKG!u-'`!s,%aO2S1b!so%APS1c!soHFQ14!vB/dO2S1e!sl%B^S1f!sl?!{&$gO2S1h!sX%ClS1i!sX?PO1S1jO2S1k!sX%E:S1l!sX?YO1S1mO2S1n!sX%FHS1o!sX?`O1S1pO2S1q!sX%GVS1r!sX?!}G$sO2S1t!sX%HdS1u!sX?!xb$vO2S1w!sX%J2S1x!sX?!~X$yO2S1z!sX%K@S1{!sX?5O1S1|O2S1}!sX%LNS1~!sX+g00M\S20f4!sW$Q!~D$Q20f4!~/&NaS21O3Q1:g00OmS22g00PFS23Q1<!~z&0O1g00P`S24Q1;O1S25O3O1S26Q22Q!sP$f6f1O1Q!s?%!#4?$i201xpB1120O2!s$AQ1>g00QBS27f5g00REQ1KO1S28g00SJS29Q1Mf2O2O3f2f3O3f0Q1@Q!#4k'6!uM%!v<%7Q1KQ1Mf6!vQ/7Q1UQ1VQ1Wf5!vk17Q!}A$Q1\!s@6^!s@$_!s@6b!s@$c!s@6e!s@$f!s@6h!s@$i!s@6k!s@$l!s@6n!s@$o!s@6q!s@$r!s@6t!s@$u!s@6w!s@$x!s@6z!s@${!s@6}!s@$~!s@,20f7!yd27p,1SQ!y_&Q!y-/9!y-4!y%K!tQ'8!x>&7!tf/8!x>,6!u$18!x>,!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'6!x>-8!x>28!x><:!x>XQ1>Q27f9Q28Q!~'%6!~'$6f7!~'%!tk$:!xX&9!u$/;!xX,9!uB1;!xX,!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'!s@5!xX'9!xX-;!xX2;!xX<=!xXZ!tO'<!x#,:!ti1<!x#,!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#':!x#-<!x#2<!x#<>!x#V!}W&=!}W,:!}W$:f;!}W->!xA,<!u'1?!xA,=!s@4!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'!s@5!xA'=!xA-?!xA2?!xA<A!xAX!tM'@!wc,>!tg1@!wc,!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'>!wc-@!wc2@!wc<B!wcT!||&A!||,>!||$>f?!||-B!w},@!u%1C!w},A!s@4!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'!s@5!w}'A!w}-C!w}2C!w}<E!w}V!tK'D!wG,B!te1D!wG,!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'B!wG-D!wG2D!wG<F!wGR!|D&E!|D,B!|D$BfC!|D-F!wa,D!u#1G!wa,E!s@4!wa'!s@5!wa'!s@5!wa'!s@5!wa'!s@5!wa'!s@5!wa'!s@5!wa'!s@5!wa'!s@5!wa'E!wa-G!wa2G!wa<I!waT!tI'H!w',F!tc1H!w',!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''F!w'-H!w'2H!w'<J!w'P!{d&I!{d,F!{d$FfG!{d-J!wE,H!t}1K!wE,I!s@4!wE'!s@5!wE'!s@5!wE'!s@5!wE'!s@5!wE'!s@5!wE'!s@5!wE'!s@5!wE'I!wE-K!wE2K!wE<M!wER!tG'L!vg,J!ta1L!vg,!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'J!vg-L!vg2L!vg<N!vgN!{+&M!{+,J!{+$JfK!{+-N!w%,L!t{1O!w%,M!s@4!w%'!s@5!w%'!s@5!w%'!s@5!w%'!s@5!w%'!s@5!w%'!s@5!w%'M!w%-O!w%2O!w%<Q!w%P!tE'P!vK,N!t_1P!vK,!s@5!vK'!s@5!vK'!s@5!vK'!s@5!vK'!s@5!vK'!s@5!vK'N!vK-P!vK2P!vK<R!vKL!zL&Q!zL,N!zL$NfO!zL-R!ve,P!ty1S!ve,Q!s@4!ve'!s@5!ve'!s@5!ve'!s@5!ve'!s@5!ve'!s@5!ve'Q!ve-S!ve2S!ve<U!veN!tC'T!v/,R!t]1T!v/,!s@5!v/'!s@5!v/'!s@5!v/'!s@5!v/'!s@5!v/'R!v/-T!v/2T!v/<V!v/J!yl&U!yl,R!yl$RfS!yl-V!vI,T!tw1W!vI,U!s@4!vI'!s@5!vI'!s@5!vI'!s@5!vI'!s@5!vI'U!vI-W!vI2W!vI<Y!vIL!tA'X!uk,V!t[1X!uk,!s@5!uk'!s@5!uk'!s@5!uk'!s@5!uk'V!uk-X!uk2X!uk<Z!ukH!y4&Y!y4,V!y4$VfW!y4-Z!v,,X!tu1[!v,,Y!s@4!v,'!s@5!v,'!s@5!v,'!s@5!v,'Y!v,-[!v,2[!v,<]!v,J!t?'\!uO,Z!tY1\!uO,!s@5!uO'!s@5!uO'!s@5!uO'Z!uO-\!uO2\!uO<^!uOF!xT&]!xT,Z!xT$Zf[!xT-^!ui,\!ts1_!ui,]!s@4!ui'!s@5!ui'!s@5!ui']!ui-_!ui2_!ui<a!uiH!t='`!u3,^!tW1`!u3,!s@5!u3'!s@5!u3'^!u3-`!u32`!u3<b!u3D!wt&a!wt,^!wt$^f_!wt-b!uM,`!tq1c!uM,a!s@4!uM'!s@5!uM'a!uM-c!uM2c!uM<e!uMF!t;'d!to,b!tU1d!to,!s@5!to'b!to-d!to2d!to<f!toB!w<&e!w<,b!w<$bfc!w<-f!u1,d!to1g!u1,e!s@4!u1'e!u1-g!u12g!u1<i!u1D!t9'h!tS,f!tS1h!tS,f!tS-h!tS2h!tS<j!tS@!v\&i!v\,f!v\$ffg!v\-j!tm,h!tm1k!tm,i!tm-k!tm2k!tm<m!tmB!t7'l!t7,j!t7-l!t72l!t7<n!t7>!u|&m!u|,j!u|$jfk!u|-n!tQ,l!tQ-o!tQ2o!tQ<q!tQ@!sc$p!ss2p!ss<r!ss<!uD&q!uD,n!uD$nfo!uD$20fr!t52s!t5<u!t5>!sa$t!sa<v!sa:!tn&u!tn,r!tn$rfs!tn'v!s{<y!s{:g00TGS2:!$78-Q27fx!t4,uO2S2;O3S2<O3S2=!ys+Q2<!$+b%uO5S2>!s?1!#zJ&vO1O5S2?!sD1!#pj&!sD&@!sD1!#gj&!sD&A!sD1!#_J&!sD&B!sD1!#Wb&!sD&C!sD1!#PZ&!sD&D!sD1!#J2&!sD&E!sD1!#DB&!sD&F!sD1!#?2&!sD&G!sD1!#:Z&!sD&H!sD1!#6b&!sD&I!sD1!#3J&!sD&J!sD1!|j'!sD&K!yv%!sA$!zj%S2L!s:+!y6$!$HQ5!s+/H!$D[+!$De,2MO3S2N!yn2Q27fz!yA,wO2S2Of1O4!z%6S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2g00Tb!$?,+xQ1KQ2;fqg00V1S2`!u^'!$JF$2a!s6$F!s%'O!s<%bO1S2cO1S2d!sx$VYS2eg00W5S2fQ2aO2S2gg00WSS2hQ2fQ2dO2Q2eQ2fg00WoS2iQ2a!s<$S2jO2!ug+000Q!sX&!sk$kg00XLS2lg00XhS2m!s]%f1O3pB0000i212HapB0121Q2kQ2l!sf'!s}/121g00YLS2n!x:%|O2!sN%p,1!vo$o!s]&!s@,g00Z=S2p!sW+!tu3ng00Z]S2qp,1pO1!u$$!tK'!s:&O2!tb$!s:%pQ!sQ0!su3`Q!w3%!v{%rO2Q2g!sa'r!v\'Q!vW&rO2S2s!si3!uu%!vB%r!vB,!v<7s!v<4[di226__sat9pB2122i237!s6$10!s7$3i24!s7&1!s7$4i25!s7&2!s7$5i26!s7&3!s7$6i27!s7&4!s7$7S2tQ2lp-0!$T^$\@S2ug00\`S2vO1g00]LS2wQ!s3'lS2xQ1=f1O2S2yg00^JS2zQ1=!sE$^hS2{g00_LS2|!s;'`7S2}g00`VS2~Q2~g00a6S30g00aVS31Q!sQ&Q2}Q!sG$Q!sB$b:S32!sB;^S33!u#%cIS34Q1=Q2fO2S35g00clS36g00dSS37Q1=Q13O2S38O4g00e6S39O7g00eV!t+7f3O6S3:O7Q24Q2~O1Q!tT9Q!tO$Q35Q!t:$f:S3;!s7$8Q!t^%1JO2S3<O3S3=O4Q39O7O8g00f]!su+30O2S3>g00g?f0f2g00h1g00hKS3?g00hkS3@O2Q23Q!s6$iKf0f2O2Q3@O3dg00j!uU$2ff1O3O4S3Ai284__ff!xJ$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!zP$;i2<4__p!s4%<!y%%Q1?!za%f0O2f1!|`+1Df1!uY&B!zy0;!s+$<f0Q2hQ!$ZR$Q2MO2!~_%,1Sp,2HSO3i2=7__arith!tZ$=i2>;liafast_de!t~%>S3Cg00jVS3Dg00k4S3EQ1MQ3E!t+%Q1Kg00kSS3Ff0O1O2S3G!}I&1gO2S3HO2i2?1n!uI$?S3IQ!{U-Q2u!{>$Q!{F&Q2yQ!{2&Q2{!xc9!zl8Q3:!y<B!y112MO2S3JO3!yR%l3S3K!sG$!sD%aO2S3LQ11Q2cO1O3S3M!yW'!zTK!t>%!sx'1EQ14O1S3NO2S3OO3S3PQ36Q!tD&LQ19O3S3Q!ze+Q3>Q3A!y[%!yO%!yF%!y>%!y62f1!wS%f0!xW,!y>%1DQ3BQ3NO2Q3H!y<;o!y'-!xx%!xi'Rg00lVQ1;Q2;O2S3Sg00m6!#CS&3TO6Q3DQ!y$'g00nGS3UQ1AQ1KQ!y$&3!xh%g00oQg010aS3V!u,$=!#??%4g011Ag011a!s>%O2S3WQ!sL,KQ3NO4Q2uQ3WO1S3XO3!t-%Q1MO1S3Yg012!tA%NQ3X!s/$Y!y}%!yzB!x1A=!wh$!#3A&!wXA!t7$!wJ&!}K%ZQ3Z!w8$12;f0p,1SO1!v|/!sU$KQ1KO2e!t{f!ye%P!t{QQ3Z!y3$S3[Q3[!t|DD!vy%O2S3\!s4'NO2O2eO7O5Q!xh,YO3eQ3SQ3TO6O9Q2:Q2>Q2_g013PQ1C!#BB$1MfuQ3C!#4}&KO2eS3]Q3RQ2hQ3\!zo$eS3^O7!sg$?Q2^g014^S3_!sj&!#J9,!#C;%i!#3dy!wA@!~@%QO2S3`!wL$8!wL+:O7S3a!#:gM!#3?$g015mQ!#4_%`O3S3b!t5'TO2O3S3c!#30X!x5$Q!#9@&S3d!#9C'Q1Nf1!u<&e!t5$S3f!#9N;!$kJ$!#9G$2spp,3HspO3S3g!yK32fQ1U!{I+!#8E~!#8E78!vr$!#7d+S3h!#7gOc!w>'|O2S3iO3S3j!sy$!#7Q^f0!#7I%S3k!}?'!#H7$S3l!#7O=hQ1Q!w6$!w=4m!}b7UQ3FQ1VO1S3nO2S3o!|a%Q3]!#7\,IQ3^!}a'S3p!#7v016PS3q!}F$o!}X$S3r!s4$G!xC$O2!#8&$!#4m+!xJ5g016j!s>$xQ1=f2O2f1g017H!w?$O4S3s!xjBg017fS3t!}PV!xl%!#EX$!#O$%2S3u!}U+!xoFuQ!#>e%Q3b!y\-v!y\,!tgWj!~I+!t0$<O3S3w!teOwQ!#?+$x!so$!~l+!zMDi2@4__x!x#%@!wy&!xQ$f0!#E3&1Df1!#?/$1Nf0!~r$!zk%y!sP%Q3lQ1Df2!#;/%z!#?Q+z!#9D%{Q3f!#O6/!{,'@!#9R$!z|&9Hdisj_spSO3S3|!{&03qQ!z&&\!z&&!#9H+=Q2:Q2@Q2]Q!#8Z'!#[O,!#8Z%!#3yc!#7^TQ!#7N+Z!#7N$}!#3,V!#7=-3e!sr$S3~!~t7Q!#6o8[!#6oe!#5~P}Q3iO3S40!#5s\!#5b+~!#5b$41!#5b9Q!#5F8[Q3nO2S42!#5>,!#5#/!z}&42!#4z$43!#4z&[!#4zHQ!#4ZCQ!~wb!v^&!~iJ!~[%}!~[L!~S1!~+'41Q!}z'3{Q3~!}o9Q!}V5!v^&\!v^&!}V3AQ2\!}V,!#ea,!}V&a!}V~!}VE]!}V$44!}Vg]O2S45!}VN^!}V~!}V844!}V&6!}Vf45!}V&7!}VQ^!}V&8!}VC8!}V&9!}V'^!}V~!}VQ6!}VT!yy,!}V[7!}V/45!}VM9!}V'^!}V7BQ2[!}V,!#os,!}V&]!}V~!}VEa!}V%:!}VgaO2S4;!}VNb!}V~!}V9:!}V&<!}Vg;!}V&=!}VQb!}V&>!}VC>!}V&?!}V'b!}V~!}VQ<!}VU:!}Vc=!}V0;!}VM?!}V'b!}V7CQ2Z!}V,!#z,,!}V&Y!}V~!}VEd!}V%@!}VgdO2S4A!}VNe!}V~!}V9@!}V&B!}VgA!}V&C!}VQe!}V&D!}VCD!}V&E!}V'e!}V~!}VQB!}VU@!}VcC!}V0A!}VME!}V'e!}V7DQ2Y!}V,!$+?,!}V&U!}V~!}VEg!}V%F!}VggO2S4G!}VNh!}V~!}V9F!}V&H!}VgG!}V&I!}VQh!}V&J!}VCJ!}V&K!}V'h!}V~!}VQH!}VUF!}VcI!}V0G!}VMK!}V'h!}V7EQ2X!}V,!$6Q,!}V&Q!}V~!}VEj!}V%L!}VgjO2S4M!}VNk!}V~!}V9L!}V&N!}VgM!}V&O!}VQk!}V&P!}VCP!}V&Q!}V'k!}V~!}VQN!}VUL!}VcO!}V0M!}VMQ!}V'k!}V7FQ2W!}V,!$@c,!}V&M!}V~!}VEm!}V%R!}VgmO2S4S!}VNn!}V~!}V9R!}V&T!}Vg!$=t$S4U!}VQn!}V&V!}VCV!}V&W!}V'n!}V~!}VQT!}VUR!}VcU!}V0S!}VMW!}V'n!}V7GQ2V!}V,!$Ju,!}V&I!}V~!}VEp!}V%X!}VgpO2S4Y!}VNq!}V~!}V9X!}V&Z!}VgY!}V&[!}VQq!}V&\!}VC\!}V&]!}V'q!}V~!}VQZ!}VUX!}Vc[!}V0Y!}VM]!}V'q!}V7HQ2U!}V,!$U/,!}V&E!}V~!}VEs!}V%^!}VgsO2S4_!}VNt!}V~!}V9^!}V&`!}Vg_!}V&a!}VQt!}V&b!}VCb!}V&c!}V't!}V~!}VQ`!}VU^!}Vca!}V0_!}VMc!}V't!}V7IQ2T!}V,!$_A,!}V&A!}V~!}VEv!}V%d!}VgvO2S4e!}VNw!}V~!}V9d!}V&f!}Vge!}V&g!}VQw!}V&h!}VCh!}V&i!}V'w!}V~!}VQf!}VUd!}Vcg!}V0e!}VMi!}V'w!}V7JQ2S!}V,!$iS,!}V&=!}V~!}VEy!}V%j!}VgyO2S4k!}VNz!}V~!}V9j!}V&l!}Vgk!}V&m!}VQz!}V&n!}VCn!}V&o!}V'z!}V~!}VQl!}VUj!}Vcm!}V0k!}VMo!}V'z!}V7KQ2R!}V,!$se,!}V&9!}V~!}V?!zf$p!}Ng!zc$q!}NN}!}N~!}N9p!uf&r!}Ngq!ui&s!}NQ}!}N&t!}NCt!}N&u!}N'}!}N~!}NQr!}NUp!}Ncs!}N0q!}NMu!}N'}!}N7LQ2Qg018JS4vfx!$e[$Q28Q2;f5O6!sI$NQ2PQ4vfx!$mS%!sE&1O6!$}N$g019VQ2OfzQ28f1f2f1f0O2O5i2A2Hx!uF$A!s+$0O4!s$CQ1?Q!%+<$!%+%$!%'i$!%'Q$!%'9$!%&y$!%&a$!%&I$!%&1$!%%q$!%%Y$!%%A$!%%%$!%$i$!%$Q%!%$C121O3Q2PO2!s$CeQ1>Q2<fufvO3ei2B3Hgr!uJ$Bi2C3Hm!zW%C!uq%n20110!s#$12!s/&i2D1H!sK$Di2E3Hm!$r6$E!sX=!sS'F3C27!s3$F!sSEG3C26!s3$G!sSEH3C25!s3$H!sSEI3C24!s3$I!sSEJ3C2!$lZ$J!sSEK3C2!v^%K!sSEL3C2!vY%L!sSEM3C2!s3%M!sSEN3C19!s3$N!sSEO3C18!s3$O!sSEP2C!t#%P!sREQ2C!s~%Q!sRER2C!v%%R!sRES3Hms!s3$S!sSET3Hag!s3$T!sSEU1v!s1$Ui2V2s!s2%Vi2W2!t>&Wi2X1m!s1$Xo").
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
  destruct (Z.eq_dec (ds_prev_length ds) 0) as [P0|P0]; [|assert (P1 : 1 <= ds_prev_length ds) by lia];
  (destruct (Z_lt_le_dec (ds_nice_match ds) (ds_lookahead ds)) as [C3|C3];
   [ prun [false; false; false; false; false; false; false; false; false; false; true] cur
   | prun [false; false; false; false; false; false; false; false; false; false; false] cur ]).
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
  destruct (Z.eq_dec best 0) as [B0|B0]; [|assert (B1 : 1 <= best) by lia];
  (destruct (Z.eqb_spec (arr_get w (cur + best)) se) as [C1|C1]; cbn [negb orb];
   [ destruct (Z.eqb_spec (arr_get w (cur + best - 1)) se1) as [C2|C2]; cbn [negb orb];
     [ destruct (Z.eqb_spec (arr_get w cur) (arr_get w strstart)) as [C3|C3]; cbn [negb orb];
       [ destruct (Z.eqb_spec (arr_get w (cur + 1)) (arr_get w (strstart + 1))) as [C4|C4]; cbn [negb orb];
         [ lrun [false; false; false; false; false; false; false; false; false; false; false; false; false; false] cur best se se1
         | lrun [false; false; false; false; false; false; false; false; false; false; false; true] cur best se se1 ]
       | lrun [false; false; false; false; false; false; false; false; true] cur best se se1 ]
     | lrun [false; false; false; false; false; false; false; true] cur best se se1 ]
   | lrun [false; false; false; true] cur best se se1 ]).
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
  pose proof (wb_eqI _ _ E6) as Ew6.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 9)) (arr_get w (cur + k + 9))) as [E7|N7].
  2: { pose proof (wb_neI (strstart + k + 9) (cur + k + 9) ltac:(lia) ltac:(lia) N7) as Nw7.
       crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
             false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E7) as Ew7.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 10)) (arr_get w (cur + k + 10))) as [E8|N8].
  2: { pose proof (wb_neI (strstart + k + 10) (cur + k + 10) ltac:(lia) ltac:(lia) N8) as Nw8.
       crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
             false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E8) as Ew8.
  destruct (Z_lt_le_dec (k + 10) 258) as [L|L].
  - crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
          false; false; false; false; false; false; false; false; false; false; true] k cur.
  - crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
          false; false; false; false; false; false; false; false; false; false; false] k cur.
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
  ltac2:(KReplay.run1z (kr_t_Lmatch6u_run ()) [] "#&<,p%1p%2p%3p%4p%5p%6p%7p'2g01:_g000SS10g00;iS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;Q!ss&8O1O1O1pB1000g002]S1?Q1?g00PFS1@!sV$1;KS1Af3g01<MS1BQ!t`$;KS1CQ!tp%Dg00[dS1Eg01=0S1FQ15Q1DO2dO3O2g00RES1Gg00:nS1HQ1Hg01=SS1Ip,1pO1g01>\S1Jp,2dsO1O2S1KQ1C!uS$1Q!u;%L!u[%MO2O1S1NO3Q!tl$Q1Af4Q!tb$!sX-!s+%!v6&O!uZ%S1PQ1EQ!tj&P!tj&Q1GQ1HQ1Kf1O2O1!s}/5!s}1!sm$S1Q!sk-Q!sk,f3!sc16!sc-!wZ$R!s^-R!tK/C!tw+SO3g005eS1Tg00WSS1Ug00W5S1Vf5O2Q1Uf5Q1MO2S1WO2Q1TQ1U!tl'!si&X!sO%WO2g01@9f7f6!s1%[S1Yg00VYS1Z!s<%Q1Uf6f7!sE$A?S1[!s=%O3Q1[f8!s?%0hKS1\Q1YQ1Zf9f8!s\%8f9!s\%\S1]Q1>!s%$Tg01B6S1^g009aS1_g01C:S1`p,2fxf>!v-$<!t}'!wm+2!wy1!s%/9!w~%!uO%a!s,%b!s:,!s7%cQ1EO3S1df=g01D<S1eO5Q!tD'0Q1\Q1=f2!tL4!tI/!s{4f!s{&g!s]:1!u$-a!sc1!sg%h!sg&in010!s#$20000f=Q1eO5O3!x&$@Q1\f!w'$kS1j!yS/1!yS-!t7%4!t$'k!t$&lO2S1mQ1Gf<O1O3!}w%!~4$5O1S1n!t,%g01EHS1of0g011AS1pQ1n!|<47!t'%!t$$Q!sI&lQ!sR94!sR-g00\@S1qQ1nO1O3O3O3S1r!y1$FPS1sO3S1t!uL,2f!~8$uQ1Af@!|}$!u,&i201rpB1120O2O2i211RpB0121O2f1Q1Zf:!z0&G0S1vg01GQS1wg01HZS1xQ1_f<g01IaS1y!xu$JfS1zQ1?!u:$?Q1V!s/2f;!s@4!#48%!s5'!#49&!sh;!s/Yf:Q1qQ1?!vL'!s$;g01KCS1{O3p,2F1g01LKS1|O4S1}O3S1~g01MPS20Q1sg01NYg01OKS21!wo$;O1S22g01PTS23!s9$:O1S24g01Q]S25g01RfS26Q1VO1Q!s6$SoS27g01U8S28g00<NS29Q!s%~!s%0g00<mS2:!{I$2!u6$<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2BO1S2CO1S2DO1S2EO1S2FO1S2GO1S2HO1S2IO1S2JO1S2KO1S2LO1S2MO1S2NO1S2OO1S2PO1S2QO1S2RO1S2SO1S2TO1S2UO1S2VO1S2WO1S2X!}3&2Y!s,%ZO1Q28!u1$ZO1S2[O1O2S2\Q27Q2\!sA'!s%;[O!#3742]!si%^O2S2_O2O2S2`O2S2aQ21Q22!t$$5Q!wy+3Q24!s:$_!s:$!uN$bO2O2O2Q2bO2S2cO2S2dO4S2e!z:$wQ!yD'VA!sZ$!#9m'2f!s~'O4S2g!sT2W3S2h!uI$YO1S2i!tJ$2Q!tl%jO4S2k!{:$wO1O3S2lO3S2mg00jVS2n!#?/$=LS2oQ1VQ2oQ1K!#<\%:!u[%pO2S2q!|2$@!sT%Z=S2rf0g00WoS2sQ1XQ2!sQ$tO2Q2rQ1H!sn$Vg01WeS2uQ24!s:'!t&';!t&%v!#;r$2w!v5$1MO2Q2tO2O3i221zpB0122Q!ts$!sg$p!sU&x!t\+Q2r!t:%Q2vO2S2yQ!tS3f0!t$1!s{0!uN-f0!s\/Q2w!s]>!sL,x!sL&S2z!tb-yf0!sX'g00V1S2{Q1X!#8z&!s%/3!yv,|O1S2}O1S2~O2S30Q1ZQ1VQ1XO2S31Q1U!t?$~O2!s?&!w?&!sS$2O2!#7N$!s+%S33!sV&!sd%4g00XLS35g00XhS36!s`%f1!tt$000i232Ha!u$$3S37Q34Q35!si&!t'0!sF$8Q!uF+!u+$39O2S3:Q!tt+39!tt2!sH%;!tt3<!t7&!t_%39!t_,!tY'=!tY1;!tY3>Q1Ei246__sat2pB2124i25!s6%3!s6$5i26!s6%4!s6$6i27!s6%5!s6$7S3?!t1$?!s%'qg00\`S3@O1g00]LS3AQ!s3%16jS3B!{l%]lS3CQ1?f2O2S3Df1Q!s5%3O2S3EO4S3Fg00^JS3GQ1?!sq$b:S3Hg00_LS3I!s;'`7S3Jg00`VS3KQ3Kg00a6S3Lg00b^S3M!t<$15mS3N!tG%cIS3O!#:R$O2S3PQ!s?'f:S3Q!s1%dSS3R!sJ$!t]$SQ!s4&!#E]%2S3TO3S3UQ!sW$Q3U!sG'1!sG+VO3O3S3WO3S3Xg01XnS3Y!sV'N!s+$P!s5'WQ!t`&MO2S3ZO3S3[O3Q!s0%\O4g00e6S3]O7g00f]Q!ut&Q3LO2S3^g00g?f0!#BH$1S3_Q1\Q1jO2S3`!#A\&0iKf0f2O2Q1jO3dg00j7!u{%f1O3O4S3ai284__ff!xE$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!z&$;i2<4__x2!s4$<i2=4__x!}{%=!y2-!~?%!#6&'Hf0f!vL$bQ1HQ3bf2O!x}$cO2S3d!#3/+1HQ3c!v=$!#37%O3!{%$;!s+$<!s+$=f0f<!#@f-!#A#%O3i2>7__arith!u1$>i2?;liafast_de!uU%!tk+qQ2zO3eQ2rQ2zQ2tO2g01YUS3e!s6%Q!{V4!{D$Q!{L&Q3FQ!zq,^hS3f!wv,JQ!zb$Q!z]$aVS3g!sB7Q3H!s=9M!yD$!yA%XO2S3hg00clS3iQ3VO4Q3]O7!scBVQ3iQ3Z!sS&O7S3jg00P`S3kQ3KO1Q!taXP!s|$\!tQI\g01Z8S3lg00l3S3m!s<$hQ1<O3S3n!ti+O8Q3^Q3a!zN%!zB%!z9%!z1%!z%%!yy4!#PB$X!{R%Uf!yF&2S3o!sB'V!yo0!zF%1!#46$p!z%$pf3!sY%q!}I&r!#:F&3s!#7A$3s!#:w$!#6N-!zKGf6O4S3!|P%>!z6%O3O6!z'$q!#<k$3e!s1%!y~MQ!yy9Q3jQ!xDfX!xDIXQ3lQ!x+d!wk/!wh%3qO2S3u!w=&u!w=BQ!vz7uQ24Q2xO2S3vg01Z_S3wQ2x!w#~!w#JO!#:;$[lS3x!#Te3!s%_;O1O1S3y!#HU33z!s93!sG3{O1S3|O2S3}!xm$[!xmI[!xm$!#4I$CQ!sl%~O2S40!y$k3|Q!}>%ZQ3rQ3~!xuO2!xu,qO2S41Q3wQ2q!xp~!xpJ}!|qT!voZS42!vr:!|i,!vrAS43!vu4S44O6!#Ji+41!#J^3Q3v!#J$0e!#Lv&1\JS45Q1}Q2aO2Q!s1&d!sJ&!#XB$!s9$eO4eS46Q1vQ1wQ1~Q2gQ2lQ1E!x&$!wy1g017HS47!vb&!#<v&1]O!}UZ!#PU'2Q3YQ3P!wC'6!wA;!v+&!s]&Q1VO3g01^3S48!vx%f0!vb%i2@7!#?k%!s7$@g00Om!se&!v+&f!v7,!#Qw%2O3O1!v>1g!v>$9!v>-!#Qg'!#Nf0Zf<!{l$2f0O2S4:O!#C4$2!sL4f0!sA+!|03!|36B!vK$!s+%CQ1?f4O2f2Q!wK&O4f1Q3EO4S4;!|\D!wU@SQ3l!#H6&7O2S4<!|E+!}9'!sfF!#HI'!s/%!#HO$TQ3VO3S4=!s7&4=Q4<!#]B%!x_&!|zNi2A4__x4!s4$A!v[1Zf0f3!}$$f1!#G//2f3O2S4>Q1HQ4>f4!#X:$!}E=!s+$A!#?M:=f2O5!}b/!xg%!#5U%?g01^P!#5W~!#5WK!|r$!#;Dq!s%73{!#;?@!s$ES4@O1S4AO2!#AMT!#3P&!si%BO2!#;[j4A!#7g-!t$$!#;[LS4CO6Q41Q!#7l$Zf;!y<&41O2S4DO2eQ1Z!#4/&iO2S4E!s4'jO2S4F!sH$!#49,kO4eg01_]!#48$O2S4GO6O6O6g01`>S4H!sR+!#_k%eQ2mO3O4S4IeQ4Ig01aFS4J!sf$!t#$=Q1yf>Q!#id@<!s@4!#id~!#id+;!#idHQ!#i_'Q1|O4S4KO3S4L!uz'k!s/'!#by'e!#bP+O3S4MO3S4Nf0O4Q!v`%=Q4KQ4NO4S4OeQ4Og00TGS4P!#nI+?!#o>&DQ1EO3O2S4QQ!#yK$T!sL6P!sL+R!#x~+<!#x~$S4S!s[9Q!s[+TQ1Gf=!sS%U!sS9R!sS+VQ1SO3S4WQ35O2S4XO2S4YO2f;Q4PQ4SQ4Yf:!s1$UQ4Xf9!s1$WQ35f8Q1EO4!s$%!t4,4QQ1G!zV$yf?!y?B=!s@4!y?~!y?-<!y?ZZ!#k8&bO2S4[!#}W&!uq+R!uq&4ZQ2^!sD4T!sD-i!sD4V!sD-f!sD&35!#9n&S4\eQ4\eg01bUQ4Zf?Q1pg011aS4]!#CG$c^S4^O2S4_g010aS4`Q1?Q4^Q1DQ4[O4Q1pQ4_Q!s=,PQ2^!s=6QQ2i!s=6RQ2fO4Q1qQ4_!vW,S4aO3S4beS4cQ4bQ4P!#P@'f>O2S4dQ1Zf>!#gT&!$&3$4eO2S4fO!$#9$!#U\'!#[h&2S4gQ1Z!x{,3!uw$hO2S4i!sY1!$'H,4j!sZ$!yH+3;O2S4kO2S4l!s[/f=O2S4mQ1Zf=Q!tX%nO2S4o!{f&pO2S4qO2!{N$dQ4fQ30Q33Q37Q38Q3:Q3<Q3=Q3>p-0!yk$!#=;2CQ1?f!t`$r!#=EC!#U^\S!#:R%S4sg00eVS4t!s[7f3O6S4u!#Bt,4s!#;'Bi2B4__p!#b%$BS4v!u`'!v`'0O2f1O2!s4&!ua$w!#;,3BS4xf0Q1UfCQ1MO2fCf=O3!#H;&C7!#i[$7!s7$Ci2D!s7&!t^%Di2E!s7&!ti%Ei2F!s7%3!#I#$F!w]R!wS\4u!#FGD!#`R/!#F~OO!|m$e!#?i+!#?gFBS4y!wZ+f1Q1Uf0!#ee'Zf1!sw$!wW7z!wW$Q1VfC!wW1!wL%!wA%!w6%!w'%O4!{m$iQ4q!s/$gQ4h!w?~!w?0!{lDl!{l,Q!{IR!ve%!{>-Z!{>/!{47!vX&HQ!$8R,dg!#6x$f:!#45,{O2Q3!wP$!sO&p,2HW!w/C!vs>!tt'!s%%pQ3@g01gUS4|g01hAS4}!tT%hjS4~Q1?Q2<O2Q!s<$Q!s7&;!s739Q2:O!ua$!s6%:O2O3O3S50O3g01iSS5!~?$!x:%O3!#KIN!#5&\!#jS+!sjW!#PJ$VQ3ZO3!y3$T!y3+!#5q85O6!}f1!~vQ!s{96O6!tvBU!ub$!#k,'0Q2}O1O3S52!#3IW!s],8!#L+N!{h%i2G4__p!#V]$G!z'4!#8?&2!#=A%ZQ1H!#l1%f1O2!#k^$Q1Tf5Q1UQ3p!{_$!#43$2Q!#}^2!#S;9B!s+$Gf!#~a'!#>E'Q1UQ4{!#=_$53!#=q,4{!|k-4Hstr!|r%7!#4{GlQ4p!s/$jQ4k!}-;Q4vQ!#:^$!um&!#Eb-MO2Q!~F$53O2!s?,!tZ&!~I^Q!~C-Q4|Q50Q!}>;B!~+$!#Zs$f1Q3DO4!#;#Z!{/94O6!}>_S!}>,!#ubO!{~/|!{~%4!#TM+!|$Q4!#[tTB!wL-Tf!{\-0!{\+Q1Uf!#E5$!#<_+!$'R1!{L/Bf0!z%${!y?54!znHoQ35!s/$mQ4n!#<k~!#<kLh!#EY/!#<kcUQ1X!#<kDfB!wI%Bf<!|q[Q4yQ!#A;'XfB!stIO4!#RG2!#5n%g01j?S55Q1yf@!#RIA>Q!#RI~!#RI<=!#RIX56Q2YO2S57!#]e$57!#E|$!#Nq055Q56Q2ZO2S58!sO&8!#8S'!sO5[O2S5!$5e%59!|R&!sO7]O2S5:!sO&:!tI'!#Rm,5;eQ5;eg01kDQ56Q1pQ4]g00k4S5<Q1?O2S5=Q4`Q!s4$Q2YQ4eO4S5!wM$!s@0ZQ32!#RM$!s=0[Q3;!s=6]!sn&!|y$5=O1S5@!vb'S5AO2S5BeS5CQ5BQ4PQ!{G,V!v{%2:f0O2S5D!uR&DQ1CQ3yO1S5E!uO%Fi2H1x!{^$H!sc$!si4!#CC$!sn%G!sn&G!sn$zO1S5H!sn%I!si%S5J!vV$Q1?p,3HF0f0O1Q5FeQ5Fe!}@$HQ4PQ!sL$!sJ'1!sJ%IeQ5I!sJ'!{h%!t_2g01lNS5KQ1yfB!{gB@Q!{g~!{g>?!{gZL!wr%3S5M!w&&MQ!wj%!wb8Q5KQ5L!wc-3S5N!s_&NQ!w[%!s_&!{,%S5OeQ5Oeg01mTQ1yfA!v_B?!v_~!v_?>!v_XQ!|H3:Q5E!s=6!vN%Q5HO4Q!|Y&2S5PeS5QQ5PQ1Eg01n^Q1_fAQ5LQ1q!~F$1ohS5RQ1\O2O1S5SO4S5TeS5UQ5Tg020oS5Vp,2fxQ1_g022<S5WQ2M!uH$\Q1s!s/7qQ1\!u['S5Xg023SS5YQ4aQ5AQ5SfC!vA<A!s@4!wa~!wa-@!waIS5ZQ1{!wb'Q1c!$[m&c!$`r&<Q1cO2dO3S5[fBQ1eg024\S5\Q26Q1fO1S5]Q1pQ4^Q28!wx%!s4,!#P[%!s9/;!s40<!s40=!s4+4[!s=-?!sK0@!s4,f!s=-B!sK0C!s40D!s4,i!s=-F!sK0G!s40H!s40I!s40J!s4,c!s=-L!sK0M!s4,`!s/'b!sF-P!sT0Q!s40R!s4,^!s=-T!sK0U!s40V!s40W!s40XO1!|+$^!x|C!s$ES5^Q1qg025fS5_O!#9i$]O1S5!u[$5=Q!#<674B!#<68~!s=+5?!sF4:!$`:%4@O1O1S5a!#3&=!sB7;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=%!#DO+!s$cS5bQ1qQ5R!~I&]Q5RQ5R!#;J$c!sA2!s%&^Q1?O2Q5<O2Q4^!sQ%dO9S5eQ4NQ3_Q4]g026mS5fQ3A!#{+$2S5g!u>$!s9+Q!sU$O4S5hO2Q1@Q5gg0287S5iQ1_Q!#<K%jQ5XQ5Yg0299Q1c!#<$$g00lVQ1?Q5ZO2Q5SO5S5jQ!#|?&8Q5hO3dQ3`g02:FS5kQ16f0O1Q16f1O1Q1!#uw$6f2O1f1f0!$n5%?g02:dS5lf3f2O2Q!s/$1O2O3S5m!#PO$!$6z%5l!$l7$!s/%0!$s7$!sx$3O1!sA$!$lD%S5nQ5!$7X$6f4O1!t$$!sB&g02;Nf2!tO%f0n20!$p6&12!s-%0i2I2b!#_/$Ii2J2b!#pN$Ji2K1n!s1$KS5oQ!uW45npB112!#H}$J!s+$KS5pf0Q1<Q1dQ1GQ1cO1S5qQ3_Q1?Q1c!wI%!uR$!sK%!uT$Q1<Q5qO2O3dO4i2L1HpB212LS5rf4f3!u4&LQ!$uY/2<2S5sQ1yfD!#EUABQ!#@r~!#@r<A!#I6Ytg02=8S5uQ5eO1S5v!yR%TQ!$sr&Q!$sm$2>=S5wg02?FQ4ag02@OO2S5xQ5v!#QT$sO3S5y!$%z&uQ1AfF!z%'z!#WR,0!vo%ASS5{Q1_fCQ5tQ5eO4Q1^Q1_!$x2'DQ5[fCQ1eO5S5|!$xI-GQ45Q!u/$BXS5}!u/&~O2O1g02C[S60Q5tfCg02DcS61!sG%6!{8$eO5O3!#R{$!z'$1O2!xX/Q!xS%E!xSBC!xS~!xS?B!xSY63Q!xF0!wm2G!wm&64!wm2Q!wh%DQ63!wh7EQ1dfD!wh%65!wh463Q!w[%Q60Q63fDQ!wI:!wG0!t11FQ1dfE!t1&6!t1/g!s=&!$+K+\Q1jQ1jO3S67!uV'mQ1GfDO1O3S6!$E`%!{?$t!uw0H!$zT-!ut%S69!y:/f0!y60G!y6BE!y6~!y6?D!y6Z:!y6@I!y6';!y69FQ6:!y67GQ1dfF!x'&<!y65:!y6/:fF!y65!w8,H!w8BF!w8~!w8?E!w8Z=Q5vf1!w86A!#=7$Q1AfJ!w>'>!w>9GQ6=!w>7HQ1dfG!w>&?!s=+1!w>'=!w>/=fG!w>3!}F>JQ1dfI!t%&@!}F1I!}F-!}82H!}8%A!}8<L!}87B!}82!xx%J!xxBH!xx~!xx?G!xxZCQ5vf3!xx86!xx'M!xx'D!xx9JQ1yfK!v7BI!v7~!v7?H!v7ZE!{B7KQ1dfJ!z?&F!s=+4!{B'E!{B/EfJ!{B5!w+47!w+'N!w+'G!w+9KQ1yfL!w+BJ!w+~!w+?I!w+ZH!w+7LQ1dfK!w+&I!s=+5!w+'H!w+/HfK!w+1!#3F=NQ1dfM!t#&J!#3F0M!#3F<L!#3F$K!#3F;Pf1O2S6L!#3I2M!#=[2!xi19!xi$6LO3S6N!xc9NQ1yfO!xcBM!xc~!xc?L!xcZO!xc7OQ1dfN!wb&P!s=+8!xc'O!xc/OfN!xc3!vP'OQ1yfP!vPBN!vP~!vP?M!vPZQ!vP7PQ1dfO!vP&R!s=+9!vP'Q!vP/QfO!vP/!|3>RQ1dfQ!s}&S!|31Q!|3=P!|3%T!|3<T!#<S6U!#<S2!x2$QQ1yfR!x2BP!x2~!x2?O!x2ZV!x27SQ1dfR!w3&W!s=+<!$Sd+S!u}BQ!u}~!u}?P!u}ZX!zT/XfR!zT1!v;0TQ1dfS!v;&Y!s=+=Q1G!#oU$6Z!sE&O3S6[f0!#{L&!sl$!sX3!vm%T!vmBR!vm~!vm?Q!vmZ\Q5]!vm+\fSQ1qQ5_!}B%]!vu9UQ1dfT!vu&^!s=+>Q6Z!s=&!}\'ef0O1Q6[Q5oQ!#^''gQ6Z!#]{&f!#]{2g!#]{'6Z!#]{%!#]v$!~i'!#u%$f!#u%,fO2dO3Q6ZO3Q2nQ1=Q6Z!sQ$!u'0WQ1dfV!u'&!s=,@f0!s<&O3i2M1b!xq$MS6`f1Q1gf0O6!so2VQ1dfU!so&a!s=+?Q1g!s=&O3g02EgS6b!#5y:XQ1dfW!sj&c!#5y0W!#5y<V!w]%d!#5y;Z!#5y6e!#5y+f@Q4P!{E'!u{-Q1g!u|+!tF1AfAQ1lO2Q1GfU!tM%f!t,%S6g!tP1AfB!#Ea&Y!tV7hO2f0Q4PQ6gQ6hQ67g02FA!t4,!$bQ$k!%\?,k!xH%1neS6iO2S6j!}>,X!}>BV!}>~!}>?U!}>Xg02F_Q5^Q6iO2!}E$1G!%%3&!%K'3U!#V\$O2O1S6kf=Q6iO1!|`$=Q6kO2!$}t%=Q6jQ6k!{|+!sx>V!sv%S6lO2S6mO1!sV$@Q1=f0Q1GfWO!%E<$12Mg02Gd!uh$!#6E$GQ6mfV!~-'=!zY'GO!$z@&6l!s@$!%JN$fW!sn&2!$ttN!$qcBY!$Dl-!%94U@!so$df!%?H:X!yD/!y]&!$>M/?Q6mQ3wQ6l!uM&42Q43!s`:fR!$CY/?O2O6O8!|N$!|y$S6nf0O6i2N1A!sH$Ni2O2_H!u,$O!}&%f:f1g02HAf1Q1rQ1rQ3`f0O5O2i2P2Hr!sR$P!s+$0S6o!$?{$i2Q3Hms!sz$Q!#6T$i2R4__rc!s4$!%]4$Qi2S4Hinv!s4$Sf1f0O2n211100001012!s/$0!#;s$Li2T3Hf!t?%T!sSEU2H!t5%U!sRC!#4`%!sL&0!sL-12H000i2V1e!u-$Vi2W4Hsok!s4$Wi2X3Hfb!s3$Xi2Y3Hv!s3%Yi2Z5Hpin!uy%Zi2[4Hsc!$a`$[i2\3Hs!v$%\i2]1C!tP$]!#q|$Uf9f:O2!%'6,!%W#'!%VZ-jQ2hQ2iQ2jO4S6p!#uW'3S6qO3S6rQ!%/:16qQ!%+4-!sY,!%'f0UQ4:f<!%+&8Uf0!sA-!%+&D!%'YbVQ3iQ!%'NRX!s[0!$W%S!%&o1U!%&X$Q1UQ3uf4!%&OE=!%&Q8!%&O24?Q!$|N0UQ4Df;O2e!s1$FQ4E!$|,16pO4eQ!${x&Q!${s66rO3O4S6seQ6sQ!${n$!$y?'6pQ4MO3S6t!$xy26tO4S6ueQ6uQ!$pE$!$D_$!$;9$5UQ5TQ!$:^+Q!$:YA!#|{$!$:Y+6vQ!$:T0!$8L3!$82%Q!$8,%hO1S6wQ5^!#DP&Q5`Q!$$9,!$$%,5dO9S6xQ6tQ3_Q!$#L3!s@$O4S6y!#D+$5gQ!$#G1!tk%!$##/6y!$##$Q!#{-<Q5sQ5tQ5uQ6xO1S6z!#xZ7Q5wQ5xQ6zO!#xF'6{Q!#x23Q!#x,,6x!#N6'!#wq7Q5}!tA&|!#Gq&5tfCQ61!s=&}O!#wbH63Q!u+06{Q!#u+?!tg-!#tp8!t_,!#tp$!tW9!#T{5!#t\0i!#t\6s!#t\%~Q!#tJ'!#s|<6:!uP5!#qF>!uP/!#q27!uP-:fF!uP5!tF'=Q6z!#nh,6{Q!#nN?!tF/!#n:7!tF-=fG!tF3!vh7!#m~/i!#m~0~Q!#ml'!#mF66CQ6z!#j|,6{Q!#jb<6E!u40!#h+7!u4-EfJ!u45!t4+!#gj;6H!t40!#e47!t4-HfK!t41!v@7!#dx/i!#dx0~Q!#df'!#d=66{Q!#d%<6O!tz0!#aK7!tz-OfN!tz3!#aK+6Q!sr0!#^m7!sr-QfO!sr/!ul7!#^Y/i!#^Y0~Q!#^G'!#]y;6V!t`0!#[C46X!t`/XfR!t`1!s]%!#Xe2hO1S70!#Xe+71!#XeD6\Q6w!t7%!#V11!#Uu/70!#Uu771!#Uu/iQ70!#Jm&h!#Uu2i!#Uu'70!#Uu=h!#Uu,h!#PS$70!#Lw'70Q!#U5$i!#U5,!#Ty0i!#Ty'Q!#Tt4!#T`0i!#T`0~Q!#TN'!#T$Hi!#T$0~Q!#Sg'72Q!#S;+!s3$Q6~g02IM!#6~&\Q1\p-0f0Q48Q35n0112M!&&u&!tG$V!v$$j!u_$48g02Ii!#P'&n!#VQ'f0O2i2^2H!#G1$^!%mf$Q!#JV&!s;$!#JO%!s+$!#JG%!s+$S!#I>GT!sLH!#J2c!tl$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!sp$]f0O1n2002!vU%0102!sz$!s'$i2_2b!sy%_!s+$Mi2`4Hle!$=>$`i2a5Hbest!s5$ai2b2H8!s2$bi2c3H1!xi%ci2d3H26!s3$di2e2H5!s2$ei2f3!st'fi2g4!ss+gi2h1m!s1$hi2i4regs!s4$io").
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
  ltac2:(KReplay.run1z (kr_t_Lmatch6u_run ()) [] "#0N-p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g01:_g000SS10g00;iS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;S1?Q!sv&8!sd%@O1S1ApB1000g002]S1Bg003;Q1B!s%%g004Mf5f4f3O3g00PFS1C!sw$1;KS1Df7g01<MS1EQ!u%$;KS1F!to$!u<$GO1S1Hg00[dS1Ig01=0S1JQ15Q1HO2dO3O2g00RES1Kp,1SO1O3Q!t-$Q1Df8Q!s|$Q1FQ11!sw&LO1S1MQ1IQ!sm&M!sm&Q1Kf4!sf19!sf1G!uj%N!sc-N!sc=:!sc-!vy$O!s^-O!s^=;!tC1!s%%!ws&PO1S1QO1S1R!ss-R!ss,g02JHS1Sp,2ds!sZ%T!t'/<!t'-2Q!sv%UO1S1V!sv-V!sv/0:nS1Wg01=SS1Xp,1pO1g01>\S1Y!t4'2S1ZO1S1[!xP$5eS1\g00WSS1]g00W5S1^f9O2S1_g00VYS1`f9g00WoS1a!tY'!uX&b!un'!u\$cO1S1dO2S1eO2O2Q1\Q1]Q1bf9O2Q1]f9!sd'1Q!zs%f!sl%gO2S1h!sW&_Q1hO2g02Kff?f>f=f9O4g02MBg009aS1if?Q!uQ'!sw$3O1g00<NS1jg00<mS1k!uk$dg!{7$1f:S1l!us-mg02NFS1nQ!s=,1S1oO7!{j$!u'%^f0O2S1pQ1`f0Q1mO2O2S1qg02OY!s^,f1O2pB0000i201jpB0120!sl$q!so+Q!t7/f!tP$rO2Q1`Q1r!v/'2!v/$O1S1sO1S1tO2O2!}]%pB1!sy$\g006@S1ug007HS1vp,3memfAO3!sC%8^S1wQ1ifAQ1Wp,1S!t&-!s%%!|Z$x!t5%y!s,%zO2S1{Q1j!s%-k!sA%|O1S1}O1S1~f@O5!uE$!t-+g00=LS20p,2sp!t71U!se$21!s,%2O2S23!sH11!s+'!y[%24O1!s$+2S25!t]1~O1S26O1S27O1S28O1S29g00=iS2:f?O1!tj3Q!t>32Q24O1S2;O1S2<O1S2=!t:'>Q!sr$?6S2?!sr?y!sU%@!sU%@CS2A!tIHGO1S2BO1S2C!tA'D!sj%APS2E!sjH1Q1!up$FO1S2G!vF,H!so%B^S2I!so?!um$JO2S2K!sX%ClS2L!sX>2!t/&M!sU%E:S2N!sU?=!sU%O!sU%FHS2P!sU?C!sU%Q!sU%GVS2R!u5?:!sU%S!sU%HdS2T!t+?<!sU%U!sU%J2S2V!sU<OO2S2W!sP%K@S2X!tV?8!t#%Y!sU%LNS2Z!sU+g00M\S2[fAQ23Q22!}J$Q2[fAp,1Sg00NaS2\O3!#=0$OmS2]Q1CQ1A!}{&0O1g00P`S2^Q1@O1S2_O3O1S2`Q!sP'fCf1O1Q!s?%!~y%i211x!~~$1O2!s$Ag01A\S2aQ1>!s%$\g01B6S2bQ1ig01C:S2cp,2fxfDQ1EQ1<!#3C32!#:z&2!#;-,!s%%9!}v,S2d!~'-!s;+eQ1IO3S2ffCg01D<S2gO5Q!tA'0g00hKS2h!v=$2Q2S2if>f?O2S2j!t]4!tQ42dO1S2k!tD5l!tD&m!uI:!uF'!sb7n!sb&on010!s#$20!#Ak$QBS2pfCQ1KQ1{O1S2qg00SJS2rQ1~f@O2O3Q2gO5!xr%!#=a'0!#=a+!#47$s!t0&tO2S2uQ1KQ2hQ1BQ2jg02QOS2vf?O1f?!tO1!#?c$!s~$2h!sR$1FPS2w!t<21!#?|/2F!uK%x!tA&yO2S2z!#?f$RiS2{Q1B!#:A+Q20Q1WQ!#>n'f@O2S2|Q!#<Y%O2O3!#A90!t;-!#5B$}!t6&~O2S30!uQ$!t13|!sk%!#;+&Q16Q15O1S31!uQ%g01EHS32f0g011AS33Q31Q2tQ!s/%!t?,GO1!t<$!s?&2y!s/'~g00\@S34Q31O1S35O3!s$%S36O2Q2wO3S37!u<,2f1O2S38Q1DfFf!u]$!|u'21r!|u$!|[&i231RpB0123O2f;Q1uQ!#<}'C!wO&wQ1ifDQ1{Q1~fC!#3Z-DQ25Q29Q2:fB!#3t0DQ2>!s@$?!s@6@!s@$A!s@6D!s@$E!s@6H!s@$I!s@6K!s@$L!s@6M!s@$N!s@6O!s@$P!s@6Q!s@$R!s@6S!s@$T!s@6U!s@$V!s@6W!s@$X!s@6Y!s@$Z!s@,2[fD!#6p1Dp,1SQ!#6k%Q!#6?-F!#6?3!#6:H!tQ,E!x>&D!tf/E!x>,C!u$1E!x>,!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'C!x>-E!x>2E!x><G!x>XQ!#;K,Q2bQ1i!#9~'HQ2ffGQ!#::0Q2h!tG$ifBfCO2S39Q2mQ!#8f2Q2pfGQ2qQ!#8T$D!#8T7!#84-39Q2vfCO1fC!#8/>39Q!#8&02z!#6M7!#7X1DO2S3:!#7X9!#7883:!#78131Q!#5u'!#5l$J!#5l-!#5g-!#5b'0!xJ&G!|7&F!x_/H!|7,F!xy1H!|7,!s@5!|7'!s@5!|7'!s@5!|7'!s@5!|7'!s@5!|7'!s@5!|7'!s@5!|7'!s@5!|7'!s@5!|7'!s@5!|7'!s@5!|7'F!|7-H!|72H!|7<J!|7Y!tO+I!x#,G!ti1I!x#,!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'!s@5!x#'G!x#-I!x#2I!x#<K!x#V!#56=LQ2ffK!#56;FfGO2S3;!#56:K!#56+H!#56D;Q2vfGO1fG!#56?;!#56WHO2S3<!#56P<!#56CN!#56KK!{x,I!xb1L!{x,J!s@4!{x'!s@5!{x'!s@5!{x'!s@5!{x'!s@5!{x'!s@5!{x'!s@5!{x'!s@5!{x'!s@5!{x'!s@5!{x'!s@5!{x'J!{x-L!{x2L!{x<N!{xW!tM+M!wc,K!tg1M!wc,!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'!s@5!wc'K!wc-M!wc2M!wc<O!wcT!#4[=PQ2ffO!#4[;JfKO2S3=!#4[:O!#4[+L!#4[D=Q2vfKO1fK!#4[?=!#4[WLO2S3>!#4[P>!#4[CR!#4[KO!{\,M!x`1P!{\,N!s@4!{\'!s@5!{\'!s@5!{\'!s@5!{\'!s@5!{\'!s@5!{\'!s@5!{\'!s@5!{\'!s@5!{\'!s@5!{\'N!{\-P!{\2P!{\<R!{\U!tK+Q!wG,O!te1Q!wG,!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'!s@5!wG'O!wG-Q!wG2Q!wG<S!wGR!#3{=TQ2ffS!#3{;NfOO2S3?!#3{:S!#3{+P!#3{D?Q2vfOO1fO!#3{??!#3{WPO2S3@!#3{P@!#3{CV!#3{KS!{@,Q!x^1T!{@,R!s@4!{@'!s@5!{@'!s@5!{@'!s@5!{@'!s@5!{@'!s@5!{@'!s@5!{@'!s@5!{@'!s@5!{@'R!{@-T!{@2T!{@<V!{@S!tI+U!w',S!tc1U!w',!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''!s@5!w''S!w'-U!w'2U!w'<W!w'P!#3C=XQ2ffW!#3C;RfSO2S3A!#3C:W!#3C+T!#3CDAQ2vfSO1fS!#3C?A!#3CWTO2S3B!#3CPB!#3CCZ!#3CKW!z|,U!x\1X!z|,V!s@4!z|'!s@5!z|'!s@5!z|'!s@5!z|'!s@5!z|'!s@5!z|'!s@5!z|'!s@5!z|'V!z|-X!z|2X!z|<Z!z|Q!tG+Y!vg,W!ta1Y!vg,!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'!s@5!vg'W!vg-Y!vg2Y!vg<[!vgN!~c>\Q2ff[!~c<VfWO2S3C!~c;[!~c,X!~cECQ2vfWO1fW!~c@C!~cXXO2S3D!~cQD!~cD^!~cL[!z`,Y!xZ1\!z`,Z!s@4!z`'!s@5!z`'!s@5!z`'!s@5!z`'!s@5!z`'!s@5!z`'!s@5!z`'Z!z`-\!z`2\!z`<^!z`O!tE+]!vK,[!t_1]!vK,!s@5!vK'!s@5!vK'!s@5!vK'!s@5!vK'!s@5!vK'!s@5!vK'[!vK-]!vK2]!vK<_!vKL!~'>`Q2ff_!~'<Zf[O2S3E!~';_!~',\!~'EEQ2vf[O1f[!~'@E!~'X\O2S3F!~'QF!~'Db!~'L_!zD,]!xX1`!zD,^!s@4!zD'!s@5!zD'!s@5!zD'!s@5!zD'!s@5!zD'!s@5!zD'^!zD-`!zD2`!zD<b!zDM!tC+a!v/,_!t]1a!v/,!s@5!v/'!s@5!v/'!s@5!v/'!s@5!v/'!s@5!v/'_!v/-a!v/2a!v/<c!v/J!}K>dQ2ffc!}K<^f_O2S3G!}K;c!}K,`!}KEGQ2vf_O1f_!}K@G!}KX`O2S3H!}KQH!}KDf!}KLc!z$,a!xV1d!z$,b!s@4!z$'!s@5!z$'!s@5!z$'!s@5!z$'!s@5!z$'b!z$-d!z$2d!z$<f!z$K!tA+e!uk,c!t[1e!uk,!s@5!uk'!s@5!uk'!s@5!uk'!s@5!uk'c!uk-e!uk2e!uk<g!ukH!|k>hQ2ffg!|k<bfcO2S3I!|k;g!|k,d!|kEIQ2vfcO1fc!|k@I!|kXdO2S3J!|kQJ!|kDj!|kLg!yd,e!xT1h!yd,f!s@4!yd'!s@5!yd'!s@5!yd'!s@5!yd'f!yd-h!yd2h!yd<j!ydI!t?+i!uO,g!tY1i!uO,!s@5!uO'!s@5!uO'!s@5!uO'g!uO-i!uO2i!uO<k!uOF!|3>lQ2ffk!|3<ffgO2S3K!|3;k!|3,h!|3EKQ2vfgO1fg!|3@K!|3XhO2S3L!|3QL!|3Dn!|3Lk!yH,i!xR1l!yH,j!s@4!yH'!s@5!yH'!s@5!yH'j!yH-l!yH2l!yH<n!yHG!t=+m!u3,k!tW1m!u3,!s@5!u3'!s@5!u3'k!u3-m!u32m!u3<o!u3D!{S>pQ2ffo!{S<jfkO2S3M!{S;o!{S,l!{SEMQ2vfkO1fk!{S@M!{SXlO2S3N!{SQN!{SDr!{SLo!y+,m!xP1p!y+,n!s@4!y+'!s@5!y+'n!y+-p!y+2p!y+<r!y+E!t;+q!to,o!tU1q!to,!s@5!to'o!to-q!to2q!to<s!toB!zs>tQ2ffs!zs<nfoO2S3O!zs;s!zs,p!zsEOQ2vfoO1fo!zs@O!zsXpO2S3P!zsQP!zsDv!zsLs!xh,q!xN1t!xh,r!s@4!xh'r!xh-t!xh2t!xh<v!xhC!t9+u!tS,s!tS1u!tS,s!tS-u!tS2u!tS<w!tS@!z;>xQ2ffw!z;<rfsO2S3Q!z;;w!z;,t!z;EQQ2vfsO1fs!z;@Q!z;XtO2S3R!z;QR!z;Dz!z;Lw!xL,u!xL1x!xL,v!xL-x!xL2x!xL<z!xLA!t7+y!t7,w!t7-y!t72y!t7<{!t7>!y[>|Q2ff{!y[<vfwO2S3S!y[;{!y[,x!y[ESQ2vfwO1fw!y[@S!y[XxO2S3T!y[QT!y[D~!y[L{!x0,y!x0-|!x02|!x0<~!x0?!sc%}!ss2}!ss;p+01@!sv<!x~=p+01AQ2f!sf$!y+<zf{O2S3U!y+:!sc&!y/'|!y/EUQ2vf{O1f{!y/@U!y/X|O2S3V!y/QV!y/Cp+01C!y2F2[!v+&!w~/!w+$!x%?C!x%=!sg+B!sg?D!sg:!xhAE!xh&D!xh<~!uD$O2S3W!xk>D!xk+!u`$!xnEWQ2v!t$%1!s,$!xt@W!xtW!tW&S3X!xwQX!xwGG!xwLD!w{?!$gO:g02T<S3Y!yM%+01BO2g01@[S3ZQ1]!s=/Q1`!s0$!ue&Q2i!sD/O3!s7&!sF$CO2S3[!vq$!sm'C!tr$!sm+!{L%!#36BL!yL&!$ZP8f2!y?>K!y?0!$ZLCf2!y>&G!x?%!$ZQ>f2!y=[HO2S3\!y=Q\!y=G!$ZVD1!wN&!sU$EO2g02T^p+01FQ!%<'+2g02UES3]!wl&!sB0Q1]!s5,!sD$O2O2Q!sS+G!sS@G!xZCN!xZ&M!xZ4m!xA&M!xA0J!xA?!x9$IO1!w~0g00hkS3^!x+$S3_!x/VJO2S3`!x/Q`!x/GP!#>KF!w,$H!wv11G0S3ag01GQS3bg01HZS3cQ1!}C$Mg01IaS3d!w#$g01JfS3eQ1BQ33Q!#85%!s0%+01J!s1%Q1^!s/4!%>i&!s5&!v0'!sW=!s/<!u8%!s:&S!sn9!x&$Q34Q1B!vW$!s$>g01KCS3fO3p,2F1g01LKS3gO4S3hO3S3ig01MPS3jQ3^g01W3S3kg01U8S3l!%;j0!s%~!s%,29O1S3mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3yO1S3zO1S3{O1S3|O1S3}O1S3~O1S40O1S41O1S42O1S43O1S44O1S45O1S46!%1P%47O1S48!%1d/49O1S4:!s2%;O1S4<Q3lQ!s=%=O4S4>Q33Q3bQ3jQ2wg02UeS4?Q!sM&:O1S4@O4S4AQ34Q3bO1O3S4Bf3Q1]g01\JS4CQ3hQ4=O2Q!s1&<O2S4DO2eQ!zo,!s?$>O4eS4EQ3a!t?$iQ!s|,!{m$Q4D!sj'@O2S4F!sj6AO4eg01_]S4G!sl%O2S4HO6O6g01`>S4I!sV/!uR%4>Q4BO3O4S4JeQ4Jg01aFS4K!sg$!t-'NQ!|^%OQ!|Y<KQ!|Y~!|Y/IQ!|YEJ!|YIQ!|T+Q!|O$4LO3S4M!v8'A!s/'>!xO/NO3S4Of0O4Q!vn+NQ4LQ4OO4S4PeQ4Pg00TGS4Q!#5I%!#5F%!%4-&H!%5?$4RO2S4SQ!%R3-\!sX9M!sX&TO2S4UQ1Kp+01L!t^%V!s\<N!s\&WO2S4X!s\&K!s\%Y!s\<O!s\&ZO2S4[!s\&J!s\%\!s\<R!s\&]O2S4^Q1TO3S4_!sU<V!sU&`O2S4aQ1[O3S4bg00XLS4cO2S4dO2S4eO2S4fO2S4gO2p+01HQ4QQ4VQ4gp+01G!s4$YQ4fp+01F!s4$\Q4ep+01E!s4$_Q4!zw$D!s4$bQ4cp+01CQ1IO4!s$,!tu,!wU$!|w$!s]$P!{V=LQ!{V~!{V/!#:B'!{V>K!{VZhQ3lQ!#6$$iO2S4j!zD1!z%$Q4CQ!sO&6O1S4kO2!sL2X!sL,4<!sD4[!sD-=!sD4^!sD-@!sD4a!sD+g01SoS4l!tV$7O1!s-$8O1S4mO2S4n!sa&4c!#?%$!s$%S4oeQ4oeg01bUS4pQ4h!xD&3g011aS4q!%UB$c^S4rO2S4sg010aS4tQ1BQ4rQ1HQ4iO4Q33Q4sQ!s=,MQ4k!s=6NQ4<!s=6OQ4=!s=6RQ4@!s=6VQ4nO4Q34Q4s!x@1S4uO3S4veS4wQ4vQ4Q!vJ$]Q1^p,1SO2S4xQ1!$:7$1aQ!%Y^+cO1S4yO1S4zO2S4{O2S4|O2S4}!sg$!sj'+01MO2S4~!#BV%MQ1eO2S50O2S51!sQ/!{K+O2S5!%W<$!{\'!t+$53O2S54!sY1!{o'O2S55!sZ$!|%+!t6%6O2S57!ta3KO2S58!ta&K!uI'!%[K$59O2S5:O2S5;!t;1!#D_+S5<!t;$S!t;1=O2S5>!t;3LO2S5?!t;&LQ!t-%@O2S5A!ys$S5BO2S5CO2S5DO2S5EO2S5FO2Q4QQ4xQ4|g00V1S5GQ1bQ!w5$5H!tM$^Q1bO2S5I!tp&4zO!vW%^!vQ$!#G,'000S5J!u='!sY$KQ4cg00XhS5L!s}%f1O3!%\0&42HapB0124S5MQ!sS$!t1'!s~/!sF$NQ!tg%1dO2S5OQ!t\+1d!t\+1e!t\3P!s|&!tL%1d!tL,!tF'Q!tF0!sh0!sF$Rp-0Q1BQ34g00\`S5SO1g00]LS5TQ!s3'lS5UQ1Bf!wz$Vg00^JS5WQ1B!sE$^hS5Xg00_LS5Y!s;'`7S5Zg00`VS5[Q5[g00a6S5\g00aVS5]Q!sQ&Q5ZQ!sG$Q!sB$b:S5^!sB;^S5_!%iJ$cIS5`!#6j$O2S5ag00clS5bg00dSS5c!sA$!{P$dO4g00e6S5eO7S5fg00eVS5g!t27f3O6S5hO7S5iQ2^Q5[O1Q5fO8g00f!u$-\O2S5jg00g?f0f2g00h1S5kQ2hQ3!t^$l!#OJ'iKf0f2O2Q3^O3dg00j!%bs$^f1O3O4S5mi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!xN$8i294__p!s4%9S5n!x<&1\Q1p!wu%o!%d,%!s3$p!xk-8!s+$9S5qf0!sJ$!%bD81!s+1LO1!s$5S5rO2!#3f%sp,!~/$HSO3S5ti2:7__arith!u7$:i2;7__sat22!s7$;i2<!s7&3!s7$<i2=!s7&4!s7$=i2>!s7&5!s7$>Q5HQ5JQ5MQ5NQ5OQ5PQ5QQ!{2-!zx$Q!{$&Q5VQ!zl&Q5X!xg7Q!zN9Q5hQ!zL9Q!zG'f:S5uQ1BQ5dQ!zP%5rO2S5vO3S5wQ!zP$l3S5x!sA$!zq%bO2S5yQ10Q4yO1O3S5zO4Q!z^%{O7S5|!z;,!tL>Q5dg01Z8S5}Q!sh-~O8Q5jQ5m!yg%!y[%!yR%!yJ%!yB%!y?+f1!xk%f0Q!x4,60O2S61Q1`f1!#4[2!yN&f0Q4x!xZ/6!x>%:!xD%!x9%!x-%!w{%O4S63Q4QQ51Q5!#DA$~Q50!x:;Q5nQ!zY%`p+01R!#4j$+01Rp+01HO3!t<A!y9~!y9O!y-$}Q!xn&!xc$1c!xc$64!wy'65O7!x`+65!x-IS66!x10`f0Q!%q]&`f!#<9%67!~N668!~N&^!vl$!vsOO4!x-$4Q5E!s/$2Q53!w/~!w/1!w+@a!w+$d!vq&Q5h!vq-5f!{yR!#<]$f0O2f1O2Q!#646!#61&!%th,m!|K+9!s<+p,2HW!zi^!s%+!tg$!s%-33Q5Sg01gUS6:g01hAS6;!#GY$hjS6<Q1BQ26O2S6=Q!s?$Q!s:%1~O2S6>!s:1|O2S6?!s4'kO2S6@O3S6AO3O3S6Bg01iSS6CO2!x='O3S6D!xB'g016jS6E!sx$!s+$!#>l$4O2S6Ff2g017HS6G!x'$O4S6Hf1!sO05O2S6If3Q!sJ+O4!y<{bQ!#>\%!tl$J!yG+!suWu!uh$J!#7~&gO2S6KO3!zI$!t3%!%uk%2S6L!t8+!#?a87O6S6MO7!zv/!upQ!s~98O6S6N!u?B!t{%7O2S6O!vA$!#9E&!t\s9O6S6P!vuG5dQ6LO3!t\~\f:O6S6Q!t\H!v@%2!x=+RQ5v!tl>~O8!s$%!#3~@i2?4__x!#jv$?i2@4__x3!s4$@i2A4__x4!s4$Ai2B4__x5!s4$B!#4^$i2C4__p!sd%Ci2D4__p!sd%Di2E4__p!sd%E!#3P>!#Mz&f4!$0v%`Q1Wf4!{5&Sf2O2f5!$&z%f7Q1]f4Q4{!s7'9!#>{%2!se$!s>,;!s>&4!#?;+!#:8$4!#Mj3!s+2!#6a&?!s+$@!s+$A!s+$B!#6y$!s+$C!s+$D!s+$Ef0Q4x!#M:&!#R]+6TQ1]Q22p,2spO2S6U!tc$m!#;b%V!#p\,!&%,$!$I%$!#7b+4Hstrp,3Hspp,2HW!#@x$=!#;jBS6WQ4QQ57Q5D!s/$5Q56!#@uD!wA&!#T&-gO2!#9N$6VO2S6X!u$/!tk$!#A<a!#9?&Q6:!#8`&?!#8i0!&+n%2S6YQ!#8c$ZO3Q!#8Y0!#=r'!#8Q42O2S6[f2!#8$+f1!s2,!#82Z!~+94O6!#7m]5dQ6KO3S6\Q5}Q6O!#7U'!sa?!#6+$!#CP'!~b0!#COI?!#?b0BQ1\f!}>-0!xs$f!#zc$!#C]%!|Y$!#Ca5?!#@%'55!{M$!yC34!zxE]!zo$;Q5C!s/$8Q5:!zxE]!#`J$!#38$^!s3$p+01F!#Hr~!#HrrbQ6K!#7o5!#IQE!#O\$9O2!se'!#I6I_!#NA0!xY&!#I6&59!#N36S6`!#I3-P!#I3$!w4I!#I3%>Q5B!s/$<Q5=!xJD5=!$%p,,5Hlook!xE[Q66Q68f0Q5<!s{UO4S6a!u-$AQ4c!s/$?Q5@!#KD~!#KDLyQ5b!#KD+S6bQ5hO7S6c!#KJSS6d!#KM,]Q1bf0O2S6ef1O2S6f!#KS7S6g!}=+Q!y\$!s0$p+01G!ws]_Q!z'+b!sv$!s}OO4!#r$1O!#hA/g01j?S6h!#r+%Q!#r+<MQ!#r+~!#r+,!#{m'!#r+=L!#r+HS6i!#r/26jQ45O2S6k!#fL$6k!#Ac+!#j:+6hQ6jQ46O2S6l!sO&lQ!&Gd,!sO27O2S6m!sO&m!sx>8O2S6n!sO&n!sx>9O2S6o!sO&o!#5,$!sO8:O2S6p!sO&p!sx>;O2S6q!sO&q!sx'!#rm0O2S6reQ6reg01kDS6sQ6jQ33Q4qg00k4S6tQ1BO2S6uQ4tQ!s4$Q45Q4{!#q\$!s=06Q1e!s=67!sT98!sT99Q59O4S6v!s@4:!sW9;!sW&wQ34Q6uO1S6x!y+3yO2S6zeS6{Q6zQ4QQ!~E,^!yB%1k!~M%|!vN&|Q!&Ir$S6}!~I$!#rI$!s\4!#C+$!sa%~!sa&~!#fH3!s%/s!#fA370O1S71!t<$72!t<%S7!#w_$!}L$3HF0f0O1Q6}eQ6}epB0121Q4QQ!sL$!sJ'1!sJ$72eQ72!sJ'!~i%S74!u52g01lNS75!~e&S!~e=OQ!~e~!~e/!#3v'!~e>N!#}kX76!xN%3S77!wk%77Q!&OB'!xK5Q75Q76!xL-3S78!s_&8Q!wq%!s_&!|]%S79eQ79eg01mTS7:!vu&R!vu=N!vu~!vu0L!vuFM!vuZ;Q!}C21kQ1t!}Z5!vg&Q71O4Q!}T%S7<O2S7=eS7>Q7=Q4Qg02VWS7?!$2^%RQ76Q4tg01ohS7@Q2hg02W`S7AQ4iQ1z!|s-1Q!&SS$!|\%BO3S7CQ2wO4S7DO4S7EQ1\Q!t#3Q!sz$Q7CQ3^O4S7FO4S7G!}'%4Q!xv&1{O2S7H!s4$!#q[$7BO2!$#/%2JO2S7IO2S7J!#ADti!#G1I!#_@$!#op01zO2S7KO3S7!#^<&S7M!#ebO!#tl&Q1Wf1!sw&NO2S7O!#A<4Q5t!#?z@S7P!v?1G!v^,Q!#|_+2JO!#|_&7I!#|_17R!#|_/2J!#|_37S!#|_/!sh0!sF$T!w_i!#s&J!wY17BO2S7U!#]P%!#nS'<O3S7V!wj+W!wjP6!#sG&1!zU%!zJ%X!wg6!#s$Bi2F!#x6%!t<%Fi2G!s7&7!s7$GO4S7Y!#5w+1WQ4C!|W$iO2S7Z!y8&[O!$Nq$WQ7Z!tb,O2S7\eg02XgS7]Q76Q7CO2eQ2hp-0g02YmS7^!}F'DO3S7_g02ZJS7`!}j-g02[OS7a!sO0bO4Q!sy&bO2!$St,101eQ7EeQ4QQ!~5$!~3$\Q7HQ7!z6$c!uC'z!wb&d!#~y&2[lS7e!tH+2qQ1~O4Q3^O3S7fO2!{107QQ7RQ7SQ!yu1Q!#LqofQ5{!#Rz-!sM97MQ7W!#RdDQ!#;/%pQ60!#Dg$7OQ7X!#RS0f0!#yW+!yRB!yG%!y<%S7g!w7$dQ7fQ1IQ4c!u|4!#\r%!v%,!|S?7KQ5bQ7U!#[Z'!uO9Q7df0!tt%i2H7liafas!#4B$HS7hg02\lS7i!xA+1{Q1~Q!#4C1!x8:!#3/~!#3/,7L!#7b&F!&bD$7jO2S7kO3S7l!u{$V!#X4O!#3%1Q7NQ7j!}F&!#3#U!xS1m!xJ%g02^<g02^gS7n!#={'1~!~c&!$X+$!tE$S7og02_AS7p!#>Q%7ng00kSS7qQ1]g02_f!sg,!s_&5k!v-'3!$[R$~Q7j!s<&!s{%rO<!yva!w9,!#mt$7s!w1$k!z-Do!z-'!#`i%HS7tQ1=!#3Z&{g02:dS7uQ1<f0O2S7v!#Dm%vQ1WQ1{Q7q!&jo$7wO2S7x!#5{$yf?f1g02`H!so+Q!sj%!tk$zO2S7{!sm$zQ7xO2S7|!}x&!s<'!t'&j!#OB%7}g02`oQ7{Q7|!sL31Bf!#<&$!wj$1S7~O2S80O2g02aXS81Q7{O1Q7p!vB$BQ1`!sY/!s4$Q1BQ8!$-'$!u]$82O1i2I1y!sK$I!t+'zQ7z!x#'zO2Q7xQ80g02b6!t%'!s%/W!t50!s19W!sS&!s{$g02b!#I6$Bg02c?Q1W!t^%O4O2i2J1m!s]$Ji2K1n!s1$K!uv${!yy'{O2Q7wQ7~g02cc!#F3&!s%$7q!wq$!tT86t!uK'qf0O!&t/$!sI$!zg$7rO<OBO<O6f0O4Q7}!#[7;!t8%!{/4!#lB$[!#k~-S83!#_,v7LQ5bQ6R!#kAHRQ5}Q7l!#f25!#`PVd!tI0S84!tLG5w!#lg+!#lZG!x?'!|d%Wf0!#@?$85!#lO$`f!yj$85!|I+!sQ%f1f2O2S86Q1`f2!#BI$5r!sH%!#lt4f0!}d&7O2p,1Sf5!#`;Bi2L3Hx!#3Q$LS87O2i2M2Hx!u'$M!ye%O8!#`R&7\!s+$!#@7%Q!#@2,1KQ7[O1g02dHQ20Q7!#Iz$O1S88!#@I%O2O2eQ!#B0/Q7CO4!#Be%Q!#B`+FO3S89!sQ3a!sE0:!#BV'8:!#BV5Ge!#Vx%g01n^S8;!sq/33Q4q!st%O2S8<Q7DQ33Q8<Q7FQ34Q8<O1O3S8=O3S8>O4S8?eS8@Q8?g020oS8Ap,2fxQ1ig022<S8BQ43Q33!$CL$!s/&2wQ34Q2h!sq%CO3S8Dg023SS8EQ4uQ6yQ8>p+01TQ!#TL5PQ!#TL~!#TL,!#U]'!#TL=O!#d&I8FQ3f!#TM&Q2e!&p{%2e!',y&<Q2eO2dO3S8Gp+01SQ2gg024\S8Hg01RfS8IQ2lO1S8JQ33Q4rQ3l!#=&$!s4,!'#~'8K!s<-|O1S8L!s7-}O1S8M!s7-~O1S8N!s7,26O1S8O!s7-7O1S8P!s7-8O1S8Q!s7-9O1S8R!s7,3mO1S8S!s7&4i!s/'k!s/'<!sR-qO1S8T!s@'n!s/'@!s/'=!sR-uO1S8U!s7-v!uz/3w!s40x!s4+!t>0z!sK0{!s40|!s40}!s40~!s4/40!s401!s402!s403!s404O1Q34Q4r!yM;S8V!s95W!sP7!sC'XQ33g025fS8Yg02dh!#Z#&~!$ZX%4Q8Y!|~%ZQ1jQ4;O1S8[Q!#f/25!#dN?!s%~!s%<70O1!s$?S8\!sGA!s$ES8]O1S8^!#jU8FQ8\O1S8_!#j]7!s\88Q!sT-!#jL7!sF/wQ!#`85!wL$8]!tm%`!#`E<!sB8|!s=9}!s=9~!s=826!s=97!s=98!s=99!s=83m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9!xh93!xh93!xh940!s=9!z'942!s=93!s=94!s=%!#re2!s$cS8aQ33Q7@Q7C!s/-4Q7@!#5L$bO3S8cQ34!#@n%7@O2S8dO1S8eQ8b!s?&!s%&rQ1BO2S8fQ6tO2S8gQ4rO2S8hO1S8iO9S8jQ4OQ5kQ4qg026mS8kQ5T!$v2$2S8lQ4tQ!s9,Q!sU$O4S8mO2Q1CQ8lg0287S8nQ1iQ!#AZ%^Q8DQ8Eg0299S8oQ2e!#AB$g00lVS8pQ1BQ8FO2Q8>O5S8qQ!$wK&8Q8mO3dQ5lg02:FS8rQ16f0O1Q16f1O!#pO$CQ16f2O1f1f0!%-M%BQ7uf3f2O2!s/%1O2O3S8s!#Gc$!sI,!$6#$!s/$0O2!sc&6f3O1!sA$!%-P%S8tQ8s!sB&4O1!t$$!sB&g02;Nf2!tJ%f0n20!#Ek&12!s-%0i2N2b!#Nc$Ni2O2b!$_d$O!#Oy$S8uQ!uM48tpB112N!s+$O!s+$KS8vf0Q1<Q2fQ1KQ2eO1S8w!#Oq%2e!wE%!uM$!sK%!uO$Q1<Q8wO2O3dO4i2P1HpB212PS8xf4f3!u/&L!%4K-g02<2S8y!#sS%U!#sS<QQ!#F,~!#F,,!#x['!#F,=PQ!#sSW8zg02=8S8{Q8jO1S8|!y[%\Q!'3P&Q!'3K$2>=S8}g02?FQ4ug02@OO2S8~Q8|O2O!'2n%9!yr%!%51,W!z:&9!%?`-2!w,%ASS92!#Ki%TQ8zQ8jO4!%8j4UQ!#G^$TQ2gO5S93!%8m,!$vS$!u;$BXS94!u;%95O2O1g02C[S96Q8z!se$g02DcS97!sJ&8!%97'O!%6j/!%:G/!xu+V!xu=R!xu~!xu0P!xuFQ!xuY99Q!xh0!x75Xf1O2S9:O3S9;!x:2Q!x5+UQ99!x5:V!%=y%U!x5&<!x5499Q!x$%Q96Q99!sv&!wn9!%?5@W!t:&V!%?5;V!%?5/S!%?5CRO1O!$}h%!%>zWSO2S9=!%>zO9=!%>zFY!%>zBS9>f0!{53X!{5=T!{5~!{50R!{5FS!{5Z?!{5C!&T;%S9@!{2<WQ9?!{2:X!yv&!&X<$S9A!{25?!{2/?!sv&!{23!wZ0Y!wZ=U!wZ~!wZ0S!wZFT!wZZBQ8|f1!wZ51D!#@0$S9C!wc&[!s5%DO3S9E!wf<XQ9B!wf:Y!wf&X!wf&F!wf+1!wf'B!wf/B!sv&!wf1!#3j@[!t2&Z!#3j;Z!#3j/W!#3jCV!#3jaWO2S9G!#3jPG!#3jF]!#3jDHf0!{0,[!{0=W!{0~!{00U!{0FV!{0ZIQ8|f3!{086!zy%J!vX&!%#,$9KO3S9L!{0<[!vV&\!vV=X!vV~!vV0V!vVFW!vVZM!}e:\!|Y&!&[~$S9N!|\+4!}e'M!}e/M!sS%!}e3!wT57!wE%O!wT&_!#8C&P!wQ<\!wQ&]!wQ=Y!wQ~!wQ0W!wQFX!wQZQ!wQ:]!wQ&\!wQ&R!wQ+5!wQ'Q!wQ/Q!sS%!wQ0!#66@_!t0&^!#66;^!#66/[!#66CZ!#66a[O2S9S!#66PS!#66Fa!z=%T!#69@Uf0!zv39!s_%VQ9TO3S9W!zm<_!zm&`!zm=\!zm~!zm0Z!zmF[!zmZX!zm:`!yc&!&];$S9Y!yf+8!zm'X!zm/X!sS%!zm1!vo/`!vo&a!vo=]!vo~!vo0[!voF\!voZZ!vo:a!vo&`!vo&[!vo+9!vo'Z!vo/Z!sS%!vo-!~\Ac!t-&b!t-&\!~_7b!~_0_!#7Z$]!~b@^!~bb_O2S9^!~bQ^!~bGe!#ArD_f0!z?,b!z?&c!z?=_!z?~!z?0]!z?F^!z?Z`!z?:d!y7&!&]x$S9a!y7+<Q!%W7-d!v>=`!v>~!v>0^!v>F_!v>Zb!|t/b!v0%!|t0!vW3e!vW&d!vW&c!vW+=!z|$lO1S9d!|p&d!|p0a!|p%e!t&&S9f!$6''!t5%!ss3!wL+e!wL=a!wL~!wL0_!wLF`!wLZgQ8J!wL+g!vX%8Z!wL>f!wL&!vj%S9h!vW+>Q!wD+e!wD0b!wD%i!sz&!#30$ef0O1S9jQ9fQ8uQ!#ir'mQ9d!#ij&l!#ij2m!#ij'9dO!#ij$!#ie%9k!#?C&!$,s$l!$,s,lO2dO3Q9dO3S9lg00jVS9mQ1=Q9dQ1=!uZ5h!uZ&!&^f$S9n!uZ+@f!%|p&g!uY0!t\$S9!&M]$O3i2Q1b!yw$Qf1Q2mf0O6S9p!t85g!t8&f!s_$!t5+?!#8y+f!t60c!#DZ,S9qg02EgS9r!#:-=i!t0&h!t01!#:',h!t00e!#EdCdO1O1S9s!#:']eO2S9t!#:'0S9u!#:-BtO3S9vO1S9w!#:4Bk!#E7$x!#:7<S9yf@Q4Q!~`'!xS-!zD$!x:'S9z!uX,1Df@Q2tO2S9{!v0,c!#=281DfAQ2yO2S9|!v7JdO2S9}!#=<9!sv%~O2S9~!v>8}!#=F=1Df!%Ye$:0!vA&!&cq9S:1f0g02FAS:2!uj+!%l;$2s!+>U+2s!|e%31eS:3O2S:4!#68/h!#68<d!#68~!#68-b!#68Ec!#68X:5g02F_S:6Q8XQ:!#cv$1!%pR%cO1f<Q:3O1S:7Q5k!ve$!s@'O2O6!w[&!vQ$!s='3Q!%sL,fA!y}%:8Q9sO3S:9!yt6B!yt%::Q!|J-!s>%~O2S:;Q!|7/S:<!y$3C!y$%=Q!|73S:>O2S:?Q!#5~$!ts%dO1!s3$CQ1=!#g-$!{e%e!{e%!#5F$S:@g02GdS:A!w0$=Q1K!sf'!&9l%!&5a$d!w\,O2S:B!s:2!&3h0S:C!$M'&=!{C&1KO2S:DQ!&7E$!st2E!&6Y+!s@0Q!%gD-!}#&Q:BO3S:F!tf&e!sp1G!&7N/f!sC1H!sv4fO2S:I!#:T$p!#6[$hQ1Bf!sC$h!uU=JO3!&43'g!t31K!$N_<Ii2R6!$d>$pB212Ri2S!s6%!$IW$Si2T!s6%!#;n$Ti2U!s6%!$KX$US:L!$wP$Q!$\7>!$M?@g01XnS:M!%S4-!$Lh>S:N!x7$CQ1Bf0f0!z8$!s>$Of0p+01jO1!$Ke$i2V;!$^s%_de!%cE$V!sk$P!$&'$!wC2gO2S:PQ!uJ+!uM6!$Q_E!$OME!u_+!%J\B!%8<D!$R<+!%8qJ:M!$QN,:Q!%J3D!s+$!$Py&8!$Pe$f2!#B:&f2f3O3S:R!~^+!$PM4!w+0jf2fQ!%>9/!wZ-n200212Q!{C&11000!s'$i2W2b!$P`$W!s+$QO8!#47&!#3d'9sO3eQ:8f0O6Q4QQ:<Q:>Q3_g02IMS:S!$Ma%2h!$P'$f0Q4cg01^3S:Tn01!tF%!|`$i2X1!%#S$XQ1IQ2w!sy$:Tg02Ii!#6C/CQ2yO2!#=6I!~=$U!#@G1:V!#6{-CQ2~!sv9:U!sU%WO3O2f0O2i2Y2H!v2%Y!$s:$!#7G$f;f1g02HAS:Xf1Q!+:9+5O3Q36Q5lf0O5O2i2Z2Hr!u\$Z!s+$2O4S:YO4i2[1A!s~$[O4O4i2\3Hms!s7$\!s+$Pi2]4__rc!s4$]!sc$\i2^4Hinv!s4$^!$]A$n21!x,$01012!#4a%!x\%i2_3Hf!tL%_!sSE`2H!+:q$`!sRC!s+$3!sL'0!sL-!sO%!u%$Xi2a4Hsok!s4$ai2b3Hfb!s3$bi2c3Hv!s3%ci2d5Hpin!ut%di2e4Hsc!sk%ei2f3Hs!u{%fi2g2C!#DK$g!#3e$!&C'1HO2!&6s,!&8@,3^Q!&8;$4@O4S:Z!$:='3S:[Q!&7Q-!sB,!%;O$4FQ!&826:ZO4eQ!&76$Q!&719:[O3O4S:\eQ:\Q!&7+$!&4?':ZQ4NO3S:]!&4+5:]O4S:^eQ:^Q!&#D$!%3F$!%%$$8@Q8?Q!$Ws+Q!$Wn73^Q!$Wn'O3S:_Q!$Wf3!$UN3!$U4+Q8HQ!$Tz9!$Tm'!$Te'!$T]'!$TU'!$TM'!$TE'!$T='!$T5'!$T,>@Q!$P`?:`Q8ZQ8[Q8aQ8cQ!$A[$8iO9S:aQ:]Q5kQ!$@u3!s@$O4S:b!$@u&Q!$@p1!vA%!$@J/:b!$@J$Q!$<[<Q8yQ8zQ8{Q:aO1S:c!$9t7Q8}Q8~Q:cO!$9`':dQ!$9I3Q!$9D0:a!#]6'!$9&7Q94!tD&e!#Uy&!$8x%Q97!s@&fO!$8sH99Q!u20:dQ!$5|B!tm/!$5b7!te,!$5b&!t]:Q!$2@09?!tZ5!$/LA!tZ/!$/27!tZ-!$/2%!tZ4!tL'BQ:c!$+U,:dQ!$+2B!tL/!$'p7!tL-B!s\%!tL2Q!$$N&9IQ:c!#}q,:dQ!#}N?9M!tL0!#zW7!tL-!#zW%!tL3!t:,!#z7>9Q!t:0!#w@7!t:-!#w@%!t:0Q!#ss&:dQ!#s\?9X!t:0!#pe7!t:-!#pe%!t:1!#pe09Z!sx0!#mn7!sx-!#mn%!sx-Q!#jF29`!sx0!#gO49b!sx/!#dr%!sx0jQ9fQ9kQ9lQ9pQ9qQ!#[r$!#XI&9zQ:1f0Q!#U?$!#To':5Q:6Q:`!#R5,TQ!#R#+T!#Qx1T!#Qq$:9Q!#P?+TQ:@Q!#Oi0!#T4,:CQ:DQ:EQ:FQ!#Mx':HQ!#MP&!sQ/!#M0$:K!#IM~6R!%Sv/!#IMB84!sH+!#HNS1]!#@h$Q86Q!#HB>p+01j!u~,!#HB>Q!#Lb':NQ:O!#H~-!#M`&!sY3!#Hu;!sO$!#Ho3T!#Hh0:Y!tY&[O4!s0&!#E,%!s+$!#D}%!#DuH!#DnH!#Dhn!s+$a!s+$!#DR%!s+$d!s+$e!s+$f!#D4+i2h1si2i1ln200112h01021112i!s'$!sV$hi2j2C!$Te$j!#QQ%p+01Ep!&fU%!#D/%!#Ck&J!#^b%K!#^b<GQ!#^b~!#^b,EQ!#^bDF!#^bYgO3S:h!&Xc$Q3kQ4<Q4=O4S:iQ!&X}/1VAS:jg01OKQ2JQ4l!s%$<Q4nO2S:kQ8Ig01[lS:l!#N6$1S:!+v-$:nQ8IQ1^O1O4S:o!s|/Q:jg02eoS:pQ:pg02g8S:qQ:n!s|$Q:qQ4<!sc$F!sz+rO2O2Q:rO2S:s!t#/t!t#2Q!tb$!sE+u!sE4p!s%$qQ:k!t<3^O1!t4-v!sm/w!sm%g02hAQ7AQ:kQ!ug&!ts+3S:xQ7CO2S:y!sT+iJS:z!sT0!$j?$g02jSS:{Q1k!vq'm!&\F$:|Q!v_'}O4S:~!u7&!sm%1^!$k%'!sc%:|O2S;0O4S;1!#LJ,;2O3S;3O3S;4O3S;5O3S;6O3S;7O3S;8f!&\|$CQ:g!tE$!s1'=O2!#La/JQ:gQ:iO4e!|6&:hQ:oQ;7Q9m!zH$WQ1W!zE%1ZO2S;9!u`'O2S;:Q1B!&r+&Bf0Q1^O3O1i2k1z!}F$k!#5r$!%zP;!%t^2!&-I1}O2S;;Q6AO3S;<!%tY3S;=!%/@2Hf1!%t[%3O2S;>O4S;?!%/EY6b!%tK:6O6S;@O7S;A!&$RZ!%N>D!&,;'S;BQ6MO7S;C!t<{!#^I,S;DQ6NO7S;E!uR~!%w8&S;FQ6PO7S;G!t<'g01]OS;H!t&VuQ!%M;/!&1H$RQ6LO!|7$I!%=2%!{#-JO3S;KQ:MQ5a!%2]&6!&'uH!#?@$!s+$@!s+$A!s+$9!s+$C!s+$D!s+$!&'7=\Q6ef4O2S;LQ1!%Lv%!zx%Mf6O2S;N!s=$`!s=&f8O2S;O!sQ,6O2f:O2S;P!#CB&W!&'v%Wf5f6O2O2S;Q!ug/R!}Z$Q:T!#A41!s+5!#AF'!s+$!&'A-!&';85sQ69Q6X!#jg%H!%y8$;Sp,1S!#;o,!#<0&!sJ$f}!&&v'!&&p'<S;T!w-$!#Ao%!#3f'Q;:!#3g%eg00Z=Q;:!%QU$;Ug01YU!s6%!#3x1!w61!#3~:<!s;$qO2S;V!s:1pO2S;W!s:1mO2S;X!s:029O2S;Y!s:1!wt$Z!s:'=Q6@!#=G/!#4{$!tX8oO2!s71n!s7,>!sn+!sh$S;[!sk&!s/+!st+!uC+!u8+!u,+;YQ6Z!tY@!sc?;!uB-!tT&\!tT3!s/,\!#7Y+!s$1Q!&,B66Ff2!#7j%!{i$]!&,=$!&,d37O2f5!&,a,!&>o/S;^!#K[_!%~L%cQ1BQ2FO2S;_!#4`'`!#5nY!&;1B;_!&$G/S;aO7S;b!t<[bQ6Q!&;j[;B!&0L]6L!&0L$;cQ5}Q!&B5'S;d!#<?:;O6S;!sI$f!u%Dg017fS;g!tl\OQ5vO3S;h!%EwM!#9B+JO3S;i!#:c/O7S;j!w/C!u#X!z>%4O2S;k!tA0!y`BhQ5bg015mS;l!s7$k!#;A%22O2S;mO3!u1+!#={v;mQ5bQ;!%RQ&S;n!sVB!uS$!&W]+;o!zw]D!t9Bi!t92p!t9]F!wLF!t9/q!%LFba!vu$!#3#+r!tOBKQ5}!%[',7!#@g&!s$,!#@qWBi2l4__x6!s4$li2m4__x!sZ%m!#A;5!#<z@1`f0!#88$sQ1\f8Q1]f7!&5T%S;t!#@{&bf!s6$uf:!%M_&Q1^f5O2S;v!#A[&Wf5!#?\%wf7O2S;xf<O!,;#$6PS;y!%Ng%7Q5r!&FF$!s7&5!#B7$zf7!tC%{Q!sR$f:f8!sJ+8!&`Z$;|Q20f:Q!$:-&!tY&22f;!sQ$f;!&'?-`Q1^!sj/!sK$!sF-!u:$;!sF+;!&GF0!%j7,1Wf9Q1Wf:f;!#Qx$!#CX+}O2Q1`Q;}!%j6%!#C_C!#CwT!&H:$l!s+$m!#D14f0Q6VQ;S!t}%p!';Y$S;~!s0$!&Gt0!#D592f|!#D9,8Hdisj_SWp,9!s1%spS!&HH3C!#DS-O3S<0O6!#DZ,U!#DZ&!s:,!#Ra$:n!#Rl'!#Uj'S<1!sR%!#Rv1o!#Rv0tQ;6!#Rv%!#RY0g02k\S<2Q<2!$3:$g01A?S<3f0Q1ZO2!%b^'1^!'CY2hQ1BQ<3!#\e$!%al+<4!sZ<S<5!sx,O2!u^&!|z$kQ9m!%Q`%2h!uo,!tg-f0!s~>6Q!t%=Q!t%?1^Q<6!s`<S<7!%l#I!#O\V7s!#N}1!%e8;!#M9%!uu+!#Lv,!%eQ&!s+$H!uU61^!uU6eS<8!x&&!+<m,S<9g02l:S<:!#xu%<!,1_&!%i8'!|3&!tK%!s>2FO2!s^'4!s^$!sL%g02lUS<;!t<2!#L^'Q1!%mhV!&?|-!w+B!#kl-!%mGPf!uX-f1O!%mC5f0Q;S!#Oy%O3S<<!~;04!~8/!wY+!|I&9!{7>=!w{7Q<3!}u$ZO2S<>Q!wl,>!wl,Z!#^7+G!sP&?!#6s,<@!x&0ZQ;:!w{,3Q<@!~T%!x',Q<;!tB'!ww0!#QE%!%e}<;>O4S<A!&F#|!&bjC5O6O7S<B!y>I!&SF+RO3S<CQ!&+x+!#J:&<CO3S<DQ;J!#E]+!#?oR9!#?50\Q;uf3O2S<E!#<9%!%e;$<F!#<'%3Q<FO2S<G!x3,!zE6!#;@-!zQ-!#:U5f}O5S<H!zdC!za&>!#8N<!za:;UQ!#:n0!sv03Q;U!#9NA!s~:!#;R2sO2Q!#;B9t!#;B0uQ;5!#fLA!#ee,!#eKD!#diD!#cuD!#c%D!#b5+!#9RW;I!#aQ~!#aQ>;LQ;NQ;OQ!#`i';Q!#`IxQ!#_U:!y9&kO2S<I!y<;u!y<1wQ;4!#>g><6!#A$2^O2S<J!{/<!#?uE<7Q!#<u-!sw$K!#7},!+6<%;~!#7X,^!#<W1J!#7R0!sq,!#}s%6dQ6gQ!#:5NK!#:5=L!#:5;9!#9c%M!u6-M!#:5-<?!#9p29!#9p/?!#9p79!#9pJ!#9`D!#8WJ!#8I$<D!#80h!#7~$<FQ<G!#7^BQ!#7=KM!#6==!wi7S<NeQ<N!#6D4v!#6D<w!|-1yQ;3!#hpD!#e`2Z!#g~07O2S<O!#eb,!sC%?Q6Y!#fP06D!#e:4H!#d{1;]!#dt<!#7jC!#d9[NQ;a!#Yo[6bQ6P!#cau;dQ6Q!#^RF!#`|,!#bf\;IQ7sO3S<P!#AZ+6OQ7K!#AL'!#bqGOQ!&CH&!#[_'!#[/-!#[#X!s+$l!#:S5!#Zi>`f0!#YJ$!&xh%6!&i9'\Q;u!,}}$\Q!#ZL$;x!#Wo%!#Yb&!#C-%5Q1Wf6!#Y~%<Q!}9/Wf8!&#g$!#Z0+!&Lg$WQ<!#u9-<R!#XTG!#X<H!#X68!#X%%!#W|YO>!#<^/!uu+<I!ue0!$'8&iO2S<S!uq0Q<S!ur,I!#FQ-!$'b5y!#400~Q;2g02m5S<T!sN+!$4E'1mQ1oQ20Q;:!s;+O2S<UQ;:!$2{$1k!wq%!$YR0FO2S<V!wL/WO2fy!#5AA!#5>';<!#ud8=!#uK,Z!#tX,!#sU+S<X!#58B6I!#s-=<Y!#5;|MQ;aO7S<Z!#5>]NO7S<[!#5As!#Ft@c!&{<06PO7O7S<\!#i4f!#nN$K!#P-%]!#5AG<]!t_0!#56+!#54]!#5-I`f0f4O2S<^Q1\f6Q1]!#h2%O2S<_!#51%8O2S<`!#54+1`Q;w!$&{&O2S<a!#fK+20Q;Rf5O2S<bO2Q1`Q<b!#5F$!#4[]!#4UB!#4QGO<S<c!#4I-S<dfxQ<UQ<d!#G/'!}r,!#Dh=!#nSA:M!#vN+<]!#;5,!x;K!wf-!#`a$WQ1Wf0!#U:%e!#45-fQ1Wf1Q20Q<!+jZ$2!$nq&!vo/f0!v@;O3S<g!#7V/!$M/%B!#5e&O1Q1oQ<WQ<U!$u=&B!#Hp&oO2S<h!vYk!vS%<CQ;JO3S<iQ:M!|^&!#YX/R!#Ya+5d!#5z$j!sY$!$4w$!w3jf!v}$!$@F'O2!$k9&Wf1Q1W!%vs%2S<l!sI,f!wE>!w;/!wS,O3S<m!wE/O8O=Q2aQ5T!-/2$<nQ<nQ!$m&%?Q<nO1S<og02nAS<p!#;#%!$Qx$WQ!%$n'L!$I2<!'}Y'!$I2~!#Pn$!$I2DG!$I2X<q!#Te%r!#>Z,!$E1'O4g02oBQ<nf0O2S<s!$oh%Bg02odS<tf0O1Q4CQ<qQ:}O2O3O2i2n2bs!y#$n!#?J5~!#?J/!$E?+!#p;&9Q1BQ2aQ!wt/<oQ!wg+LQ1!,iE$!tq+Q!te,Q!t`%!#?e'3\!tb%!t\'!s-$kQ!#@]@9!#@]/uQ;9!sv+<V!#@9E!#?M,!#>qf!#>RD!#>3D!#<~nI!#<~%v!#<~Hv!#<~~!#<~><^Q<_Q<`Q!#<A2Q!#<A$w!#<A%w!#<ApQ!#;_2xfxQ<uQ<x!#;_mI!#;_0v!#7Re<e!#;E+e!#;E<Q!#;%HV!ui$!#:mk<C!#:_+<j!#:;h<k!ub$l!#9`:Q!#9D51W!~}$^O2g030aQ;9O1O6!#4]>!#9F&<r!s]$!#4f@!#6H%;0!#4d0!#6B2;1O4eQ!+1H$:hO2O6!s$1!$xV+!sU$!$UJ%iQ;8O3O4S<yeQ<yQ!+1G1KQ<qO!-:\$bQ;1!s\'!$V1'!$W-%Q!$We&Q!$X]'!$Y,'!$Z7':i!$V=+!s$1S<z!$zH0KQ<qQ<zO4S<{eQ<{Q!+/I1MQ4RO2S<|!+/;=MQ4TO2S<}!%,9%I!#>K$~!sN6WO2S=0!sN&H!sN$=1!sN6ZO2S=2!sN&G!sN%!tF7]O2S=!$j:$S=5!sG6`O2S=6!+-M$=7!'y#$=8O2S=9O2S=:O2S=;!';#$EQ4QQ<~Q=;p!+,v&=1Q=:p+01C!s4$3Q=9p+01B!s4$5Q=8p+01A!s4$7!+-H%@!+-H;!vb$!#@g+M!#@g<IQ!#@g~!#@g,!$d+'!#@g=H!#@gX=<Q4iO!++m1!y9$Q4CQ=<Q!+-54=0!sD-!+-53!x}$!sD'!+-53=4!sD-!+-53=6!sD-!+,p9==eQ==eQ4pQ=<!yT&uO3S=>eQ=>Q4QQ!+&z4JO2S=!+$&&J!'V^$=@O2S=AQ1\Q!+&M$!+%v4HO2S=B!+G1'5!zI$CO2S=D!sW$!+%:3IO2S=E!sW&I!sW&FO2S=!',I$S=!sy$!sM$!tb$KO2S=LO2Q!'q0$=AQ=L!s/$?Q=@!'O?D!t6$O!'q0'Op+01EO!'Iub!uE+O!s}O!'n:'=KQ!'YW'=JQ!'Qi$=DQ=I!s/$BQ=C!'QiIM!'GR'Mp+01CO!'GRb4~!ssM!'NM'=HQ!'LH$=!'#G&=EQ=F!t;=dQ!'If,N!u:+Np+01DO!'IfkN!s}O!'IfAQ6hQ3h!'G%$=M!#Cx$=M!'F/93h!'G%$=N!sO&N!'E593h!'G%$=O!sO&O!sx>8O2S=P!sO&P!sx>!|c$Q!sO&Q!'G%93h!'G%$=R!sO&R!sx>;O2S=S!sO&S!'G%;=TeQ=TeQ6sQ3hQ6yO2S=UeQ=UQ!'Ao3Q75Q4h!'?5&=V!t&&V!'?5B4h!'?5/=W!s_&W!'?57=XeQ=XeQ7:Q4LQ7<O2S=YeQ=YQ4Q!':h+OQ4hQ7DO4S=ZQ!';%-!s?$!';%':x!';S$=[O4S=\!sP57FO4S=]!#4w%^O2Q!'2I2j!&p}$=_O!#jt&4j!'2>/=`eQ7]!ss$!'29+Q7_!&nD+!t8%!'1f%!s1%!&n63=Ze!}<$\Q=^Q!'<s+!$8l&K!#~/$=a!#l4-!t^&=a!#m#,7I!'1\1!'+>0!$+w;1BQ!'v[+!$^g46IO4!$8u%!$oM\6M!#w4^6N!sd]n!#xX_D!$]y_FQ;!%,F-;r!#vtg!$2C5i2o4__p!'qe$o!x[B!$m&$!#w-$Q;Mf7O!$Pr,6O2!#w-&!$Pj$4O!$Q/%!|$&f7O2f=!z@&^Q<R!#vHe!$3:5!s+$o!$lc'1]!$OL$4{O2Q6XQ6^!s6$!#v[=!'c'$!'pc:?!#:TM!'5y<!w/C!#R[$!#t`0<OQ6B!'o:<!$g|D!#\%D!$fP\QQ!$dME!#\:;!$Cd8<O6Q!$_U]!s|:=O6Q!$_@]!s|:>O6Q!$_'0!#WE?PQ!':A0!$&3mm!~I;!~A%i2p4__p!$^^$p!zIK;sQ;tQ1\f:!~>&6S!~O$!$&G$1\f=Q1]f8!'|F,?Q1]Q;z!s8-A!s8$|!s8+!$&v&6Q1Wf7f8!s<%!#:3/!~~D!#3+H!$[d;!#38-!s+$p!'}8$6TQ6UQ6VQ55!#4\$p!'g}-!$[|DRf<p!$\O$!#3K8C!#3K@!s+$!'>|%!#Eu%!#?A'CQ4h!#kH$=b!#=n6b!va2O2!#?P&:x!#?P,!'-|&=[O3!#?[2a!sB-S=c!#?i'=c!#?i5\!#?i$]!#J0%!'JF$!'1&4O!'J60=dO2Q!'F{'=dQ7hQ!'EG'O!'EG+7mQ!'>g$7yf<f1Q87!#]|%!'2K3=`!tG;1KQ=_O1Q!'29:!uk%!'29,!'2'-!sC$!'1u&!s1%!uz5]!'1u&O4Q!'1r'!s`$!'1^%!'1g&=[Q8=O3O3S=eO4S=feQ=f!%Xb:2w!s/?8C!#Wo&S=g!%Xs+=e!zb$Q6i!%Xs7P!%Xs&IQ2nO1S=!tq$!%X{~!%X{;!'+j&!',zF!',r':v!s/'}!s/&;0Q!''`4!s$=S=i!%Y{+!&u41:xQ8bO3!#c[$8d!#J0%!s?%7CO4Q8eO3Q8b!sE$hQ4tQ8g!tu$tQ8fQ6tQ4tQ4rQ1B!%;3$O4!#f9,;0!&w_$!s^D!~1'!sc/:}O4Q8i!u8$9S=jQ<z!%[s7!s@$O4S=kO!%[s9!yA%!&u`,Q!&u[$6iO2Q=eO5!#e^'8Q=k!%\4G7;Q8{Q=jO1S=l!%\4>=lO2!%\4&=m!#^#%!&&7'T!%~t4Q!%Rg-QQ7;Q=!&:X7R!{C&Q!&,a2!#_%$7;Q94!to&n!%R4&7;!sX%97!s@&o!%\_I76Q!u]0!u@5U!u@BR!sj$!u@8S!&/{%R!u@:6Q!u8-6!sP%!u0:!&D<@T!t7&!-JQ4o!&14%S!&14/!-J4=p+01O!#cD,!$Se%!xT$p!sR-!&1:JPO2S=q!#:d+O3O!&D?B=q!sK%O!&,w6!w^+!-IzG!%dJ,!xU3!%c}B!xA9U!w0&T!xA98z!xA-!%d4&!xA4Q!%cs'=l!%`q,!z:+9CQ9:!z1>U!sa$j!%c~6!%`|'9!tW-!%c~&!tW2!yj6!%c</!yS+W!yS0T!ySA!#qY'!yEXTO2S=r!yEQr!yE8!%f&0!y14!%f_$=l!%ck,!wF,JQ9D!wF>XQ9B!wF0F!%cv4B!wF/!%eD%!wF3!tE3!&_F&\!#3yAY!#qy%Z!#qy<!&b]'!#qy~p!&u=-!#qy=U!#qyYs!};:Z!};&Y!};1!%f~&=s!wB-=s!sP%!wB0!{`7N!{`7[!{`0X!{`AW!{``XO2S=t!{`Qt!#6#@9K!#5vA!z<0V!sV4Q!%k?3!{[/!%k?+!%j''Q!{[/!%k?%!w?1!sx/]!{,&^!{,=Z!{,~!{,0X!{,FY!{,Zu!{,:^!{,&]!{,1!%lw&=u!{,/u!sP%!vl-!{'7Y!{'7_!{'0\!{'A[!{'`\O2S=v!{'Qv!#>+F!-=yF!%qn0!zi/!%pt+!%oz'Z!zi/!%pt%!v{0!wt3b!wt&a!sH$S=w!sz+!&Un$nO1S=x!w9&a!w90^!w9-S=y!&Uk1!sp3!$'$'b!{~=^!{~~!{~0\!{~F]!{~ZzQ=h!{F+z!vU%!&Uk4!&ca,>Q=xQ!&cG'!xz%ef0O1Q=y!&U4/oQ=x!&U4&nO!&U41o!&U4'=xO!&U4-!z2&!&U1%n!&U1,n!&KJ$=xO3!%th%=xQ!&U%'!&Zt,@f0Q!&[F'!xT$Qf1Q2of0O6!sT'!%wG+?!}Z,c!yG0!->P/!&S~4!&X\,!~E$!&XB'!~-6a!~-`bO2S={!~-1S=|!~1C{!sN%}!~4Chf1O2S=~!~7=!&SB/!w--!um$e!um49{!um&`!um7!&R~KaO2S>0!#4u9!&Rt8>0!#4u=!&Rk'g!#4u8!%|J49gQ:6Q=i!&OY2`O1Q!&OR1`!tp$!&OR3!ux%!$;U':8!y#?::Q!xD-:;Q!x&/S>1!uD1=Q!wy3S>2O2!&O+/aO!&O+1!ye%!&O#'!u90aO1!}\&!se0!t~,!&C4->1Q>2Q=pQ!&V6'B!&V6&x!&V6,x!&V6+>3O2S>!&V60g!#6[<c!#6[~!#6[-a!#6[Eb!#6[W!yS&>!yS-!$jq,={!$l7/1S>5f>Q>!+#\&=Q>5!yh->4Q>5O3!w5,C!w5'}!w5-}!w5-6O2S>7!w5&!&+T$=iQ>6!t[8!}/0c!t_'8f?Q>6!t_,8!t_/7Q>8O3Q:S!vK$!/nT,Q1WQ9}!$_{,>9O2!sK$!yq%DfE!&HU&f0!zJ+kf1!~,59O3S>:p,6wb_getQ>9!$Te>!$m14[!$m12Ff4!$m1;>;!%a9_!&P=$!%a-+><!$$7Z@!$m^$>=!#vMZ!$U]?!%=\$!%]]'6MO7S>>!t9[f!tSX!+jF%!%?1'6NO7O7S>?!$X0e<i!$WzHi!tQ0!$Wza!$WtF`f1f3O2S>@Q1\f5!+uc$!$mq%>AQ!#t@%bf3O2f7O2S>!%@7$M!s@$`!%?|$1g!%W/$f9!s]%C!s]'!%UL&4f5O2S>D!}5/EO2Q1`Q>E!%r@$!#9%'!s+5!#xC<!$n05!&^d'g!$,V&p!&l]$!s,$Q1m!sE&!#3a&fPp+01[p+01\!$nA&;!#w[,V!#3d,1DfD!&TZ'>:O1!#3p89t!#3`1F!&d<$>F!#3c49v!#3N+9t!#3NI!~rE!~EE!}~E!}5E!|$iC!|$IC!|$~!|$7>@Q>AQ>BQ!{5/>!,ux$Q>D!ztwg!zt2f!zt%f!zt&g!zt-!#Y8$p+01]!ztFE!&[X$9w!&lQ1F!&l,$>GQ!&\0,>FQ:W!#L<'!#FN51WQ:U!#>e,3!#CV2!#GnFgO2S>!-b83!wW$!#D/&:VO2Q>Gf1O!%]F$=Q:W!t7B>H!sn7WO2Q>Ff0O6O4i2q1!$&s$qi2r1B!s1$r!s7%!s2%i2s2_H!sh$sQ!&^L'Q!&^G$6!&^<-!sJ$!&^6'!&?x~!&?x~!&?xOj!&CB21!&CB:!#tE@H!#Y%%!/hZ93[!,~y=G!#Ro/!/hWE[!&s,%C!z9%!/h]@[!,~{ZDO2S>I!#]wO>I!#]wF!/hcCei2t3Hg!&d8$ti2u3Hm!sC%u!xg7!y5/i2v3Hm!%KT$v!sSEw4_H1!sT%w!sTEx4_H1!s4%x!sTEy3_H!#7>$y!sSEz3_H!#8'$z!sSE{3_H!#8^${!sSE|3_H!$;:$|!sSE}3_H!$G8$}!sSE~3_H!,9t$~!sSD303_H3pB0130!sSE13_H!x_$31!sSE23_H!x1$32!sSE33_H!s3$33!sSC!s+$s!syE44Hms!sz%4!sTE53Hag!sS$5!sS=i363HwrpB2136i373Hcw!s3$7i386Hnice!t?%8i394Hlen!s4$9i3:4Hcu!|G$3:i3;3H1!wh$3;i3<3H1!xJ$3<i3=3H1!y+$3=i3>3H2!v`%>i3?3!{x&3?i3@3!{W&3@i3A2HI!s2$Ai3B4nice!s4$Bi3C3!tQ'Ci3D3!tP'Di3E2sv!s2$Ei3F2ms!s2$FpB012Ji3G4reg!s:%Go").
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
    + destruct (Z_lt_le_dec best (ds_lookahead ds));
      [nrun [false; false; false; false; false; false; true] cur chain limit best Hpv
      |nrun [false; false; false; false; false; false; false] cur chain limit best Hpv].
    + nrun [false; false; false; false; false; true] cur chain limit best Hpv.
  - destruct (Z_lt_le_dec best (ds_lookahead ds));
    [nrun [false; false; false; false; true; true] cur chain limit best Hpv
    |nrun [false; false; false; false; true; false] cur chain limit best Hpv].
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

Lemma LINV_init : forall sv, LINV (m_pro sv) (ds_match_start ds) sv.
Proof using HS Hchain Hdisj_spS Hgood Hlook Hmap_S Hmap_sp Hsc Hsp.
  ltac2:(KReplay.run1z (kr_t_Lmatch6u_run ()) [] "#/h6p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g003;g00V1S10g00;KS11g0011S12g001VS13O1O1S14Q!s@$;iS15Q!s%0!sG&6!s,%7O1S18O1S19O2g00VYS1:g00W5S1;Q14O2S1<g00WSS1=Q1;Q19O2Q1:Q1;g00WoS1>Q14!s<$S1?O2pB1000!s+%Q!sX&!sk$@g00XLS1Ag00XhS1B!s]%f1O3pB0000i202HapB0120Q1@Q1A!sf'!s}/120g00YLS1Cp,1SQ11Q12!s%'!uQ&DO1S1EO1S1FO2!sk%p,1SO2S1G!sz'!s@+g00Z=S1H!st%FO2!u:3Cg00Z]S1Ip,1pO1!uE$!sl'!s:&O2!u#$!s:%HQ!sQ0!su30!un$1Q!w@%JO2Q1<!sa'J!vy'Q!vt&JO2S1K!si3!v:%!v_%J!v_,!vY7K!vY4[di216__sat9pB2121i227!s6$10!s7$2i23!s7&1!s7$3i24!s7&2!s7$4i25!s7&3!s7$5i26!s7&4!s7$6S1LQ!xZ$2]S1Mg00\@S1Ng00\`S1OO1g00]LS1PQ!s3'lS1QQ1Mf1O2S1Rg00^JS1SQ1M!sE$b:S1Tg00_LS1U!s;'`7S1Vg00`VS1WQ1Wg00a6S1Xg00b^S1YQ!tG$f:S1Z!s1%dSS1[Q1MQ13O2S1\g00cIS1]!sD$1[lS1^Q!yO%_O2S1`O3S1ag01XnS1bQ!sl&15mS1c!sl$\Q!sb$!zC12Q!|j%O1S1d!s,%eO2S1fO3S1g!sX75!s+'!z~&h!se%O1S1iO1S1jO2O3O4g00e6S1kO7g00f]Q!v#&Q1XO2S1lg00g?f0f2g00h1g00hKS1mg00hkS1n!~;$PFS1oQ!s;$iKf0f2O2Q1nO3dg00j7!tf$;f1O3O4S1pi274__ff!x>$7i288__varmap!s8$8i295__wit!s5$9i2:4__x1!zD$:!sr$o!w<%:nS1qf0Q!vs%rQ1qg00=LS1sf0Q!v:%tQ!u[%!zd$:f0p,2spO1i2;7__arith!t3$;i2<;liafast_de!tW%<!t7%Q1q!s\$!t5&uQ1qQ1s!s9&!t3$v!t3$S1wO3g02IMS1x!s^$u!tu%5eS1yg006@S1zg007HS1{p,3memg00QBS1|Q!s%F!sX+RES1}Q1uO1S1~g00SJS!}7$<NS21Q!s%7g00<m!xj+22!s1,3g00=iS24f2O1O2O3Q1}!ug,^!yV$EO1S25O1S26O2S27O1S28Q20Q!sd$?6S29!sd>2Q!z5%S2:O1S2;O2S2<O1S2=!si+@CS2>!si=!tJ%?O1S2@O2S2AO1S2B!sd+APS2C!tOA!{q+!{n%2D!uu'!uQ$FO2S2GO1S2H!s{+B^S2I!ta>!uB$JO1S2KO2S2LO1S2M!sd+ClS2N!sd;dO1S2OO2S2PO1S2Q!s\+E:S2R!tB>!ux$SO1S2TO2S2UO1S2V!sd+FHS2W!u}GD!xl,XO1S2YO2S2ZO1S2[!ss+GVS2\!tY>!vV$]O1S2^O2S2_O1S2`!sd+HdS2a!tYF2DO1S2b!t\'cO1S2dO2S2eO1S2f!sv+J2S2g!t\>!wN$hO1S2iO2S2jO1S2k!sd+K@S2l!sd;iO1S2mO2S2nO1S2o!s\+LNS2p!s\'S2qO3Q!}{$8^S2rg009aS2sQ2q!st$!#>m'2c!uA%tO2S2uQ22g031BS2vp,2dsO1O5Q1yQ2rQ!sb$f0Q23Q!}2&!s@0Q1qQ1vQ11Q!uN%wO2S2x!sT$9!sT@!vb$yO2S2z!sT$>!sT@!x0${O2S2|!sT$C!sT@!yD$}O2S2~!sT$I!sT@SO1S30O2S31!sT$N!sT?!{{$32O2S33!sT$R!t&@JO1S34O2S35!sT$W!sT@EO1S36O2S37!sT$\!sT@?O1S38O2S39!sT$a!sT@:O1S3:O2S3;!sT$g!sT@5O1S3<O2S3=!sT$l!sT=FO2S3>!sL$p!sL+g00M\S3?!sN$vQ1e!zT$Q!s7$!#F34!#>?-!|~%!|y&!s$1S3@O3g0000S3Ag000SS3B!x-&CO1S3Dg00OmS3EQ1og002;Q3AQ3BQ1E!se%FO1S3G!#:=$f0O1g00P`S3HQ!s@%IO3O1S3JQ!sg$Q3GQ!#;6NQ1~!}J%Q24f4!}{&!#9u&Q29!s:,!#9F%Q2>!s:,!#8t%Q2C!s:,!#83%Q2I!s:,!#7a%Q2N!s:,!#7?%Q2R!s:,!#6m%Q2W!s:,!#64%Q2\!s:,!#5b%Q2a!s:,!#4~%Q2g!s:,!#4T%Q2l!s:'S3KQ!#45&Q2p!s=%S3Lf1O4Q!vj%!#HF$i2=1xpB112=O2!s$Ci2>1zpB012>Q1LQ1AQ1MQ1NQ1OO1Q!#GR%Q1RQ!#G>%Q1T!#D3+VQ1W!s%$XQ1Y!s^$Z!#Ez/2!|i$MO3S3NQ!#FL&Q!#Eg'2wO2O3O4Q1kO7Q1lQ1!#B<$7!#Cs$!#Cj$!#Cb1Q1qf0!t#&O!{x$t!sn&!#CN1!#CC$!#C4/27Q2xO3Q!#Bb$2!#ES$yQ1zQ!#BS&!z>]3!z>63!z>63!z>63!z>63!z>63!z>63!z>63!z>63!z>63!z>63!z>6!s:+!z;-!s:&S3P!#3o$!#4S$3PQ2uQ22Q!#:u73PQ1u!vN-!sA0f!vT/!s[1!#:O'!sA6|!vb-!sA2~!vi-!sA1!#9n'!sA63!vw-!sA25!v~-!sA27!w,-!sA29!w4-!sA2;!w;-!sA2=!wB-!sA2>!wI-5!#83%3P!#8D13Pp,1SQ3@O3Q3DQ!#6bg5!{J65!{J65!{J65!{J65!{J65!{J65!{J65!{J65!{J65!{J65!{J6!s:&S3Q!{M0!s=$S3R!#6b3!#6]J!#6Xz;O2S3SO3S3T!#6X6yO!#6XZ!t#$U!#6X&!sn$!#6XE<Q2z!#6X+<!#6X8!#:^$3LO3S3V!#3=/V!#3=?V!#3=+4!sA42!}1%9!sA5!#3X%>!s[7!#3=&!sA6!#3=&!sA5!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&4!#3=-V!#3=2V!#3=t6!#3=56!#3=56!#3=56!#3=56!#3=56!#3=56!#3=56!#3=56!#3=56!#3=56!#3=5!s:&S3W!#3=/!s=$S3X!#3=~!#3=W@O2S3YO3S3Z!#3=6{!#3=[!t#$[!#3=&{!#3=IAQ2|!#3=+A!#3=9QQ2oQ3RO3S3\!#3=/\!#3=?\!#3=+5!sA4!#3='!sA6<!zO&!sA4!#3X%C!s[7!#3=&!sA5!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&5!#3=-\!#3=2\!#3=t7!#3=57!#3=57!#3=57!#3=57!#3=57!#3=57!#3=57!#3=57!#3=57!#3=57!#3=5!s:&S3]!#3=/!s=$S3^!#3=~!#3=WFO2S3_O3S3`!#3=6}!#3=[!t#$a!#3=&}!#3=IGQ2~!#3=+G!#3=9WQ2oQ3XO3S3b!#3=/b!#3=?b!#3=+6!sA4!#3='!sA6!#3=&!sA6A!zV&!sA4!#3X%I!s[6!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&6!#3=-b!#3=2b!#3=t8!#3=58!#3=58!#3=58!#3=58!#3=58!#3=58!#3=58!#3=58!#3=58!#3=58!#3=5!s:&S3c!#3=/!s=$S3d!#3=~!#3=WKO2S3eO3S3f!#3=530!#3=[!t#$g!#3=%!sn%!#3=ELQ31!#3=+L!#3=9]Q2oQ3^O3S3h!#3=/h!#3=?h!#3=+7!sA4!#3='!sA6!#3=&!sA6!#3=&!sA6G!z]&!sA4!#3X%N!s[6!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&7!#3=-h!#3=2h!#3=t9!#3=59!#3=59!#3=59!#3=59!#3=59!#3=59!#3=59!#3=59!#3=59!#3=59!#3=5!s:&S3i!#3=/!s=$S3j!#3=~!#3=WOO2S3kO3S3l!#3=62!#3=[!t#$m!#3=&2!#3=IPQ33!#3=+P!#3=9cQ2oQ3dO3S3n!#3=/n!#3=?n!#3=+8!sA4!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6L!zd&!sA4!#3X%R!s[6!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&8!#3=-n!#3=2n!#3=t:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5:!#3=5!s:&S3o!#3=/!s=$S3p!#3=~!#3=WTO2S3qO3S3r!#3=64!#3=[!t#$s!#3=&4!#3=IUQ35!#3=+U!#3=9iQ2oQ3jO3S3t!#3=/t!#3=?t!#3=+9!sA4!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6P!zk&!sA4!#3X%W!s[6!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&9!#3=-t!#3=2t!#3=t;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5;!#3=5!s:&S3u!#3=/!s=$S3v!#3=~!#3=WYO2S3wO3S3x!#3=66!#3=[!t#$y!#3=&6!#3=IZQ37!#3=+Z!#3=9oQ2oQ3pO3S3z!#3=/z!#3=?z!#3=+:!sA4!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6U!zr&!sA4!#3X%\!s[6!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&:!#3=-z!#3=2z!#3=t<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5<!#3=5!s:&S3{!#3=/!s=$S3|!#3=~!#3=W^O2S3}O3S3~!#3=68!#3=[^O2S40!#3=&8!#3=I_Q39!#3=+_!#3=9uQ2oQ3vO3S41!#3=-41!#3=>41!#3=+;!sA4!#3='!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6!#3=&!sA6Z!zy&!sA4!#3X%a!s[6!#3='!sA6!#3=&!sA6!#3=&;!#3=,41!#3=141!#3=t=!|R$42O3S4!#3C0!s@&4O3S45!#3I/!s@&6O3S47!#3O/!s@&8O3S49!#3U/!s@&:O3S4;!#3[/!s@&<O3S4=!#3a/!s@&>O3S4?!#3g/!s@&@O3S4A!#3m/!s@&BO3S4C!#3s/!s@&DO3S4E!#3y/!s@&FO3S4G!#4#/!s@&HO3S4I!#4&/!s@&J!#4&~!#4&WdO2S4KO3S4L!#4&6:!#4&[!t#$M!#4&&:!#4&IeQ3;!#4&+e!#4&9{Q2oQ3|O3S4N!#4&/N!#4&?N!#4&+<!sA4!#4&'!sA6!#4&&!sA6!#4&&!sA6!#4&&!sA6!#4&&!sA6!#4&&!sA6!#4&&!sA6!#4&&!sA6_!{7&!sA4!#4E%g!s[6!#4&'!sA6!#4&&<!#4&-N!#4&2N!#4&t>O!#@A4!s:+!#3v,!s:+!#3p,!s:+!#3j,!s:+!#3d,!s:+!#3^,!s:+!#3X,!s:+!#3R,!s:+!#3L,!s:+!#3F,!s:+!#3@,!s:&S4O!#3=/!s=$S4P!#3=~!#3=WiO2S4QO3S4R!#3=6<!#3=[!t#$S!#3=&<!#3=IjQ3=!#3=+j!#3=8!#79$4JO3S4TO3S4U!{?-T!#3@4S4V!sG0!#3C'=!sD%W!se1!#3F&!sD&X!sD1!#3I&!sD&Y!sD1!#3L&!sD&Z!sD1!#3O&!sD&[!sD1!#3R&!sD&\!sD1!#3U&!sD&]!sD1!#3X&!sD&^!sD1!#3[&!sD&_!sD1!#3^&!sD&`!sD1e!{S&!sD&a!sD/f!#;v-!#3d-T!#3d+=!#3d-T!#3d&S4b!s:+!#3g'S4c!#3jk?!}#%dO3S4e!#3p/!s@&fO3S4g!#3v/!s@&hO3S4i!#3|/!s@&jO3S4k!#4&/!s@&lO3S4m!#40/!s@&nO3S4o!#46/!s@&pO3S4q!#4</!s@&rO3S4s!#4B/!s@&tO3S4u!#4H/!s@&vO3S4w!#4N/!s@&xO3S4y!#4T/!s@&zO3S4!#Mr0!s@&!#Mr:S4}O2S4~O2S50!#4`~!#4`<mO2S51O3S52!#4`51FO2S53!#4cY!t&$4!#4c%1F!#4cInQ3>!#4c+n!#4c9OQ2oQ4PO3S55!#@z-55!#@z>55!#4]+>!sA4!#4Z'!sA6!#4W&!sA6!#4T&!sA6!#4Q&!sA6!#4N&!sA6!#4K&!sA6!#4H&!sA6!#4E&!sA6!#4B&!sA6!#4?&!sA6j!{E&!sA4f!#<v-!#4<&55!#@z155!#@zt@O!#@z4!s:+!#4&,!s:+!#3|,!s:+!#3v,!s:+!#3p,!s:+!#3j,!s:+!#3d,!s:+!#3^,!s:+!#3X,!s:+!#3R,!s:+!#3L,!s:+!#3F,!s:$!#@tag00TGS56Q!#=o$!#=T$!#=<$!#<|$!#<d$!#<L$!#<4$!#;t$!#;\$!#;D$!#;+$!#:l$!#:T0!y>,!#:r$57!sD1n!uA&!sD&8Q50O2S59O2S5:O2S5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2g00TbS5F!~s,4IQ2nQ4JQ!s;0GQ2jQ4H!s;1EQ2eQ4F!s;1CQ2_Q4D!s;1AQ2ZQ4B!s;1?Q2UQ4@!s;1=Q2PQ4>!s;1;Q2LQ4<!s;19Q2GQ4:!s;17Q2AQ48!s;15Q2<Q46!s;13Q27Q44!s;/!|7'uQ42g032b!s@+O2!#9$$p-0!#9'@g00^hS5G!#906g00aVS5H!#9L8!#9c?fg00clS5IQ1\!#99%g00eV!sZ7f3O6S5JO7S5KQ3HQ1W!#:jC!#:B$!yW$LQ5IQ1a!t3&O8!#:H@i2?4__p!%3]$?!v<'yQ1=Q1ef0!}&$2S5M!%;7&qf1!%2`$5N!%;A/:!s+$?f0Q1=!%#~%?O2!s0$p,3HspO3S5O!#;+-S5Pg00jVS5Qg00k4S5RQ23Q5R!t9$qQ1ug00kSS5Sf0O!tS$T!%=M%3!|F$UO2i2@1n!u0$@S5V!xOJQ!xJ9Q!xE:5J!wAB\Q5Ig00l3S5W!wR-4O2S5XQ3BQ18O1O3S5Y!wY'7S5Z!xFJ!#?k$aQ53O3S5[Q5IQ!t4%5XQ3CO3S5\!xWJ!xO2f1Q1=f0!wl$O2S5]!w<&5N!%CB$5U!xM<Q1e!#@C$!xM3^!xM1_g00lVS5`Q3FQ4!t4$ag00m6S5b!#:d%!#^4$5cO6Q5QQ!xo'g00nGS5dQ1{Q1uQ!xo&3!xW%g012AS5e!#<R$g011Ag011a!uM$MO2S5fg010!s6&Q2uQ11Q1DO1S5gO4Q1NQ5f!wV%h!t'%Q23O1S5i!#E$eg!}10!#DQE=Q1tQ1r!w1$!#D<<=!ub$uO2e!tre!yZ%!#F[+fO3S5j!u$PqQ1r!#G6%k!#FQ&eO2S5l!u>Eq!w:$iO2S5!$:z$v!sb&nO2eO7Q!xc,iO3eQ5aQ5cO6O9!~:c!#6FI!#6;$3N!|bW!#5z026O2S5o!|S7Q!#5^2p!{c/!vE&27Q!#5O+q!}E&!#5?$r!v'c!#4'O3N!#4'%sQ5IQ!#3uX!#3d+o!#3d>Q!#3H2tQ!#3C%4O2S5uQ!#3>%!#mb&5v!#3>0!yT&!vY,!#39%Q!#34&Q5h!sD$!~Jl!y@+!~JK3O!~JG27!~Ji!wy%!~<S3O!~<&wQ!~1I!vq$O2S5xQ!}~1!s?%3eQ5uQ5v!}~~!}~:T!}~f;O2S5y!}~Hz!}~7<!}~-{!}~0|!}~~!}~6T!}~&}!}~gy!}~P~!}~'6O2S60!}~'!#xH&61!}~9<!}~@<!}~oT!}~SU!}~H<!}~i}!}~YU!}~%62!}~K<!}~%63!}~3<!}~&60Q61!}~~!}~:Z!}~f@O2S64!}~G65!}~7A!}~,66!}~/67!}~~!}~6Z!}~%68!}~f64!}~O69!}~'8O2S6:!}~'!$'-&6;!}~9A!}~@A!}~oZ!}~S[!}~HA!}~h!wy&!}~T[!}~&<!}~KA!}~&=!}~3A!}~':Q6;!}~~!}~:`!}~f!v$$>!}~H?!}~7G!}~-@!}~0A!}~~!}~6`!}~&B!}~g>!}~PC!}~':O2S6D!}~'!$5l&6E!}~9G!}~@G!}~o`!}~Sa!}~HG!}~iB!}~Ya!}~&F!}~KG!}~&G!}~3G!}~'DQ6E!}~~!}~:f!}~fKO2S6H!}~HI!}~7L!}~-J!}~0K!}~~!}~6f!}~&L!}~gH!}~PM!}~'<O2S6N!}~'!$@R&6O!}~9L!}~@L!}~of!}~Sg!}~HL!}~iL!}~Yg!}~&P!}~KL!}~&Q!}~3L!}~'NQ6O!}~~!}~:l!}~fOO2S6R!}~HS!}~7P!}~-T!}~0U!}~~!}~6l!}~&V!}~gR!}~PW!}~'>O2S6X!}~'!$K8&6Y!}~9P!}~@P!}~ol!}~Sm!}~HP!}~iV!}~Ym!}~&Z!}~KP!}~&[!}~3P!}~'XQ6Y!}~~!}~:r!}~fTO2S6\!}~H]!}~7U!}~-^!}~0_!}~~!}~6r!}~&`!}~g\!}~Pa!}~'@O2S6b!}~'!$Uv&6c!}~9U!}~@U!}~or!}~Ss!}~HU!}~i`!}~Ys!}~&d!}~KU!}~&e!}~3U!}~'bQ6!#s~~!#s~9x!}~fYO2S6f!}~Hg!}~7Z!}~-h!}~0i!}~~!}~6x!}~&j!}~gf!}~Pk!}~'BO2S6l!}~'!$`\&6m!}~9Z!}~@Z!}~ox!}~Sy!}~HZ!}~ij!}~Y!#mk$S6n!}~KZ!}~&o!}~3Z!}~'lQ6m!}~~!}~:~!}~f^O2S6p!}~Hq!}~7_!}~-r!}~0s!}~~!}~6~!}~&t!}~gp!}~Pu!}~'DO2S6v!}~'!$kB&6w!}~9_!}~@_!}~o~!}~R40!}~H_!}~it!}~X40!}~&x!}~K_!}~&y!}~3_!}~'vQ6w!}~~!}~94L!}~fdO2S6z!}~H{!}~7e!}~-|!}~0}!}~~!}~54L!}~&~!}~gz!}~O70!}~'FO2S71!}~'!$v$&72!}~9e!}~@e!}~n!y@+!}~LM!}~He!}~i~!}~Y!$]L%73!}~Ke!}~%74!}~3e!}~&71Q72!}~~!}~:R!}~f!uO$5!}~G76!}~7j!}~,77!}~/78!}~~!}~6R!}~%79!}~f75!}~P:!}~'HO2S7;!}~'!%$f&7<!}~9j!}~@j!}~oR!}~SS!}~Hj!}~h!wy&!}~T!&jV$S7=!}~Kj!}~&>!}~3j!}~';Q7<!}~~!}~952!}~fmO2S7?!}~H@!}~7n!}~-A!}~0B!}~~!}~552!}~&C!}~g?!}~PD!}~'JO2S7E!}~'!%3L&7F!}~9n!}~@n!}~n!y@+!}~K54!}~Hn!}~iC!}~X5!$6k$S7G!}~Kn!}~&H!}~3n!}~'EQ7F!}~$56Q4VQ5Eg014^S7IQ2sQ4I!$r`2!$g?%!sE&G!sE5jQ4H!sE'E!sE5eQ4F!sE'C!sE5_Q4D!sE'A!sE5ZQ4B!sE'?!sE5UQ4@!sE'=!sE5PQ4>!sE';!sE5LQ4<!sE'9!sE5GQ4:!sE'7!sE5AQ48!sE'!$v63!$hK%!sE&3!sE57Q44!sE%!$hO%!sH3!$h_&3o!$hv&1Sp,1p!sF$p,3HscO5!#4,b!$heU!$gS%!#4'&Q5JO7!#7xN!$|22tO2O3S7J!#4{V!$hC%;!$hC&!#8D/tO2S7K!#536!$bq%q!$va&2!$hG%1Sp,2HSO3!|g4;Q2uO2eS7L!w8y!$gXC!vS13@!vS%MQ5IQ!$gK,!#9CN7J!ss&5g!ss%N!#9K\!$gB%!%$H$3@O2S7O!$gM%!#9d&K!t6$S7P!#9g9f0Q1G!wI?qQ2!$eQ$2!#9g$Q!so$eS7RQ5P!xg'!wk%!$#[-VQ5_Q1=Q5m!sV'T!$aY&!#:N-g016PS7UQ1=Q7Q!so$S7V!s_$T!xj$!#>2&!#8Y,!xn4g016!%86$QQ1Mf2O2f1g017H!wP$O4S7W!y6Bg017fS7X!}MU!'%{%!&wP%2S7Y!}]1!#:<@!y_$!'%x$7YQ1f!%-2'O7S7!#@2+!tgW!yn%!z2&YQ1`O3S7[!teH!s[&[Q53O3Q5IQ!#3++!z^Di2A4__x!w|%!wv'!xN$f1f0!zV%7OQ1sf1Q1e!$~1$S7\!sI%Q7PQ1qf2!$te$7]!{,,]!#Ak$7KO2!{+6A!#=1%!{-%9Hdisj_spSO3S7!#B-/Q7UQ!yu&m!yu&!$i0+=Q7LQ7RQ5p!#4&&7!zw$_!zo-rQ5t!se$x!{='`!$^p&S7a!#Bh/!{;+27O2S7b!s]$q!{;LQ!zsDQ!y8q3MO3S7c!y8Oc!y8W!y01!xh326O2S7d!xh,d!xhAQ!xO6!w1%x!xO,!$cY%!xO+z!xO'<!x1$e!w~-|Q5~Q1=Q63!xO'f!$YA&S7g!xO:<O2S7h!tD${!xO~!xOc!{v$i!xOOi!xOv;O2S7j!xO,j!xOUh!wh&!xO'!$^&&!xO'65!xO'A!x1$k!w~,67Q69!se$=!xO'l!$Sj&S7m!xO:AO2S7n!s]$6!xO~!xOcYO3S7o!xOOo!xOv@O2S7p!xO,p!xOU!w1%=!xO,!$XS%!xO+?!xO'G!x1$!#w=,6AQ6C!se$G!xO'r!$N;&S7s!xO:GO2S7t!s]$@!xO~!xOc_O3S7u!xOOu!xOvFO2S7v!xO,v!xOU!w1%G!xO,!$R|%!xO+I!xO'L!x1$w!xO-KQ6M!se$!#Ea'x!$Hd&S7y!xO:LO2S7z!s]$J!xO~!xOceO3S7{!xOO{!xOvKO2S7|!xO,|!xOU!w1%Q!xO,!$MM%!xO+S!xO'P!x1$}!xO-UQ6W!se$[!xO'~!$C5&S80!xO:PO2S81!s]$T!xO~!xOckO3S82!xON82!xOvOO2S83!xO+83!xOT!w1&[!xO,!$Gv%!xO+]!xO'!x1$84!xO-_Q6a!se$e!xO&85!$=^&S86!xO:UO2S87!s]$^!xO~!xOcqO3S88!xOO8!xOvTO2S89!xO,9!xOU!w1%e!xO,!$BG%!xO+g!xO'Z!x1$:!xO-iQ6k!se$o!xO';!$8/&S8<!xO:ZO2S8=!s]$h!xO~!xOcwO3S8>!xOO>!xOvYO2S8?!xO,?!xOU!w1%o!xO,!$<p%!xO+q!xO'_!x1$!#qZ,6sQ6u!se$y!xO'A!$2X&S8B!xO:_O2S8!#Bz$r!xO~!xOc}O3S8D!xOOD!xOv^O2S8E!xO,E!xOU!w1%y!xO,!$7A%!xO+{!xO'e!x1$F!xO-}Q70!t^$4!xO'G!$,%&S8H!xO:eO2S8I!tD$|!xO~!xOb4KO3S8J!xOOJ!xOvdO2S8K!xO,K!xOUI!wh&!xO'!$1j&!xO'76!xO'j!x1$L!w~,78Q7:!se$>!xO'M!$#R&S8N!xO:jO2S8O!s4$7!xO~!xOcQO3S8P!xOOP!xOviO2S8Q!xO,Q!xOU!w1%>!xO,!$+;%!xO+!'p9&2n!x1$R!xO-BQ7D!se$H!xO%!#yx&S8S!xL:nO2S8T!s4$A!xL~!xLb51O3S8U!xLOU!xLvmO2S8V!xL,V!xLU!w1%H!xL,!#~a%=Q56Q4WQ5!#}8'I!&#W/!#~Y2!sB1!#~V0!sB1!#~S0!sB1!#~P0!sB1!#~M0!sB1!#~J0!sB1!#~G0!sB1!#~D0!sB1!#~A0!sB1!#~>0!sB1!#~;0!sB17Q44g013PS8W!#~=+!sJ05PQ5_O7Q7SQ7TQ7_Q!#lA75m!#lA$8X!s4$qQ1!|99!#zC<!{lW!%Zl$!%Q<,!sS@s!|A$!%g@'!$-wE!uR&kQ3O!{;%5wQ1r!{3&!$-|;7UQ!u}&x!u}&!#k5/!vf%eQ!#jX75m!#jX$8Y!s4${!vf~!vf5T!vfI}!vf^U!vf%62!vfJ!u}$63!vf+!#iL,!vf%kQ!#ho75m!#ho$8Z!sg$6!vf~!vf5Z!vfH!%AE$!vfZ[!vf&<!vfJ!u}%=!vf,!#gc+!vf%qQ!#g-75m!#g-$8[!sg$@!vf~!vf5`!vfIB!vf^a!vf&F!vfJ!u}%G!vf,!#ez+!vf%wQ!#eE75m!#eE$8\!sg$J!vf~!vf5f!vfIL!vf^g!vf&P!vfJ!u}%Q!vf,!#d9+!vf%}Q!#c\75m!#c\%]!sg$T!vf~!vf5l!vfIV!vf^m!vf&Z!vfJ!u}%[!vf,!#bP+!vf$84Q!#as75m!#as%^!sg$^!vf~!vf5r!vfI`!vf^s!vf&d!vfJ!u}%e!vf,!#`g+!vf%:Q!#`275m!#`2%_!sg$h!vf~!vf5x!vfIj!vf^y!vf&n!vfJ!u}%o!vf,!#^~+!vf%@Q!#^I75m!#^I%`!sg$r!vf~!vf5~!vfIt!vf]4!$7L%6x!vfJ!u}%y!vf,!#]=+!vf%FQ!#\`75m!#\`%!#mb$|!vf~!vf4!$gl,!vf@~!vf^M!vf%73!vfJ!u}$74!vf+!#[T,!vf%LQ!#Zw75m!#Zw%b!sg$7!vf~!vf5R!vfH!$_5$!vfZS!vf&=!vfJ!u}%>!vf,!#Yk+!vf%RQ!#Y975m!#Y9%c!sg$A!vf~!vf45!#yIH!$Wu$!vfY5!+N'%7G!vfJ!u}%H!vf,!#X,/XQ5C!#X,+!&X@-!$W`3!sB0!$W]1!sB0!$WZ1!sB0!$WW1!sB0!$WT1!sB0!$WQ1!sB0!$WN1!sB0!$WK1!sB0!$WH1!sB0!$WE1!sB0<Q46Q8W!#X,%!sB05pQ5tO7Q7_Q7`!#Sy<x!#Sy%d!s4${Q27!za~!za+sQ!#SyR!&0f+!zaMw!#Sy-3O!zaG!u}$63!u}&!#Sy/!vf%!#Sy:x!#Sy%e!sg$6!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%=!vf,!#Sy+!vf%!#Sy:x!#Sy%f!sg$@!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%G!vf,!#Sy+!vf%!#Sy:x!#Sy%g!sg$J!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%Q!vf,!#Sy+!vf%!#Sy:x!#Sy%!$J@$T!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%[!vf,!#Sy+!vf$!#Sy;x!#Sy%i!sg$^!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%e!vf,!#Sy+!vf%!#Sy:x!#Sy%j!sg$h!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%o!vf,!#Sy+!vf%!#Sy:x!#Sy%!$9L$r!vf~!vf5!#SyN!vfY!#Sy,!vfI!u}%y!vf,!#Sy+!vf%!#Sy:x!#Sy%l!sg$|!vf~!vf4!#SyO!vfZ!#Sy+!vfI!u}$74!vf+!#Sy,!vf%!#Sy:x!#Sy%m!sg$7!vf~!vf5!#SyN!vfZ!#Sy+!vfI!u}%>!vf,!#Sy+!vf%!#Sy:x!#Sy%nQ!$-4%!vf~!vf2!#SyO!vfY!#Sy,!vfI!u}%H!vf,!#Sy/YQ5B!#Sy,!'+u,!#Sy3!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0!#Sy1!sB0AQ48!#S]&5!sB15zQ5~O7Q7eQ7f!#Ou;63!#Ou%o!s4$6Q2<!zE~!zE+!#S0$!#OuOT!zET62!#Ou/U!zEG!u}%=!u}&!#Ou/!vf%!#Ou963!#Ou%p!s4$@!vf~!vf5!#OuO!vfY!#Ou,!vfH!u}%G!vf,!#Ou+!vf%!#Ou963!#Ou%q!s4$J!vf~!vf5!#OuO!vfY!#Ou,!vfH!u}%Q!vf,!#Ou+!vf%!#Ou963!#Ou%r!s4$T!vf~!vf5!#OuO!vfY!#Ou,!vfH!u}%[!vf,!#Ou+!vf$!#Ou:63!#Ou%s!s4$^!vf~!vf5!#OuO!vfY!#Ou,!vfH!u}%e!vf,!#Ou+!vf%!#Ou963!#Ou%!$oe$h!vf~!vf5!#OuO!vfY!#Ou,!vfH!u}%o!vf,!#Ou+!vf%!#Ou963!#Ou%!$\r$r!vf~!vf5!#OuO!vfX!#Ou-!vfH!$_q&!vf+!#Ou+!vf%!#Ou963!#Ou%v!s4$|!vf~!vf4!#OuP!vfY!#Ou,!vfH!u}$74!vf+!#Ou,!vf%!#Ou963!#Ou%wQ!#Ou%!vf~!vf3!#OuO!vfY!#Ou,!vfH!u}%>!vf,!#Ou+!vf%!#Ou963!#Ou%xQ!#Ou%!vf~!vf2!#OuP!vfX!#Ou-!vfH!u}%H!vf,!#Ou/ZQ5A!#Ou,!'UN,!#Ou3!sB0!#Ou1!sB0!#Ou1!sB0!#Ou1!sB0!#Ou1!sB0!#Ou1!sB0!#Ou1!sB0!#Ou1!sB0GQ4:!#OY&7!sB165Q69O7Q7kQ7l!#Kq<=!#Kq%y!s4$@Q2A!z%~!z%'!#O+%!#KqOZ!z%U<!#Kq/[!z%G!u}%G!u}&!#Kq/!vf%!#Kq:=!#Kq%!%0&'!vf~!vf3!#KqO!vfY!#Kq,!vfH!%-v'!vf'!#Kq+!vf%!#Kq:=!#Kq%{!s4$T!vf~!vf5!#KqO!vfY!#Kq,!vfH!u}%[!vf,!#Kq+!vf$!#Kq;=!#Kq%|!s4$^!vf~!vf5!#KqO!vfY!#Kq,!vfH!u}%e!vf,!#Kq+!vf%!#Kq:=!#Kq%}!s4$h!vf~!vf5!#KqO!vfY!#Kq,!vfH!u}%o!vf,!#Kq+!vf%!#Kq:=!#Kq%!%O|$r!vf~!vf5!#KqO!vfX!#Kq-!vfH!u}%y!vf,!#Kq+!vf%!#Kq:=!#Kq$90!s4$|!vf~!vf4!#KqP!vfY!#Kq,!vfG9!%&{&!vf'!#Kq,!vf%!#Kq:=!#Kq$91Q!#Kq%!vf~!vf3!#KqO!vfY!#Kq,!vfH!u}%>!vf,!#Kq+!vf%!#Kq:=!#Kq$9!t=%A!vf~!vf4!#KqP!vfX!#Kq-!vfH!sT%H!vf,!#Kq/[Q5@!#Kq,!'y{,!#Kq3!sB0!#Kq1!sB0!#Kq1!sB0!#Kq1!sB0!#Kq1!sB0!#Kq1!sB0!#Kq1!sB0LQ4<!#KU&9!sB16?Q6CO7Q7qQ7r!#Gm<G!#Gm$93!s4$JQ2G!ye~!ye+B!#GmT`!yeUF!#Gm/a!yeG!u}%!%YO$!#Gm1!vf%!#Gm:G!#Gm$94!s4$T!vf~!vf5!#GmO!vfY!#Gm,!vfH!u}%[!vf,!#Gm+!vf$!#Gm;G!#Gm$95!s4$^!vf~!vf5!#GmO!vfY!#Gm,!vfH!u}%e!vf,!#Gm+!vf%!#Gm:G!#Gm$96!s4$h!vf~!vf5!#GmO!vfY!#Gm,!vfH!u}%o!vf,!#Gm+!vf%!#Gm:G!#Gm$9!%Pd$r!vf~!vf5!#GmO!vfX!#Gm-!vfH!u}%y!vf,!#Gm+!vf%!#Gm:G!#Gm%8!s4$|!vf~!vf4!#GmP!vfY!#Gm,!vfH!u}$74!vf+!#Gm,!vf%!#Gm:G!#Gm%9Q!#Gm%!vf~!vf3!#GmO!vfY!#Gm,!vfH!u}%>!vf,!#Gm+!vf%!#Gm:G!#Gm%!%Jj$A!vf~!vf4!#GmP!vfX!#Gm-!vfH!u}%H!vf,!#Gm/\Q5?!#Gm,!+BL,!#Gm3!sB0!#Gm1!sB0!#Gm1!sB0!#Gm1!sB0!#Gm1!sB0!#Gm1!sB0PQ4>!#GQ&;!sB16IQ6MO7Q7wQ7x!#Ci<!%ks%9;!s4$TQ2L!yI~!yI+L!#CiTf!yIUP!#Ci/g!yIG!u}%[!u}&!#Ci/!vf$!#Ci;!%j2%9<!s4$^!vf~!vf5!#CiO!vfY!#Ci,!vfH!u}%e!vf,!#Ci+!vf%!#Ci:!%hI%9!%hI'!vf~!vf3!#CiO!vfY!#Ci,!vfH!%g='!vf'!#Ci+!vf%!#Ci:!%f`%9>!s4$r!vf~!vf5!#CiO!vfX!#Ci-!vfH!u}%y!vf,!#Ci+!vf%!#Ci:!%dw%9?!s4$|!vf~!vf4!#CiP!vfY!#Ci,!vfH!u}$74!vf+!#Ci,!vf%!#Ci:!%c6%9@Q!#Ci%!vf~!vf3!#CiO!vfY!#Ci,!vfH!u}%>!vf,!#Ci+!vf%!#Ci:!%aP%9AQ!#Ci%!vf~!vf2!#CiP!vfX!#Ci-!vfH!u}%H!vf,!#Ci/]Q5>!#Ci,!+^q,!#Ci3!sB0!#Ci1!sB0!#Ci1!sB0!#Ci1!sB0!#Ci1!sB0UQ4@!#CM&=!sB16SQ6WO7Q7}Q7~!#?e<[!#?e%B!s4$^Q2P!y,~!y,+V!#?eTl!y,UZ!#?e/m!y,G!u}%e!u}&!#?e/!vf%!#?e:[!#?e%!%wT$h!vf~!vf5!#?eO!vfY!#?e,!vfH!u}%o!vf,!#?e+!vf%!#?e:[!#?e%D!s4$r!vf~!vf5!#?eO!vfX!#?e-!vfH!u}%y!vf,!#?e+!vf%!#?e:[!#?e%E!s4$|!vf~!vf4!#?eP!vfY!#?e,!vfH!u}$74!vf+!#?e,!vf%!#?e:[!#?e%FQ!#?e%!vf~!vf3!#?eO!vfY!#?e,!vfH!u}%>!vf,!#?e+!vf%!#?e:[!#?e%GQ!#?e%!vf~!vf2!#?eP!vfX!#?e-!vfH!u}%H!vf,!#?e/^Q5=!#?e,!+w:,!#?e3!sB0!#?e1!sB0!#?e1!sB0!#?e1!sB0ZQ4B!#?I&?!sB16]Q6aO7Q84Q85!#;a<e!#;a%H!s4$hQ2U!xi~!xi+`!#;aTr!xiUd!#;a/s!xiG!u}%o!u}&!#;a-!vf&!#;a:e!#;a%!&6Y$r!vf~!vf5!#;aO!vfX!#;a-!vfH!u}%y!vf,!#;a'!vf&!#;a:e!#;a%J!s4$|!vf~!vf4!#;aP!vfY!#;a,!vfH!u}$74!vf+!#;a+!vf&!#;a:e!#;a%KQ!#;a%!vf~!vf3!#;aO!vfY!#;a,!vfH!u}%>!vf,!#;a'!vf&!#;a:e!#;a%LQ!#;a%!vf~!vf2!#;aP!vfX!#;a-!vfH!u}%H!vf,!#;a/_Q5<!#;a,!,3W,!#;a3!sB0!#;a1!sB0!#;a1!sB0_Q4D!#;E&A!sB16gQ6kO7Q8:Q8;!#7]<o!#7]%!&c4$rQ2Z!xM~!xM+j!#7]Tx!xMUn!#7]/y!xMG!u}%y!u}&!#7]/!vf%!#7]:o!#7]%NQ!#7]%!vf~!vf2!#7]P!vfY!#7],!vfH!u}$74!vf+!#7],!vf%!#7]:o!#7]%!&I7'!vf~!vf3!#7]O!vfY!#7],!vfH!&H''Z!#7]3!vf%!#7]:o!#7]%PQ!#7]%!vf~!vf2!#7]P!vfX!#7]-!vfH!u}%H!vf,!#7]/`Q5;!#7],!,Cp,!#7]3!sB0!#7]1!sB0eQ4F!#7A&C!sB16qQ6uO7Q8@Q8A!#3Y<y!#3Y%Q!#3Y&_!x1~!x1+t!#3YT~!x1Ux!#3Y-40!x1GQ!#3Y&_!#3Y3!vf%!#3Y:y!#3Y%R!#3Y&!vf~!vf3!#3YO!vfY!#3Y+!vfIR!#3Y&_!#3Y3!vf%!#3Y:y!#3Y%S!#3Y&!vf~!vf2!#3YP!vfX!#3Y,!vfIS!#3Y&_!#3Y6aQ5:!#3Y,!,P,,!#3Y3!sB0jQ4H!#3=&E!sB16{Q70O7Q8FQ8G!{U<74!{U&T!{U'e!wm~!wm+~!{UT!'ue+!wmL73!{U0M!wmGT!{U'e!{U4!vf%!{U:74!{U&U!{U'!vf~!vf2!{UP!vfY!{U/!vfHU!{U'e!{U657Q59!{U-!,Dh,!{U&!{9&G!sB176Q7:O7!{3$M!wQ=>!wQ&V!wQ'j!wQ~!wQ'!'j=%!wQPR!wQU=!wQ0S!wQGV!wQ'j!wQ78Q50!w5'IQ!,Hu-Q7@Q7DO7Q56Q4bQ4~g018JS9WQ4I!'dh%2oQ4JQ9WQ4G!s8'kQ4H!s8$E!s8'fQ4F!s8$C!s8'`Q4D!s8$A!s8'[Q4B!s8$?!s8'VQ4@!s8$=!s8'QQ4>!s8$;!s8'MQ4<!s8$9!s8'HQ4:!s8$7!s8'BQ48!s8$!,QN%Q2=Q46!s8$3!s8'8Q44Q9W!&^~&!s;$1~Q42p,7Hmap_spO6!s$;!v=$cQ4}!sz$I!'Zh%!v9/!s9+!v:,!s9+!v;,!s9+!v<,!s9+!v=,!s9+!v>,!s9+!v?,!s9+!v@,!s9+!vA,!s9+!vB,!s9+!vC,!s9+!vD0!s<'!vE&6!vE$S!vD>3DQ3Jg019VS9XQ4|Q4{Q2of1Q9XQ4zQ4yQ2k!s4&xQ4wQ2f!s4&vQ4uQ2`!s4&tQ4sQ2[!s4&rQ4qQ2V!s4&pQ4oQ2Q!s4&nQ4mQ2M!s4&lQ4kQ2H!s4&jQ4iQ2B!s4&hQ4gQ2=!s4&fQ4eQ28!s4&d!y''~f1f0O5!s$;i2B2Hx!}e$B!s+$=O4!s$CQ3>f0O6i2C1H!}f$CQ3=f0O6!s3';!s3/9!s3/7!s3/5!s3/3!s3/1!s3-2~!s3/|!s3/z!s3/x!s3-1w!s3,g004Mg035Bf0O1!'gE+f0O3ei2D2sv!uo$Do").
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
