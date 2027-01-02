(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), the match tally block.
   +0x18c: _tr_tally_dist(strstart - match_start, match_length - MIN_MATCH) and lookahead -= match_length, in the
   binary's store order ([fdist_st]); both d_code arms (dist - 1 < 256, and the 256 + (dist - 1) >> 7 arm); then the
   test that picks the insert path (+0x2fc) or the no-insert path (+0x3ec). Same kit as DeflFast6u_1. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflFast6u_M DeflFast6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3, text-local per     ;               for                every Section proof pinned by its suggested Proof using *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import L1SymSplitE1.   (*      split:       's helper                            , placed in       *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflFast6u_2 () := KReplay.lz_vm "#%u:C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6U9DeflKit6u2DI!so_!tp$Fast6u_M=DFAST_FRAME6u!s}l:!s}'!szm15HREGS!x325Logic2eq00C8!x'UPropExec4getrK!yYD!zn>1Z!zg/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC!{$r?ds_match_length!wE83and00C56Stdlib6ZArith6BinInt1Z2le!vV@1!u's;ds_strstart!td<3mul!tGs9ds_w_size!t$s>!wN+!uLA2l!uh>po!y6t<ds_lookahead!x6xym_nex!uL>add!w4wlit_buf!x;w:!uN&en!u0tA!y>$x_lazy!yG%I!}1?0!tNf6ZIface7arr_get!#40vdyn_ltree_fc!t-{d!t-]!#;J87fdist_D!zx=sub!#8BX7BitsLib2BR!t}_6Segs6u8s6u_segs!sr_!#@,,Fd!sojRZ!#7Gwind!#5_t7ds_prev!s~w!#6Zv7!#;j$m!#8_vhash_size!#C39x00I!#C3T6CatSim6msteps!#Cvamkst!|If7s6u_romC<!#3;h23FXG4Walk7dist_p!#4=l8!#4=$st!#Lu;4bool00!#4AX9!#E]$Tac6reg_inK!t5<list!#GS3!sF31K!tuA2!#68`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!}If9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#M:7notK!#W#B2!v2`5cell!xUc8p!#;g%!t{<3na!}u?!sE$1!#E-qlen!uNb6p!#=5$!sldhea!z5[Z!#3=&z!#3=k6p!#=\$!t_a9zsl_input!#9ecBlkApi6u:zsl_outA!#[H`!#D<+6RZmisc!ssi3CST!ual5rod!u\k3GDo!#3F75proj1!t3_:TreesRod6uAtrees_rod_clear!#`4e!v'';got6u!s}%!u?=2!~~m3arr!#FCr8cs!{u&!#Nz:6of_natC!#7x;!#^m$!tgs:cs_out_!#K/u<cs_avai!}l$!x$86eq_in!#OCi<region_facts!#4ma6zp!#CS]!sl'5zp_i!#9]Z!|j'@!#?~$!|i$apart!}hj3!#jha!sq-9trod_ok6u!#N]7!#h~$0I4!{`&9micromega:ZM!s1';!{u%!tS$!#pg=!#IA$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Ns=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#q072eq!#PUC1!t:A=!t:0C!zh<4find!v^E!w%F7!#Y&8or!#TGZ!#4I'5tr_lo!skfhi!skb8tr_sdesc!snV3D6S@DeflSlow6_1_free6wf_lbs!#3n?3!sD@!|UF5!t|e2!t|$4hide!ssk6hidden!#='h9dsh_flush!svi8!#;T%i!|H6;ZifyClasses;rew_iff_rev!#?a2Peano2lt!siB5mkrelI!#QL?!#zA34Znat5Nat2Z6inj_lt!#6%H5!#C~;3fs!#As,5Lists7ListDef3n!#|-3!#4=,prod!~BX!y,+!#HQ%!y,$3ZRFK!t:A1!u;=snd!$$>@;bv_unsigned!#JYk6zrh_S8!#HB<modulo!t>r1!svl9zrh_strm!syv8!syl7zrh_PB!trm5zrh_O!tnqHD2!ugrV2!ugqI!zEqHD!svqPV!ueqW!}L<4lxor!$1V?3!#=}nwsz!uP_4DS6u<ds6u_sym_bu!$64Y!#eI%4cell!t^d=!t^+next!uUne!#T\`!st$@!st$!$3B-!uej!$6_&!suc>!su$!$3K^!sv1A!ug-!#Zd[!sy1C!sy&!$0f-!#?PH1!#Z$78!#Z$$_!#^7s!$0;0dl!t-{d!t-z=ds_bl_!$2Iy!t+/!u2u;!t+%coun!$5[s!$+t%p!s~s8ds_depth!#Dz;4andb!$4q<leb!#N8D4!sf<9mod_smal!wTg!#gw%5wrap8!#8eX9BitsModel:!sl$_mod'!$+Kt5fd_!#G/W!ui:6wrap16!swr3!#zmY!$KX,6szwrap!v`yhi!#K1<shiftr!zv=div!sC<=mod_pos_bou!$C$g!#Y/$TabA!#:-$_code!t+l!#590!t0/a!u2o?dist!u0~;!t-,a!z6Y7RomRead9tab_cell!#QA<3eqb!#>T^!#H//8!#v1$ok!#X1A7!#Xt%!sMB9and_morph!sOB6eq!su%!#?H6!#Z+$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#[&Dapp!#Zc=9is_nonneg!sp69SatDivModCZ_mod!sP&!sW'!xY;>pow!~+$!sNB:pow!tKJdiv!tK2!zn`B!#_L%clear!#s|$!#kNE6!sJ6!#r@:2!#F'C5Psatz!s{8!sO85!sOK7!sOK2!uFN!#XK_!#ce,!w2$_ij!#;-YFillWinMem5!#xz$!#a3i:zr_!#|M$s!#}_;sym!#Bt=t!#C9<6ltb_!$[l=8leb_spec!#cq;8BoolSpec00K!#dY96Forall02I!#TLX!#?$$8sidecond!#pJZ!sn+c_deno!$#HY!$FY+3mkE!#eL<app!t/c6NoVa!$=ZW!#Yg73dfF!ujdF0'K!x4i5K!#D~b4e!#ze$!sni3!uNj1K!$v4?5Instr;branch_!v$&!sXS1!ujj8!snj=!snj1!wJj!x:a6!#6m$!w+l;!snj9!snj>!z-T6!tHj4!snj<!#ff_<cell_read_at!$\#^3rdn!$O,C1!%%|:?!s<26BvBase=bytes_le_to_Z!#S{c2ed!#B&M3!#>H;7add_0_r!#EcE!$-t85False!$xh=6ltb_ge!#DQJ4!#\Y=3Pol01!vZY!$=T+!#SD-r!$OO\!sv'>tr_!sy-!#@S\Aux=lxor_m1_mod64!#K8YTreeMem8pb!uU$4!uVc!#Tb+!vLf<tr_!sw+!vJ`>!#\e$32!#b:$!#E|B1!#E4_9scs!#E5h=!t^%_of_rev!$:r73and!t~[!t7,7pins_okI!#7Bh0!#4advv!uJc8vb_goal!$dmf;LmatchModel8wb_range!s~sp!s~'!v[c3vf!y$d8f!v\'!yqcrg!so$!#O__!#Bm&!#O]`7flat_ok!sk`6sok_ok!#=hJ>Riscv!sE+8store!tR\!vu,>symex_!su'!#<]2!$;k%e!$;%Ee!#<|<to_na!#4tc8!xp&!yad;!uj&!#h<Y!#mX714dfCu!#JJ_9sym!%Bo%1!{Lasentry00K!slg!#L%j:I!v;j!}sa3run!yWd!v8$!t]%!%4u=N00!$@|@5bv_eq!#4:`regs!#4:d_reg!#7Idchang!$v;Z!sn-sr_pi!$yOZ!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#D5^!v-+_log!#QYU7CatExec6wbytes!#Q9RZ_to_le_!sc&!#EQ59eq_rect!$3|g!#A@-2p!%:eV!#cw75dfF_2!stp3!#n&h>DI_st!$={^!#|+?<set!$?$g!#p+,!u$%pb!tzs?set!%%f/!$-5k7arr_s!%Drt>ds!u#b!v~=fcK!t|r7tree_id!%&dg!%2h+4toff!sxp5tsize!}dk6addm16!suk8sx!sw&!wer;set!$@0z!xi%!yi~2!{bi?!{b%!%UP{=se!t+-!$m49x!$#-j7DI_eqs!#3}s@set!%Pjb!t/Il!%Qsr5fdi!v/u6d!#aR$!$4`7f_equal!$?[d<!#at$!#ar&!#hA;!$Et%6!$&f<opp!vpk19HREGS_via!$Oy;tra!#H\a6s!%Yz$!#J8a:!%I9$_sub!#Dy8False!%+{b!z/08ins_cond!$DZt>!t%'_!{;$".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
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
Local Abbreviation SP := (sp - 112).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DFAST_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).

Let HL : ZRH6u DFAST_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflFast6u_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflFast6u_1.HREGS_via S flush sp).


Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
  end.

Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | apply even_plus_shl1; [assumption | lia | nf; lia]
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

(*      split (             , G02 with       ; statements unchanged): the dn_run below is opened by       's
   L1SymSplitE1 (l1sx_open, then its cut tactics), and every tagged goal is closed by close1 in goal-range sentences, the
   last range first. close1 tries this text's own closers first, each guarded by the goal's shape (the table reads on
   `exists`; unhide + lia on the `<=` / `\/` goals), then symex_auto's branches in their order with a text-local
   store closer (sx_store_kw), then side_closer's branches by goal kind, their order kept within each kind. *)
Local Ltac run_gen_open base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    l1sx_open s6u_segs dfCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* a premise equal to the goal up to syntax only (assumption's conversion checks were the cost on `<=` goals) *)
Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
(* a region's base: its lower bound with numeral offsets stripped (S + 5888 -> S) *)
Local Ltac lo_base lo :=
  lazymatch lo with
  | ?b + ?k => lazymatch isZcst k with true => lo_base b | false => lo end
  | _ => lo
  end.
(* keep_within A: clear every Prop hypothesis that is not a linear relation whose maximal subterms each occur in A, or
   are numerals, or are built by + - * ^ from such *)
Local Ltac kw_z e A :=
  lazymatch A with
  | context [e] => idtac
  | _ => lazymatch e with
         | ?a + ?b => kw_z a A; kw_z b A
         | ?a - ?b => kw_z a A; kw_z b A
         | ?a * ?b => kw_z a A; kw_z b A
         | ?a ^ ?b => kw_z a A; kw_z b A
         | - ?a => kw_z a A
         | _ => lazymatch isZcst e with true => idtac end
         end
  end.
Local Ltac kw_p P A :=
  lazymatch P with
  | ?a /\ ?b => kw_p a A; kw_p b A
  | (?a <= ?b)%Z => kw_z a A; kw_z b A
  | (?a < ?b)%Z => kw_z a A; kw_z b A
  | (?a >= ?b)%Z => kw_z a A; kw_z b A
  | (?a > ?b)%Z => kw_z a A; kw_z b A
  | @eq Z ?a ?b => kw_z a A; kw_z b A
  end.
Local Ltac keep_within A :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac end;
      tryif (kw_p T A) then fail else clear H
  end.
(* symex_store_auto's step (SymEx2Tac) with its writability subgoal in three passes over the candidate region facts W:
   only the stored bytes' range (clear - Hx); then, for a W whose region base occurs in that range, only the facts over
   the range's and the region's atoms (keep_within); then symex_store_auto's own `apply W; lia` *)
Local Ltac sx_store_kw :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx;
    first [ match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; clear - Hx; lia
            end
          | match goal with
            | W : forall y : word, ?lo <= bv_unsigned y < _ -> ?m y <> None |- ?m' x <> None =>
                let b := lo_base lo in let T := type of Hx in
                lazymatch T with context [b] => idtac end;
                apply W; match goal with |- ?G => let A := constr:(T /\ G) in keep_within A end; lia
            end
          | match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia
            end ] ].
(* symex_auto's branches (SymEx2Tac) in their order, the store branch = sx_store_kw *)
Local Ltac auto_f :=
  first [ solve [sassum_ce | lazymatch goal with |- _ = _ => reflexivity end]
        | solve [(lazymatch goal with |- ?G => symex_arith_prop G end); lia]
        | solve [symex_ret_auto]
        | solve [symex_read_auto]
        | solve [sx_store_kw]
        | solve [symex_sok_auto]
        | solve [lia]
        | solve [split; lia] ].
(* side_closer's branches, one by one *)
Local Ltac s_lia := solve [nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]].
Local Ltac s_getr := solve [match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end].
Local Ltac s_even := solve [apply even_plus_shl1; [assumption | lia | nf; lia]].
Local Ltac s_zcond := solve [nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close].
Local Ltac s_head := solve [nf; head_read].
Local Ltac s_read := solve [nf; symex_read_auto].
Local Ltac s_rod := solve [nf; rod_read].
Local Ltac s_sok := solve [nf; symex_sok_auto].
Local Ltac s_store := solve [nf; symex_store_auto].
Local Ltac s_intros := solve [intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia]].
(* side_closer by goal kind: each kind keeps side_closer's order and drops the branches that cannot close it *)
Local Ltac side_f :=
  lazymatch goal with
  | |- _ \/ _ => solve [sassum_ce]
  | |- ~ _ => first [ solve [sassum_ce] | s_zcond ]
  | |- forall _, _ => first [ solve [sassum_ce] | s_intros ]
  | |- exists _, _ => first [ solve [sassum_ce] | s_head | s_read | s_rod ]
  | |- (_ <= _)%Z => first [ solve [sassum_ce] | s_zcond | s_intros ]
  | |- _ => first [ solve [assumption] | s_lia | s_getr | s_even | s_zcond | s_head | s_read | s_rod | s_sok | s_store
                  | s_intros ]
  end.
(* E1's symex_cbn_in (SymEx2Tac) word for word except its last step: the recast of Hms to its cbn form is done as       's
   l1_symex_cbn_in does (                  (1);                     BuildTree6u_10), an unchecked T2 = T and eq_rect_r, so
   the elaborator does not compare the two forms; #[local]: this text only *)
#[local] Ltac SymEx2Tac.symex_cbn_in H ::=
  let T := type of H in
  let T1 := eval cbv beta iota delta [sc_denot br_ok flat_ok dj_ok sok_ok r_s r_lo r_hi] in T in
  let T2 := eval cbn [r_s r_lo r_hi e_s e_k e_w e_v
       ed vv vf1 vf2 mkE reg_of_nat F0 F0'
       Nat.ltb Nat.leb Nat.sub nth app
       mem_denot msize_bytes] in T1 in
  let E := fresh "__rcE" in
  let H' := fresh "__rc" in
  assert (E : T2 = T) by exact_no_check (@eq_refl Prop T2);
  assert (H' : T2) by exact (@eq_rect_r Prop T (fun P : Prop => P) H T2 E);
  clear E H; rename H' into H;
  rewrite ?Z.add_0_r in H.
(* this text's own closers (they were its sentences after the run: dn_side, df_side) *)
Local Ltac t_unh5 A15 GP2 GS2 RP2 RS2 :=
  solve [first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia]].
(* one tagged goal (L1SymSplitE1's tags: 0 = scs, 3 = fb, 4 = rg): closed, or close1 fails and `try` leaves it as it was *)
Local Ltac close1 A15 GP2 GS2 RP2 RS2 :=
  lazymatch goal with
  | |- l1sx_todo 0%nat ?G => change G;
      first [ lazymatch goal with |- exists _, _ => first [ s_rod | s_read ] end
            | lazymatch goal with |- (_ <= _)%Z => t_unh5 A15 GP2 GS2 RP2 RS2 | |- _ \/ _ => t_unh5 A15 GP2 GS2 RP2 RS2 end
            | auto_f
            | side_f ]
  | |- l1sx_todo 3%nat ?G => change G;
      try (intros; symex_cbn; solve [auto | split; auto | lia]);
      first [ lazymatch goal with |- forall _, _ => s_intros end | auto_f | side_f ]
  | |- l1sx_todo 4%nat ?G => change G;
      try (split; [lia|]); try (split; [lia|]);
      first [ lazymatch goal with |- (_ <= 2 ^ 64)%Z => t_unh5 A15 GP2 GS2 RP2 RS2 end
            | auto_f
            | side_f ]
  end.
Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UI := fresh "UI" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  pose proof (zrh_HD2 _ _ _ _ _ _ _ HL) as UHD2; pose proof (zrh_PV2 _ _ _ _ _ _ _ HL) as UPV2; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DFAST_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DFAST_FRAME6u, DFAST_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in let P19 := fresh "P19" in
  let P20 := fresh "P20" in let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DFAST_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* the symex / close tactics of the match tally block (were inside dist_blk_near / dist_blk_far) *)
Local Ltac dn_fin HDI Hms HRG HR Hfr X str ml sn ms dc Elbs Elen :=
  clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms;
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
    [KSymNext; KPb (lbs + sn) (wrap16 (wrap32 (str - ms))); KSymNext; KPb (lbs + sn + 1) (Z.shiftr (wrap16 (wrap32 (str - ms))) 8);
     KSymNext; KPb (lbs + sn + 2) (wrap8 (ml - 3));
     KFc TL (arr_get length_code_a (ml - 3) + 257) (arr_get (ds_dyn_ltree_fc X) (arr_get length_code_a (ml - 3) + 257) + 1);
     KFc TD dc (arr_get (ds_dyn_dtree_fc X) dc + 1);
     KLookahead];
  lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
  split; [exact Hms|];
  split;
  [ eq_DI; unfold fdist_st; rewrite Elbs; unfold fdist, fdist_D, d_code; subst str ml sn ms;
    st_close ltac:(first [rewrite Elen | rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia | rewrite Z.shiftr_div_pow2 by lia])
  | split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr] ].
Local Ltac dn_run dirs str ml sn ms lk mlz X :=
  run_gen HPINST 150%nat dirs
    [RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 35); RVal (EVar 40%nat);
     RVal (EVar 41); RVal (EApp1 2%nat (EAdd (EVar 41) (ELit 257))); RVal (EVar 42);
     RVal (EVar 45); RVal (EApp1 3%nat (EVar 42)); RVal (EVar 36); RVal (EVar 44); RVal (EVar 48)]
    [(10, EVar 36%nat); (20, EVar 46%nat); (21, EVar 43%nat); (23, EXor (EVar 43%nat) (ELit (-1))); (26, EVar 47%nat);
     (27, EXor (EVar 47%nat) (ELit (-1)))]
    [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 32); (41%nat, 29); (42%nat, 30);
     (43%nat, 2 ^ 63); (44%nat, 65537); (45%nat, 2 ^ 18); (46%nat, 2 ^ 63); (47%nat, 2 ^ 63); (48%nat, 2 ^ 31)]
    [str; ml; sn; PB; lbs; ms; arr_get length_code_a (ml - 3); arr_get dist_code_a ((str - ms + -1) mod 2 ^ 16); S + 212; lk; ds_sym_end X; S + 5888; S + 2504; mlz]
    X.
(*      (             ): dn_run with symex left open (L1SymSplitE1's l1sx_open) *)
Local Ltac dn_run_open dirs str ml sn ms lk mlz X :=
  run_gen_open HPINST 150%nat dirs
    [RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 35); RVal (EVar 40%nat);
     RVal (EVar 41); RVal (EApp1 2%nat (EAdd (EVar 41) (ELit 257))); RVal (EVar 42);
     RVal (EVar 45); RVal (EApp1 3%nat (EVar 42)); RVal (EVar 36); RVal (EVar 44); RVal (EVar 48)]
    [(10, EVar 36%nat); (20, EVar 46%nat); (21, EVar 43%nat); (23, EXor (EVar 43%nat) (ELit (-1))); (26, EVar 47%nat);
     (27, EXor (EVar 47%nat) (ELit (-1)))]
    [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 32); (41%nat, 29); (42%nat, 30);
     (43%nat, 2 ^ 63); (44%nat, 65537); (45%nat, 2 ^ 18); (46%nat, 2 ^ 63); (47%nat, 2 ^ 63); (48%nat, 2 ^ 31)]
    [str; ml; sn; PB; lbs; ms; arr_get length_code_a (ml - 3); arr_get dist_code_a ((str - ms + -1) mod 2 ^ 16); S + 212; lk; ds_sym_end X; S + 5888; S + 2504; mlz]
    X.
Local Ltac dn_side A15 GP2 GS2 RP2 RS2 :=
  try (first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia]).
Local Ltac df_run dirs str ml sn ms lk mlz X :=
  run_gen HPINST 150%nat dirs
    [RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 35); RVal (EVar 40%nat);
     RVal (EVar 41); RVal (EApp1 2%nat (EAdd (EVar 41) (ELit 257))); RVal (EVar 42);
     RVal (EVar 45); RVal (EApp1 3%nat (EVar 42)); RVal (EVar 36); RVal (EVar 44); RVal (EVar 48)]
    [(10, EVar 36%nat); (20, EVar 46%nat); (21, EVar 43%nat); (23, EXor (EVar 43%nat) (ELit (-1))); (26, EVar 47%nat);
     (27, EXor (EVar 47%nat) (ELit (-1)))]
    [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 32); (41%nat, 29); (42%nat, 30);
     (43%nat, 2 ^ 63); (44%nat, 65537); (45%nat, 2 ^ 18); (46%nat, 2 ^ 63); (47%nat, 2 ^ 63); (48%nat, 2 ^ 31)]
    [str; ml; sn; PB; lbs; ms; arr_get length_code_a (ml - 3); arr_get dist_code_a (256 + (str - ms + -1) mod 2 ^ 16 / 2 ^ 7); S + 212; lk; ds_sym_end X; S + 5888; S + 2504; mlz]
    X.
Local Ltac df_side HRT str ms :=
  try (nf; eapply (dist_code_read R6u s6u_segs _ trod_ok6u HRT (256 + (str - ms + -1) mod 2 ^ 16 / 2 ^ 7)); first [reflexivity | cbn [tr_dist_code R6u]; lia]).



(* ------------------------------------------------------------------ *)
(* +0x18c: the match: _tr_tally_dist(strstart - match_start, match_length - MIN_MATCH), lookahead -= match_length, *)
(* then match_length <= max_insert_length && lookahead >= MIN_MATCH ? +0x2fc (inserts) : +0x3ec (no inserts) *)
(* ------------------------------------------------------------------ *)

Definition dist_pc (X : deflate_state) : word :=
  if ins_cond (fdist_st X) then ((waddr! (AddrU.f_deflate_fast + 0x2e0)) : word) else ((waddr! (AddrU.f_deflate_fast + 0x3d0)) : word).

Lemma ins_cond_fdist : forall X,
  ins_cond (fdist_st X) = (ds_match_length X <=? ds_max_lazy_match X) && (3 <=? ds_lookahead X - ds_match_length X).
Proof using . intros X. unfold ins_cond, fdist_st. cbv zeta. cbn [set_tree_fc tree_fc]. dsred. reflexivity. Qed.

(* the three sym_buf bytes as the binary computes them *)
Lemma fd_lo : forall a b, wrap16 (wrap32 (a - b)) mod 2 ^ 8 = szwrap 32 (a - b) mod 2 ^ 8.
Proof using .
  intros a b. rewrite wrap16_mod', wrap32_mod. rewrite !mod_pow2_le by lia.
  destruct (szwrap32_shift (a - b)) as [q Eq]. rewrite Eq.
  replace (a - b + q * 2 ^ 32) with ((a - b) + (q * 2 ^ 24) * 2 ^ 8) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma fd_hi : forall a b, Z.shiftr (wrap16 (wrap32 (a - b))) 8 mod 2 ^ 8 = ((a - b) mod 2 ^ 32 / 2 ^ 8) mod 2 ^ 8.
Proof using .
  intros a b. rewrite Z.shiftr_div_pow2 by lia. rewrite !shr8_mod8. f_equal.
  rewrite wrap16_mod', wrap32_mod. rewrite !mod_pow2_le by lia. reflexivity.
Qed.

Lemma dist_near_a : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 ->
  ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  fdist_D X < 256 ->
  ds_match_length X <= ds_max_lazy_match X -> 3 <= ds_lookahead X - ds_match_length X ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m s6u_rom) (mkst R (dist_pc X) M s6u_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  ltac2:(KReplay.run1z (kr_t_DeflFast6u_2 ()) [] "#>~}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&!sX$@O1S1AO1S1BpB1000S1CQ1Cg003nS1Dg005NS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006WS1Fg007nS1Gf2f1f0O<g009BS1H!s]%5flush!sW$f4O4g00:QS1I!tm%:kS1Jf5g00;lS1KQ!uw$<OS1L!ue$!v2$MO1S1Ng00<mS1Og00=IS1PQ15Q1NO2dO3O2g00=lS1Qg00?0S1Rf2O1O1O3g00@PS1Sg00@kS1TQ1LQ11!ve+UQ1Rf3O1O2Q1T!s2&Q!tI&1Q!vp%V!sQ%WO2O2Q1SQ1Tg00AGS1Xg00AeS1Yf4!sh+!s2$g00CAS1Z!sp'!t;&[g00C^S1\!v_$O1O2S1]!s|,Q!sw$E8S1^f5O1!uJ$FWS1_Q!s7%g00G3S1`Q1[!t#$!xb$aO2S1b!sk/Rf6!sR%PS1cf6!th+!s2$Q!t?'!t<&HmS1df7!sK&g00JIS1eQ1df8O1Q1UO2Q1ZQ1Ug00JfS1f!u0+!u'1LES1gf9!sm%_Q!s2%Q!ty,!vl%!zr$hO1S1iO1S1jO2S1k!sq3M`S1lf:!sq+!s2$!sq-1!s%-!vv&mO1S1nO1S1oO1S1pO2S1qO2!v_$OBS1r!t-+f0O2S1sQ1_f0!st'2!sz1!|0$t!yS$!s$&S1u!ts3O`S1vQ1rg00Q2S1wf=O1f1O3S1x!u,&x!un'!s%>!yt$yO1S1zO1S1{!tC1|O1S1}O1S1~O2O2!}`%i201ipB1120Q!uN&!uD4nO1S20!sk$2!wp1Q!u''RRS22f>!u'&23!u'%23Q!t:/!t5'_g00T2S24f=!|'&zO1S25!y]&Rf>O1Q1lf>!z%+Ug00UCS26Q1cf?O1Q1Rf?!yL%f?Q!#3`GQ1FQ1GfBfAf@O<Q!}w$U`S27g00VaS28!v~41!w%71!s/1!yJ+29O1S2:O1S2;!w=02<O1S2=!s:/O1S2>!t=71Q!sO5?!tf:1Q2<!sR1O1S2@g00W!uy>O6S2A!vF1!}F$!}>'!t;$7O1S2BO2S2CfBfAO;!vL%Y6S2D!w0MCfBg00Z?S2EfAO1g00[YS2F!s2&]1S2G!s2&^IS2HfAO1O?!yp$I!zH$\fAO1Q!#52+3!sB+g00_aS2I!sG$2I!sG-!s`%f!s`%!#3b'3O2!}s&a>S2JQ1>Q1>Q2JQ1C!s%$Sg00aXS2KQ28g00b[S2Lp,2fxfGQ1KQ1<!wI11!xw:1!#6@$2MO1S2N!wb3!wh'OQ1OO3S2PfEg00c\S2QO5Q!t?'1g00dgS2RfDO1f0Q2QO5!up&!{KNFf0g00fAS2SfDO1!{U$Q!#<'61O4S2T!vw'=Q1Jf1!ui$5Q1N!tw&UO2S2VQ1QQ!#7n$D!#7n%!wY/!s`1!#3?$4O1S2WO1!sm&XO2S2Y!sm$g!tc$!se?2Q!|^%ZO1S2[!sh&\O2S2]!sh$R!sh,6Q15O1S2^Q1Ig00gSS2_g00h3S2`!u}$i:S2aQ2^Q2UQ!s/&X!s/'\!s/&!tH+2:!u#+b!sB312Q1mO1S2c!sJ+d!sJ4n!sB+e!sB4!uI$f!sE&g!sE4t!sa&g00iZS2hQ2^O1S2iO3!s$1S2j!{3$j:S2kO3S2l!vc,3f1O2S2mQ1JfIf1O2O3!#86&11rpB11!#7h$!s$'i221MpB012!s3$31R!s3$3O2f0Q27Q28Q2>Q2?Q2@Q!#3?32CfDfC!~}$Q!~xOFfEQ2E!y_$2F!s,%G!s,%H!xF$!~d1D!~d:Q2I!s[%!~_7D!~_7!tvSGfFQ2EfE!tv%!s,$G!s,%HfE!tv4E!tv>E!tv;E!tv5Q!#4P6Q2K!wR$!#3,%KQ2PfIQ!#3A0Q2RfH!#3<]Jf0Q2SfH!#37&!~w/!~_/H!~_8!~:+H!~:3!}j+!s@'2^Q!zr+!zi%M!zi/!zd5!z_'!zZ/!x6NIfHQ2EfG!x6%!s,$G!s,%HfG!x64H!x6>H!x6;H!x66!s{/I!s{>I!s{;I!s{3!y1GOQ2PfM!y16L!y1^N!y1%L!y1CL!y1AL!y1<L!y1<Q!#5$$n!y4P!w>+K!w>>L!w>;L!w>4!s]/M!s];M!s]1!wsGSQ2PfQ!ws6P!ws^R!ws%P!wsCP!wsAP!ws<P!ws<U!}~T!vu+O!vu;P!vu1g00jZ!#:6CRfQf=!#I]&k_S2o!sY/fR!sR'fQO8!sK%ljS2pQ28!sB%fQO4!s>%n4S2qfQO1!s5%oKS2r!sM'p!sM+10TS2s!tY+fR!vW$g011[S2t!sz%g012_S2u!vr%2tfRg013gS2vp,1pO1Q2CO3Q1=g0154S2w!uy$B!sw&0O1g015MS2xQ1AO1S2yO3O1S2zQ!sP'fTf1O1Q!s?%!#>4&41x!wN$4!wN/!#;Q%!v21S!v2+R!v2$Q!v,%!s=$fR!u^$Q2qfR!v$$Q!u{%!sV'!sC%!uv-S!u[+!sf$Q!ul-SQ!ug3Q!u;/U!u;4!u65!|iGXQ2PfV!|i6U!|i^W!|i%U!|iCU!|iAU!|i<U!|i<Z!#;iT!xN1U!xN+T!xN/V!xN$U!xN+U!xN/V!sV$U!xN5V!x=+V!xN3V!xNAX!xNG!tl+W!tl$V!tl+V!tl/W!tl$V!tl5W!t[+W!tl3W!tlAY!tlD!z:G\Q2PfZ!z:6Y!z:^[!z:%Y!z:CY!z:AY!z:<Y!z:<^!z:U!x+$Y!x+$X!x++Y!x+/Z!x+$Y!x+5Z!ws+Z!x+3Z!x+A\!x+E!tW%Z!tW/[!tW$Z!tW5[!tF+[!tW3[!tWA]!tWB!y[G`Q2Pf^!y[6]!y[^_!y[%]!y[C]!y[A]!y[<]!y[<b!y[Uqf\!wo/^!wo$]!wo5^!w^+^!wo3^!woA`!woC!tK+_!tK$^!tK5_!t:+_!tK3_!tKAa!tK@!y:GdQ2Pfb!y:6a!y:^c!y:%a!y:Ca!y:Aa!y:<a!y:<f!y:U!wc$a!wc$`!wc5b!wR+b!wc3b!wcAd!wcA!t62c!s}+c!t63c!t6Ae!t6>!xqGhQ2Pff!xq6e!xq^g!xq%e!xqCe!xqAe!xq<e!xq<j!xqU!wN-e!w=+f!wN3f!wNAh!wN?!sh%g!sy3g!syAi!sy<!xGGlQ2Pfj!xG6i!xG^k!xG%i!xGCi!xGAi!xG<i!xG<n!xGUtfi!w93j!w9Al!w9=!sf%k!sfAm!sf:!wwGpQ2Pfn!ww6m!ww^o!ww%m!wwCm!wwAm!ww<m!ww<r!wwWm!v~Ap!v~:fV!#``OpfoQ2EfnO1Q2F!s,%G!s,%Hfn!#``%g015oS2{Q28fpg0172S2|!ti&1LQ13O1g018:S2}g018YS2~!s8$98S30Q1rQ2Efo!#yx$v!s5/O7!wN$!s~+:JS31!s~'[Q2}!s%$~O1O1S32Q!sr&F!sr1F!sr9;PS33!sr,!se,G!se1G!se-g01<VS34!sj'=aS35!sj%!v[&1SQ2H!sX$6!sV%>gS36!sV$!sH$!sD'!#Wq%@0S37!sA23!sA%ADS38!wmMqf!sg+<g01BQS39!sK$!vk&!u~&!uF&!sQ'5!y|/!}/GuQ2Pfs!}/6r!}/^t!}/%r!}/Cr!}/Ar!}/<r!}/<w!}/U!yX$rQ!{G3!zI'!y]'Efq!{81q!zD3sQ!{3/!z~/r!z~1r!s`6!zy:!s`0G!s`/!zt%sQ!zo8r!zo&Q!zj%s!zO+r!zj&Q37!s<2!w-$!z`Otfs!sb'<Q!z[-r!z[%!s,$!u$$!sL'!z[1!us+t!vU<s!vU1s!vU3t!vU<!s`0G!s`/!vU%t!vU9s!vU1t!v?+s!vU-!s<1!vUTuft!sb'!vU0s!vU%!s,$!u$$!sL'5!~0QyQ2Pfw!~06v!~0^x!~0%v!~0Cv!~0Av!~0<v!~0<{!~0Zv!ym<u!ym1u!ym3w!ym<v!ym1v!ym3w!ym9v!ym1w!yW+v!ym-!s<1!ymTxfw!sb'!ym0v!ym%!s,$!u$$!sL'5!}B7x!uq<w!uq1w!uq3x!uq9w!uq1x!u[+w!uq-!s<1!uqTyfx!sb'!uq0w!uq%!s,$!u$$!sL'5!|^O}Q2Pf{!|^6z!|^^|!|^%z!|^Cz!|^Az!|^<z!|^;p+01@!|aZz!y4<y!y41y!y43{!y49z!y41{!xv+z!y4-!s<1!y4T|f{!sb'!y40z!y4%!s,$G!s,%!sL%5!{}/!u5%|!u59{!u51|!tw+{!u5-!s<1!u5T}f|!sb'!u50{!u5%!s,$G!s,%!sL%5!{ALp+01BQ2P!y%$!{G6~!{G]p+01A!{J%~!{JC~!{JA~!{J<~!{J?D!{JT!xY%~!xY9}!xY0!vP$!xF+~!x\,!s?5!x_S!vX$!wX&!sh%!xe0~!xe%!s,$G!s,%!sL%5!zr-!tq'A!tX'!sv$!tt1!sB4!twWB!sp$!sk-!tz/!s:&Q2F!s0+G!s0+!sX+5!zkNF!zk&D!zk5p+01C!znaE!zn$!so&!zq@!sJ&!zt>!sl'!zw8!sC/!zz8H!zzU!xa'C!xE/B!xa1D!sB/C!xaZE!wG&!sk+!xa3C!xa+C!xa+C!xa+C!xa+!te+E!te/D!teZ!t?$E!sk-!te3D!te+D!te+D!te+D!te%!zFJJ!zF&H!zF9G!zFaI!zF+G!zFFG!zFDG!zF?G!zF?L!zFU!x@$G!x@/F!x@ZI!w$&H!v$,!x@1G!x@+G!x@+G!x@+G!x@&!tGU!uq$I!sm&H!tG6H!tG+H!tG+H!tG+HO1O5!y_JN!y_&L!y_9K!y_aM!y_+K!y_FK!y_DK!y_?K!y_?P!y_U!wzQL!tQ$!wH&J!ud&g01C[S3:!sG$O1Q1S!sz&!s6+Q2sg01DjS3;!t1@!t#&KO1O8!vx$!si%!v%$2t!x0&6!sW'O2S3<Q1FO!#fA2p+01N!#ur@!z$1L!z$+L!z$+L!z$+L!z$NR!z$&P!z$9O!z$aQ!z$+O!z$FO!z$DO!z$?O!z$?T!z$Q!sN%f0Q!y<%N!y<2O!y<'Q!y7IN!y7'!w2$O!y7/OQ!y&=Q!#{vB!t`,P!t`RO!t`'Q!sd%!t`-P!t`>R!#wx>!zb1P!zb+P!zb+P!zb+P!zbNV!zb&T!zb9S!zbaU!zb+S!zbFS!zbDS!zb?S!zb?X!zbY!xs,R!xsRR!xs'T!tj%!xs-S!xs>U!#}mB!tNKS!tN'U!tS$!tN/T!tN>V!#z/<!zA1T!zA+T!zA+T!zA+T!zANZ!zA&X!zA9W!zAaY!zA+W!zAFW!zADW!zA?W!zA?\!#5}Y!xaLU!xa'W!x8$!xa/W!xa>Y!$#jA!wb%!sf=Z!$#j:!yG1X!yG+X!yG+X!yG+X!yGN^!yG&\!yG9[!yGa]!yG+[!yGF[!yGD[!yG?[!yG?`!yG[!wy$Z!wy>]!wyI[!wy+[!wy+[!wy+[O1O5g01F4g01FOS3=!t%$O1g01GhS3>!s5&f>O3Q!sC/I=S3?!s8&^O1Q!sP%^O1f?O3!s4-!#3y2^!t]+^!t]+^!t]+^!yX$!w+&r!#y8'p+01_!#dX$]!wL,!sF+F!sF-!$^v6!#eD&!sM,!$ZS/SQ1Ig01IXS3@g01JfS3!#Z9&_O1O1Q!s5%!sW&1S3B!t'/1eg01L?S3Cg01L_S3DQ1rg01M?S3E!sm/O2O1S3Fg01NZS3G!sA/S3HO2Q1eQ3CQ!sf$Q!sa%!tA'O2S3IO1S3JQ!s_%!s?/K!t\&TQ1XQ!so%TQ3JQ3F!z#/!}MJe!}M&c!}M9b!}Mad!}M+b!}MFb!}MDb!}M?b!}M?g!#MoS!zP5a!zPBb!zPIb!zP9Q3@Q!zF+!uB$Q!z73!yE3!uk+!z$$LQ!y{+!s<$S3MO2Q!yE2M!yE,L!yE0!uH8c!uHIc!uHFc!uHKc!uH,N!uH,!s<$S3O!uH5O!uH,N!{eTi!{e&g!{e9f!{eah!{e+f!{eFf!{eDf!{e?f!{e?k!{ea!x{$e!x{If!x{Ff!x{Kf!x{,P!x{,!s<$S3Q!x{5Q!x{,P!{C>!tw$g!twFg!twKg!tw,R!tw,!s<$S3S!tw5S!tw,R!zrRm!zr&k!zr9j!zral!zr+j!zrFj!zrDj!zr?j!zr?o!zra!uD$i!xRFj!xRKj!xR,T!xR,!s<$S3U!xR5U!xR,T!zI2!tN/k!tNKk!tN,V!tN,!s<$S3W!tN5W!tN,V!yxO21!yx&o!yx9n!yx`20!yx+n!yxFn!yxDn!yx?n!yx>23!yxW!x%/m!x%Kn!x%,X!x%,!s<$S3Y!x%5Y!x%,XO!#4r1!t/8o!t/,Z!t/,!s<$S3[!t/5[!t/,Z!y0N5!y0%23!y0822!y0a4!y0'22!y0E22!y0C!sl$!y0;!sC+!y087!#4&Y!wb721!wb'!w_+!s9'!w\3!sE'!tj%!wh+!sx4!sF&!s&$2!sf63!sfB3!sf,!xgJ9!xg&7!xg96!xga8!xg+6!xgF6!xgD6!xg?6!xg?;!xgU!wA15!wAB6!wA,g01P7S3\!#:S,E!w&$!sg%r!$8[$!wD&!$MK9f0!$M>'!vg$!t&$7i251z!tr$5ftQ1]fEO6!st,8!$NA<1]!su0!tX$O7Q!tr0F!t7+!tr0:!$D51!th,!sW$9!sq%!tc&q!#Dv+fB!tj/9!$D{2!sN+!st08!tg7G!t6+!tg0;!$<;1!tg,!sW$:!tg0n!#>k+f?!tg/:!$=%2!sN+!st0!u]&g01PS!{iC!%Kk'ra!{v/,2HH!{j%!~7&F!sD$!yj$!sN&!%Zv-oO1S3]O1S3^O2S3_O2S3`O2S3a!si-Xp,1SO2S3b!s5$ep,1S!%Sz;!%T$%WO1S3cO1S3d!#9=$!$j-$!s$&S3fO2S3gQ!t@%hO2S3i!t@'_Q1X!y{+O2S3j!tE%!z7-]O2S3k!sd$O2S3l!t{/!xr+O2S3m!sa&!y-,!sa$n!sa+o!sa13!sa,p!sa'!x$+ZQ1[!#D=,!sf$q!sp+r!sp0!$aZ&O2S3s!u6'!$an,2S3t!ut&uO2S3v!tV15!sd,w!tV'5!},-!w='2c!vo'xO1S3yO2S3z!ta+{!s{/g01QfS3!$@w$!{N%!s~%!s8'Q3KO2!sb+}!s_/RlS3~!s_-_!s_$!s8'!|Q&3BO2S40!sj,41O2S4!s0$3O2S44O2S45O2S46O2S47O2S48!#9y$3aQ48!#9DIA!#9D%?!#9D8>!#9D`@!#9D'>!#9DE>!#9DC>!#9D>>!#9D>C!$'UT!vd$1SQ3iQ47!vmJE!vm&C!vm9B!vmaD!vm+B!vmFB!vmDB!vm?B!vm?G!vmU!vd$1SQ3lQ46!vmJI!vm&G!vm9F!vmaH!vm+F!vmFF!vmDF!vm?F!vm?K!vmU!vd$1SQ3oQ4!#rXI2M!vm&K!vm9J!vmaL!vm+J!vmFJ!vmDJ!vm?J!vm?O!vmU!vd$1SQ3rQ44!vmJQ!vm&O!vm9N!vmaP!vm+N!vmFN!vmDN!vm?N!vm?S!vmU!vd$1SQ3vQ43!vmJU!vm&S!vm9R!vmaT!vm+R!vmFR!vmDR!vm?R!vm?W!vmU!vd$1SQ3{Q4!#P6JY!vm&W!vm9V!vmaX!vm+V!vmFV!vmDV!vm?V!vm?[!vmU!vd$1SQ3}Q41!vmJ]!vm&[!vm9Z!vma\!vm+Z!vmFZ!vmDZ!vm?Z!vm?_!vmU}Q41g01T1S49g01UAS4:!#Nj%\p,1SQ3fg01VLS4;fnp+01bQ1Og01W]S4<p-!#PA$hg01X9S4=O1g01XeS4>Q!s3&YES4?Q1rf1O2S4@g01YcS4AQ1r!sE$ZAS4Bg01ZeS4C!s;'[PS4Dg01[oS4EQ4Eg01\OS4Fg01\oS4GQ!sQ&Q4DQ!sG$Q!sB$]SS4H!sB:^7S4I!$#H$^bS4JQ1rQ1XO2S4Kg01_ES4Lg01_lS4M!sA$3O2S4NO4g01`OS4OO7S4Pg01`oS4Q!t27f3O6S4RO7S4SQ2xQ4EO1Q4PO8g01aS!sX,FO2S4Tg01b5f0f2g01bgS4UQ2_g01cAS4VO2S4WQ1I!s9&af0f2O2Q4VO3dg01d!to%Xf1O3O4S4Xi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!xs$9i2:4__p!s4%:S4Y!xA&1SQ1s!wz%Z!#Lk$!s3%[!yr-9!s+$:S4\f0Q3hp,1SfKO3i2;7__arith!t@$;i2<;liafast_de!td%<Q1OQ!yW-!yE$Q!yM&Q4@Q!y9&Q4B!w47Q!xs9Q4RQ!xq9Q!xl'dlS4]Q1rQ4NQ!xu%3fO2S4^O3S4_Q!xu$eOS4`!sJ$!y>%[O2S4aQ10Q3]O1O3S4bO4Q!y'%cO7S4d!x`,!tL>Q!t-$Q!t%&aQ1<O3S4e!sq&O8Q4TQ4X!x5%!x%%!wx%!wp%!wh'f!wh+f1!#Qo$f0!u:&!#VD%4hO2S4i!sC&1!sC&j!#X>,;O1S4kO2S4lO2!x@7mf0Q3b!x@'!x5%!w~%O:!$Q`$f2S4nQ1TQ3gg01fLS4oQ4!&5P$!s>$g01gQS4p!s;$!#Y,$!sT$f!},&qO2!sQ'!si%hVS4r!si0Q1eQ!s9&!#UA0ZO1S4!$2s$4tO1S4uO2S4v!t4&!t%%O2Q49Q!#4z']!#Vr-Q4;fop+01_!zD%Q4YQ!{'%u!sM+f<!un1g01i^!#8L%3HW!}}$w!|5$T!#a5'!&9Y,S4xQ1_!&/S-!wC$2!wQ$yO2S4zO2S4{!{m0!{p5g01jmS4|!yH$?Q1rf2O2S4}f1g01kKS4~!z&$O4S50!|A[!#4}84O6S5!{6C!|W&g01kiS52!s4$!#4M$!&>w%2S53!|T&2BO2S54O3S55O3S56!{r$!|W+57O7!|TI!s`&!|FKi2=4__x!#;;$=!|T&58!w9,1Sf2!|W+1Zf1!ty$O2S59!|^%5:!#[i&f1Q1Zf2!uB&;O2S5<Q!|R8=!|X&5=f0Q3s!xw-!yw+=O4!yw/i2>1H!s1$>!|r$!|&'tQ!|h2Q!|c&!#_@,Q1TQ2C!|h%5>!|h/tQ!|c34v!s_/!sT%O2g01lLS5?!tG-g!}''!&?H-!#ci-!#cx-hO1S5@!}I$5AO1!s$3S5B!s,%CO2S5D!~>'!#dh:!#dq05@O1S5EO1S5F!t%5!s~%G!#ep%5H!~^&S5I!u?,2>!#3Z-2>Q4uO2S5J!#38/S5KO2S5Lf!#mj$mYS5MQ5LO1Q!v50tQ!u;%N!s7&5G!#ci-5O!vq&S5P!sX,!tN-5J!wE5S5QO2S5Rf!s9$MQ5R!~X$nh!#iqd!#i'$!sN%O2S5SQ1T!s6'!wF$4O1S5TO2S5UO2p+02H!%H+Np+02bp+02a!#oQ%`!$E>&!s0%G!s0+H!s0&!&%x$!#l~'b!%?nD!t,$!{L%v!s82!%4t,!ss%!%5Y9!si4F!si>!%+a8!si4G!si234!si,!$}$5!sT'!$}'/2b!sI$!sE-!$uU+!sB5!#PT$!$h7O2c!w'&!sk+!$m312a!ww+a!ww+a!ww+aO!%H2Tp+02g!#N/%e!#N/8d!#N/`f!#N/'d!#N/Ed!#N/CdO1!#N/<!sC'!#N/7i!#N/S!z$+d!{`Ic!{`4c!zu6e!{`?d!{`4d!si9!{`=d!{`4d!{`6e!{`<d!{`4e!{D/d!{`1!sB4!{`Wf!t`%!sk,!{`3d!{`+d!{`+d!{`+dO!%I7:!t'$!w6?e!w64e!w66f!w6?e!w64e!w66f!w6<e!w64f!vr/e!w61!sB4!w6W!|X$f!sk-!w63e!w6+e!w6+e!w6+eO!%IpRp+02k!#3n%i!#3n8h!#3n`j!#3n'h!#3nEh!#3nCh!#3n>h!#3n>m!#3n\h!zi?g!zi4g!zi6i!zi?h!zi4h!zi6i!zi<h!zi4i!zM/h!zi1!sB4!ziWj!t`%!sk,!zi3h!zi+h!zi+h!zi+hO!%Jl8!t%$!vI?i!vI4i!vI6j!vI<i!vI4j!v,/i!vI1!sB4!vIWk!t`%!sk,!vI3i!vI+i!vI+i!vI+iO!%KDPp+02o!~2&m!~29l!~2an!~2+l!~2Fl!~2Dl!~2?l!~2>31!~2]l!y|?k!y|4k!y|6m!y|<l!y|4m!y`/l!y|1!sB4!y|Wn!t`%!sk,!y|3l!y|+l!y|+l!y|+lO!%L46!t#$!u\<m!u\4n!u@/m!u\1!sB4!u\Wo!t`%!sk,!u\3m!u\+m!u\+m!u\+mO!%L[Q33!|X%31!|X830!|X`32!|X'30!|XE30!|XC!sl$!|X;!sC+!|X85!#o]T!y7&30!y7<o!y7331!xs-!t_$!y7,!sB5!y7V32!ws&!sk+!y72!vc$!y7$!s0%G!s0+!sX+!%M,532!tj/1!u-1!sB4!u-W3!sp$!sk-!u-31!u-+1!u-+1!u-+1O!%M,O37!{=&5!{=94!{=a6!{=+4!{=F4!{=D4!{=?4!{=?9!{=U!xa'4!xE/3!xa15!sB/4!xaZ6!wG&!sk+!xa34!xa+4!xa+4!xa+4O!%M,236!te/5!teZ!sp%!sk-!te35!te+5!te+5!te+5O!%M,M3;!zF&9!zF98!zFa:!zF+8!zFF8!zFD8!zF?8!zF?=!zFU!wN$8!x@/7!x@Z:!w$&H!v$,!x@18!x@+8!x@+8!x@+8O!%M,Y3;!tL$!sm&9!tG69!tG+9!tG+9!tG+9!%0cL3?!y_&=!y_9<!y_a>!y_+<!y_F<!y_D<!y_?<!y_?A!y_U!wzQ=!tQ$!wH&;!ud'!yZ%=O!%Fj/!s6&!%80K!uP$8!vn$!sd%!uw$2t!w~%!%2M;3?!%LnM!tb$!yi%=!yi+=!yi+=!yiNC!yi&A!yi9@!yiaB!yi+@!yiF@!yiD@!yi?@!yi?E!yiQ!sN%f!%Ln%3?!y&2@!y&R?!y&'A!sd%!y&-@!y&>B!%LnK3A!t`R@!t`'!t7$A!t`/A!t`>C!%LnK!t`$!zb%A!zb+A!zb+A!zbNG!zb&E!zb9D!zbaF!zb+D!zbFD!zbDD!zb?D!zb?I!zbY!xs,C!xsRC!xs'!ww$D!xs/D!xs>F!%Lni!v+$!tN$!y=$E!tN/E!tN>G!%LnI3E!zA+E!zA+E!zA+E!zANK!zA&I!zA9H!zAaJ!zA+H!zAFH!zADH!zA?H!zA?M!#5}Y!xaLF!xa'!s4$G!xa/H!xa>J!%LnD3I!sf>K!%GsG3I!yG+I!yG+I!yG+I!yGNO!yG&M!yG9L!yGaN!yG+L!yGFL!yGDL!yG?L!yG?Q!yG[!wy$K!wy>N!wyI!%g1'3!%g1'3!%g1'!u2$5g0208S5V!w%C!$/L=Q32!$<0$g021GS5Wg0222S5XQ32!&Mu&!s%-32O1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O!$l@$!$A[$8O1S5_O2S5`g022JS5ag022oS5bQ1rQ5XQ3CQ1_g023NS5c!tY$[Q4UQ!$Da&5dQ5^Q5_!s:&!sr%eO<!$Fm4!$=\$!$=W+!$<c?ag0240S5f!$<G%!s~%g!$;U%!$;S:Q5`f0!$9f$O4i2?7!$H`%!s9$?O>Q2t!wH%g024WS5h!u=$rg0254S5ig025PS5j!s<%O2S5kQ32g0260Q1F!w|%2sp!x%1O6S5lg027<S5m!s`%Q1XQ1XO4S5nO4S5oO3g027\S5p!sF&5oO3!z6%1SQ1T!$&C'g0289S5qQ1<f0O2S5r!ws%5rQ3kO2O2S5sf4f1!'Zd%2S5tO2i2@2Hx!{K$@!s+$4Q1=Q5s!{70!%iD1!sQ$!{7$!zXa5Y!$E3%5WQ5XQ5YQ!yv+U!wz&uQ5aQ!yd1Q5c!s`$U!y_'UO2!y\&!yQfJ!sy'S5vQ5fQ!yLFu!yL,!yA4Q!y<'Q5iQ5k!uZ$lQ!xH%wO3Q!xC,w!xC1!#zp'!x4/n!x4%xf6f1Q5t!#4K%!w~/x!w~0S!w~zZ!w~1Z!w~+2B!w~&y!w~:ZQ2B!w~&!$DP$z!x%l54!wvJy!wvOZ!wv,{!wv0{!wv23!wv6!$Ak%|f8!wv;|!wv0U!wvz\!wv1\!|v,L!'OA$5}!w~&~!w~:\Q5}!#7K&}!|~t5}O2S60!x-J~!x-O\!x-+61!x-/61!x-25!x-6z!x-$62f:!x-:62!x-0W!x-:g028cQ1F!x,/!#8Y3p,2HLO8!st$rg02:3S63p,1S!wa%64Q1XO3g02:S!sqL_!%0_'g02;c!s^P!%,/,g02=6!u6PQ63!vq-!u6$5!u6'>I!tVQ!$J'+g02?Z!u;R!%-B+g02@i!u<U!$#m+O2S66!u<'B:!sqU1!sq07!sq'CK!sqK4n!uM'!%00-!|X%0!su$!u]$D!vCMTQ1[!%49,g02Ej!scR1!sc-G!v4L3jp+03_!'^G6p+03d!#r-$!#I&$!#I#$e!'Z<%5_!'ZS$68O2Q1Q!{F$!#Iy/!sU11!']H%69!sU$!&1L'3yO2S6:O1S6;!sd>L!$Th$6<!sl&=!tC&!$P?%!tG?j!sY&>!tG%1!'oE1!s%d3]O1O1S6?O1!s$QS6@O1S6AO1S6B!ur@5!sO$C!u?&D!u?z!s%56@!u8CE!sGA!s$%S6FO1S6G!xNA2Q1MO1S6HO1S6I!ub&J!ub&!%?h8!s%'!%?X%6KO1S6L!tG/MO2S6NO1S6O!tLA1!tL&PO1S6Q!tL&R!tL:1Q2;O1S6S!t5'TO2S6UO1S6V!u[C2WO1S6!s'$X!t5&Y!x?02Q2M!s~'ZO1S6[!sy@3cO1S6\!sq&]!sq$g02HIS6^Q6Ug02HgS6_!$cm&6`O1S6a!sy@4sO1S6b!sy&c!tl&!uU$d!vdC2!u%$eO1S6!'fT%6g!sg&aO1S6h!sg@!vu%i!s_&j!xk=!vF$!$_L&S6k!s/'lO2S6mO1S6nO3!tu?:!sV%o!t9&p!t9%6^Q6mQ!vL-qO1S6r!'d[&!s$3!#ZjIh!#Zj%f!#Zj8e!#Zj`g!#Zj'e!#ZjEe!#ZjC!'4O;!sC/!#Zj7!'4UT!wg/gQ!#9AAhQ69O2Q!#8v6hQ!#8`EhQ6>O2Q!#6j6hQ6DO2Q!#4Q6hQ6JO2Q!#3F6hQ6RO2Q!~R7hQ!~4$!}r7hQ!}\$!}:7hQ!||$!|t7hQ!|V$!|N7hQ!|8$!{X4hQ!{=$!z}>!so2i!w#=i!w#Gi!w#=i!w#=i!w#=i!w#=i!w#=i!w#=i!w#=i!w#=i!w#:i!w#A!~|Jl!~|&j!~|9i!~|ak!~|+i!~|Fi!~|Di!~|?i!~|?n!~|`k!zZ=l!zZGl!zZ=l!zZ=l!zZ=l!zZ=l!zZ=l!zZ=l!zZ=l!zZ=l!zZ:l!zZB!sm2m!vbGm!vb=m!vb=m!vb=m!vb=m!vb=m!vb=m!vb=m!vb=m!vb:m!vb?!~<I40!~<&n!~<9m!~<ao!~<+m!~<Fm!~<Dm!~<?m!~<>42!~<`o!z=F40!z=<40!z=<40!z=<40!z=<40!z=<40!z=<40!z=<40!z=<40!z=940!z=@!sk21!v;=1!v;=1!v;=1!v;=1!v;=1!v;=1!v;=1!v;=1!v;:1!v;=!}PJ4!}P%42!}P841!}P`43!}P'41!}PE41!}PC!sl$!}P;!sC+!}P86!}P_43!yn=4!yn=4!yn=4!yn=4!yn=4!yn=4!yn=4!yn=4!yn:4!yn>!si25!uv=5!uv=5!uv=5!uv=5!uv=5!uv=5!uv=5!uv:5!uv;!|dJ8!|d&6!|d95!|da7!|d+5!|dF5!|dD5!|d?5!|d?:!|d`7!yQ=8!yQ=8!yQ=8!yQ=8!yQ=8!yQ=8!yQ=8!yQ:8!yQ<!sg29!uY=9!uY=9!uY=9!uY=9!uY=9!uY=9!uY:9!uY9!|&J<!|&&:!|&99!|&a;!|&+9!|&F9!|&D9!|&?9!|&?>!|&`;!y4=<!y4=<!y4=<!y4=<!y4=<!y4=<!y4:<!y4:!se2=!u<==!u<==!u<==!u<==!u<==!u<:=!u<7!{HJ@!{H&>!{H9=!{Ha?!{H+=!{HF=!{HD=!{H?=!{H?B!{H`?!xo=@!xo=@!xo=@!xo=@!xo=@!xo:@!xo8!sc2A!tw=A!tw=A!tw=A!tw=A!tw:A!tw5!zfJD!zf&B!zf9A!zfaC!zf+A!zfFA!zfDA!zf?A!zf?F!zf`C!xR=D!xR=D!xR=D!xR=D!xR:D!xR6!sa2E!tZ=E!tZ=E!tZ=E!tZ:E!tZ3!z+JH!z+&F!z+9E!z+aG!z++E!z+FE!z+DE!z+?E!z+?J!z+`G!x5=H!x5=H!x5=H!x5:H!x54!s_2I!t==I!t==I!t=:I!t=1!yJJL!yJ&J!yJ9I!yJaK!yJ+I!yJFI!yJDI!yJ?I!yJ?N!yJ`K!wp=L!wp=L!wp:L!wp2!s]2M!sx=M!sx:M!sx/!xhJP!xh&N!xh9M!xhaO!xh+M!xhFM!xhDM!xh?M!xh?R!xh`O!wS=P!wS:P!wS0!s[2Q!s[:Q!s[,!x-JT!x-&R!x-9Q!x-aS!x-+Q!x-FQ!x-DQ!x-?Q!x-?V!x-`S!w6:T!w6,g02IE!uz&!%t8$!tt$!%jm${O1S6s!&r},2S6t!sC$!&To+LQ1|O1S6!,+H$4wQ4{g02JTp+04!+Th'!tC$p+03oO5g02KbS6v!%3c$4UQ6NQ5^Q!&NG-1f!sW$O1O2O5!&Uf%!s:%UO1Q1rQ!sd+W!sd5f0O2O5!v0$5f0!%p:+p+044O6!sb,V!tH9!ua,w!t{$L!xS$W!uA/Vp+041O5!tV/!$9v511Q!$;/0xO2S6yQ5Z!yP&V!$c?%N3p+04X!t1/Wp+042!t1/X!&U9<6K!t4,O1S6zO2S6{!t6$!z>$W!t6&OAp+04Y!t6/Xp+043!t6/Y!t676W!t&'!x[$}O2S6~!t/$^!sl$!t/&P!|C$Z!t//Yp!w>$!t/-Z!vJ76P!u5+70O2S71!t+$!sd$Y!t+&Qbp+04[!t+/Zp+045!t+/[!t+8W!t+,2O2S73!t+$c!si$!t+&S2p+04\!t+/[p+046!t+/\!v;8H!t+,4O2S75!t+$!~<$!'6Z%2TEp+04]!t+/\p+047!t+/]!t+14t!sz%6O2S77!sz$l!s_$O1O5!$WN%1!&-n@!%|_E!&->06MO2S78O3S79!%|Z&fO2S7:O3S7;g02UZS7<!s]4zO2O3!$W6A!}J$9!~'$!&jw&1ef0!tB&=!t7$!s8&z!#5L%129f0p,1SO1!$Wo$!s+$<!sg,6N!tn&>Q6{O3g02VAS7?!tb${!#31/`f0!{x,_O1!#3&'6Q7>f0!~x/_Q7>!sR,^!w5o!vt,[O2S7@O3S7AQ!vo6x!voY7=!t$&B!vh&x!vhAS7C!vk1!sc$DQ6yO3Q!vf&y!vf0b!vf&dp+04a!vf-9Q7D!vf1aQ7D!sR,`!sR$!#n}$p!ss'!{w$!so$4Q1!%^9+4cQ6UQ2BQ32Q1u!%V~%1w!sY$!%V~+!sT-!}M11Q!$Im&O2S7E!so2g02V_S7F!st=6m!sY&2!&g0'2!tJNk!tJ,G!so2g02X?S7H!stK!&%h3!#6#+O1S7I!t8,J!u\'LQ5EO1S7K!t@+Y_S7L!u6M!s|/M!s|&!st-[=S7N!u6N!s%$!&h7/2S7O!%\Z%2f!s~+\[S7P!s~S!vB+3c!t/-!t5+QQ2B!z@$!xi,^7S7R!t5/!wBM11!#8:,!t71!s[%!&q,/!tA,_OS7T!tA-!#CI-!#KyK!$Kg%4!$Kg84!$Kg`4!$Kg'4!$KgE4!$KgC4!$Kg>4!$Kg>4!+Y>U!x/'e!#3;;!%zB54fQ!~x4Q!~s%e!sT8!~s;!sT9!~X4Q!~S%!sT:J!|v2Q!}g%!sT:!}L3Q!}G%!sT:!|z3Q!|u%!sT:!|A3Q7R!sT/!sQ/!{[=Q!{V%e!{V8!t?/g!wK<f!tm6g!wK<!sT9!wK;!sT:!wK:!sT:!wK:!sT:!wK:!sT:!wK:f!wK3g!wKFf!wK5!#3yI!$Ld%4!$Ld84!$Ld`4!$Ld'4!$LdE4!$LdC4!$Ld>4!$Ld>4n!#3y\i!z~<h!xH6j!z~<i!sT8!z~;!sT:!z~:!sT:!z~:!sT:!z~:!sT:!z~:i!z~3j!z~Fi!z~6!t=/k!vs<j!tk6k!vs<!sT:!vs:!sT:!vs:!sT:!vs:!sT:!vs:j!vs3k!vsFj!vs3!~qI5!$MA%4!$MA84!$MA`4!$MA'4!$MAE4!$MAC4!$MA>4!$MA>52!~q]m!zN<l!xF6n!zN<m!sT9!zN:!sT:!zN:!sT:!zN:!sT:!zN:m!zN3n!zNFm!zN47?Q2_g02`hS7Ug02aFS7V!x%&nO1!#XZ%nO1O2Q7VQ1UQ26!#Zq%!sE$!sO'!{E'_!{HJ!$K9%5!$K94_Q1=f2Q1!,^X11!#JE3!$t+$NO1S7W!#JM51S7!$s\%7Y!st:!s/1!sl9!si&Zn010!s#$20!%G]%!}5Z5!$L~'51!}5E5!$L~C!sl$!}5;!sC+!}58!$L~Qi2A1b!s3$A!#aj%!xq$r!xt&o!s3&!u,$0!s3&^!u:+r!yM%52!s3&l!v&$!s3%!#XQ$1ef4Q6_!wX$!,im$7[O2S7!#hh$IQ1rf0Q26f5!v/$S7]O3!#Xc$!#`4k!#[^&7[O2O3S7^Q7<g02acS7_!sG&5vO3S7`!#[zSf0!s|$Q26f0!x?%!#[v'f6!#_^163Q7\!&au%5_O2S7aO2S7bg02bFS7cQ7\Q7a!ulI!&aOP!%?v?vQ4LQ4N!&`M&7d!vrBN!sV$!%EW$WO2S7!&`N&S7fO7S7g!&a3+!t]V4KQ4LQ7^!wP+!sS?7^Q5f!&kM,@O3S7h!&b,&!&b/C!u9$!#qg$Uf0O2S7iQ1Tf0!uN&jO2S7k!sH'X!&al$!zz%lO2Q1_Q7lQ7a!|b%!|z+!xh$!{x%2!xm/O3O6!yM&7bQ26f4!yF&!#a`&3Q7]!su$Q!{~16!{~&m!{~+7c!sQ%!yA_!wmi!|?'S7n!wpB`Q5fQ!wbNS7o!s^$!wF-26f!#63$S7pO2S7q!wI$p!wI6S7rf0f7!#49$!wL2g02biS7sQ7]O1S7tg02d9!s3$!wf,tQ7]!w_+7m!wW+Q63f0!wj%63Q1ef7!~\%!tP$!wd+!s\6Q26f7!u2$!sR$f0!x:0m!x:,7oQ!u2$8p+054!u23!tD&6!tD,S7uf1O6Q7sQ7mO1S7vf0!u>+63Q7v!t}%7u!up$eDf8f5O!%<{&63g02f\S7wg02gmS7xQ26!sH%S7yO1O1!uc'g02i>S7zQ1aQ7y!ui+g02jFf9f6!sy1k^S7{Q7wQ!sw%!sF$S7|!sw$5_!sd&!sQ%l>S7}!tx$|Q1b!sA'!t++l[Q1eQ26f:f7O2!%-7,7~Q4y!vS&!%IQ`K!#3J00Q19O1O3S80!%IYB!%@r$4yO2S81!%Id&!s+$?!#=O%!zv$63Q!t|$O2S82!#3?$82!s6$O2g02mB!uV$!{@%83O1!#3x,v!#d2$n`S84Q83O3S85!sh&!%1_'!'wp$86!su%30>!y<%Q26f<f9!vS/!tR&7!t1631ZS88Q87O3S89!t1&9Q1LQ20O1S8:!t+&36S8;!#Eq$5=!#il+!#CH4!s+%!&mX+S8!-#_,S8=!s,%>Q1rQ2_!tQ%4>f0Q1XO2!#hv9!t%/!sAM1!sYR1!s>:!sq-3xO1S8!%@]S!s$[S8@!v01!uF;1!s5:!s>J!us>!s>8!#lH-|!u=E!s$kS8A!#I+,10!'-p$0S8!#\7$Xg034[S8CQ1!%S;&8>!%S5-1eQ8>Q1ZQ5_Q3C!%gp$8DO2S8EO2S8FO2O2S8Gp!%b/$!%`L&lp+05!-2z%IQ1rf:!s:-3S8HeQ8H!sS'dp+05?!sS->!s:-3S8IeQ8I!sS'cp+05@!sS-=!s:-3S8JeQ8J!sS'^p+0!|c$!sS'?!s:-3S8KeQ8K!sS'Yp+05B!sS-C!s:-3S8LeQ8L!sS'Rp+05C!sS1!s:+3S8MeQ8Mg035mS8N!vw-qQ1<f7O2S8OO2S8PQ1_Q8OQ8FO2S8Q!#\]$!s<+!wB/1[!w0%R!s,%Sg036TS8TQ8PQ8Q!sZ:rf0!x]$4Q1[O1S8UO2S8VO2S8WO2g037=S8X!sh$PQ4Up-0Q8P!uH$!s1%Q8PO3eO3Q5a!uk$rQ1!s{1_!s=%g037cS8YQ1_!%hS%8ZO1i2B1y!sP$B!sV%S8[!ub$O!vc&!uy%\Q8FQ8Wg038AS8]!t7'!s%/e!tC0!s19e!sS&!t%$g038gS8^!tm+9JS8_Q1e!tm%O4O2i2C1m!sc$Ci2D1n!s1$DS8`Q8>Q8>!tq'>O2Q8EQ8VQ!ti9Z!tiFZ!ti/Q!td'Q8_Q1Z!t_,!tZ%!tU%Q5_!%_p$Q8DQ8Ug039nS8!%`R&!s%%3CQ3C!tA:5b!t;&3Cf0O1!t'&4S8b!~S$[Q5dO<S8cOBOBO<O6f6O4S8dQ!ym$:SS8e!'mN15!$OO$2S8fO!'6<$XQ3CQ8!+0<$8eQ3IO1S8g!sA'JO2S8hg03;8S8i!#<N%HfE!#?{/8jQ4yO!',9$XQ8j!s1+!#<g$k!#>O+!sf%JfG!#=63!#FH,000Q8!,L;$5_O2S8lQ!'h>%X!s7&m!sx'4!s]1S8ng03;iS8oQ1[Q3^O2S8p!#@?%1[O2S8q!uP'!%e:&XQ3_!sl3r!#>d&!sY$sQ4<g03<QS8t!s}%f1O3pB0000i2E2Ha!w\$ES8uQ!sS$!t1'!s~/!sF$vQ!tg%!u<%wQ8qQ8m!tT&7a!tT3x!st&!tD%5_!tD,!t>'y!t>07aO2S8z!tA1{!tA&1!sC$|Q!uw+1a!uw+1b!tI3}!tI01a!tI5~!tI01bO2S90!tI091Q!yH$fO!#PL$9!#Fc%!sX%92O2Q8z!y1/fQ!#Ju,!x}3!#G}+QfNO2O1O1S93!sx03!sx2!sX+SfPO2S94O!#IP&!t+6}!#Ku%RfOO2S95!#Hd+S96!t506!t53!sa'TfQO2S97!v+&8!#IJ,!t>494!t/%!sz&4O2Q90!sz,26fUfRO2!sq&9O2S9:!sj/g03=5S9;Q!t5'!so&8!tk/!th+VfS!sr+<!t`8!y:$2fO2S9=!y:,2fO2Q81!y209>!y202f!y249?!sH'k!y#1@!zJ'pO2S9A!zJ-p!zJ,q!zJ29B!zJ1p!t>5C!zJ1q!},29D!tF'jO2S9E!tF-j!tF,k!tF3F!tF1j!tF5G!tF1k!tF3H!yp$!#Ox,[fXO2S9IO!#Ox&S9J!x,0J!yr3!sc-]fZO2S9KO!#P]/!yq5!%j109LQ3pQ8s!sz'6!u]3M!ts$zQ1aQ9KO2S9N!t`0N!t`3!sP$26f_f\O2S9O!}g=s!u+$!#OG$9PO1S9Q!t%0Q!t%3!sW$_!sW&R!}b<!%ko09SQ3m!uW-7!uW3T!sZ$!%oT/9UQ3wQ!#9=+5!sZ3VQ!#bg~!#bg/!#b1$8>O2S9W!#br09X!#brC5f!#fl%9WQ!'EV$5gQ4aO3O3S9Y!#\e'!#^3B!t8J!#d+$!#R\1!s2$!#RE$S9Z!#Kw,9!we$\!#bvU8>f0!}P$f0Q!#GO$!s?,1!s?%1Q9[!#^>2f0!#Hf%TO2fLO!#\4%i2F9__sat5905!s9$Fi2G!s9+!tW%GS9]i2H!s<+!tg%Hi2I!s9+8!s9$Ii2J!s9+9!s9$Ji2K!s9'1!#X]$Ki2L!s9+!#j,$Li2M!s9+!ti%Mi2N!s9+!'N'$Ni2O!s9+!%|/$Oi2P!s9+!u7%Pi2Q!s9+!u7%Qi2R!s9+!u4%Ri2S!s9+!u4%Si2T!s9+!u4%Ti2U!s9'2!u4%Ui2V!s9+!u4%Vi2W!s9+!u4%Wi2X!s9+!u4%Xi2Y!s9+!u4%Yi2Z!s9+!u4%Zi2[!s9+!u4%[i2\!s9+!u4%\i2]!s9+!u4%]i2^!s9+!u4%^i2_5cstr!u0%_i2`4cstr!s4$`i2a3Hx!sA%ai2b6heq_ml!s6$bi2c7heq_!sT'ci2d!sG%s!s6$di2e!s6$lk!s6$ei2f!s6$sn!s6$fi2g!sg$mlz!s7$gO!#Hm$!&#h'!#`4H!#hU[4K!#mDG!#`x%a!~k,!#`g;!#^\'XO2Q8qO2!#`l0!#bVi4LQ9W!#bCC!tW$8>!tR3S9^!tUg9Y!v3$e!#crE8RQ4l!tU5_O;!$Q+'5=!#T]0XO2O2S9`Q5^Q8BQ!+n_%!#ax'>Q8>Q!#ZV%!$$q%!#ZV$!#Yu$R!#Yu1!#YH-;!s:-3S9aeQ9a!#Yu/@!#Xs0!s:+3S9beQ9b!#Yu/A!#ZJ0!s:+3S9ceQ9c!#Yu/!#YH-@!s:-3S9deQ9d!#Yu/!#YH-D!s:-3S9eeQ9e!#Yu/D!sS1!s:+3S9feQ9fQ8dQ8SQ!#R'4!%rF$2S9g!#R'-9!'7{$8gQ8hQ!#Qk'IfF!#Qk/9h!#Qk-9hO2Q!#Q`4KfH!#Q`ClQ8nQ8pQ8rQ8uQ8vQ8wQ8xQ8yQ8{Q8|Q8}Q8~Q!#L|'P!#L|%i!#AB/i!#L|4R!#L|D95!#<W$j!sr0j!#Lv797!#LmC!#K[&!#Ld$k!s{0k!#Ld499!#LP?7!#LP/7!#LP-9<!sV29;!st+9:!#L/5WfTO2!tk,!sd3=Q9>Q9?Q9@Q9AQ9BQ9CQ9DQ9EQ9FQ9GQ!#HX4\fYO2S9l!#HX,m!uf0m!#HX=^f!x0$n!#HX?9LQ!#H&/nO2S9o!t20o!#H&:`f]O2S9p!#H&A^!#GQ%qO1S9r!t%0r!#H&7`!$0K%!t~8]pB212!'_h$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!#6c$Y!s+$Z!s+$[!s+$\!s+$!tR%^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!'rX$!#<m~!#<m7!#G4'!#3W%s!#I-'t!#9sAs!#=$T!t5,uQ!&Ca$13!#Lq%!#==39^Q!#:=0>!#:=0!sr'O2S9v!#:B&!s;&1O5!#7B%9`!#7;&Q1eQ!#<{%S9wQ9`!#~c'9`Q!$e~,5Af0!su$@!$ew'2Q9w!$ew/5@Q9w!sK'!t8'v!t82!#K%/2Q!#Jt-O2S9xQ9v!tQ,v!tQ0C!tQ&A!tQ+3Q9x!tQ1BQ9x!sK'g03=fS9y!sb$p,1SQ3fQ8>Q9[p+03Up+04I!ya&!'p3'h!$gh%33O!'p1/!sN'fQ!'sF,!sN7!#@Ri\!'lv/!#B%>9[!#@R7zO;!'gJ+!xM%{!s7&9[p!'gw$9|Q4nQ4q!sm&!sL%}O2S9~O2O2Q!vY%D!'se/!v^+Vp+04F!v^3!'sk+p+02d!vc858Q!'mQ<!s]%4!vr3!uF/t!tx%:0!uF+!'ht-:1Q4nQ5>Q9}O!$OD'5IQ5K!s>$DQ5HO2S:2p+02W!s?&!$3<\g03?7S:3!#3pU_!#3p+5CO2S:4!#3k&:5Q!sxX!sr%GO2S:6!#Vm0:!#JgB^!#K</S:8O7O7S:9!#V\'!t_::5Q:!#UVI!'qY%g!ud$!'mw'f0O2S::!'nf&:!xT'4j!sN%!sK%!xG$<O2S:=!#:x'!$t1'f!$5$1i2h2_H!tG$hi2i2RS!s2$i!#q~$n211100001012!s/$00Q:!y<%PQ5Q!y<$NQ5OO2S:>!y<&!s?$!y<$!'vZ,!s%$2aQ4=g03?[S:?g03@GS:@!#u#$A0S:A!s1&YS:B!sX$UO2S:Cg03BBS:D!ww$[O2S:EO3Q!s_$Q!sZ$Q!sU%2BO2S:FQ!sP&YO2S:GO3S:H!sM'!sB'3!v\$IO3S:JO3S:KO3g03BkS:LO2S:M!tw%Q:M!{J'O3O3!{N,!'|t$!s+5!#4c$f3!'}8%4O2S:NO4f4!sA'O4f2!s2-!#5>'O4!#_8B!{IX!$F=$M!s+$sO2S:OQ4^O3S:PQ4LQ!|Q-Q!soA!|/%:O!sV+RO7S:!+4L,!u&m!ti%!#Ru+!sjW!#8^$!t}+!}D<8!smG!tY+!s$%S:T!umw!+$Y$!wX-U!u+<!#4KA55!#4K/!#c{0!#f+O!tO;Q!s@<RQ!#5a&V!++|:6O6S:W!tbF!{?K18O2S:XQ5vO3Q4L!#f{&vQ53O3S:!#fy&S:Z!tAaK!wg$X!su+[!#8;CUQ:!v&$\O8!s$,!#8H@!s+$=i2j4__x!$Ci$ji2k4__x4!s4$k!s+$:!#6V2!+$`&f3Q3fO2!#8[-3!#8x$]!sJ,4!+7n$:^!$+;$!#>U&!#4]$_Q!#@]$S:`!sX,2Q1Zf3!#6^%aO2S:b!#:612!t>%:a!#[:%!#?/$!sg+6!te-!sZ+6O2S:c!#:j%f7!#Nr%e!$Kw%!/H@$f5!t[%d!sB$Xf7O2S:e!t#/1Zf7!+0v%!t-%:c!#O70!s+>!+0r0j!s+$k!s+$:f0Q5Kp,1SfJ!+1%66f8f3p+02!#[D$!#Zt$;!#<F-!#<@&l2RP!s2$l!#<@>>!#;v/!#q#k:9Q4R!|{-!#BY\!#c/,!#HYE!#B%+f!+?vJ!+D]+:;f1!+3k+j!zd%!za%!#Nj$:g!x04!wv,p+02[!#Gp14nQ9{Q9|O2S:h!#@$5!w64!#=wI3O2S:iO4f3!#=we\!#9NC!#<_DT!#89Z!#7V;5O6S:j!yYb!#:|$!#=k,!y+$!#5gL!#5_$!#5Q5!#3R%9!~X&:O2Q:]Q:`!#4'/5!#4'65!+7T'f6!+7y,f4Q1Zf5!#5A%kO2!z<%:_!#3Z?!#3N6!zP,!#3F63f4f6p+02\O8!zi3:0Q:1O2S:lQ5?Q:2f3!+7s$:2!+98$:>!s8+>!s8&h!s8+h!s8&l!s8+lO1g03CW!$h\B!&vY>!$mO&5[!#QL&WQ5X!s=-O2!#Z'-5TO2S:m!&vc8!$nC'!sS&!#iw%!#Zv':nQ5[Q5T!s?&!sr%o!&w$b!#\Y%J!sy,pO!#V,A:mf!&w$1!us05[Q2}Q5^O1S:q!uv%5TQ6<O2S:r!&yV9!uN$:oQ:qQ6<!uW&6<O2!uTc:p!uT,!sv$!uQCr!uQ3O@g03Df!&yF%!wj&g03Em!'1L?:sQ5nO4!&y}&[Q!s7&O2Q5?!|d&3g!+E713t!#YI$O2S:tf0!zf&t!t>$G@Q2_g03G\S:u!#n>+OfL!#n>3Q25O2S:vQ4V!~p'SQ1IQ2_Q:u!#<[$Q4VO3Q1_f2!#Rs$w!#g`&Z!sO,!sA$!sO$!sC%S:xQ:w!sF,3!+Y''!sF%g03H9S:y!t0%f0n20!$P]&12!s-%!$5/$!$F9&!tj%:!/5%$C!s+$Df0!uR,PfM!uR7p+05A!#:g%>O4!t_&4VQ:vO3g03HYS:zfOfKO2g03I;S:{Q1T!s7%Q1_fKfOO2Q7V!s8%O3Q7VfPfLO2S:|!uQ$!sU$Q!tK$1_fMfQ!%#oKX!$wM%!/4X$S:}!$wP2Q7Uf3!$xh'fRfUO2S:~O2S;0O2Q7YQ!$v9nW!$v9'!/5:?fT!$v1A!/588fUO!$v%;!/56?S;!$K-&2O!%$;+1Q1TfRfNO2Q:z!v>&PfSO2S;2O2!w\%Q1UQ;!$`y%;2!$fv%V!s<'O!vx-QfTO!$|P%!s`+:~!s`%:~!s`%!xBI\!xB&!/2`$S;3!$|l33!w~s[!w~+!/2~?fX!w~B!/2|8fY!w~=!/2z?S;4!w~:!w;&SfVO2S;5!}/%_S;6g03J@S;7g03KHS;8!#j~%Xg03LNS;9!vw$g03MRS;:Q!#^G$1rp,1S!s0%Q6:!s9'!+Mh%!s4$fX!s-&W!s-&V!sU&!#h2+!$W-$!#?G+!sM$U!s>'vQ1rQ84Q26fW!#_4$;;O3S;<!sG18!#4;+XfU!$fq4;=O3S;>!tz'!t,&fT!sl'!wL$W!t]+6N!s/'m!sP&SQ2h!#G-$3!s$Cg03MoS;?!s0$O6S;@!'I~$!t-%G!s0'1w!s:+2!s0&O4g03PBS;AO4S;BO3S;Cg03QFS;Dg03RNS;EQ!'IA4!s%~}Q:qO1S;FO1S;GO1S;HO1S;IO1S;JO1S;KO1S;LO1S;MO1S;NO1S;OO1S;PO1S;QO1S;RO1S;SO1S;TO1S;UO1S;VO1S;WO1S;XO1S;YO1S;ZO1S;[O1S;\O1S;]O1S;^O1S;_O1S;`O1S;aO1S;bO1S;cO1S;dO1S;eO1S;fO1S;gO1S;hO1S;iO1S;jO1S;kQ2[Q5ZQ;EQ!sd%lO4S;!xD$;7Q;DQ;kQ1XQ5^g03SVS;n!sP$bO1!s-$cO1O2S;oO4S;p!sZ-EQ!tr%qQ70!t+'!tt$rO4S;s!sP-qQ6}!sH'!t}$tO4S;u!sH%g03T^S;vQ2kg03UfS;wQ;nQ;oQ;lO2S;xQ!tI%y!sw'!sP&VXS;zg03WJS;{g03XRS;|g03YZS;}Q1XO1Q;oO2S;~Q;|Q;xQ;}!#xd+S<0O2O2S<1Q!sS&O4S<2!t1/Q;z!tS$!sE,3!u#+ZbS<4g03[jS<5!v\&6IO3S<6Q<5Q;xQ1XQ1UO3S<7O2S<8!t#1!uW%xQ<0O2S<9!uW%<:!tL4{Q!u3%<9Q!t~';!t_/<!sX&!th'!t-3;}!$dN$<=O2S<>!t6&?!t6=>!t6+@!t6/A!t6=!vr%!$m%<!s50!s2-!'/82S<B!s71!s?,CO1S<Dg03]0S<EQ5_Q!z_&`O1S<FQ;}Q7[!zb$<GO2S<HO4S<I!u%'4Q<5Q<HQ8!/uL$1Q!$s{%<JO3S<KQ!wg%L!sU-KQ<6O2S<M!{$,!sf%2!#La%;EQ!}#$<NO4S<O!v23<EQ4k!vs$EQ!}E$<PQ;}!#73'1S<QO2S<RO2S<SQ;ng03^8S<TQ<N!$O%$<U!vv'!vR+yO1S<V!v0'W!ud%XO4S<Y!u_0;nQ<PQ<UO2S<ZQ<W!$#a+!sd,[O3S<\!uo&]!se-\!uo&^!uo-!sk$32g03_@S<_Q32!t2$N!tp&<VO1S<`!$&\%<aO4S<b!v/,4Vg03`H!sS&6?O1S<cO1S<dQ<EQ2f!ut%a:S<eQ;rQ;tO2S<fQ<Q!su%gO4S<h!z2U1Q!yd=iO1S<jQ!t&%k!y<1gQ5C!t&&!+hn%<lO3S<mQ<\O2S<n!sU-m!v_&o!s:1!v_$!#5|,!sz%!yP/fO1S<qO4S<r!uP:2Q!0%$%<sO1S<tQ!sU%u!z#?2}Q;jO1S<vO1S<w!va$S<xO2S<yQ<TQ<q!yr&zO4S<{!to,;kQ2f!#7C&!v;$|O4S<}!ym4wQ<zO2S<~Q!$g0$3S=0!v6%=1!sS,=0!v6%=2!s:16O2S=3!v6-!sm$32Q<_Q5YQ<qO2S=4O4S=5!tH1qQ74!{r0!+x7$!v>$=6O3S=7!tT&8!t@-7!tT&9!s:1!tT$:!us-!t+$5ZQ<FO4S=;!s@12!v5'hO1S=<O4S==!sH16!sH&2}Q!w?$=>O1S=?O4S=@!wt3=?!t4&A!x68g03bBS=BQ1aQ<eQ=<Q<!$yz$=CO2S=D!y3$UO1S=EO4S=FQ2hQ;7O1O3S=GO3S=HO3S=IO3S=JO3S=KO3S=LO3S=MO3S=NO3S=OO3S=PO3S=QO3S=RO3S=SO3S=TO3S=UO3S=VO3S=WO3S=XO3S=YO3S=ZO3S=!x_$\O3S=]O3S=^O3S=_O3S=`O3S=aO3S=bO3S=cO3S=dO3S=eO3S=fO3S=gO3S=hO3S=iO3S=jO3S=kO3S=lO3S=mO3S=nO3S=oO3S=pg03cJS=q!#HL&!%tp$fVfVff!$5;$f!#V$$IQ1rfW!%5\,!$-QG!#jC?NQ7<!#in+!%9RA=r!tU,0!tU%1!s>$sf0fX!%C=3fV!,&P&!%#[&5ZO1S=t!xU%uO2Q7cfVQ=u!#iR2!$$U%?!$%c0CQ:!xg$v!s='I!$%M%2~O2S=wO3S=xO3Q:LO2!$%7+!#j<2!#j&%!s632Q4}O!}F$y!#nsY!+~kC!#xF$mO2S=zQ5fQ!%6$'O7S={!#yPfN!#yE4=z!%}i'S=|!t3DP!%@mCP!yhD!%8f2:O1!tR-}O7S=~!#jcQ:!,$<2_f1!$NK%S>!$Jt$e!%@t&>!,_F$Uf!sC$!s'$3!#w,%!s3$!'Q0$!s6$3O2S>5Q1_f3Q!0A~$!#jFE:f0Q4x!#Qs+fXfup+05Pp+05QO6!{l/O3O6O8Q2JQ4>!/ma$>6Q>6!#UI&?Q>6O1S>7g03dTS>!#T/&YQ1QQ7DO1S>9Q5ZO4g03eTS>:Q>6f0O2S>;O!&;e$rg03f6S><f0O1fWO3O2i2m2bs!vU$mO2eQ2JQ!tC/>7Q!t611eg03g3S>=Q!#UH$[Q!#UCOY!s-&!#UK1!#UCB!#Uj&!#UC-!#Y$%3S>>!sD1!#U@,YfV!#U@4>?O3S>@!tw'!#U@&!#VO'gp+05X!#U@=T!#U@LQ;?O3Q!#U6'!-Jo'!s0$!#U6$X!#U6'XO1O4Q;AO4S>AQ;kO2S>BQ2[O2O1!xH$Q!x9,Q!x4%Q>=Q>AQ;lO2O3!#Zh%!x7$!#Z>+Q;BQ;mO4eQ;6Q;7Q;CQ;pQ=o!%M&&N!wF$!xf=ZQ!-\q%5^!tP86wO3S>C!tK,!#9f%!#:B,!&?n$6wQ6wfq!tF'wQ!#8n&Q6w!#:F6!#:I5!,6v-!#59H3O3S>DQ7<Q>D!#:WG!#3O$!tN&!$K-&f0f1O2S>EQ>E!#:h&!~D%!&B`-!#lq,!#:|1!ud$!#:}1^!#J6%>FO2Q7cQ6wQ>F!#}O6!#:~:!$=X$ZO2S>GO3S>H!#;1,!s/%!#;7$!#H,$O2S>I!sd,=!w|$JO!v>$K!#;O'!$?b%h7S>L!sl'G!$>X+=!'tI$!t[+>J!s/'HQ:K!sB%L!#f'$!$>RG:i!$#=-S>M!$#@-S>N!$#C-S>O!#<[C!$4LA5f!$'=,>P!$#/ZjQ57O7S>Q!$$:C!$6NC!$5y,!$V[\!{@+S>!,H`@Q>D!$i@/!$$0i1_!0S7&>SQ1Sf4Q1TQ5<!,qF&>T!$#^+!$4c+3O2S>UO2S>V!#<O%5O2S>W!#<_'!sX$!s;%X!#l[$>XQ4l!#<g;!$$5@3sfX!$P'90p+038!#=+,8!#=+8!#;_<6O!#5s,!#5a-eQ!&?\$1XO2S>Yg03hcS>ZQ6NO1S>[O6!#<_EQ>B!$9#$!#7$;!#8R%o!#8RAp!#8R0sQ=n!#7K-71Q5ZfXfXfm!#Jg%XQ!#5Y&fY!#7G3=rQ=sf0fZ!#IA4XQ!#H~&X!#H~K!$L:$[O2S>\!#I1$>]!#3b&I!#4\%^!#H~3S>_!#I%<}!$3WD!#Hl`!%k3%2S>`Q!$T$'6uO2S>!$`=&S>b!$E2[!#GdE!#I3'4aQ>`!#G_+>c!tD-!#Gg$!#Ge\Tf1!uL&d!$@A%[!s;%1ZQ1[f!%uf&1SQ>4Q1_f2!#GE8!#G?46t!-/x,Zfvp+05TO5!}4S1QQ71!#AX;fY!{{1!}#G!|^%qO2S>eQ70!#B^Er!}2Bs!}21uQ=m!#AW/~Q5ZfUfUfn!}2&!$2O$!}2$V!}2<W!}25U!}2+U!}2+Q!$AeW=~!yX0!$Z,D1!0bA,bO2S>f!yE,_f1!y+&S>!$@$/f0fWp+05SO2!xfV6~!xf=V!xfUeQ6}!x[Ft!x[Bu!x[1yQ=l!#FT/!$B+<}f1Q:iO4S>h!#@zb4LQ>!%mQ'>i!#42+!#>^A4L!#Gd%>DQ>`O3S>j!#>l&!#>dM!u`,>4!#Sx&!#SX$k!w0$k!#>>$!,T{<jf0!#=G:5QO4S>m!{`01TQ>=!wC$oO2S>n!s4'xO2S>o!wj6y!wj0<2Q=k!&'X$Q4VQ2_!+1B&rQ6^!%dk$f0!$<|'1X!$+N0S>p!sJ%Q:uQ1eQ6wfWO2S>q!$=H,>r!se<O2!+'5$!%_K$A!tU&2k!tU3!sf'>p!sX2S>s!yv&!$;gAg03iDS>t!ygU9sQ7<!$Y$,6!$mW<!sV$!ub,O3g03ihS>u!xX%!$t,1!uW7!%hn$!uW$eS>v!vt,VO2S>w!vt/xQ3?Q!$8D$>xQ2kO!#Z\$!vH'!%Hl'!s<0wO2!sZ'r!sZ$!$:S'jES>yQ!t1/!}o4!#@L0!#b>/!#@^-FQ>IO3S>zQ>JO3S>{O3S>|!#@O5}!ws+!~RE!#KyE!#RtD>`!#a/'!$[@+>~!t$C!#3IJ9sQ4LQ!#3;,!#J}P!w0,>!#I~$ef3!#JU$>2O2S?!%+D%f4O2S?1!xE/!&eD$3!s@%2f5O2S?3!#`3G!#3r=20p!#`<,S?!$sM/O4O6!{#8!~k%>x!#38<?5!{I,!{F$XQ6wO2S?6!{7,?6Q4VO3S?7!%PE%!sH%8!{8&?8Q?7!s2&:y!sF'!znE!#UD,!zD+?9!zD,O!zDe!#RVP!#TcD!#R?'!yd`?0Q?1!vi&?!#f=HjQ!x`3S?:!xc2!x[%?6!x[>;Q!x^-S?<eQ?<e!sk,!#:J$<1O2!#:U&!$,4%2S?=!y9%!#:\0<2!#:\03Q=j!xg3!xA~!xAD!#9XV!#`3$!#9X,!xZg!t$$?!w@%Q!#9x&!xfV!wr-nQ!wZ:3O4eS?>!w]-8Q=i!#ct%>wQ1!$hQ+Q6NQ6IO2S??f0O2S?@!s>&>q!#nU$?AQ>YO!$B9&5!#f%/!sk%??Q>qO2!s1$A!sk%B!sU+!xy2!~e5>G!#`k+=wO3S?C!~s&S?D!sS4H!#a@,!s/%J!#b#+>IO3S?EO3O3S?FO3S?G!#3d1O3S?H!#a;7:N!#`~/?I!#F}&?J!$x:w_Q4LQ5!&s|+!#;sD53!#Sg%>`Q54O3S?KO3S?L!$f@/O7S?M!#=0e!#VU%7O2S?!#wD5!#U7-?O!t>aKQ4LQ?!#d:'?!~^,!$|3\!&xI'!{A%QO3S?R!#Jn+!vo+>`O3S?SQ?NO3S?T!wTN?T!&D3$?UQ4LQ79!#cM1!#cKQkQ!|0/!$ji%g!%[:$TQ5<f!$=D$?VQ>VQ>W!}t,1ef3!&}k$?W!uc$!}q$Xf6O2S?X!se%1eQ?!#tP$S?YQ?W!#x~I!$pn%!#?w:,1Sf;!#?x,7S?Z!#4V/>YQ>[O6!t_$w!#bU$?[Q>ZQ>wO1S?\O6!u=,!#9b%kO2S?]!w{&^!s?$o!s`&_!uB+>o!uB&`!uP$]!sG&aO2!#Mr4<8!#:<0:Q=h!#R^B!#FzE!#QyVjQ9sO3S?b!#Qye!#Qp%l!#J:+!#Qs<Q!#QU5!#QJ&<9!vS8:!vS1<Q=g!#QG;!#P~1!#Pw/?c!s3/d!#Q+T>sQ!#N2'!#N'/?e!s3/f!#F#,f!#N83?c!#N86?e!#N8'?d!#N8,Q>yQ!t+/!yD3!#M;q!#L[r!yu-!#@Ad!#L?/?3!w9/g!#F2Y!#Kl??f!#F7=h!#Kl,?6Q!#Fz3?;Q!sJ-S?ieQ?i!#FX4;O2!#Al:<!#FH3fQ!#A{/?Q=e!#3D~!#3D?4aO3S?j!#3Do[!#3?[>!#3?7?!v`1AQ=d!#3?N[O2S?k!y}/l!#3:d!s{$m!s{/n!#35,n!#354k!#357m!#35+l!#352m!#35~!#35~Q?j!#35~!wA$o!#30wn!#30=p!#30E!sJ,S?qeQ?q!#304@!#30<A!#303c!#300IQ=b!#ycBIQ>^O3S?r!#XP3s!$3'7!#H&VNQ7<Q!&c<$53!#F/%t!#H8'u!#I/C!#z2X53Q4LQ!&`w'O7S?v!#YZI!&ad,<C!${_'!#y'[I!#jL$7pO3S?wQ1Sf3Q1Tf2Q!1]o$S?x!s5%<CO!#xrD1TQ1UfYO2fY!%hy%Y!&YP,?yfTp+05U!#y+0Q!#l}'<HO2S?z!s4'D!#6@7I!yp1LQ=a!#Te9!tO$X!tO/{Q<JO2!#T/$|Q1TQ?A!}@${!%Ui$?}!#Tt,!#TE4!$7ED]O2S?~!%NI2!sE+\O2S@0O3S@1!sH'E!#hW3GO3S@2!sh4IO3S@3Q!#Tj$!$?U%!$7l+!ta,?~!s/%g03jeS@4!s1%kNS@5Q1r!%oL,@6Q@0!ty,EQ?CO3S@7!t$-!$7|;?I!$M<+?Q1rf5O2!$8&-O4S@8!#Ukv!#Tz$!%J4'!sSA!%Nc$!#V@'S@9O7S@:!#T:`!#36,!#UX%4O2S@;Q5v!'LP+!t0B!#UfD?!$:MZ!#3|@vQ4LQ@;!v\H@;!#4Q1!#Vse!&s?'<JO2O3S@<Q4LQ!#VTI!#VF$!so+9WO3S@=!#VT1!#VXVi2n4__x!%g<$nQ!~Q2!%;g%<!%<@%<O2S@>!#66%1!&iM$1!%<D%!$;7,!,P$%TQ1X!&fJ$!&o|&8!s=$f8!#6^%!%='-<JO2Q!#WX$6f7O2f8O2S@?!#U,'@?!#U,$@@!sV%8!-Po%!#>{7!#W\C!s+$nf0fY!#Wd7Q?yf?!#7V$!#We$!#7`$:!#7`/?[Q!#WL0?z!u<$S@AQ!#W6&!#W'%z!#6a$@B!#7{7L!#7{0MQ=`!#du2!#7W%?Q!#7L>!#7F2E!#dq3I!#d2$@CO3S@D!#6C9!s^+@4!s+$6Q>GO3Q?C!#5s@!#F>D!|I]53!%]@$@EQ!%KCR!#5X'O7S@F!#5Uk!#z9%!#5JI!#4^\!$/?'!#OsA`!#4^n!#4H$!wA+78O3S@G!tWH!s[%@GQ?QO3S@HQ4LQ!#4V3!#JfV:g!#3}'26!#|W%O!&o}'Uf4O2S@IQ1Tf4!#3d33!#3d&f4!#d;$@J!#3^+J!#b-$@K!sP%!#3^?!#3R1f0!1>]$Q?yf>!#Ce&6!#3'/!#cl&!tZ%@AQ?!&#t%?^Q!~m:M!~m1OQ=_g03ko!-hC'5XQ4;p+03kQ;;!#Cs+W!#Cs+!#3u%LQ;<!$;^^!&}lD!&}?H!'dU%5O2S@M!xz-!$<WD!&}G$!&}2'25!#W82!wI$!w>$2S@N!#H$0!$Mt&;;O!%<&$;!sg&!#ZD0!#5U1!#5L+IO3Q=w!$jX<!#N<D!#MY-!}#@=!'g^+9WQ?t!#3`'!|;I!u@&?!#QY&1ef1!%Xw%eQ8>Q26f!%>v$!%;,1!$Zx'fYQ?yfT!%Xw1!ss%@L!$d:$m?!-gE$;;O2O3!&9a&;<O2O;!$?ZC?}O!'>o'!$?W8>!$F;Y<H!{V&!t/C!sT%N!$@`@<O!}41YQ=^!#<{%26Q26Q4!#jt,S@OQ6!z8$P!w<$!#q%$ZQ>>!$^A&[O2S@QO2S@RQ<W!#N<$!#=S-p-0!#UX<JQ!$On6@S!#UUN!$O\Y!&QN,86O2S@!#E|&S@U!%mX\j!{lBEQ4!-qq,O7S@V!#UnI!#:I$!$P-$N!$pu0!231&O3S@WO3S@X!#HU&WO2S@Y!#zY$!#=l$!#LI%e!#qB$@Z!#?e,!#x}$TO2S@[O3S@\!}Y-!#V|Ni2o4__p!xt%o!xn0!$qy&0!w:&]O2!$\R'1ef2!%ko$@^!$\\&@_!z1+f2Q!y}%`!uM$Q26Q@O!#xL%!u&$aO!$Q]C!s+$of0!&m++!$nB-Y!$nB&@bO2S@!1DQ$@bfNp+03H!#;<1!{p+;<!tf&d!w5&eQ@PO2eQ63Q6`Q4lO2S@fg03nMS@gQ6U!#:M^!$V[=cO7S@h!#:lB!yzAK!#N@/!xt%i!{}+!{BCi!$bm3!#;DD!$Pu$4hO2S@!'>82!xE%!v^$mQ1_Q@l!$ah2!&'j'!wh%2S@n!wk/O2O6Q1TQ@eQ@fO2eQ!#\x+X!$7E'<S!#@17Y!#5{0]Q=]!#\u81eQ6UQ@RO2S@oQ<[!#\n%@pQ!#\n'@o!y1&qO!#\nP@0!#\,2:EO3S@r!#Kq0!s[21!s[1!&+X$[O2!#LS%F!#LS7S@!#eJ+!#Zzx!$1g$!#IdI!#rS%`!#5H%?NQ54!#NJ$!$1a0@t!#K_v!{o%!#\H,u!#L7A3Q5fQ!#98,vO7S@w!#NI`!#K,$;!$3A4?N!$3A+@x!t3a!u_$!#[x'S@y!#[Lf!u0%i!u$'3Q!#:4$zO3S@{!#:9&[O2S@|O3S@}Q!$3]1>`!uZ$Q@;O3S@~!#NTN~!#lQ$A0!sz,@{Q@YO3SA1!#Nb1!#\8T!s+$!#\094g!%~R'b!$3s%A!$dv/!'>o$Q:dQ!%}f,!#[V%4Q6TO2!%q@$@QO2SA3O2SA4!vE$Q!#[j&@@Q1eQA4Q<WO!#[`B!#[Z@!#[X7@!/9l$;fN!#[\+O9!#;</!#[W3!#6B%ZO2SA5!xC%A6!#[b1A5!#5U$A7!#6h7]!#6h0^Q=\!#[b2!#6K%?Q!#6@4!#E55>LQ=w!$M<,wQ:I!$zj5SA8!#E=g!~K$A9!#W5`!{j$!$;J'Q:j!$$oO:!#BI=1!#BI$A:O2SA;!z70@lQ@`O2SA<!y~%!#<d$MO2SA=O2f4O2!#B#C!w]%!#;M'1ZQ@b!{$$O2SA>!xf&?O2Q@c!yv'N!#r}1!#V>0A6!#V>-!yI:^!yI1bQ=[g03oXSA@!sN+6UQ1u!%^t,1eQ;<Q<!uf$A!#=O,dO2!#K~$b!#Bwx!#Jl0!#Btd!#6=%!u>$BO3SAC!#5vGAC!&w-,u!#yN+!'UnDA!%r/$SQ1sQ!#I#%!#C+-!tX%E!#V~$AE!t'%!yO0SAFf0Q@bfNO!$m,/SAGp+05KQAAQAGO!$+h0!wI3!%2KJA1!#Vf+!#9y+4!#LU+AB!#v^%!vT'!|rESAH!|c'!t2$!#7]'0!#Ez$AI!/@K$!#7`$J!yg&Q1eQ!s@$Q2BQAE!#W@'!|Y+SAK!v6$!%xj$!v8/!#VlE@qO1Q32!#U^7!%9XLQ3!$Fm$>!x5$O6!#WGZZ!uj&!tb=!sO&a!#WBAb!~81hQ=Z!}M`!|g@NQ5fQ!#`='SAL!#T9I!$'%-c!$'%,!#L]E_f0!#a\$AM!$|e$<c!#L>2!%@?+ZfW!%@?4AN!|C$O2SAO!#6F/!#LK+gO2SAP!s4'd!#6A7h!w/1kQ=Y!w/_!vZXi!vZP!vP+i!vP1Q!u~5!us,j!us8k!us1nQ=X!$3r2!#NK=@rQ@!#N==!sM+2!#sWe!#r-E!#9I8>i!wOA>`!#Ky0AQ!%-Y^!&;7/!y9E!$#HflO2O3SA!$W:3@\!$['+@WO3SASO3SATQ@YO!$[sNATQ@|!#Q#%!tI':4O3SAU!#Jfb!%;w0:gQ1SQ!%P[&!#C3$VO2SAW!#J\$!'ge$_f3Q25!&<g0<l!#9\$!#:'$5!#Jb'6!#B`'X!#JI%!#Cz%AX!#Co'4Q5C!#JcW:f0Q1_QAN!#4=%Y!#:`%QANf>fNfO!#4M$!&=;3!tP&P!u+$SAZQA!&L/%A6!s?&5CO2SA[!}h8n!}h1oQ=W!#Z,8>?!t/$f0O2SA\Q!#Yz'>?!t-&]!#J`5!wS,!~U61Q?G!~J=@7!~??!$d%D!$3vE!}+=W!}+P!sH:!$3tO!}pW!}Z%!$1|O!|r6!#T\Y!&UP3@>Q1SQ4[!|e'!&;\%A^!#TH1f5!|n%!#T'/f5!|EG!#T0B:f0QA!$0e9ANf?!|R&p!#T4+!$0e>AZ!#Sv-!|N:o!|N1pQ=V!#Sk2!|<&?Q!|1?!{g+@D!{x/?D!{e8!#S]D!#S3WEQ!$={/@9!#:Y^51!#:Y~!{g-!$,5I!$,#$!{g4!$I3V:=!{Q&3O2SA_QA^!$+_/!{D$!$+U%!$+J&!{D@!#U[1!{+$!#8I&@!#8G&!$+K>AZ!#U3/!zi9!%K`0<rQ=Ug040_!$+K7=Q1eQ;=!#8&%`Q;!&[^cS!#6PN!#qE<!#K?D!#vn%s!#T:/!xWH!xQ'4Z!#[#$!#4o$a!#bK-!s}$!#ud:!x$%QA!#=C'!${e0!$,++=!#U+$;=!sv&e!#JAH!{r@U!#TN+:4Q4N!+lfUf0!&f-%eQ5Cf0!#S^+f0QAN!+pK7A`Q1eg041m!$'h%=!$'h/>!$'hGA]!$&_B@!#SGZg!&Yf%!$'hHq!#SLAr!|Q1uQ=T!{}c!{P:R!{PM8:O2SA!/s|'AcO7SAd!#PEUs!#PEK!#5g0Sf1!$#b%!tX$eO2SAf!#Pb%s!#cr5!$WX&!#~d'8QANO3SAgO2SAhQAgfM!$2m2!#T2'q!#yW+t!#5=7!%J60<{Q=S!$0T+@OQ6mO2SAi!u0$TQ1ZQ>@!#\O%j!$01?!$/ciAc!#;]D!$-:J@XQ!$,V'!$,H5lO2SAk!#_z,!#;6QB!#ir8AeO2Q!$+o$@`!$+]/!t?$lO!$+]OAh!#;0$gfM!$+=:ZQ;>!wi&mQAi!$+2&q!$+2$AnQ@gQ6m!#Y\^!$'fpAkO3SAo!}G+p!#7`Ao!$'fU!$'[4!v&$qO2SArQ1_QAq!$'[5Q!$'N8AmQAn!$'N0z!|u,y!|u8{!|u1}Q=R!%cn/!,%1+!#m<$!s0'fh!}D&!sB-!#9x'!%xc&!%Z&:!&Sm-!y=063!sv-!%Z:%!s80!$2;y!#7JE!$8_-iO!&&V,As!%au1!$1LJ!%[C$kO2SAtO2Q!%[12!vC,p+05OO!%[9V7>!%Z><!wl+!#=&TBQ2f!%[AD<|!#<uA}!z:0=1Q=Q!yk'eQ6mQAmO2SAuQ1!$2m1mQAjO2SAv!$AT$AwQ@qO2Q@p!#8E6!#c95!#{G5!$2/$GQ:IO!%w>6!#bpM!y|:@u!#a;G!sd::WQ!#b_/!#M|:!&vq87O6SAx!#auG!#rv&ASO3!#`n1AoQ@zO3SAy!#H^R!#`j0B012oi2p4__p!~|%p!wp6A_Q1Sf5QAVO2Q4nf7Q!$+>-2!#s_%zQ1Zf4!#9K%{O2!#`M&!sJ&l!#`~$3!sG&|O2SA}!#:vCj!#:|-!s+$p!#@x%!z='1ZQAg!#a{'~!zE$Q!#}]&1_QAgQ8:O2Q@bQAgp,1SfMfN!#a%11eQAu!%8h$B0Q>ZQAuO1SB1!$+l5~O2SB2!{S%B3!#aO1B2!sk&4!#8-6=1!|r12Q=P!#aO5Awf0O2SB5Q!#aG'Av!s~&6!#X<,!s`%!}I/Aw!%H%$!%Gw?1rQ!$;EO!$9l[!$9?H!#H3+B7O7SB8!#COC!$8TC!$8#gAy!%0R$B9Q4LQ!$7?I!$71$!}K2!$6{l!$6b1:O!$6b>lO2QA3O2SB:!{z%!#aS,B:O!$6Ps!|k&;fMp!$6P:B0Q!|b$!#aJ0B3!#aJ-!|I:!%V60=3Q=O!#aJ2!|?&?Q!|4E6NO2Q?@!#K`=!$6-i!{:%;!zN`!z@%!$6-z:O2SB<O2SB=!y[0AqQ@`O!#5?$Q!$5yQA~O2QAh!#6n'!$5[1!xu'!#_V0B3!#_V-!xu:3!xu15Q=N!xP0!&=dF!$,_BY!$,_'Y!$,_'Y!$,_'YO1Q5YQAg!$,W0!y_&!$7:-mQ2!&n~,Q;>QAufZ!#G[x!#R`0!#`xd21!$64NB>!yk%Q1s!#R$$!%|&,2!%K53SB?f0!#W7$!$5y0B@p+05JQ;>QB@O!$5yiy!#`Q+Ao!$5y+5!$5nSBA!|K'!#Mn$!$5k&lO2SBBQA!${7%BB!$5\$!'?t$!$5[1BC!up$!$5[WAv!$5[g5YQ>@!$5S2!}H'!#a:L~O!#@y$!$5[B=4!#K>@=5!~018Q=M!#75y@uQ51O7SBD!#>]e!$'b'=6O2O3SBEQ4LQ!$N5'!#7KhQ4[f2O2SBF!#or+1!t@$SBGQ1eQA<!$%j%!#7CJ1eQA>!#Hg$7!+fj%@bQ86O2!$F0:!#F~1;qO2SBH!tS&I!#F~2HQ74O2SBJ!#7d7!%YU0=9Q=L!$%O7p,1S!t0&K!#G2$LQ!#G2$75O2!#FZ=!%f+,!$$\D!%d$D!$#T~!#=q$EQ!%2R[!z=%7!|n$SBM!#EI1!#EGR!ve1!%ao2f3!wU$Q!%aZ&?Y!s;%7!/bj%!#DrLQ!%a,1!#D91I!#D9/!y\99!y\1:Q=K!#D93!yF%?!yF:!#<h=!x4]!#C#+!x4ARQ4LQ!wv-!#]8D!wL+0!wL%7=O!$5;&7=!%fE&f0!wT/!,e4:!#BQ1I!#BQ/!w59!%`m0=;Q=J!#bs/5Q5ZfWfWfk!wL%fWQ!#;k&fX!&=W;Y!&=W4W!&=W'W!#b;a!%$w,!#a:H7k!#a$1Q!%#c0!#`pJ5!&='<X!&='V!x@$!#`hBF!#<PA;!x/1=Q=I!x/03Q5ZfTfTfl!x/&T!x/,U!x/<V!x/5T!x/+T!&Ll-!#a-8!%wK+G!${^-!sB2]Q!&nj5!&YO9:i!%w:/B!&Y:0B!&Y:`!%6}$!,78+3O3SBP!#Wa'Q!#b&Z!$snA?NQ4LQ!&Mk'O7SBR!#c=\!#IuB!&Mk-?NO3SBS!uX+TO7SBU!tJZ!vyF!$n?+BVQAxO7SBW!}|0!#:vW!#B6&B!#c`91!'C<&0!'at%BX!$}:&f3Q!-%1%1Sf6!%U^%ZQ1[!%FN$SBY!#LW$@If8O2SBZQ1S!&0u$f4!&p5>!#clNfY!,8<$B[!s3$!&lB$!&PJ-YfVf2!&PN$Rp!%Ek4!#4fJ3O1SB\!#4i:U!#4iW2!#4iD=<!#4iA=!#4i0@Q=H!#4i/7Q5ZfSfSfj!#4i%SQ!#4i'T!#4i;U!#4i4S!#4i'S!#u/~!#u/OoO1O3SB]!{~+^!#u2_qO2SB_!#u25fUp+05!$c61!yPK7!#;8<T!yMX6!yMF?!yMB@!yM1AQ=G!#VKK!#8jU!#68%!#4o+`!wm+B`!#4aH!#4='!#47$Q1T!&PD%Ba!#394f0fU!%@u$J!$1I;F!$#R'!vL$!vB5!%hc0!'2W+!$1N'fTfWO2SBb!#5~+63f0!$%8'!#e4,!sJ%7i!||0!w1[!#<:,BQ!v\PBX!#7v+!v\$!#Rr6f0fYfVp+05I!v[51UQBbO!$/2$Bb!ua$Q7c!s1%!#W<5!#@^7!%Sn-?r!$^R5!#@K1!#@6$!&s#3!&fM&4Q!+2C2SBc!s5/O4!z{aaQ4L!%`M%6eO2SBd!#L6&!#?Ny]!ul$dQBS!#zp%!%=x+!#?Ew!%/n0Q!#@X$e!t9C!#?d,!$4,\!#DP'!#POAP!&tKh!$U\&B!#\:4!#@|'[f!-HM$f5!#Pc%!,0@$!$MN$Bf!1g3'Q1SQ1T!'iV%BYO2Q!#@p$1TQ!,L\$!&tP$Bg!#\4$Bg!&tPXk!#A0-f0QB[Q3m!+t&,!#@x-p+01jp+03@!#@~>!+U6%BbO2SBhg0439QBb!}t9!}q3AQ1rQ>\!%8K%r!%H<4Bi!}t+!#JoD!#HyD!zEE!z::BVQ:WO7SBj!zda!$?{$_!'Lb0!s%D}O1O1SBkO1!s$;SBlO1SBmO2!{mU!$}M$LQ!si%nO2SBo!#]t`!{x;!%x-'!#I_$SBp!{\&2!#<s'QBf!sA%q!{c'Uf3!'~U$SB!#B?$TQBmQ26!&Yw%Bs!{w&sQBnO!#^ZN!{k0!#I\3!#IZ-!&}=0!$>o%1UQ63QBh!}>&!$>w,=E!#>K+!%y>7=FO4eg044E!#>M$O2O6!s$wg044fSBt!tJ/!'K{%mQ=pO3O4SBueQBug045m!s?$!#DR+>AO!'OP&=F!s/'!'Ld&!'M/'!'Mb'!'N5'!'NX'!'Nu'!'O:'!'O|'!'PR'!'Po'!'Q4+!'Qj'!'R=&!'S9'!'Sq'!'TI'!'Tf+!'U''!'Uc'!'Vp&!'Wp'!'X`'!'X}+!'Ym'!'[E&!'[u'!'\:+!'\r'!u&'!'_/+?!sA4!'`Z'!u{'!'ak'!sJ,!'b~'!'d:'!'Uj'!'eE'!'Vz'm!#DW&O3!s$wSBvf0O4Q!y;+YQ>AQBvO4SBweQBwg047;SBxQ1IQ!-W]&5\Q68O2SBy!/\n<5\Q69O2SBzQ6;O3SB{!sG6=O2SB|!/FG1SB}!sQ6>O2SB~Q6BO3SC0!sG6DO2SC1Q6GO3SC2!sG6YO2SC3Q6[O3SC4!sG6cO2SC5Q6dO3SC6!sG6gO2SC7Q6hO3SC8!sG52UO2SC9!'uE'SC:!sl6JO2SC;Q6OO3SC<!sG6RO2SC=Q6VO3SC>!sG6]O2SC?Q6aO3SC@!sG6jO2SCAQ6nO3SCB!sG6pO2SCCQ6rO3SCDQ4<O2SCEO2SCFO2SCGO2SCHO2SCIO2SC!u$$KO2SCLO2SCMO2SCNO2SCOO2SCPO2p+01eQBxQB{QCPp+01a!s4$}QCOp+01]QBxQC0QCNp+01Y!s4$2QCMp+01U!s4$4QCLp+01I!s4$6QCKp+01A!s4$8QCJf|!s1$:QCIp+05V!s4$<QCHp+01Q!s4$>QCGp+01M!s4$@QCFp+01E!s4$BQCEfx!s1$DQ4<fwQ1OO4!s$=!vQ,!{J$Q>!'Jd&\!'JdPZ!s-&!'Jl1!'JdB!'K3&@b!s/&Ag!t6'!'I{&!'K/'!$LW&!sG'!'I{3UQ!'I{Z!$0hC!'I{&CQQ;q!'~S2Bz!vX&CQQ;EQ;]O1SCR!sL4|!sL1^O1SCS!sL4~!sL-}Q6AO1SCT!sL3C1!sL1FO1SC!+$;3C3!sL1ZO1SCV!sL45!sL,=E!sD47!sj01aO1SCW!sL49!sL,<F!sD4;!sj-k!sD4=!sb-P!sD4?!sD-!vr4CA!sD-w!sD4C!sD-x!sD&4<O2!s$=SCXeQCXeg047VQCQ!#5E%aQ5jQ1rg048^SCYO2SCZQ!0CY$CYQ5_Q;qO4Q2aQ!s=/1[QCR!s=56<QCS!sT6jQCT!sT6CQCU!s=6XQCV!s=6bQ=E!s=6fQCW!tA6NQ<F!sT6IQ;k!s=6!we$!s=5\Q<!u\7iQ<w!s=6oQ<xO4Q2hQCZ!}_ASC[O3SC\eQC\QBxQ1SQ3bQ1!42W$1L!#JxQ!s%UBlO1SC]!#KQ<!s$GSC!~E$_O2SC`!#RZ%!#RI&6:O2SCaQ1_Q6:Q!sJ%bO2SCc!sM&5S!ue$!#6f%5}O2SCdO2SCe!sn/f[O2SCfQ1_f!2Bk'|!tJ%gO2SChO2SCi!sX0ZO2SCjQ1_fZ!sX'!4{n$CkO2SClO2SCm!sX0!{Y$nQ1_fYQ1LQBkO1SCoO2SCpO2SC!#L2$SQ3sQ1!47/,!uJ%rO2SCs!uq0!#8U'O2SCtQ1!1gO/~O2SCuO2SC!2@Y/fXO2SCwQ1_fXQ1LQC]O1SCxO2SCyO2SCz!t01!%mi,Z!%mi&C{O2SC|Q1_QC{!%83$C!vt$~!sb7!']K&9I!,2`23SD0O2SD1Q1_QD!$oq%D2O2SD3!sp06UO2SD4!xQ$U!v,%D5O2SD6!uP0WO2SD7Q1_fWQ!w{$D8O2SD9!td1gp+05Z!vR$D:!vR$!s8'Q!wQ$D;O2SD<!tO1NO2SD=!tO$N!tO&>O2SD?!sM1mO2SD@!sM$m!sM&AO2SDB!tv0VO2SDCQ1_fVQBnO2SDDO2SDE!#B5$DFO2SDGO2SDHO2SDIO2SDJO2SDKO2SDLO2SDMO2SD!tb$OO2SDPO2SDQO2SDRO2SDSO2SDTO2QBxQ3bQC`!#fp%!+}P4KO3SDU!#e<0O!$wA_!$vBL!#VI'!vF%V!#kd&DW!#V>G!%#^'i!$E^$C_O!$v48!,#f+!ud$X!#TJ/4QBxQCcQDT!s/$aQCb!uxc!#[,[!#73$!,xh$SDY!#Z9$!'tC,!+`Y-!#cbE!$%B'!t+%3!}$&Z!#ZI&!w'O!zy%DYf0O!#Yq&!#bD%1!0>a$D[!wD;`!+PI$+03OO3!z$o!w-:R!#rjF!#iI7!s]?DZQ5fQ!zc+!v[R!+Im$0!#f8'_QD[!zo=!w0$!vT$O2!v[;!zw&eQDSQBxQ5SQCd!~D25U!+Zt'+02m!wC~!wCR!+Yr'!{6LNQ5fQ60!wCa5!+MB$1_f1Q5}!wB:5S!vS>!w;&iQDR!s/$fQCh!w;21Tf]Q1]O2f]p+05W!w<:!#i[5!'hd'!&:/%!&Wh'!&/7'2!%li$!$6K$!$p^3>GQ:GO!$p^?!#ts4>M!'ht/D\!+iB/!'\X_:jQ!'[hG!xg@!&Vs$9O2SD]Q7<!%|_,!#uR[!'\//!#:BLg!$X~'SD^!#i[s!'\n$IQ1rf3f!&Ff$!$4A&!#iV$Q1_f3!tT$!#h}RSD_!%2Y&f]!$3e$!1`H,5\!#A?$`!#iD,]fyp+03!$~G%8!{h6mQD!#Y9$jQCl!#3Qx7d!#;71P!#:OR7i!+`i$[!#6c9f\!$6z$Daf\p+05X!#5x~!#5x,7f!z?Xk!%8w]7j!#5O&Ck!#9k<1Uf\O2!v'8!xf&qQDP!s/$nQCpp+05R!vD0!#wW4@3!&@b6!ve+!+3'D!+2/D!+1D-!vkLo!~+-bO!%KXY>0Q>!+h,$!sw$!}I@!+/T3[!+_^$S!'g;1!w-%sQDOQBxQ3sQCr!#I32!,C}/3;!zt>!wY8!'U-+JQ>{O!$-}CD\!+8333!+83%!#8h\!wpA!$XP&!$F&$:X!&5E-!$,bM!t2E=z!&3W4:X!&[,L!#HSD=z!sr3DWO!%e=d!#{`%!%J]%;!$+C,!s:$!+g[%>!s'$!%eb%C_!#92N!,JQ1!4mS,p!1LB%5Sp+05TO7!z~6vQDN!s/$tQCu!#Mf~!#Mf9!'$\$!#MQ:P!#LiU!&Oj%!#Ln'!#9L94z!vR-x!#HA~!#HAM!+AZ0!#6+T1~!%Kjb!+?I$!#9x$1~!#9x9!#5u/x!#9v7zQD!#qc$wQCy!#HH2_fZQ1bO2fZp+05V!wC~!wC/=}!#=dWx!vq^!'t+$_f1!sm$!vj8Cj!u|8!ve&~QDL!s/$|QC}!ve4!#a&/\!#a&&Dc!$m\$DcfQ!vy~!vy/!&33/@U!vGU@]O2QA:!#@~;XQDc!uI8!vF%D3QDK!s/$1QD2!vF<!#cf'K!&$l2DdO3SDe!%9U$DefP!vWp!%Vm,Ac!v;PAfQB<!v4?e!t~8!v4&6QDJ!s/$4QD5!xkc!%c#+@j!#a,PZQ@m!u:5Q!#cT~!#cT;!&UD$!#[dX4iQ!&T}$!#[V8Q!#c76D9QDI!s/$7QD8!#Cz2!'8?O!$c`[BV!$|\$Df!#<H/!#GqXBX!#<V&Uf2O2f3O2SDgQ>4!#G{CDaf\fYf5!#K{$5!xk8!t6,1rQ!+5n4!#XX$N!#XI2!s2'!v`DR!#DV_!#X#$!']G'!srC!$ey,!#W-`Q!#Un%!,wj$Q6tQ!#U[/Y!#U[,U!#U[6D<QDH!s/$:QD;!#5t5g!#V]%Q1kO2!s5,p+05R!#98~!#98,!%UD/Db!#98TAt!#<Y'o!#S?=X!uU,!uaB!vZ&?QDG!s/$=QD!%rCn!#KWD!'b9+!v'HSDh!#6o+!ua%A=!v$7SDi!#6z~!#6z<79!#6zbA=!#6zOBQDF!s/$@QDA!x&mAp!#;FRAr!#;F~!#;FN!%d|$!wJ`q!wJPEQ4<!s/$CQDD!#J#4!-Q4$fXp+05!#F+~!#F+-!$l+/!#J#E!$RR+!#4DSB_!#4D&Bn!#Iw:w!ut8O4!$?nAO!$?t+!$$<%g049fSDj!$?v%]!$?vP[!s-&!$?~1!$?vB!$@E&C{!s/&D0!t6'!$?v&!$@A&!$'D+!sG&!$?v3VQ!$?vZZ!$?v'Z!$?v'Z!$?v'Z!$?v+DkQ;\O2SD!/0i%D!#CU$!$3p1DjQDkQ;]O2SDm!sO&m!sO>^O2SDn!sO&nQ5}!sO;_O2SDo!sO&o!#nk$!sO8`O2SD!-[+%Dp!#g{$!sO8aO2SD!,QN%Dq!#d_$!sO8bO2SD!-u5%Dr!uC>cO2SD!$Y2%Ds!6%[%!sO7dO2SD!#<f$QDt!#S1$!sO8eO2SDu!sO&u!&gy&!sO6fO2SDv!sO&v!%Xf&!sO6gO2SDw!sO&w!uC>hO2SD!6,}%Dx!w7>iO2SDy!sO&y!vf>jO2SDz!sO&z!tI=<vO2SD{!sO&{!sO==>O2SD|!sO&|!$]C%!$BVA!s$%SD}eQD}eg04:!sr$!$BW$5bQ1rO2SD~Q5m!,WF%;\QC_O4SE!}V$!s@0]!s@&1!s@4^Q5}O4SE2!s@4_QCgO4SE3!s@4`QCkO4SE4!s@4aQCoO4SE5!s@4b!tP&6!s@4cQ1~O4SE7!s@4dQCxO4SE8!s@4eQ86O4SE9!s@4fQ8:O4SE:!s@4g!tP&;!s@4h!u`&<!s@4i!uF&=!s@4j!st&>!s@3<v!s@&?!s@3=>QBnO4SE@Q2hQD~O1SEA!#5^DSEBO2SECeQECQBxQ!#d6+X!#5t+\!#5t'\!#5t'\!#5t'!s0$~f0O6SED!zD%ED!'<?%SEEpB112!#9_$!t&Z!&2x$!t/%F!t/&F!#3^%SEG!t/%SEH!t2^32!t,%I!t,&I!t,+J!t,'K!t,^5Y!t,%L!t,&L!t,+M!t,'N!$=j$EOO2SEPO2!$Ll$<3!t2,f0O2QEEepB0124QBxQEHQEP!sO%=KSEQ!tT,!sR%G!sR/KQEOQ1rQEQ!tq,!sM%J!sM/N!$~0%EQ!u6,!sM%M!sM'!#??+!v12g04>cSER!#?$%_!#?$P]!s-&\!s-&!#?8%!#?$B!#?W%QDc!s/'e!t6'!#?$&!#?r&!#Q`+!sG&!#?$3X!#?$[!xsD!#?$&ES!|<%3SET!x}&T!'F>+!|96ERQES!{l-3SEU!s_&U!6?%+!s_<!{A$3SEV!sZ&V!sZF!zn$3SEW!sZ&W!sZ1!#9Q+SEXeQEXeg04?h!xe&^!xeQ!x]2!x>+!xeB!xB+!#i:,[!'Oc&!sA0!#f5'l!'ff,EY!$Jx%!tk'U!xp,a!yB,[!yB>W!yB\!4H/'!s0$!yB%[!yB+[!yB+Q!#8212~Q25!s=6!,p8&~!sB532!s=85Y!s=%!#8q,2SEZeQEZQBxg04A1SE[!$l#%]!y%$mg04B9SE\Q2_Q<6Q2kO4SE]O4SE^Q1SQ!sU3Q!sP%=7!sP&_O4SE`!sP><!sP'aO4SEb!sP?K!sP&cO4SEd!sP?\!sP&eO4SEf!sP?m!sP&gO4SEh!uH?0!sP&iO4SEj!sz?5Q!,Xi$2fO3SEkQ4VO4SElO4SEm!s^B!,U8$!'Jo%3SEn!sc&oO4SEp!scE!'{+&[O3SEq!sc&rO4SEs!scE!|W$3SEt!s^&uO4SEv!w-A!sP%wO4SEx!v\A!sP%yO4SEz!tZBqQ72Q1LQ6KO1SE{O3SE|!sf&}O4SE~!#;|$F0O2SF1O2SF2O2SF3O2SF4O2SF5O2SF6O2SF7O2SF8O2SF9O2SF:O2SF;O2!%[w/1!%A\$TQ??!&@M$F<O!%;#&!#`S$F!#VV%QDhQDi!$S%/MO3SF=!#Z3~!#Z39!+E8%e!#Z3Z!%g3$!%\-%!3H/8!$R|/!u_$>!#Vl1!+BT'!#9@&!%gO$ES!+B<$F?!%m;$!%]E&F?!t=,O2eg04C?SF@QESQ<6O2eQ2_p-0Q5p!x{&E]O3g04DDSFA!yD0h!sG-SFBO4Q!sl%FBO2!/HN0eQE^eQBxQE`QF;QBx!tw&!%iu$TQBK!%=}$!#e{~!#e{2!%a4+!#aIQ!w&'f1!%`{%!#_75!zK~!zK=!%d1$!zK_BG!zC:Q!z34!z'6qO2SFC!v3&!z''C!%d]$!%/v&!y8%=7!y~7_O3Q!yy;_O3SFD!yy,D!yy6`!yy%bQF:!&A+,wf[O2SFE!#3k/!&9o%wf\O2SFF!$71$!%G{/!zb+FEO2SFG!uF'E!sR,SFH!#4@%1!#uO'!+8J~!+8J^!+w9%!+8J&SFI!#u-R!u[-!+8M-XQ!+i]M]!+i]95p+05Up+05VO6SFJ!z&/SFK!#y[81!%>y4G!$FH?!#z%-Bc!-=\1:iO!$Ab[WQ5!%G^\!&DvB!-S5$!$B2M!yK/!y%@]!x;$j!$B='!#3@'SFL!%FyxSf4Q!3S$$!$SA$Q:!'^w&Q!,<6%!+?+$U!#;T2!ym>!s+$!%F@23bQ3sp,1S!z1;!2au$M!z6$!&;#0O4!~F'XO2SFMQ>ZQFEO1SFN!#<R8xO2SFO!sU&PO2SFQ!#33&O!#33-R!#5V+<!#5V7a!#5V=aO3SFS!#5V+S!#5V5b!#5V$dQF9!#4m+!'t9'\!+9-,FT!'vR%!tw'T!'w4$!#<s3!|r5!'qA'!$]~,!|}9!'qAP!sH9!$-w-!#55D!'zs+!$/IY?wQDg!#=w+!'o&%2!z?@!$WO%^Q1WO2f^!w4&^!w4/!%[o%Z!$/a9!tK's!vYp!+B^J!+#?%e!vYe?!z2%ef2!yd,!vYFQ1Uf^!vY$!vG:!#?T7<HO2SFV!{-2V!tH,!||-K!||7c!||>cO3SFW!||,W!||6d!||%fQF8!||0!'Pf'Dc!&R/&F!'5+$SFYO2SFZ!t{'!'52%!~|%[!x}3!&juO!&5e,!#?SE!|XE!&5Z'SF\!$8~[FQ!,Mq$1O2SF]!v@0AzQA|O2SF^!v8&_!yAG!$Fu,9qO3SF`!$Fn$F`p,1SfSp+028!yR1SFa!#>|5!vzP!'Xx,!#>VQj!'oK$Fb!}@J}!#<t1c!wAR!#<f4A;Q!'t\&4j!'tR&Fd!z@'^!z@,!wDA!#<G-!x6%F`!w?13MO6SFe!}nEZO2SFf!xe&g!}q,f!tZ,O2SFh!}t+\!}t7e!}t>eO3SFi!}t,i!}t6f!}t%hQF7!}t0Dd!',h%!te&Dd!'-5$!#QU~!#QU7!'0^+!#QU\!u@%!#O44!|Z%!#eq%O!$M$2F!/hq%Fj!+,S4OQ!'N-~!zp$!#YHP!sY$M!#9n%1!wr,!uk/f0QFjp+05PO2!z^EgO2SFk!xt1Fk!t$,!#9N,m!zX7g!zX>gO3SFl!zX,l!zX6h!zX%jQF6!&l&/1ZQDe!#9H'!02Z$!#R,1!sK$!#kA2n!xN4nO3SFo!sq+p!&Uu$!}/'q!vw$!#R_-mO2SF!+/q&Fm!sU,SFs!#:T~!#:TT!&`B&SFt!#:T]!#:J'A}!#:4O8QFjO3SFu!$VK$Fup,1SfR!#:47v!#:4b!&\~,!sH:!#9mJ!&]1$!#9m,w!#9mcB=Q!#9['A}!yG,!#9[Su!vf13M!'%<0SFx!#Nm%m!#N>%yQ>ZQFmO1SFz!#Nm7<~O2SF{!sU&|!~A,{!{m1}!#]B'0!~D7i!~D>iO3SF~!~D,~!~D6j!~D%mQF!|x%!tv'7D!t`%7>!tX&!sA&!#o0$2SG0Q!47T%4EHSG1!tP+!,|+%!,BR$G2O2!#7S^!''}g7A!yh'G3!sVA7;!#8B0!#8DG!''o0QA!1&8%G4O2SG!%vV%!s<$f!xD+!#8c0!#jr+2SG!ym0QBxQG0QG!vb'!v_4!,QN0!uSB@!v'$:!uS&!uO;QG!,Pj1g04FHSG7!xP+!1'3%!#?jjG3!#?@RG5!#?14!#i`~!#i`<!#]Q$7A!,:s$G8Q!#q;dG4Q2B!#>{5!u]'>!u]5Q5Wg04GWSG9!#~G'5Z!#3X%!+tj&BO2SG:!-mC+G9Q3CQ1Tg04H1SG;!$#%+!sX&:nQ!2m3$5z!-oxe4LQ54!z9D:!-mB2SG<Q!0:{'7D!0:{17DQ=tO2SG=!|d$+04ef1Q!07Z'7D!/mr%1O2SG>O2SG?Q1_QG>QG=O2SG@!#5,$!s<+!sy%!/'h$O2SGAQ8TQG?QG@!sJ3!01f,2BO1SG!v}$CO2Q8YQG?O1!06u=8[!tP$!04U&!tg%DQG=QGCQ!06C^8`Q7DQ7D!t#&7DO2Q=tQGBQ!04,M8b!xe-SGE!03k%0O4QGA!sf&!x{3!&dt[!#4_@AQ!,E>L!&~>$G8O!#hl4!$ha9`!swG4_!sw+SGF!#?tH!w-'!zB%B!%L1$_f1!yQ$B!yu+Q1SQBa!%21$4j!z/%G!#?y4!/uw'3O2p,1Sf1O3SGH!~d-a!#s2%!/Y;%O8!$TD2Q!#|[$!#:5$I!#?P+?!#:2-!{o$!#=k%Q!#=f,1QQGIO1g04HSSGJQ26Q2f!-5d%!#=}%!#KR%!#?l/EkO4!#@<4l!#@<=lO3SGK!#@<'GK!#@<5m!#@<$pQF4!#KZ%!#vN+!#KJ,FF!+SN,GL!uX-9u!uX3^Q1Qf0O1Q!uR%!,'a+O2O1SGM!uZ-!v~$!#A]&!#w0/!t;,N!t;@!vm$FEO!'Qb-!#A_$OO!#ig3!#ij4>HQ!,d''SGP!#s}5!&X/'SGQ!#j%+O3SGR!#x_p!$rhC!#y%P!}Z9FI!}ZA?b!#JP0GSO!'s`h>SQ>T!&i,%!|T+!,KZ1!xb,T!#C]2!s+5!#K$0!-/v/!#z&>3=p!#z/+8SG!$f-0BxQ9uQGO!#DLI9t!#<g;9u!,mf1!#Cu,FE!#>Y'!#{H,!vJ,!#mE,!ypF!yNOGSO!%:Zg5:O2SGVQ?!'=B,1ef!$y0$GWf4O2SG!x@0Y!#P4D!x2G!x,&O6SG!&ng0!#C=&Q!#C8,!->_'!#C=-!tb-[!#CB4Q!#C=8!s95!#CGh!/jL'!#CG<[!#CG4\!#CG+FF!#CG1FFQ3!-bX'O1SG]!#;b$p+04a!/|A1^!v:%I!$IW$!s:,3SG^eSG_QG^!/|D/_!sV-^!s:-3SG`eSGaQG`!/|G/`!sV-]!s:-3SGbeSGcQGb!/|J/a!sV-_!s:-3SGdeSGeQG!/|M0b!sV-c!s:-3SGfeSGgQGf!/|P/c!sV1!s:+3SGheSGiQGh!#Fi+!$2c$cO2SGj!0TJ$GkQ!0VS'GjQG]O2SGlO2SGm!#>'%!sG1!z$-!3:3$GoQ8TQGkQGm!sR4!#Dh,!s]&1SGpO2SGq!#G%%k!#G%B!0VK$8\QGlQGq!#FvbGjQGj!#Gw&jO2QG]QGp!#FvQ!|F7SGr!0Sm+QGo!/~t/!/zc-!u-/!#=-$GQ!s/'P!#<y0!#6/+!'#>D!#XEW!'Np,4NQ>`O3!&kH$Gt!#GxS!sl%Gt!+i+$Gu!#H-5!u/9!,6IP!#Hr_!u_'?K!'d7+7O8O8SGv!$2ZT!x80!|l+1e!4nQ$!#9&$w!#IK/G!,Z}-G!$nA$!#>z,!&IB$Q!&l9$ef3Q:k!#5<%!#9V,SGy!#9_?kf0fi!#9\,!#J2$=O2SGz!#9i'!%4H$a!#3`$7SG{!#72$i2q6__sat!#7:$qi2r!s6%!#g2$ri2s!s6%!v>%si2t!s6%!vH%!3ME$!/}eU!#KP%FMQ!$3y'SQ!$3[/!vT,|!#G^EPO1Q!#H_/!#K;3n!#K;6o!#K;=oO3SG}!#K;+}!#K;5p!#K;$sQF3!#dQ/GN!#D>'FE!'T2$G~!#d\0!#=]'[O2SH!#Mt9N!#J,4H1!#J,7!#I;~!#I;{!#exE!,a0'SH2!#IhAj!#ex3!#IezGT!#Ie/!x0$3!#I`YQ!#I04H0QH1!#fVf!%V~%a!#BzBH!#fV'SH!/P3&!#I],GN!#;F+O!$J&~!$J&OH2O!$IUk!,fvJ!$I,0!#L`~!#L`3!#=mE?bQ9s!$Ff1!{gd!#M3-GY!#7>+!#LuKQ!#LO1!#Il-GL!#Il1GLQ!#I_2!#I5$!#Hc$!#H9$!#Gg$!#G=$!#Fk1Gn!#Fa$H5!#El,n!#Fa$H6O2SH7!#7$$!sG2!uM+O2O2SH8Q8TQH5QH7!sO3GpO2SH9!#FI$H5!#FIKH6QH9!#FIcnQGn!#FI&n!#FI'!#E^/H8!#E^G!#E@~!zQ$Gu!#E#Zu!{+$!#D|4!#C8iGx!#C$0x!xk1Q!#BLBQ!#Ar&!s+$q!s+$!0V1$!0V#$!#AJb!#et-G!#~;,O!#9_%:!#?-,!#>v:|!#c;+[!uU-!#el?q!#AW6r!#AW=rO3SH;!#AW'H;!#AW5s!#AW$vQF2!#AW0~O2QFH!#AD+!$v[$SH<!uG9~!#A?5=!#A?~!#A?~!#A?X!$]n'H>QFL!#@m~H3!z4%?Y!#@bm<QH=!#@bf!'#-$5v!#@bC<!#c><G~!#@_~!#@_[>!#@_lo!#@_~!#@_~!#@_0j!#@_~!#fl$G!#I7$!#@gq!#sp%[O2SH?!#@r1H?!#@r`!#_O%!t&$@!#@}%A!#@3+H@!#@}%BO2SHC!#8w%!sG1!#@}1DQ8TQHAQHC!sO3!#@}$E!#@}%A!#@}LBQHE!#@}bH@QH@!#@}%H@!#@}9D!#@}~!#@}L!#^K'4aO3SHF!#A3YHF!#A3~!yR%!-+l%HG!#A>/HG!#A>~!#A>aH:O2QFR!{2&!#>b8H:!#A'+U!uY$!#@~@t!#@~6u!#@~=uO3SHH!#@~+H!#@~5v!#@~$xQF1!#~K&ZQF[!#@v'<W!,6N$HI!#]^8Y!'nf&!#@q$JO!$hzB:H!'W<<@2!'W<8SHK!$0nM!,A%D!/0v[51!$\+$H!+Z\CF\QFcO!+_]]!'x8$A!y^$]Q@_!yr,!#8U$@aQA{O2SHM!+qT0HM!$ZR-!#<BE!%-K$!$`>0!$IM5QBxQHIQHJ!#AJf@YQ4LQ@|!#AJCI!#AJ<FYQ32Q!$b%~!$b%&!$NsJ!#5h$A1Q4a!#>B^!$aj9!$aX+_!$N{PQ!$a80!#}G732O2QH0!#},K!1HL+QH4!#{f'HN!#?7/!$k<'!$gH+PO3SHO!$X5%!$bN$HP!#?U2PQ8D!#?U+e!#?UU!tH526fd!&0a&HQ!tO1R!#?z%S!#?0,R!tR$SHTO2SHU!#7n%!sG11[!#?u&VQ8TQHSQHU!sJ38UO2SHWO2Q8X!sH$S!1QV%HSO2!1QV%!s=$!1QVB!#@:/TQHW!#@:cRQHR!#@:&RO!0i7&!s=$O3!1No%Q8c!#@I-V!0xv0o!,eQ'HXQ8qQ8s!u-$X!v|$!zX/SHY!1?30[!1?33HZ!1?3/!sh0!sF$[!u[,!'i^4!&H#'!/D<&!#9S5!-bI'>z!sM1!#9^-\!#3?'!'iME!#zma!,>W'?NQ@W!t_$@YO3SH]!#BjZ]!1;A$!#zuJ!u7:?!'_8A?!,:P$T!#Cz5F!#OuZ!}p/AI!+;#$!}S%^!#C{0^!},+QA!#z2&!0BI$1_f3Q@^!}H%_!#L~@f0!~x0j!~x+`QGzp,1Sf5f_!$aU&i2u!#y9$!$hw$ui2v!s6%!$kN$v!s+$!#D}-!#Dq_FhQ1SQ!#BM:g!#Da'<[!,@z%!#Da=<\!#Da6w!#Da=wO3SHa!#Da+a!#Da5x!#Da$zQF0!$EO&!$ip&FqQ1S!~f$!$E/@[!$E&&HbO!$E&:rQFs!#6v$!sv5!v'%m!#ER0c!#ER4!#DfO!+LPD!#DfD!#DGEtQFw!#DGdB<!#DG7Al!#DD%d!#D?+d!$ds-!#D?M!$jI-!#D?98sQHc!#^cgK!#xGH8s!#D?=mQ32QFvQFxQ!#?p-Fp!$<X2p!#?Gc!$r5726fefbO2SHe!'&P4Hf!$r;&Hg!#?V%h!#>i,g!#?V%iO2SHj!#?V%!sG1!#?V+kQ8TQHhQHj!sJ3!#?V$l!#?V%hQHh!#?V&h!#?V+hQHh!#?VOiQHl!#?VcgQHg!#?V&g!#?V+gQHg!#?V:k!1:]+ffcO2SH!4,[-Hn!${Z$!#Sx%n!1:`7hfeO2SHo!wW3!{o0!#@e/HXQHYQHZQH[!1:]/!#ZH7!#>o,!%E`%}f1Q>MO4!#>||!+GT'@;!#>v%SHp!#>qZp!#>qg@y!#OVA;Q!+\@-!#>qpBB!,aw$Hq!#>i0q!#>i+!,FY-!&$S$!#>`L!~<-pfmO2SHr!~<6s!$9|%B!$]0%:fc!$yU/u!s+$!#>j4!#\i%i2w!#?:$!&Cw$wi2x!s6%!%FE$xi2y7!s6$!1Sg%y!s+$!$9~]yQ!$w2&F}!#<R>|O1Q!#=;/!#?J2=0!#?J6y!#?J=yO3SHt!#?J+t!#?J5z!#?J$~Q!&9e$!#;%'7!#rH%!+Ea%E{!$`B/1TQ72!s;$SH!$;~5!+&g&!#>m$vO!$w5~!$w5H!$C5'!+Db%2O2SHwO3SHx!|9&SHy!#JpG!si'!us%z!#V~2!$wdUf1!t^&!sx$|!w<%f1!w:/!|K/Q!$wU4HuQHv!#>\fHwQ4LQHz!#>\BH!$ZY=!3,V%O!$wPiHy!#4dG!$wP,H|!#3r3!$wP~!$wPCHx!$wP$H!%@00!uMQ!$wP&H{!$wPN!$tw/3!$tw23!$tw$H~O!$tw73!$s+$I0Q!$t3$H~O2SI1!~`%!s<+!so%!$tm'I2Q8TQI0QI1!sJ3GBO2SI3!#s8$I0!$t]HGDQH~QI3!$tRc3Q73!$tR&3!$tR'!$sq/I2!s}&!$sq~!$sq+Hx!#?2SH}!#=o8!#=mFQ!#=d0f0!#3|$I4!#=c/I4!$s2+!$rx6Q!$rdUC!t8&!9CR&!s9$!#9H1H!$N=8I5!#R&'E{!+<@%!#;j=E|!#;j6}!#;j=}O3SI6!#;j'I6!#;j5~e!&JrAg04I3!t-/!&?5$!t1$O2SI7QE]Q2aQI7QE_!s/'a!s/'c!s/'e!s/'g!s/'i!s/'l!s/'o!s/'r!s/'u!s/'w!s/'y!s/'}Q2hQI!'oPASI8O4SI9eQI9g04J<p,2fxQ28g04KHSI:Q2}!s%~!s%~!s%~!s%B=>O1SI;O1!s$~!s$~!s$5SI<Q2aQ!/bz%!s/~Q!/-z%!s\PhQ2_!&4=FSI=Q2aQ1?QCYO1Q>:QCYQ;l!#i9$!s<2o!s<8r!s<8t!s<7<N!s<8a!s<8q!s<8|!s<7=4!sR8F!sR8<!s<8?!#kT$!s<&!vX=SI>QC[QEBQI8p+05`!sr$!&:zE^!s-&!&@i1!&:zB!&A0&HO!s/&Fo!t6'!&:E&!&;l&!&:E$]!&:E=YQ!&:EKSI?Q;?!&:F+]!&:F']!&:F']!&:F']!&:F%Q2!5:B%5^Q2Qg04LVQ;}Q7XO1SI@Q2a!y2$E!$vg%!s4+!$s~&!s9&CR!sB,!'s{&!s4&Z!s40[!s40\!s40]!s4,q!s~'S!s8'nQ;lQ=EO2SIA!s:&<|!s/'F!s/&=C!sU,=BQ2f!y~%<0O2SIB!sK'<!s/'?!tK,;M!uB,T!s/'U!sF'k!t7'P!sA'V!s8'!uo'=E!sA'W!sA'w!s/'x!t6-X!ui/;!vI0;!vI0;!vI$h!{C%3!s$aSICQ2ag04M_SIDg04NeSIE!0Wl+=C!&?K$IDQIE!0Ys+IB!s=0!0`{%!v{,!~e$<0O2!sM/!&9x$!y7&Q<G!sB0!0n%&IA!sY3!#~k%!s^&g04OkQ<EQ1aQ<fO2Q5_!t42!0ns'!y/$<=!tS5!14$+!0Y,%f!siA!u>&hQID!w87SIFQI!&Uw&!&Y>'!&Y,'!&Xt'!&Xc'!&XR'!&XA'!&X0'!&Ww'!&Wf'!&WU'!&WD'!&W3'!&Vz'!&Vi'!&VX'!&VG'E@!s/&!&ED-1LQ12QC^!#;A$G!&EQ<!sB732!s=85Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=8:q!s=8;F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9!yl9;!yl9;!yl&!&^`F!s$cQ2aQE\Q<6!s/&=7!s8'!s/+K!s/'\!s/'m!sS'0!s/&Ek!s/'n!s/'q!s/'t!se3!s\,|Q2hQE\!#4<2SIH!ts5!#Nh$E\O2SIIQ!&HU$!t~%<6!va%!s=37!s=9\!s=60!sk90!sk90!sk8!0oe$!s=87!s=9!sk7\!sk9\!sk9K!sT9K!sT96!s=&hQII!#<b@QIH!w:&!s%%CYQ1rO2SIJQ5bO2SIKQCYO2SILQ5mQ!s4$!s/$JQ5bQ5m!sV%!0m9$O4!#h4$=?!t`&!sYD2!sY+<!sYK4!sY'!+-?&!sYA<~Q1XO4!$%d$=4!t4HkQ2f!t4+|!t4HgQ5CO4!#Dz'4Q<q!s^HZQ<W!tl'<a!sYHHQ8>!t91N!vZJ6}!uL';t!w5K0!sY+r!vZJ!w5$5^O4Q;o!w5K[!t4+l!zt&L!zt>9SIMQBvQ4UQ5jg04Q3SINQ4>!+Iz$2SIO!t5$!s9+Q!sU$O4SI!2iQ$QIOg04R<Q28QI:QI<Q4VQI=QI>g04S=Q2O!#M{%!29'$I?O2QI8O5Q!+K,&8QIPO3dQ4Wg04TISIQQ16!,c{$6f1O!2x|$IQ16f2O1f1f0!+mK'5q!+]U%!s/$1O2O3SIR!#|z%!sI+!'T_$!s/$0O2!sc&6f3O1!sA$!1I-&ISQIR!sB&4O1!'kN$!sB%g04Tg!5U#%3!1I%8i2z2b!#ad$zi2{2b!/\7${!s+$DSITQ!uM4ISpB112z!s+${!s+$DSIUf0Q1<Q2PQ1QQ2OO1SIV!#fW%2O!$$}'5q!sK%!uO$Q1<QIVO2O3!1}c&>f4f3!u#&LQ!1CH'1Sg04UKSIW!&fR%a!&fRP_!s-&!#R^1!#RVB!#R}&F!#Sg%QFu!t6'!#RV&!#Ry&!#RV$^O!#RV<ZQ!&euZ!8,G'!s0$!#RU$!s:$2!s0&!&l9&IXg04VPQIMO1SIY!z/%SQ2^!#fB%!9vc$4WTg04X\QC[g04YdO2QIYO2O2Q2kO3SIZ!wq$=Q1J!1PM%I[!+L}%cf!1Dm3!wa%ZgSI\!#e?%_QIXQIMO4!1H:4a!#TF%_!3E}00!+BD%!u5$[k!u5&]O2O1g04\mSI^QIX!s_$g04^4!sG&_O!7f<$!#hA$!#ih%!45e/1SQ!yH+b!yHQ!x`&!yP3!yHC!yo'!$No+R!&lm;p!$1A,I`!&lm9!zA'!yv%_!yv>[!yv\_!yv+_!yv+_!yv+_!yv-aQ!yl0!yA+!y8+d!y88Q!y3+`QIa!y3:b!y3&`!y3:aQ!y%%QI^QIa!ss&!xr9Q!1OaHd!t@&!9NR$SIb!1Oa,7Y!1OH%SI!9JM%!1OKQc!1OK'a!1OK?!2B1&!+K>-!1OK-a!#a?$!sC-]Q1Qf!6o5$!1OK7f!}k%dO!1ON9!vD&!|@-f0!|<3d!|<Q!+T'%fa!s-&!#6-&!|<B_!|$14Q26fa!&v2?26fbf_!-_54Ie!|I5!}i'!vf+!sG'!|I4]!|I\!6rQ'!s0$!|I%a!|I+a!|I-f!|I=!wq3!|@0bQIf!|@/!zd-!|%+f!|%/f!s\&!|%3!xN0e!xNQ!'$Y%!xV3!xNC`!x31!xN$b!xNCcf`!2S94!xK4!yQ+!xK$b!xK>^!xK\b!xK+b!xK+b!xK+b!xK-gQIYf1!xK5!}J+g!#5nAcQIg!#5n9!8@$%5!8@$3!xk&g!xk/g!ss&!xk1!#5fI!3}D%5!3}D$SIhQ!#5RY!3}/'5!3}/?!$b/&!#5R;!3}#8fe!#5R<j!#5R$i!#5RO!{|+g!{|Q!'1N%fd!s-&!'1g&!{|B!+c0&HQ!s/'f!t6'!{D'!|n'!u}%d!{D>`!{D\!6wZ'!s0$!{D%d!{D+d!{D+QIYf3!{A51Jf6f1O2Q!w33!{>0f!vx&h!vxQ!v/&!w$3!vxC!wG'!#3v-e!#3v<!$Ln%!#3c4!wh'!zD+!sG'!wE4a!wE\!6wi'!s0$!wE%e!wE+e!#3c,j!#8M/h!~`+4!~`'j!~`/j!w=%!~`3!x+57!$2~$!|E$k!#4MAg!x5&i!x5Q!+kQ%!x=3!x5Cd!wr1!x5$f!#9,BgfdO2SIk!#90C!y;+!xK$f!xK>b!xK\f!xK+f!xK+f!xK+f!xK-l!#8D9!8H_%5!8H_1!+k1&Il!xb/l!sP%!xb0!#8BI!4%e%5!4%e$SIm!#8BZ!4%P'5!4%P?fh!#8BA!4%H8fi!#8B<!4%@U!{p19!{p-m!{pB!'\<&l!{pQj!s-&i!s-&!s>&!{pCg!{U1!{p$i!{pCjfgO2SIn!{pD!#9m&!w?+!sG'!{p4e!{p\!6zr'!s0$!{p%i!{p+i!{p-o!#5=/m!{Y+8!{Y'o!{Y/o!wS%!{Y1!wo/k!wo&m!woQk!s-&!ww2!woC!x>'H!#Fq1!w]-kfhO2SIp!w]D!xc+!w]$j!w]>f!w]\j!w]+j!w]+j!w]+j!w]-q!#4O9!8N<%5!8N<1!+wn&Iq!wt/q!sP%!wt-!#4MH6!4'A%5!4'A$SIr!#4MZ!4'+'5!4'+?fl!#4MA!4&|8fm!#4M;6!4&tT!{&+m!{&&o!{&Q!y5'l!s-&!{:&!{&Cj!zy14Q26!v,'!#3s<mfjO2SIs!{<D!|W'!ve%l!{<>h!{<\!7$i'!s0$!{<%l!{<+l!#FQ,!#3p,r!zz+<!zz&!w;$60!w;Qn!s-&!wC2!w;Ck!vx1!w;$m!w;CnfkO2SIt!w;D!xA+!zz'!sG'!w;4i!w;\!7&H'!s0$!w;%m!w;+m!#3Q,u!~q/u!~5%!~q/!$pw$!~b4!8T4%5!8T4$SIv!ww+=Q1Q!$=-%wg04_7SIxQ!s%:!sh%>9g04`9SI!4h`$efm!%FB/3!~d%Q!&/$$mO2SIz!-2'&Iy!$2|'!2|V'oflO2SI{!sc&>9Q!t#/[!sz0Iz!%_>-!su0}Q63QI{!3$--!st5U!st4[!so31efn!4&L$!uA1!%703n!%'6&I|!%70-!st%!/D;$7zQ2f!xT,n!xT+n!xT+n!xT+n!/Dr'I|!/Dr&2!vx<!$xI6I{!$m&4I}!tk'!wI,!tkZ5YQI}!tc6B\!w&&!xA+kfn!#7A%!zV'SI~O!$xI&I~!#3=&!zD2!#3='1!#3=P!$G/%!#3E2!#3=B!#3d&I|!s/'}!t6'!~Z'!#3`'g!v,+a!~Z9j!~Z\!w?D!~Z'J0QI@!~Z'J0!}C%IF!#CC+3g04a6!~^82!~^%6!#kV%J1!w@+>!w@02!w@Qp!s-&!wH2!w@C!wg'!|]/o!|]'J!$NT$rQHs!tK'!wU'!wx'!wU%o!wU>k!wU\o!wU+o!wU+o!wU+o!wU-3!wU/3!v|%!wU-p-0f0i2|1!2_i$|f1!w]&!wC0IwQ!#6n?60!#4r/n!#6i=nO2SJ4!#6i;Hr!#5j5n!#6`2J4!#6`@Hr!#6`=n!#6`2J4!#6`8o!#6`;J2!#6KI!wnD!s]&J2!#6KIHs!#6$I!tHE5YQHs!#6$Glfo!#6$2J5f0O6QJ!5$O'!xN'oO2SJ6!tl$!|r$!~B3!4EW%6!4EW$SJ7!y}+@!y}E2!x70p!u/1SJ8!%;B&!#=X6r!ti%9O2O2SJ:!y'2!&~D$O2SJ;!zo2pO2SJ<!z-/SJ=!z15J9!z1/SJ>!t/5!z4$SJ?!z7,<!z7&SJ@!z:2q!z:&SJA!#=w@!1,J%JBO3SJC!zU1SJD!y6;61!y6'!s0$!y6$!s:%2!s0'!zX&C!zX8SJE!#>$CJ9!#>$4JF!%7B&JG!&y{$JH!{+=!ttF5YQJF!tl5I!{/8nf!8$?%SJJ!#5Y+B0!5/s$J6Q>ZQJ6O1O6!zw5!7IX%6!7IX1?!ztE1!xw0o!~?5J6!zr:q!#6,$KO2SJL!#4w3o!#5m36!#5m@JK!#5m=o!#5m36!#5m8p!#EOGp!#;p'M!#6&H60!xZ+0!xZ+0!xZ+0!zP,M!#EOXJK!zM6N!#6MH!tkF5YQJN!#6MGmfpO!#6M0!#6C%JH!#617!8t1%6!8t11A!z8E!xP1q!vM86wfqO2SJO!zB:s!#5X$PO2SJQ!yL4q!zB4O!zBBP!zB>q!zB4O!zB9r!zBHr!zB+R!zBJ2!xU+2!xU+2!xU+2!zB,R!zB=!#9x&!t/Z5Y!zw4P!zw4!y~Hofr!y~2!#5A+GQ>ZQJG!#5A,!#<xJJ8Q1QQJ<O1Q!#<4&J;O3QJ=Q!#;;&J?O3QJ@QJAO3QJDQ!#8z&JGO1Q!#7A&!#7$,QITQ!$DD&7YQIw!%'m&XO!$D<07Y!$D<+wO!$D<-!#lR&K!sM$XQ1OQ1P!s2%O2dO3QIw!3I>%=QIwQ1=!|u5!7RJ%6!7RJ$SJS!v-+Cf0!|wB5!{,0s!|w;sO2SJT!|w:ufrO2SJUO2SJV!|%4s!|w4T!|wBU!|w>s!|w4T!|w9t!|w+SJW!|z?t!|z+X!#?k2Y!{t<!7Qf'!s0$!{t%4!{t+4!|},X!/ym$JZO6SJ[!#8G9!#8D8U!#8D5\!tq&O1SJ]!tl^5YQJ\!#?c4^!}E8qft!}E%SJ_!}H1A!$?,%!#?]66!zT&4!#8K0B!|7$!zR@4!x`0r!zR;!z3$`!zR:t!#8j$!yY7r!zO4`!zOBa!zO>r!zO4`!zO9s!#8HG!{F%SJbO3SJc!#8KI3!x^+3!x^+3!x^+3!zL,c!#?g@!zF9a!zF6d!zF+!tc^5YQJd!#8_Gpfs!z@%!#?_3[!#?_7!6/p%6!6/p$SJe!z=+D!z=E6!xN0t!z=;tO2SJf!z=:v!#60$g!yG6t!z=4f!z=Bg!z=>t!z=4f!z=9u!#5f,h!z@?u!z@&iO3SJj!#5i2k!x^2f0!#3J2l!yeBg!ye6m!#5,,n!yh<!7_t'!s0$!yh%5!yh+5!yh&mO6SJo!ykFrfu!yk%SJp!#?O3g04aUSJq!#6<,JZO2SJrg04bg!#6gKJZO5!#@8+!#=0,!zF0JWQ!#9c4Jr!u;4J]Q!#7J&!#71,!{r'o!{r8!97u%6!97u1E!{oE7!z$0u!{o;uO2SJs!{o:!|6&!s'$u!z|4u!{r4s!{rBt!{r>u!{r4s!{r9v!#71Gv!#>W'v!#7-@!y<+6!t,$QJv!#6e$2!#6eO!#v%5!#6b'!|c$!{$5sfv!t5%!#GN5q!{}-JmO2SJwg04d5!|ZLJm!zx/!#6@:JhQ!~r4!v/,5!v/&j!v/;!~L5Jw!}q7!}X/+065!$&:Q68!{6$!wj%<g04eCSJx!3;=]!|g$!t#,!yk%!u++SJyQ7Df0Q7COC!tyS9!}4&8!{B,J!x}$g04fXSJz!t@%!s:$<g04h5SJ{!uAb:!tB&9!|^0!&wM-J|!{q%}Q!tO%8QJ|O2SJ~!~c&wO2SK0!|Z$!#nL&!s:%!~j-yfvO2SK2O2SK!3|a&K2O1O1SK4f0!&Q,2!%R%2!&N%-!%P~>>j!5Yo/?S!/2IO!s+$!%gi-!sz$1eQ>Ef!u0$5Q1ef0Q>kO!/2?1!s+$jf0fy!#qH-!#qa%O!'jo91!&-%,>|!-Kx2K6!%TwN!%ZnD!1C_%Q!,M&-!/o?,SK!%lKC@u!%cYB!2H[H!0lN'54O3SK!'Jf+!%lYJ!we'TQ!2]c'!0W2$K9Q!2]V,QG!+X_%GWQ5;O!%z|4!x,+!x#1p+06!s'$2!/sz0fpOG!~0S:QIxQJ}Q1QQK!#lS1K3!~8&iDSK:QJ~g04jdSK;!+aY$l6SK<QJ!sP$1Q7sQK4O1O4O2O<Q!#4nc;!#>$+:!~V0!&f{,SK=!#>'0x!#=-3!~<'z!~N%!1&Q$3SK?QK:!#33%9QK=O2SK@Q!uO$QK<QK@!#8i$!#34+xO2Q7s!~u'!9<Z$!ub$SKA!td&[O2SKB!#6Y\!uh$K?!uc,KB!#9|$zQKA!s3%<Q!#6Kc<!#A{/;!vy0y!vy/C!vy1yO2SKD!v|:{fxO2SK!0Ms%!sz3!v7$F!w>%G!uE$!wA':QKCO2SKH!wA-H!wA3!tH$I!wD-E!#7;$J!wG%QKFO2SKKQ1eQKD!u8/L!s9$I!s9/M!#C0%KE!#C0+SKNQ7{QKJ!42e$KO!#8;l?b!5k+0!s/$?S!&V/$!#8FgK5!uU,!#8I$1eQ>k!#@20!#8V7{!#8VP!#8;O!#7Pf!%t'K>D!':,$K!-[QHKPQ5fQ!#7z\!#7h11eQGW!yy/Q!#7x$KQ!#7xD{!#7x03p+064!#7x1q!#7xT!~A$KGQ1QQKL!#7x1N!}W$K:QKK!}&-KO1QKMQ7sQKO!#7il=!#Nq2<!~x0!$<},SKR!#3t0zO2SKS!#3t9|!~q%T!#3t5!$='$SKU!su-KS!#Nt@KT!#Nt0SKV!#4P$!#4V+;QKRO2SKW!vR-W!#4V2!u&$X!#4V,T!#4V$Y!#4V&UO2SKZ!si-Z!si%K!'P|,!se${QKY!%Pm$!#9Y%[!uR&!sh$\!#9Y\!wX$KV!#9Y,\!#9Y'[!s3%!#9Ye>Q!#T\4=!wm0{!xi/]!xi1{O2SK^!xi:}!w+%_!xi6!'{p$SK`!xi/^!xiB_!#T_={!w6&a!y'%b!y$+!y-,<QK]O2SKc!xC-c!y-3!uG$d!y--!:68$Ke!y-'`O2SKf!si-f!y-&d!y-5e!y--QKaO2SKg!u`'!uu$h!s`'!s4$iQ1ef|Q7!s3$j!4D3%|!#V9$1SKk!#;1mj!#;18!4bi$!#;1j[!#;+1[!#;#=}!#;#~!#;#~!#;#54aO3SKl!#;#Hl!#;#v!yX$!,>y%Km!#:zD}!#:z05p+066!#:z1u!#:zT>QIxQKbQ1QQKh!#:z1j!#:z'g!|[-gO1QKiQ7sQKk!#:z&g04mUSKn!#5?a?!#5?1!#5B%>!#3M/|!#5B-o!#5B0|O2SKp!#5B9~!#3@$q!#4I5|!wV&r!#5B-p!#5BAq!#5B=!~q%SKs!sw2!#b~6}!#kr+Kt!#5h-!#5n+=QKoO2SKu!wN-u!#5n2!us$v!#5n,q!#5n$w!#54&rO2SKx!si-x!#5n%v!#5n4w!#5n/sO2SKy!s`-y!s`,[!s[&sQ26f}!un&z!#O5+{Q!#eI7KzO3SK!$T\/SK}g04ndSK~!t'$!$T$$SL0Q!#bJ4=O1QL0O!#bB/SL!v0%!t1$!sM03SL!sN03!#7N'AHQAK!&Z[0p+01@!u>%L4O3SL5p!/fC3!#6D%K}!uS%p,1Sg050>SL6QK!'h6%ZQ2B!tr&O3!0K%&ADQAFf0QL5ft!sy3!#3$&L!4qa$QL0g051PSL7!sz&O2e!+{T&3!vq$3QL2!-U5$L8!#K~-!s8$!0Jz,!sU%!v7/>O!vJ-!#ix$!3gL$SL:O3SL;!wB&<O!21T-L=!t&$!/BM+SL>!t`,L!<L_$SL?QL!+&^&L?O2QL9g052cSL@Q!wN/O6!tg&!xJ%L8!x;/!sq$g0542SLAQ!uU/!5Pe-L3Q4yO2!s1$!3:^%3eOH!#5\R?QIxQKtQ1QQK}!#la'L1O2O3g055CSLBQK{QK~!{j%g056_SLC!s:%O2QL0Q7wQL3!{[$3O<Q!#5bc@!#5b4!#5e%?!#3p/}!we/D!#5e0}O2SLE!#5e8!{L$f|O2SLF!#4o5!+Bm$SLG!sx-LE!#5h@LF!#5h=!~x&LH!sw2!#5h6~!#qh;L;!#qSI>O1QL<O!#nB3SLIQLB!#6d8>QLDO2SLJ!#5?+LJ!#6d2!vr$K!#6d+LFO1O1SLL!#6&%LGO2SLM!si-M!si%LK!#6d3LL!#6d-LHO2SLN!s`-N!s`,!#6d+L:!#6Z'LO!zP+QLCQ!s5$O2QL<!zK$=!zK%SLPQ!#t5:LF!%N1,LQ!#}8&L!$?-&SLSg0587SLTQLR!w,0!#sA$!w,$R!#7,2U!#3a+!sM0!#3Q/V!#7&'BAQBC!&R}6p+01Bf~O2SLW!$#-4LX!#7>;LSQ!#7>'QL6QLT!#79-R!#790B>QB?f0QLX!#79=R!#79%RQL7!su&!#745!uj3!uH/LQ!,BB$3O3SLY!#6$%Z!#7\3!&tD$!#7\3!sz%?!sz2!vD+A!zV%\!x=/]!t>+!t32!#7e-^!u90LY!t^4_QL!'xH&L_O2QL[QL@!sO0!#7m2Z!#7m3QLAQ!ua/!#7h/V!#7h+U!#7h\@QIxQLIQ1QQLS!#7h+!#W^$LBQLPQLT!|9-PQLTO2QLR!|9$V!#7^&g059Q!#7`aA!#7`7!#7c%@!#5k/~!{w/`!#7c0!wD$a!#7c6L\!#6^5!0@\$SLb!#6^-a!#7WA\!#7W=!#>M&c!sw2!#7W5!#Ah$!#7Z;5!#7ZI?!#5E%5!#?b%dO!$&2LL]!~u+e!$9d;!#4e'?O1QLe!#8l6f!yC$!#8o9?QL!tg$!#L},Lg!#8o2!w~$h!#8o,\!#8o$i!#85&bO2SLj!si-j!un&h!#8o4i!#8o/cO2SLk!s`-k!s`,!#8o,4!#8o+l!#8o0l!#8o%dQ7wQ!#D@1!v2$d!#33-!#96&m!|I1m!|I&e!sk0!vw0!sk6n!#bN,!yF$!#9V$oQ73!#Y'-!&WJ>!&PrA7<Q!&]{'!&]1D!#4/$I4QI4!#X>&!/vE6!#aJT!~]$Lf!$17+LoO!#Du$:gSLpQLn!s8%<g05<ESLq!%2UF!:2#%6!:2#%!%2RX6!:1g'6!:1g?p+01B!#]j&LrO!%2X8!sj$1SLsO!%2[2p!;F['!%2^7!:1cOfOQLq!v7>!72~%6!72~1P!%c6+!vHX!72w'6!72w'!<gh6P!/7U-1JfP!/<v$Lt!vg,A!#6E%uO1SLv!vJ/!sV%XO2SLw!vt,A!vt%x!sP5\O2SLy!v~&B!v~41JfR!%C>+6!73WG!#:H:!#:K%A!#8_-!#Ru%!#:N+z!#:N/!~2&SL{!#:Q7WO!#9X3!sw&[O2SL|!#9[-{!#:TAW!#:T<!#Tj-}!sz2!#:W9A!$=uF!x8/~O3SM0!#:rI!$%/%M0!#:r$M!wK$!#:r=LX!#:\D@O1QLX!so6!$>24}!u/$O2O2SM!#;$$M3QBx!|V5!8r<%6!8r<1OQ7YQM3!|W]B!sd$S!u,&O<SM4!|[;OO4SM5!{\0O!|^%M6Q1QQL}O1SM7O3SM8!sL3XO2SM9!|T,!9fv$M:O3SM;!sS3\O2SM<!|W&!5<L$M=!#4Z0n!|T&!8rk5SM>O2SM?O2SM@O2SMAO2SMBO2f:QBxQM4QMBg05<_!vFULp!#?d>@QLzO2SMC!#>?+MC!#?d1!}<'MD!#?g,W!v'%E!#?,&|O2SMF!sl-F!zc&D!#?g3ME!#?g/}O2SMG!s`-G!s`,!#?g,~!#?g'MH!#?g/!s5$O2QM1!#?g5@O1QM1!#>z5MI!#?g/!s5$O2QLX!#?g5!|&&!sk4QM!{j$J!zJ,f!'8z&!#o<+!#>U%D!wOBA!#8%+!}5,SM!#~?,MK!w^6!y>$L!w^,!#3\$C!wy+M!wm%N!w3&!t2+[!t,%O!t,-O!w=&L!ww5N!ww0uO2SMP!s`-P!s`,!#f7-p!#>1'SMQ!x+,R!x+1R!x+%!#an-MQO3!#51%S!xB6AO1QMS!xB7T!xB1T!xB%!#R;1MM!#UM4MU!xe6!t6$U!xe6!#ll+!#;|$2O2O2QLpg05=mSMVg05?NSMW!xX=!+Kc$!t0$!x]-!vq+!sB+ef0!sQ,O2SMXQ7sg05@oSMY!s='!vv&Z!s~2[!sy0QM!$$W%M!$$W4!sq+!$$^-M[!sv2U!sv2[!sv,!xd/!+K~$!sY+SM\O1SM]!yS&!se%!x6,!xe0]!xe+^!xe;^!wU4!sz'!wz+g05B>SM_Q24!v@+SM`!xO;`!sx6!6OV&!tq%R!wF-a!#7`$0125g05CUSMbQ1!1f3$!~@$MVQ!xf;@!vn,@!xf1SMc!xi0!$@#2!s\,O2SM!$$4,26!+Pd$!sX%^!sK-e!ul%fO1SMgO4SMhO2SMi!tQ2[O2SMjO2SM!#Og&Mh!xB$!$$c,SMl!y='f!y6&SMmO4SMn!}m&!sv,!x^$o!wY+Mn!ss'!t7$p!y:3!sZ,qO1SMrO1SMs!z;%t!y@0@!y@3q!y@+u!#8C:u!xF1SMvO4SMwO2SMx!yI0!t'$!#3%1!'@h2SMyO3SMz!#8k9Mz!t;3{O4SM|O2!y#&!uFCr!uF+}!uF;}!zf3SM~O2SN0!uC4!2tW'My!1@=$N1QMz!uZ,1eQ25!x?$!$D:$mO1SN!#I9$3!2n\/1SN3!uh:N3!t]4N4O2!#DS,!xR,O2SN!tU$6!|g,@!|g+!sG&7Q!|X%3@Q1D!vT$xQN0QM|QN4!sA1!vl$MtQMwQM~Q4U!s;$tO!,qJ&Mq!vW$IQ3@!#3t@\!w:'N8!#3t9N8!u[3!sx?f0!sw+9!sw;9!#9D4!#3S$Q4UQ3@QMwO2QMrfzO6O:Q!2z'-!uG/!#4l+!zv2!~n+A!~n+!5[C$!{42N:O3SN;!#5i9N;!um:!sI,!3Z7&N;!ym6N:Q!ye;<!tA;<!v7:A!v7'|O2QN1!2{R+N1Q4!4j]$QN:!{M$!#Gv$Q1_!{^'!sP&:u!sH'!sX$!sM&:y!sM,!';e\!,DI,AL!'9sFAMQA!06Q/!1nB,!x&&B!x&+B!x&6p+06!6Li24!yD'1rQN5!{e&!wf$Ma!yw/1rQN7O2QN6g05D3Q1a!sU$OQ!6JEi!-wu$a!-t&'!':`;!'dn$1a!5hI8!,eU2!0%k~!0%k7!0%L`g05EA!u-$]O!0$MT!0BN'O!0$:oBpQBqQ!0#X&g05EdQ1qO1Q!0#V,!=SW$!$8=1!$8C1!$<g$!s+$!0fW0R!zy+W!0JC1!sB,p+01@p+01`p+06;p+06>!-fz2!{1$!#MG'!#B,7!#Ad,QMcO1QMdQMgO4O2QMjO2SN=!sF,N=O1QMlQMm!sF%oO2SN>!sF->O1QMpQ!#?^%N?!#80'QN?O1QMuQMv!sA%!#6|+QN!#>3$QM{!s|$N6O2!t|6M!#jt,Mi!tV/SNAQ!#A^,K<QNA!tV/QM~O2QN!t&$7O2SNBO3e!#PU2N?!#M_/!s5$O2!u$+3SNC!#L}/!s5$O2!u-+3!u-%!t&/MJ!w;Gp!#?y&dQ7s!#J[%@!#KN'ND!wL$!uQ-D!uq%!#K2-@!#K20NE!v,3E!v,5!#9z-!tM$!#IX&!#Z6$NF!#@9:F!#IX5N7O!#}D$f!sM&p+05_!#y:%!v#$!#\N+3eO?QBxQM5QMAg05FA!#\V3p+06CfOQ2!=LEB!=L2'!=Ko'2!=K\&2gQ!=Jx2SN!$AF$fGQ4WO9!tS$8QM@g05GTSNHQ1=Q!#]^$!%`-'C!%`-O!#TQ$!s1+A!s1,!4BD&!%`7A~!s>&M!-_#&L!-@Y&!%_z'!%db&!#_''!sG'!%_z3|!%_zZ!s|%G!s0'!#G\+!xt+!%_z&NIg05H2SNJQICQ2!$}C$1QM7fKQ2UO!+yv$=QM7O2O6QM8!%@E%LvQ1=!#`V$f0QLr!#@+-!sE$!#?T$!sP%LvO3eQLtf0O6i2}1ApB212}!x+$;QM?Q!x#&!%}\&NIQ!t]&X!t]':fKQ2X!t],:!t]%;!t]'x!t]0s!t]3x!t],xQLx!t]$wf0!'iP%!tX%=QM>!tX'<!tX4!#~L$1!#cV+fKQ2\!t_+!#cm+!tf$=!tf&!#m]'!tm/!#qr,!tt0!#n2+!t{'!se-!#nN+eQLy!u1-2^Q2lfIf1g05I6f1QNGQ2jQ4Wf0O5O2i2~2Hr!t6$~!s+$1!'D]2i304HDI1pB2130i314HDI0!s4$!s:&!s2Mi323H!6+w$32!s+32>!s8/i334__rc!s4$3i345__rcE!s5$4pB0!sI$54Hinv!s4$5!5Gw<!uN$>i363Hf!ua$36!sSE72HR!sR$7!sRC!s+$3!sL'0!sL-124000i381e!u-$8i394Hsok!s4$9i3:3Hfb!s3$:i3;3Hv!s3%;i3<5Hpin!vH%<i3=4Hsc!vi%=i3>4Hsc!vq%>i3?2Hl!tx$?!&iE$_Q;!3'U$g05JASNK!&-T>!5+H/7Z!&[e&NLO3Q!5%p6!#G=%!,,2$W!zJ+rfS!s:-3SNMeQNM!sS'dp+!1RK$!sS'W!s:-3SNNeQNN!sS'cp!0,2%!sS'V!s:-3SNOeQN!6Xq&!,,%$Z!sS-X!s:-3SNPeQNP!sS'Yp!-Nv%!sS'\!s:-3SNQeQNQ!sS'Rp!-Ug%!sS-!s:+3SNReQNR!6&[5!/{`$2SNSO!6&[,NS!sp$!6&['!&dH%!sG&I`!'nc-Ie!#E'0!6&&Sg!$]q$NTQ7!5{B+NTO!6&&3i!-$H+!tA3!6P$,iffO2SNU!#>t$V!s{0VO!6&36IpO1O!6&3@In!$sr,NW!s{0WO2SNX!6Ot8lfiO!6N2%NY!s\%!t59Ip!t/%!vr&p!6Oq1Is!sE$!s^29;Q!s|'!tZ&YO!6O`3I!%://!sf1!6&QQJPO!6%c&SNZ!tG0ZO!6&H9JU!sZ+!tQ8!6&?&J!wp0J!wp3Ju!wf;sQJiO1SN[!t^0[O!6%q6w!$,x%!tX8SQ9TQ9UQ9V!#Mq+!#S=3!/W0/!'v,,!0xi-N\O!0^s`!1lM%;Q4NO3SN]Q5f!+^y,!'u3B!'^$?vQ4LQN]!sr351!+'O[_Q2!#:>%!v{$!w9$UQ26!&tf$O2f!/<4D>ufvfyfRp+05i!'sw/F!s+$G!s+$!6-S~!6-S\!'tfG!#;2$n200212A!#<_$21100!#<m$i3@2b!#;g$@!s]$A!#;J>!5F07Q4VQ!5EuD!5C[6ei3A2Hz!tu$A!#=%%fNfRO2Q!#<z@:}Q!#<f$1!#<fAS!#:5,O!s:-3SN^eQN!,C'0T!#=;0!s:+3SN_eQN_!#<f/U!sS-R!s:-3SN`eQN`!#<f/V!sS-T!s:-3SNaeQNa!#<f/W!#=;0!s:+3SNbeQNb!#<f/X!sS1!s:+3SNceQNc!#<f5Y!#<f&d!#<f/d!#<f0!-gw%!sG&EY!#<f-Fn!#<fac!#<f%e!#67/e!#<f4e!#<fDH!#t?$Nf!sr0f!#<]8k!#<]CHm!#<]-g!s{0g!s{3!sX%o!#<T%h!#<T?k!#<T/k!#<T1NU!#<T:h!tQ0h!tQ%NX!sN1!#<<QI{!#<<,!6D7/Ni!#<<;K!#<<IL!#<</L!#<<2Q!#<<=BO1SN!6D{/N!6D{3sQJb!#<5sN\!#<5-!#<2a!/}S%hO2SNkQ5!4h/,!#</_!0+r$Nk!#</l8ZQBa!#;kHqfu!#;k$f!#;k~!#;k~!#;k:!#;6T2k!#;6Z!#;0+!#=#;p!#<y,!s+$>!&fHIS!&M=%!=sh4!u-':|!5XO+Mf!<+F%!5WCrR!&Y_'!=tB?f!-Tt$O!&Y_;!=t@8fPO!&g-;!=t>Qei3B3A!6cW$3B!s+%i3C3GP!#YN$Ci3D3GS!s3%Di3E3R!s@&Ei3F3R!s@&!{h$3C!sL%!sE%!s>%i3G4GOT!{L$3Gi3H4GOT!{H$3Hi3I2G!sf%!|>%>i3J2G!#W]$!|J%>!sD,3Ji3K4Hdc!|L$3Ki3L5Hcod!#Xy$Li3M2H!tI%Mi3N3Eb!sn%Ni3O3E!#Cc%Oi3P3Eb!tB%Pi3Q4Elen!s4$Qi3R3Hl!#\-$Ri3S3!6b/%3Si3T2!6b\$3Ti3U2!#]#%Ui3V2!6bd$3Vi3W2!6cY$3Wi3X3!6cU%3Xg05J`!7ca%nO1O1g05L2!s4'!;\sI5!&6_%5!:Y985!:Y9`52!zl+!:Y9E!7Y=$!zt@!:Y9>5!:Y9>55!z|TY3_H0pB013Yi3Z3Cfd!s3$Z!#_F6!~;%!sc$!#_l$h!sLCi3[3Cfc!sy$[!sS?!z|%\5C59!#4l%\!s;']!s;$4!s;$]!s;'^4C19!zF%^i3_4C16!s]%_i3`4C18!s4%`i3a4C17!sP%ai3b4C176!s4$b!sx,3\i3c5C5888!s5$!{+%ci3d4Wlb!zm%di3e3Ww!s3%ei3f3P27!uO$fi3g3P26!s3$g!#cqDh3P25!sS$!v^Fi3P2!#eV$i!sSEj3P23!sS$j!tUEk3P2!#OC$k!sSEl3P21!sS$l!sSEm3P2!yj%m!sSEn3P19!sS$n!sSEo3P18!sS$o!sSEp2P!t#%p!vXEq2P!v&%q!sREr2P!tR%r!{8Es2UW!yH$si3t3UPV!s3$ti3u3U!#6m%ui3v2U!#7J$vi3w4UPV!zn%wi3x4UHD!s4%xi3y2UO!s2$yi3z4UPB!#7J$zi3{4UST!z{%{i3|4UST!sB%|i3}3US!s3%}i3~3US!sN%~i403MZmpB2140i411T!s1$1i423MH!s>%2!s9'33MP!s9%3!s9'43MW!s9%4!s9'53_H!w:$45i463HGR!s3$6i473_H!vT$47!w$D483_H!|j$48!sSE93_H!}2$49!sSE:3_H!}2$4:!sSC!sF+0!ss;;3_H!}R$4;!sSE<3_H!}R$4<!sSE=3_H!zN$4=!sSE>3_H!}R$4>!uJCpB013Y!sLG!#8&@!{C$4?3Hfl!xi$?i4@4RODP!s4$@i4A4RODS!s4$A!s:%!s2%i4B3HIN!t|$Bi4C4HOUT!s4$C!u_ED5Hstrm!sU$D!xZEE3HPB!sS$E!sSEF3HHD!sS$F!sSEG3HPV!sS$G!sSEH2HW!sR$H!sREI2HS!sR$I!sREJ3Hsp!sS$J!sS=i4K2RF!wB$Ki4L2Ch!s2$Li4M2Cp!s2$Mi4N2Cw!s2$Ni4O3Hol!s}$Oi4P3Hao!s3$P!weEQ4Eout!sT$Q!sTER3Ein!sS$R!ubES2Lh!sR$S!sRET2L!v5%T!sREU2Lw!sR$U!{TEV4HGO!#5y$Vi4W3HR!s3%Wi4X2HC!sm$X!s+$<i4Y2MF!s2$!|{H!~D-!sL?!~=Di4Z3HR!tY%!#CHC!wiCp!#320!sL>!#32,!x]<[2Zs!tf$[!sxG4L!v/HM!sLHN!xJC!v{%i4\2MP!s2$\!w/E]2M!}`%]!tRG!#6rDi4^3Hpb!sy$^!syG!#HKE4_3Har!sy$_!sSE`3Hsc!sS$`!sS'1!{s<a4El!5TM$4ai4b3Eh!s3%b!xxEc3Ew!sS%c!sS=i4d3HS!#;v$di4e3HRZ!s3$e!t/Ef2H!#8E$f!u>+0!u>;g3HB!#<W$gi4h3HB!#<7$hi4i5Hne!v\&ii4j3H!#M1$4ji4k3H!#LC$4ki4l3Hlz!s3$li4m3Hse!s3$mi4n4Hsn!u:%ni4o4Hsn!ts$4oi4p3Hlk!s3$pi4q4Hms!sA%qi4r4Hst!tG%ri4s3Hm!#76$si4t3Q1!sN%ti4u3HRG!s3$ui4v3HDI!s3$vi4w1!#47$wpB012Ci4x2m!uO%xi4y4reg!wG%yo").
Qed.

End Walk.
End FXG.
