(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), the match tally block,
   part 3 of 3: the last two far branches, then dist_blk_near / dist_blk_far / dist_blk by the branch tests. *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import DeflFast6u_2 DeflFast6u_2b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import DeflFast6u_2d DeflFast6u_2e DeflFast6u_2f.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3, text-local per     ;               for                every Section proof pinned by its suggested Proof using *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import L1SymSplitE1.   (*      split:       's helper                            , placed in       *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflFast6u_2c () := KReplay.lz_vm "#%u@C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6U9DeflKit6u2DI!so_!tp$Fast6u_M=DFAST_FRAME6u!s}l:!s}'!szm15HREGS!x325Logic2eq00C8!x'UPropExec4getrK!yYD!zn>1Z!zg/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC!{$r?ds_match_length!wE83and00C56Stdlib6ZArith6BinInt1Z2le!vV@1!u's;ds_strstart!td<3mul!tGs9ds_w_size!t$s>!wN+!uLA2l!uh>po!y6t<ds_lookahead!x6xym_nex!uL>add!w4wlit_buf!x;w:!uN&en!u0tA!y>$x_lazy!yG%I!}1?0!tNf6ZIface7arr_get!#40vdyn_ltree_fc!t-{d!t-]!#;J87fdist_D!zx=sub!#8BX7BitsLib2BR!t}_6Segs6u8s6u_segs!sr_!#@,,Fd!sojRZ!#7Gwind!#5_t7ds_prev!s~w!#6Zv7!#;j$m!#8_vhash_size!#C39x00I!#C3T6CatSim6msteps!#Cvamkst!|If7s6u_rom!#3;j27dist_p!#44l8!#44$st!#Ll;4bool00!#48X9!#ET$Tac6reg_inK!t5<list!#GJ3!sF31K!tuA2!#6/`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!}@f9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#M17notK!#VvB2!v2`5cell!xUc8p!#;^%!t{<3na!}u?!sE$1!#D}qlen!uNb6p!#=+$!sldhea!z5[Z!#3=&z!#3=k6p!#=S$!t_a9zsl_input!#9ecBlkApi6u:zsl_outA!#[?`!#D3+6RZmisc!ssi3CST!ual5rod!u\k3GDo!#3F75proj1!t3_:TreesRod6uAtrees_rod_clear!#`'e!v'';got6u!s}%!u?=2!~~m3arr!#F:r8cs!{u&!#Nq:6of_natC!#7x;!#^d$!tgs:cs_out_!#J~u<cs_avai!}l$!x$86eq_in!#O:i<region_facts!#4ma6zp!#CS]!sl'5zp_i!#9]Z!|j'@!#?~$!|i$apart!}hj3!#j_a!sq-9trod_ok6u!#NT7!#hu$0I4!{`&9micromega:ZM!s1';!{u%!tS$!#p^=!#IA$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Ns=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#q#72eq!#PUC1!t:A=!t:0C!zh<4find!v^E!w%F7!#Xy8or!#TGZ!#4I'5tr_lo!skfhi!skb8tr_sdesc!snV3D6S@DeflSlow6_1_free6wf_lbs!#3n?3!sD@!|UF5!t|e2!t|$4hide!ssk6hidden!#='h9dsh_flush!svi8!#;T%i!|H6;ZifyClasses;rew_iff_rev!#?a2Peano2lt!siB5mkrelI!#QL?!#z834Znat5Nat2Z6inj_lt!#6%H5!#C~;3fs!#As,5Lists7ListDef3n!#{}3!#4=,prod!~BX!y,+!#HQ%!y,$3ZRFK!t:A1!u;=snd!$$5@;bv_unsigned!#JYk6zrh_S8!#HB<modulo!t>r1!svl9zrh_strm!syv8!syl7zrh_PB!trm5zrh_O!tnqHD2!ugrV2!ugqI!zEqHD!svqPV!ueqW!}L<4lxor!$1M?3!#=}nwsz!uP_4DS6u<ds6u_sym_bu!$6'Y!#eI%4cell!t^d=!t^+next!uUne!#T\`!st$@!st$!$39-!uej!$6V&!suc>!su$!$3B^!sv1A!ug-!#Zd[!sy1C!sy&!$0]-!#?PH1!#Z$78!#Z$$_!#^7s!$020dl!t-{d!t-z=ds_bl_!$2@y!t+/!u2u;!t+%coun!$5Rs!$+k%p!s~s8ds_depth!#Dz;4andb!$4h<leb!#N8D4!sf<9mod_smal!wTg!#gw%5wrap8!#8eX9BitsModel:!sl$_mod'!#3E^!w4$!$+B&5fd_!#F~W!u`:6wrap16!swr3!#zdY!$KF,6szwr!zlX!vW=hi!#Jw<shiftr!zd=div!sC<=mod_pos_b!#\w;3and01!sh<7div_pos!sG<Bdiv_lt_upper!t6%!wzf!#Z,$TabA!#;+$_code!t+l!#670!t0/a!u2o?dist!u0~;!t-,a!{=Y7RomRead9tab_cell!#R?<3eqb!{Zd!#I,&8!#w/$ok!#Y/A7!#Yr%!sMB9and_morph!sOB6eq!su%!#@F6!#[&$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#\$Dapp!#[a=9is_nonneg!sp69SatDivModCZ_mod!sP&!sW'!xY;>pow_pos!sNC:pow!tKJdiv!tK2!zn`B!#`J%clear!#tz$!#lLE6!sJ6!#s>:2!#G%C5Psatz!s{8!sO85!sOK7!sOK2!uFN!#YI_!#dc,!w2$_ij!#<5YFillWinMem5!#yx$!#b1i:zr_!#}K$s!#~];sym!#Cr=t!#D7<6ltb_ge!sF<8leb_spec!#do;8BoolSpec00!tm89False_!#x34!$,m%!sE$00K!#f;96Forall02I!#V-X!#@k$8sidecond!#r+Z!sn+c_deno!$%&Y!$H;+3mkE!#g-<app!t/c6NoVa!$?<W!#[I73dfF!ujdF0'K!x4i5K!#Fib4e!#|G$!sni3!uNj1K!$we?5Instr;branch_!v$&!sXS1!ujj8!snj=!snj1!wJj!x:a6!#7Q$!w+l;!snj9!snj>!z-T6!tHj4!snj:!snj<!#i8_<cell_read_at!$^H^3rdn!$QWC1!%+E:?!s<26BvBase=bytes_le_to_Z!#VVc2ed!#CVM3!#T`<add_0_r!#G7E7!#A%@!$#XE!#E`%4!#^f=3Pol01!v=Y!$?a+!#TS-r!$Q\\!sv'>tr_!sy-!#@~\Aux=lxor_m1_mod64!#LGYTreeMem8pb!uU$4!uVc!#Uq+!vLf<tr_!sw+!{Od<!#_#$!#dI$!#e7D6!#I'<opp!#G9B1!#FI_9scs!#FJh=!t^%_o!$2f$!stb7pins_okI!#7Lh0!#4kdv!uJd8vb_goal!$gIf;LmatchModel8wb_range!s~sp!s~'!v[c3vf1!v\df!v\'!yqcrg!so$!#PY_!#Cg&!#PW`7flat_ok!sk`6sok_ok!#=rJ>Riscv!sE+8store!tR\!vu,>symex_!su'!#U=2!$>G%e!$=]E!#W-<6to_na!#4Yc8!xp&!yad;!uj&!#irY!#p=714dfCu!#KD_9sym!%EB%1!{Lasentry00K!slg!tZa!uK-!}'a3run!xgd!uH$!t]%!%6X=N00!$Bh@5bv_eq!#3J`regs!#3Jd_reg!#6Ydchang!$x#Z!sn-sr_pi!${;Z!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#C&^!v-+_log!#PsU7CatExec6wbytes!#PSRZ_to_le_!sc&!#gC6eq_rect!$5hg!#@P-2p!%<HV!#d%75dfF_2!stp3!#nph>DI_st!$?g^!#|r?<set!$@lg!#pr,!u$%pb!tzs?set!%'R/!$0&k7arr_s!%FUt>ds!u#b!v~=fcK!t|r7tree_id!%+Pg!%4T+4toff!sxp5tsize!}dk6addm16!suk8sx!sw&!wer;set!$Atz!xi%!yi~2!{bi?!{b%!%W3{=se!t+-!$nx9x!$#tj7DI_eqs!#3}s@set!%RMb!t/Il!%SVr5fdi!v/u6d!#a1$!$5N7f_equal2!#QN;?!$?i$_!$>I$w2!uck19HREGS_via!$PX;tra!#GOa6s!%ZP$!#I'a:!%Ip$_sub!x[l8ins_co!#Sdl2>!sx'_!y^$".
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

(*      split (             , G02 with       ; statements unchanged): the df_run below is opened by       's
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
Local Ltac t_dfd HRT str ms :=
  solve [nf; eapply (dist_code_read R6u s6u_segs _ trod_ok6u HRT (256 + (str - ms + -1) mod 2 ^ 16 / 2 ^ 7));
         first [reflexivity | cbn [tr_dist_code R6u]; lia]].
(* one tagged goal (L1SymSplitE1's tags: 0 = scs, 3 = fb, 4 = rg): closed, or close1 fails and `try` leaves it as it was *)
Local Ltac close1 HRT str ms A15 GP2 GS2 RP2 RS2 :=
  lazymatch goal with
  | |- l1sx_todo 0%nat ?G => change G;
      first [ lazymatch goal with |- exists _, _ => first [ t_dfd HRT str ms | s_rod | s_read ] end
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
(*      (             ): st_peel's f_equal2 chain alone, its leaves left as goals (st_close = cbn; dsred; this; then
   st_leaf on each leaf, which is what st_peel does at each level) *)
Local Ltac st_peel_open :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel_open | idtac]
  end.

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
(*      (             ): df_run with symex left open (L1SymSplitE1's l1sx_open) *)
Local Ltac df_run_open dirs str ml sn ms lk mlz X :=
  run_gen_open HPINST 150%nat dirs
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

Lemma dist_far_b : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 ->
  ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  fdist_D X < 32768 -> 256 <= fdist_D X ->
  ds_match_length X <= ds_max_lazy_match X -> ds_lookahead X - ds_match_length X < 3 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m s6u_rom) (mkst R (dist_pc X) M s6u_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  ltac2:(KReplay.run1z (kr_t_DeflFast6u_2c ()) [] "#?4`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&!sX$@O1S1AO1S1BpB1000S1CQ1Cg003nS1Dg005NS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006WS1Fg007nS1Gf2f1f0O<g009BS1H!s]%5flush!sW$f4O4g00:QS1I!tm%:kS1Jf5g00;lS1KQ!uw$<OS1L!ue$!v2$MO1S1Ng00<mS1Og00=IS1PQ15Q1NO2dO3O2g00=lS1Qg00?0S1Rf2O1O1O3g00@PS1Sg00@kS1TQ1LQ11!ve+UQ1Rf3O1O2Q1T!s2&Q!tI&1Q!vp%V!sQ%WO2O2Q1SQ1Tg00AGS1Xg00AeS1Yf4!sh+!s2$g00CAS1Z!sp'!t;&[g00C^S1\!v_$O1O2S1]!s|,Q!sw$E8S1^f5O1!uJ$FWS1_Q!s7%g00G3S1`Q1[!t#$!xb$aO2S1b!sk/Rf6!sR%PS1cf6!th+!s2$Q!t?'!t<&HmS1df7!sK&g00JIS1eQ1df8O1Q1UO2Q1ZQ1Ug00JfS1f!u0+!u'1LES1gf9!sm%_Q!s2%Q!ty,!vl%!zr$hO1S1iO1S1jO2S1k!sq3M`S1lf:!sq+!s2$!sq-1!s%-!vv&mO1S1nO1S1oO1S1pO2S1qO2!v_$OBS1r!t-+f0O2S1sQ1_f0!st'2!sz1!|0$t!yS$!s$&S1u!ts3O`S1vQ1rg00Q2S1wf=O1f1O3S1x!u,&x!un'!s%>!yt$yO1S1zO1S1{!tC1|O1S1}O1S1~O2O2!}`%i201ipB1120Q!uN&!uD4nO1S20!sk$2!wp1Q!u''RRS22f>!u'&23!u'%23Q!t:/!t5'_g00T2S24f=!|'&|O1S25!y]&LQ!u5$26Q24f>!|Y-?O1Q1lf?!x9&g00UCS27Q1cf@O1Q1Rf@!sA%UO2f@Q!#3wGQ1FQ1GfCfBfAO<Q!~6$U`S28g00VaS29!w=41!w@71!s/1!ya+2:O1S2;O1S2<!wT02=O1S2>!s:/O1S2?!t=71Q!sO5@!tf:1Q2=!sR1O1S2Ag00W!uy>O6S2B!vF1!}]$!}U'!t;$7O1S2CO2S2DfCfBO;!vL%Y6S2!w0NDfCg00Z?S2FfBO1g00[YS2G!s2&]1S2H!s2&^IS2IfBO1O?!z/$I!z_$\fBO1Q!#5I+3!sB+g00_aS2J!sG$2J!sG-!s`%f!s`%!#3y'3O2!~2&a>S2KQ1>Q1>Q2KQ1C!s%$Sg00aXS2LQ29g00b[S2Mp,2fxfHQ1KQ1<!wI11!xw:1!#6W$2NO1S2O!wb3!wh'PQ1OO3S2QfFg00c\S2RO5Q!t?'1g00dgS2SfEO1f0Q2RO5!up&!wANGf0g00f8S2TfEO1!{U$Q!#<B61O4S2U!vw'=Q1Jf1!ui$5Q1N!tw&VO2S2WQ1QQ!#8,$E!#8,%!wY/!s`1!#3V$4O1S2XO1!sm&YO2S2Z!sm$g!tc$!se?2Q!|^%[O1S2\!sh&]O2S2^!sh$R!sh,6Q15O1S2_Q1Ig00gJS2`g00gjS2a!u}$i1S2bQ2_Q2VQ!s/&Y!s/']!s/&!tH+2;!u#+c!sB312Q1mO1S2d!sJ+e!sJ4n!sB+f!sB49O1S2g!sE&h!sE4t!sa&g00iQS2iQ2_O1S2jO3!s$1S2k!{3$j1S2lO3S2m!vc,3f1O2S2nQ1JfJf1O2O3!#8M&11rpB11!#8#$!s$'i221MpB012!s3$31R!s3$3O2f0Q28Q29Q2?Q2@Q2AQ!#3?32DfEfD!~}$Q!~xOGfFQ2F!y_$2G!s,%H!s,%I!xF$!~d1E!~d:Q2J!s[%!~_7E!~_7!tvSHfGQ2FfF!tv%!s,$H!s,%IfF!tv4F!tv>F!tv;F!tv5Q!#4P6Q2L!wR$!#3,%LQ2QfJQ!#3A0Q2SfI!#3<]Kf0Q2TfI!#37&!~w/!~_/I!~_8!~:+I!~:3!}j+!s@'2_Q!zr+!zi%N!zi/!zd5!z_'!zZ/!uONJfIQ2FfH!x6%!s,$H!s,%IfH!x64I!x6>I!x6;I!x66!s{/J!s{>J!s{;J!s{3!y1GPQ2QfN!y16M!y1^O!y1%M!y1CM!y1AM!y1<M!y1<R!#5$$o!y4P!w>+L!w>>M!w>;M!w>4!s]/N!s];N!s]1!wsGTQ2QfR!ws6Q!ws^S!ws%Q!wsCQ!wsAQ!ws<Q!ws<V!}~T!vu+P!vu;Q!vu1g00jQ!#:6CSfRf=!#I]&kVS2p!sY/fS!sR'fRO8!sK%laS2qQ29!sB%fRO4!s>%mkS2rfRO1!s5%oBS2s!sM'p!sM+10KS2t!tY+fS!vW$g011RS2u!sz%g012VS2v!vr%2ufSg013^S2wp,1pO1Q2DO3Q1=g014kS2x!uy$!sw'0O1g015DS2yQ1AO1S2zO3O1S2{Q!sP'fUf1O1Q!s?%!#>4&41x!wN$4!wN/!#;Q%!v21T!v2+S!v2$Q!v,%!s=$fS!u^$Q2rfS!v$$Q!u{%T!sV&!sC%!uv-T!u[+!sf$Q!ul-TQ!ug3Q!u;/V!u;4!u65!|iGYQ2QfW!|i6V!|i^X!|i%V!|iCV!|iAV!|i<V!|i<[!#;iT!xN1V!xN+U!xN/W!xN$V!xN+V!xN/W!sV$V!xN5W!x=+W!xN3W!xNAY!xNG!tl+X!tl$W!tl+W!tl/X!tl$W!tl5X!t[+X!tl3X!tlAZ!tlD!z:G]Q2Qf[!z:6Z!z:^\!z:%Z!z:CZ!z:AZ!z:<Z!z:<_!z:U!x+$Z!x+$Y!x++Z!x+/[!x+$Z!x+5[!ws+[!x+3[!x+A]!x+E!tW%[!tW/\!tW$[!tW5\!tF+\!tW3\!tWA^!tWB!y[GaQ2Qf_!y[6^!y[^`!y[%^!y[C^!y[A^!y[<^!y[<c!y[Urf]!wo/_!wo$^!wo5_!w^+_!wo3_!woAa!woC!tK+`!tK$_!tK5`!t:+`!tK3`!tKAb!tK@!y:GeQ2Qfc!y:6b!y:^d!y:%b!y:Cb!y:Ab!y:<b!y:<g!y:U!wc$b!wc$a!wc5c!wR+c!wc3c!wcAe!wcA!t62d!s}+d!t63d!t6Af!t6>!xqGiQ2Qfg!xq6f!xq^h!xq%f!xqCf!xqAf!xq<f!xq<k!xqU!wN-f!w=+g!wN3g!wNAi!wN?!sh%h!sy3h!syAj!sy<!xGGmQ2Qfk!xG6j!xG^l!xG%j!xGCj!xGAj!xG<j!xG<o!xGUufj!w93k!w9Am!w9=!sf%l!sfAn!sf:!wwGqQ2Qfo!ww6n!ww^p!ww%n!wwCn!wwAn!ww<n!ww<s!wwWn!v~Aq!v~:fV!#``OqfpQ2FfoO1Q2G!s,%H!s,%Ifo!#``%g015fS2|Q29fqg016iS2}!ti&1LQ13O1g0181S2~g018PS3!#Sj$8oS31Q1rQ2Ffp!#y]$v!s5/O7!wN$!s~+:AS32!s~'[Q2~Q2~Q3!#|4$33Q!sr&G!sr1G!sr9;GS34!sr,!se,H!se1H!se-g01<MS35!sj'=XS36!sj%!v[&1SQ2I!sX$6!sV%>^S37!sV$!sH$!sD'!#Wq%?gS38!sA23!sA%A;S39!wmMrfq!sg'<g01BHS3:!sK$!vk&!u~&!uF&!sQ'5!y|/!}/GvQ2Qft!}/6s!}/^u!}/%s!}/Cs!}/As!}/<s!}/<x!}/U!yX$sQ!{G3!zI'!y]'Ffr!{81r!zD3tQ!{3/!z~/s!z~1s!s`6!zy:!s`0H!s`/!zt%tQ!zo8s!zo&Q!zj%t!zO+s!zj&Q38!s<2!w-$!z`Ouft!sb'<Q!z[-s!z[%!s,$!u$$!sL'!z[1!us+u!vU<t!vU1t!vU3u!vU<!s`0H!s`/!vU%u!vU9t!vU1u!v?+t!vU-!s<1!vUTvfu!sb'!vU0t!vU%!s,$!u$$!sL'5!~0QzQ2Qfx!~06w!~0^y!~0%w!~0Cw!~0Aw!~0<w!~0<|!~0Zw!ym<v!ym1v!ym3x!ym<w!ym1w!ym3x!ym9w!ym1x!yW+w!ym-!s<1!ymTyfx!sb'!ym0w!ym%!s,$!u$$!sL'5!}B7y!uq<x!uq1x!uq3y!uq9x!uq1y!u[+x!uq-!s<1!uqTzfy!sb'!uq0x!uq%!s,$!u$$!sL'5!|^O~Q2Qf|!|^6{!|^^}!|^%{!|^C{!|^A{!|^<{!|^;p+01A!|aZ{!y4<z!y41z!y43|!y49{!y41|!xv+{!y4-!s<1!y4T}f|!sb'!y40{!y4%!s,$H!s,%!sL%5!{}/!u5%}!u59|!u51}!tw+|!u5-!s<1!u5T~f}!sb'!u50|!u5%!s,$H!s,%!sL%5!{ALp+01CQ2Q!y%$!{G5p+01@!{J]p+01B!{M$!so&!{P@!sJ&!{S>!sl'!{V8!sC/!{Y8E!{YT!xh$!s~$!xk9~!xk0!vb$!xX'!t\'!xq&!sB8!xwS!vm$!wp&!sk+!y$/!v`'2G!s0+H!s0+!sX+5!{A-!u-'B!tj/A!u-1!sB4!u-WC!sp$!sk-!u-3A!u-+A!u-+A!u-+A!u-'!{:JG!{:&E!{:9D!{:aF!{:+D!{:FD!{:DD!{:?D!{:?I!{:U!xa'D!xE/C!xa1E!sB/D!xaZF!wG&!sk+!xa3D!xa+D!xa+D!xa+D!xa+!te+F!te/E!teZ!tj%!sk-!te3E!te+E!te+E!te+E!te%!zFJK!zF&I!zF9H!zFaJ!zF+H!zFFH!zFDH!zF?H!zF?M!zFU!x@$H!x@/G!x@Z!{p%!sk&H!x@6H!x@+H!x@+H!x@+H!x@&!tGUK!tL$!sm&I!tG6I!tG+I!tG+I!tG+IO1O5!y_JO!y_&M!y_9L!y_aN!y_+L!y_FL!y_DL!y_?L!y_?Q!y_U!wzQM!tQ$!wH&K!ud&g01CRS3;!sG$O1Q1S!sz&!s6+Q2tg01DaS3<!t1@!t#&LO1O!{G$N!si%!v%$2u!x0&7!sW'O2S3=Q1FO!#fh2p+01O!#vA@!z$1M!z$+M!z$+M!z$+M!z$NS!z$&Q!z$9P!z$aR!z$+P!z$FP!z$DP!z$?P!z$?U!z$Q!sN%f0Q!y<%O!y<2P!y<'Q!y7IO!y7'!w2$P!y7/PQ!y&=R!#|EB!t`,Q!t`RP!t`'!vY$Q!t`/Q!t`>S!#xG>!zb1Q!zb+Q!zb+Q!zb+Q!zbNW!zb&U!zb9T!zbaV!zb+T!zbFT!zbDT!zb?T!zb?Y!zbY!xs,S!xsRS!xs'U!tj%!xs-T!xs>V!#~<B!tNKT!tN'V!tS$!tN/U!tN>W!#zV<!zA1U!zA+U!zA+U!zA+U!zAN[!zA&Y!zA9X!zAaZ!zA+X!zAFX!zADX!zA?X!zA?]!#5}Y!xaLV!xa'X!x8$!xa/X!xa>Z!$$9A!wb%!sf=[!$$9:!yG1Y!yG+Y!yG+Y!yG+Y!yGN_!yG&]!yG9\!yGa^!yG+\!yGF\!yGD\!yG?\!yG?a!yG[!wy$[!wy>^!wyI\!wy+\!wy+\!wy+\O1O5g01Ekg01FFS3>!t%$O1g01G_S3?!s5&f>O3Q!sC/I4S3@!s8&_O1Q!sP%_O1f?O3!s4-!#3y2_!t]+_!t]+_!t]+_!yX$!w+&r!#y_'p+01`!#e#$]!wL,!sF+G!sF-!$_E6!#ek&!sM,!$Zz/SQ1Ig01IOS3Ag01J]S3!#Z9&`O1O1Q!s5%!sW&1S3C!t'/1eg01L6S3Dg01LVS3EQ1rg01M6S3F!sm/O2O1S3Gg01NQS3H!sA/S3IO2Q1eQ3DQ!sf$Q!sa%!tA'O2S3JO1S3KQ!s_%!s?/L!t\&TQ1XQ!so%TQ3KQ3G!z#/!}MJf!}M&d!}M9c!}Mae!}M+c!}MFc!}MDc!}M?c!}M?h!#MoS!zP5b!zPBc!zPIc!zP9Q3AQ!zF+!uB$Q!z73!yE3!uk+!z$$MQ!y{+!s<$S3NO2Q!yE2N!yE,M!yE0!uH8d!uHId!uHFd!uHKd!uH,O!uH,!s<$S3P!uH5P!uH,O!{eTj!{e&h!{e9g!{eai!{e+g!{eFg!{eDg!{e?g!{e?l!{ea!uD$f!x{Ig!x{Fg!x{Kg!x{,Q!x{,!s<$S3R!x{5R!x{,Q!{C>!tw$h!twFh!twKh!tw,S!tw,!s<$S3T!tw5T!tw,S!zrRn!zr&l!zr9k!zram!zr+k!zrFk!zrDk!zr?k!zr>20!zra!xR$j!xRFk!xRKk!xR,U!xR,!s<$S3V!xR5V!xR,U!zI2!tN/l!tNKl!tN,W!tN,!s<$S3X!tN5X!tN,W!yxO22!yx%20!yx9o!yx`21!yx+o!yxFo!yxDo!yx?o!yx?4!yxW!x%/n!x%Ko!x%,Y!x%,!s<$S3Z!x%5Z!x%,YO!#4r1!t/7!%Fv$!t/%[!t/+!%G4%3\!t/5\!t/,[!y0N6!y0&4!y0823!y0a5!y0'23!y0E23!y0C!sl$!y0;!sC+!y088!#4&Y!wb82!wb'!w_,!s9&!w\3!sE'!tj%!wh+!sx4!sF&!s&$2!sf64!sfB4!sf,!xgJ:!xg&8!xg97!xga9!xg+7!xgF7!xgD7!xg?7!xg?<!xgU!wA16!wAB7!wA,g01OnS3]!#:S,F!w&$!sg%r!$9&$!wD&!$Mr9f0!$Me'!vg$!t&$7i251z!tr$5ftQ1]fEO6!st,9!$Nh<1]!su0!tX$O7Q!tr0G!t7+!tr0;!$D\1!th,!sW$:!sq%!tc&q!#Dv+fB!tj/:!$EJ2!sN+!st09!tg7H!t6+!tg0<!$<b1!tg,!sW$;!tg0n!#>k+f?!tg/;!$=P2!sN+!st0!u]&g01PJ!{iC!%L:'ra!{v/,2HH!{j%!~7&F!sD$!yj$!sN&!%[\-oO1S3^O1S3_O2S3`O2S3aO2S3b!si-Xp,1SO2S3c!s5$ep,1S!%TI;!%TO%XO1S3dO1S3e!#9=$!$jU$!s$&S3gO2S3hQ!t@%iO2S3j!t@'_Q1X!y{+O2S3k!tE%!z7-]O2S3l!sd$O2S3m!t{/!xr+O2S3n!sa&!y-,!sa$o!sa+p!sa14!sa,q!sa'!x$+ZQ1[!#D=,!sf$r!sp+s!sp0!$b%&O2S3t!u6'!$b=,2S3u!ut&vO2S3w!tV16!sd,x!tV'6!},-!w='2d!vo'yO1S3zO2S3{!ta+|!s{/g01Q]S3!$AF$!{N%!s~%!s8'Q3LO2!sb+~!s_/RcS40!s_-_Q1eQ!s8+!|Q&3CO2S41!sj,4!s'$3O2S44O2S45O2S46O2S47O2S48O2S49!#9y$3bQ49!#9DIB!#9D%@!#9D8?!#9D`A!#9D'?!#9DE?!#9DC?!#9D>?!#9D>D!$'UT!vd$1SQ3jQ48!vmJF!vm&D!vm9C!vmaE!vm+C!vmFC!vmDC!vm?C!vm?H!vmU!vd$1SQ3mQ47!vmJJ!vm&H!vm9G!vmaI!vm+G!vmFG!vmDG!vm?G!vm?L!vmU!vd$1SQ3pQ46!vmJN!vm&L!vm9K!vmaM!vm+K!vmFK!vmDK!vm?K!vm?P!vmU!vd$1SQ3sQ4!#vGI2R!vm&P!vm9O!vmaQ!vm+O!vmFO!vmDO!vm?O!vm?T!vmU!vd$1SQ3wQ44!vmJV!vm&T!vm9S!vmaU!vm+S!vmFS!vmDS!vm?S!vm?X!vmU!vd$1SQ3|Q43!vmJZ!vm&X!vm9W!vmaY!vm+W!vmFW!vmDW!vm?W!vm?\!vmU!vd$1SQ3~Q4!#S}J^!vm&\!vm9[!vma]!vm+[!vmF[!vmD[!vm?[!vm?`!vmU~Q42g01ShS4:g01U8S4;!#Nj%]p,1SQ3gg01VCS4<fnp+01bQ1Og01WTS4=p-0Q1rQ2ig01X0S4>O1g01X\S4?Q!s3&Y<S4@Q1rf1O2S4Ag01YZS4BQ1r!sE$Z8S4Cg01Z\S4D!s;'[GS4Eg01[fS4FQ4Fg01\FS4Gg01\fS4HQ!sQ&Q4EQ!sG$Q!sB$]JS4I!sB;nS4J!$#H$^YS4KQ1rQ1XO2S4Lg01_<S4Mg01_cS4N!sA$3O2S4OO4g01`FS4PO7S4Qg01`fS4R!t27f3O6S4SO7S4TQ2yQ4FO1Q4QO8g01aJ!sX,GO2S4Ug01alf0f2g01b^S4VQ2`g01c8S4WO2S4XQ1I!s9&Xf0f2O2Q4WO3dg01dD!u2%f1O3O4S4Yi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!xs$9i2:4__p!s4%:S4Z!xA&1SQ1s!wz%[!#Lk$!s3%\!yr-9!s+$:S4]f0Q3ip,1SfKO3i2;7__arith!t@$;i2<;liafast_de!td%<Q1OQ!yW-!yE$Q!yM&Q4AQ!y9&Q4C!w47Q!xs9Q4SQ!xq9Q!xl'dcS4^Q1rQ4OQ!xu%3gO2S4_O3S4`Q!xu$eFS4a!sJ$!y>%[O2S4bQ10Q3^O1O3S4cO4Q!y'%dO7S4e!x`,!tL>Q!t-$Q!t%&bQ1<O3S4f!sq&O8Q4UQ4Y!x5%!x%%!wx%!wp%!wh'g!wh+f1!#Qo$f0!u:&!#VD%4iO2S4j!sC&1!sC&k!#X>,;O1S4lO2S4mO2!x@7nf0Q3c!x@'!x5%!w~%O:!$Q`$eiS4oQ1TQ3hg01fCS4pQ4;O1O2Q!s>$g01gHS4q!s;$!#Y,$!sT$g!},&rO2!sQ'!si%hMS4s!si0Q1eQ!s9&!#UA0[O1S4tO1O1S4uO1S4vO2S4w!t4&!t%%O2Q4:Q!#4z'^!#Vr-Q4<fop+01_!zD%Q4ZQ!{'%v!sM+f<!un1g01iU!#8L%3HWFO2S4x!|5$T!#a5'!&:?,S4yQ1_!&/z-!wC$2!wQ$zO2S4{O2S4|!{m0!{p5g01jdS4}!yH$@Q1rf2O2S4~f1g01kBS50!z&$O4S51!|A[!#4}84O6S52!{6B!|W&g01k`S53!s4$!#6>$!&?]%2S54!|T&2CO2S55O3S56O3S57!{r$!|W+58O7!|TI!s`&!|FKi2=4__x!#;;$=!|T&59!w9,1Sf2!|W+1Zf1!ty$O2S5:!|^%5;!#[i&f1Q1Zf2!uB&<O2S5=Q!|R8=!|X&5>f0Q3t!xw-!yw+=O4!yw/i2>1H!s1$>!|r$!|&'uQ!|h2Q!|c&!#_@,Q1TQ2D!|h%5?!|h/uQ!|c34w!s_/!sT%O2g01lCS5@!tG-h!}''!&@--!#ci-!#cx-hO1S5A!}I$5BO1S5!#W$$!s$2S5DO2S5E!~>'!#dh:!#dq05AO1S5FO1S5G!s|7O1S5H!#ep%5I!~^&S5J!u?,2?!#3Z-2?Q4vO2S5K!#38/S5LO2S5Mf!#mj$mPS5NQ5MO1Q!v50uQ!u;%O!s7&5H!#ci-5P!vq&S5Q!sX,!tN-5K!wE5S5RO2S5Sf!s9$NQ5S!~X$n_!#iqd!#i'$!sN%O2S5TQ1T!s6'!wF$4O1S5UO2S5VO2p!#ZM$!#F}Pcp+02b!#oQ%a!$E>&!s0%H!s0+I!s0&!&&G$!#l~'c!%@=D!t,$!{L%v!s82!%5C,!ss%!%6$9!si4G!si>!%,08!si4H!si2!$}=&2c!$}=7!sT'!$}@/2c!sI$!sE-!$uU+!sB5!#Le$!$h7O2d!w'&!sk+!$m312b!ww+b!ww+b!ww+bO!%HYTp+02h!#N/%f!#N/8e!#N/`g!#N/'e!#N/Ee!#N/CeO1!#N/<!sC'!#N/7j!#N/S!z$+e!{`Id!{`4d!zu6f!{`?e!{`4e!si9!{`=e!{`4e!{`6f!{`<e!{`4f!{D/e!{`1!sB4!{`W!xH$f!sk-!{`3e!{`+e!{`+e!{`+eO!%I^:!t'$!w6?f!w64f!w66g!w6?f!w64f!w66g!w6<f!w64g!vr/f!w61!sB4!w6Wh!t`%!sk,!w63f!w6+f!w6+f!w6+fO!%J?Rp+02l!#3n%j!#3n8i!#3n`k!#3n'i!#3nEi!#3nCi!#3n>i!#3n>n!#3n\i!zi?h!zi4h!zi6j!zi?i!zi4i!zi6j!zi<i!zi4j!zM/i!zi1!sB4!ziWk!t`%!sk,!zi3i!zi+i!zi+i!zi+iO!%K;8!t%$!vI?j!vI4j!vI6k!vI<j!vI4k!v,/j!vI1!sB4!vIWl!t`%!sk,!vI3j!vI+j!vI+j!vI+jO!%KkPp+030!~2&n!~29m!~2ao!~2+m!~2Fm!~2Dm!~2?m!~2>32!~2]m!y|?l!y|4l!y|6n!y|<m!y|4n!y`/m!y|1!sB4!y|Wo!t`%!sk,!y|3m!y|+m!y|+m!y|+mO!%L[6!t#$!u\<n!u\4o!u@/n!u\1!sB4!u\V30!t`%!sk,!u\3n!u\+n!u\+n!u\+nO!%M&Q34!|X%32!|X831!|X`33!|X'31!|XE31!|XC!sl$!|X;!sC+!|X86!#o]T!y7&31!y7;30!y7332!xs-!t_$!y7,!sB5!y7W3!ws&!sk+!y72!vc$!y7$!s0%H!s0+!sX+!%M,533!tj/2!u-1!sB4!u-W4!sp$!sk-!u-32!u-+2!u-+2!u-+2O!%M,O38!{=&6!{=95!{=a7!{=+5!{=F5!{=D5!{=?5!{=?:!{=U!xa'5!xE/4!xa16!sB/5!xaZ7!wG&!sk+!xa35!xa+5!xa+5!xa+5O!%M,237!te/6!teZ!sp%!sk-!te36!te+6!te+6!te+6O!%M,M3<!zF&:!zF99!zFa;!zF+9!zFF9!zFD9!zF?9!zF?>!zFU!wN$9!x@/8!x@Z;!w$&I!v$,!x@19!x@+9!x@+9!x@+9O!%M,Y3<!tL$!sm&:!tG6:!tG+:!tG+:!tG+:!%0cL3@!y_&>!y_9=!y_a?!y_+=!y_F=!y_D=!y_?=!y_?B!y_U!wzQ>!tQ$!wH&<!ud'!yZ%>O!%Fj/!s6&!%80K!uP$!{=$?!sd%!uw$2u!w~%!%2M;3@!%LnM!tb$!yi%>!yi+>!yi+>!yiND!yi&B!yi9A!yiaC!yi+A!yiFA!yiDA!yi?A!yi?F!yiQ!sN%f!%Ln%3@!y&2A!y&R@!y&'!xY$A!y&/A!y&>C!%LnK3B!t`RA!t`'C!sd%!t`-B!t`>D!%LnK!t`$!zb%B!zb+B!zb+B!zbNH!zb&F!zb9E!zbaG!zb+E!zbFE!zbDE!zb?E!zb?J!zbY!xs,D!xsRD!xs'!ww$E!xs/E!xs>G!%Lni!v+$!tN$!wO$F!tN/F!tN>H!%LnI3F!zA+F!zA+F!zA+F!zANL!zA&J!zA9I!zAaK!zA+I!zAFI!zADI!zA?I!zA?N!#5}Y!xaLG!xa'!s4$H!xa/I!xa>K!%LnD3J!sf>L!%GsG3J!yG+J!yG+J!yG+J!yGNP!yG&N!yG9M!yGaO!yG+M!yGFM!yGDM!yG?M!yG?R!yG[!wy$L!wy>O!wyI!%g1'3!%g1'3!%g1'!u2$5g01ooS5W!w%C!$/L=Q33!$<0$g021>S5Xg021iS5YQ33!&ND%!s%/33O1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O!$l@$!$A[$8O1S5`O2S5ag022AS5bg022fS5cQ1rQ5YQ3DQ1_g023ES5d!tY$[Q4VQ!$Da&5eQ5_Q5`!s:&!sr%fO<!$Fm3!$=\%!$=W+!$<c?bg023gS5g!$<G%!s~%h!$;U%!$;S:Q5af0!$9f$O4i2?7!$H`%!s9$?O>Q2u!wH%g024NS5i!u=$rg024kS5jg025GS5k!s<%O2S5lQ33g025gQ1F!w|%2sp!x%1O6S5mg0273S5n!s`%Q1XQ1XO4S5oO4S5pO3g027SS5q!sF&5pO3!z6%1SQ1T!$&C'g0280S5rQ1<f0O2S5s!ws%5sQ3lO2O2S5tf4f1!'[J%2S5uO2i2@2Hx!{K$@!s+$4Q1=Q5t!{70!%iD1!sQ$!{7$!zXa5Z!$E3%5XQ5YQ5ZQ!yv+U!wz&vQ5bQ!yd1Q5d!s`$U!y_'UO2!y\&!yQfK!sy'S5wQ5gQ!yLFv!yL,!yA4Q!y<'Q5jQ5l!uZ$mQ!xH%xO3Q!xC,x!xC1!#zp'!x4/o!x4%yf6f1Q5u!#4K%!w~/y!w~0T!w~z[!w~1[!w~+2C!w~&z!w~:[Q2C!w~&!$DP${!x%l55!wvJz!wvO[!wv,|!wv0|!wv24!wv6!$Ak%}f8!wv;}!wv0V!wvz]!wv1]!|v,L!'Oh$5~!w~%60!w~:]Q5~!#7K&~!|~t5~O2S61!x-I60!x-O]!x-+62!x-/62!x-26!x-6{!x-$63f:!x-:63!x-0X!x-:g028ZQ1F!x,/!#8Y3p,2HLO8!st$rg029jS64p,1S!wa&5Q1XO3g02:J!sqL_!%0_'g02;Z!s^P!%,/,g02<m!u6PQ64!vq-!u6$6!u6'>@!tVQ!$J'+g02?Q!u;R!%-B+g02@`!u<U!$#m+O2S67!u<'B1!sqU2!sq08!sq'CB!sqK4o!uM&!%00/!t-$41!su$!u]$D!vCMTQ1[!%49,g02Ea!scR2!sc-G!v4L3kp+03`!'^n6p+03e!#r-$!#I&$!#I#$f!'Zc%5`!'Zz$69O2Q1Q!{F$!#Iy/!sU11[!sU&:!sU$!&1L'3zO2S6;O1S6<!sd>L!$Th$6=!sl&>!tC&!$P?%!tG?j!sY&?!tG%1!'p'1!s%d3^O1O1S6!&L|$!s$NS6AO1S6BO1S6C!ur@5!sO$D!u?&E!u?z!s%56A!u8CF!sGA!s$%S6GO1S6H!xNA2Q1MO1S6IO1S6J!ub&K!ub&!%?h8!s%'!%?X%6LO1S6M!tG/NO2S6OO1S6P!tLA1!tL&QO1S6R!tL&S!tL:1Q2<O1S6T!t5'UO2S6VO1S6W!u[C2XO1S6!s'$Y!t5&Z!x?02Q2N!s~'[O1S6\!sy@3dO1S6]!sq&^!sq$g02H@S6_Q6Vg02H^S6`!$cm&6aO1S6b!sy@4tO1S6c!sy&d!tl&UO1S6e!vdC!$xF$S6f!sd&g!sd&!tE$h!sd@!vr%i!s_&j!xh=!vC$!$_I&S6k!s/'lO2S6mO1S6nO3!tr?;!sV%o!t9&p!t9%6_Q6mQ!vI-qO1S6r!'e#&!s$3!#ZgIi!#Zg%g!#Zg8f!#Zg`h!#Zg'f!#ZgEf!#ZgC!'4s;!sC/!#Zg7!'4yT!wg/hQ!#9>AiQ6:O2Q!#8s6iQ!#8]EiQ6?O2Q!#6g6iQ6EO2Q!#4N6iQ6KO2Q!#3C6iQ!~}$!~O7iQ!~1$!}o7iQ!}Y$!}77iQ!|y$!|q7iQ!|V$!|N7iQ!|8$!{X4iQ!{=$!z}>!so2j!w#=j!w#Gj!w#=j!w#=j!w#=j!w#=j!w#=j!w#=j!w#=j!w#=j!w#:j!w#A!~|Jm!~|&k!~|9j!~|al!~|+j!~|Fj!~|Dj!~|?j!~|?o!~|`l!zZ=m!zZGm!zZ=m!zZ=m!zZ=m!zZ=m!zZ=m!zZ=m!zZ=m!zZ=m!zZ:m!zZB!sm2n!vbGn!vb=n!vb=n!vb=n!vb=n!vb=n!vb=n!vb=n!vb=n!vb:n!vb?!~<I41!~<&o!~<9n!~<`40!~<+n!~<Fn!~<Dn!~<?n!~<>43!~<_40!z=F41!z=<41!z=<41!z=<41!z=<41!z=<41!z=<41!z=<41!z=<41!z=941!z=@!sk22!v;=2!v;=2!v;=2!v;=2!v;=2!v;=2!v;=2!v;=2!v;:2!v;=!}PJ5!}P%43!}P842!}Pa4!}P'42!}PE42!}PC!sl$!}P;!sC+!}P87!}P`4!yn=5!yn=5!yn=5!yn=5!yn=5!yn=5!yn=5!yn=5!yn:5!yn>!si26!uv=6!uv=6!uv=6!uv=6!uv=6!uv=6!uv=6!uv:6!uv;!|dJ9!|d&7!|d96!|da8!|d+6!|dF6!|dD6!|d?6!|d?;!|d`8!yQ=9!yQ=9!yQ=9!yQ=9!yQ=9!yQ=9!yQ=9!yQ:9!yQ<!sg2:!uY=:!uY=:!uY=:!uY=:!uY=:!uY=:!uY::!uY9!|&J=!|&&;!|&9:!|&a<!|&+:!|&F:!|&D:!|&?:!|&??!|&`<!y4==!y4==!y4==!y4==!y4==!y4==!y4:=!y4:!se2>!u<=>!u<=>!u<=>!u<=>!u<=>!u<:>!u<7!{HJA!{H&?!{H9>!{Ha@!{H+>!{HF>!{HD>!{H?>!{H?C!{H`@!xo=A!xo=A!xo=A!xo=A!xo=A!xo:A!xo8!sc2B!tw=B!tw=B!tw=B!tw=B!tw:B!tw5!zfJE!zf&C!zf9B!zfaD!zf+B!zfFB!zfDB!zf?B!zf?G!zf`D!xR=E!xR=E!xR=E!xR=E!xR:E!xR6!sa2F!tZ=F!tZ=F!tZ=F!tZ:F!tZ3!z+JI!z+&G!z+9F!z+aH!z++F!z+FF!z+DF!z+?F!z+?K!z+`H!x5=I!x5=I!x5=I!x5:I!x54!s_2J!t==J!t==J!t=:J!t=1!yJJM!yJ&K!yJ9J!yJaL!yJ+J!yJFJ!yJDJ!yJ?J!yJ?O!yJ`L!wp=M!wp=M!wp:M!wp2!s]2N!sx=N!sx:N!sx/!xhJQ!xh&O!xh9N!xhaP!xh+N!xhFN!xhDN!xh?N!xh?S!xh`P!wS=Q!wS:Q!wS0!s[2R!s[:R!s[,!x-JU!x-&S!x-9R!x-aT!x-+R!x-FR!x-DR!x-?R!x-?W!x-`T!w6:U!w6,g02I<!uz&!%t5$!tt$!%jj${O1S6s!&rz,2S6!&MI$!&Tl'2!%1+$4xQ4|g02JKp+04!+U+'!t;$p+03oO5g02KYS6u!%3X$4VQ6OQ5_Q!&N<-1f!sW$O1O2O5!&U[%!s:%VO1Q1rQ!sd+X!sd5f0O2O5!v$$5f0!%p/+p+044O6!sb,W!tH9!uY,v!t{$L[!t7$!uA/Wp+041O5!tV/!$9k511Q!$:|0wO2S6xQ5[!yH&W!$c4$2Mjp+04Y!t1/Xp+042!t1/Y!&U-<6L!t4,O1S6yO2S6z!t6$!z6$X!t6&O8p+04Z!t6/Yp+043!t6/Z!t676X!t&'!xz$|O2S6}!t/$^!sl$!t/&P!ym$[!t//Zp!w>$!t/-[!vJ76Q!u5,~O2S70!t+$!tm$Z!t+&Q!s4$\!t+/!wb$5!t+/\!t+8X!t++71O2S72!t+$c!si$!t+&Rip+04]!t+/\p+046!t+/]!v;8I!t+,3O2S74!t+$!~4$!'6O%2T<p+04^!t+/]p+047!t+/^!t+14u!sz%5O2S76!sz$l!s_$O1O5!$WC%1!&-c@!%|TE!&-306NO2S77O3S78!%|O&gO2S79O3S7:g02UQS7;!s]4yO2O3!$W'A!}J$9!~'$!&jl&1ef0!tB&<!t7$!s8&y!#5D%129f0p,1SO1!$Wd$!s+$<!sg,6O!tn&=Q6zO3g02V8S7>!tb$z!#31/af0!{x,`O1!#3&'6Q7=f0!~x/`Q7=!sR,_!w5o!vt,\O2S7?O3S7@Q!vo6w!voY7<!t$&A!vh&w!vhAS7B!vk1!sc$CQ6xO3Q!vf&x!vf0c!vf&dp+04b!vf-9Q7C!vf1bQ7C!sR,a!sR$+048!+_h$!ss$!{w$!so$4Q1!%^-+4dQ6VQ2CQ33Q1u!%Vs%1w!sY$!%Vs+!sT-!}M11Q!$Ib&O2S7D!so2g02VVS7E!st=6m!sY&2!&f}'2!tJNk!tJ,F!so2g02X6S7G!stK!&%]3!#6#+O1S7H!t8,I!u\'LQ5FO1S7J!t@+YVS7K!u6M!s|/L!s|&!st-[4S7M!u6N!s%$!&h+/2S7N!%\O%2g!s~+\RS7O!s~S!vB+3d!t/-!t5+PQ2!z@%!xi,]nS7Q!t5/!wBM11!#8:,!t71R!s[$!&pz/!tA,_FS7S!tA-!#CA-!#KqK!$K_%4!$K_84!$K_`4!$K_'4!$K_E4!$K_C4!$K_>4!$K_>4!+YZU!x/'f!#3;;!%z754gQ!~x4Q!~s%f!sT8!~s;!sT9!~X4Q!~S%!sT:I!|v2Q!}g%!sT:!}L3Q!}G%!sT:!|z3Q!|u%!sT:!|A3Q!|<%f!|<3gQ!{[>Q7S!s[-!{V2!t?/h!wK<g!tm6h!wK<!sT9!wK;!sT:!wK:!sT:!wK:!sT:!wK:!sT:!wK:g!wK3h!wKFg!wK5!#3yI!$L\%4!$L\84!$L\`4!$L\'4!$L\E4!$L\C4!$L\>4!$L\>4o!#3y\j!z~<i!xH6k!z~<j!sT8!z~;!sT:!z~:!sT:!z~:!sT:!z~:!sT:!z~:j!z~3k!z~Fj!z~6!t=/l!vs<k!tk6l!vs<!sT:!vs:!sT:!vs:!sT:!vs:!sT:!vs:k!vs3l!vsFk!vs3!~qI5!$M9%4!$M984!$M9`5!$M9'4!$M9E4!$M9C4!$M9>4!$M9>53!~q]n!zN<m!xF6o!zN<n!sT9!zN:!sT:!zN:!sT:!zN:!sT:!zN:n!zN3o!zNFn!zN47>Q2`g02`_S7Tg02a=S7U!x%&oO1!#XZ%oO1O2Q7UQ1UQ27!#Zq%!sE$!sO'!{E'`!{HJ!$K1%5!$K14`Q1=f2Q1!,^t11!#JE3!$sy$OO1S7V!#JM5!,Y;%7W!sq:!s/1!si9S7X!sl&Yn010!s#$20!%GR%!}5[!$Lv'5!$LvE5!$LvC5!$Lv>5!$Lv>5!$LvQi2A1b!s3$A!#aj%!xq$r!t9&0!s3&!u,$1!s3&^!u:+r!yM%53!s3&l!v&$!s3%!#XQ$1ef4Q6`!w[$!,j1$7ZO2S7[Q!#Yr&f0Q27f5!v/$S7\O3!#Xc$!#`4k!#[^&7ZO2O3S7]Q7;g02aZS7!sG'5wO3S7_!#[zSf0!s|$Q27f0!x?%!#[v'f6!#_^164Q7[!&aj%5`O2S7!s'$ag02b=S7bQ7[Q7`!ulI!&aDP!%?k?wQ4MQ4O!&`B&7c!vrBO!sV$!%EL$WO2S7d!sa+eO7S7f!&a$+!t]V4LQ4MQ7]!wP+!sS?7]Q5g!&kB,@O3S7g!&az&!&a|C!u9$!#q_$Uf0O2S7hQ1Tf0!uN&iO2S7j!sH'X!&aa$!zz%kO2Q1_Q7kQ7`!|b%!|z+!xh$!{x%2!xm/O3O6!yM&7aQ27f4!yF&!#a`&4Q7\!su$Q!{~16!{~&l!{~+7b!sQ%!yA_!wmi!|?'S7m!wpB_Q5gQ!wbNS7n!s^$!wF-27f!#63$S7oO2S7p!wI$o!wI6S7qf0f7!#49$!wL2g02b`S7rQ7\O1S7sg02d0!s3$!wf,sQ7\!w_+7l!wW+Q64f0!wj%64Q1ef7!~\%!tP$!wd+!s\6Q27f7!u2$!sR$f0!x:0l!x:,7nQ!u2$8p+055!u23!tD&6!tD,S7tf1O6Q7rQ7lO1S7uf0!u>+64Q7u!t}%7t!up$e;f8f5O!%<p&64g02fJS7vg02g[S7wQ27!sH%S7xO1O1!uc'g02hlS7yQ1aQ7x!ui+g02j4f9f6!sy1kCS7zQ7vQ!sw%!sF$S7{!sw$5`!sd&!sQ&cS7|!tx${Q1b!sA'!t++l@Q1eQ27f:f7O2!%-/,7}Q4z!vS&!%IF`L!#3J00Q19O1O3S7~!%INB!%@g%zO2S8!%IY'!s+$?!#=O%!zv$64Q!t|$O2S81!#3?$81!s6$O2g02lgS8!&nI$XQ!v%%!uh%;f8!uh/!sg&3!&x@,mO1S84O2S85O2S86O2S87!t,$6Q2!s4$8g02mBQ83Q85!#9O_!%M$D!t?%9!#9C08:!'%m/!#75ETQ26f0O2S8;Q!'$#0f0!v:,=f:!v:6<!#G3$!|C0!y9zm!y9$8=!y9I!wf%>!y91S8?O4g02mc!wf&26Q8?!wl}OQ!%b<'2!t^$@!u3'!'$vH!sf$!&x^$8=Q89!#v`'!xFH_f0!tE$Q1_f1Q1Z!ug%!#<&4Q!x4%o!#5Q15!#u9$87Q88!|D$nO!|2$!#8^$8!%~b%!#=>%v!#mP$omS8BQ8AO3S8C!}-&C!|G$1!'Up%S8D!};%31K!yp$6Q7|Q8<!ww$O2S8E!s~632gS8FQ8EO3S8G!s~&GQ1LQ20O1S8H!sy&4CS8I!#O+$5!-1K'!#L[6!s+%5B!#Ke'8J!#Kr,8K!s,%L!x#$`!tQ%5Kf0Q1XO2!#r19!t%/!sAM1!sYR1!s>:!sq-3yO1S8!$1?,!s$~!vE$N!v01!uF;1!s5:!s>J!us>!s>8!#u[-{!u=E!s$kS8O!#R?,10!'7x$0S8PQ33Q1Xg035hS8QQ1!%\C&8L!%\=-1eQ8LQ1ZQ5`Q3D!%px$8RO2S8SO2S8T!|3%Up!%k7$!%iT&lp+05!-<6%IQ1rf;!s:-3S8VeQ8V!sS'dp+05A!sS-?!s:-3S8WeQ8W!sS'cp+0!|6$!sS'>!s:-3S8XeQ8X!sS'^p+05C!sS-@!s:-3S8YeQ8Y!sS'Yp+05D!sS-D!s:-3S8ZeQ8Z!sS'Rp+05E!sS1!s:+3S8[eQ8[g037:S8\!vw-rQ1<f7O2S8]O2S8^Q1_Q8]Q8TO2S8_O2Q1SQ!s<+!wB/1[!w0%!'ao$8ag037aS8bQ8^Q8_!sZ:rf0!x]$4Q1[O1S8cO2S8dO2S8eO2g038JS8f!sh$^Q4Vp-0Q8^!uH$!s1%Q8^O3eO3Q5b!uk$rQ1_!s{0_!s=%g0390S8gQ1_!%q[%8hO1i2B1y!sP$B!sV%S8i!ub$]!vc&!uy%jQ8TQ8eg039NS8!%t7%!s%1e!tC0!s19e!sS&!t%$g03:4S8l!tm+:WS8mQ1e!tm%O4O2i2C1m!sc$Ci2D1n!s1$DS8nQ8LQ8L!tq'LO2Q8SQ8dQ!ti9Z!tiFZ!ti/Q!td'Q8mQ1Z!t_,!tZ%!tU%Q5`!%hx$Q8RQ8cg03;;S8o!%iZ%!s%%3DQ3D!tA:5c!t;&3Df0O1!t'&4S8p!~S$[Q5eO<S8qOBOBO<O6f6O4S8rQ!ym$;`S8s!'vV1!%PL%2S8tO!'?D$XQ3DQ8!,?m$8sQ3JO1S8u!sA'KO2S8vg03<ES8w!#C8%IfF!#I6/8xQ4zO!#Fv&8x!s1+!#CQ$y!#Gb+!sf%KfH!#Cx3!#>z,000Q8wp,!%hJ&8zQ!'qF%X!s7&{!sx'5!s]1S8|g03=6S8}Q1[Q3_O2S8~!#C?%1[O2S9!'z#'!%nB&XQ3`!sl29!v8'!sY%2Q4=g03=^S9!w:$3_f1O3pB0000i2E2Ha!w\$ES94Q!sS$!t1'!s~/!sF$5Q!tg%!u<$96Q90Q8{!tT&7!tT47!st&!tD%5`!tD,!t>'8!t>07!s|$9!tA1:!tA&1aO2S9;Q!uw+1a!uw+1b!tI3<!tI01a!tI5=!tI01bO2S9>!tI1?Q!yH$fP!#Y_$9@!#X`%!sX$9@O2Q99!y1/fR!#T0,!x}3!#Q8+RfOO2O1O1S9A!sx0A!sx2!sX+TfQO2S9BO!#Rc&!t+6|!#U0%SfPO2S9C!#Qw+S9D!t50D!t53!sa'UfRO2S9E!v+&F!#R],!t>49B!t/%!sz&BO2Q9>!sz,27fVfSO2!sq&GO2S9H!sj/g03>BS9IQ!t5'!so&F!tk/!th+WfT!sr+J!t`8!y:$2gO2S9K!y:,2gO2Q80!y21L!y202g!y25M!sH&8y!y#1N!t6&84O2S9O!t6,!s7%PQ8>!t91Q!t9084!t95R!zE085O2S9S!tD1T!{h'pO2S9U!{h-p!{h,q!{h3V!{h1p!tI5W!{h1q!~K3X!tF'jO2S9Y!tF-j!tF,k!tF3Z!tF1j!tF5[!tF1k!tF3\!{6$!#ZQ,^f[O2S9]O!#ZQ&S9^!yK0^!{83!sc-`f]O2S9_O!#[6/!{75!%tW09`Q3qQ9!t0'67!u]3a!ts$yQ1aQ9_O2S9b!t`0b!t`3!sP$27fbf!sT$c!tV99I!#9[+af^O2S9d!#:F,9e!#:0$9f!y@$!t;'fO2Q9S!|B0!si%cf!vK$g!#WC29h!z$&i!#3O5r!tK$!#ro%S9j!uN0j!uN3!sT$c!#RX$9k!#4M;!%wb09lQ3n!v|-8!v|3m!sZ$!%{G/9nQ3xQ!#<$+6!sZ3oQ!#ne~!#ne/!#W_$8LO2S9p!#\S09q!#XHG^Q1rQ9p!#Wi%5hQ4bO3O3S9r!#hc'!#j1B!t8J!#p&$!#UG1!s2$!#U0$S9s!#Nb,9tO2S9u!#ntU8Lf0!~u$f0Q!#J:$!s?,!#bG$f1Q9t!#Y[5!#KQ$WO2fOO!#Y_%i2F9__sat5905!s9$Fi2G!s9+!tW%GS9vi2H!s<+!tg%Hi2I!s9+8!s9$Ii2J!s9+9!s9$Ji2K!s9'1!#^H$Ki2L!s9+!#v'$Li2M!s9+!ti%Mi2N!s9+!'Yv$Ni2O!s9+!&/z$Oi2P!s9+!u7%Pi2Q!s9+!u7%Qi2R!s9+!u4%Ri2S!s9+!u4%Si2T!s9+!u4%Ti2U!s9'2!u4%Ui2V!s9+!u4%Vi2W!s9+!u4%Wi2X!s9+!u4%Xi2Y!s9+!u4%Yi2Z!s9+!u4%Zi2[!s9+!u4%[i2\!s9+!u4%\i2]!s9+!u4%]i2^!s9+!u4%^i2_!s9'3!u4%_i2`!s9+!u4%`i2a!s9+!u4%ai2b5cstr!s[%bi2c4cstr!s4$ci2d3Hx!sA%di2e6heq_ml!s6$ei2f7heq_!sT'fi2g!sG%s!s6$gi2h!s6$lk!s6$hi2i!s6$sn!s6$ii2j!sg$mlz!s7$jO!#L9$!&4<'!#fXH!#u4[4L!#y{G!#gD%b!#3L+!#g3;!#b$'XO2Q90O2!#g80!#hzi4MQ9p!#hgC!tW$8L!tR3S9w!tUg9r!v3$f!#j>E8`Q4m!tU5xO;!$]c'5?!#X%0XO2O2S9yQ5_Q8PQ1XO1O5Q!#eD'@Q8LQ!#]z%!$5P%!#]z$!#]A$S!#]A1!#\l-<!s:-3S9zeQ9z!#]A/B!#\?0!s:+3S9{eQ9{!#]A/C!#]n0!s:+3S9|eQ9|!#]A/!#\l-A!s:-3S9}eQ9}!#]A/!#\l-E!s:-3S9~eQ9~!#]A/F!sS1!s:+3S:0eQ:0Q8rQ8aQ!#UO4!$\z$2S:1!#UO-:!s;$Q8uQ8vQ!#U7'JfG!#U7/:2!#U7-:2O2Q!#U+4LfI!#U+CzQ8|Q8~Q91Q94Q95Q96Q97Q98Q9:Q9;Q9<Q9=Q!#PH'Q!#PH$:3!#A{-:3!#PH4S!#PHD9CO1O1S:4!sr04!#PB79E!#P9C!#O#&7`O2S:5!s{05!#P049G!#Ot?E!#Ot/E!#Ot-9J!#Fc4!st'9H!#OS5XfUO2!tk,!sd3KQ9LQ9MQ9NQ9OQ9QQ9RQ9TQ9UQ9VQ9WQ9XQ9YQ9ZQ9[Q!#Jj4_f\O2S:6!#Jj+:7!ur07!#Jj:9d!#Ja?9`Q!#J3/dO2S:8!t%08!#J379g!#J&A9c!#I62:9!#Iv-:9!#Iv:dfa!{84!#Ip$::!#Ip:b!#IB$:;O1S:<!u60<!#Is7d!#JI%!u:8vpB212!'mL$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!#7y$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!+$<$g!s+$!'~e$i!s+$!#>7~!#>77!#I7'!#4y%!#}}&S:>!sfA:=!#>JT!t5,?Q!&QW$13!#Nt%!#>_39wQ!#;_0@!#;_0!sr'O2S:@!#;d&!s;&1O5!#8d%9y!#8]&Q1eQ!#>E%S:AQ9y!$4d'9yQ!$t#,5Cf0!su$N!$sx'2Q:A!$sx/5BQ:A!sK'!t8&:@!t82!#M+/2Q!#Lw-O2S:BQ:@!tQ+:@!tQ0E!tQ&O!tQ+3Q:B!tQ1DQ:B!sK'g03?3S:C!sb$p,1SQ3gQ8LQ9tp+03Vp+04J!ya&!'~%'i!$ui%34O!'~#/!sN'gQ!+%<,!sN7!#Atiu!'zl/!#CK>9t!#At6:DO;!'u@+!xM%!'v_&9tp!'um$:FQ4oQ4r!sm&!sL%GO2S:HO2O2Q!vY%F!+%[/!v^+Wp+04G!v^3!+%a+p+02e!vc859Q!'{G<!s]%4!vr3!uF/u!tx&I!uF+!'vj-:JQ4oQ5?Q:!,61%Q1SQ5JQ5L!s>$EQ5IO2S:Kp+02X!s?&!$0A\g03@DS:L!#3pU`!#3p+5DO2S:M!#3k'NQ!sxX!sr%HO2S:O!#Xp0:P!saB_!#L^/S:QO7O7S:R!#X_'!t_::NQ:!$1xI!+#O%h!ud$!'{m'f0O2S:S!'|\&:T!sN'k!sN%!sK%!xG$UO2S:V!#;2'!%&2'f!$GO1i2k2_H!tG$ki2l2RS!s2$l!#vl$n211100001012!s/$00Q:K!y<$QQ5R!y<$OQ5PO2S:W!y<&!s?$!y<$!++P,!s%$2bQ4>g03@hS:Xg03ATS:Y!#ym$B=S:Z!s1&fS:!$Qe$!u;$\g03COS:]!ww$\O2S:^O3Q!s_$Q!sZ$Q!sU%2CO2S:_Q!sP&ZO2S:`O3S:a!sM'!sB'33O2S:bO3S:cO3S:dO3g03D8S:eO2S:f!tw%Q:f!{J'O3O3!{N,!+2j$!s+4!#4c%f3!+3-%4O2S:gO4f4!sA'O4f2!s2-!#5>'O4!#a;B!{IX!$Su$N!s+$tO2S:hQ4_O3S:iQ4MQ!|Q-j!#=>A!|/$:!&eP&S:kO7S:l!#a6+!u&m!ti%!#T?+!sjW!#8^$!t}+!}D<Q!smG!tY+!s$%S:m!umw!+6O$!wX-n!u+<!#4KA56!#4K/!#e~0!#h/O!tO;j!s@<kQ!#5a&o!+:r:6O6S:p!tbF!{?K18O2S:qQ5wO3Q4M!#h~&wQ54O3S:!#h|&S:s!tAaL!wg$q!su+t!#8;CnQ:!sP$uO8!s$,!#8H@!s+$=i2m4__x!$Qj$mi2n4__x4!s4$!$0J$:!#6V2!+6V&f3!+E@$:v!#8^-3!#8{$w!sM,4!sM&x!$1+$!#>X&!#4`$yQ!#@`$S:z!sX,2Q1Zf3!#6a%{O2S:|!#:912!t>%:{!#\_%!#?2$!sg+6!tA$!sZ26O2S:}!#:m%f7!#O/%e!$Y{%!/Vw$f!$DK$:~!sB$Xf7O2S;0!t#/1Zf7!+>o%!t-%:}!#OL0!s+>!+>k0m!s+$n!s+$:f0Q5Lp,1SfK!+>z66f8f3p+02_p+05D!#\A$;!#<I-!#<C&o2RP!s2$o!#<C>W!#;y/!#s,k:RQ4S!|~-!#B\\!#dT,!#H\E!#B+';1!+MoJ!+RV+:Tf1!+Ad+k!zd%!za%!#Nm$;2!x04!wv,p+02\!#Gs14oQ:EQ:FO2S;3!#@'5!w64!#=zI3O2S;4O4f3!#=zeu!#9QC!#<bDm!#8<Z!#7Y;5O6S;5!yYb!#;#$!yY,!y+%!#5jL!#5b$!#5T5!#3R%:!~X&SO2Q:wQ:z!#4'/5!#4'65!+EM'f6!s>+1ef4Q1Zf5!#5A$;6O2!z<%:y!#3Z?!#3N6!zP,!#3F63f4f6p+02]O8!zi4IQ:JO2S;7Q5@Q:Kf3!+El$:KO1!s8$W!s8+W!s8%;3!s8';3!s8&7!s8+7O1g03Dd!$v`B!'+R>!${S&5\!#QO&XQ5Y!s=-O2!#Z--5UO2S;8!'+\8!$|G'!sS&!#kD%!#Zy';9Q5\Q5!'7#&!sr%:!'+yb!#\\%K!sy,;O!#V0A;8f!'+y1!us05\Q2~Q5_O1S;<!uv%5UQ6=O2S;=!'/O9!uN$;:Q;<Q6=!uW&6=O2!uTc;;!uT,!sv$!uQC=!uQ3O@g03F3!'/?%!wj&g03G:!'?E?;>Q5oO4!'/v&\Q!s7&O2Q5@!|d&3h!+S013u!#YL$O2S;?f0!zf&?!t>$HMQ2`g03HiS;@!#gQ+PfM!#gQ426O2S;AQ2!$I`&!$}V$2`Q;@!#<[$Q2lO3Q1Tf1f!t<$!/uG%Q1Tf0f!z'$C!sX,2f1!sX&!sL%S;DQ;B!sF,3f2!sF0g03IFS;E!t9%f0n20!$UW&12!s-%!$8c$!$NU%!ts&;D!~~$B!s+$4!$e@-QfN!u[7p+05B!#:p%>O4!t_&2lQ;AO3g03IfS;FfPfLO2g03JHS;GQ1T!s7%Q1_fLfPO2Q7U!s8%O3Q7UfQfMO2S;H!uQ$!sU$R!tK$1_fNfR!%5|K!+u}%5!+u}$S;I!%,]2Q7Tf3!%-u'fSfVO2S;JO2S;KO2Q7WQ!%+Fn!+vV'5!+vV?fU!%+>A!+vN8fVO!%+6;!+vF?S;LO!%6H41Q1TfSfOO2Q;F!v>&QfTO2S;MO2!w\%Q1UQ!s4$1_Q;M!$u'%U!s<'O!vx-RfUO!%2]%!s`,J!s`&J!s`%!xBI!+wR%5!+wR$S;N!%2y33!w~s!+wg'5!+wg?fY!w~B!+w_8fZ!w~=!+wW?S;O!w~:!w;&TfWO2S;P!}/%lS;Q!w&?!vh07W!vO,!t57!$&T/Y!$#{,T!s:-3S;ReQ;R!$&T/Z!sS-X!s:-3S;SeQ;S!$&T/[!sS-W!s:-3S;TeQ;T!$&T/\!sS-Y!s:-3S;UeQ;U!$&T/]!sS-]!s:-3S;VeQ;V!$&T/^!sS1!s:+3S;WeQ;W!$&N5_!#on%;X!$&N-;XO!$&N/!$E%%!sG&9e!$&8-9hO!$%u`h!$%u$;Y!#y}-;Y!$%u4j!$S?GjfgO2S;ZO1O1S;[!s{0[O!$SB9lfiO2S;\O!$SBEkfhO2S;]!$&8,;!$K0/;^O2S;_!$SE8mfjO!$Q[%;`!$&L>;\!$&L-;\O!$SB3nfkO2S;a!sN$!#}&2IQ!t,'!sg&`O!$S:6oflO2S;b!$&hzvfsO2S;c!$&h+;d!te0dO!$NT<xfuO2S;e!$&qN;eO2S;f!t20fO!$M~9zfwO2S;!yG$h!$&}?27fyfv!$}X4;i!$''-;i!$'':{fxO2S;j!$'-6O!$''9y!$Mu&;k!uE0k!$'$7{!$'$>lQ9mQ9nQ9o!+wJ;!#TK1!#Tm'~!#T9-S;l!#T2D!#Q{@wQ4MQ7!#b\-4O2S;mQ4OO3S;n!#HC&!#bH^;nQ5gQ5w!sr352!#S2O!#S+-!#:K&!$iw$2Q1_Q27!#Fk%1UO2f4!w8/!#R+3:f0g03KKS;ofzf}fUp+05mO5!#Ql,F!s+$G!s+$!$/r~!$/rn!$/lCi2p2Hl!vl$pf0O1Q1_Q;P!vP$g03KhS;pg03LIS;qg03MQS;r!$&7%Zg03NWS;sp+05\g03O[S;t!zw$bQ1rp,1S!s0%Q6;!s9'!+ro%!s4$fY!s-&X!s-&W!sU&!$#C+!$s,$!#VU+!sM$V!s>'vQ1rQ8BQ27fX!#vE$;uO3S;v!sG1FQ!%&e'!~L+YfV!$6Q9;wO2S;xO3S;y!u5'!t@&fU!t#'g!#@$%!sG'O!s/'m!sP&TQ2i!}H%3!s$Cg03P8S;z!s0$Q?S;{!'o@$5!-Ay'!s0$1w!s:+2!s0&O4g03RKS;|O4S;}O3S;~g03SOS<0g03TWS<1Q!'n[4!s%~~Q;<O1S<2O1S<3O1S<4O1S<5O1S<6O1S<7O1S<8O1S<9O1S<:O1S<;O1S<!s]$=O1S<>O1S<?O1S<@O1S<AO1S<BO1S<CO1S<DO1S<EO1S<FO1S<GO1S<HO1S<IO1S<JO1S<KO1S<LO1S<MO1S<NO1S<OO1S<PO1S<QO1S<RO1S<SO1S<TO1S<UO1S<VO1S<WQ2\Q5[Q<1Q!sd%XO4S<!zg$;qQ<0Q<WQ1XQ5_g03U_S<Z!sP$NO1!s-$OO1O2S<[O4S<\!sZ-1Q!tr%]Q6~!t+'!tt$^O4S<_!sP-]Q6|!sH'!t}$`O4S<a!sH%g03VgS<bQ2lg03WoS<cQ<ZQ<[Q<XO2S<dQ!tI%e!sw'!sP&XaS<fg03YSS<gg03Z[S<hg03[cS<iQ1XO1Q<[O2S<jQ<hQ<dQ<i!$80+S<kO2O2S<lQ!sS&O4S<m!t1/Q<f!tS$!sE,n!u#+\kS<og03^3S<p!v\&6JO3S<qQ<pQ<dQ1!}r$3S<rO2S<s!t#1!uW%dQ<kO2S<t!uW&u!tL4gQ!u3&tQ!t~'v!t_/w!sX'n!t-:i!%$`$<xO2S<y!t6&z!t6=y!t6+{!t6/|!t6=!vr%!%1;<!s50!s2-!'TR2S<}!s71!s?,~O1S=0g03_9S=1Q5`Q!z_&LO1S=2Q<iQ7Z!zb$=3O2S=4O4S=5!tx'oQ<pQ=4Q8L!tx&!%85%=6O3S=7Q!wg$=8!sU,=7Q<qO2S=9!{$,!sf%!#d&&<1Q!}#$=:O4S=;!v23=1Q4l!vs$1Q!}E$=<Q<i!#7='1S==O2S=>O2S=?Q<Zg03`AS=@Q=:!$hP$=A!vv'!vR+yO1S=!%:V%S=C!ud%DO4S=E!u_0<ZQ=<Q=AO2S=FQ=C!$?,+!sd,GO3S=H!uo&I!uo-H!uo&J!uo-!sk$33g03aIS=KQ33!t2$:!tp&=BO1S=LO!#r9$=MO4S=N!v//g03bQ!sS&6@O1S=OO1S=PQ=1Q2g!ut%cCS=QQ<^Q<`O2S=RQ==!su%SO4S=T!z2U1Q!yd<=UO1S=V!tG%dKS=WQ=S!$uy$=XQ<iQ26!v{%YO4S=Z!y\1!$Bt1!{>4!,6u4S=!'Vx$=\!u&&!s6']O3S=^Q=HO2S=_!wK-^!w_&`!s:1!w_$a!w_-XQ=\!zP0RO1S=bO4S=c!vP:2Q!-/r%=dO1S=eQ!sU%f!{#?2~Q<VO1S=gO1S=h!wa$S=iO2S=jQ=@Q=b!zr&kO4S=l!to,<WQ2g!#8C&!w;$mO4S=n!zm4hQ=kO2S=oQ!%+B$3S=p!v6&q!uz-p!v6&r!s:1!v6$s!v6-!sm$33Q=KQ5ZQ=bO2S=tO4S=u!tH1]Q73!|r04!0UN'S=vO3S=w!tT&x!t@-w!tT&y!s:1!tT$z!us-!t+$5[Q=2O4S={!s@11!v5'TO1S=|O4S=}!sH15!sH&2~Q!w?%~O1S>0O4S>1!wt3>0!t4%>2!s@,4W!x6+g03eSS>3Q1aQ=QQ=|Q=!#^]$>4O2S>5!y3$UO1S>6O4S>7Q2iQ;qO1O3S>8O3S>9O3S>:O3S>;O3S><O3S>=O3S>>O3S>?O3S>@O3S>AO3S>BO3S>CO3S>DO3S>EO3S>FO3S>GO3S>HO3S>IO3S>JO3S>KO3S>LO3S>MO3S>NO3S>OO3S>PO3S>QO3S>RO3S>SO3S>TO3S>UO3S>VO3S>WO3S>XO3S>YO3S>ZO3S>[O3S>\O3S>]O3S>^O3S>_O3S>`O3S>ag03f[S>b!#I_&!&C=$fWfWfg!$M_$fWQ1!%aH&X!%\%,!$FuG!$&d?OQ7;!$&7+!#Op@S>c!tU,0!tU%1!s>$df0fY!%ib3fW!%WP&!%Dm&5[O1S>e!xU%fO2Q7bfWQ>f!$%s2!$@y%X!$B/0\Q:!vO$g!s='b!$Aq&0O2S>hO3S>iO3Q:eO2!$A[+!#T~A!s6'2Q4~O4O4S>j!$/<Y!,M,C!#U4$mO2S>kQ5gQ!%\M'O7S>l!$9tfO!$9i4>k!%TT'S>!$'ODQ!sH,!$Ys9Q!yhD!%Xx2:O1!tR-nO7S>o!$'+Q:!,NV2_f!%^~&S>pQ1!,ND&UO2S>q!$7K%!sC$rO2S>s!#[c$!s8%tQ!$ZX&f3O2S>uQ1_f3!#ak%S>v!#W^1!#Wd9Q4y!#S1+fYfvp+05Rp+05SO6!{o/O3O6O8Q2KQ4?!0<M$>wQ>w!#md&?Q>wO1S>xg03geS>y!~d&[Q1QQ7CO1S>zQ5[O4g03heS>{Q>wf!{V$|O!&b,$rg03iGS>}f0O1fXO3O2i2q2bs!vX$qO2eQ2KQ!tC/>xQ!t611eg03jDS>~Q!#V^$]Q!#VYOZ!s-&!#Va1!#VYB!#W$&!#VY-!#qC%3S?0!sD1!#VV6ZfW!#VV9?1!sk%2!u/'!#VS&!#Wu'gp!#o$$!sG'!#VS3U!#VSLQ;zO3Q!#VI'Z!#VI'Z!#VI'Z!#VI'ZO1O4Q;|O4S?3Q<WO2S?4Q2\O2O1!xX$Q!xI,Q!xD%Q>~Q?3Q<XO2O3!#r+%!xG$!#[d+Q;}Q<YO4eQ;pQ;qQ;~Q<\Q>`!%sb&O!wV$!xv=\Q1Qf1O1Q5_!tP86vO3S?5!tK,!#9y%!#:U,!&fN$6vQ6vf!%~9&6!x'$!sp%6v!#:Y6!#:\55!${pJ!#5L'4O3S?6Q7;Q?6!#:jG!#3b$!tN&!tm%1e!$'D%?7Q?7!#:{&!~T%!&i@-!$,M,!#;71!ud$!#;81_!#KI%?8O2Q7bQ6vQ?8!$>'6!#;9:!$V7$[O2S?9O3S?:!#;D,!s/%!sH$!#H@%O2S?;!sd,>hO3S?<O3O3S?=!#;b'!$XA%kHS?>!sl'`!$W7+>h!{;$!t[+?<!s/':Q:d!sB%eO2!#<T-!$W1?;!$?q/S??!$?t:S?@!#jk_!%'O%!$Cn'?A!$?`Y;5Q58O7S?B!$@kC!$O&C!$NU,!$o7\!{=+S?C!sVA?6!%'>/!$@ai1_!0zG&?DQ1Sf4Q1TQ5=!-?p&?E!#<r%4!$M<-3O2S?FO2S?!$+j$Xf5O2S?H!#<o'!sX$!s;%I!#mZ$?IQ4m!#qf2!#<z?!$@f+3tfY!$h_91p+039!#=9,8!#=98!#;l<6P!#5p,!#5^-eQ!&f9$1XO2S?Jg03l4S?KQ6OO1S?LO6!#<lEQ?4!$QX$!#6};!#8O%[!#8OA\!#8O0_Q>_!#7H-70Q5[fYfYfn!#Jw%!~5$!#IH$Z!#7D3>cQ>df0f[!#IQ4YQ!#I6&Y!#I6K!$dn$[O2Q:`!$d['?;!#4S%M!#I0M~!#vsE!#Hs_!&9_%2S?NQ4MQ!%v#'S?O!$]R[!#G`E!#I/'4bQ?N!#G[+?!#w[-!#Gc$!#Ga\Tf!&~n$S?QO!$X^$\!s;%1ZQ1[f!&D/&1SQ>tQ1_f2!$&-5!#G876t!-V6,[fwp+05V!#wy/!|xH1QQ70!#AA;fZ!{g1!|kF!|J&]O2S?RQ6~!#BGE^!|vB_!|v1aQ>^!#A@/}Q5[fVfVfo!|v&V!|v,W!|v<X!|v5V!|v+V!|v+Q!$Z&W>o!yX0!$rMD1!11=,bO2S?S!yE,_f1!#MG&?T!y%/f0fXp+05UO2!xfV6}!xf=W!xfT?RQ6|!x[F`!x[Ba!x[1eQ>]!#F=/!$ZI<~f1Q;4O4S?U!#@fb4MQ?N!~n+V!#42+!#>JA4M!#GM%?6Q?NO3S?W!#>X&!#>PM!u`,>!-Yc%!$L&%?X!w0$!#SQ$?YO2!#=<:f0!#=3:5SO4S?Z!{`01TQ>~!wC$[O2S?[!s4'dO2S?\!wj6e!wj1mQ>\!&Qy$Q4WQ2`!+WX&rQ6_!&%y$f0!$UA'1X!$Db0S?]!sJ%Q;@Q1eQ6vfXO2S?^!$Ue,?_!se<O2!+QK$!%|Y$A!tU&2l!tU3!sf'?]!sX2S?!&=b&!$T+Ag03lUS?a!ygU:=Q7;!$qH,6!%,w<!#M2$!ub+O3Q;o!xS%!%4H1!uR7!&,w$!uR$eS?b!vo,WO2S?c!vo/dQ3@Q!$PS$?d!$S$&!vC,^!yq'!s<0cO2!sZ'_!$Rb,Q;EQ!t+/!}e4!#@-0!#b0/!#@@-_Q?;O3S?eQ?<O3S?fO3S?g!#@73S?h!wi+!~HE!#K[E!#RSD?N!#`y'!$sV+?i!t$C!#3?J:=Q4MQ!#31,!#J_P!w0,?D!#35%3!#J7$>rO2S?!-9;$Xf4O2S?k!x@/!'3[$3!s@%l!#J9$m!#J+9!#3hK21p!#`',S?n!#:9/4O6!zz8!~a%?d!#3-=o!{D,!{A$XQ6vO2S?p!{2-pQ4WO3S?q!%l'%!sH%r!zg&?rQ?q!s2%g03m9!sH'!zpE!#T},!zF,s!zF,@!zFe!#R:P!#TGD!#Q{'!yf`?jQ?k!vk&?l!y2IQ!xb3S?t!xe2!x]&p!x]>uQ!x`-S?veQ?ve!sk,!#:B%lO2!s1'!$-$%2S?w!y;&!#:T0m!#:T0nQ>[!xg3!xA~!xAD!#9PV!#_l$!#9P,!xZg!v}$?l!#9u0!xfV!wr,?[Q!wZ:nO4eS?x!w]-sQ>Z!#cU%?cQ1!%$i+Q6OQ6JO2S?y!#Xi$z!s>&?^!#nI$?{Q?JO!$Y6&5!#eb/!sk%?yQ?^!$KQ$?{!sk%|!sU+!xy2!~e5?9!#`L+!#SL$}!~s&S?~!sS4:!#`y,!s/%c!#a`+?;O3S@0O3O3S@1O3S@2!#3d1O3S@!#`t8:g!$LB/@4!#Fu&@5!$yVC!$~9[54!#fg'!#;uD54!#S_%?NQ55O3S@6O3S@7!$~U/O7S@8!#=2e!#VB%7O2S@9!#w84!#U/-@:!t>aLQ4MQ@9!su+;!su+!%<K\!'Fb'!{A$@<O3S@=!#Jf+!vo+?NO3S@>Q@9O3S@?!wTN@?!&jL$@@Q4MQ78!#c11!#c/Q!,2a'!s%$!%&~%h!$PW$TQ5=!$Po$S@AQ?GQ?H!}t,1ef3!'L+$@B!uc&C!}t$If6O2S@!%3t%1eQ@D!~-%@EQ@B!#b|;!#bv6n!#?|:,1Sf;!#?},7S@F!#4Y/?JQ?LO6!t_$c!#b<$@GQ?KQ?cO1S@HO6!u@,!#9e%WO2S@I!uA&J!s`$\!s`&K!uB+?\!uB&L!uP$I!sG&MO2!#Mm5s!#:?0uQ>Y!#RYB!#G#E!#QtVWQ:=O3S@N!#Qte!#Qk%Y!#J?+!#Qn<Q!#QP4!#QE+t!vS8u!vS1wQ>X!#QB;!#Py1!#Pr/@O!s3/P!#Q#T?`Q!#N2'!#N'/@Q!s3/R!#F++@R!#N83@O!#N86@Q!#N8'@P!#N81!t+/!#@]3!#M@p!#L`r!yu-!#@Dd!#LD/?m!w9/S!#F5Y!#Kq?@R!#F:<@T!#Kq,?pQ!#F}3?uQ!sJ-S@UeQ@U!#F[4vO2!#Ao:w!#FK3WQ!#A~/zQ>V!#3D~!#3D?4bO3S@V!#3Do[!#3?[y!#3?7z!v`1|Q>U!#3?N[O2S@W!y}/X!#3:d!s{$!#6$,S@Z!#35,Z!#354W!#357Y!#35+X!#352Y!#35~!#35~Q!yf-!#35u!wA$[!#30wZ!#30=\!#30E!sJ,S@]eQ@]!#304{!#30<|!#303T!#30/=5Q>S!#yJBbQ!#y%5S@^!$2d7!#H&VOQ7;!$pg%54!#F/%!'$<'@`!#I/C!#ywX54Q4MQ!'/8+@aO7S@b!#Y]I!'0$,<~!%;w'!#x~[I!#jG$7oO3S@cQ1Sf3Q1Tf2Q!2+f$S@d!s5%<~O!#xmD1TQ1UfZO2fZ!%#g%Z!'#l,@e!$qz$W!#y#0Q!#lx'=4O2S@f!s4'0!#6@6=5!yp0=8Q>R!#Th9!tO$Y!tO/gQ=6O2f0O2S@hQ1TQ?{Q1eQ@g!%n+$@i!#Tw,!#TH4!$7%D^O2S@j!%fd2!sE+]O2S@kO3S@l!sH'^!#h\39O3S@m!sh4bO3S@nQ!#Tm$!$?9%!$7P+!ta,@j!s/%g03mYS@o!s1%nBS@pQ1r!&11,@qQ@k!ty,^Q?}O3S@r!t$-!$7`;@4!${3+@Q1rf5O2!$7f-O4S@s!#Unv@!%bO0!#7gAO!#VC/S@tO7S@u!#T=`!#39,;mQ5w!'ra+!s}B!#U^D!#U1,!#3wP!#3t@wQ4MQ;m!vQH;m!#4I/!%Ywb!$B[&!#4]$=6O2O3S@vQ4MQ!#VLI!#V>$!so+9pO3S@w!#VL1!#VPVi2r4__x!&#L$!~C1!#3K'5=!%TM%UO2S@!#;C%f1!'7^$1!%TQ%!$:k,4!#60$!%7M%!#V`$z!$:h&Uf8O2Q1Tf8!#6Y%!%U>-=6O2Q!#WV$6f7O2f8O2S@{!#WD+!%-%$S@|!sV%8LO2O!$;I@!#WW=!s+$rf0fZ!#W_7Q@ef?!#7Q$!#W`$!#7[$:!#7[/@GQ!#WG0@f!u<$S@}Q!#W1&!#V~%f!#6\%~!#7v78!#7v09Q>Q!#ds2!#7R%yQ!#7G>!#7A2^!#do3b!#d0$A0O3SA1!#6>9!s^+@o!s+$qQ?9O3Q?}!#5n@!#F9D!|O]54!%uV$A2Q!%cVR!#5S'O7SA3!#5Pk!#z9%!#5PI!#4d\!$/5'!#OnAN!#4dn!#4N$!wA+77O3SA!#hXNA4Q@<O3SA5Q4MQ!#4\3!#JaV;!%E:&1Q27!#|W%O!'><'Uf4!#3a$4!#3a33!#3a&f4!#d6$A6!#3['A6Q6J!sC%3!#3X@!#3L1f0!1e2$Q@ef>!#CZ&6!~}0!#ca&!tW%@}Q@M!~r&JQ!~g:9!~g1;Q>Pg03nc!/6I'5ZQ4<p+03lQ;u!#Ch+X!#Ch+!#3o$A7Q;v!$;N^!'K}D!'KPH89!xi-!$<<D!'KM$!'K8'!':W6fZ!w3%2SA!%eT0!$ME';uO!%SA$u!sg&e!#6#/!#D\2!#5;';O3Q>h!$H/<!#N%D!#MF-!|n@w!+5d+9pQ@_!'=zK!|&%!u@&@c!#QC%1ef1!%py%eQ8LQ27f!%>^$!%R~1!$ZF'fZQ@efU!%py1!ss%A7Q1eg0403!/5@$;uO2O3e!%OZ%;vO2O;!$??C@iO!'du'!$?<7?0!$ExY=4!{K&!t/B!sT&:!$@E@=;!}%1EQ>O!#<j%27Q27Q4!#cX-A9Q6VO2SA:!w<$!#pn$ZQ?0!$]g&[O2SA;O2SA<Q=C!#M~$!#=B-p-0!#UB<c!#UB7A=!#UBN!$O6Y!&kV,8DO2SA>!#JP&A?!#:|[;5!tDA!#=c$!/?l'O7SA@!#UXI!#:8$!$Ok$O!$pV0!2Yj&O3SAAO3SAB!#HJ&CO2SAC!#zF$!#=[$!%J/%f!#q+$AD!#?T,!#xj$UO2SAEO3SAF!}Y-!#VfNi2s4__p!xt%s!xn0!$qZ&0!w:&GO2!$[{'1ef2!&'q$AH!$\,&AI!z1+f2Q!y}%J!uM$Q27QA9!#x9%!u&$KO!$QBC!s+$sf0!'1w+!$mx-Z!$mx&ALO2SAMp,1SQALfNp+03I!#;11!{p+;v!tf&N!w5&OQA:O2eQ64Q6aQ4mO2SAPg041ASAQQ6V!#:B^!$V@=dO7SAR!#:aB!yzAL!#N5/!xt%S!{}+T!{BBS!$b>3!#;DD!$PZ$4iO2SAUQ!$a5-1!xE&VO2SAWQ1_QAV!$a92!&Co'!wh%2SAX!wk/O2O6Q1TQAOQAPO2eQ!#\b+D!$72'=?!#?~7E!#5{0IQ>N!#\_81eQ6VQA<O2SAYQ=G!#\X%AZQ!#\X'AY!y1&[O!#\XP@k!#[o2:^O3SA\!#K`0!s[2l!s[1!&D]$\O2!#LB$@1!#LB7SA]!zF+!#Zdx!$1T$!#ISI4!#K8'3!uJ$9Q55!#N9$!$1N0A^!#KNv!{o%!#\2+A_!#K~A4Q5gQ!#98,`O7SAa!#N8`!#\\-Q!$3--@!'Xn+SAb!t3a!u_$!#[m'SAc!#[Af!#L~$S!u$'4Q!#:4$dO3SAe!#:9&GO2SAfO3SAgQ!$3J1?N!uZ$Q;mO3SAh!#NCNh!#l>$Ai!sz,AeQACO3SAj!#NQ1!#\,T!s+$!}h11!$3`,!&>T&|!$3`%Ak!$d[-!'[W$Q:~Q!&=h,!#[E%4Q6!#\?$f5!#9D%lO2SAm!vE&nQ!#[\&@|Q1eQAm!#3W%oO!$oxT!#[O+!#[M7A!&>E$;fN!#[Q+O9!#;B/!#[L3!#6H%FO2SAp!u&&q!#[W1Ap!u&&r!#6n7I!#6n0JQ>M!#[W2!#6Q%yQ!#6F4!#E;5?>Q>h!$M/,hQ:bO!$z>4SAs!#ECg!~Q%t!|M`!{p%!$;='Q;5!$$_O:!#BO=1!#BO%uO2SAv!z=0AVQAJO2SAw!x$$!#<j%NO2SAxO2f4O2!#B,C!w]%!#;S'1ZQAL!{-$O2SAy!xf&zO2QAM!yv'N!#rm1!#V90Aq!#V9-!yI:J!yI1NQ>Lg042LSA{!sN+6VQ1u!%_[,1eQ;vQ=LO2SA|!#=U,NO2!#L+$c!#B}x!#Jr0!#Bzd!#6C%!u>$}O3SA~!#5|GA~!'9<,u!#y>+!'{zDB!yh%SQ1sQ!#I,%!#C2-!tX$B1!#W+$B1!t'%!yO0SB2f0QALfNO!$lp/SB3p+05MQA|QB3O!$+X0!$cn3!%1wIAj!#Vl+!#:#+5!#L[+A}!#vN%!vT'!|rESB!&5%&!#W$&!#7c%0!#F$$B5!/fL$A;O2SB6!yg&Q1eQ!s@$Q2CQB1!#WF'!|Y+SB7!v6$!&8r$!v8/!#VrEA[O1Q33!#Ud7!%9+LQ33Q1eQ?0!x5$O6!#WMZF!uj&!tb=!sO&M!#WHAN!~81TQ>K!}M_!'xy-!|r@!|c%OO2!%2L/!#L6F8;Q1_Q=Of1!#Ke2!%?;+[fX!%zv4B8p+05L!xh1Q1_!#<B&P!#Ko+S!#5\7T!vJ1ZQ>J!$00/!#4tl!/{2@!#YH%!#d+'SB9O7SB:!#X,N4OQ89!#I[%!wR%U!$-j,!}[F!&S]+f1!'xg%6O2SB!}I$!#Tc%f1!s;$!t&$!#:x3!$-N&XQ7|QB8!%Cz$B=O2QB=fO!#as2!#P]'Y!wl,V!wl8Z!wl1_Q>I!#tyA!#Ob'A\QA0!#OT<!sM'@m!#t]e!#s4E!y39?V!xNA?N!#M80B>!%/U^!yq%?!#Krf!#<9']O2O3SB@!#KS2AF!$[h+AAO3SB!s'$BQAC!#95,!t8EBBQAf!{B&!tI2\!tI%C!#Kf1!#s9ZSQ!%Q1&8DO2SB!s'$E!#KQ-!#m:$!#s6/]O2QAo!#BQ$An!s;&\O!#r|M!#:b%QB=f>fNfO!#^o1!#JK2XO2SBF!tG$SBGQAr!tJ&qQ1eQBF!tK$SBH!|\8!%040=`Q>H!#Z;8?1!t/$f0O2SBIQ!#Z0'?1!t-&JO!#Z0>!#YP4@2!}>=@r!}3?!$cyD!$3kD!{Y-!sj;!$36N!|EW!|/%!$1>O!{?4!#T#T!w\0@xQ!%34,!{2%SBKQ@yQ@!&l4,4!{;%!#C&$5f6!&k;$SB!&e5%1eQBL!$1>%!sS$!{S?!#ST=!#SN:B=f?fOp!%DH9!#SJ1BG!#S4-!{\:`!{\1aQ>G!#S%2!{J&yQ!{?<!zu+A1!{-/?~!zs8!#RpD!#RFW2Q!$<~/@t!#8[D!#8<a!zu%!$'WI!$'I$!zu2!#zCM:VQBK!zG,2!zG%@B!xO&C!s;&!z/9!#zQ,!#6M&@fO!'4f1!#S40BG!#S4-!yT:!%9c0=cQ>Fg043S!$&G7xQ1eQ;w!#5{%MQ;y!#HN^!#4e-!#RYa89!&?e$B!#gmHBN!&a_,s!#RNM!x8$SQ1sQB;!#RK0Q26f1O2SBO!#RK%O!t$%!#Im2B=!'d/+!w|&!$'5+!3Lf%;x!sb&e!v}I!ua@C!#RQ+:MQBN!,8uUf0!x`$Q1eQ5D!ub&0O2SBP!#Ql+!uQ$!,<e7BM!$%|$4a!$%|%x!$%|/y!$%|GBJ!$%|B2!#QUZXO!}'&!$%|Gb!#QZAc!|^1fQ>E!#N6~!#N6B!$$X%HO2SBQ!#H4'RO7SBS!#NAI!$Uz,=d!#N6b!tX%TO2SBU!%Ol$=d!#N-?!%kT1B=!#G;$VO2SBWQBVfM!#N<;b!#N<+e!#5R7f!wr1lQ>D!$-p+A9Q6mO2SBX!u8$TQ1ZQ?!$#S%BY!$-M?!$-#iBR!#;FD!$+VJABQ!$'r'!$'d5lO2SBZ!#^8,!$'aP!s+$!#h05BTO2Q!$'3$AJ!$&y/!t?$[O!$&yOB!3&~$BVfM!$&Y:ZQ;y!wi&\QBX!$&N&q!$&N$B]QAQQ6m!#:S^!$&&pBZO3SB^!}O+!#yGAB^!$&&U!$%w4!wC$`O2SBaQ1_QB`!$%w5Q!$%j8B\QB]!$%j0k!|u,j!|u8l!|u1nQ>C!%a[/!,MS+!#kR$!s0'fi!}D&!sB-!#:3'!%vM&!%X':!&j&-!y=064!sv-!%X;%!s80!$0Wy!#7RE!$6{-iO!&$S,Bb!%_v1!#@4J!%YD$kO2SBcO2Q!%Y22!vC,p+05QO!%Y:V7=!%X?<!wl+!%YBT4Q2g!%YBD=m!#<}An!z:1qQ>B!yk'eQ6mQB\O2SBdQ1!$111mQBYO2SBe!$?p$BfQA[O2QAZ!#8E6!%vW5!#y]5!$0K$`Q:bO!%u$6!#_uM!y|:A_Q!'3j/!sdQ:pQ!#_d/!#Me:!'5787O6SBg!#_AG!#q4&BAO3!#^:1B^QAdO3SBh!#MzS!s+$m!#:,-i2t4__p!~|%t!wp61SQ4\f!,n/$f5QB!'50$f7!xu,1ef2!#q|%iQ1Zf4!#9R%jO2!#{[&!sJ&lO!'Cd%!sG%!}$$l!#:}Cm!#;'-!s+$t!#A/%!zD'1ZQBV!#{z&B!$x3$Q!#{z&1_QBVQ8HO2QALQBVp,1SfMfN!#VR11eQBd!%6u$BnQ?KQBdO1SBo!$'15oO2SBp!{Z&q!#_d2p!sk&!#|f8q!|y1rQ>A!#_d5Bf!#JY$sQ!#_\'Be!s~&t!#WC,!s`%!}P/Bf!%F9$!%F/?1rQ!$9hO!$87[!$7bH!#HB,uO7SBv!#CVC!$6wC!$6JgB!+9B$SBwQ4MQ!$5bI!$5T$!}R2!$5Fl!$5,1!'g8%!$5,9lO2QAlO2SBx!{z%!$4x,BxO!$4ms!|k&;fMp!$4m:BnQ!|b$!#`Q1!$4_/!|I:r!|I1sQ>@!#`Q3!|?%yQ!|4E6OO2Q?z!#Kg>!$4Kh!{:%y!#_h`!&sV$!$4KyHO2SBzO2SB{!y[0B`QAJO2!#6M%!$4>PBmO2QBW!#6n'!$3x1!xu'!#_r1!$4$/!xu:!%F|0=uQ>?!xP0!&;UF!$'|B[!$'|'[!$'|'[!$'|'[O1Q5ZQBV!$'t0!y_&!$5W-mQ2!&n&,Q;yQBdf[!#Gbx!#Rg0!#H1_K!tj$1!$4QO|!yk%Q1s!#R/$!#m|-!%IB3SB}f0!#W>$!$4>1~p+05L!vH$~O!$4>hBh!#`k+B^!$4>+54!$43RC!|K+!$43+f0!#P9$C1QB!$yI%C1!$3y$f!$3x6C2!up$!$3xWBe!$3xg5ZQ?!$3p3!}H'!#aIL!%eL%!$3xDt!#KEA!%NY0=xQ>>!#75yA_Q52O7SC3!#>]e!$#j+vO2O3SC4Q4MQ!$LX'!#7KhQ4\f2O2SC5!#oz+1!t@$SC6Q1eQAw!$8E$!#7CK1eQAy!#Hg$74!#ji$ALQ8DO2!$DM:!#F~1<]O2SC7!tS&8!#F~1C7Q73O2SC9!#7d7x!xZ1yQ>=!$#d7p,1S!t0&:f0O2SC;Q!#G2$74O!$#]>@!#~tO!%b8C!#~R~!yb$!yL%!%0jX!z=%73!z=%<!#EI1!#~f`!%`#2f3!wU$Q!%_g&@E!s;%7!-Jb%!#DrLQ!%_:1!#D90C8!#D9-!y\:y!y\1zQ><!#D92!yF&y!yF:!#<h=!x4]!#C#+!x4A=Q4MQ!wv-!#]?D!wL+0!wL%7<O!$&g&7<!%#:'0!wT/!-1]:!#BQ0C8!#BQ-!w5:!%Ra0={Q>;!#bz/4Q5[fXfXfl!wL%f!#l|$IQ1rfY!&;_;Z!&;_4X!&;_'X!#bBa!%#7,!#aAH7j!#a/1QA!&JmS1QQ74!#_t;fY!&;3V!x@$!#`oB2!#<PA{!x/1}Q>:!x/02Q5[fUfUfm!x/&U!x/,V!x/<W!x/5U!x/+U!&J`D?9!$yx-!$z<1`Q!&le'SC!&63'O3SC>!$02O!}@@!,[-+4O3SC?Q!'AG-SC@!#XEY!#XBB!$jf-!#?w%A!t9xwQ!$ji/CBQ@a!&K;3!#@2O!#@%+_Q27!&_B$!%@w$CC!#pP$!'Cu$f3O2SCD!#pc&U!#ax$Tf3!%5F&!&kYK1TfW!1t/$CEfZfWf2p+05!'_`%6!}YW2O1SCF!}\;V!}\X1!}\F|!}\B}!}\0>1Q>9!}\06Q5[fTfTfk!}\&T!}\,U!}\<V!}\5T!}\+T!#r%~!#r%Oo!~;%G!zj+H!#r+_qO2SCI!#r+5fVp+05PO!#q|W6!#8'<U!yMX5!yME>0!yMA>1!yM12Q>8!#S>K!#62U4!%TR1CJ!wm+CJ!$=AO;CQ!'p4&!~X/f0fV!%;|$K!$-4;2!#|='>!%\b7>2!v31!',?'!$-9'fUfXO2SC!$ee$_!,`Q$4m!#4|%!|X&!sS%!sJ'f0!sB/!w%a!#9R,C@!vTPCC!#6z%1!$uJ$!$Y@6=f0fZfWp+05J!vb264QCK!u_%7b!s1%!#==3!uD_!sH;A!#]2C!z3@LQ4MQC!#M<H!#=^$!&jK1!#;&VCCQ!#:a+X!'Wq$3O2SC!'uD$QCL!&iN8!#:c4!#:Y$!wV$p+05TO5SCM!#402!'_Y%CKO2SCNg045mSCO!s9%!z,&!wa40!u{&!#^GF!&pW%!{4%a!'}PD!,3^%a!+W,3CP!yI~!yIjg047;!x3$GO2!yST!#9~'!ySSSCQ!yV8g047^Q1qO1Q!yT-!4lj$!yTASCRQ!yB24O6!#4a$QCN!#4b+e!$i0+>5!#5v+6!#5v77O4eg048;!#5x$O2O6!s$wg048\SCS!tJ/!'>6%YQ>aO3O4SCTeQCTg049c!t[$!tw'[Q?3O3!sU&>7!s/'!'>w&!'?B'!'?u'!'@H'!'@k'!'A0'!'AM'!'B7'!'Be'!'C&'!'CG'!'C}'!'DP'!'EL'!'F+'!'F\'!'Fy'!'G>'!'HV'!'J''!'K''!'Ks'!'L8'!'M$'!'NX'!'O0'!'OM'!'P,+!'Ef'!'RB'z!sA4!'Sm'!'Dq's!sJ4!'V9'!'WM'!'H{'!'IT'!'Y3'Y!#<&&O3!s$wSCUf0O4Q!y;+[Q?3QCUO4SCVeQCVQ8!%YA$!-p0%5^Q69O2SCW!/uA<5^Q6:O2SCXQ6<O3SCY!sG6>O2SCZ!/^r1SC[!sQ6?O2SC\Q6CO3SC]!sG6EO2SC^Q6HO3SC_!sG6ZO2SC`Q6\O3SCa!sG6dO2SCbQ6eO3SCc!sG6gO2SCdQ6hO3SCe!sG52VO2SCf!+#k'SCg!sl6KO2SChQ6PO3SCi!sG6SO2SCjQ6WO3SCk!sG6^O2SClQ6bO3SCm!sG6jO2SCnQ6nO3SCo!sG6pO2SCpQ6rO3SCqQ4=O2SCrO2SCsO2SCtO2SCuO2SCvO2SCwO2SCxO2SCyO2SCzO2SC{O2SC|O2SC}O2p+01fQ82QCYQC}!1ym$82QC[QC|p+01^!s4$]QC{p+01Z!s4$_QCzp+01!ys$CaQCyp+01J!s4$cQCxp+01B!s4$eQCwf}!s1$gQCvp+05X!s4$iQCup+01R!s4$kQCtp+01N!s4$mQCsp+01F!s4$oQCrfy!s1$qQ4=fxQ1OO4!s$=!vQ,!{J$Q>!'<o&^!'<oP[!s-&!'<w1!'<oB!'=>&AL!s/&B!';e&!';v'!'=:'!$@h&!sG'!';v3VQ!';vZ!#|rC!';v&C~Q<]!+0y2CX!vX&C~Q<1Q<IO1SD0!sL4Z!sL1JO1SD1!sL4\!sL-iQ6BO1SD2!sL4^!sL1GO1SD3!sL4`!sL1[O1SD4!sL4b!sL,>6!sD4d!sj01aO1SD5!sL4f!sL,=!t|5h!sj-W!sD4j!sb-<!sD4l!sD->!sD4n!sD-h!sD4p!sD-i!sD&4=!#i+$!s$9SD6eQD6eg04;1QC~!#5E%bQ5k!#Cn$<9SD7O2SD8Q!0\%$D7Q5`Q<]O4Q2bQ!s=/1[QD0!s=56=QD1!sT6jQD2!sT6DQD3!s=6YQD4!s=6cQ>6!s=6fQD5!tA6NQ=!tA7JQ<W!s=6RQ=<!s=6]Q=>!s=6iQ=h!s=6oQ=iO4Q2iQD8!}_ASD9O3SD:eQD:Q82Q1SQ3cQ1!4Ls$1!,yi=!s%~!s%=}O1O1SD;!'cm2!s$,SD<O1SD=!sH=!s$GSD>O1SD?O2SD@O!$i#$!#PB&6;O2SDAQ1_Q6;Q!sJ%BO2SD!#d\$SQ5T!v^$!#7_%5~O2SDDO2SDE!sn/f\O2SDFQ1_f!'er&1|!tJ%GO2SDHO2SDI!sX0[O2SDJQ1_f!2\f'!5=u$DKO2SDLO2SDM!sX0ZO2SDNQ1_fZQ1LQD;O1SDOO2SDPO2SDQ!sS&3tQ1!4RD,!uJ%RO2SDS!uq0!#9N'O2SDTQ1!2$p/!u^$UO2SDV!tR0YO2SDWQ1_fY!tR$=O1SDXO2SD!s@$Z!t01!%a7,[!%a7&D!uo$\Q1_QD[!%&d$D]O2SD^!sb7!'PO6\fY!'PO8!t-%_O2SD`!t-$_!$;C$DaO2SD!2`K/!%k?$Dc!xg$V!vC&dO2SDe!uf0!uQ$fQ1_fXQ!x9%gO2SDh!tz1gp!+@a&SDi!vh$!s8'Q!wg%jO2SDk!tO1!s?$l!tO$O!tO&mO2SDn!sM1!s:$o!sM$m!sM&pO2SDq!tv0WO2SDrQ1_fW!w^$!|F$sO2SDtO2SDu!#CL$DvO2SDwO2SDxO2SDyO2SDzO2SD{O2SD|O2SD}O2SD~O2SE0O2SE1O2SE2O2SE3O2SE4O2SE5O2Q82Q3cQD@!#XG%!,1A4LO3SE!#ln/!#W;/!#iBU!26XJ!$;',!vN$E7!#d:&E!#V&H!#\Q&4j!$;#$D?O!$kd8!,3W+!ud$!$G1/O4Q82QDCQE5!s/$AQDB!uxc!#`$V!#\=$LQ12Q!-1G$SE:!#Yh$!'gh,!+lG-!#`wE7!$-`03z!}0$E!+^E&!w'P!{%%E:f0O!+9?%!#`[&1!0XH$E<!wD;!+b;$p+03PO3!z$o!w-:S!#k@F!%t/,!vqIE;Q5gQ!zc+!v[R!+UR$0!%r3%Q1_QE<!zo=!w0$!vT$O2!v[;!zw&EQE!s/$5TQDD!~D25V!+fb'+02n!wC~!wCR!+e`'!{6LOQ5gQ61!wCa5!+Y#$1_f1Q5~!wB:5T!vS>!w;&IQE3!s/$FQDH!w;21Tf^Q1]O2f^p+05Y!w<:!#~A,!$e^,!%<7%!&,s$!&K>'!%z{'2!%`O$!$'u$!$f-3?9Q:`O!$f-?!'\-4??!'\-/E=!+u0/!'Ov_;5Q!'O9G!xg@!&x~$9O2Q7;!%pH,!$'mX:pQ!'OU/!#:?LG!#lV'SE>!$=oW!$E/7!z\$3Q!'P<$IQ1rf3f!&:>$f6!&VL%ZQ1[f!/aX'_f3!t[$!$'|E!$f//!%$2&f^O2Q6t!1z0-!+Z%&!'Pm'^fzp+03h!z}%8!{f6MQE2!s/$JQDL!#3Ox7c!#;51Q!#:MR7!&{-$!2R^6!}]%]!-b$$E?f]p+05Z!#5v~!#5v,7e!z@XK!%-M]7i!#5M&DK!#9i<1Uf]O2SE@!v-8!xi&QQE1!s/$NQDPp+05T!#ts3!%J41nQ!'\n>!'~QD!'}UD!'|j-!vnLO!~0-A!#zyZ>pQ>s!$g'$DO!#z_E!'zw/\fyp+05U!'Ze1!w-%SQE0Q82Q3tQDR!#I42!,Oo/3<!zw>!wY8!'Hb+cQ?fO3!wd=!#8r$E=!+'Y33!+'Y%!#8i\!wpA!$>P'3!tv$q!&%2-!#C@6!#9QV!t2$>k!&#D4:q!&NaL!#HTD>k!sr3E!$nJX:!#9/41!$KT%5<!3-8'!s:&!#zk$Q?FO2!%XZ'!#EF/!#9/C!,VC1!5/b,p!1f&%5Up+05VO7!z~6VQD~!s/$TQDU!#Mg~!#Mg9!&t3$!#MR:Q!#LjU!&CW%!#Lo'!#9O94{!vR-y!#HB~!#HBM!+5$0!#6+T1~!%ACb!+2o$!#9{$1!#HJ:!#5u/y!#9v7ZQD}!s/$WQDY!#HI2_f[Q1bO2f[p+05X!wC~!wC/>n!#=gWX!vq^!'gV$_f1!sm$!vj8DJ!u|8!ve&^QD|!s/$\QD]!ve4!#aI/]!#aI&EB!$b~$EBfQ!vy~!vy/!%~r/A?!vGUAGO2QAu!#A%;XQEB!uI8!vF&bQD{!s/$`QDa!vF<!#d,39]!+5P7EC!vg%D!%//$EDf!#X`p!%LV,BR!vKPBUQBz!vD?D!t~8!vD&eQDz!s/$cQDd!x{c!2w2+AT!#a>P[QAW!u:5Q!#ce~!#ce;!&IA$!#[uX4jQ!&Hz$!#[g8Q!#cH7hQDy!s/$fQDg!#Ve5!'++O!$XW[CB!%=-1Q!%MteQ1T!,;x%2O!%\w'!+Dr$EEf4O2Q>t!#HI@!s+$sf0QE?Q1TfZ!#Z?$]!&aL%!#L\$!y<=!v\T!$B3C!'-3,!#VM$!#KCVCCQ@d!#KC%G!#KCEE@f]fZf5!ue%!#K;6kQDx!s/$iQDj!#5D5g!#V,%Q1kO2!s5,p+05T!#8`~!#8`,!%J=/EA!#8`TBc!#<%'O!#Rj=X!uU,!uaB!vZ&nQDw!s/$lQDm!#5Zl!#K#E!'U;+!v'HSEF!#6/+!ua%Ax!v$7SEG!#6:~!#6:<78!#6:cx!#6:OqQDv!s/$oQDp!x&mB_!#:^RBa!#:^~!#:^N!%Yu$!wJ_B`!wJPuQ4=!s/$rQDt!#IO4YQ1qO2fYp+05S!#3r~!#3r,!$d'/!#IOLs!#IO]CI!#4L's!#IO:W!u|8O4!$@^AO!$@d+!$#u%g04=ASEH!$@f%_!$@fP\!s-&!$@n1!$@fB!$A5&D!s^&QD_!t6'!$@f&!$A1&!$&}+!sG&!$@f3WQ!$@fZ!4C%'!s0$!$@f$\!$@f'\!$@f+EIQ<HO2SE!,M1%EJ!{=$O!$3g0EHQEIQ<IO2SEK!sO&K!sO>JO2SE!$W$%ELQ5~!sO;KO2SE!,O6%EM!#nG$!sO8LO2SE!,T?$QEN!#gV$!sO8MO2SE!%w`%EO!#d7$!sO8NO2SEP!sO&P!uC>OO2SEQ!sO&Q!6CY%!sO7PO2SER!sO&R!#Ra$!sO8QO2SE!#RB$QES!&[>&!sO6RO2SET!sO&T!%M`&!sO6SO2SEU!sO&U!uC>TO2SEV!sO&V!w7>UO2SEW!sO&W!vf>VO2SEX!sO&X!tI==gO2SEY!sO&Y!sO>~O2SEZ!sO&Z!#3x$2!$CFA!s$%SE[eQE[eg04>EQEIQ!$CG$5cQ1rO2SE\Q5n!,be%<HQD?O4SE]Q2bQ!s@0I!s@&^!s@4JQ5~O4SE_!s@4KQDGO4SE`!s@4LQDKO4SEa!s@4MQDOO4SEb!s@4N!tP&c!s@4OQ1!tP$d!s@4PQDXO4SEe!s@4QQ8DO4SEf!s@4RQ8HO4SEg!s@4S!tP&h!s@4T!u`&i!s@4U!uF&j!s@4V!st&k!s@3=g!s@&l!s@4~QDsO4SEmQ2iQE\O1SEn!#5^DSEoO2SEpeQEpQ8!/W5$!yu'!#5t'^!#5t'^!#5t'^!#5t'^O1Q30f0O6SEq!zD&q!&9<&E!6>m$!#9_$!t&Y!&$%%!t/%!/:N%Es!#3^%SEt!t/%SEu!t2^33!t,%v!t,&v!t,+w!t,'x!t,^5Z!t,%y!t,&y!t,+z!t,'{!$=C$E|O2SE}O2!$M\$?N!t2,f0O2QErepB0124Q82QEuQE}!sO%@fSE~!tT,!sR%t!sR/xQE|Q1rQE~!tq,!sM%w!sM/{!$v?%E~!u6,!sM%z!sM'!#??+!v12g04B>SF0!#?$%a!#?$P^!s-&]!s-&!#?8%!#?$B!#>w&EB!s/'D!t6'!#?$&!#?r&!#Qh+!sG&!#?$3Y!#?$[!xsD!#?$&F!|<&3SF2!x}%F2!'9[+!|96F0QF!{l/3SF!6Y#%F!6Y#,!s_<!{A$3SF!%J5%F4!sZF!zn$3SF!/O&$QF5!sZ1!#9Q+SF6eQF6eg04CC!xe&`!xeQ!x]2!x>+!xeB!xB+!#hj,\!'Bo&!sA0!$Jl6]fZ!-d//F7!$Jo0!u%'V!y-,b!yX,]!yX>X!yX\]!yX+]!yX+]!yX+]!yX+Q!#8H130Q26!s=5!,{m'~!sY63!s=85Z!s=%!#9/,2SF8eQF8Q82g04DLSF9!$m$%_!y?$ng04ETSF:Q2`Q<qQ2lO4SF;O4SF<Q1SQ!sU3Q!sP%=w!sP&=O4SF>!sP><r!sP&?O4SF@!sz?7!sP&AO4SFB!sP?H!sP&CO4SFD!sP?^!sP&EO4SFF!sP?p!sP&GO4SFH!uH?pQ!,L}$2gO3SFIQ4WO4SFJO4SFK!s^B!,IL$!'>J%3SFL!sc&MO4SFN!scE!'nI&[O3SFO!sc&PO4SFQ!scE[Q1UO3SFR!s^&SO4SFT!w-A!sP%UO4SFV!v\A!sP%!s'$X!tZB]Q71Q1LQ6LO1SFYO3SFZ!sf&[O4SF\!#<:$F]O2SF^O2SF_O2SF`O2SFaO2SFbO2SFcO2SFdO2SFeO2SFfO2SFgO2SFhO2!%Q//1!%9y$TQ?y!&5d$FiO!%37&!#`q$Fi!#WI%EFQEG!$Rp/NO3SFj!#ZQ~!#ZQ9!+8X%f!#ZQZ!%\C$x!%Q>$!3a]8!$Rk/!u_$k!#W&1!+5q'!#9V&!%\_$F1!+5Y$Fl!%bK$!%RU&Fl!t=,O2eg04FZSFm!sV$!%<p$`p-0Q5q!x{&F;O3g04G_SFn!yD0i!sG-SFoO4Q!sl%FoO2!/Xt0eQF<eQ82QF>QFhQ!/kd+!'Tz$QC:!%'S%!#fA~!#fA1!%VD+!#agQ!w&'f1!%V3%!#_U5!zK~!zK=!%YA$!zK_C6!zC:Q!z34!z'6!~h$p!v3&!z''p!%Ym$!z'&!y8&=w!y~7=O3Q!yy;=O3SFq!yy,q!yy6>!yy%@QFg!&6C,vf\O2SFr!#3k/!&/#%vf!u&$s!$6w$!%:0&!#3z&!#C3%rO2SF!4AJ&Fr!sR,SFu!#4@%1!$80&!+'g~!+'g_!+jQ%!+]X&SFvO!&kt[!+'j/XQ!+]#M^!+]#96p!#xb&XO6SFw!z&/SFx!#|I51!$A[6:`Q!+{~D!s+5!$AW&4Q!-`YA;!$At\:pQ!3kB0!sdP!&:YB!-_9$!$BDM!yo/!$BOD?W!$BO'!#3d'SFyO!&0l\!$S`:rQ1Sf4Q!3lz$!$SW$Q:x!$A]&!,/^%!+2m$U!#;x2!z9>!s+$!-UJ%!s+$!&Nq%3tp,1S!zU;!2{o$N!zZ$O!#pN2!~j&XO2SFzQ?KQFrO1SF{!#<v8dO2SF|!sU&}O2SF~!#3W&|!#3W,G0!#5z+<r!#5z6?!#5z=?O3SG1!#5z'G1!#5z5@!#5z$BQFf!#59+!'h,']!++o,G!'_c%!#7p&G2!'j}$!#=?3!}>5!'e@'!$^9,!'e@f!|BPCBQ52!#sSK!+V8$!'n}'!$+MY@cQ1SQEE!%`B%!#>f%!vg'!zb@!$X/%_Q1WO2f_!wW&_!wW/3!$/b$\!+2q2!$/]]!v|E!+6jJ!'sP%f!v`e@d!z0%f!z/-!vYFQ1Uf_!vY$!vG:!#@C7=4O2SG4!{Q24!tH,!#@C,7!}G7A!}G>AO3SG5!}G,5!}G6B!}G%DQFe!}G0!'E&'EB!&H-&G6!'E&$G7O2SG8!t{'6!&#y$!#3G$9!x}3!&`{OC!'/oC!#@B-!|_E!&'Y'SG:!$61[5Q!,Ad$1O2SG;!v@0BiQBkO2SG!'kK$SG=!yAG!$GR0_!$GR&G>!$GR$G>p,1SfSp+029!yY1SG?!#?r5!w%P!'MC,!#4~P;5!'ct$G!&e%Jg!#=F0GA!$=mcAvQ!'i,&4k!'h{&GB!zG'<!zG,!wKA!#<q-!x=%G>!w?13NO6SGC!}uEFO2SGD!xl&E!}x,D!tZ,O2SGF!}{+H!}{7C!}{>CO3SGG!}{,G!}{6D!}{%FQFd!}{0EC!&{v%!te&EC!&|C$!#RK~!#RK7!&~T+!#RK\!u@%!#P&4!|a%!$M^+_!$M^7GH!'?f$GHf!$?^p!'BJJ!';&%!#R|W!'A{,!x-+!v#9!{4%H!u_8!{$9XO2SGI!y>1GI!t6,!#9w,^!zz7E!zz>EO3SGJ!zz,J!zz6!#9n$FHQFc!&bY/1ZQED!#9q'!$\A$!#SE1!sK$!#lo::6!'Ik2GL!%8Z+GM!t%+N!&LU$!}a'O!w@$!#T/,GKO2SGP!v9'K!sU,SGQ!#;5~!#;5S!&Vz'SGR!#;5]!#;''Bl!#:mO!wI'GH!w%%S!$WY$GSp,1SfR!#:n7T!#:nb!&Sf,!sH:!#:OJ!&Sq$!#:O,U!#:OcB{Q!#:='Bl!yO,!#:=SS!vf13N!$Q10SGV!#Oy$GK!#OJ$GWQ?KQGKO1SGX!#Oy7=oO2SGY!sU&Z!~Y,Y!{u1[!~\+p!~\7G!~\>GO3SG\!~\,\!~\6H!~\%KQFb!}$$!tv'7C!t`%7!4Ap$O!sA'!#p`$2SG]Q!4RZ%4HcSG^!tP+!,pm%!,7L$G_O!&PX,!#8&T!&zlg7!,Vl'G`!sVA7:!#8q0!#8sCQ!&z^3QAx!1Dd$GaO2SGb!xD&Ax!0'M$4!'}`=NO2SGc!ym/Q82QG]QG!4Lo&!v_3!%trO7?!v'$!'WO&!uO;QG]!%tb0g04IcSGd!xP+!1FD%!#@LjG`!#?zRGb!#<j4!#k8~!#k8<!#^]$7@!,/k$GeQ!#rkdGaQ2C!#?I;!#kN1!y-&5Xg04K2SGf!$#w'5[!#3X%!+i_&CO2SGg!-zP+GfQ3D!%v]$KLSGhQ!-}H2;9Q!309$5{!-},e4MQ55!z9Dg!-zO2SGiQ!0Ly'7C!0Ly17CQ>eO2SGj!|d$+04ff1Q!0IX'7C!/},%1O2SGkO2SGlQ1_QGkQGjO2SGm!#5,$!s<+!sy%!/8u$O2SGnQ8bQGlQGm!sJ3!0Cd,2CO1SGoO2SGpO2Q8gQGlO1!0Hs=8i!tP$k!'>`%!tg%qQGjQGpQ!0HA^8nQ7CQ7!353&7CO2Q>eQGoQ!0F'M8p!xe-SGr!0Ei%0O4QG!&Q_&!x{41!#j4Y!#4_@@Q!,:6L!&t~$GeO!#ix4!#aU9J!swG4`!sw+SGs!#?tH!w-'!zB%A!%MP$_f1!yQ$A!yu+Q1SQ;B!$g2$4!-Md$Gt!#?y4!0,2'3O2p,1Sf1O3SGu!~d-d!#tb%!/fK%O8!$V22Q!#~3$!#:5$v!#?P'Fl!#:2-!{o$!#=k%Q!#=f,1QQGvO1g04KnSGwQ27Q2g!-&=%!#=}%!#Kj%!#?l/FIO4!#@<4J!#@<=JO3SGx!#@<+x!#@<5K!#@<$NQFa!#Kr%!#w~+!#Kb,Fs!+HY,Gy!uX-:?!uX3`Q1Qf0O1Q!uR%!+xV+O2O1SGz!uZ-!v~$!#K_$SQ!#x`/!t;,{!t;@!vm$FrO!'HY-!#A_$|O!#js3!#jv4?:Q!,X}'SG}QC>O3SG~!#yip!,}9C!#z3P!}49Fv!#gtAN!#J&0H0O!&}eZ:!vp0?DQ?E!&_G%!|-+!,@%1!x<+H1!#C72!s+5!#JZ0!,|+/!#{4>3>p!#{9+8SH!'S9082Q:?QG|!#C~I:>!#<A;:?!,b51!#CO,F!$?f+!#|R,!vJ,!#m`,!ypF!yNOH0!%;Rh5;O2SH3Q!,^@%!'5''f3O2SH4f4O2SH5!x@/6!#OfD!x2G!x,&O6SH7!x$0!#Bo&Q!#Bj,!-2j'!#Bo-!tb-8!#Bt4Q!#Bo8!s95!#Byh:!0v5CH!/@u3SH9!#By+Fs!#By1FsQ3D!up+1SH:!#;<$p+04b!02M1!6$'%I!$Jw$!s:,3SH;eSH<QH;!/-z/a!sV-_!s:-3SH=eSH>QH=!/-}/b!sV-^!s:-3SH?eSH@QH?!//$/c!sV-`!s:-3SHAeSHBQHA!//'/d!sV-d!s:-3SHCeSHDQHC!//-/e!sV1!s:+3SHEeSHFQHE!#FC+!$3m$dO2SHG!0ez$HHQ!0h''HGQH:O2SHIO2SHJ!#9n$!sG2!z$-KO2O2SHLQ8bQHHQHJ!sR4!#DB,!s]&1SHMO2SHN!#F[$HH!#F[B!0g{$8jQHIQHN!#FPbHGQHG!v]&HGO2QH:QHM!#FPQ!|F7SHO!0eE+QHL!/210!/,,,!u-/!#=#$C=!s/&G}!$$b+O3SHP!};+!&uXD!#WwW!'E9,4OQ?NO3!,V-$HQ!#GRS!sl%HQ!+]i$HR!#G`5!u/9!,&{P!#HL_!u_'@6!'ZX+7O8O8SHS!$3@T!x80!|l+1e!511$!#9&$T!#H}/HT!|L/!%gq$!#>z,!,pg%HVQ1_f4!&w<$;6!#5?%!#9Y,SHW!#9b?nf0fj!#9_,!#Ig$=O2SH!3Q1+!%1{$c!#3c$7SH!uo%;i2u6__sat!#7=$ui2v!s6%!#fg$vi2w!s6%!vA%wi2x!s6%!vK%x!s+$!02RU!#K,%FzQ!$4b'SQ!$4D/!vW,Z!#G;E}O1Q!#H</!#Jp3L!#Jp6M!#Jp=MO3SH[!#Jp'H[!#Jp5N!#Jp$QQF`!#d-/G!,+~+F!3m?%H\!#d90!#=`'!sC$!#MQ9{!#Ib4H^!#Ib7!#I>~!#I>{!#eUE!,UZ'SH!'JrA@V!#eU3!#IhzH1!#Ih/!x0$`!#IcYQ!#I34H]QH^!#f3f!%Wy%b!#B}C!#f3'SH!/4u$!#I`/G{!#;I+O!$K7~!$K7OH_O!$Jbj!,[HK!$J:0!#Lc~!#Lc3!#=pE@NQ:=!$GO1!{gd!#M6-H6!#7>+!#LxKQ!#LR1!#Io-Gy!#Io1GyQ!#Ib2!#I8$!#Hf$!#H<$!#Gj$!#G@$!#Fn1HK!#Fd%b!#Eo,K!#Fd%cO2SHd!#Fd%!sG1!uM+!#Fa$eQ8bQHbQHd!sO3!#FL$f!#FL%b!#FLLcQHf!#FLcKQHK!#FL&K!#FL'!#Ea0e!#EaG!#EC~!zQ$HR!#E&ZR!{+$!#E#4!#C;iHU!#C'0U!xk1Q!#BLBQ!#Ar&!s+$!#dy$!0Nb$!~{%!#AJb!#eQ-H!#}p+F|!#9_%g!#?-,!#>v9HZ!#bp+[!uU-!#eI?O!#AW6P!#AW=PO3SHh!#AW+h!#AW5Q!#AW$TQF_!#AW/H\O2QFu!#AD+!&D5$SHi!uG9\!#A?5j!#A?~!#A?~!#A?X!,cd&SHkQFy!#@m~H!/SU%@E!#@bmiQHj!#@bf4bQ4M!/Qt,!#@b;i!#cA<H\!#@_~!#@_[k!#@_l[!#@_~!#@_~!#@_0V!#@_~!#fo$H5!$5H$!#@gp!#sM%[O2SHl!#@r1Hl!#@r`!#_R%!t&$m!#@}%n!#@3,m!#@}%oO2SHp!#8w%!sG1!#@}1qQ8bQHnQHp!sO3!#@}$r!#@}%n!#@}LoQHr!#@}cmQHm!#@}&m!#@}9q!#@}~!#@}L!#^N'4bO3SHs!#A3Zs!#A3~!yR%T!yR&t!#A>0t!#A>~!#A>bgO2QG0!{2&!#>b9g!#A'+U!uY$!#@~@R!#@~6S!#@~=SO3SHu!#@~+u!#@~5T!#@~$VQF^!#@~%G8QG9!#@v'=C!,'0$Hv!#[787!'e'&!#@q$wO!$icB:a!'Mb<@mQ!/;I5O3SHx!$0KM!,5iD!-}/[52!$\C$Hy!#AWBG:QGAO!']wR!#8G-SQ4\QAuO2QG;QAI!yr,!#8U$AKQBjO2SHz!'e,%!|<'z!$Zi-!#<BE!%/X$!$`U0!$I&5Q82QHvQH!0h-gACQ4MQAf!#AJCv!#AJ<G7Q33Q!$b@~!$b@&G!,MTOAjQ4b!#>B^!$b%9!$ao+=!$NXPQ!$aO0!#}J733O2QH]!#}0K!1Z#+QHa!#{i+{!#?7/!$kZ'!$gf-^!$gf&H|!$Wy%!$bl$H}!#?\2}Q8R!#?\+f!#?\U!tO8e!tO+~!tO0I0!#@%$I1!#?7+I0!tR$SI2O2SI!3#s%!sG21[!#?|%I4Q8bQI1QI3!sJ38cO2SI5O2Q8f!sH$1!1c8%I!#{a$!s1%QI1!1c8B!#@A-I2QI5!#@AbI0QI0!#@A%I0O!#}>%!s=%O3e!1`Q$Q8q!#@P,I4!#@P/!1OW%[O2SI6Q90Q9!x3$1X!v|$!z_/SI!1Z|01[!1OO3I!1Z|0!sh0!sF$9!u[,!'`34!&I%'!/8Q&eO2SI:!%-v5!sY&e!sP/!#9h-!#3F'!%-w-;!0Q>[!#{Cb!,3d'@9QAA!to$ACO3SI;!#C=YI;!1J\$!#{KJ!u7:@;!#oIA9Q!+}g-!t6-Gs!#PHZ!~</B5!+1o$!}w%<!#DN/I<!}Q+Q!+zw$1T!$5A$!&Ia$AHO!%#KBmf0!#3A/k!#3A&I=QH!8Yw$5f_!$aZ&i2y!#ya$!#VJ$yi2z!s6%!$iL$!1D2$!#EM-!#EA_GFQ1SQ!#Bu:E!#E1'=G!,6+%!#E1==H!#E16U!#E1=UO3SI>!#E1'I>!#E15V!#E1$XQF]!$ET%!$j5'GOQ1SQ92!$E4B[!$E/&I?O!$E/9GPQG!/2h%!sv5!v'%K!#Ez/I@!#Ez4!#E6O!+C=D!#E6D!#DoERQGU!#DodBz!#Do7B[!#Dl$IA!#Dg'IA!$dx-!#DgM!$jN-!#Dg992QI@!#_3gL!#xoH92!#Dg=KQ33QGTQGVQ!#@@-GN!#r:2N!#?hc!$rR@27fffcO2SIB!'+4;IC!$rX&ID!#@/%E!#?B,D!#@/%FO2SI!,GX%!sG2!#@/+HQ8bQIEQIG!sJ3!#@/$I!#@/%EQIE!#@/&E!#@/+EQIE!#@/OFQII!#@/cDQID!#@/&D!#@/+DQID!#@/:H!1IL+gfdO2SIJ!%dF,IK!0F=-IKO!1IO6iffO2SIL!w^2!|#1!#A>/I6QI7QI8QI9!0FU/!0Ai;!0?3,rfoO2SIM!$xQ2IN!0?6-IN!0?6:tfqO2SIO!sf4P!%#4$IQ!u/2!wR/!#AT$!#A]5!-D/'a!#A]T:g!#AX~!#AX-!+@x'!&u_$2:O2SIR!#A]%SIS!#AXZS!#AXg!#4|EIR!tkHIRQ!+VA-!t`F!st?!2F#$!-qr'!#Bv1!#`IjC1!%9#$I!$>f0IT!#By+1S!/&-$f4!&-Y'TQ26!-3=$SQ!$>k&:v!#:4I!$>a'!#6t2IQ!#6N$UQIP!$>q%E!$aZ%=ffp+05e!&e}&i2{!#C@$!&x$${i2|!s6%!%K\$|i2}7!s6$!1g,%}i2~!s7&!'za$~i30!s7&2pB2130i31!s7&3!s7$1i32!s7&4!s7$2i33!s7&5!s7$3i34!s7&!wH$34i35!s7&!tv$35i36!s7&!tw$36i37!s7&!tx$3!uF%!#E>\GWQ!$|~&G[!#BA>ZO1Q!#C&/!#E93p!#E96W!#E9=WO3SIV!#E9+V!#E95X!#E9$\Q!&AO$!#@p'7!#^N'p,1SQFY!$f6/1TQ71!s;$SIW!uF5!+&P&!#D\$XO!$}%~!$}%H!$IO'!+A>%1O2SIYO3SIZ!}v&SI[!#P\G!si'!us%\!#]=2!$}XUf1!t^&]O2SI^!w<%f1!w:/!}`/Q!$}I4IWQIX!#DKfIYQ4MQI\!#DKBIW!#DK<!3N[%O!$}DiI[!#6IG!$}D,I^!#5/3!$}D~!$}DCIZ!$}D$I_Q!$}DdI]!$}DN!$zk/2!$zk22!$zk$I`!#Hn-!$zk+2!$xx$IaQ!$z#$I`O2SIb!#GH%!s<'!so%!$za'IcQ8bQIaQIb!sJ3GoO2SId!#yO$Ia!$zQHGqQI`QId!$zFc2Q7!0i4&72!$zF'!$ye/I!$Z~&!$ye~!$ye+IZ!#B7SI_O!#[N7!#?RFQ!#?@0f0!#3|%e!#??0e!$x~+!$xl6Q!$xXUp!t8&f!#9I&QFp!#9H2!#9=61QQIf!#Wq'FY!+<%%!#;j=FZ!#;j6[!#;j=[O3SIg!#;j+g!#;j5\e!&RTAg04LN!t-/!&Fo$!t1$O2SIhQF;Q2bQIhQF=!s/'?!s/'A!s/'C!s/'E!s/'G!s/'J!s/'M!s/'P!s/'S!s/'U!s/'W!s/'[Q2iQIh!&3<@SIiO4SIjeQIjg04MWp,2fxQ29g04NcSIkQ!0VVU!s%~!s%~!s%l=~O1SIlO1!s$~!s$~!s$5SImQ2bQ!/]^%!s/~!s/T4WQ2iQ2`!&;aFSInQ2bQ1?QD7O1Q>{QD7Q<X!$%}$!s<2[!s<8^!s<8`!s<7=:!s<8M!s<8b!s<8m!s<8t!s<82!s<8|!s<7>0!#W&$!s<&!vX=SIoQD9QEoQIip+05b!sr$!&B\E!&_T%!&HK2!&B\B!&Hj&H|!s/&GM!t6'!&Ai&!&CN&!&Ai$_!&Ai=ZQ!&AiKSIpQ;z!&Aj+!7zj'!s0$!&Aj$_!&Aj'_!&Aj%Q2!5[<%5`Q2Rg04P1Q<iQ7XO1SIqQ2b!y2$1!$}%%!s4'!$z@'!s9&D0!sB,!09E&!s4&[!s40\!s40]!s40^!s4,]!s~'!s8+ZQ<XQ>6O2SIr!s:&=m!s/'2!s/&>4!sU,>3Q2g!y~%<kO2SIs!sT'|!sT'!u'-<9!uB,!st'D3!sF'W!sa'<!sA'!t7'=>!ss'6!sA'5!sA'h!s/'i!t6-D!ui/<E!s40F!s40GO1Q2i!{C%3!s$aSItQ2bg04Q:SIug04R@SIv!0RL+>4!&Fo$IuQIv!0TS+Is!s=0!0\[%!v{-M!v{&!sM/!&AD$!$+Z&=3!sB0!0ia&Ir!sY3!$,&%!s^+WQ=1Q1aQ=RO2Q5`!t22!0jQ'!y,$<x!tQ5X!sq+!0Sc%R!siA!u<&iQIu!w67SIwQIlQ!&J3$!&`v'!&`e'!&`T'!&`C'!&`2'!&_y'!&_h'!&_W'!&_F'!&_5'!&^|'!&^k'!&^Z'!&^I'!&^8'!&^#'Em!s/&!&Lf-1LQ12QD>!#;?$x!&Ls<!sB733!s=85Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=8;<!s=8<2!s=9!uE9<4!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9!us:=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=%!&f@F!s$cQ2bQF:Q<q!s/&=w!s8'r!s8'7!s/'H!s/'^!s/'p!s/&FI!s/'L!s/'O!s/'R!se4!s\+ZQ2iQF:!#4<2SIy!ts5!#Nf$F:O2SIzQ!&Ow$!t~%<q!va%!s=3r!s=8=H!s=6p!sk9p!sk9p!sk9^!sk9^!sk9^!sk9H!sk9H!sk97!sT97!sT8<q!s=&iQIz!#<`@QIy!w:&!s%%D7Q1rO2SI{Q5cO2SI|QD7O2SI}Q5nQ!s4$!s/${Q5cQ5n!sV%!0go$O4!+d:%!+7J%!sYE1!sY'=|!sYK3!sY+2!sYG=oQ1XO4!$/Q$=t!t4HWQ2g!t4+m!t4HXQ=\O4!#Dx'4Q=b!s^HFQ=C!tl+M!sYH4Q8L!t91:!vZJ6|!uL'<`!sYK~!sY+^!vZJ!w5$5_O4Q<[!w5K\!t4+X!zt&}!zt>9SI~QCUQ4VQ5kg04SFSJ0Q4?!+RE$2SJ1Q5nQ!s9,Q!sU$O4SJ2!$&I$J1g04TOQ29QIkQImQ4WQInQIog04UPQ2P!#My%!1J#$IpO2QIiO5Q!+SP&8QJ2O3dQ4Xg04V\SJ3Q16!,`\$6f1O!38l$IQ16f2O1f1f0!+m2'5!'q`$2!s/%!0]g$J!1;]%!sI,!'[o$!s/$0O2!sc&6f3O1!sA$!1[|&J5QJ4!sB&4O1!'rb$!sB%g04W:!5uw%3!1[w8i382b2pB0138i392b1!s2$!#by$DSJ6Q!uM4J5pB1138!s+$!#b\$DSJ7f0Q1<Q2QQ1QQ2PO1SJ8!#fU%2P!$-Z'5r!sK%!uO$Q1<QJ8O2O3d!$M>%>f4f3!u#&LQ!1R:'1Sg04W^SJ9!&n2%c!&n2P`!s-&!#R\1!#RTB!#R{&G>!s/'!t6+!#RT&!#Rw&!#RT$`O!#RT<[Q!&m?Z!s|$H!s0'!#RS$!s:$2!s0&!&sq&J:g04XcQI~O1SJ;!z/%SQ2_!#f@%!:@&$4Ygg04ZoQD9g04\7O2QJ!$OR$2lO3SJ!-#t$=Q1J!z@%SJ!+UM&e!zi%!#hJ,1!wa%]:SJ>!#e=%aQJ:QI~O4!1[04c!#TD%a!3g$00!+Jl%!u5$^>!u5&?O2O1g04_@SJ@QJ:!s_$g04`G!sG&AO!3gp$O!,5E'!1Wp%!yM-Q!yH+d!yHQa!s-&!yP2!yHC!yo'!$G@-`!&tTB!2t,%!&t66!z@'!yu%a!yu>\!yu\!76v'!s0$!yu%a!yu+a!yu-BQ!yk0!y@+!y7+f!y78Q!y2+bQJB!y2:d!y2&b!y2:BQ!y$%QJ@QJB!ss&!xq9Q!1bVH!8SI%5!8SI$SJC!1^l-Y!1^l%SJD!+RX%!1b@P!8SH'5c!1b@?!2xg&!+Se-!1b@-!8P6$!sC/^Q1Qf!78+$!1b@7h!}j%EO!1bC9!vD&!|?-f0!|;3f!|;Qc!s-&!#bd%!|K'!|;C`!{x1BQ:;!|4;9i!|+7!}K'!vI+!sG'!|+4^!|+\c!|++c!|++c!|++c!|+-F!|+=!wT3!{{0dQJF!{{/!zG-!{d+F!{d/F!s\&!{d3!x10g!x1Qd!s-&!x92!x1Ca!wu1BQ9k!x1;::!x17!xr+!x1$d!x1>_!x1\d!x1+d!x1+d!x1+d!x1-GQJ;f1!x15!|k+i!#57AeQJG!#579g!#3u%e!3{E2!xQ&G!xQ/!#3J$!xQ3!#5/I!8Xk%5!8Xk$SJHQ!#4sY!8XV'5!8XV?!$g]&!#4s;!8XN8ff!#4s<l!#4s$I!#4sO!{b+i!{bQf!s-&e!s-&!{r&!{bC!|9&QH~!s/&IC!t6'!{D'!|T'!u}%f!{D>a!{D\!7;b'!s0$!{D%f!{D+f!{D+QJ;f3!{A51Jf6f1O2Q!w33!{>0h!vx&j!vxQg!s-&!w$2!vxC!wG'!#A|-f!'7RE!$Qt&!#B+:!wx'!zT+!sG'!wU4b!wU\g!wU+g!wU+g!wU+g!#3s,J!#8C/H!~p+4!~p'J!~p/!#=r$!~p4!x<57!$2T$!sV$m!#4]Ai!xE&k!xEQ!xM:!xECe!x&1!xE$g!'<qKhfeO2SJK!$[T:!u%'!x['!y[+!x[$h!x[>c!x[\h!x[+h!x[+h!x[+h!x[-L!#8d9k!#7R%i!#8d05!xr'L!xr/L!sP%!xr0!#8bI!8b[%5!8b[$SJM!#8bZ!8bF'5!8bF?fi!#8bA!8b>8fj!#8b;6!8b6T!|$29!|$-o!|$Bl!|$&n!|$Qk!s-&j!s-&i!sU&!|$Bh!{e1!|$$j!|$I;]!{wK!}d&!wF,!sG'!{w4f!{w\k!{w+k!{w+k!{w+k!{w-N!#5T/M!{`+8!{`'N!{`/N!wZ%!{`1!wv/m!wv&o!wvQl!s-&!w~2!wvC!xE'I=!sG'!wd;\!wdK!xq+!wd$l!wd>g!wd\l!wd+l!wd+l!wd+l!wd-O!#4]9o!#3M%m!#4]09!w{'O!w{/O!sP%!w{-!#4[H6!8i>%6!#T1&P!#4[Y61!#4['!8i%?fm!#4[A!8hy8fn!#4[<!8hqT!{1+o!{1%61!{1Q!$;G$rf!y='!{A&!{1Ck!{$1BQ27!v,'!#4%Ca!{CK!|e'!vl%n!{C>i!{C\!7G$'!s0$!{C%n!{C+n!#G-+!#3~-P!{%+<!{%&!wB%2!wBQo!s-&!wJ2!wBCl!w#1!wB$n!wBJb!wBK!xO+!{0'!sG'!wB4j!wB\o!wB+o!wB+o!wB+o!#3_,Q!#3#-!~C&!#3#-!$vX$!~p43!~p&1!~p&R!w~+=Q1Q!$=0$JSg04aJSJTQ!s%:!sh%>zg04bLSJUQ5[Q1efn!%L[/3!~r%Q!&5D$nO2SJV!--a&JU!$3$'!250'pfmO2SJ!8wP$3Q>zQ!t#/[!sz0JV!%eW-!su0!xG$JW!28l-!st5U!st4[!so31efoQ7Z!uA4!%=B3o!%1#&JX!%=B-!st%!/?6$7yQ2g!xT+60!xT'!s0$!xT$!s:%2!s0'!s]%JX!/?m&2!vx<!$~:?JW!$~1;JY!t{'!wY,!t{Z5ZQJY!ts6CF!w:&!xQ+lfo!#7_%!zf'SJZO!$~:&JZ!#3T&!zT2!#3T'3!#3TPp!s-&!#3\1!#3TB!#3{&J!+%7&J!'bd&!~j+!#3w'g!v,+b!~j9k!~j[!w?E!~j+[QIq!~j+[!}S%Iw!#Ch+3g04cI!~n8!7WO%6!7WO$SJ\!w@+>!w@04!w@Qq!s-&!wH2!w@C!wg'!|m/p!|m+]!sD1!#R:6q!#3n$^!{]=!+-d3!x\'!x9%1!x9>l!x9\1!x9+1!x9+1!x9+1!x9-`!x9/`!w`%!x9-p-0f0i3:1PpB013:f1!|A'!x#/JSQ!#7b@2!#5f/o!#7]=oO2SJa!#7];J^!#6^5o!#7T3a!#7TA^!#7T=o!#7T3a!#7T8p!#7T;J]!#7?I!wnD!#7?&]!#7?IJ_!#6dI!tHE5ZQJ_!#6dGmfp!#6d3bf0O6QJb!5JJ&!xN'pO2SJ!0pJ$!}V$!~~3!9-n%6!9-n$SJd!y}+@!y}E4!x70q!u/1SJe!%B#&!#>L6s!ti%fO2O2SJg!y'2q!yy&SJh!zo2qO2SJi!z-/SJj!z16f!z1/SJk!t/5!z4$SJl!z7,i!z7&SJm!z:2!4c=%2SJn!#>k@r!#4|'o!zR1SJp!y3<3!y3+3!y3+3!y3+3!zU,o!zU8SJq!#>qMf!#6:<r!%=|&Js!'$r$Jt!{9>!u+E5ZQJr!t|5u!{<8of!8J<%SJv!#5f+B0!5Q{$JcQ?KQJcO1O6!{+5!4oX%6!4oX1?!{%E!y+1p!~L5Jc!{#7I!9P&$!sd4!#5n1c!#5n@IM!#5n=p!#5n3c!#5n8q!#FDGq!zW+w!#6'I2!xN+2!xN+2!xN+2!zT,w!#FD[!%?A%!tf%x!#6II!tfE5ZQJx!#6IGnfqO!#6I0!#6?%Jt!#6,77!z#&5!z#1A!z#E5!xK0r!vH86vfrO2SJy!z18OO2SJz!y>4r!z44y!z4BO!z4>r!z44y!z49s!z4Hs!z4+{!z4J4!xL+4!xL+4!xL+4!z4,{!z4=!#9k&!t/Z5ZQIU!yUHpfs!yU2!#4_+sQ?KQJs!#4_,!#<KKeQ1QQJiO1Q!#;_'hO3QJjQ!#:f'lO3QJmQJnO3QJpQ!#8P&JsO1Q!#6_'!#6F+QJ6Q!$Dg&7YQJ!2mB&7XO!$D_07Y!$D_+SO!$D_-!#m5&K!sM$XQ1OQ1P!s2%O2dO3QJS!3\c%=QJSQ1=!|L5!6BL%6!6BL$SJ|!v-+Cf0!|NB7!ze0t!|N;tO2SJ}!|N7;cO2SJ~!{X4t!|N4}!|NA;c!|N>t!|N4}!|N9u!|N+SK0!|Q?u!sx$SK1O3SK2!#?;1K3!{N<!7q<'!s0$!{N%6!{N+6!|W+K2!/u%$K4O6SK5!#7k9!#?;@;c!#?;;K6!u%&O1SK7!t|^5ZQK6!#?33K8!}O8rfu!}O%SK9!}R1A!$?[%!#?,6!7{E%6!7{E1B!|A$!z\@6!xs0s!z\;sO2SK:O!#G88ufrO2SK;!yl6s!zb3K:!zbAK;!zb>s!zb3K:!zb9t!#82G!{Y&3SK<!#82I!7zV'!s0$!x[%5!x[+5!zY,<!#?@@!zSAK;!%W02K=!zV->!zV+!tv^5ZQK>!#8yGqft!zP%!#?P2K5!#?P7!9P^%6!9P^$SK?!zM+D!zME8!x^0u!zM;uO2SK@!zM:wftO2SKA!yW6u!zM4@!zMBA!zM>u!zM4@!zM9v!#61,B!zP?v!zP+C!#6-2D!x[2f0!#3W2E!yuKA!#5J6SKF!tH%G!#5M,H!yx<7!yx+7!yx+7!yx+7!yx&GO6SKI!y{Fsfv!y{%SKJ!#?y3g04chSKK!#6\,K4O2SKLg04e:!#7/KK4O5!#@b+!#=Z,!zV0K0Q!#:;4KL!u;4K7Q!#7j&!#7Q,!|&'I!|&8;!|&&9!#7N0E!|#E9!z80v!|#;vO2SKM!z?1;f!zx4v!{n4M!#>yAe!{n>v!{n4M!{n9w!#7=Gw!#>v%NO3SKO!#7@@!y'+8!t0$QKO!#6w$2!#>LXe!#vq;!#6q'!|u$!{#5tfw!tE%!#Gw4KK!{|-KGO2SKPg04fH!|YLKG!zw-!#6O;KBQ!#3+3!v?,7!v?&C!v?;!~K5KP!}p7!}W/+067!$'8R:!{5$!wz%<g04gVSKQ!3O0]!|f$!t#,!y~%!u++SKRQ7Cf0Q7BOC!tyS;!}3&:!{U,KRO2O3g04hkSKS!t@%!s:$<g04jHSKT!uAb<!tB&;!|q0x!uH/!#8q%VQ!tO%:QK!|>$W!~b&xO2SK!&@7$!#o+&!s:%YQ;h!32/%;!9|W$KZf0!&Wz2!%R_2!&Tv-!%Q\>?W!5{R/@>!//[O!s+$!&,~-I!s+$eQ?7f2O2SK!u}$0Q?XO!//Q1!s+$mf0fz!#ql-!#r,%O!'qs5!u^'!%qf&?g!%qP1SK\!%UUN!%[LD!1?%%Q!,Tr-4O!/VQ+K]!%nLBA_!%d7B!2CaH!0h''55O3SK^!%cA,!%VHPTQ!2Xy'!0Rg$K_Q!2Xl,QH!+aS%H4Q5<O!%n;4!x,+!x#1p+063p+064!/vL0fqOG!}tS<QJTQKVQ1QQKX!#;Y1h!}|&kWSK`QKWg04m7SKa!+iq$nISKbQKWO1QKYQ7rQKZO1O4O2O<Q!#4Zc=!#=k+<!~B0!#^<,SKc!#=n0y!#=,3!#Uq$j!#7>$SKdQK`!~n&;QKcO2SKeQ!uF$QKbQKe!#8L$!~o,yO2Q7r!~l'!5k%$!uY$SKf!t[&[O2SKg!#6<\!u_$Kd!#6:,g!#9_$SQKf!s3%<Q!#6-c>!#A]/=!vp0z!vp/h!vp1zO2SKi!#Ja9|fyO2SK!v|&!sz3!v7$k!w>%l!uE$!wA'<QKhO2SKm!wA-m!wA3!tH$n!wD,K!wD$SKo!wG%QKkO2SKpQ1eQK!#s6,SKq!s9$!$4:,SKr!#Kn&j!#B~+SKsQ7zQKo!3Cj$Kt!#82l@N!64^0!&eM$>!&\s$!#8=gK!&t/,!#8@$1eQ?X!#?m0!#8M7|!#8MP!#82O!#7Gf!%tXK?6!'@t$Ku!%gDGKuQ5gQ!#7q\!#7_11eQH4!yy/!+z_%Kv!#7oD|!#7o05p+066!#7o1r!#7oT!~A$KlQ1QQKq!}h1Ks!#3Y$`QKp!}&-pO1QKrQ7rQKt!#7`l?!#NS2>!~x0{!vT/w!#3t0{O2SKx!#3t9}!~q%y!#3t5{!#3t%z!su-Kx!#Nj@Ky!#Nj0SK{!#4P$!#4V+=QKwO2SK|!vR-|!#4V2!u&$}!#4V,y!#4V$~!#4V&zO2SL0!si,L!#OM$QK!#hV,!se$zQK!7v-$!#9Y%L1!uR&UO2SL2!#9Y\!wX$K{!vQ,L!#L:%SQL1!s3%!#9Ye@Q!#T>4?!wm0!'Do-L3!xi1|O2SL4!xi:~!w+$L5!xi6!''G%L6!su-L4!xiAL5!#TU=!+T&$SL7!y'$L8!y$+!y-,>QL3O2SL9!xC-9!y-3!uG$:!y-,L5!y-$L;!y-&L6O2SL<!si-<!si%L:!y-4L;!y--QL7O2SL=!u`'!uu$>!s`'!s4$?Q1ef}Q7ZO2SL@!3St%}!#V~$1SLA!#;1mV!#;18!4xE$!#;1j[!#;+1[!#;#=~!#;#~!#;#~!#;#54bO3SLB!#;#GLB!#;#v!ye$!5TF%LC!#:zD~!#:z07p+068!#:z1v!#:zT@QJTQL8Q1QQL>!~11L@!#:z&L=!|[-=O1QL?Q7rQLA!#:z&g04ohSLD!#5?aA!#5?1!#5B%@!#3M/!#8',SLE!#5B0}O2SLF!#5B8p+01@!#3C$G!#4L5!#yd$SLH!#5E-F!#5EAG!#5E=!~t%SLI!sw2!#bw6~!#kg+LJ!#5k-!#5q+?QLEO2SLK!wQ-K!#5q2!uv$L!#5q,G!#5q$M!#57&HO2SLN!si-N!#5q%L!#5q4M!#5q/IO2SLO!s`-O!s`,[!s[&rQ27f~!un&P!#O8'L!#eB9LPO3SLR!#e8-SLSg0517SLT!t'$R!#|Q$LUQ!#b04?O1QLUO!#b$/SLV!t:$!t1$!sM03SL!1z=-LX!#7Q'B4QB7!&`z0p+01A!u>&YO3SLZp!/cO3!#6G%LS!uS%p,1Sg052QSL[QLT!#J^$ZQ2C!tr&O3!0HO&B0QB2f0QLZftO!0I49L!,NH%LUg053cSL\!sz&O2e!,'P&4!vq$4QLW!-]>$L]!#L%-!s8$^Q!#8?'!sU%!v7/@!yT&!um1@!um&_O3SL`!wE&aO3!vZ/b!t,$!/Bi+SLc!tc,LX!tK&dQL!5NJ&LdO2QL^g0556SLeQ!wQ/O6!tj&!xM%L]!x>/!sq$g056ESLfQ!uX/!5rE-L!5MN$!s1$V!s1$O3eOH!#5bRAQJTQLJQ1QQLS!#lZ'LVO2O3g057VSLgQLQQLT!{m%g0592SLh!s:%O2QLUQ7vQLX!{^$3O<Q!#5hcB!#5h4!#5k%A!#3s/~!we/i!#5k0!wS$j!#5k<A!#3=$k!#4r5~!#5k%l!#4r-j!#5kAk!#5k=!~{'m!sw2!#5k5!zK%!#qg:L`!#qOI@O1QLaO!#n-3SLnQLg!#6j8@QLiO2SLo!#5E,o!#6j2!vu$p!#6j,!:_U$Lq!#60&lO2SLr!si-r!#60%p!#6j4q!#6j/mO2SLs!s`-s!s`,!#6j+L_!#6`+t!zS+QLhQ!s5$O2QLa!zN$b!zN%SL!1]2$!#t1?Lk!&^j,Lv!$3Z1L!$FA&SLxg05:JSLyQLw!w=0!#s=$!w=$w!#7C2z!#3w+!sM0!#3d/{!#7@'C0QC2!&Tz4!t{+!z~%C!y@$O2SL|!$5c;L}!#7g<xQ!#7g'QL[QLy!#7b-w!#7b1|QB}f0QL}!#7b=w!#7b%wQL\!su&!#7]5!u}3!u[8L!,S}$!v=$yO1SL~!t^%O3SM0!#6f$M1!#8E2M!6/j+!#8E/!t:%A!t:;!vo+B!{B$M3!xx-M!,M:$Q!tN,!tC2!#8[,M5!ua0M0!tn46QM!4va&M6O2QM2QL!sO1!#8c1M1!#8c3QLfQ!uq/!#8^/{!#8^+z!#8^\BQJTQLnQ1QQLx!#8^+!#XZ$LgQLuQLy!}+-uQLyO2QLw!}+${!#8T&g05;d!#8VaC!#8V7!#8Y%B!#6a-!#=Z%!|]+M7!#8\/!|:'M8!#8_6M3!#7Z4!sw&[O2SM9!sr-M8!#8V@M3!#8V<!#?O,M:!sz2!#8Y9A!#8Y<Z!#8YIA!#6D%Z!#@d$M;O!$',UM4!#3a1M<!$:n;!#5d'AO1QM<!t=5SM=!y_$!#9~9AQM7O2SM>!#8Y+M>!#9~1!x?+?!#:%+M3O1O1SM@!#9G%M9O2SMA!sl-!v%&M?!#:%3M@!#:%-M:O2SMB!s`-B!s`,!#:%,Y!#:%'MC!#:%/!s5$O2QM;Q7vQ!#EX1!v5$;!#3R-!#:H%MD!|h0!s5$O2QM<!sk0!vz0!sk6E!#ci,!yY$O2O2SMFQ72!#ZF-!&Y:>!&RbA7;Q!&_k'!&^yD!#4N$IeQIe!#YY&!/ti6!#beT!~|$M=!$25+MFO!#F2$=:SMGQME!s8%<g05>XSMH!%4QF!;k0%6!;k0%!%4NY!;jp'6!;jp?p+01C!#_,&MIO!%4T8!sj$1SMJO!%4W2p!;iE'!%4Z7!;jlOfOQMH!v7>!:Wz%6!:Wz1P!%e%+!vHX!:Ws'6!:Ws'!=2y6P!/Ao-1JfP!/G8$MK!vg,B!#6X%LO1SMM!vJ/!sV%YO2SMN!vt,!5Cm$MO!sP5]O2SMP!v~&C!v~5o!v~&!:XMG!#:a:!#:d%C!#8o2A!#:d-Q!#:d3AO2SMR!#:d6L|O!#9h7!'-a$SMS!#9h-R!#:d@L|!#:d@!#U|%MT!sz2!#:d9B!$?$F!x2/UO3SMV!#;#I!#7B&V!#;#%!=LO%!#;#;L}!#:YDBO1QL}!so6!$?&4~!u/$O2O2SMX!#:}$YQ82!|P5!7_=%6!7_=1OQ7YQMY!|Q]D!sd$!#AJ$O1O<SMZ!|U;OO4SM!/Rb/fO!|X&\Q1QQMTO1SM]O3SM^!sL3!|N$_!|N,B!|N%`O3SMa!sS3!|Q$b!|Q&!5S1$Mc!|T01JfQ!%Nv+6!7_r5SMdO2SMeO2SMfO2SMgO2SMhO2f:Q82QMZQMhg05?2!vLUMG!#?g>BQMQO2SMi!#>?,i!#?g5!}B$j!#Rj,!/=K$Mk!#?,&SO2SMl!sl-l!zi&j!#?g4k!#?g/TO2SM!$-N,Mm!s`,!#?g+MU!#?g+n!#?g0n!#?g%W!#?g5BO1QMW!#>z6o!#?g0o!#IQ%}!#?g5!|0&!sk4QMXO2SMp!zP,f0!,'{&!#pW'!#>U%D!wOBC!#8%+!};,SMq!v6-q!w^6BO2SMr!w^,!#3b$D!wy+s!wm%!$$2%!t2,[!t,%u!t,-u!w=&r!ww5t!ww0LO2SMv!s`-v!s`,!#gO-p!#>1'SMw!x+,x!x+1x!x+%!#c--MwO3!#57%y!xB6CO1QMy!xB7z!xB1z!xB%!#Rj:Ms!#VL;M{!xu6!tF${!xu6!#n?/!ul$!#;\$QMGg05@@SM|g05AaSM}!xk=!+T$$!t3$!xp-!w++!sB+ef0!sQ,O2SM~Q7rg05CBSN0!s='!w1%N1!s~2[!sy0QN1!x#&~!xa4!sq+!$&4-N2!sv2U!sv22!sv,!xw/!+TC$!sY+SN3O1SN4!yf&!se%!xI,!xx/N4!xx'N5!xx:N5!wX4!sz'!w}+g05DQSN6Q24!v@+SN7!xR:N7!sx6!6r^&!tq%R!wF,N8!#7s$0125g05EhSN9Q1D!ts$!~S$M|Q!xf;B!vn,B!xf1SN:!xi0B!~Z2!s\,O2SN;!~_/!+Y%$!sX%^!sK-<!ul%=O1SN>O4SN?O2SN@!tQ2[O2SNAO2SN!#Oz&N?Q1eQN;!#C3,NC!y='=!y6&SNDO4SNEO2!sv2!x^$F!wY+NE!ss'!t7$G!y:3!sZ,HO1SNIO1SNJ!z;%K!y@0B!y@3H!y@+L!#8V9NL!xF1SNMO4SNNO2SNO!yI0!t'$!#3<9N<!$ir2N!'A|%N!'98$NR!#999NR!tN3SO4SNTO2!y:&!uYCI!uY+U!uY;U!zy3SNVO2SNW!uV4!2qV'NP!1]6$N!/PZ,NPO3!ux4zQNP!4<b$NYO2O3!2ka/1SNZ!un;Z!tc5!~}$!#E,'!xk,O2SN\O2SN]!}$,B!}$+!sG&^Q!|q%3A!|q$|QNOQNWQNTQN[!sA1!vr$NKQNNQN!4it$DQNKO!,{2&NH!v]$IQ3A!#45@3!w@+_!#45:_!u[3!sx?f0!sw+`!sw;`!#9`4!#3l$Q4VQ3AQNNO2QNIf{O6O:Q!3T6-!uG/!#5,+!{7;!#38'C!#38'!5r6$!{M3a!#;f+Nb!#6::b!xZ5c!tY4!3WJ'!z-+a!z-9a!z-$!z'7d!tO;d!vU:!0yU&NQ!xb,!ti6!tS+BPO3SNe!t5;e!wdCTO2QNYg05FF!|F%Q!'X-lK!tr$4!0-xD9P!':i0O3O6QNX!2{j+NX!2{j'26QNa!$3h&!s7'!&K|%2`Q;@QNa!,PC$!2{h0!#3F%Q!'A<]!1p&,8:!'?JF8;!to%f!1oP<!{;&D!{;+D!{;6p+06!6sL24!|^'1rQN\!yC&!zm$N8!xS/1rQN^O2QN]Q!04K$N\Q!02o&QCQQCRf0Q1T!#VB%]O2!#4s%D!#Mh%p!$\8&=!,dG2!tO$!#JS'!#>~7!#>],QN:O1QN;QN>O4O2Q!#=T$f!sF-fO1QNCQND!sF%FO2SNg!sF-gO1QNGQ!#<W&h!#4h'QNhO1QNLQNM!sA%!#P5&22QNiO1QNRQNS!s|%]O2!t|6N!#h$,N@!tV/SNjQ!#>W,KbQNj!tV/QNVO2QN[O2!w,$SNkO3e!#Ma2Nh!#Jk/!s5$O2!u$+3SNl!#J1/!s5$O2!u-+3!u-%!t&0p!w;Gp!#:z&;Q7r!#GT%B!#HG+m!wL$!uQ-m!uq%!#H'-B!#H'1n!v,3n!v,5!#4\-!tM$!#FQ&!#WH$No!#<q:o!#FQ5N^O!#{?$f!sM&p+05`!#ve%!v#$!#Y`+3eO?Q82QM[QMgg05Fo!#Yh3p+06EfOQ2!=lbB!=lO'2!=l4&!=ky'2hQ!=k=2SN!t$$@fGQ4XO9!tS$^QMfg05HBSNqQ1=QM!/zw&!%^p$E!%^pO!#Q]$!s1+B!s1,A!s^&!%^y@p+01@!sA&M!%]q%QL}!tB'!%^'&!&;h&!#\@'!sG'!%^'3}!%^'[B!$wO'BO1!#DE,!xw+!%^'&Nrg05H`SNsQItQ2V!#aY%M]fKQ2VO!,#7$=QM]O2O6QM^!%>{%MMQ1=!#]k$f0QMI!#<I'!sU&M!#8|$!sP%MMO3eQMKf0O6i3;1ApB213;!x/$aQMeQ!x&&_!x&&NrQ!t]&Y!t]'`fKQ2Y!t],`!t]%a!t]'O!t]0J!t]3O!t],OQMO!t]$Nf0!'n>$!tX&cQMd!tX'b!tX4]!tX&!#`k'fKQ2]!t_+!#a&+!tf$!$;&$=!#jl+!tm/!#o%,!tt0!#kA+!t{'!se-!#k]+eQMP!u1-2_Q2mfIf1g05Idf1QNpQ2kQ4Xf0O5O2i3<2HrpB013!5W{$1!'C\2i3=4HDI1!sv$=i3>4HDI0!s4$>!s:%!s2Mi3?3H!6@D$3?!s+32>!s8/i3@4__rc!s4$@i3A5__rcE!s5$A!t~$?i3B4Hinv!s4$B!5Yw<!uN$>i3C3Hf!ua%C!sSED2HR!sR$D!sRC!s+$3!sL'0!sL-124000i3E1e!u-$Ei3F4Hsok!s4$Fi3G3Hfb!s3$Gi3H3Hv!s3%Hi3I5Hpin!vH%Ii3J4Hsc!wI%Ji3K4Hsc!wI%K!tL$pf0O1n200212A!tM%2!tV$!s'$i3L2b!sU%!4~#$A!&,q>!5Cm7Q4WQ!5CZD!5A@6ei3M2Hz!vi$M!&j7$_fOfSO2Q!5<?AI!#y_$!s{7!#B4%!,3y$U!{x+rfP!s:-3SNteQNt!sS'dp+05V!sS-T!s:-3SNueQNu!sS'cp!5DX%!sS'S!s:-3SNveQNv!sS'^p+05X!sS-U!s:-3SNweQNw!sS'Yp!5>21Y!s:-3SNxeQNx!sS'Rp+!1Q_$!sS-!s:+3SNyeQNy!5<-5!5Ab$2SNzO!5<-,N!<v~$!5<-'!-Z7&!sG%F7O!'to,GL!$VB0!5<-Sd!$]q$N{Q7!53'+N{!5<-4f!-/R+!tA3!5<-&I!#@D%|!sr0|!5;}7JKO1O!5;t@IJ!$si,N}!s{0}!s{3!sX%L!sX$SN~!sS%!t+9JK!s~%!sc%JK!5;b1;Z!sE$!s^29IQ!s|'!tQ&~!tQ%;_!sN1!5;8]IM!v2$5`O2SO0!t;/O0!5;/:IO!sZ+!ue7!5:~'Jz!sv/Jz!sv2J~!sd8IQ!%I?%!sP&K=!'z1-KF!x%6rQK1O1S!xJ&!u6'1!59l4KNO!59er;l!+<`-O!59b`!/p7%hO2S!2BZ1!'w0_!/wV$!#UA+!sr'!59T\8hQ;B!598DQ;ofufy!3%[$j!593~!593~!593L!#<+T2l!#<+Z!#;~+!#=u;p!#=o,!s+$>!&REI!8JU%5!8JU4!u-';H!5W&+Nf!<8{%!5Uvr!8J~'5!8J~?f!5=5$O!&EN;!8Jv8fQ!$7r;5!8JnQei3N3A!'|D%!zh$3Ni3O3GP!'}2$Oi3P3GS!s3%Pi3Q3R!s@&Qi3R3R!s@&!{2$3!{J$3!{J$3!{J$3Ri3S4GOT!s:%Si3T4GOT!{Z$3Ti3U2G!sf%!{`%>i3V2G!#DA$!{l%>!sD,3Vi3W4Hdc!}6$3Wi3X5Hcod!#E]$Xi3Y3HD!~_$3Yi3Z2HD!s2$Zi3[3Eb!s{%[i3\3E!#Df%\i3]3Eb!tO%]i3^4Elen!s4$^i3_3Hl!#Hw$_i3`3!6bE%3`i3a2!6br$3ai3b2!#Ip%bi3c2!6bz$3ci3d2!6co$3di3e3!6ck%3eg05Jo!7pV%oO1O1g05LA!s4'!;enI5!&5R%5!:e{85!:e{`5!:e{'51!7h9E1O!7h9B1!{%8!#Cy%!sC'!{186!{1Tf3_H0pB013fi3g3Cfd!s3$g!#L76!~H%p!#L]+k!sLCi3h3Cfc!sy$h!sS?!{1%i5C59!#4y%i!s;'j!s;$!+-T$j!s;'k4C19!zF%ki3l4C16!s]%li3m4C18!s4%mi3n4C17!sP%ni3o4C17!#Rs$o!sx,3ii3p5C588!+-w$p!s+%i3q4Wlb!zm%qi3r3Ww!s3%ri3s3P27!uO$si3t3P26!s3$t!#PbDu3P25!sS$u!v^Ev3P24!sS$v!sSEw3P23!sS$w!tUEx3P2!xx$3x!sSEy3P2!':D$y!sSEz3P2!yj%z!sSE{3P19!sS${!sSE|3P18!sS$|!sSE}2P!t#%}!vXE~2P!v&%~!sRD402P!tR$40!{8D412UWpB2141i423UPV!s3$2i433U!#6m$43i442UI!s2$4i454UPV!zn$45i464UHD!s4%6i472UO!s2$7i484UPB1!s4$8i494UST!z{$49i4:4UST!sB%:i4;3US!s3%;i4<3US!sN%<i4=3MZm!s3$=i4>1T!s1$>i4?3MH!s>%?!s9'@3MP!s9%@!s9'A3MW!s9%A!s9'B3_H!w:$4Bi4C3HGR!s3$Ci4D3_H!vT%D!w$EE3_H!|j$4E!sSEF3_H!}2$4F!sSEG3_H!}2$4G!sSC!sF+0!ss;H3_H!}R$4H!sSEI3_H!}R$4I!sSEJ3_H!zN$4J!sSEK3_H!}R$4K!uJCpB013f!sLG!#8&@!{C%L3Hfl!xi$Li4M4RODP!s4$Mi4N4RODS!s4$N!s:%!s2%i4O3HIN!t|$Oi4P4HOUT!s4$P!u_EQ5Hstrm!sU$Q!xZER3HPB!sS$R!sSES3HHD!sS$S!sSET3HPV!sS$T!sSEU2HW!sR$U!sREV2HS!sR$V!sREW3Hsp!sS$W!sS=i4X2RF!wB$Xi4Y2Ch!s2$Yi4Z2Cp!s2$Zi4[2Cw!s2$[i4\3Hol!s}$\i4]3Hao!s3$]!weE^4Eout!sT$^!sTE_3Ein!sS$_!ubE`2Lh!sR$`!sREa2L!v5%a!sREb2Lw!sR$b!{TEc4HGO!#5y$ci4d3HR!s3%di4e2HC!sm$e!s+$Ii4f2MF!s2$!|{H!~D-!sL?!~=Di4g3HR!tY%!#CHC!wiCp!#320!sL>!#32,!x]<h2Zs!tf$h!sxG4Y!v/HZ!sLH[!xJC!v{%i4i2MP!s2$i!w/Ej2M!}`%j!tRG!#6rDi4k3Hpb!sy$k!syG!#HKE4l3Har!sy$l!sSEm3Hsc!sS$m!sS'1!{s<n4El!5:r$4ni4o3Eh!s3%o!xxEp3Ew!sS%p!sS=i4q3HS!#;v$qi4r3HRZ!s3$r!t/Es2H!#8E$s!u>+0!u>;t3HB!#<W$ti4u3HB!#<7$ui4v4Hf!v[&vi4w4HDl!#52$wi4x3H!#M>$4xi4y3H!#LP$4yi4z3Hlz!s3$zi4{3Hs!~p%{i4|4Hsn!uG%|i4}4Hsn!u$$4}i4~3Hlk!s3$~i504Hms!sA$50i514Hst!tU$51i523Hml!s3$2i533Q1!sN%3i543HRG!s3$4i553HDI!s3$5i561X!s1$6pB012Ci572m!u\$57i584reg!wT$58o").
Qed.


Local Abbreviation dist_near_a := (DeflFast6u_2.dist_near_a ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_near_b := (DeflFast6u_2d.dist_near_b ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_near_c := (DeflFast6u_2b.dist_near_c ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_far_a := (DeflFast6u_2e.dist_far_a ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_far_c := (DeflFast6u_2f.dist_far_c ROM mem S p zp ds flush ra sp HH).

Lemma dist_blk_near : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 ->
  ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  fdist_D X < 256 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m s6u_rom) (mkst R (dist_pc X) M s6u_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HH.
  intros regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd Hnear.
  destruct (Z_le_gt_dec (ds_match_length X) (ds_max_lazy_match X)) as [Hz|Hz];
    [destruct (Z_le_gt_dec 3 (ds_lookahead X - ds_match_length X)) as [Hl|Hl]|].
  - exact (dist_near_a regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd Hnear Hz Hl).
  - exact (dist_near_b regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd Hnear Hz ltac:(lia)).
  - exact (dist_near_c regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd Hnear ltac:(lia)).
Qed.

Lemma dist_blk_far : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 ->
  ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  fdist_D X < 32768 -> 256 <= fdist_D X ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m s6u_rom) (mkst R (dist_pc X) M s6u_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hfar.
  destruct (Z_le_gt_dec (ds_match_length X) (ds_max_lazy_match X)) as [Hz|Hz];
    [destruct (Z_le_gt_dec 3 (ds_lookahead X - ds_match_length X)) as [Hl|Hl]|].
  - exact (dist_far_a regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hfar Hz Hl).
  - exact (dist_far_b regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hfar Hz ltac:(lia)).
  - exact (dist_far_c regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hfar ltac:(lia)).
Qed.

Lemma dist_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 ->
  ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  fdist_D X < 32768 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m s6u_rom) (mkst R (dist_pc X) M s6u_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt.
  destruct (Z_lt_le_dec (fdist_D X) 256) as [Hn|Hf].
  - exact (dist_blk_near regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd Hn).
  - exact (dist_blk_far regs m1 m X HDI HRG Q10 Hml Hstr Hms0 Hlk Hsn0 Hsn3 Hse Hlz Hfc Hfd HDlt Hf).
Qed.

End Walk.
End FXG.
