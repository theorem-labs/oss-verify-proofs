(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), the match tally block,
   part 3 of 3: the last two far branches, then dist_blk_near / dist_blk_far / dist_blk by the branch tests. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflFast6u_M DeflFast6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflFast6u_2 DeflFast6u_2b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflFast6u_2d DeflFast6u_2e DeflFast6u_2f.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*      step 3, text-local per     ;               for                every Section proof pinned by its suggested Proof using *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import L1SymSplitE1.   (*      split:       's helper                            , placed in       *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflFast6u_2c () := KReplay.lz_vm "#&+:C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!sue!t|$Fast6u_M=DFAST_FRAME6u!t'r:!t''!t$s15HREGS!xQ25Logic2eq00C8!xI[PropExec4getrK!y}D!{:>1Z!{3/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC!{Rx?ds_match_length!wW83and00C56Stdlib6ZArith6BinInt1Z2le!vb@1!u1y;ds_strstart!tj<3mul!tMy9ds_w_size!t-y>!w`+!uXA2l!ut>po!yNz<ds_lookahead!xN~ym_nex!uX>add!wF}lit_buf!xS}:!uZ&en!u<zA!y\$x_lazy!ye%I!}a?0!tTl6ZIface7arr_get!#4l|dyn_ltree_fc!t4~yn_d!t4c!#<R87fdist_D!{J=sub!#9>^7BitsLib2BR!u1e6Segs6u8s6u_segs!sxe!#AS,Fd!supRZ!#8I}ind!#6[z7ds_prev!t+}!#7\|7!#=+$m!#9m|hash_size!#Dk9x00I!#DkZ6CatSim6msteps!#E\gmkst!},l7s6u_rom!#41p27dist_p!#50r8!#50$st!#O0;4bool00!#54^9!#GL$Tac6reg_inK!t;<list!#IH3!sF31K!t{A2!#71f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!}|l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#OY7notK!#YvB2!vDf5cell!xyi8p!#=+%!u/<3na!~_?!sE$1!#G%wlen!uZh6p!#>X$!srjhea!z_aZ!#43&z!#43q6p!#?,$!tkg9zsl_input!#;#iBlkApi6u:zsl_outA!#^]f!#F7+6RZmisc!syo3CST!usr5rod!unq3GDo!#4<75proj1!t9e:TreesRod6uAtrees_rod_clear!#cgk!v=';got6u!t'%!uK=2!#3tr3arr!#HJx8cs!|S&!#Q_:6of_natC!#9-;!#bB$!tmy:cs_out_!#MN{<cs_avai!~P$!x@86eq_in!#Qzo<region_facts!#5cg6zp!#EQc!sr'5zp_i!#:w`!}H'@!#Ad$!}G$apart!~Lp3!#o#g!sw-9trod_ok6u!#Q<7!#m7$0I4!|8&9micromega:ZM!s1';!|M%!tY$!#uD=!#K]$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Q7=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#uA72eq!#RqC1!t:A=!t:0C!zh<4find!v^E!w%F7!#[a8or!#Vi`!#4['5tr_lo!sqlhi!sqh8tr_sdesc!st\3D6S@DeflSlow6_1_free6wf_lbs!#4-?3!sD@!|mF5!u&k2!u&$4hide!syq6hidden!#=sn9dsh_flush!s|o8!#<8%i!|x6;ZifyClasses;rew_iff_rev!#@]2Peano2lt!siB5mkrelI!#SV?!#~v34Znat5Nat2Z6inj_lt!#6YH5!#E-;3fs!#Bo,5Lists7ListDef3n!$$c3!#4m,prod!~r^!y?+!#Ik%!y?$3ZRFK!t@A1!uA=snd!$,,@;bv_unsigned!#Kyq6zrh_S8!#IV<modulo!tDx1!s|r9zrh_strm!t#|8!t#r7zrh_PB!t~s5zrh_O!tzwHD2!uyxV2!uywI!zuwHD!s|wPV!uwwW!~6<4lxor!$7%?3!#?9twsz!u\e4DS6u<ds6u_sym_bu!$;w_!#ha%4cell!tjj=!tj+next!ugte!#Vlf!sz$@!sz$!$9#-!uwp!$<V&!s{i>!s{$!$96d!s|1A!uy-!#]@a!t#1C!t#&!$6E-!#A&H1!#\V78!#\V$_!#`wy!$5l0dl!t4~!$5l'!t4{=ds_bl_!$8-~!t20!u>{;!t2%coun!$;Ry!$25%p!t+y8ds_depth!#Fx;4andb!$:b<leb!#PTD4!sf<9mod_smal!wfm!#k7%5wrap8!#9m^9BitsModel:!sr$_mod'!#4%d!wF$!$1X&5fd_!#I0]!ur:6wrap16!s}x3!$#D_!$RZ,6szwr!{>^!vo=hi!#MA<shiftr!{6=div!sC<=mod_pos_b!#_};3and01!sh<7div_pos!sG<Bdiv_lt_upper!t6%!x4l!#]#$TabA!#<4$_code!t2r!#7#0!t6/a!u>u?dist!u<~!u<%;!t4,a!{a_7RomRead9tab_cell!#U#<3eqb!{~j!#K1&8!#{=$ok!#\%A7!#\l%!sMB9and_morph!sOB6eq!su%!#Af6!#]|$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#^zDapp!#^[=9is_nonneg!sp69SatDivModCZ_mod!sP&!sW'!x_;>pow_pos!sNC:pow!tKJdiv!tK2!zzfB!#cJ%clear!#x^$!#o|E6!sJ6!#vn:2!#HOC5Psatz!s{8!sO85!sOK7!sOK2!uFN!#[}e!#gi,!w8$_ij!#<q_FillWinMem5!#}h$!#e=o:zr_!$%S$s!$&k;sym!#E$=t!#EE<6ltb_ge!sF<8leb_spec!#h%;8BoolSpec00!tm89False_!#{u4!$2;%!sE$00K!#iM96Forall02I!#X>^!#A[$8sidecond!#ut`!st+c_deno!$,8_!$NS+3mkE!#jL<app!t5i6NoVa!$Dv]!#]}73dfF!u|jF0'K!xXo5K!#H'h4e!$$a$!sto3!u`p1K!%$q?5Instr;branch_!v:&!sXS1!uvp8!stp=!stp1!wbp!xXg6!#8S$!wJr;!stp9!stp>!z^T6!tNp4!stp:!stp<!#lne<cell_read_at!$f@d3rdn!$XYC1!%6G:?!s<26BvBase=bytes_le_to_Z!#Xxi2ed!#EHM3!#V|<add_0_r!#I%E7!#Ba@!$+JE!#GR%4!#aT=3Pol01!vC_!$E=+!#Vi-r!$XLb!s|'>tr_!t#-!#BdbAux=lxor_m1_mod64!#NQ_TreeMem8pb!ug$4!uhi!#X;+!vdl<tr_!s}+!{yj<!#as$!#ga$!#hOD6!#K5<opp!#ICB1!#HMe9scs!#HNn=!tj%_o!$86$!szh7pins_okI!#8Hn0!#5[jv!u\j8vb_goal!$okl;LmatchModel8wb_range!t+yp!t+'!vsi3vf1!vtjf!vt'!zIirg!su$!#SMe!#E_&!#SKf7flat_ok!sqf6sok_ok!#?FJ>Riscv!sE+8store!tXb!w5,>symex_!s{'!#XI2!$De%e!$C{E!#Z:<6to_na!#5Ui8!y6&!z,j;!uv&!#m\_!#t?714dfCu!#Mfe9sym!%Q0%1!{|gsentry00K!srm!tfg!u]-!}gg3run!y9j!uZ$!ti%!%Ab=N00!$I^@5bv_eq!#4:fregs!#4:j_reg!#7ajchang!%%W`!st-sr_pi!%,'`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#E4d!vF+_log!#Sg[7CatExec6wbytes!#SGRZ_to_le_!sc&!#ki6eq_rect!$;nm!#BB-2p!%G|\!#h=75dfF_2!szv3!#sbn>DI_st!$FQd!$&&?<set!$G\m!#up,!u4%pb!u-y?set!%5r/!$5pq7arr_s!%Rmz>ds!u3h!w>=fcK!u0x7tree_id!%6|m!%?X+4toff!s~v5tsize!~Nq6addm16!s{q8sx!s}&!x'x;set!$Hp~!y5'!z;~!z;%2!|@o?!|@%!%dS~ate=se!t2-!$xP9x!$,tp7DI_eqs!#4sy@set!%_Uh!t5Il!%`dx5fdi!vA{6d!#e9$!$;r7f_equal2!#TN;?!$FY$_!$E9$w2!uoq19HREGS_via!$XJ;tra!#I_g6s!%h&$!#KGg:!%V<$_sub!xyr8ins_co!#Vpr2>!s~'_!z&$".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
  ltac2:(KReplay.run1z (kr_t_DeflFast6u_2c ()) [] "#?4}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&!sX$@O1S1AO1S1BpB1000S1CQ1Cg003nS1Dg005TS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Fg008@S1Gf2f1f0O<g009ZS1H!s]%5flush!sW$f4O4g00:oS1I!tm%;IS1Jf5g00<PS1KQ!uw$=3S1L!ue$!v2$MO1S1Ng00=QS1Og00=mS1PQ15Q1NO2dO3O2g00>PS1Qg00?ZS1Rf2O1O1O3g00A@S1Sg00A[S1TQ1LQ11!ve+UQ1Rf3O1O2Q1T!s2&Q!tI&1Q!vp%V!sQ%WO2O2Q1SQ1Tg00B7S1Xg00BUS1Yf4!sh+!s2$g00D7S1Z!sp'!t;&[g00DTS1\!v_$O1O2S1]!s|,Q!sw$F4S1^f5O1!uJ$GYS1_Q!s7%g00H5S1`Q1[!t#$!xb$aO2S1b!sk/Rf6!sR%RS1cf6!th+!s2$Q!t?'!t<&J5S1df7!sK&g00KWS1eQ1df8O1Q1UO2Q1ZQ1Ug00L4S1f!u0+!u'1MYS1gf9!sm%_Q!s2%Q!ty,!vl%!zr$hO1S1iO1S1jO2S1k!sq3O:S1lf:!sq+!s2$!sq-1!s%-!vv&mO1S1nO1S1oO1S1pO2S1qO2!v_$PbS1r!t-+f0O2S1sQ1_f0!st'2!sz1!|0$t!yS$!s$&S1u!ts3Q@S1vQ1rg00RXS1wf=O1f1O3S1x!u,&x!un'!s%>!yt$yO1S1zO1S1{!tC1|O1S1}O1S1~O2O2!}`%i201ipB1120Q!uN&!uD4nO1S20!sk$2!wp1Q!u''T>S22f>!u'&23!u'%23Q!t:/!t5'_g00UdS24f=!|'&|O1S25!y]&LQ!u5$26Q24f>!|Y-?O1Q1lf?!x9&g00W;S27Q1cf@O1Q1Rf@!sA%UO2f@Q!#3wGQ1FQ1GfCfBfAO<Q!~6$WXS28g00X_S29!w=41!w@71!s/1!ya+2:O1S2;O1S2<!wT02=O1S2>!s:/O1S2?!t=71Q!sO5@!tf:1Q2=!sR1O1S2Ag00Z1!uy=O6S2B!vF1!}]$!}U'!t;$7O1S2CO2S2DfCfBO;!vL%[@S2!w0NDfCg00\OS2FfBO1g00]oS2G!s2&_MS2H!s2&`kS2IfBO1O?!z/$I!z_$\fBO1Q!#5I+3!sB+g00bIS2J!sG$2J!sG-!s`%f!s`%!#3y'3O2!~2&clS2KQ1>Q1>Q2KQ1C!s%$Sg00dFS2LQ29g00eOS2Mp,2fxfHQ1KQ1<!wI11!xw:1!#6W$2NO1S2O!wb3!wh'PQ1OO3S2QfFg00fVS2RO5Q!t?'1g00ggS2SfEO1f0Q2RO5!up&!wANGf0g00i>S2TfEO1!{U$Q!#<B61O4S2U!vw'=Q1Jf1!ui$5Q1N!tw&VO2S2WQ1QQ!#8,$E!#8,%!wY/!s`1!#3V$4O1S2XO1!sm&YO2S2Z!sm$g!tc$!se?2Q!|^%[O1S2\!sh&]O2S2^!sh$R!sh,6Q15O1S2_Q1Ig00jVS2`g00k6S2a!u}$lCS2bQ2_Q2VQ!s/&Y!s/']!s/&!tH+2;!u#+c!sB312Q1mO1S2d!sJ+e!sJ4n!sB+f!sB49O1S2g!sE&h!sE4t!sa&g00lcS2iQ2_O1S2jO3!s$1S2k!{3$mCS2lO3S2m!vc,3f1O2S2nQ1JfJf1O2O3!#8M&11rpB11!#8#$!s$'i221MpB012!s3$31R!s3$3O2f0Q28Q29Q2?Q2@Q2AQ!#3?32DfEfD!~}$Q!~xOGfFQ2F!y_$2G!s,%H!s,%I!xF$!~d1E!~d:Q2J!s[%!~_7E!~_7!tvSHfGQ2FfF!tv%!s,$H!s,%IfF!tv4F!tv>F!tv;F!tv5Q!#4P6Q2L!wR$!#3,%LQ2QfJQ!#3A0Q2SfI!#3<]Kf0Q2TfI!#37&!~w/!~_/I!~_8!~:+I!~:3!}j+!s@'2_Q!zr+!zi%N!zi/!zd5!z_'!zZ/!uONJfIQ2FfH!x6%!s,$H!s,%IfH!x64I!x6>I!x6;I!x66!s{/J!s{>J!s{;J!s{3!y1GPQ2QfN!y16M!y1^O!y1%M!y1CM!y1AM!y1<M!y1<R!#5$$o!y4P!w>+L!w>>M!w>;M!w>4!s]/N!s];N!s]1!wsGTQ2QfR!ws6Q!ws^S!ws%Q!wsCQ!wsAQ!ws<Q!ws<V!}~T!vu+P!vu;Q!vu1g00mc!#:6CSfRf=!#I]&nnS2p!sY/fS!sR'fRO8!sK$10?S2qQ29!sB%fRO4!s>%1OS2rfRO1!s5%2lS2s!sM'p!sM,4;S2t!tY+fS!vW$g015HS2u!sz%g016RS2v!vr%2ufSg017`S2wp,1pO1Q2DO3Q1=g0193S2x!uy$!sw'0O1g019LS2yQ1AO1S2zO3O1S2{Q!sP'fUf1O1Q!s?%!#>4&41x!wN$4!wN/!#;Q%!v21T!v2+S!v2$Q!v,%!s=$fS!u^$Q2rfS!v$$Q!u{%T!sV&!sC%!uv-T!u[+!sf$Q!ul-TQ!ug3Q!u;/V!u;4!u65!|iGYQ2QfW!|i6V!|i^X!|i%V!|iCV!|iAV!|i<V!|i<[!#;iT!xN1V!xN+U!xN/W!xN$V!xN+V!xN/W!sV$V!xN5W!x=+W!xN3W!xNAY!xNG!tl+X!tl$W!tl+W!tl/X!tl$W!tl5X!t[+X!tl3X!tlAZ!tlD!z:G]Q2Qf[!z:6Z!z:^\!z:%Z!z:CZ!z:AZ!z:<Z!z:<_!z:U!x+$Z!x+$Y!x++Z!x+/[!x+$Z!x+5[!ws+[!x+3[!x+A]!x+E!tW%[!tW/\!tW$[!tW5\!tF+\!tW3\!tWA^!tWB!y[GaQ2Qf_!y[6^!y[^`!y[%^!y[C^!y[A^!y[<^!y[<c!y[Urf]!wo/_!wo$^!wo5_!w^+_!wo3_!woAa!woC!tK+`!tK$_!tK5`!t:+`!tK3`!tKAb!tK@!y:GeQ2Qfc!y:6b!y:^d!y:%b!y:Cb!y:Ab!y:<b!y:<g!y:U!wc$b!wc$a!wc5c!wR+c!wc3c!wcAe!wcA!t62d!s}+d!t63d!t6Af!t6>!xqGiQ2Qfg!xq6f!xq^h!xq%f!xqCf!xqAf!xq<f!xq<k!xqU!wN-f!w=+g!wN3g!wNAi!wN?!sh%h!sy3h!syAj!sy<!xGGmQ2Qfk!xG6j!xG^l!xG%j!xGCj!xGAj!xG<j!xG<o!xGUufj!w93k!w9Am!w9=!sf%l!sfAn!sf:!wwGqQ2Qfo!ww6n!ww^p!ww%n!wwCn!wwAn!ww<n!ww<s!wwWn!v~Aq!v~:fV!#``OqfpQ2FfoO1Q2G!s,%H!s,%Ifo!#``%g019nS2|Q29fqg01;7S2}!ti&1LQ13O1g01<ES2~g01<dS3!#Sj$=CS31Q1rQ2Ffp!#y]$v!s5/O7!wN$!s~+>[S32!s~'[Q2~Q2~Q3!#|4$33Q!sr&G!sr1G!sr9?gS34!sr,!se,H!se1H!se-g01A3S35!sj'BDS36!sj%!v[&1SQ2I!sX$6!sV%CPS37!sV$!sH$!sD'!#Wq%D_S38!sA23!sA%F9S39!wmMrfq!sg'<g01GLS3:!sK$!vk&!u~&!uF&!sQ'5!y|/!}/GvQ2Qft!}/6s!}/^u!}/%s!}/Cs!}/As!}/<s!}/<x!}/U!yX$sQ!{G3!zI'!y]'Ffr!{81r!zD3tQ!{3/!z~/s!z~1s!s`6!zy:!s`0H!s`/!zt%tQ!zo8s!zo&Q!zj%t!zO+s!zj&Q38!s<2!w-$!z`Ouft!sb'<Q!z[-s!z[%!s,$!u$$!sL'!z[1!us+u!vU<t!vU1t!vU3u!vU<!s`0H!s`/!vU%u!vU9t!vU1u!v?+t!vU-!s<1!vUTvfu!sb'!vU0t!vU%!s,$!u$$!sL'5!~0QzQ2Qfx!~06w!~0^y!~0%w!~0Cw!~0Aw!~0<w!~0<|!~0Zw!ym<v!ym1v!ym3x!ym<w!ym1w!ym3x!ym9w!ym1x!yW+w!ym-!s<1!ymTyfx!sb'!ym0w!ym%!s,$!u$$!sL'5!}B7y!uq<x!uq1x!uq3y!uq9x!uq1y!u[+x!uq-!s<1!uqTzfy!sb'!uq0x!uq%!s,$!u$$!sL'5!|^O~Q2Qf|!|^6{!|^^}!|^%{!|^C{!|^A{!|^<{!|^;p+01A!|aZ{!y4<z!y41z!y43|!y49{!y41|!xv+{!y4-!s<1!y4T}f|!sb'!y40{!y4%!s,$H!s,%!sL%5!{}/!u5%}!u59|!u51}!tw+|!u5-!s<1!u5T~f}!sb'!u50|!u5%!s,$H!s,%!sL%5!{ALp+01CQ2Q!y%$!{G5p+01@!{J]p+01B!{M$!so&!{P@!sJ&!{S>!sl'!{V8!sC/!{Y8E!{YT!xh$!s~$!xk9~!xk0!vb$!xX'!t\'!xq&!sB8!xwS!vm$!wp&!sk+!y$/!v`'2G!s0+H!s0+!sX+5!{A-!u-'B!tj/A!u-1!sB4!u-WC!sp$!sk-!u-3A!u-+A!u-+A!u-+A!u-'!{:JG!{:&E!{:9D!{:aF!{:+D!{:FD!{:DD!{:?D!{:?I!{:U!xa'D!xE/C!xa1E!sB/D!xaZF!wG&!sk+!xa3D!xa+D!xa+D!xa+D!xa+!te+F!te/E!teZ!tj%!sk-!te3E!te+E!te+E!te+E!te%!zFJK!zF&I!zF9H!zFaJ!zF+H!zFFH!zFDH!zF?H!zF?M!zFU!x@$H!x@/G!x@Z!{p%!sk&H!x@6H!x@+H!x@+H!x@+H!x@&!tGUK!tL$!sm&I!tG6I!tG+I!tG+I!tG+IO1O5!y_JO!y_&M!y_9L!y_aN!y_+L!y_FL!y_DL!y_?L!y_?Q!y_U!wzQM!tQ$!wH&K!ud&g01H\S3;!sG$O1Q1S!sz&!s6+Q2tg01J1S3<!t1@!t#&LO1O!{G$N!si%!v%$2u!x0&7!sW'O2S3=Q1FO!#fh2p+01O!#vA@!z$1M!z$+M!z$+M!z$+M!z$NS!z$&Q!z$9P!z$aR!z$+P!z$FP!z$DP!z$?P!z$?U!z$Q!sN%f0Q!y<%O!y<2P!y<'Q!y7IO!y7'!w2$P!y7/PQ!y&=R!#|EB!t`,Q!t`RP!t`'!vY$Q!t`/Q!t`>S!#xG>!zb1Q!zb+Q!zb+Q!zb+Q!zbNW!zb&U!zb9T!zbaV!zb+T!zbFT!zbDT!zb?T!zb?Y!zbY!xs,S!xsRS!xs'U!tj%!xs-T!xs>V!#~<B!tNKT!tN'V!tS$!tN/U!tN>W!#zV<!zA1U!zA+U!zA+U!zA+U!zAN[!zA&Y!zA9X!zAaZ!zA+X!zAFX!zADX!zA?X!zA?]!#5}Y!xaLV!xa'X!x8$!xa/X!xa>Z!$$9A!wb%!sf=[!$$9:!yG1Y!yG+Y!yG+Y!yG+Y!yGN_!yG&]!yG9\!yGa^!yG+\!yGF\!yGD\!yG?\!yG?a!yG[!wy$[!wy>^!wyI\!wy+\!wy+\!wy+\O1O5g01KAg01K\S3>!t%$O1g01M;S3?!s5&f>O3Q!sC/NVS3@!s8&_O1Q!sP%_O1f?O3!s4-!#3y2_!t]+_!t]+_!t]+_!yX$!w+&r!#y_'p+01`!#e#$]!wL,!sF+G!sF-!$_E6!#ek&!sM,!$Zz/SQ1Ig01O1S3Ag01PES3!#Z9&`O1O1Q!s5%!sW&1S3C!t'/1eg01QdS3Dg01RDS3EQ1rg01RdS3F!sm/O2O1S3Gg01TES3H!sA/S3IO2Q1eQ3DQ!sf$Q!sa%!tA'O2S3JO1S3KQ!s_%!s?/L!t\&TQ1XQ!so%TQ3KQ3G!z#/!}MJf!}M&d!}M9c!}Mae!}M+c!}MFc!}MDc!}M?c!}M?h!#MoS!zP5b!zPBc!zPIc!zP9Q3AQ!zF+!uB$Q!z73!yE3!uk+!z$$MQ!y{+!s<$S3NO2Q!yE2N!yE,M!yE0!uH8d!uHId!uHFd!uHKd!uH,O!uH,!s<$S3P!uH5P!uH,O!{eTj!{e&h!{e9g!{eai!{e+g!{eFg!{eDg!{e?g!{e?l!{ea!uD$f!x{Ig!x{Fg!x{Kg!x{,Q!x{,!s<$S3R!x{5R!x{,Q!{C>!tw$h!twFh!twKh!tw,S!tw,!s<$S3T!tw5T!tw,S!zrRn!zr&l!zr9k!zram!zr+k!zrFk!zrDk!zr?k!zr>20!zra!xR$j!xRFk!xRKk!xR,U!xR,!s<$S3V!xR5V!xR,U!zI2!tN/l!tNKl!tN,W!tN,!s<$S3X!tN5X!tN,W!yxO22!yx%20!yx9o!yx`21!yx+o!yxFo!yxDo!yx?o!yx?4!yxW!x%/n!x%Ko!x%,Y!x%,!s<$S3Z!x%5Z!x%,YO!#4r1!t/7!%Fv$!t/%[!t/+!%G4%3\!t/5\!t/,[!y0N6!y0&4!y0823!y0a5!y0'23!y0E23!y0C!sl$!y0;!sC+!y088!#4&Y!wb82!wb'!w_,!s9&!w\3!sE'!tj%!wh+!sx4!sF&!s&$2!sf64!sfB4!sf,!xgJ:!xg&8!xg97!xga9!xg+7!xgF7!xgD7!xg?7!xg?<!xgU!wA16!wAB7!wA,g01UhS3]!#:S,F!w&$!sg%r!$9&$!wD&!$Mr9f0!$Me'!vg$!t&$7i251z!tr$5ftQ1]fEO6!st,9!$Nh<1]!su0!tX$O7Q!tr0G!t7+!tr0;!$D\1!th,!sW$:!sq%!tc&q!#Dv+fB!tj/:!$EJ2!sN+!st09!tg7H!t6+!tg0<!$<b1!tg,!sW$;!tg0n!#>k+f?!tg/;!$=P2!sN+!st0!u]&g01VD!{iC!%L:'ra!{v/,2HH!{j%!~7&F!sD$!yj$!sN&!%[\-oO1S3^O1S3_O2S3`O2S3aO2S3b!si-Xp,1SO2S3c!s5$ep,1S!%TI;!%TO%XO1S3dO1S3e!#9=$!$jU$!s$&S3gO2S3hQ!t@%iO2S3j!t@'_Q1X!y{+O2S3k!tE%!z7-]O2S3l!sd$O2S3m!t{/!xr+O2S3n!sa&!y-,!sa$o!sa+p!sa14!sa,q!sa'!x$+ZQ1[!#D=,!sf$r!sp+s!sp0!$b%&O2S3t!u6'!$b=,2S3u!ut&vO2S3w!tV16!sd,x!tV'6!},-!w='2d!vo'yO1S3zO2S3{!ta+|!s{/g01W]S3!$AF$!{N%!s~%!s8'Q3LO2!sb+~!s_/XiS40!s_-_Q1eQ!s8+!|Q&3CO2S41!sj,4!s'$3O2S44O2S45O2S46O2S47O2S48O2S49!#9y$3bQ49!#9DIB!#9D%@!#9D8?!#9D`A!#9D'?!#9DE?!#9DC?!#9D>?!#9D>D!$'UT!vd$1SQ3jQ48!vmJF!vm&D!vm9C!vmaE!vm+C!vmFC!vmDC!vm?C!vm?H!vmU!vd$1SQ3mQ47!vmJJ!vm&H!vm9G!vmaI!vm+G!vmFG!vmDG!vm?G!vm?L!vmU!vd$1SQ3pQ46!vmJN!vm&L!vm9K!vmaM!vm+K!vmFK!vmDK!vm?K!vm?P!vmU!vd$1SQ3sQ4!#vGI2R!vm&P!vm9O!vmaQ!vm+O!vmFO!vmDO!vm?O!vm?T!vmU!vd$1SQ3wQ44!vmJV!vm&T!vm9S!vmaU!vm+S!vmFS!vmDS!vm?S!vm?X!vmU!vd$1SQ3|Q43!vmJZ!vm&X!vm9W!vmaY!vm+W!vmFW!vmDW!vm?W!vm?\!vmU!vd$1SQ3~Q4!#S}J^!vm&\!vm9[!vma]!vm+[!vmF[!vmD[!vm?[!vm?`!vmU~Q42g01Z4S4:g01[JS4;!#Nj%]p,1SQ3gg01\[S4<fnp+01bQ1Og01^2S4=p-0Q1rQ2ig01^NS4>O1g01_:S4?Q!s3'ZS4@Q1rf1O2S4Ag01`8S4BQ1r!sE$`VS4Cg01a:S4D!s;'aeS4Eg01bDS4FQ4Fg01bdS4Gg01cDS4HQ!sQ&Q4EQ!sG$Q!sB%hS4I!sB:dLS4J!$#H$e7S4KQ1rQ1XO2S4Lg01eZS4Mg01fAS4N!sA$3O2S4OO4g01fdS4PO7S4Qg01gDS4R!t27f3O6S4SO7S4TQ2yQ4FO1Q4QO8g01gh!sX,GO2S4Ug01hJf0f2g01i<S4VQ2`g01iVS4WO2S4XQ1I!s9%j6f0f2O2Q4WO3dg01jb!u2%f1O3O4S4Yi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!xs$9i2:4__p!s4%:S4Z!xA&1SQ1s!wz%[!#Lk$!s3%\!yr-9!s+$:S4]f0Q3ip,1SfKO3i2;7__arith!t@$;i2<;liafast_de!td%<Q1OQ!yW-!yE$Q!yM&Q4AQ!y9&Q4C!w47Q!xs9Q4SQ!xq9Q!xl'kAS4^Q1rQ4OQ!xu%3gO2S4_O3S4`Q!xu$kdS4a!sJ$!y>%[O2S4bQ10Q3^O1O3S4cO4Q!y'%dO7S4e!x`,!tL>Q!t-$Q!t%&bQ1<O3S4f!sq&O8Q4UQ4Y!x5%!x%%!wx%!wp%!wh'g!wh+f1!#Qo$f0!u:&!#VD%4iO2S4j!sC&1!sC&k!#X>,;O1S4lO2S4mO2!x@7nf0Q3c!x@'!x5%!w~%O:!$Q`$lGS4oQ1TQ3hg01laS4pQ4;O1O2Q!s>$g01mlS4q!s;$!#Y,$!sT$g!},&rO2!sQ'!si%o7S4s!si0Q1eQ!s9&!#UA0[O1S4tO1O1S4uO1S4vO2S4w!t4&!t%%O2Q4:Q!#4z'^!#Vr-Q4<fop+01_!zD%Q4ZQ!{'%v!sM+f<!un1g020E!#8L%3HWFO2S4x!|5$T!#a5'!&:?,S4yQ1_!&/z-!wC$2!wQ$zO2S4{O2S4|!{m0!{p5g021ZS4}!yH$@Q1rf2O2S4~f1g0228S50!z&$O4S51!|A[!#4}84O6S52!{6B!|W&g022VS53!s4$!#6>$!&?]%2S54!|T&2CO2S55O3S56O3S57!{r$!|W+58O7!|TI!s`&!|FKi2=4__x!#;;$=!|T&59!w9,1Sf2!|W+1Zf1!ty$O2S5:!|^%5;!#[i&f1Q1Zf2!uB&<O2S5=Q!|R8=!|X&5>f0Q3t!xw-!yw+=O4!yw/i2>1H!s1$>!|r$!|&'uQ!|h2Q!|c&!#_@,Q1TQ2D!|h%5?!|h/uQ!|c34w!s_/!sT%O2g0239S5@!tG-h!}''!&@--!#ci-!#cx-hO1S5A!}I$5BO1S5!#W$$!s$2S5DO2S5E!~>'!#dh:!#dq05AO1S5FO1S5G!s|7O1S5H!#ep%5I!~^&S5J!u?,2?!#3Z-2?Q4vO2S5K!#38/S5LO2S5Mf1!v,$4LS5NQ5MO1Q!v50uQ!u;%O!s7&5H!#ci-5P!vq&S5Q!sX,!tN-5K!wE5S5RO2S5Sf!s9$NQ5S!~X$5a!#iqd!#i'$!sN%O2S5TQ1T!s6'!wF$4O1S5UO2S5VO2p!#ZM$!#F}Pcp+02b!#oQ%a!$E>&!s0%H!s0+I!s0&!&&G$!#l~'c!%@=D!t,$!{L%v!s82!%5C,!ss%!%6$9!si4G!si>!%,08!si4H!si2!$}=&2c!$}=7!sT'!$}@/2c!sI$!sE-!$uU+!sB5!#Le$!$h7O2d!w'&!sk+!$m312b!ww+b!ww+b!ww+bO!%HYTp+02h!#N/%f!#N/8e!#N/`g!#N/'e!#N/Ee!#N/CeO1!#N/<!sC'!#N/7j!#N/S!z$+e!{`Id!{`4d!zu6f!{`?e!{`4e!si9!{`=e!{`4e!{`6f!{`<e!{`4f!{D/e!{`1!sB4!{`W!xH$f!sk-!{`3e!{`+e!{`+e!{`+eO!%I^:!t'$!w6?f!w64f!w66g!w6?f!w64f!w66g!w6<f!w64g!vr/f!w61!sB4!w6Wh!t`%!sk,!w63f!w6+f!w6+f!w6+fO!%J?Rp+02l!#3n%j!#3n8i!#3n`k!#3n'i!#3nEi!#3nCi!#3n>i!#3n>n!#3n\i!zi?h!zi4h!zi6j!zi?i!zi4i!zi6j!zi<i!zi4j!zM/i!zi1!sB4!ziWk!t`%!sk,!zi3i!zi+i!zi+i!zi+iO!%K;8!t%$!vI?j!vI4j!vI6k!vI<j!vI4k!v,/j!vI1!sB4!vIWl!t`%!sk,!vI3j!vI+j!vI+j!vI+jO!%KkPp+030!~2&n!~29m!~2ao!~2+m!~2Fm!~2Dm!~2?m!~2>32!~2]m!y|?l!y|4l!y|6n!y|<m!y|4n!y`/m!y|1!sB4!y|Wo!t`%!sk,!y|3m!y|+m!y|+m!y|+mO!%L[6!t#$!u\<n!u\4o!u@/n!u\1!sB4!u\V30!t`%!sk,!u\3n!u\+n!u\+n!u\+nO!%M&Q34!|X%32!|X831!|X`33!|X'31!|XE31!|XC!sl$!|X;!sC+!|X86!#o]T!y7&31!y7;30!y7332!xs-!t_$!y7,!sB5!y7W3!ws&!sk+!y72!vc$!y7$!s0%H!s0+!sX+!%M,533!tj/2!u-1!sB4!u-W4!sp$!sk-!u-32!u-+2!u-+2!u-+2O!%M,O38!{=&6!{=95!{=a7!{=+5!{=F5!{=D5!{=?5!{=?:!{=U!xa'5!xE/4!xa16!sB/5!xaZ7!wG&!sk+!xa35!xa+5!xa+5!xa+5O!%M,237!te/6!teZ!sp%!sk-!te36!te+6!te+6!te+6O!%M,M3<!zF&:!zF99!zFa;!zF+9!zFF9!zFD9!zF?9!zF?>!zFU!wN$9!x@/8!x@Z;!w$&I!v$,!x@19!x@+9!x@+9!x@+9O!%M,Y3<!tL$!sm&:!tG6:!tG+:!tG+:!tG+:!%0cL3@!y_&>!y_9=!y_a?!y_+=!y_F=!y_D=!y_?=!y_?B!y_U!wzQ>!tQ$!wH&<!ud'!yZ%>O!%Fj/!s6&!%80K!uP$!{=$?!sd%!uw$2u!w~%!%2M;3@!%LnM!tb$!yi%>!yi+>!yi+>!yiND!yi&B!yi9A!yiaC!yi+A!yiFA!yiDA!yi?A!yi?F!yiQ!sN%f!%Ln%3@!y&2A!y&R@!y&'!xY$A!y&/A!y&>C!%LnK3B!t`RA!t`'C!sd%!t`-B!t`>D!%LnK!t`$!zb%B!zb+B!zb+B!zbNH!zb&F!zb9E!zbaG!zb+E!zbFE!zbDE!zb?E!zb?J!zbY!xs,D!xsRD!xs'!ww$E!xs/E!xs>G!%Lni!v+$!tN$!wO$F!tN/F!tN>H!%LnI3F!zA+F!zA+F!zA+F!zANL!zA&J!zA9I!zAaK!zA+I!zAFI!zADI!zA?I!zA?N!#5}Y!xaLG!xa'!s4$H!xa/I!xa>K!%LnD3J!sf>L!%GsG3J!yG+J!yG+J!yG+J!yGNP!yG&N!yG9M!yGaO!yG+M!yGFM!yGDM!yG?M!yG?R!yG[!wy$L!wy>O!wyI!%g1'3!%g1'3!%g1'!u2$5g0277S5W!w%C!$/L=Q33!$<0$g028LS5Xg0297S5YQ33!&ND%!s%/33O1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O!$l@$!$A[$8O1S5`O2S5ag029OS5bg02:4S5cQ1rQ5YQ3DQ1_g02:SS5d!tY$[Q4VQ!$Da&5eQ5_Q5`!s:&!sr%fO<!$Fm3!$=\%!$=W+!$<c?bg02;5S5g!$<G%!s~%h!$;U%!$;S:Q5af0!$9f$O4i2?7!$H`%!s9$?O>Q2u!wH%g02;\S5i!u=$rg02<9S5jg02<US5k!s<%O2S5lQ33g02=5Q1F!w|%2sp!x%1O6S5mg02>GS5n!s`%Q1XQ1XO4S5oO4S5pO3g02>gS5q!sF&5pO3!z6%1SQ1T!$&C'g02?DS5rQ1<f0O2S5s!ws%5sQ3lO2O2S5tf4f1!'[J%2S5uO2i2@2Hx!{K$@!s+$4Q1=Q5t!{70!%iD1!sQ$!{7$!zXa5Z!$E3%5XQ5YQ5ZQ!yv+U!wz&vQ5bQ!yd1Q5d!s`$U!y_'UO2!y\&!yQfK!sy'S5wQ5gQ!yLFv!yL,!yA4Q!y<'Q5jQ5l!uZ$mQ!xH%xO3Q!xC,x!xC1!#zp'!x4/o!x4%yf6f1Q5u!#4K%!w~/y!w~0T!w~z[!w~1[!w~+2C!w~&z!w~:[Q2C!w~&!$DP${!x%l55!wvJz!wvO[!wv,|!wv0|!wv24!wv6!$Ak%}f8!wv;}!wv0V!wvz]!wv1]!|v,L!'Oh$5~!w~%60!w~:]Q5~!#7K&~!|~t5~O2S61!x-I60!x-O]!x-+62!x-/62!x-26!x-6{!x-$63f:!x-:63!x-0X!x-:g02?nQ1F!x,/!#8Y3p,2HLO8!st$rg02ADS64p,1S!wa&5Q1XO3g02Ad!sqL_!%0_'g02C:!s^P!%,/,g02DS!u6PQ64!vq-!u6$6!u6'El!tVQ!$J'+g02GC!u;R!%-B+g02HX!u<U!$#m+O2S67!u<'Io!sqU2!sq08!sq'KF!sqK4o!uM&!%00/!t-$41!su$!u]$L[!tjLTQ1[!%49,g02N1!scR2!sc-OG!scK3kp+03`!'^n6p+03e!#r-$!#I&$!#I#$f!'Zc%5`!'Zz$69O2Q1Q!{F$!#Iy/!sU11[!sU&:!sU$!&1L'3zO2S6;O1S6<!sd>L!$Th$6=!sl&>!tC&!$P?%!tG?j!sY&?!tG%1!'p'1!s%d3^O1O1S6!&L|$!s$NS6AO1S6BO1S6C!ur@5!sO$D!u?&E!u?z!s%56A!u8CF!sGA!s$%S6GO1S6H!xNA2Q1MO1S6IO1S6J!ub&K!ub&!%?h8!s%'!%?X%6LO1S6M!tG/NO2S6OO1S6P!tLA1!tL&QO1S6R!tL&S!tL:1Q2<O1S6T!t5'UO2S6VO1S6W!u[C2XO1S6!s'$Y!t5&Z!x?02Q2N!s~'[O1S6\!sy@3dO1S6]!sq&^!sq$g02P\S6_Q6Vg02Q:S6`!$cm&6aO1S6b!sy@4tO1S6c!sy&d!tl&UO1S6e!vdC!$xF$S6f!sd&g!sd&!tE$h!sd@!vr%i!s_&j!xh=!vC$!$_I&S6k!s/'lO2S6mO1S6nO3!tr?;!sV%o!t9&p!t9%6_Q6mQ!vI-qO1S6r!'e#&!s$3!#ZgIi!#Zg%g!#Zg8f!#Zg`h!#Zg'f!#ZgEf!#ZgC!'4s;!sC/!#Zg7!'4yT!wg/hQ!#9>AiQ6:O2Q!#8s6iQ!#8]EiQ6?O2Q!#6g6iQ6EO2Q!#4N6iQ6KO2Q!#3C6iQ!~}$!~O7iQ!~1$!}o7iQ!}Y$!}77iQ!|y$!|q7iQ!|V$!|N7iQ!|8$!{X4iQ!{=$!z}>!so2j!w#=j!w#Gj!w#=j!w#=j!w#=j!w#=j!w#=j!w#=j!w#=j!w#=j!w#:j!w#A!~|Jm!~|&k!~|9j!~|al!~|+j!~|Fj!~|Dj!~|?j!~|?o!~|`l!zZ=m!zZGm!zZ=m!zZ=m!zZ=m!zZ=m!zZ=m!zZ=m!zZ=m!zZ=m!zZ:m!zZB!sm2n!vbGn!vb=n!vb=n!vb=n!vb=n!vb=n!vb=n!vb=n!vb=n!vb:n!vb?!~<I41!~<&o!~<9n!~<`40!~<+n!~<Fn!~<Dn!~<?n!~<>43!~<_40!z=F41!z=<41!z=<41!z=<41!z=<41!z=<41!z=<41!z=<41!z=<41!z=941!z=@!sk22!v;=2!v;=2!v;=2!v;=2!v;=2!v;=2!v;=2!v;=2!v;:2!v;=!}PJ5!}P%43!}P842!}Pa4!}P'42!}PE42!}PC!sl$!}P;!sC+!}P87!}P`4!yn=5!yn=5!yn=5!yn=5!yn=5!yn=5!yn=5!yn=5!yn:5!yn>!si26!uv=6!uv=6!uv=6!uv=6!uv=6!uv=6!uv=6!uv:6!uv;!|dJ9!|d&7!|d96!|da8!|d+6!|dF6!|dD6!|d?6!|d?;!|d`8!yQ=9!yQ=9!yQ=9!yQ=9!yQ=9!yQ=9!yQ=9!yQ:9!yQ<!sg2:!uY=:!uY=:!uY=:!uY=:!uY=:!uY=:!uY::!uY9!|&J=!|&&;!|&9:!|&a<!|&+:!|&F:!|&D:!|&?:!|&??!|&`<!y4==!y4==!y4==!y4==!y4==!y4==!y4:=!y4:!se2>!u<=>!u<=>!u<=>!u<=>!u<=>!u<:>!u<7!{HJA!{H&?!{H9>!{Ha@!{H+>!{HF>!{HD>!{H?>!{H?C!{H`@!xo=A!xo=A!xo=A!xo=A!xo=A!xo:A!xo8!sc2B!tw=B!tw=B!tw=B!tw=B!tw:B!tw5!zfJE!zf&C!zf9B!zfaD!zf+B!zfFB!zfDB!zf?B!zf?G!zf`D!xR=E!xR=E!xR=E!xR=E!xR:E!xR6!sa2F!tZ=F!tZ=F!tZ=F!tZ:F!tZ3!z+JI!z+&G!z+9F!z+aH!z++F!z+FF!z+DF!z+?F!z+?K!z+`H!x5=I!x5=I!x5=I!x5:I!x54!s_2J!t==J!t==J!t=:J!t=1!yJJM!yJ&K!yJ9J!yJaL!yJ+J!yJFJ!yJDJ!yJ?J!yJ?O!yJ`L!wp=M!wp=M!wp:M!wp2!s]2N!sx=N!sx:N!sx/!xhJQ!xh&O!xh9N!xhaP!xh+N!xhFN!xhDN!xh?N!xh?S!xh`P!wS=Q!wS:Q!wS0!s[2R!s[:R!s[,!x-JU!x-&S!x-9R!x-aT!x-+R!x-FR!x-DR!x-?R!x-?W!x-`T!w6:U!w6,g02QX!uz&!%t5$!tt$!%jj${O1S6s!&rz,2S6!&MI$!&Tl'2!%1+$4xQ4|g02Rmp+04!+U+'!t;$p+03oO5g02TAS6u!%3X$4VQ6OQ5_Q!&N<-1f!sW$O1O2O5!&U[%!s:%VO1Q1rQ!sd+X!sd5f0O2O5!v$$5f0!%p/+p+044O6!sb,W!tH9!uY,v!t{$UI!t7$!uA/Wp+041O5!tV/!$9k511Q!$:|0wO2S6xQ5[!yH&W!$c4%V^p+04Y!t1/Xp+042!t1/Y!&U-<6L!t4,O1S6yO2S6z!t6$!z6$X!t6&X2p+04Z!t6/Yp+043!t6/Z!t676X!t&'!xz$|O2S6}!t/$!u1%!t/&Y!ym$[!t//Zp!w>$!t/-[!vJ76Q!u5,~O2S70!t+$!tm$Z!t+&Z_p+04\!t+/[p+045!t+/\!t+8X!t++71O2S72!t+$c!si$!t+&\5p+04]!t+/\p+046!t+/]!v;8I!t+,3O2S74!t+$!~4$!'6O%2]Np+04^!t+/]p+047!t+/^!t+14u!sz%5O2S76!sz$l!s_$O1O5!$WC%1!&-c@!%|TE!&-306NO2S77O3S78!%|O&gO2S79O3S7:g02^iS7;!s]4yO2O3!$W'A!}J$9!~'$!&jl&1ef0!tB&<!t7$!s8&y!#5D%129f0p,1SO1!$Wd$!s+$<!sg,6O!tn&=Q6zO3g02_PS7>!tb$z!#31/af0!{x,`O1!#3&'6Q7=f0!~x/`Q7=!sR,_!w5o!vt,\O2S7?O3S7@Q!vo6w!voY7<!t$&A!vh&w!vhAS7B!vk1!sc$CQ6xO3Q!vf&x!vf0c!vf&dp+04b!vf-9Q7C!vf1bQ7C!sR,a!sR$+048!+_h$!ss$!{w$!so$4Q1!%^-+4dQ6VQ2CQ33Q1u!%Vs%1w!sY$!%Vs+!sT-!}M11Q!$Ib&O2S7D!so2g02_nS7E!st=6m!sY&2!&f}'2!tJNk!tJ,F!so2g02aTS7G!stK!&%]3!#6#+O1S7H!t8,I!u\'LQ5FO1S7J!t@+c:S7K!u6M!s|/L!s|&!st-d^S7M!u6N!s%$!&h+/2S7N!%\O%2g!s~+fBS7O!s~S!vB+3d!t/-!t5+PQ2!z@%!xi,gdS7Q!t5/!wBM11!#8:,!t71R!s[$!&pz/!tA,iBS7S!tA-!#CA-!#KqK!$K_%4!$K_84!$K_`4!$K_'4!$K_E4!$K_C4!$K_>4!$K_>4!+YZU!x/'f!#3;;!%z754gQ!~x4Q!~s%f!sT8!~s;!sT9!~X4Q!~S%!sT:I!|v2Q!}g%!sT:!}L3Q!}G%!sT:!|z3Q!|u%!sT:!|A3Q!|<%f!|<3gQ!{[>Q7S!s[-!{V2!t?/h!wK<g!tm6h!wK<!sT9!wK;!sT:!wK:!sT:!wK:!sT:!wK:!sT:!wK:g!wK3h!wKFg!wK5!#3yI!$L\%4!$L\84!$L\`4!$L\'4!$L\E4!$L\C4!$L\>4!$L\>4o!#3y\j!z~<i!xH6k!z~<j!sT8!z~;!sT:!z~:!sT:!z~:!sT:!z~:!sT:!z~:j!z~3k!z~Fj!z~6!t=/l!vs<k!tk6l!vs<!sT:!vs:!sT:!vs:!sT:!vs:!sT:!vs:k!vs3l!vsFk!vs3!~qI5!$M9%4!$M984!$M9`5!$M9'4!$M9E4!$M9C4!$M9>4!$M9>53!~q]n!zN<m!xF6o!zN<n!sT9!zN:!sT:!zN:!sT:!zN:!sT:!zN:n!zN3o!zNFn!zN47>Q2`g02jaS7Tg02k?S7U!x%&oO1!#XZ%oO1O2Q7UQ1UQ27!#Zq%!sE$!sO'!{E'`!{HJ!$K1%5!$K14`Q1=f2Q1!,^t11!#JE3!$sy$OO1S7V!#JM5!,Y;%7W!sq:!s/1!si9S7X!sl&Yn010!s#$20!%GR%!}5[!$Lv'5!$LvE5!$LvC5!$Lv>5!$Lv>5!$LvQi2A1b!s3$A!#aj%!xq$r!t9&0!s3&!u,$1!s3&^!u:+r!yM%53!s3&l!v&$!s3%!#XQ$1ef4Q6`!w[$!,j1$7ZO2S7[Q!#Yr&f0Q27f5!v/$S7\O3!#Xc$!#`4k!#[^&7ZO2O3S7]Q7;g02k\S7!sG'5wO3S7_!#[zSf0!s|$Q27f0!x?%!#[v'f6!#_^164Q7[!&aj%5`O2S7!s'$ag02l?S7bQ7[Q7`!ulI!&aDP!%?k?wQ4MQ4O!&`B&7c!vrBO!sV$!%EL$WO2S7d!sa+eO7S7f!&a$+!t]V4LQ4MQ7]!wP+!sS?7]Q5g!&kB,@O3S7g!&az&!&a|C!u9$!#q_$Uf0O2S7hQ1Tf0!uN&iO2S7j!sH'X!&aa$!zz%kO2Q1_Q7kQ7`!|b%!|z+!xh$!{x%2!xm/O3O6!yM&7aQ27f4!yF&!#a`&4Q7\!su$Q!{~16!{~&l!{~+7b!sQ%!yA_!wmi!|?'S7m!wpB_Q5gQ!wbNS7n!s^$!wF-27f!#63$S7oO2S7p!wI$o!wI6S7qf0f7!#49$!wL2g02lbS7rQ7\O1S7sg02n8!s3$!wf,sQ7\!w_+7l!wW+Q64f0!wj%64Q1ef7!~\%!tP$!wd+!s\6Q27f7!u2$!sR$f0!x:0l!x:,7nQ!u2$8p+055!u23!tD&6!tD,S7tf1O6Q7rQ7lO1S7uf0!u>+64Q7u!t}%7t!up$oIf8f5O!%<p&64g030^S7vg0325S7wQ27!sH%S7xO1O1!uc'g033LS7yQ1aQ7x!ui+g034Zf9f6!sy15oS7zQ7vQ!sw%!sF$S7{!sw$5`!sd&!sQ%6OS7|!tx${Q1b!sA'!t++6lQ1eQ27f:f7O2!%-/,7}Q4z!vS&!%IF`L!#3J00Q19O1O3S7~!%INB!%@g%zO2S8!%IY'!s+$?!#=O%!zv$64Q!t|$O2S81!#3?$81!s6$O2g037SS8!&nI$XQ!v%%!uh%;f8!uh/!sg&3!&x@,mO1S84O2S85O2S86O2S87!t,$6Q2!s4$8g037nQ83Q85!#9O_!%M$D!t?%9!#9C08:!'%m/!#75ETQ26f0O2S8;Q!'$#0f0!v:,=f:!v:6<!#G3$!|C0!y9zm!y9$8=!y9I!wf%>!y91S8?O4g038O!wf&26Q8?!wl}OQ!%b<'2!t^$@!u3'!'$vH!sf$!&x^$8=Q89!#v`'!xFH_f0!tE$Q1_f1Q1Z!ug%!#<&4Q!x4%o!#5Q15!#u9$87Q88!|D$9;!|2$!#8^$8!%~b%!#=>%vQ1rg03:_S8BQ8AO3S8C!}-&C!|G$1!'Up%S8D!};&<C!yp$6Q7|Q8<!ww$O2S8E!s~7=eS8FQ8EO3S8G!s~&GQ1LQ20O1S8H!sy&?GS8I!#O+$5!-1K'!#L[6!s+%5B!#Ke'8J!#Kr,8K!s,%L!x#$`!tQ%@Uf0Q1XO2!#r19!t%/!sAM1!sYR1!s>:!sq-3yO1S8!$1?,!s$~!vE$N!v01!uF;1!s5:!s>J!us>!s>8!#u[-{!u=E!s$kS8O!#R?,10!'7x$0S8PQ33Q1Xg03A2S8QQ1!%\C&8L!%\=-1eQ8LQ1ZQ5`Q3D!%px$8RO2S8SO2S8T!|3%Up!%k7$!%iT&lp+05!-<6%IQ1rf;!s:-3S8VeQ8V!sS'dp+05A!sS-?!s:-3S8WeQ8W!sS'cp+0!|6$!sS'>!s:-3S8XeQ8X!sS'^p+05C!sS-@!s:-3S8YeQ8Y!sS'Yp+05D!sS-D!s:-3S8ZeQ8Z!sS'Rp+05E!sS1!s:+3S8[eQ8[g03BJS8\!vw-rQ1<f7O2S8]O2S8^Q1_Q8]Q8TO2S8_O2Q1SQ!s<+!wB/1[!w0%!'ao$8ag03C1S8bQ8^Q8_!sZ:rf0!x]$4Q1[O1S8cO2S8dO2S8eO2g03CZS8f!sh$^Q4Vp-0Q8^!uH$!s1%Q8^O3eO3Q5!'?B$rQ1_!s{0_!s=%g03D@S8gQ1_!%q[%8hO1i2B1y!sP$B!sV%S8i!ub$]!vc&!uy%jQ8TQ8eg03D^S8!%t7%!s%1e!tC0!s19e!sS&!t%$g03EDS8l!tm+EgS8mQ1e!tm%O4O2i2C1m!sc$Ci2D1n!s1$DS8nQ8LQ8L!tq'LO2Q8SQ8dQ!ti9Z!tiFZ!ti/Q!td'Q8mQ1Z!t_,!tZ%!tU%Q5`!%hx$Q8RQ8cg03FKS8o!%iZ%!s%%3DQ3D!tA:5c!t;&3Df0O1!t'&4S8p!~S$[Q5eO<S8qOBOBO<O6f6O4S8rQ!ym$G0S8s!'vV1!%PL%2S8tO!'?D$XQ3DQ8!,?m$8sQ3JO1S8u!sA'KO2S8vg03GUS8wQ7rQ27fH!#^,%S8x!#RC%!sS$8x!s1+7`O2S8y!#G[,!s_$J!s_&!#OM2000Q8w!%c$18zQ!'o;%X!s7&{!sv'8!sb1S8|!se$!%fp/8}Q!'mg%X!s7&~!se'6!se29!tL$!#Ed$LfI!#Kb/9!#IT$!sa&91!s1+4zO2S92!uY,!sf%NfK!#FL3!u`4p,!%jv&93Q3cQ!ti,5!ti34g03HFS95Q1[Q3_O2S96!#E`%!v3$97!wq'!%pc&XQ3`!sl38Q8{Q4=g03HnS99!sr%f1O3pB0000i2E2Ha!yr$ES9:!sS%!s~'!ss/!sF$;Q!t\%!u7%<Q97!u7$_!xg'!tI1=!st&!tD%5`!tD,!t>'>!sH&8y!t61?!t6&1aO2S9@Q!ua+1a!ua+1b!t>3A!t>01a!t>5B!uV01bO2S9C!tI1D!y#%fS!#[j$9E!{N/9EO2Q!{C/1efU!#V;,!{>4!#SC'UfRO2O1O1S9F!sx0F!sx2!sX+WfTO2S9!}l$!t+;|!#W;%VfSO2S9H!#T&+S9I!t50I!t53!sa'XfUO2S9J!v+&K!#Th,!t>49G!t/%!sz&GO2Q9C!sz,27fYfVO2S9L!st&MO2S9N!sm/g03IRS9OQ!t8'!sr&K!tn/!tk+ZfWO2S9P!su&Q!tf7!y@%2gO2S9R!y@,2gO2Q80!y81S!y802g!y85T!sH'!{`2U!t6&84O2S9V!t6,!s7%WQ8>!t91X!t9084!t95Y!zK085O2S9Z!tD1[!{n'pO2S9\!{n-p!{n,q!{n3]!{n1p!tI5^!{n1q!~F3_!tF'jO2S9`!tF-j!tF,k!tF3a!tF1j!tF5b!tF1k!tF3c!{<$!#\b,af^O2S9!+R9$!#3|$e!yN0e!{>3!sc-cf!sW$fO!#]G/!{=5!%vh09gQ3qQ!#9h+7!u]3h!ts$yQ1aQ9fO2S9i!t`0i!t`3!sP$27fef!{'$j!tV99O!#9@+dfaO2S9k!#:'-l!#9m%m!y@$!t;'mO2Q9Z!|E0!si%ffcO2S9n!#YT29o!z$&p!tN2!#nh~!#nh/!#Wb$8LO2S9q!#\V09r!#XKG^Q1rQ9q!#Wl%5hQ4bO3O3S9s!#hf'!#j4B!t8J!#p,$!#UJ1!s2$!#U3$S9!-fN,S9uO2S9v!#nwU8Lf0!|g$f0Q!#J=$!s?,!#bJ$f1Q9u!#Y^5!#KT$WO2fOO!#Yb%S9wi2F9__sat5905!s<$Fi2G!s9+!tZ%Gi2H!s9+!tg%Hi2I!s9+8!s9$Ii2J!s9+9!s9$Ji2K!s9'1!#^K$Ki2L!s9+!#v-$Li2M!s9+!ti%Mi2N!s9+!'Yy$Ni2O!s9+!&/}$Oi2P!s9+!u4%Pi2Q!s9+!u4%Qi2R!s9+!u4%Ri2S!s9+!u4%Si2T!s9+!u4%Ti2U!s9'2!u4%Ui2V!s9+!u4%Vi2W!s9+!u4%Wi2X!s9+!u4%Xi2Y!s9+!u4%Yi2Z!s9+!u4%Zi2[!s9+!u4%[i2\!s9+!u4%\i2]!s9+!u4%]i2^!s9+!u4%^i2_!s9'3!u4%_i2`!s9+!u4%`i2a!s9+!u4%ai2b5cstr!s[%bi2c4cstr!s4$ci2d3Hx!sA%di2e6heq_ml!s6$ei2f7heq_!sT'fi2g!sG%s!s6$gi2h!s6$lk!s6$hi2i!s6$sn!s6$ii2j!sg$mlz!s7$jO!#L<$!&4?'!#f[H!#u7[4L!#y~G!#gG%b!#3L+!#g6;!#b''XO2Q97O2!#g;0!#h}i4MQ9q!#hjC!#>}$L!tR3S9x!tUg9s!v3$f!#jAE8`Q4m!tU5yO;!$]f'5?!#X+0XO2O2S9zQ5_Q8PQ1XO1O5Q!#eG'@Q8LQ!#]}%!$5S%!#]}$!#]D$S!#]D1!#\o-<!s:-3S9{eQ9{!#]D/B!#\B0!s:+3S9|eQ9|!#]D/C!#]q0!s:+3S9}eQ9}!#]D/!#\o-A!s:-3S9~eQ9~!#]D/!#\o-E!s:-3S:0eQ:0!#]D/F!sS1!s:+3S:1eQ:1Q8rQ8aQ!#UR4!$\}$2S:2!#UR-:2!#UR$uQ8vQ!#U:'I!#U:&:3!#@g-:3!#@g2!sT$K!#U/>zQ8|Q8}Q!#Sm-MfJ!#Sm/:4!#Sm-:4O2Q!#Sb4OfL!#SbB93Q94Q96Q98Q9:Q9;Q9<Q9=Q9>Q9?Q9@Q9AQ9BQ!#OG'T!#OG$:5!u[05!#OG4V!#OGD9!v~$S:6!sr06!#OA79J!#O8C!#M~&7`O2S:7!s{07!#O/49M!#Ns?J!#Ns/J!#Ns-9Q!#E\4!st'9N!#NO5[fXO2S:8!tn,!sg3RQ9SQ9TQ9UQ9VQ9XQ9YQ9[Q9\Q9]Q9^Q9_Q9`Q9aQ9bQ!#If4bf_O2S:9!#If+::!uu0:!#If:9k!#I]?9gQ!#I//kO2S:;!t%0;!#I/79n!#H~A9j!#H22:<!#Hr-:<!#Hr:gfd!{p1=!{p%85O2S:>!t?3wpB212F!s+$G!s+$!'mj$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!#8<$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!+$Z$g!s+$!+#'$i!s+$!#>R~!#>R7!#IR'!wC&?!#KL&:@!sfA:?!#>eT!t5,AQ!&Qu$13!#Q#%!#>z39xQ!#;z0@!#;z0!sr'O2S:B!#<#&!s;&1O5!#9#%9z!#8x&Q1eQ!#>`%S:CQ9z!$5&'9!$x,/5Cf0!su$N!$t>'2Q:!$t>05BQ:C!sK'!t8&:B!t82!#MG/2Q!#M:-O2S:DQ:B!tQ+:B!tQ0E!tQ&O!tQ+3Q:D!tQ1DQ:D!sK'g03JCS:E!sb$p,1SQ3gQ8LQ9up+03Vp+04J!ya&!'~G'i!$v/%34O!'~E/!sN'gQ!+%Z,!sN7!#B7iv!'{2/!#Cf>9u!#B76:FO;!'u^+!xM%G!s7&9up!'v3$:HQ4oQ4r!sm&!sL%IO2S:JO2O2Q!vY%F!+%y/!v^+Wp+04G!v^3!+&#+p+02e!vc859Q!'{e<!s]%4!vr3!uF/!tx'K!uF+!'w0-:LQ4oQ5?Q:IO!$]c'5JQ5!s>%EQ5!uX$Mp+02X!s?&!$0_\g03KZS:N!#3pU`!#3p+5DO2S:!#X9':PQ!sxX!sr%HO2S:Q!#Y30:R!saB_!#Ly/S:SO7O7S:!+:1+!t_::PQ:R!#WtH!+#m%h!ud$!'|3'f0O2S:U!'|z&:V!sN'k!sN%!sK%!xG$WO2S:X!#;>'!%&P'f!$Gm1i2k2_H!tG$ki2l2RS!s2$l!#w2$n211100001012!s/$00Q:M!y<$QQ5R!y<$OQ5PO2S:Y!y<&!s?$!y<$!++n,!s%$2bQ4>g03L>S:Zg03LjS:[!#z3$MSS:\!s1%N<S:!%;m$UO2S:^g03NeS:_!ww$\O2S:`O3Q!s_$Q!sZ$Q!sU%2CO2S:aQ!sP&ZO2S:bO3S:c!sM'!sB'33O2S:dO3S:eO3S:fO3g03ONS:gO2S:h!tw%Q:h!{J'O3O3!{N,!+30$!s+4!#4c%f3!+3L%4O2S:iO4f4!sA'O4f2!s2-!#5>'O4!#aVB!{IX!$T;$N!s+$tO2S:jQ4_O3S:kQ4MQ!|Q-l!#=>A!|/$:j!sV+mO7S:n!#aQ+!u&m!ti%!#TZ+!sjW!#8^$!t}+!}D<S!smG!tY+!s$%S:o!umw!+6m$!wX-p!u+<!#4KA56!#4K/!#fA0!#hJO!tO;l!s@<mQ!#5a&q!+;8:6O6S:r!tbF!{?K18O2S:sQ5wO3Q4M!#iA&wQ54O3S:t!vp+u!tAaL!wg$!#j6&S:v!#8;CpQ:RO7S:wO8!s$,!#8H@!s+$=i2m4__x!$R0$mi2n4__x4!s4$!$0h$:!#6V2!+6t&f3!+E^$:x!#8^-3!#8{$y!sM,4!sM&z!$1J$!#>X&!#4`${Q!#@`$S:|!sX,2Q1Zf3!#6a%}O2S:~!#:912!t>%:}!#\z%!#?2$!sg+6!tA$!sZ26O2S;0!#:m%f7!#OP%e!$ZA%!/W=$f!$Di$;!#Yd%f7O2S;2!t#/1Zf7!+?5%!t-%;0!#OX0!s+>!+?10m!s+$n!s+$:f0Q5Lp,1SfK!+?@66f8f3p+02_p+05D!#\\$;!#<I-!#<C&o2RP!s2$o!#<C>Y!#;y/!#sHk:TQ4S!|~-!#B\\!#do,!#H\E!#4y';3!+N5J!+Rt+:Vf1!+B&+k!zd%!za%!#Nm$;4!x04!wv,p+02\!#Gs14oQ:GQ:HO2S;5!#@'5!w64!#=zI3O2S;6O4f3!#=zew!#9QC!#<bDo!#8<Z!#7Y;5O6S;7!yYb!#;#$!yY,!y+%!#5jL!#5b$!#5T5!#3R%:!~X%:UO2Q:yQ:|!#4'/5!#4'65!+Ek'f6O!#3W,4Q1Zf5!#5A$;8O2!z<%:{!#3Z?!#3N6!zP,!#3F63f4f6p+02]O8!zi4KQ:LO2S;9Q5@Q:Mf3!+F2$:!+GO%:Y!s8+Y!s8%;5!s8';5!s8&9!s8+9O1g03P:!$v~B!'+p>!${q&5\!#QO&XQ5Y!s=-O2!#Z--5UO2S;:!'+z8!$|e'!sS&!#k_%!#Zy';;Q5\Q5!'7E&!sr%<!',?b!#\\%K!sy,!$\\C;:f!',?1!us05\Q2~Q5_O1S;>!uv%5UQ6=O2S;?!'/m9!uN$;<Q;>Q6=!uW&6=O2!uTc;=!uT,!sv$!uQC?!uQ3O@g03QO!'/]%!wj&g03R\!'?c?;@Q5oO4!'0<&\Q!s7&O2Q5@!|d&3h!+SN13!#YL%O2S;Af0!zf&A!t>$T5Q2`g03TQS;B!#fb+PfM!#nw3!$dS$;CQ2!$I~&!$}t$2`Q;B!#<[$Q2lO3Q1Tf1f!t<$D!#g'%1Tf0f!z'$E!sX,2f1!sX&!sL%S;FQ;D!sF,3f2!sF0g03TnS;G!t9%f0n20!$Uu&12!s-%!$6p$!$Ns%!ts&;F!~~$B!s+$4!$e^-QfN!u[7p+05B!#:p%>O4!t_&2lQ;CO3g03UNS;HfPfLO2g03V0S;IQ1T!s7%Q1_fLfPO2Q7U!s8%O3Q7UfQfMO2S;J!uQ$!sU$R!tK$1_fNfR!%6BK!+vC%5!+vC$S;K!%,{2Q7Tf3!%/;'fSfVO2S;LO2S;MO2Q7WQ!%+dn!+vt'5!+vt?fU!%+\A!+vl8fVO!%+T;!+vd?S;NO!%6f41Q1TfSfOO2Q;H!v>&QfTO2S;!s:$IQ1TQ1UQ!s4$1_Q;O!$uI%U!s<'O!vx-RfUO!%2{%!s`,!xo%Q;L!s`%!xBI!+wp%5!+wp$S;P!%3?33!w~s!+x,'5!+x,?fY!w~B!+w}8fZ!w~=!+wu?S;Q!w~:!w;&TfWO2S;R!}/%TS;S!w&?!vh07W!vO,!t57!$&o/Y!$$>,T!s:-3S;TeQ;T!$&o/Z!sS-X!s:-3S;UeQ;U!$&o/[!sS-W!s:-3S;VeQ;V!$&o/\!sS-Y!s:-3S;WeQ;W!$&o/]!sS-]!s:-3S;XeQ;X!$&o/^!sS1!s:+3S;YeQ;Y!$&i5_!#on%;Z!$&i-;!ut%!$&i1`!#b'$;[O1S;\!#zL-;\!$&l7b!sW&]!$&oG!$DC%!sk&9l!$&Y-9oO!$&>`k!$&>$;^!u,0^!$&>4m!$R_GmfjO2S;!v\$S;`!s{0`O!$Rb9oflO2S;aO!$RbEnfkO2S;b!$&Y,;c!t50cO2S;d!$Re8pfmO2S;e!$Px$;f!sg&g!tD:;a!$&s-;a!$Rh4qfnO2S;h!sw&i!wT3OQ!t3&!sj'fO!$R`6rfoO2S;j!uL/!$N71!$':byfvO2S;l!$':+;m!th0m!$Mz={fxO2S;n!xE%o!$'FJ;!v;$p!t50p!$MO:}fzO2S;qO2S;r!$'R?27f|fyO2S;s!$'[2;t!$'[-;t!$'[:~f{O2S;u!#AE2!$yB$!tE/!+x$;!#Tc1!#U,'~!#TQ-S;v!#TJD!#R;@wQ4MQ7!#bt-4O2S;wQ4OO3S;x!#H[&!#b`^;xQ5gQ5w!sr352!#SJO!#SD-!#:c&!$jU$2Q1_Q27!#G'%1UO2f4!w+0!#RD2:f0g03W3S;yfzf}fUp+05mO5!#R+,!$02~!$02z!$0+Ci2p2Hl!vl$pf0O1Q1_Q;R!vP$g03WPS;zg03X1S;{g03Y?S;!%PK%5Zg03ZKS;}p+05\g03[US;~!zw$bQ1rp,1S!s0%Q6;!s9'!+sM%!s4$fY!s-&X!s-&W!sU&!$#[+!$sc$!#Vm+!sM$V!s>'vQ1rQ8BQ27fX!#;#$<0O3S<1!sG1FQ!%'C'!$6Y%L!}<7S<2O2S<3O3S<4!u/'!t:&fU!sy'g!#@:%!sG'O!s/'m!sP&TQ2i!}B%3!s$Cg03\2S<5!s0$]?S<6!'op$5!-BQ'!s0$1w!s:+2!s0&O4g03^QS<7O4S<8O3S<9g03_[S<:g03`iS<;Q!'o34!s%~~Q;>O1S<<O1S<=O1S<!s5$?O1S<@O1S<AO1S<BO1S<CO1S<DO1S<EO1S<FO1S<GO1S<HO1S<IO1S<JO1S<KO1S<LO1S<MO1S<NO1S<OO1S<PO1S<QO1S<RO1S<SO1S<TO1S<UO1S<VO1S<WO1S<XO1S<YO1S<ZO1S<[O1S<\O1S<]O1S<^O1S<_O1S<`O1S<aQ2\Q5[Q<;Q!sd%bO4S<cQ2bQ;{Q<:Q<aQ1XQ5_g03b7S<d!sP$XO1!s-$YO1O2S<eO4S<f!sZ-;Q!tr%gQ6~!t+'!tt$hO4S<i!sP-gQ6|!sH'!t}$jO4S<k!sH%g03cES<lQ2lg03dSS<mQ<dQ<eQ<bO2S<nQ!tI%o!sw'!sP&eES<pg03f7S<qg03gES<rg03hSS<sQ1!u4$eO2S<tQ<rQ<nQ<s!$8B+S<uO!{y$vQ!sS&O4S<w!t1/Q<p!tS$!sE,x!u#+iaS<yg03joS<z!v\&6JO3S<{Q<zQ<nQ1!}l$3S<|O2S<}!t#1!uW%nQ<uO2S<~!uW%=0!tL4qQ!u3&~Q!t~&=1!t_-=2!sX'x!t-:s!%%8$=3O2S=4!t6&5!t6<=4!t6+6!t6/7!t6=!vr%!%1k<!s50!s2-!'U&2S=8!s71!s?,9O1S=:g03l;S=;Q5`Q!z_&VO1S=<Q<sQ7Z!zb$==O2S=>O4S=?!tx'yQ<zQ=>Q8L!tx&!%8e%=@O3S=AQ!wg$=B!sU,=AQ<{O2S=C!{$,!sf%!#d<&<;Q!}#$=DO4S=E!v23=;Q4l!vs$;Q!}E$=FQ<!#B;+1S=GO2S=HO2S=IQ<dg03mIS=JQ=D!$jm$=K!vv'!vR+yO1S=!&Af%S=M!ud%NO4S=O!u_0<dQ=FQ=KO2S=PQ=M!$??+!sd,QO3S=R!uo&S!uo-R!uo&T!uo-!sk$33g03nWS=UQ33!t2$D!tp&=LO1S=VO!#rK$=WO4S=X!v//g03o!|S%LQ6@O1S=YO1S=ZQ=;Q2g!ut$40WS=[Q<hQ<jO2S=\Q=G!su%]O4S=^!z2U1Q!yd=_O1S=`!tG%1eS=aQ=]!$t@$=bQ<sQ26!v{%cO4S=d!y\1b!$C-0!{>4!,7M4S=!'[{$=f!u&&!s6'gO3S=hQ=RO2S=i!wK-h!w_&j!s:1!w_$k!w_-bQ=f!zP0\O1S=lO4S=m!vP:2Q!-0J%=nO1S=oQ!sU%p!{#?2~Q<`O1S=qO1S=r!wa$S=sO2S=tQ=JQ=l!zr&uO4S=v!to,<aQ2g!#8C&!w;$wO4S=x!zm4rQ=uO2S=yQ!%'+$3S=z!v6&{!uz-z!v6&|!s:1!v6$}!v6-!sm$33Q=UQ5ZQ=lO2S=~O4S>0!tH1gQ73!|r04!$HB'S>1O3S>2!tT%>3!s_,>2!tT%>4!s:1{O2S>5!us-!t+$5[Q=<O4S>6!s@11!v5'^O1S>7O4S>8!sH15!sH&2~Q!w?$>9O1S>:O4S>;!wt3>:!t4&<!s@,4W!x6+g0433S>=Q1aQ=[Q>7Q=<!|l$>>O2S>?!y3$UO1S>@O4S>AQ2iQ;{O!ux$BO3S>CO3S>DO3S>EO3S>FO3S>GO3S>HO3S>IO3S>JO3S>KO3S>LO3S>MO3S>NO3S>OO3S>PO3S>QO3S>RO3S>SO3S>TO3S>UO3S>VO3S>WO3S>XO3S>YO3S>ZO3S>[O3S>\O3S>]O3S>^O3S>_O3S>`O3S>aO3S>bO3S>cO3S>dO3S>eO3S>fO3S>gO3S>hO3S>iO3S>jO3S>kg044AS>l!#IY&!&Cm$fWfWfg!$Mq$fWQ1!%ax&X!%\Y,!$G/G!$&v?OQ7;!$&I+!#Oj@S>m!tU,0!tU%1!s>$nf0fY!%j:3fW!%X$&!%EE&5[O1S>!++p$>pO2Q7bfWQ>p!$&,2!$A3%Z!$BA0^Q:!vw$q!s='d!$B'&0O2S>rO3S>sO3Q:gO2!$Am+!#TxA!s6'2Q4~O4O4S>t!$/NY!,M]C!#U-$mO2S>uQ5gQ!%\}'O7S>v!$:-fO!$9{4>u!%U+'S>!$+MC4Q!sH,!$Z,9Q!yhD!%YP2:O1!tR-xO7S>y!$'>Q:!,O-2_f!%_V&S>zQ1!,Nt&UO2S>{!$7]%!sC$|O2S>}!#[c$!s8%!-'o+f3O2S?0Q1_f3Q1b!st$?1!#WX1!#W^9Q4y!#S'+fYfvp+05Rp+05SO6!{o/O3O6O8Q2KQ4?!0<}$?2Q?!&fC'?Q?2O1S?3g045QS?4!~d&[Q1QQ7CO1S?5Q5[O4g046WS?6Q?2f0O2S?7O!&b]$rg0479S?8f0O1fXO3O2i2q2bs!vX$qO2eQ2KQ!tC/?3Q!t611eg0486S?9Q!#VX$]Q!#VSOZ!s-&!#V[1!#VSB!#Vz&!#VS-!#qU%3S?:!sD1!#VP4P!#VP7?;!se%<!u%'!#VM&!#Wi'gp!#o4$!sG'!#VM3U!#VMLQ<5O3Q!#VC'Z!#VC'Z!#VC'Z!#VC'ZO1O4Q<7O4S?=Q<aO2S?>Q2\O2O1!xR$Q!xC,Q!x>%Q?9Q?=Q<bO2O3!#r8%!xA$!#[X+Q<8Q<cO4eQ;zQ;{Q<9Q<fQ>j!%t4&O!wP$!xp=\Q1Qf1O1Q5_!tP86vO3S??!tK,!#9s%!#:O,!&fx$6vQ6vf!%~c&6!w}$!sp%6v!#:S6!#:V55!$|?J!#5F'4O3S?@Q7;Q?@!#:dG!#3\$!tN&!tm%1e!$'P%?AQ?A!#:u&!~N%!&ij-!$,Y,!#;11!ud$!#;21_!#KC%?BO2Q7bQ6vQ?B!$>76!#;3:!$VC$[O2S?CO3S?D!#;>,!s/%!sH$!#H:%O2S?E!sd,>rO3S?FO3O3S?G!#;\'!$XM$49@S?H!sl'b!$WC+>r!{;$!t[+?F!s/'DQ:f!sB%gO2!#<N-!$W=?;6!$?}-S?I!$@$:S?J!#j__!%'v%!$Cz'?K!$?lY;7Q58O7S?L!$@wC!$O6C!$Na,!$oC\!{=+S?M!sVA?@!%'e/!$@mi1_!0zq&?NQ1Sf4Q1TQ5=!-@B&?O!#<l%4!$MH-3O2S?PO2S?Q!#<Y%5O2S?R!#<i'!sX$!s;%S!#mN$?SQ4m!#qN3!#<t>!$@r+3tfY!$hk91p+039!#=3,8!#=38!#;f<6P!#5p,!#5^-eQ!&fc$1XO2S?Tg049lS?UQ6OO1S?VO6!#<fEQ?>!$Qd$!#6};!#8O%e!#8OAf!#8O0iQ>i!#7H-70Q5[fYfYfn!#Jq%YQ!#5V&fZ!#7D3>mQ>nf0f[!#IK4YQ!#I0&Y!#I0K!$dz$[O2Q:b!$dg'?E!#4S%W!#I&M~!#vgE!#Hm_!&:1%2S?XQ4MQ!%vQ'S?Y!$]^[!#GZE!#I%'4bQ?X!#GU+?Z!tD-!#G]$!#G[\Tf!'#@$S?[O!$Xj$\!s;%1ZQ1[f!&DY&1SQ>~Q1_f2!#G;%!#G2C6t!-V`,[fwp+05V!#wm/!|xH1QQ70!#AA;fZ!{g1!|kG!|J%gO2S?\Q6~!#BGEh!|vBi!|v1kQ>h!#A@/}Q5[fVfVfo!|v&V!|v,W!|v<X!|v5V!|v+V!|v+Q!$Z6W>y!yX0!$rYD1!11g,bO2S?]!yE,_f1!#MA'^!y%/f0fXp+05UO2!xfV6}!xf=W!xfU\Q6|!x[Fj!x[Bk!x[1oQ>g!#F=/!$ZU<~f1Q;6O4S?_!#@fb4MQ?X!~n+`!#42+!#>JA4M!#GM%?@Q?XO3S?a!#>X&!#>PM!u`,>~!#Sn&f!xl$b!w0$b!#>&$c!#3+,!#=<1f0!#=3:5SO4S?d!{`01TQ?9!wC$eO2S?e!s4'nO2S?f!wj6o!wj1wQ>f!&RK$Q4WQ2`!+X&&rQ6_!&&K$f0!$UM'1X!$Dn0S?g!sJ%Q;BQ1eQ6vfXO2S?h!$Uq,?i!se<O2!+Qu$!%}'$A!tU&2l!tU3!sf'?g!sX2S?j!yv&!$T8Ag04:MS?k!ygU:?Q7;!$qT,6!%-'<!#M2$!ub+O3Q;!%kb%!%4T1!uR7!&-I$!uR$eS?l!vo,WO2S?m!vo/nQ3@Q!$P_$?n!$S4&!vC,h!yq'!s<0mO2!sZ'i!$Rn,Q;GQ!t+/!}e4!#@-0!#b&/!#@@-aQ?EO3S?oQ?FO3S?pO3S?q!#@73S?r!wi+!~HE!#K[E!#RSD?X!#`s'!$sb+?s!t$C!#3?J:?Q4MQ!#31,!#J_P!w0,?N!#35%3!#J7$>|O2S?!'@6$Xf4O2S?u!x@/!'4,$3!s@%v!#J9$w!#J+9!#3hK21p!#_},S?x!#:9/4O6!zz8!~a%?n!#3-=y!{D,!{A$XQ6vO2S?z!{2-zQ4WO3S?{!%jD%!sH%|!zg&?|Q?{!s2%g04;1!sH'!zpE!#T},!zF,}!zF,J!zFe!#R:P!#TGD!#Q{'!yf`?tQ?u!vk&?v!y2IQ!xb3S?~!xe2!x]&z!x]=@0Q!x`-S@1eQ@1e!sk,!#:B%vO2!s1'!$,z%2S@2!y;&!#:T0w!#:T0xQ>e!xg3!xA~!xAD!#9PV!#_l$!#9P,!xZg!v}%v!#9u0!xfV!wr-eQ!wZ:xO4eS@3!w]-}Q>d!#cU%?!tm$!$qY&Q6OQ6JO2S@4f0O2S@5!s>&?h!#nC$@6Q?TO!$YB&5!#eb/!sk%@4Q?h!$KK$@!&LN$@7!sU+!xy2!~e5?C!#`L+>rO3S@8!~s&S@9!sS4D!#`y,!s/%e!#a`+?EO3S@:O3O3S@;O3S@<!#3d1O3S@=!#`t7:i!$L6/@>!#Fu&@?!$ybC!$~E[54!#fg'!#;uD54!#S_%?XQ55O3S@@O3S@A!$~a/O7S@B!#=2e!#VB%7O2S@C!#w24!#U/-@D!t>aLQ4MQ@C!su+E!su+!%<W\!'G4'!{A%FO3S@G!#Jf+!vo+?XO3S@HQ@CO3S@I!wTN@I!&jv$@JQ4MQ78!#c11!#c/Q!,33'!s%$!%'2%h!$PK$TQ5=!$Pc$S@KQ?QQ?R!}t,1ef3!'LV$@L!uc&M!}t$Sf6O2S@!/S~%1eQ@N!~-&OQ@L!#b|;!#bv6n!#?|:,1Sf;!#?},7S@P!#4Y/?TQ?VO6!t_$m!#b<$@QQ?UQ?mO1S@RO6!u@,!#9e%aO2S@S!uA&!s?%f!s`&U!uB+?f!uB&V!uP$S!sG&WO2!#Mm5}!#:?/=0Q>c!#RYB!#G#E!#QtVaQ:?O3S@X!#Qte!#Qk%c!#J?+!#Qn<Q!#QP5!w7+~!vS7=0!vS12Q>b!#QB;!#Py1!#Pr/@Y!s3/Z!#Q#T?jQ!#N2'!#N'/@[!s3/\!#F++@\!#N83@Y!#N86@[!#N8'@Z!#N81!t+/!#@]3!#M@p!#L`r!yu-!#@Dd!#LD/?w!w9/]!#F5Y!#Kq?@\!#F:=^!#Kq,?zQ!#F}3@0Q!sJ-S@_eQ@_!#F[3=1O2!#Ao9=2!#FK3aQ!#A~-=5Q>`!#3D~!#3D?4bO3S@`!#3Do[!#3?Z=4!#3?75!#3?07Q>_!#3?N[O2S@a!y}/b!#3:d!s{$!#6$,S@d!#35,d!#354a!#357c!#35+b!#352c!#35~!#35~Q!yf-!#35u!wA$e!#30wd!#30=f!#30E!sJ,S@geQ@g!#3046!#30<7!#303^!#300?Q>]!#yJBdQ!#y%5S@h!$2d7!#H&VOQ7;!$p[%54!#F/%i!#H8'j!#I/C!#ywX54Q4MQ!'/b+@kO7S@l!#Y]I!'0R,=9!%<''!#x~[I!#jG$7oO3S@mQ1Sf3Q1Tf2Q!2,8$S@n!s5%=9O!#xmD1TQ1UfZO2fZ!$~f%Z!'$>,@o!$qn$W!#y#0Q!#lx'=>O2S@p!s4':!#6@7?!#6@0BQ>\!#Th9!tO$Y!tO/qQ=@O!$AL$@rQ1TQ@6Q1eQ@q!%n8$@s!#Tw,!#TH4!$7%D^O2S@t!%fp2!sE+]O2S@uO3S@v!sH'`!#h\3CO3S@w!sh4dO3S@xQ!#Tm$!$?9%!$7P+!ta,@t!s/%g04;QS@y!s1%<:S@!%xF$!&#_'@{Q@u!ty,`Q@8O3S@|!t$-!$7`;@>!${#+@Q1rf5O2!$7f-O4S@}!#Unv!#T}$!%b['!#7gAQ!#VC/S@~O7SA0!#T=`!#39,;wQ5w!'s3+!s}B!#U^D!#U1,!#3wP!#3t@wQ4MQ;w!vQH;w!#4I/!%Z'b!$B[&!#4]%@O2O3SA1Q4MQ!#VLI!#V>$!so+9qO3SA2!#VL1!#VPVi2r4__x!&#X$!~C1!#3K'5=!%TY%WO2SA!$#@%f1!'80$1!%T]%!$:k,4O2O2SA4!sB$Xf6O2SA5!$:h&Uf8O2Q1Tf8!#6Y%!%UJ-=@O2Q!#WV$6f7O2f8O2SA6!#U$'A!'=`%A7!sV%8LO2O!$;I@!#WW=!s+$rf0fZ!#W_7Q@of?!#7Q$!#W`$!#7[$:!#7[/@QQ!#WG0@p!u<$SA8Q!#W1&!#V~%p!#6\$A9!#7v7B!#7v0CQ>[!#ds2!#7R%4Q!#7G>!#7A2`!#do3d!#d0$A:O3SA;!#6>9!s^+@y!s+${Q?CO3Q@8!#5n@!#F9D!|O]54!%ub$A<Q!%cbR!#5S'O7SA=!#5Pk!#z9%!#5PI!#4d\!$/5'!#OnAX!#4dn!#4N$!wA+77O3SA>!tWH!s[%A>Q@FO3SA?Q4MQ!#4\3!#JaV;4!#4''27!#|W%O!'>f'Uf4!#3a$4!#3a33!#3a&f4!#d6$A@!#3[+@Q6J!sC%3!#3X@!#3L1f0!1e\$Q@of>!#CZ&6!~}0!#ca&!tW%A8Q@W!~r&TQ!~g:C!~g1EQ>Zg04<[!/6s'5ZQ4<p+03lQ<0!#Ch+X!#Ch+!#3o%AQ<1!$;N^!'LOD!'KzH89!xi-!$<<D!'Kw$!'Kb'!';%6fZ!w3%2SAB!#Gj0!$ME&<!&aJ$Q<0!sg&!#ye0!#D\2!#5;'EO3Q>r!$H/<!#N%D!#MF-!|n@2!+66+9qQ@i!'>LK!|&%!u@&@!%R}$rQ1ef1!%q,%eQ8LQ27f!%>R$!%S21!$ZF'fZQ@ofU!%q,1!ss%AA!$cj$>1!/5j$<0O2O3e!%Of%<1O2O;!$??C@sO!'eG'!$?<8:!$ExY=>!{K&!t/C!sT%D!$@E@=E!}%1OQ>Y!#<j%27Q27Q4!#gx-ACQ6VO2SAD!w<$!#pn$ZQ?:!$]g&[O2SAEO2SAFQ=M!#M~$!#=B-p-0!#UB<e!#UB7AG!#UBN!$O6Y!&k},8DO2SAH!#JP&AI!#:|[;!#8yA!#=c$!/@>'O7SAJ!#UXI!#:8$!$Ok$O!$pP0!2Z<&O3SAKO3SAL!#HJ&MO2SAM!#zF$!#=[$!%I{%f!#q+$AN!#?T,!#xj$UO2SAOO3SAP!}Y-!#VfNi2s4__p!xt%s!xn0!$qT&0!w:&QO2!$[{'1ef2!&'}$AR!$\,&AS!z1+f2Q!y}%T!uM$Q27QAC!#x9%!u&$UO!$QBC!s+$sf0Q!/|i%X!$mr/Z!$mr&A!{W$!2#u$AVfNp+03I!#;11!{p+<1!tf&X!w5&YQADO2eQ64Q6aQ4mO2SAZg04?ESA[Q6V!#:B^!$V@=dO7SA\!#:aB!yzAL!#N5/!xt%!'e/&SA^!{BB]!$b>3!#;DD!$PZ$4iO2SA_Q!$a5-1!xE&`O2SAaQ1_QA`!$a92!&C{'!wh%2SAb!wk/O2O6Q1TQAYQAZO2eQ!#\b+N!$72'=I!#?~7O!#5{0SQ>X!#\_81eQ6VQAFO2SAcQ=Q!#\X%AdQ!#\X'Ac!y1&eO!#\XP@u!#[o2:`O3SAf!#K`0!s[2v!s[1!&Di$\O2!#LB%;!#LB7SAg!zF+!#Zdx!$1T$!#ISI4!#K8'3!uJ$CQ55!#N9$!$1N0Ah!#KNv!{o%!#\2+Ai!#K~A4Q5gQ!#98,jO7SAk!#N8`!#\\-Q!$3--@C!$3-+Al!t3a!u_$!#[m'SAm!#[Af!#L~$]!u$'4Q!#:4$nO3SAo!#:9&QO2SApO3SAqQ!$3J1?X!uZ$Q;wO3SAr!#NCNr!#l>$As!sz,AoQAMO3SAt!#NQ1!#\,T!s+$!}h11!$3`,!&>`&~!$3`%Au!$d[-!'\%$Q;1Q!&=t,!#[E%4Q6!#\?$f5!#9D%vO2SAw!vE&xQ!#[\&A7Q1eQAw!#3W%yO!$oxT!#[O+!#[M7AV!$41$fN!#[Q+O9!#;B/!#[L3!#6H%PO2SAz!u&&{!#[W1Az!u&&|!#6n7S!#6n0TQ>W!#[W2!#6Q%4Q!#6F4!#E;5?HQ>r!$M/,rQ:dO!$z>4SA}!#ECg!~Q%~!#W&`!{p$!$;='Q;7!$$_O:!#BO=1!#BO$B0O2SB1!z=0A`QATO2SB2!x$$!#<j%NO2SB3O2f4O2!#B,C!w]%!#;S'1ZQAV!{-$O2SB4!xf%B5O2QAW!yv'N!#rm1!#V91{!#V9/!yI9T!yI1XQ>Vg04@VSB6!sN+6VQ1u!%_U,1eQ<1Q=VO2SB7!#=U,XO2!#L+$c!#B}x!#Jr0!#Bzd!#6C%!u>$8O3SB9!#5|GB9!'9c,uO2!#C2KSB:Q!#C5'!#I,%!#C2-!tX%;!#W+$B;!t'%!yO0SB<f0QAVfNO!$lp/SB=p+05MQB7QB=O!$+X0!$cn3!%1wIAt!#Vl+!#:#+5!#L[+B8!#vN%!vT'!|rESB>!|c'!#W$%!#7c%0!#F$$B?!/fv$AEO2SB@!yg&Q1eQ!s@$Q2CQB;!#WF'!|Y+SBA!v6$!&8~$!v8/!#VrEAeO1Q33!#Ud7!%9+LQ33Q1eQ?:!x5$O6!#WMZP!uj&!tb=!sO&W!#WHAX!~81^Q>U!}M_!'yK-!|r@!|c%YO2!%2L/!#L6F8;Q1_Q=Yf1!#Ke2!%?5%:8!%y]2BBp+05L!xb1Q1_!#<<&Z!#Ki+]!#5V7^!vD1dQ>T!$0&/!#4nl!&b#A!#YB$!#c~'SBCO7SBD!#X#N4OQ89!#IU%!wL%_!$-d,!}UF!&Sc+f1!'y3%6O2SB!}C$F!#;4$f1!s;$!t&$!#:r3!$-H&XQ7|QBB!%Ct$BGO2QBGfO!#am2!#PW'c!wl,`!wl8d!wl1iQ>S!#tsA!#O\'AfQA:!#ON<!sM'@w!#tWe!#s-E!y39?`!xNA?X!#M20BH!%/O^!yq%I!#Klf!#<3'gO2O3SBJ!#KM2AP!$[b+AKO3SB!s'$LQAM!#9/,!t8EBLQAp!{B&!tI2f!tI%M!#K`1!#s3ZSQ!%P}&!#Ct$NO2SBO!#KK-!#m4$!#s0/gO2QAy!#J}%x!s;&fO!#rvM!#:\%QBGf>fNfO!#^i1!#JE2bO2SBP!tG$SBQQA|!tJ&{Q1eQBP!tK$SBR!|\8!%0-0=jQ>R!#Z58?;!t/$f0O2SBSQ!#Z&'?;!t-&TO!#Z&>!#YJ4@<!}>=@|!}3?!$csD!$3eD!{Y-!sH:!$30O!|EW!|/%!$18O!{?4!#SyT!w\0A3Q!%3-,!{2%SBUQA4QA5!{;,4!{;%!#B|$5f6!&kA$SB!0}Z%1eQBV!$18%!sS$!{S?!#SN=!#SH:BGf?fOp!%DB9!#SD1BQ!#S--!{\:j!{\1kQ>Q!#R{2!{J&4Q!{?<!zu+A;!{-/@9!zs8!#RjD!#R@W<Q!$<x/@~!#8[D!#8<a!zu%!$'QI!$'C$!zu2!#z=M:XQBU!zG,2!zG%@!&lL%@M!s;&!z/9!#zK,!#6M&@fO!'4l1!#S-0BQ!#S--!yT:!%9]0=mQ>Pg04Ac!$&A73Q1eQ<!tr%SBWQ<4!#HH^!#4e-!#RSa89!&?S$B!#ggHBX!&ae,s!#RHM!x8$SQ1sQBE!#RE0Q26f1O2SBY!#RE%Y!t$%!#Ig2BG!'dP+!w|&!$'/+!3K,%<3!sb&e!v}I!ua@M!#RK+:OQBX!,9AUf0!x`$Q1eQ5D!ub&0O2SBZ!#Qf+!uQ$!,=17BW!$%v$C7!$%v%3!$%v/4!$%vGBT!$$mB<!#QOZbO!}'&!$%vGl!#QTAm!|^1pQ>O!#N6~!#N6B!$$R%HO2SB[!#H4'\O7SB]!#NAI!$Ut-n!#N6b!tX%^O2SB_!%Of$=n!#N-?!%kH1BG!#G;$`O2SBaQB`fM!#N<;l!#N<+o!#5R7p!wr1vQ>N!$-j+ACQ6mO2SB!%l#$TQ1ZQ?<!#Z_%c!$-G?!$,yiB\!#;FD!$+PJA!+^`$!#L%$!$'^4lO2SBd!#^2,!$'[P!s+$!#h&5B^O2Q!$',$AT!$&s/!t?$eO!$&sOBa!#;@$`fM!$&S:ZQ<4!wi&fQBb!$&H&q!$&H$BgQA[Q6m!#:S^!$%|pBdO3SB!-}I&SB!#yAABh!$%|U!$%q4!wC$jO2SBkQ1_QBj!$%q5Q!$%d8BfQBg!$%d0u!|u,t!|u8v!|u1xQ>M!%aU/!,Mw+!#kL$!s0'fi!}D&!sB-!#:3'!%vG&!%W}:!&j0-!y=064!sv-!%X5%!s80!$0Qy!#7RE!$6u-iO!&$G,Bl!%_p1!#@4J!%Y>$kO2SBmO2Q!%Y+2!vC,p+05QO!%Y4V7=!%X9<!wl+!#=2T>Q2g!%Y<D=w!#<}Ax!z:1{Q>L!yk'eQ6mQBfO2SBnQ1!$1'1mQBcO2SBo!$?j$BpQAeO2QAd!#8E6!%vQ5!#yW5!$0E$bQ:dO!%tz6!#_uM!y|:AiQ;!'F/]rQ!#_d/!#Me:!'5=87O6SBq!#_AG!#q-&BKO3!#^:1BhQAnO3SBr!#MzS!s+$m!#:,-i2t4__p!~|%t!wp61SQ4\f!,nS$f5QBNO2Q4of7!xu,1ef2!#qv%sQ1Zf!#9R&tO!#{U'!sJ&lO!'Cj%!sG%uO2SBv!#:}Cm!#;'-!s+$t!#A/%!zD'1ZQB`!#{t'!$x,$Q!#{t&1_QB`Q8HO2QAVQB`p,1SfMfN!#VR11eQBn!%6o$BxQ?UQBnO1SBy!$''5yO2SBz!{Z&{!#_d2z!sk&!#|`8{!|y1|Q>K!#_d5Bp!#JY$}Q!#_\'Bo!s~&~!#WC,!s`%!}P/Bp!%F3$!%F%?1rQ!$9bO!$81[!$7\H!#HB+C0O7SC1!#CVC!$6qC!$6DgBr!%-Y$C2Q4MQ!$5\I!$5N$!}R2!$5@l!$5#1HO!$5#>lO2QAvO2SC3!{z%!$4r,C3O!$4gs!|k&;fMp!$4g:BxQ!|b$!#`Q1!$4Y/!|I:|!|I1}Q>J!#`Q3!|?%4Q!|4E6OO2Q@5!#Kg>!$4Eh!{:%4!zN`!z@%!$4EzHO2SC5O2SC6!y[0BjQATO2!#6M%!$48PBwO2QBa!#6n'!$3r1!xu'!#_r1!$3z/!xu:!%Fv0>0Q>I!xP0!&;OF!$'vB[!$'v'[!$'v'[!$'v'[O1Q5ZQB`!$'n0!y_&!$5Q-mQ2!&mv,Q<4QBnf[!#Gbx!#Rg0!#H1_K!tj$1!$4KNC7!yk%Q1s!#R/$!#m|-!%I<3SC8f0!#W>$!$480C!vX$LQ<4QC9O!$48hBr!#`k+Bh!$48+54!$4,RC:!|K'!$4,+f0!#P9$C;QB!$yC%C;!$3s$!'VG$!$3r1C<!up$!$3rWBo!$3rg5ZQ?<!$3j2!}H'!#aIL!%eF%!$3rD~!#KE@>!%NS0>3Q>H!#75yAiQ52O7SC=!#>]e!$#j'>1O2O3SC>Q4MQ!$LR'!#7KhQ4\f2O2SC?!#oz+1!t@$SC@Q1eQB!$8?%!#7CK1eQB4!#Hg$74!#ji$AVQ8DO2!$DG:!#F~1<gO2SCA!tS&B!#F~1CAQ73O2SCC!#7d6>3!xZ14Q>G!$#d7p,1S!t0&Df0O2SCEQ!#G2$74O!$#]>!%d6,!#~tD!%b2D!#~R~!#=q$>Q!%0d[!z=%73!z=%F!#EI1!#~f_!%_y3f3!wU$Q!%_a&@O!s;%7!-K-%!#DrLQ!%_41!#D90CB!#D9-!y\:4!y\15Q>F!#D92!yF&4!yF:!#<h=!x4]!#C#+!x4AGQ4MQ!wv-!#]?D!wL+0!wL%7<O!$&g&7<!%#4'0!wT/!-2%:!#BQ0CB!#BQ-!w5:!%R[0>6Q>E!#bz/4Q5[fXfXfl!wL%fXQ!#;k&fY!&;Y;Z!&;Y4X!&;Y'X!#bBa!%#1,!#aAH7j!#a/1Q!$~$0!#`wJ4!#_t;fY!&;,V!x@$!#`oB<!#<PA6!x/18Q>D!x/02Q5[fUfUfm!x/&U!x/,V!x/<W!x/5U!x/+U!&JZD?C!$yr-!$z61bQ!&lY'SCG!#a8+SCH!$02O!}@@!,[R+4O3SCIQ!'A5-SCJ!#XEY!#XBB!$j`-!#?w%K!t9xwQ!$jc/CLQ@k!&K53!#@2O!#@%+_Q27!&_<$!%@q$CM!#pP$!'Cc$f3O2SCN!#pc&U!#ax$Tf3!%5@&!&kMK1TfW!1tS$COfZfWf2p+05!'_f%6!}YW2O1SCP!}\;V!}\X1!}\E>7!}\B8!}\1;Q>C!}\06Q5[fTfTfk!}\&T!}\,U!}\<V!}\5T!}\+T!#r%~!#r%Oo!~;%Q!zj+R!#r+_qO2SCS!#r+5fVp+05PO!#q|W6!#8'<U!yMX5!yMF:!yMB;!yM1<Q>B!#S>K!#62U!&Wr%!#3[+!+E&+CT!$=AO;EQ!'p:&!~X/f0fV!%;v$K!$-4;<!#|='>!%\\7><!v31!',3'!$-9'fUfXO2SC!#;0$_!,`u$4m!#4|%!|X&!sS%!sJ'f0!sB/!w%a!#9R,CJ!vTPCM!#6z%1!$uD$U!#O]6f0fZfWp+05J!vb264QCU!u_%7b!s1%!#==3!uD_!sH;K!#]2C!z3@LQ4MQC!#M<H!#=^$!&jE1!#;&VCMQ!#:a+X!'W_$3O2SCV!#S>$CV!&iH8!#:c4!#:Y$!wV$p+05TO5SCW!#402!'^C%CUO2SCXg04DISCY!s9%!z,&!wa40!u{&!#^GF!&pQ%!$n9$a!'}VD!,1q%a!+W33CZ!yI~!yIjg04E]!x3$QO2!yST!#9~'!ySSSC[!yV8g04F@Q1qO1Q!yT-!4m6$!yTASC\Q!yB24O6!#4a$QCX!#4b+e!$i0+>?!#5v+@!#5v7AO4eg04F]!#5x$O2O6!s$wg04G>SC]!tJ/!'>&%cQ>kO3O4SC^eQC^g04HKQ;{!tw,[Q?=O!'@Q&>A!s/'!'>k&!'?6'!'?i'!'@<'!'@_'!'@|'!'AA'!'B''!'BY'!'Bv'!'C;'!'Cq'!'DD'!'E@'!'Ex'!'FP'!'Fm'!'G2'!'HJ'!'Iw'!'Jw'!'Kg'!'L+'!'Lt'!'NL'!'N|'!'OA'!'Oy+!tg+!'R6&!'Rq+!sA+!'Sa&!'TD+}!sJ3!'V,+!'WA'!'Ho'!'IH'!'Y#'c!#<&&O3!s$wSC_f0O4Q!y;+[Q?=QC_O4SC`eQC`Q8!'w[$!-pT%5^Q69O2SCa!/ue<5^Q6:O2SCbQ6<O3SCc!sG6>O2SCd!/_>1SCe!sQ6?O2SCfQ6CO3SCg!sG6EO2SChQ6HO3SCi!sG6ZO2SCjQ6\O3SCk!sG6dO2SClQ6eO3SCm!sG6gO2SCnQ6hO3SCo!sG52VO2SCp!+#q'SCq!sl6KO2SCrQ6PO3SCs!sG6SO2SCtQ6WO3SCu!sG6^O2SCvQ6bO3SCw!sG6jO2SCxQ6nO3SCy!sG6pO2SCzQ6rO3SC{Q4=O2SC|O2SC}O2SC~O2SD0O2SD1O2SD2O2SD3O2SD4O2SD5O2SD6O2SD7O2SD8O2p+01fQ82QCcQD8!1z9$82QCeQD7p+01^!s4$gQD6p+01Z!s4$iQD5p+01V!s4$kQD4p+01J!s4$mQD3p+01B!s4$oQD2f}!s1$qQD1p+05X!s4$sQD0p+01R!s4$uQC~p+01N!s4$wQC}p+01F!s4$yQC|fy!s1${Q4=fxQ1OO4!s$=!vQ,!{J$Q!'<c'^!'<cP[!s-&!'<k1!'<cB!'=2&A!';V&B`!t6'!';p&!'=-'!$@h&!sG'!';p3VQ!';pZ!#|rC!';p&D9Q<g!+1#2Cb!vX&D9Q<;Q<SO1SD:!sL4d!sL1TO1SD;!sL4f!sL-sQ6BO1SD<!sL4h!sL1GO1SD=!sL4j!sL1[O1SD>!sL4l!sL,>@!sD4n!sj01aO1SD?!sL4p!sL,=!t|5r!sj-a!sD4t!sb-F!sD4v!sD-H!sD4x!sD-r!sD4z!sD-s!sD&4=O2!s$=SD@eQD@eg04I_QD9!#5E%bQ5k!#Cn$JmSDAO2SDBQ!0\M$DAQ5`Q<gO4Q2bQ!s=/1[QD:!s=56=QD;!sT6jQD<!sT6DQD=!s=6YQD>!s=6cQ>@!s=6fQD?!tA6NQ=!tA7JQ<a!s=6RQ=F!s=6]Q=H!s=6iQ=r!s=6oQ=sO4Q2iQDB!}_ASDCO3SDDeQDDQ82Q1SQ3cQ1!4M?$1!,z5=!s%~!s%=}O1O1SDE!'ca2!s$,SDFO1SDG!sH=!s$GSDHO1SDIO2SDJO!#[9$!#PB&6;O2SDKQ1_Q6;Q!sJ%LO2SD!#d\$SQ5T!v^$!#7_%5~O2SDNO2SDO!sn/f\O2SDPQ1_f!&J$$1Q1|!tJ%QO2SDRO2SDS!sX0[O2SDTQ1_f!2]2'!5>A$DUO2SDVO2SDW!sX0ZO2SDXQ1_fZQ1LQDEO1SDYO2SD!s@$[!sS&3tQ1!4Rh,!uJ%!tn$]!uq0!#9N'O2SD^Q1!2%</!u^$_O2SD`!tR0!t=$aQ1_fY!tR$GO1SDbO2SDcO2SDd!t01!%a1,[!%a1&DeO2SDfQ1_QDe!%&d$DgO2SDh!sb7!'PC327f\fY!+LP4!+21$O3SDiO2SDj!t-$i!$;C$DkO2SDl!t-06!w#$m!xg$V!vC&nO2SDo!uf0XO2SDpQ1_fXQ!x9%qO2SDr!tz1gp!+@g&SDs!vh$!s8'Q!wg%tO2SDu!tO1OO2SDv!tO$O!tO&wO2SDx!sM1mO2SDy!sM$m!sM&zO2SD{!tv0WO2SD|Q1_fW!w^$!|F$}O2SD~O2SE0!#CL$E1O2SE2O2SE3O2SE4O2SE5O2SE6O2SE7O2SE8O2SE9O2SE:O2SE;O2SE<O2SE!sg$>O2SE?O2Q82Q3cQD!,1G<LO3SE@!#Rv-!#W;/!#iBU!26|J!$;',!vN$EA!#d:&EB!#V&G!#\Q&4j!$;#$DIO!$kd8!,3]+!ud$C!#U\0Q82QDMQE?!s/$KQDL!uxc!#`$V!#\=$LQ12Q!-1k$SED!#Yh$!'g\,!+lM-!#`wE7!$-`03z!}0$EE!#Z3&!w'O!{%%EDf0O!+9,%!#`[&1!0Xl$EF!wD;!+bA$p+03PO3!z$o!w-:S!#k@F!%t%,!vqIEEQ5gQ!zc+!v[R!+UX$0!%r,%Q1_QEF!zo=!w0$!vT$O2!v[;!zw&OQE>Q82Q5TQDN!~D25V!+fh'+02n!wC~!wCR!+ef'!{6LOQ5gQ61!wCa5!+Y,$1_f1Q5~!wB:5T!vS>!w;&SQE=!s/$PQDR!w;21Tf^Q1]O2f^p+05Y!w<:!#~A,!$e^,!%<7%!&,m$!&K8'!%zu'2!%`I$!$'u$!$f-3?CQ:bO!$f-?!'\$4?I!'\$/EG!+u6/!'Op_;7Q!'O3G!xg@!&xx$9O2Q7;!%pB,!$'mX:rQ!'OO/!#:?LQ!#lV'SEH!$=oW!$E/7!z\$3Q!'P6$IQ1rf3f!&:8$f6!&VF%ZQ1[f!/a|'_f3!t[$!$'|E!$f//!%$2&f^O2Q6t!1zT-!+Z/&!'Pg'^fzp+03h!z}%8!{f6WQE<!s/$TQDV!#3Ox7c!#;51Q!#:MR7!&{$$!2S&6!}]%]!-bL$EIf]p+05Z!#5v~!#5v,7e!z@XU!%-M]7i!#5M&DU!#9i<1Uf]O2SEJ!v-8!xi&[QE;!s/$XQDZp+05T!#ts3!%J41xQ!'\h>!'~ED!'}ID!'|^-!vnLY!~0-K!#zyZ>zQ>}!$g'$DY!#z_E!'zk/\fyp+05U!'Z_1!w-%]QE:Q82Q3tQD\!#I42!,Ou/3<!zw>!wY8!'H\+eQ?pO3!wd=!#8r$EG!+'M33!+'M%!#8i\!wpA!$>P'3!tv$s!&%+-!#C@6!#9QV!t2$>u!&#>4:s!&N[L!#HTD>u!sr3EB!#98Y!#9/31!$KT%5<!3-\'!s:&!#zk$Q?PO2!%XZ'!#EF/!#9/C!,VI1!50-,p!1fN%5Up+05VO7!z~6`QE9!s/$^QD_!#Mg~!#Mg9!&t,$!#MR:Q!#LjU!&CQ%!#Lo'!#9O94{!vR-y!#HB~!#HBM!+4t0!#6+T1~!%ACb!+2c$!#9{$1!#HJ:!#5u/y!#9v7dQE8!s/$aQDc!#HI2_f[Q1bO2f[p+05X!wC~!wC/>x!#=gWb!vq^!'gP$_f1!sm$!vj8DT!u|8!ve&hQE7!s/$fQDg!ve4!#aI/]!#aI&EL!$b~$ELfQ!vy~!vy/!%~l/AI!vGUAQO2QB0!#A%;XQEL!uI8!vF&lQE6!s/$jQDk!vF<!#d,6^f[!#d,8SEM!vm%N!%/5$ENf!#Xfp!%L\,B\!vQPB_QC5!vJ?N!t~8!vJ&oQE5!s/$mQDn!y%c!$FM+A^!#aDP[QAa!u:5Q!#ck~!#ck;!&IA$!#[{X4jQ!&Hz$!#[m8Q!#cN7rQE!s/%pQDq!#Vk5!'++O!$X][CL!%=41Q!%MzeQ1T!,<+%2!#r|%T!+Dl&EOf4O2Q>~!#HO@!s+$sf0QEIQ1TfZ!#ZE$]!&aL%!#Lb$6!y<<!v\T!$B9C!'-3,!#VS$!#KIVCMQ@n!#KI%Q!#KIEEJf]fZf5!ue%!#KA6uQE3!s/$sQDt!#5J5g!#V3%Q1kO2!s5,p+05T!#8f~!#8f,!%JC/EK!#8fTBm!#</'Y!#Rp=X!uU,!uaB!vZ&xQE2!s/$vQDw!#5Zl!#K,E!'U;+!v'HSEP!#6/+!ua%B3!v$7SEQ!#6:~!#6:<78!#6:bB3!#6:O{QE1!s/$yQDz!x&mBi!#:^RBk!#:^~!#:^N!%Y{$!wJ`j!wJOE0Q4!#jx$|QD~!#IU4YQ1qO2fYp+05S!#3r~!#3r,!$d1/!#IUL}!#IU]CS!#4L'}!#IU:a!u|8O4!$@dAO!$@j+!$#{%g04L;SER!$@l%_!$@lP\!s-&!$@t1!$@lB!$A;&De!s/'i!t6'!$@l&!$A7&!$''+!sG&!$@l3WQ!$@lZ!4CS'!s0$!$@l$\!$@l'\!$@l+ESQ<RO2SET!#wd%T!{=$O!$3m0ERQESQ<SO2SEU!sO&U!sO>TO2SE!$W-%EVQ5~!sO;UO2SEW!sO&W!#nM$!sO8VO2SEX!sO&X!#g\$!sO8WO2SE!%wf%EY!#d=$!sO8XO2SEZ!sO&Z!uC>YO2SE[!sO&[!6D'%!sO7ZO2SE!,a<%E\!#Rg$!sO8[O2SE!#RH$QE]!&[>&!sO6\O2SE^!sO&^!%Mf&!sO6]O2SE!-vy%E_!uC>^O2SE`!sO&`!w7>_O2SE!-u8%Ea!vf>`O2SEb!sO&b!tI==qO2SEc!sO&c!sO=>9O2SEd!sO&d!#3x$2!$CLA!s$%SEeeQEeeg04MEQE!~A$5k!,bc$O2SEfQ5n!,bq%<RQDIO4SEgQ2bQ!s@0S!s@&h!s@4TQ5~O4SEi!s@4UQDQO4SEj!s@4VQDUO4SEk!s@4WQDYO4SEl!s@4X!tP&m!s@4YQ1!tP$n!s@4ZQDbO4SEo!s@4[Q8DO4SEp!s@4\Q8HO4SEq!s@4]!tP&r!s@4^!u`&s!s@4_!uF&t!s@4`!st&u!s@3=q!s@&v!s@3>9QD}O4SEwQ2iQEfO1SEx!#5^DSEyO2SEzeQEzQ8!/W_$!yu'!#5t'^!#5t'^!#5t'^!#5t'^O1Q30f0O6SE{!zD&{!&9B&E|pB112!#9_$!t&Y!&$/%!t/%}!t/&}!#3^%SE~!t/%SF0!t2^33!t,$F1!t,%F1!t,'F2!t,'3!t,^5Z!t,%!%C#%F4!t,+5!t,'6!$=I$F7O2SF8O2!$Mb$NT!t2,f0O2QE|epB0124Q82QF0QF8!sO%P2SF9!tT,!sR%~!sR/3QF7Q1rQF9!tq,!sM$F2!sM/6!$vE%F9!u6,!sM%5!sM'!#??+!v12g04QPSF:!#?$%a!#?$P^!s-&]!s-&!#?8%!#?$B!#?W%QEL!s/'N!t6'!#?$&!#?r&!#Qh+!sG&!#?$3Y!#?$[!xsD!#?$&F;!|<%3SF<!x}&<!'9[+!|96F:QF;!{l-3SF=!s_&=!6YQ+!s_<!{A$3SF!,su%F>!sZF!zn$3SF?!sZ&?!sZ1!#9Q+SF@eQF@eg04R[!xe&`!xeQ!x]2!x>+!xeB!xB+!#hp,\!%4i$FA!$nf$1r!#en>]fZ!$Ju<!u%'V!y-,b!yX,]!yX>X!yX\]!yX+]!yX+]!yX+]!yX+Q!#8H130Q26!s=5!,{y'~!sY63!s=85Z!s=%!#9/,2SFBeQFBQ82g04SjSFC!$m-%_!y?$ng04U8SFDQ2`Q<{Q2lO4SFEO4SFFQ1SQ!sU3Q!sP%>2!sP&GO4SFH!sP><|!sP&IO4SFJ!sP>=A!sP&KO4SFL!sP?R!sP&MO4SFN!sP?h!sP&OO4SFP!sP?z!sP&QO4SFR!uH?zQ!,Lw$2gO3SFSQ4WO4SFTO4SFU!s^B!,IF$!'>J%3SFV!sc&!s'$X!scE!'nI&[O3SFY!sc&ZO4SF[!scE[Q1UO3SF\!s^&]O4SF^!w-A!sP%_O4SF`!v\A!sP%aO4SFb!tZBgQ71Q1LQ6LO1SFcO3SFd!sf&eO4SFf!#<:%gO2SFhO2SFiO2SFjO2SFkO2SFlO2SFmO2SFnO2SFoO2SFpO2SFqO2SFrO2!%Q5/1!%:#$TQ@4!&5j$FsO!%3=&!#`q$Fs!#WI%EPQEQ!$Rv/NO3SFt!#ZQ~!#ZQ9!+8X%f!#ZQZ!%\I$3!%QD$!3b/8!$Rq/!u_$u!#W&1!+5q'!#9V&!%\e$F;!+5Y$Fv!%bQ$!%R[&Fv!t=,O2eg04VDSFw!sV${O2eQ2`p-0Q5q!x{&FEO3g04WOSFx!yD0i!sG-SFyO4Q!sl%FyO2!/YF0eQFFeQ82QFHQFrQ!/l6+!'Tz$QCD!%'Y%!#fA~!#fA1!%VJ+!#agQ!w&'f1!%V9%!#_U5!zK~!zK=!%YG$!zK_C@!zC:Q!z34!z'6!~h$z!v3&!z''z!%Ys$!z'&!y8&>2!y~7GO3Q!yy;GO3SF{!yy,{!yy6H!yy%JQFq!&6I,vf\O2SF|!#3k/!&/,%vf]O2SF}!$6}$!%:6&!#3z&!#C3%|O2SF!+fe%QF|!sR,SG0!#4@%1!$86&!+'g~!+'g_!+jQ%!+]X&SG1O!+'jhXQ!+]#M^!+]#96p!#xb&XO6SG!%u60G3!#|I51!$Aa6:bQ!+{~D!s+5!$A]&4Q!-`eA;6O!$AzZ:rQ!3kl0!sdP!&:_B!-_E$!$BJM!yo/!$BUD?a!$BU'!#3d'SG4O!&0r\!$Sf:rQ1Sf4Q!3mL$!$S]$Q:z!$Ac&!,/^%!+2m$U!#;x2!z9>!s+$!-UV%!s+$!&Nw%3tp,1S!zU;!2|A$N!zZ$!&0a0O4!~j'XO2SG5Q?UQF|O1SG6!#<v8nO2SG7!sU&8O2SG9!uA&G7!#3W-:!#5z+<|!#5z6I!#5z=IO3SG;!#5z'G;!#5z5J!#5z$LQFp!#59+!'h,']!++o,G<!'jF%!tw'<!'j}$!#=?3!}>5!'e@'!$^?,!'e@f!|BPCLQ52!#sSKLQ!'n}/!$+MY@mQ1SQEO!%`H%!#>f%!'cL%!$+\D1Tf_Q1WO2f_!wW&_!wW/=!$/b$\!+2q2!$/]]!v|E!+6jJ!'sP%f!v`e@!4X}%f2!z/,!vYFQ1Uf_!vY$!vG:!#@C7=>O2SG>!{Q2>!tH,!}G,=A!}G7K!}G>KO3SG?!}G,?!}G6L!}G%NQFo!}G0!'E&'EL!&H4&G@!'E&$GAO2SGB!t{'@!&$#$!#3G$C!x}3!&a%OC!'/uC!#@B-!|_F!+w2'GD!$61[?Q!,Ad$1O2SGE!v@0BsQBuO2SG!'kK$SGG!yAG!$GX0_!$GX&GH!$GX$GHp,1SfSp+029!yY1SGI!#?r5!w%P!'MC,!#4~P;7!'ct$G!&e/Jq!#=F1K!$=mcB1Q!'i,&4k!'h{&GL!zG'F!zG,!wKA!#<q-!x=%GH!w?13NO6SGM!}uEPO2SGN!xl&O!}x,N!tZ,O2SGP!}{+R!}{7M!}{>MO3SGQ!}{,Q!}{6N!}{%PQFn!}{0EM!&{|%!te&EM!&|I$!#RK~!#RK7!&~Z+!#RK\!u@%!#P&4!|a%!#ft-`f]!/BV/GR!$Mg,GS!'?u$GSf!$?gp!'BYJ!';9%!#S,W!'B2,!x7+!v09!{=%S!u_8!{19bO2SGT!yG1GT!t6,!#:$,h!{'7O!{'>OO3SGU!{',U!{'6P!{'%RQFm!&bh/1ZQEN!#9z'!,BX$!#SN1!sK$!#lu=_f\!%8l=GW!t++!/|h$!}m+Y!wC$!#T;,GVO2SGZ!v<'V!sU,SG[!#;A~!#;AS!&W4'SG\!#;A]!#;7'Bv!#:yO!wL'GS!w%%]!$We$G]p,1SfR!#:z7^!#:zb!&Sx,!sH:!#:[J!&T'$!#:[,_!#:[cC6Q!#:I'Bv!yO,!#:IS]!vf13N!$Q=0SG`!#P,$GV!#OV%aQ?UQGVO1SGb!#P,7=yO2SGc!sU&d!~\,c!{u1e!~_+z!~_7Q!~_>QO3SGf!~_,f!~_6R!~_%UQFl!}$$!tv'7C!t`%7!4BN$O!sA'!#pl$2SGgQ!4S8%4XYSGh!tP+!,ps%!,7X$GiO!&Pj,!#8,T!&z~g7!,Vx'Gj!sVA7:!#8t0!#8vCQ!&zp3QB3!1EB$GkO2SGl!z;'3!0%r$4!'}l=NO2SGm!ym/Q82QGgQGi!vb&!v_3!%u+O7?!v'$!'dl+!uO9QGg!%tt0g04YYSGn!xP+!1Fz%!#@XjGj!#@-RGl!#<m4!#kD~!#kD<!#^i$7@!,/w$GoQ!#rwdGkQ2C!#?L;!#kZ1!y-&5Xg04ZnSGp!$$''5[!#3X%!+ik&CO2SGq!-zh+GpQ3D!%vo$[HSG!$$e,!sX&;;Q!30o$5{!-}Ee4MQ55!z9Dq!-zg2SGsQ!0MW'7C!0MW17CQ>oO2SGt!|d$+04ff1Q!0J6'7C!/}`%1O2SGuO2SGvQ1_QGuQGtO2SGw!#5,$!s<+!sy%!/95$O2SGxQ8bQGvQGw!sJ3!0DB,2CO1SGyO2SGzO2Q8gQGvO1!0IQ=8i!tP$u!'>r%!tg%{QGtQGzQ!0Hw^8nQ7CQ7!35i&7CO2Q>oQGyQ!0FaM8p!xe-SG|!0FG%0O4QGx!sf&!x{41!#j@Y!#4_@@Q!,:BL!&u8$GoO!#j+4!#aa9T!swG4!+u4'7SG}!#?tH!w-'!zB%A!%Mb$_f1!yQ$A!yu+Q1SQ;D!$g>$4k!z/%~!#?y4!0,e'3O2p,1Sf1O3SH!#7H-!'+4&!/fc%O8!$V>2Q!#~?$2\O2SH!%O@&!s9%!#:2+!{o$!#=k%Q!#=f,1QQH1O1g04[jSH2Q27Q2g!-&I%!#=}%!#Km%!#?l/FSO4!#@<4T!#@<=TO3SH3!#@<'H3!#@<5U!#@<$XQF!&By%Q!#x2+!#Ke,F}!+He,H4!uX-:A!uX3`Q1Qf0O1Q!uR%!+xb+O2O1SH5!uZ-!v~$!#K_$SQ!#xl/!t;,6!t;@!vm$F|O!'Hk-4WO3SH7O!#k#3!#k&4?DQ!,Y1'SH8QCHO3SH9!#yup!,}EC!#z?P!}49G!$02BX!#J&0H:O!&}wZ:!vp0?NQ?O!&_Y%!|-+!,@51!x<,;!#C72!s+5!#JZ0!,|8/!#{@>3>p!#{E+8SH<!#=m/82Q:AQH7!#C~I:@!#<A;:A!,bA1!#CO,F|!#>3'!#|^,!vJ,!#ml,!ypF!yNOH:!%;dh5;O2SH=Q!,^L%!'5='f3O2SH>f4O2SH?!x@/@!#OfD!x2G!x,&O6SHA!x$0!#Bo&Q!#Bj,!-2v'!#Bo-!tb-B!#Bt4Q!#Bo8!s95!#Byh!/wN'!y^<HB!#By3HC!#By+F}!#By1F}Q3D!up+1SHD!#;<$p+04b!03$1!6$a%I!$K'$!s:,3SHEeSHFQHE!//:/a!sV-_!s:-3SHGeSHHQHG!//=/b!sV-^!s:-3SHIeSHJQHI!//@/c!sV-`!s:-3SHKeSHLQHK!//C/d!sV-d!s:-3SHMeSHNQHM!//F/e!sV1!s:+3SHOeSHPQHO!#FC+!$3y$dO2SHQ!0fX$HRQ!0ha'HQQHDO2SHSO2SHT!#9n$!sG2!z$-UO2O2SHVQ8bQHRQHT!sR4!#DB,!s]&1SHWO2SHX!#F[$HR!#F[B!0hY$8jQHSQHX!#FPbHQQHQ!v]&HQO2QHDQHW!#FPQ!|F7SHY!0e{+QHV!/1<0!/++,!u-/!#=#$CG!s/&H8!$$n+O3SHZ!};+!&ujD!#WwW!'EK,4OQ?XO3!,V:$H[!#GRS!sl%H[!+]u$H\!#G`5!u/9!,'/P!#HL_!u_'@@!'Zj+7O8O8SH]!$3LT!x80!|l+1e!51g$!#9&$^!#H}/H^!|L/_O!$3W%!#>z&!,ps%H`Q1_f4!&wN$;8!#5?%!#9Y,SHa!#9b?nf0fj!#9_,!#Ig$=O2SHb!#9l'!%2/$c!#3c$7SH!/$p$;i2u6__sat!#7=$ui2v!s6%!#fg$vi2w!s6%!vA%wi2x!s6%!vK%!,A%$!02jU!#K,%G5Q!$4n'SQ!$4P/!vW,d!#G;DG8O1Q!#H</!#Jp3V!#Jp6W!#Jp=WO3SHe!#Jp+e!#Jp5X!#Jp$[QFj!#d-/H!,,2+F|!'Ja$Hf!#d90!#=`'!sC$!#MQ96!#Ib5h!#Ib7!#I>~!#I>{!#eUE!,Uf'SH!'K+A@`!#eU3!#IhzH;!#Ih/!x0$j!#IcYQ!#I34HgQHh!#f3f!%X3%b!#B}C!#f3'SH!0UF$!#I`/H6!#;I+O!$KC~!$KCOHiO!$Jnj!,[TK!$JF0!#Lc~!#Lc3!#=pE@XQ:?!$G[1!{gd!#M6-H@!#7>+!#LxKQ!#LR1!#Io-H4!#Io1H4Q!#Ib2!#I8$!#Hf$!#H<$!#Gj$!#G@$!#Fn1HU!#Fd%l!#Eo,U!#Fd%mO2SHn!#Fd%!sG1!uM+!#Fa$oQ8bQHlQHn!sO3!#FL$p!#FL%l!#FLLmQHp!#FLcUQH!/Sz&HU!#FL'!#Ea0o!#EaG!#EC~!zQ$H\!#E&Z\!{+$!#E#4!#C;iH_!#C'0_!xk1Q!#BLBQ!#Ar&!s+$!#p_$v!s+$!0O4$!#AJb!#eQ-H!#}p,7!#9_%q!#?-,!#>v:d!#bp+!,ly,!#eI@Y!#AW6Z!#AW=ZO3SHr!#AW+r!#AW5[!#AW$^QFi!#AW0fO2QG0!#AD+!&DG$SHs!uG9f!#A?5t!#A?~!#A?~!#A?X!#mb&SHuQG4!#@m~Hj!z4%@O!#@bmsQHt!#@bf4bQ4M!/Qt,!#@b;s!#cA<Hf!#@_~!#@_[u!#@_le!#@_~!#@_~!#@_0`!#@_~!#fo$H?!$5H$!#@gp!#sM%[O2SHv!#@r2v!#@r`!#_R%!t&$w!#@}%x!#@3,w!#@}%yO2SHz!#8w%!sG1!#@}1{Q8bQHxQHz!sO3!#@}$|!#@}%x!#@}LyQH|!#@}cwQHw!#@}&w!#@}9{!#@}~!#@}L!#^N'4bO3SH}!#A3Z}!#A3~!yR%^!yR&~!#A>0~!#A>~!#A>bqO2QG:!{2&!#>b9q!#A'+U!uY$!#@~@\!#@~6]!#@~=]O3SI0!#@~'I0!#@~5^!#@~$`QFh!#@~%GBQGC!#@v'=M!,'<$I1!#]^8A!'e=&4WO3SI2O!$ioB:c!'Mt<@wQ!/;O5O3SI!$j,N!,5uD!-};[52!$\O$I4!#AWBGDQGKO!'^1R!#8G-SQ4\QB0O2QGEQA!$-]01eQAUQBtO2SI5!'e?%!|<&I5!$Zu-!#<BE!%/d$!$`a0!$I&5Q82QI1QI2!#AJfAMQ4MQAp!#AJBI1!#AJ<GAQ33Q!$bL~!$bL&G!,M`OAtQ4b!#>B^!$b59!$a{+G!$NXPQ!$a[0!#}J733O2QHg!#}0K!1Z]+QHk!#{i'I6!#?7/!$kf'!$gr-^!#MN$I7O3SI8!$W|%!$b{$I9!#?_1I9Q8R!#?_+f!#?_U!tR8e!$iF&I:!tO1;!#@+$I<!#?:+I;!tR$SI=O2SI>!#5o$!sG21[!#@#%I?Q8bQI<QI>!sJ38cO2SI@O2Q8f!sH$<!1cq%I<O2!1cq%!s=$!1cqB!#@D-I=QI@!#@DbI;QI;!#@D%I;O!#}A%!s=%O3e!1a2$Q8q!#@S,I?!#@S05!,ZO'IAQ97Q8!-bY&AE!#ry1IB!1Mw0[!1Mw3IC!1Mw/!sh0!sF$D!u[,!'`H4!&I>'!/8`&gO2SIE!%/,5!sY&o!sP/!#9k-!#3I'!%/--;6!0QYZ!#{Fb!,3s'@CQAK!to$AMO3SIF!#C@YIF!1K:$!#{NJ!u7:@E!#oLACQ!+}|-!t6-G}!#PKZ!~</B?!+2+$!}w%G!#DQ/IG!}Q+Q!+{4$1T!$5D$!&Iv$ARO!%#ZBmf0!#3A/k!#3A'HQHbp,1Sf5f_!$a]&i2y!#yd$!#Q\$yi2z!s6%!$iR$!1Dh$!#EP-!#ED_GPQ1SQ!#Bx:O!#E4'=Q!,6;%!#E4==R!#E46_!#E4=_O3SII!#E4+I!#E45`!#E4$bQF!/[W%Q!$j;'GYQ1SQ8{!$E7B[!$E2&IJO!$E29GZQG!/2w%!sv5!v'%V!#E}0K!#E}4!#E9O!+CRD!#E9D!#DrE\QG_!#DrdC5!#Dr7Be!#Do%L!#Dj+L!$d{-!#DjM!$jQ-!#Dj98{QIK!#_6gL!#xrH8{!#Dj=VQ33QG^QG`Q!#@C-GX!#?h1GX!#?hc!$rX79p!#3K$M!$r5&IN!#?a%O!#>t,N!#?a%PO2SI!,GA%!sG2!#?a+RQ8bQIOQIQ!sJ3!#?a$S!#?a%OQIO!#?a&O!#?a+OQIO!#?aOPQIS!#?acNQIN!#?a&N!#?a+NQIN!#?a:RQ8wQ!1?M&!{4%:=!1H?7iffO2SIT!$vT1!{@1!#@W/IAQIBQICQID!0D|/!0@+;!0=K&;!1Aw3IU!0=B-IU!0=B:tfqO2SIV!sf4W!$~J$IX!t~2!w0/!#@d$!#@m5!-CN'c!#@mT:i!#@h~!#@h-!+@E'!&u+$2:O2SIY!#@m%SIZ!#@hZZ!#@hg!#44EIY!tkHIYQ!+Uf-!t`F!st?!2Ep$!-q9'!#B-1!#_\jC;!%8F$I[!#B10[!#B1+1S!/%M$f4!&,x'TQ26!-2\$SQ!$=~&:x!#9DI!$=t'!#6+2IX!#6+$\QIW!$>+%E!$`m%=ffp+05e!&eJ&i2{!#BP$!&wM${i2|!s6%!%J{$|i2}7!s6$!1fs%}i2~!s7&!'z-$~i30!s7&2pB2130i31!s7&3!s7$1i32!s7&4!s7$2i33!s7&5!s7$3i34!s7&!wH$34i35!s7&!tv$35i36!s7&!tw$36i37!s7&!tx$3!uF%!$?P]aQ!$|9&Ge!#AQ>dO1Q!#B:/!#DI3z!#DI6a!#DI=aO3SI]!#DI+]!#DI5b!#DI$fQ!&@n$!#@$'7!#]a'p,1SQFc!$eI/1TQ71!s;$SI^!uF5!+%u&!#Cl$_O!$|<~!$|<H!$Hb'!+@c%1O2SI`O3SI!%[n'Ib!#OlG!si'!us%c!#\P2!$|kUf1!t^&dO2SIe!w<%f1!w:/!}`/Q!$|\4I^QI_!#C[fI`Q4MQIc!#C[BI^!#C[<!3NL%O!$|WiIb!#6IG!$|W,Ie!#5/3!$|W~!$|WCIa!$|W$IfQ!$|WdId!$|WN!$y~/2!$y~22!$y~$Ig!#G~-!$y~+2!$x3$IhQ!$y:$IgO2SIi!#F~%!s<'!so%!$yt'IjQ8bQIhQIi!sJ3GyO2SIk!#xb$Ih!$ydHG{QIgQIk!$yYc2Q7!0h_&72!$yY'!$xx/Ij!s}&!$xx~!$xx+Ia!#B7SIfO!#Z^7!#?RFQ!#?@0f0!#3|%l!#??0l!$x9+!$x#6Q!$wkUz!t8&m!#9I&QFz!#9H2!#9=61QQIm!#W%'Fc!+;N%!#;j=Fd!#;j6e!#;j=eO3SIn!#;j+n!#;j5fe!&QsAg04\J!t-/!&F6$!t1$O2SIoQFEQ2bQIoQFG!s/'I!s/'K!s/'M!s/'O!s/'Q!s/'T!s/'W!s/'Z!s/']!s/'_!s/'a!s/'eQ2iQIo!&2[@SIpO4SIqeQIqg04]Yp,2fxQ29g04^kSIrQ!0UoU!s%~!s%~!s%l>9O1SIsO1!s$~!s$~!s$5SItQ2bQ!/\}%!s/~!s/T4WQ2iQ2`!&;$FSIuQ2bQ1?QDAO1Q?6QDAQ<b!$%8$!s<2e!s<8h!s<8j!s<7=D!s<8W!s<8l!s<8w!s<8~!s<8<!s<7>7!s<8:!#W&$!s<&!vX=SIvQDCQEyQIpp+05b!sr$!&A{E_!s-&!&Gj1!&A{B!&H1&I8!s/&G!'yA&!&A0'!&Bm&!&A0$_!&A0=ZQ!&A0KSIwQ<5!&A1+!7z['!s0$!&A1$_!&A1'_!&A1%Q2!5[,%5`Q2Rg04`?Q<sQ7XO1SIxQ2b!y2$;!$|<%!s4'!$yS'!s9&D:!sB,!08d&!s4&[!s40\!s40]!s40^!s4,g!s~';!s8'dQ<bQ>@O2SIy!s:&=w!s/'<!s/&>>!sU,>=Q2g!y~%<uO2SIz!sK'7!s/'!u'-<C!uB,!st'D=!sF'a!t7'F!sA'!t7'=H!ss'@!sA'?!sA'r!s/'s!t6-N!ui/<O!s40P!s40QO1Q2i!{C%3!s$aSI{Q2bg04aNSI|g04bZSI}!0Qe+>!'wz%I|QI}!0Sl+Iz!s=0!0[t%!v{-W!v{&!sM/!&@c$!$'m&==!sB0!0hz&Iy!sY3!$+=%!s^+aQ=;Q1aQ=\O2Q5`!t22!0ij'!y,$=3!tQ5X!sq+!0R|%\!si@!u<'iQI|!w67SI~QI!&\\&!&`='!&`+'!&_s'!&_b'!&_Q'!&_@'!&_/'!&^v'!&^e'!&^T'!&^C'!&^2'!&]y'!&]h'!&]W'!&]F'Ew!s/&!&L,-1LQ12QD!20W$J0!&L:<!sB733!s=85Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=8;>!s=8<<!s=9=!s=9!sk:?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=%!&e_F!s$cQ2bQFDQ<{!s/&>2!s8'|!s/&=A!s/'R!s/'h!s/'z!s/&FS!s/'V!s/'Y!s/'\!se4!s\+dQ2iQFD!#4<2SJ1!ts5!#Nf$FDO2SJ2Q!&O>$!t~%<{!va%!s=3|!s=8=R!s=5!0e_$!s=8|!s=8!sk8h!sk9h!sk9h!sk9R!sk9R!sk9A!sT9A!sT8<{!s=&iQJ2!#<`@QJ1!w:&!s%%DAQ1rO2SJ3Q5cO2SJ4QDAO2SJ5Q5nQ!s4$!s/$3Q5cQ5n!sV%!0g0$O4!#h2$>!+6o%!sYE1!sY+7!sYK3!sY'!+64&!sYA=yQ1XO4!$-a$=~!t4HaQ2g!t4+w!t4HbQ=fO4!#Dx'4Q=l!s^HPQ=M!tl+W!sYH>Q8L!t91D!vZJ6|!uL'<j!sYK~!sY+h!vZJ!w5$5_O!0}Z$!w5I\!t4+b!zt&5!zt>9SJ6QC_Q4VQ5kg04cfSJ7Q4?!+Qj$2SJ8!t5$!s9+Q!sU$O4SJ9!$&#$J8g04e5Q29QIrQItQ4WQIuQIvg04f<Q2P!#My%!1IR$IwO2QIpO5Q!+Ru&8QJ9O3dQ4Xg04gNSJ:Q16!,`%$6f1O!38]$IQ16f2O1f1f0!+lW'5!'q,$2!s/%!,8U$J;!$$N&!sI'!'[<$!s/$0O2!sc&6f3O1!sA$!1[O&J<QJ;!sB&4O1!'r/$!sB%g04gl!5uh%3!1[J8i382b2pB0138i392b1!s2$!#by$DSJ=Q!uM4J<pB1138!s+$!#b\$DSJ>f0Q1<Q2QQ1QQ2PO1SJ?!#fU%2P!$-8'5r!sK%!uO$Q1<QJ?O2O3d!$LQ%>f4f3!u#&LQ!1Qe'1Sg04hPSJ@!&mQ%c!&mQP!+L7%!#R\2!#RTB!#R{&GH!s/'!s8'!#RT'!#Rw&!#RT$`O!#RT<[Q!&l^Z!s|$H!s0'!#RS$!s:$2!s0&!&s8&JAg04i[QJ6O1SJB!z/%SQ2_!#f@%!:?s$4jeg04l3QDCg04mAO2QJBO2O!1at$SJC!wq$=Q1J!z@%SJD!+Tr%e!zi%!#hJ,1!wa%nJSJE!#e=%aQJAQJ6O4!1Z[4c!#TD%a!3fq00!+J9%!u5$oT!u5&FO2O1g050\SJGQJA!s_$g051i!sG&HO!3ga$O!,4j'!1WC%!yM-Q!yH+d!yHQa!s-&!yP2!yHC!yo'!$FP';[!&siC9d!&scJ!z<'!z'%a!z'>\!z'\!76u'!s0$!z'%a!z'+a!z'-IQ!yy0!yN+!yE+f!yE8Q!y@+bQJI!y@:d!y@&b!y@:IQ!y6%QJGQJI!ss&!y#9Q!1b7H!8SH%5!8SH$SJJ!1^M-Y!1^M%SJK!+R3%!1ayP!8SG'5c!1ay?a!$Lk$!+S@/!1ay-!8P5$!sC/^Q1Qf!78'$!1ay7h!}x%LO!1a|9!vD&!|M-f0!|I3f!|IQc!s-&!#br%!|Y'!|IC`!|51BQ;]!|IEf!|IK!}v'!vf+!sG'!|I4^!|I\c!|I+c!|I+c!|I+c!|I-M!|I=!wq3!|@0dQJM!|@/!zd-!|%+M!|%/M!s\&!|%3!xN0g!xNQd!s-&!xV2!xNCa!x:1BQ27fc!$UC%!sA1!xU-!3$X%!x@7!yF+!x@$d!x@>_!x@\d!x@+d!x@+d!x@+d!x@-NQJBf1!x@5!}?+i!#5cAeQJN!#5c9g!#4I%e!3{p2!x`&N!x`/N!ss&!x`1!#5[I!8Y>%5!8Y>$SJOQ!#5GY!8Y%'5!8Y%?!$gO&!#5G;!8Xy8ff!#5G<l!#5G$P!#5GO!{q+i!{qQf!s-&!'Pb%!|%'!{qC!|H&QI!1$X&IM!t6'!{D'!|c'!u}%f!{D>a!{D\!7<5'!s0$!{D%f!{D+f!{D+QJBf3!{A51Jf6f1O2Q!w33!{>0h!vx&j!vxQg!s-&!w$2!vxC!wG'!#3k-f!#3k?:>!#3c6!wh'!zD+!sG'!wE4b!wE\g!wE+g!wE+g!wE+g!#3c,Q!#8B/O!~`+4!~`'Q!~`/!}x&!~`3!x+57!$2~$!|E$m!#4MAi!x5&k!x5Q!x=:!x5Ce!wr1!x5$g!#8zB!$UH'hfe!'<_L!yH+!xX$h!xX>c!xX\h!xX+h!xX+h!xX+h!xX-R!#8Q9k!#7?%i!#8Q05!xo'R!xo/R!sP%!xo0!#8OI!8bs%5!8bs$SJS!#8OZ!8b^'5!8b^?fi!#8OA!8bV8fj!#8O;6!8bNT!{}29!{}-o!{}Bl!{}&n!{}Qk!s-&j!s-&!'bi&!{}Bh!{b1!{}$j!{}LkfhO2SJT!|$K!}j&!wO,!sG'!|$4f!|$\k!|$+k!|$+k!|$+k!|$-U!#5Z/S!{i+8!{i'U!{i/U!wc%!{i1!x#/m!x#&o!x#Ql!s-&!x/2!x#C!xN'I!#\7&!wm>lfiO2SJV!wmK!y'+!wm$l!wm>g!wm\l!wm+l!wm+l!wm+l!wm-W!#4o9o!#3_%m!#4o09!x+'W!x+/W!sP%!x+-!#4mH6!8ih%6!#T\&X!#4mY61!#4m'!8iS?fm!#4mA!8iK8fn!#4m<!8iCT!{:+o!{:%61!{:Qn!s-&!y='!{J&!{:Ck!{11BQ27!v,'!#4;B;b!{CK!|n'!vl%n!{C>i!{C\!7GR'!s0$!{C%n!{C+n!#G,,!#4/,X!{%+<!{%&!wB%2!wBQo!s-&!wJ2!wBCl!w#1!wB$n!wBJa!wBK!xO+!{0'!sG'!wB4j!wB\o!wB+o!wB+o!wB+o!#3_,Y!#3#-Y!~C%!#3#-!$vo$!~p43!~p&1!~p&Z!w~+=Q1Q!$=i$J[g0532SJ\Q!s%:!sh%?5g054:SJ]Q5[Q1efn!%LO/3!~r%Q!&58$nO2SJ^!--g&J]!$3a'!24J%e!sZ&?5Q!sv/[!sq0J!&'v,!sl1;g!sd7U!sd4[!s_31efoQ7Z!u$4!%<r3o!%0W&J_!%<r-!st%!/>u$7yQ2g!x;+60!x;'!s0$!x;$!s:%2!s0'!s]%J_!/?T&2!v_<!&qD?;e!&q>;J!-NN&!w@-!t{Z5ZQJ`!ts6CP!w:&!292'lfo!#7F%!zM'SJaO!$~8&Ja!#3;&!z;2!#3;'3!#3;Pp!s-&!#3C1!#3;B!#3b&J!#d:&J!,B~3!#3^'g!v,+b!~Q9k!~Q[!w?E!~Q+bQIx!~Q+b!}:%I~!#CX+3g0557!~U8!7W`%6!7W`$SJc!w@+>!w@04!w@Qq!s-&!wH2!w@C!wg'!|m/p!|m+!#WZ1!{T5h!{T=!#S/&!x0+!xS'!x0%1!x0>l!x0\1!x0+1!x0+1!x0+1!x0-f!x0/f!wW%!x0-p-0f0i3:1PpB013:f1!|8'!wv/J[Q!#7@@2!#5]/o!#7;=oO2SJg!#7;<h!#7;5o!#7;3g!#7;:7|Q;!3kn$!sl7U!sl4!#7C6p!#7C;Jd!#7-I!wfD!#7-&d!#7-IJe!#6SI!tHE5ZQJe!#6SGmfp!#6S3hf0O6QJh!5JJ&!xF'pO2SJi!tl$!}E$!~m3!9-n%6!9-n$SJj!yu+@!yuE4!x70q!u/1SJk!%AF&!ye427fs!ti%!7#G$Jm!y'2q!yq&SJn!zg2qO2SJ!{0/1SJp!z%264QJl!3S&-SJq!t/5!z4$SJr!z7,!{7&1SJs!z:2!4c=%2SJt!#>Z@r!#4k'u!zR1SJv!y3<3!y3+3!y3+3!y3+3!zU,u!zU8SJw!#>`LJl!#62<x!%=i&Jy!'$<$Jz!{9>!u+E5ZQJx!t|5{!{<8of!8J<%SJ|!#5^+B0!5Q{$JiQ?UQJ!7zq$!{+4!4oX%6!4oX1?!{%E!y+1p!~L5Ji!#5f7jO!#4x4p!#5f3i!#E{;k!sd7U!sd4!#5^6q!#E{Gq!zG+}!#5sI2!x>+2!x>+2!x>+2!zD,}!#E{[!%?@%!tf%~!#69I!tfE5ZQJ~!#69GnfqO!#690!#6/%Jz!#5u77!yo&5!yo1A!yoE5!xK0r!vH86vfrO2SK!#5z7IV!yy6r!yy3K0!#<a=64QIV!#5^-!st5U!st4!z17s!z1Hs!z1'K1!z1J4!xI+4!xI+4!xI+4!z1+K1!z1=!#9X&!t/Z5ZQI\!yRHpfs!yR2!#4L+yQ?UQJy!#4L,!#<8KkQ1QQJoO1Q!#;L'nO3QJpQ!#:S'rO3QJsQJtO3QJvQ!#8=&JyO1Q!#6L'!#63+QJ=Q!$Dc&7YQJ!7A1&7XO!$D[07Y!$D[+[O!$D[-!#lb&K!sM$XQ1OQ1P!s2%O2dO3QJ[!3\2%=QJ[Q1=!|I5!6B9%6!6B9$SK2!v-+Cf0!|KB7!ze0t!|K;tO2SK3!#?G9vfsO2SK4!{^6t!|T43!|TAK4!|T>t!|T43!|T9u!|T+SK5!|W?u!|W+6!#?'1K7!{Q<!7q+'!s0$!{Q%6!{Q+6!|Z,6!/tG$K8O6SK9!#7k9!#?'@K4!#?';K!%nV&O1SK;!t|^5ZQK:!#>{3K<!}R8rfu!}R%SK=!}U1A!$?L%!#>u6!7{5%6!7{51B!|D$!z_@6!xp0s!z_;!z@$>!z_:u!#8K$?!yi6s!z_4>!z_B?!z_>s!z_4>!z_9t!#85Gt!z\+@!#85I!7zF'!s0$!x[%5!x[+5!zY,@!#?@@!zSB?!zS=A!zS+!ts^5ZQKA!#8yGqft!zM%!#?M2K9!#?M7!9PK%6!9PK$SKB!zJ+D!zJE8!x[0u!zJ;uO2SKC!zJ:w!#6J$DO2SKE!yW4u!zM4C!zMBD!zM>u!zM4C!zM9v!#6-,F!zP?v!zP+G!#6-2H!x^2f0!#3W2I!yuKD!yu=J!#5J,K!yx<7!yx+7!yx+7!yx+7!yx&JO6SKL!y{Fsfv!y{%SKM!#?y3g055VSKN!#6Y,K8O2SKOg056n!#7+KK8O5!#69'!#=Z-!zV0K5Q!#:84KO!u;4K;Q!#7g&!#7N,!|&'L!|&8;!|&&9!#7K0E!|#E9!z50v!|#;vO2SKP!|#:x!|F%Q!{-6v!{|4P!{|BQ!{|>v!{|4P!{|9w!#7KGw!{y+R!#7K@!y9+8!t,$QKR!#7&$2!#7&XQ!%g32KS!#vE+!#7&'!}'$!{85tfw!tH%!#H04KN!|5-KJO2SKTg058B!|jLKJ!{0/!#6`:KFQ!#3:3!vB,7!vB&G!vB;!~\5KT!~%7!}h/+067!$&dR:!{F$!w}%<g059VSKU!3Nh]!|w$!t#,!y~%!u++SKVQ7Cf0Q7BOC!tyS;!}D&:!{U,KVO2O3g05;1SKW!t@%!s:$<g05<TSKX!uAb<!tB&;!|q0x!uH/Y!|+%ZQ!tO%:QKYO2SK[!~s&xO2SK\!|m$!#nq&!s:%]!zm,zfwO2SK^O2SK_!30b%K!7GB$K`f!+=T3!%S$2!&TR-!%Q}>?a!5{d/@H!//IO!s+$!&,W-I!s+$eQ?Af2O2SKaQ1ef0Q?bO!//?1!s+$mf0fz!#qm-!#r-%O!'qR5!u^'!%r/&?q!%qq1SKb!%UvN!%[mD!1>i%Q!,T`-4O!/V?+Kc!%nmBAi!%dXB!2CIH!0gk'55O3SK!0|/+!%o=J!we'TQ!2X['!0RO$KeQ!2XN,QH!+a;%H>Q5<O!%n\4!x,+!x#1p+063p+064!/v:0fqOG!~0S<QJ\QKZQ1QQK\!#:>0K_!~8&=iSKfQK[g05?OSKgQ1rg05@gSKhQK[O1QK]Q7rQK`O1O4O2O<Q!#4nc=!#>8+<!~V0y!~V/i!#>;0y!#<P2;!&$m$KjQKf!~z&;QKiO2SKkQ!u>$QKhQKk!#8X$!~{,yO2Q7rQ;o!uG%SKl!tI&[O2SKm!#6>\!uM$Kj!#6<,m!#9a$WQKl!s3%<Q!#60c>!#Ap/=!v^0z!v^/n!v^1zO2SKo!#As6;!#^l$3!sq3!v-$!w'&q!u<$!w-'<QKnO2SKr!w--r!w-3!t?$sQ7r!#6o%;s!#6o$t!w>%QKpO2SKuQ1eQK!#s,,SKv!s9$!#TY,SK!3EU&;s!3B~,KxQ7zQKt!3B&$Ky!#7ol@X!64U0!&df$H!&\4$!#7zgK!1W7,!#7}$1eQ?b!#?f0!#827|!#82P!#7oO!#7+f!%t^K?@!'@5$Kz!%gJGKzQ5gQ!#7V\!#7D11eQH!#ZI,SK!+|<%K{!#7TD|!#7T05p+066!#7T1r!#7TT!~8$KqQ1QQKv!#7T1x!#3P$fQKu!}&-uO1QKwQ7rQKy!#7El?!#N]2>!~x0{!vT/|!#3k0{O2SK}!#7N1r!#3c3{!#3c%~!sd-K}!#NR@;q!#NR0SL0!#4?$!#4E+=QK|O2SL1!vA,L1!#4E2{O2SL2!#4E,qO1O1SL3!#4E&~O2SL4!si-4!si%L!#J<,!se$zQL3!%Q9$!#9?$L5!uR&UO2SL6!#9?\!wG$L0!vQ,L6!#9?&L5!s3%!#9?e@Q!#T74?!wm0!'d4-L7!xX1!w/$8!#9E7u!#9E5!'BN%L9!sl-L8!x`Bu!#T4=!+_f$SL:!xz%;!xw+!x},>QL7O2SL<!x:-<!x}3!u>$=!x}-!6KO$L>!x}&L9O2SL?!si-?!x}&=!x}5>!x}-QL:O2SL@!u`'!uu$A!s`'!s4$BQ1ef}Q7ZO2SLC!3]0%!+bc$O1SLD!#:om`!#:o8!4ww$!#:oj[!#:j1[!#:e=~!#:e~!#:e~!#:e54bO3SLE!#:eGLE!#:ev!ye$F!#:`$LF!#:`D~!#:`07p+068!#:`1v!#:`T@QJ\QL;Q1QQLA!~11LC!#:`&L@!|[-@O1QLBQ7rQLD!#:`&g05BLSLG!#56aA!#561!#59%@!#3M/!'s\-LH!#590}O2SLI!#bM8p+01@!#3C$J!#4L5!'$4%LK!#5E-I!#5E@LJ!#5E=!~t%SLL!sw2!#bV6~!#kT+LM!#5k-!#5q+?QLHO2SLN!wQ-N!#5q2!uv$O!#5q+L!5&i$LP!#57&KO2SLQ!si-Q!#5q%O!#5q4P!#5q/LO2SLR!s`-R!s`,[!s[&rQ27f~!un&!9ro$4O2SL!&jQ9LSO3SLU!#dr-SLVg05CaSLW!t'$U!#|>$L!|E$!#ag1?O1QL!+{e%!y$,Y!t:$!t1$!sM03SLZ!sN/[!#7Q'B>QBA!&_v0p+01A!u>&\O3SL]p!/b`3!#6G%LV!uS%p,1Sg05EASL^QLW!#JD$ZQ2C!tr&O3!0G`&B:QB<f0QL]ftO!0HE9L!,Pj%LXg05FYSL_!sz&O2e!,&[&4!vq$4QLZ!-\O$L!4d/,!s8&aQ!#8?'!sU%!v7/@!yT&!um1@!um&bO3SLc!wE&dO!$'K,SLe!t,$!/Az+SLf!tc,L!,QJ$SLgQLf!$/D%LgO2QLag05H2SLhQ!wQ/O6!tj&!xM%L`!x>/!sq$g05IGSLiQ!uX/!5qz-L[!#s;$64QLY!s1$O3eOH!#5bRAQJ\QLMQ1QQLV!#l<'LYO!#Ym$J^SLjQLTQLWQ!#Yk&L@SLk!s:%O2QLXQ7vQL[!{^$3O<Q!#5hcB!#5h4!#5k%A!#3s/!'-3,SLl!#5k0!wS$m!#5k<A!#3=$n!#4r5~!#5k%o!#4r-m!#5kAn!#5k=!~{'p!sw2!#5k5!zK%!#qF:Lc!#q1I@O1QLdO!#me3SLqQLj!#6j8@QLlO2SL!#X{,Lr!#6j2!vu$!#X{,L!3rG$L!#X{&LoO2SL!#Ob,Lu!#60%s!#6j4t!#6j/pO2SLv!s`-v!s`,!#6j+Lb!#6`+w!zS+QLkQ!s5$O2QLd!zN$e!zN%SLxQ!#skCL!5@e,SLy!#|{1Lz!$KL&L{g05M^SL|QLz!w=0!#rt$!w=$z!#7C2}!#3w+!sM0!#3d/~!#7@'C:QC<!&Tf4!t{+!z~%C!y@$O2SM0!$#+;M1!#7g<{Q!#7g'QL^QL|!#7b-z!#7b0C7QC8f0QM1!#7b=z!#7b%zQL_!su&!#7]5!u}3!u[8LyQ1~!vb&yO1SM2!t^%O3SM!<~7$SM4!#8E2M5Q!#8E7!t:%A!t:;!vo+B!{B$M6!xx-M7!tV%!tN,!tC2!#8[,M8!ua0M!sQ3SM9QM8!#8h%M9O2QM5QLh!sO0!#8c1M4!#8c3QLiQ!uq/!#8^/~!#8^+}!#8^\BQJ\QLqQ1QQL{!#8^+}O2O3QLjQLxQL|!}+-xQL|O2QLz!}+$~!#8T&g05O>!#8VaC!#8V7!#8Y%B!#6a-!#=Z%!|]+M:!#8\/!|:+;!#8_6M6!#7Z4!sw&[O2SM<!sr-M;!#8V@M6!#8V<!#?O,M=!sz2!#8Y9A!#8Y<]!#8YIA!#6D%]!#@d$M>O!$&gUM7!#3a2?!$:^;!#5d'AO1QM?!t=5SM@!y_$!#9~9AQM:O2SMA!#8Y+MA!#9~1!x?+B!#:%+M6O1O1SMC!#9G%M<O2SMD!sl-D!sl%MB!#:%3MC!#:%-M=O2SME!s`-E!s`,!#:%,\!#:%'MF!#:%/!s5$O2QM>Q7vQ!#EX1!v5$>!#3R-!#:H%MG!|h0!s5$O2QM?!sk0!vz0!sk6H!$#5+}!yY$O2O2SMIQ72!#ZF-!&X~>!&RNA7;Q!&_W'!&^eD!#4N$IlQIl!#YY&!/sz6!#b\T!~|$M@!$1l+MIO!#F2$PZSMJQMH!s8%<g05R>SM!%3\G!;je%6!;je%!%3YY!;jM'6!;jM?p+01C!#_,&M!:mn&!%3_2!sj$1SMMO!%3b2p!;hz'!%3e7!;jIOfOQM!v7?!:WW%6!:WW1P!%d_+!vHX!:WP'6!:WP'!=2V6P!/A$-1JfP!/FI$MN!vg,B!#6X%OO1SM!7d&1fPQ2YO2SMQ!vt,C!vt%R!sP5]O2SMS!v~&C!v~5o!v~&!:X&G!#:a:!#:d%C!#8o2A!#:d-T!#:d3AO2SMU!#:d70O!#9h7A!#:d%V!#9h-U!#:dA0!#:d@!#U|%MW!sz2!#:d9B!$>_F!x2/XO3SMY!#;#IB!#7B%Y!#;#%!t9$!#;#=M1!#:YDBO1QM1!so6!$>a4~!u/$O2O2SM[!#:}$\Q82!|P5!7^r%6!7^r1OQ7YQM\!|Q]D!sd$T!u,&O<SM]!|U;OO4SM^!{V0O!|X&_Q1QQMWO1SM`O3SMa!sL3!|N$b!|N,B!|N%cO3SMd!sS3!|Q$e!|Q&!5Rc$Mf!|T01JfQ!%N;+6!7_O5SMgO2SMhO2SMiO2SMjO2SMkO2f:Q82QM]QMkg05RX!vLUMJ!#?g>BQMTO2SMl!#>?,l!#?g5!}B$m!#?g,!+JM$Mn!#?,&!vw$o!sl-o!zi&m!#?g4n!#?g/WO2SMp!s`-p!s`,!#?g+MX!#?g+q!#?g0q!#?g%Z!#?g5!{C$Z!#>z6r!#?g0r!#?g%1!#?g5!|0&!sk4QM[O2SMs!zP,f0!,&}&!#pW'!#>U%D!wOBC!#8%+!};,SMt!v6-t!w^6BO2SMu!w^,!#3b$D!wy+v!wm%w!w3&!t2+[!t,%x!t,-x!w=&u!ww5w!ww0OO2SMy!s`-y!s`,!#gO-p!#>1'SMz!x+,{!x+1{!x+%!#c--MzO3!#57%|!xB6CO1QM|!xB7}!xB1}!xB%!#Rj:Mv!#VL<~!xu6!tF$~!xu6!#n?/!ul$!#;\$QMJg05SlSN0g05USSN1!xk=!+S#$!t3$!xp-!w++!sB+ef0!sQ,O2SN2Q7rg05W:SN3!s='!w1%N4!s~2[!sy0QN!$%|%N!$%|4!sq+!$&'-N5!sv2U!sv25!sv,!xw/!+SB$!sY+SN6O1SN7!yf&!se%!xI,!xx/N7!xx'N8!xx:N8!wX4!sz'!w}+g05XOSN9Q24!v@+SN:!xR:N:!sx6!6r;&!tq%R!wF-;!#7s$0125g05YlSN<Q1D!ts$!~S$N0Q!xf;B!vn,B!xf1SN=!xi0B!~Z2!s\,O2SN>!~_/!+X$$!sX%^!sK-?!ul%@O1SNAO4SNBO2SNC!tQ2[O2SNDO2SN!#Oz&N!tt$N!$6W-NF!y='@!y6&SNGO4SNH!~$&!sv,!x^$I!wY+NH!ss'!t7$J!y:3!sZ,KO1SNLO1SNM!z;%N!y@0B!y@3K!y@+O!#8V9NO!xF1SNPO4SNQO2SNR!yI0!t'$!#3<9N!$i_2SN!$Y[$SNTO2O3SNU!#999NU!tN3VO4SNWO2!y:&!uYCL!uY+X!uY;X!zy3SNYO2SNZ!uV4!2pa'N!,C;$SN[!uj,NSO3!ux4zQNS!4;g$N\O2O3!2jl/1SN]!un;]!tc5^O2!#E,,!xk,O2SN_O2SN`!}$,B!}$+!sG&aQ!|q%3AQ1D!vZ$RQNZQNWQN^!sA1!vr$NNQNQQN!6Ko$DQNNO!,z=&N!-vR$IQ3A!#45@6!w@+b!#45:b!u[3!sx?f0!sw+c!sw;c!#9`4!#3l$Q4VQ3AQNQO2QNLf{O6O:Q!3SA-!uG/!#5,+!{7;!#38'C!#38'!5qh$!{M3d!#;f+Ne!#6::e!xZ5f!tY4!3VU'!z-+d!z-9d!z-$!z'7g!tO;g!vU:A!xb'T!xb,!ti6!tS+BZO3SNh!t5;h!wdC!~5$\g05ZJ!|F%Q!'W&l!zu$!v8$!':UA9W!':U0O3O6QN[!2zu+N[!2zu'26QNd!$3h&!s7'SO2!sP&;BQNd!,OE$!2zs0!#3F%Q!'A$]!1o5,8:!'?6F8;!to%f!1n[:!{;+D!{;+D!{;6p+06!6s%24!|^'1rQN!6TP$I!zm%N;!xS/1rQNaO2QN`Q!03\$N_Q!02$&QC[QC\f0Q1T!#VB%]O2!#4s%D!#Mh%p!$[[&=!,cR2!tO$!#JS'!#>~7!#>],QN=O1QN>QNAO4O2Q!#=T$i!sF-iO1QNFQNG!sF%IO2SNj!sF-jO1QNJQ!#<W&!$Y`&1wQNkO1QNOQNP!sA%!#P5&22QNlO1QNUQNV!s|%`O2!t|6N!#h$,NC!tV/SNmQ!#>W,KhQNm!tV/QNYO2QN^O2!w,$SNnO3e!#Ma2Nk!#Jk/!s5$O2!u$+3SNo!#J1/!s5$O2!u-+3!u-%!t&0s!w;Gp!#:z&>Q7r!#GT%B!#HG+p!wL$!uQ-p!uq%!#H'-B!#H'1q!v,3q!v,5!#4\-!tM$!#FQ&!#WH$Nr!#<q:r!#FQ5NaO!#{?$f!sM&p+05`!#ve%!v#$!#Y`+3eO?Q82QM^QMjg05[3!#Yh3p+06EfOQ2!=l?B!=l+'2!=ki&!=kV'2hQ!=jr2SNsp+06@fGQ4XO9!tS$aQMig05\LSNtQ1=Q!#Zp$!%^<'E!%^<O!#Q]$!s1+B!s1,A!s^&!%^E@p+01@!sA&M!-E~&M!%]7'!%]X&~!sd'!#\@&!sG'!%]X3}!%]X[B!$w-'BO1!#DE,!xw+!%]X&Nug05\jSNvQI{Q2!$vM$1QM`fKQ2VO!+~6$=QM`O2O6QMa!%>k%MPQ1=!#]k$f0QML!#<I'!sU&!&]f&!sP$MPO3eQMNf0O6i3;1ApB213;!x/$dQMhQ!x&&!0$$&NuQ!t]&Y!t]'cfKQ2Y!t],c!t]%d!t]'R!t]0M!t]3R!t],RQMR!t]$Qf0!'m:$!tX&fQMg!tX'e!tX4]!tX&!#`k'fKQ2]!t_+!#a&+!tf$!$;&$=!#jl+!tm/!#o%,!tt0!#kA+!t{'!se-!#k]+eQMS!u1-2_Q2mfIf1g05^4f1QNsQ2kQ4Xf0O5O2i3<2HrpB013!5W:$1!'CH2i3=4HDI1!sv$=i3>4HDI0!s4$>!s:%!s2Mi3?3H!6?v$3?!s+32>!s8/i3@4__rc!s4$@i3A5__rcE!s5$A!t~$?i3B4Hinv!s4$B!5Y6<!uN$>i3C3Hf!ua%C!sSED2HR!sR$D!sRC!s+$3!sL'0!sL-124000i3E1e!u-$Ei3F4Hsok!s4$Fi3G3Hfb!s3$Gi3H3Hv!s3%Hi3I5Hpin!vH%Ii3J4Hsc!wI%Ji3K4Hsc!wI%K!tL$pf0O1n200212A!tM%2!tV$!s'$i3L2b!sU%!4|~$A!&+|>!5C+7Q4WQ!5BqD!5@W6ei3M2Hz!vi$M!&i{$_fOfSO2Q!5;VAK!#y_$!s{7!#B4%!,2x$U!{x+rfP!s:-3SNweQN!+Ku&!,2u$V!sS-T!s:-3SNxeQNx!sS'cp!5Co%!sS'S!s:-3SNyeQNy!sS'^p+05X!sS-U!s:-3SNzeQNz!sS'Yp!5=I1Y!s:-3SN{eQN!6A:'Rp+!1Pp$!sS-!s:+3SN|eQN|!5;E5!5@y$2SN}O!5;E,N}!sp$!5;E-FAO1SN~Q7!52A+N~O!5;;3I7O!5;1F!,rB&!sa%GR!'uK4:9!#H#1!sw2!5;FRg!$_#$O0!u8/O0O!5;F3i!-/k+!u:3!5;F&ITO1O1S!u`&!sr'1O!5;=6J!sR$!su;|Q!58f$jfgO2!$tc,!s-&!t%'2!t%3!s^$J!%Zj$SO!6C_%!t29JT!s~%!sc%JT!5:z1;_!sE$!v|3OQO!6D]/O!6D]%;d!sN1!5:J]K?!v8$5!uf$4!t;04O!5:A9KD!sZ+!ue7!5:5'K!6lV/K!6lV2!$hQ%l!sl:OQ!%:D%!sf'S!'{97K^!#l\8!ss/!+-@+!#Qz3!-D</!s6';v!+<D-O!59I`!/p0%hO2SO5Q5!2BM,!'w\_!/wO$O5!sr3!59;\8hQ;D!58wDQ;yfufy!3%N$j!58r~!58r~!58rL!#<lT2l!#<lZ!#<f+!#>];p!#>W,!s+$>!&RJI!8Jr%5!8Jr4!u-';J!5W%+Nf!<9@%!5Uur!8KC'5!8KC?fP!$8c%O!&EA9!8K;8fQ!$8Z;5!8K3Qei3N3A!'|p%!zh$3Ni3O3GP!'}^$Oi3P3GS!s3%Pi3Q3R!s@&Qi3R3R!s@&!{2$3!{J$3!{J$3!{J$3Ri3S4GOT!s:%Si3T4GOT!{Z$3Ti3U2!+mp$3!{`%>i3V2G!#E%$!{l%>!sD,3Vi3W4Hdc!}6$3Wi3X5Hcod!#FE$Xi3Y3HD!~_$3Yi3Z2HD!s2$Zi3[3Eb!s{%[i3\3E!#EN%\i3]3Eb!tO%]i3^4Elen!s4$^i3_3Hl!#I_$_i3`3!6b_%3`i3a2!6c4$3ai3b2!#JX%bi3c2!6c<$3ci3d2!6d1$3di3e3!6d,%3eg05_E!7ps%oO1O1g05`]!s4'!;f3I5!&5^%5!:f@85!:f@`5!:f@'51!7hVE1O!7hVB1!{%8!#Da%!sC'!{186!{1Tf3_H0pB013fi3g3Cfd!s3$g!#Lw6!~H%p!#ME+k!sLCi3h3Cfc!sy$h!sS?!{1%i5C59!#4y%i!s;'j!s;$!+/$$j!s;'k4C19!zF%ki3l4C16!s]%li3m4C18!s4%mi3n4C17!sP%ni3o4C17!#S[$o!sx,3ii3p5C588!+/K$p!s+%i3q4Wlb!zm%qi3r3Ww!s3%ri3s3P27!uO$si3t3P26!s3$t!#QJDu3P25!sS$u!v^Ev3P24!sS$v!sSEw3P23!sS$w!tUEx3P2!xx$3x!sSEy3P2!':p$y!sSEz3P2!yj%z!sSE{3P19!sS${!sSE|3P18!sS$|!sSE}2P!t#%}!vXE~2P!v&%~!sRD402P!tR$40!{8D412UWpB2141i423UPV!s3$2i433U!#6m$43i442UI!s2$4i454UPV!zn$45i464UHD!s4%6i472UO!s2$7i484UPB1!s4$8i494UST!z{$49i4:4UST!sB%:i4;3US!s3%;i4<3US!sN%<i4=3MZm!s3$=i4>1T!s1$>i4?3MH!s>%?!s9'@3MP!s9%@!s9'A3MW!s9%A!s9'B3_H!w:$4Bi4C3HGR!s3$Ci4D3_H!vT%D!w$EE3_H!|j$4E!sSEF3_H!}2$4F!sSEG3_H!}2$4G!sSC!sF+0!ss;H3_H!}R$4H!sSEI3_H!}R$4I!sSEJ3_H!zN$4J!sSEK3_H!}R$4K!uJCpB013f!sLG!#8&@!{C%L3Hfl!xi$Li4M4RODP!s4$Mi4N4RODS!s4$N!s:%!s2%i4O3HIN!t|$Oi4P4HOUT!s4$P!u_EQ5Hstrm!sU$Q!xZER3HPB!sS$R!sSES3HHD!sS$S!sSET3HPV!sS$T!sSEU2HW!sR$U!sREV2HS!sR$V!sREW3Hsp!sS$W!sS=i4X2RF!wB$Xi4Y2Ch!s2$Yi4Z2Cp!s2$Zi4[2Cw!s2$[i4\3Hol!s}$\i4]3Hao!s3$]!weE^4Eout!sT$^!sTE_3Ein!sS$_!ubE`2Lh!sR$`!sREa2L!v5%a!sREb2Lw!sR$b!{TEc4HGO!#5y$ci4d3HR!s3%di4e2HC!sm$e!s+$Ii4f2MF!s2$!|{H!~D-!sL?!~=Di4g3HR!tY%!#CHC!wiCp!#320!sL>!#32,!x]<h2Zs!tf$h!sxG4Y!v/HZ!sLH[!xJC!v{%i4i2MP!s2$i!w/Ej2M!}`%j!tRG!#6rDi4k3Hpb!sy$k!syG!#HKE4l3Har!sy$l!sSEm3Hsc!sS$m!sS'1!{s<n4El!5:_$4ni4o3Eh!s3%o!xxEp3Ew!sS%p!sS=i4q3HS!#;v$qi4r3HRZ!s3$r!t/Es2H!#8E$s!u>+0!u>;t3HB!#<W$ti4u3HB!#<7$ui4v4Hf!v[&vi4w4HDl!#52$wi4x3H!#M>$4xi4y3H!#LP$4yi4z3Hlz!s3$zi4{3Hs!~p%{i4|4Hsn!uG%|i4}4Hsn!u$$4}i4~3Hlk!s3$~i504Hms!sA$50i514Hst!tU$51i523Hml!s3$2i533Q1!sN%3i543HRG!s3$4i553HDI!s3$5i561X!s1$6pB012Ci572m!u\$57i584reg!wT$58o").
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
