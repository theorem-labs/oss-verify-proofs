From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DflA6a_3 () := KReplay.lz_vm "#%R1C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p!u/+5FRMSDC>!t$nflA6a_33FXG4Walk5FBSPL!t1~lk6FBREGS!zx25Logic3and!{;4!sA%2eq00C8!{3[PropExec4getrK!|gD!}|>1Z!}u/!tp-4True01C9!trZ2E1:SymEx2Expr2zw!sp_8DSLayout6p_strmC56Stdlib6ZArith6BinInt1Z3subC!#3&w;cs_avail_in!t0y7ds!uSBadd!sC=div!sC=pow!{m~lk4FB3PC!{k8notI!z=?0!vly<!wv+out!{f@1!}X:x00I!zr[4LibA5ExecF7mstepsF!#9Mo6Segs6a8s6a_segs!#3Qemkst!tpu7s6a_rom!#=q;4bool00!zy=eq!~0z:ds_pending!t/y>set_last_flush!#9~~k6FB3SPL!#6c^6MemRel9!s7$!|D1!wz3list02!xB=prod00K!sFA1!t-B1!vO~lk7FB3REGSK!zWA1!y1y=ds!y0-!tRB2!xD_9!#<s$Tac6reg_in!|x<2le!sB>t!}X=opp!tp_7BitsLib2BR!#HGxF!#;|=mul!~[zds_lit_bufsize!uPyRZ!u3y9ds_window!#@y|prev!t+}head!v:~_!xB$!#@Gxds_hash!t1%!|ff6BR_out!#HNg;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!#<Ve6mapped!tgh8dsl_SIZE!sth=p!#AN&_bufK!#Z3B2!v'f5cell!wki8p!#4i%!u/<3nat!#RT3!sE2!#>6l6ZIface7arr_len!s~xget!#Sejprev!srkhea!{FaZ!#3}&z!#3}i!sw'9zsl_inpu!#Lan<DeflBlkApi6a:zsl_outA!#^|o!#>:+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!|ms3arr!#=~x8cs!z@&!#Es:6of_natC!#7#;length!#R|ycs_out_rev!wsx<region_fact!~2i6zp!#@vc!sr'5zp_in!uox5dsh_K!t%x9dsh!#Vj%!#lzw6dka_hiC;!t'h7!w1%A:HIGHMEM_LO!u,~fr!t'y!{-&s_amem!v8r8amem_rng!{:\3D6S3DS68ds6!#DOd!|+'8z!#EE&!#rvmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rw!#69o4DS6a;ds6a_status!#K6e4cell!#Uv|!tv&!uzr?!uz$!#gw,!t-r<!t-$!#j1&!#3/f=zsl!#q<+!#J%lnext!#w-{:cs!t/+!u$g<!u{,!sxo!tq$!vtk9zsl!$-|$!#wk76eq_in!#du<7add_0_r!#@dw8!#Xw$_iC4!tM&9micromega;ZifyClasses;rew_iff_rev!u<3Peano2lt!siB5mkrelI!#Up?!#tY34Znat5Nat2Z6inj_lt!$&/72eq01!sb>9is_nonneg!w,<>pow_po!sN'!#zV7!$'>$!#vN<:pow!t6'!v'59SatDivModCZ_div!sP&!t?9!v7,:comparison!tI>7!sL%eI!tF5:ZM!wV,!s\$!yT$!$7y=!#s&$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!#SA;3fs!#S^,5Lists7ListDef3nth!#H?_@!#X>,_free3ZRF!tY=sndC!$7%?;bv_unsigned!#6`xapart_ij!#9B^:FillWinMem5!sv$!vbq:zr_!#N%%!tt_!#{U+=symex_read_!#{@=6modulo!$0/d3rdn!#jjC1!$Hm:?!s<26BvBase=bytes_le_to_Z!#=R78!#=R$_r!xK`!$<y+6szwrap!stj<!st%_small!#7s?2!#7UE8!sJF5!#5tD6!sIE7!#6?H3!spE2!vhj=!vh&of_mo!#C1=mod_mod!vHF!uZJ!$;F85Fals!#?o>8eqb_spec!#;_;7reflect!$2h-!#7Q06Forall02I!#Oy^!vb%8sidecond00C!stgc_denot!#4[h3mkE!#98<a!$0O`!$2A,NoVal!#6_i2F0!usjF0'K!xOo5K!}%i4expr0:!stp3!stp2!stp1!wLp1K!$\y?5Instr;branch_!sX&!tNo3!stf6!#?y$01!#Bvn!#b:$Sym6sh0_rd!#NfBmod!#Nf0!#8&E3!#<Z?3!shF!#;kE3!$M08or!#6a`!$Un-e!#;0<9mod!#?>$!#ULA9and_morph!sOB6eq_iff!#BE8!#Vx$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#WvDapp!#>J<div!#>k?=mod_pos_boun!sMBneg!sM25!u&%PreOmega1Z;div_0_r_ext!sL>mod!sL'!yz6!#V%:2!#@<C5Psatz!zw8!sO8!sxL4!{q>3Pol!$_#A3!t6K5!sOK7!vVN!#V+E!#GYE4!#C%B1!#B3e9scs!#B4n=!tj%_of_rev!#`D73and!u2a!t=,7pins_okI!#=&n!#6Hkvv!u\i8vb_go!#Dtk8f!sup7rg!su$I!#>:l!#JMf7flat_ok!sqf6sok_ok!#VGJ>Riscv!sE+8store!tXb!w5,>!#Y[$!s{'!#>N2!#k]%e!#jsEe!#;1A7!#ll%!#Zg<to_na!#3@i8!y]&!zT]!$f`,6acc!#ry^!sq-<rng_acc_litZ!$kx~k4FRzd!t0~lk3FRz!t/~!t/$f!vB~!vB$s!vB~!vB%!#5o_7!{8%F7accs!~Tb!sr'8run_accs!#Mve3cfg01!#7Se5aview0!#W8i;entry!#{w%!vQf<symexF!#of$!vUf9sym!%,c%1!#UXo<!#;~fs!v\$00K!srm!y9g!vS-!#=if3run!$zW=N00!#rT@5bv_eq!#?Bfregs!#?Bj_reg!#Bijchang!$]X`!st-sr_pi!#r{`!#32&sr_id!vMginv!w?i4s_pc!snf9mem!#MXd!vF+_log!#up[7CatExec6wbytes!#uPRZ_to_le_!sc&!|Y?4BvW!#>$~lk;DI_st_top2D!v/dD!$TF$_!uX1!u5~k>AF_!wL%_top!%;[~lkA!vI%!$?m+D!$Dux9!uJ+!{Q`!$Cv$;sub_frang!suhA!su-_later!s{f@!s{/here!$9=9x!%%P~alk<cell_wo_offD!uNg!sv%rite_other!#u_;4andb!#Og;3leb!#vB<orb!tz_<BuildTreeLibB!u$-same_!#Q,`!u~'!s7$_out!{>m>!sz,!#i2$!$+o9tra!#<Ig6s!$n'$3!#7U$7tactics<f_equal_help!tS89False_in!#>mi:!%-K$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_3h1 DflA6a_3h2 DflA6a_3h3.
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 256).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac frisN :=
  let a := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  let b := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi
                              - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  constr:(FRis : rng RNG a b).
(* speed (tactic only): lia uses only arithmetic hypotheses, but zify scans all of them and Z.div_mod_to_equations
   generalizes the divisions inside all of them; keep_arith keeps exactly the ones lia can use *)
Local Ltac is_arith T :=
  lazymatch T with
  | ?A /\ ?B => is_arith A; is_arith B
  | ?A \/ ?B => is_arith A; is_arith B
  | ?A <-> ?B => is_arith A; is_arith B
  | ~ ?A => is_arith A
  | @eq Z _ _ => idtac | @eq nat _ _ => idtac | @eq N _ _ => idtac | @eq positive _ _ => idtac | @eq bool _ _ => idtac
  | Z.le _ _ => idtac | Z.lt _ _ => idtac | Z.ge _ _ => idtac | Z.gt _ _ => idtac
  | le _ _ => idtac | lt _ _ => idtac | ge _ _ => idtac | gt _ _ => idtac
  | True => idtac | False => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with H : ?T |- _ =>
    lazymatch type of T with Prop => tryif is_arith T then fail else clear H end
  end.
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  keep_arith; Z.div_mod_to_equations; lia.
(* speed (tactic only): the access hook's arithmetic first on a cleared context (the goal's own variables and the two
   frame bounds), the full-context form as the fallback *)
Local Ltac lia_n :=
  first [ match goal with H1 : 256 < K, H2 : K <= sp <= _ |- _ => clear - H1 H2; lia end | lia ].
Local Ltac div_n :=
  first [ match goal with H1 : 256 < K, H2 : K <= sp <= _ |- _ => clear - H1 H2; Z.div_mod_to_equations; lia end
        | div_lia0 ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia_n | lia_n].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia_n | div_n]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia_n | div_n]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia_n | div_n]
      | _ => let F := frisN in eapply (rng_acc_litZ _ _ _ _ _ _ F); [reflexivity | lia_n | div_n]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | let F := frisN in acc_by F]
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof using HL.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia
            | symexF_acc
            | spill_rd ].

(* the value variables 32 .. 35 every run carries: S, SP, flush, strm *)
Definition dfVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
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
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_closeC := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.
Local Ltac run_cfg_open C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac dfl_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4D by lia; reflexivity
        | rewrite mod8_offD by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* the base memory's change across a run's own-frame stores *)
Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold DEFL_FR6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DEFL_FR6a; lia | lia]|].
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
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(** * The scalar stores the front and the stages make: status (S + 8), wrap (S + 48), last_flush (S + 76), and the
    stream's msg (strm + 48) and adler (strm + 96) (U: Defl6u_1's BR_st / DI_st, Defl6u_E8's DI_st_msg) *)
Local Abbreviation BRm := (BR s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof using HH. scalar_headD (dsl_upd_status s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof using HH. scalar_headD (dsl_upd_wrap s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof using HH. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof using HH. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof using HH. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof using HH. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof using .
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



(* the stops of the front behind the flush test (the both image: FB's exit, the pending test's two ends, the status
   dispatch, the stage entries, the epilogue, and the one callee the front calls; DflA6a_5's FI / FJ / FK run on the
   same list) *)
Definition dfCA1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x26c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x380)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x384));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x41c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x724)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x24e8));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c08)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending] [].

Local Abbreviation FAREGS := (DflA6a_2.FAREGS p flush sp).

(* the .got cell and the two z_errmsg entries ERR_RETURN reads (RELRO: the ROM's bytes; the both image: the cell is
   the slot a_deflate_3, z_errmsg[4] / [7] are d_zutil____str__4 / __7; on AU: AddrAU.a_deflate_3, AddrAU.d_zutil____str__4 / __7) *)
Lemma zmsg_cellsD : forall m, DeflPremA.relro_noneA m ->
  cell s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_3 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg
  /\ cell s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 32) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__4 /\ cell s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7.
Proof using .
  intros m HR. unfold cell.
  split; [|split];
    rewrite (DeflPremA.relro_rdnA m) by (exact HR || (unfold ABase.ARELRO_LO, ABase.ARELRO_HI; lia));
    (etransitivity; [vm_compute; reflexivity|]); f_equal;
    apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity.
Qed.

(* the registers at +0x26c (the both image, l.99613-     : S, S + 8 and its shadow address in s3, s7, s8; avail_in in
   a3; flush and strm are loaded back from their frame cells into a1, a2; the shadow base in s5) *)
Definition FBREGS (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 8) / 2 ^ 3 + 2147450880).

(* the frame cells FB writes (the both image: l.99613 strm, l.99618 the shadow address of strm + 8, l.99623 strm + 8,
   l.99633 flush; the stage frame's SP + 144, + 104, + 112, + 120) *)
Definition FBSPL (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 144) 8 strm
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 104) 8 ((strm + 8) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 112) 8 (strm + 8)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 120) 8 flush.

(* the model facts FB reads: the stream's pointers, avail_in, the status *)
Definition FBPRE (X : deflate_state) : Prop :=
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 /\ 0 < zp_out zp
  /\ 0 <= zp_in zp + cs_next_in (ds_strm X) < 2 ^ 64
  /\ (cs_avail_in (ds_strm X) <> 0 -> 0 < zp_in zp + cs_next_in (ds_strm X))
  /\ 0 <= ds_status X < 2 ^ 31.

Local Ltac open_fb HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in
  let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in let Ein := fresh "Ein" in
  let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol);
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & _ & A6 & A7);
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A6, A7;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & _ & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let C8 := fresh "C8" in
  pose proof (ds6a_status _ _ _ _ Hsc) as C8;
  let C76 := fresh "C76" in let C40 := fresh "C40" in let Z32 := fresh "Z32" in
  pose proof (ds6a_last_flush _ _ _ _ Hsc) as C76; pose proof (ds6a_pending _ _ _ _ Hsc) as C40;
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32; unfold cell in C76, C40, Z32;
  let Z0 := fresh "Z0" in let Z8 := fresh "Z8" in let Z24 := fresh "Z24" in let Z56 := fresh "Z56" in
  pose proof (zsl_next_in s6a_segs _ _ _ _ _ Zs) as Z0; pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as Z8;
  pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24; pose proof (zsl_state s6a_segs _ _ _ _ _ Zs) as Z56;
  rewrite Z.add_0_r in Z0;
  unfold cell in C8, Z0, Z8, Z24, Z56;
  let T := fresh "T" in let MZm := fresh "MZm" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGRm x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let A06 := fresh "A06" in apartF 0%nat 6%nat A06.

Local Ltac fb_run dirs rds vbx pvx :=
  run_cfg dfCA1 ([(11, EVar 34%nat); (12, EVar 35%nat); (2, EVar 33%nat); (21, ELit 2147450880);
                  (15, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880))]) 120%nat dirs rds vbx pvx.
Local Ltac fb_run_open dirs rds vbx pvx :=
  run_cfg_open dfCA1 ([(11, EVar 34%nat); (12, EVar 35%nat); (2, EVar 33%nat); (21, ELit 2147450880);
                  (15, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880))]) 120%nat dirs rds vbx pvx.

(* FB's end: DI, AF and the frame across the run's own-frame stores, the four cells, the registers *)
Local Ltac fb_close HDI HAF :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, M, mb; split; [exact Hms|]; split; [the_DI|]; split; [the_AF|];
      split; [unfold FRMSD, DEFL_FR6a in *; repeat split; frame_cells|];
      split; [unfold FBSPL; repeat split; frame_cells|];
      split; [own_agree|];
      split; [unfold FBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr]
    end
  end.
Local Ltac fbc1 HDI HAF :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M
  end.
Local Ltac fbc2 :=
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, M, mb; split; [exact Hms|]; split; [the_DI|]; split; [the_AF|]
    end
  end.
Local Ltac fbc3 := split; [unfold FRMSD, DEFL_FR6a in *; do 6 (split; [frame_cells|])|].
Local Ltac fr_head6 := unfold FRMSD, DEFL_FR6a in *; do 6 (split; [frame_cells|]).
Local Ltac fr_rest := repeat split; frame_cells.
Local Ltac fbc4 := split; [unfold FBSPL; repeat split; frame_cells|].
Local Ltac fbc5 := split; [own_agree|].
Local Ltac fbc6 :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    split; [unfold FBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr]
  end.

(** * FB, no error: +0x134 -> +0x26c *)
Lemma fb_okA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> FAREGS regs -> FBPRE X -> (flush = 4 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status X <> 666) ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x134)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x26c)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1' M X /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ FBSPL M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 256)] m1 m1'
    /\ FBREGS X R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [11; 12; 13; 14; 15; 19; 23; 24]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HL.
  intros.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [E0|E0];
    destruct (Z.eqb_spec flush 4) as [F4|F4].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_3h1.fb_okA_c1 with (ROM := ROM) (mem := mem) (S := S) (p := p) (zp := zp) (ds := ds) (flush := flush) (ra := ra) (sp := sp) (RNG := RNG) (K := K); eassumption.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_3h1.fb_okA_c2 with (ROM := ROM) (mem := mem) (S := S) (p := p) (zp := zp) (ds := ds) (flush := flush) (ra := ra) (sp := sp) (RNG := RNG) (K := K); eassumption.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_3h2.fb_okA_c3 with (ROM := ROM) (mem := mem) (S := S) (p := p) (zp := zp) (ds := ds) (flush := flush) (ra := ra) (sp := sp) (RNG := RNG) (K := K); eassumption.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_3h2.fb_okA_c4 with (ROM := ROM) (mem := mem) (S := S) (p := p) (zp := zp) (ds := ds) (flush := flush) (ra := ra) (sp := sp) (RNG := RNG) (K := K); eassumption.
Qed.

(* the shadow bytes of z_errmsg[4] and z_errmsg[7] (the engine folds the constant address; the both image:
   z_errmsg = AddrAU.d_z_errmsg on AU) *)
Lemma zerr_shD : forall m, shz0 s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80 ->
  (exists bs, rdn s6a_segs m (zw (0 + (addr! (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 32))))) 1 = Some bs /\ bytes_le_to_Z bs = 0)
  /\ (exists bs, rdn s6a_segs m (zw (0 + (addr! (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56))))) 1 = Some bs /\ bytes_le_to_Z bs = 0).
Proof using .
  intros m H. split.
  - change (0 + (addr! (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 32)))) with ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 32) / 2 ^ 3 + 2147450880). apply (sh0_rd s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 32) H); lia.
  - change (0 + (addr! (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56)))) with ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) / 2 ^ 3 + 2147450880). apply (sh0_rd s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) H); lia.
Qed.

(** * ERR_RETURN's store at the kit's level: strm->msg := zp_msg (MSG_ERR e) keeps DI (at the model's err_return),
    AF and the frame *)
Lemma err_postD : forall m1 m X (e v : Z) (regs0 : bvmap 5 word),
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> zp_msg zp (MSG_ERR e) = v ->
  DI m1 (wbytes m (zw (strm + 48)) (Z_to_le_bytes 8 v)) (set_strm X (cset_msg (ds_strm X) (MSG_ERR e)))
  /\ AF (wbytes m (zw (strm + 48)) (Z_to_le_bytes 8 v))
  /\ FRMSD sp (wbytes m (zw (strm + 48)) (Z_to_le_bytes 8 v)) regs0.
Proof using HH.
  intros m1 m X e v regs0 HDI HAF HFR Ev. subst v.
  split; [apply DI_st_msgD; [exact HDI | reflexivity]|].
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eout & Hao & _)) & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  split.
  - apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA [(strm + 48, 8)] (ds_strm X) m); [exact HAF | | | lia].
    + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia
                              | rewrite length_Z_to_le_bytes; apply sub_franges_here; cbn; lia].
    + intros x [Hx|[]]. cbn in Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo. cbn [in_franges]. unfold zsl_SIZE. lia.
  - apartF 0%nat 6%nat A06. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
    destruct HFR as (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27).
    unfold FRMSD, DEFL_FR6a in *.
    repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia
                                           | rewrite ?length_Z_to_le_bytes; cbn; lia
                                           | rewrite ?length_Z_to_le_bytes; cbn; lia]).
Qed.


(* ERR_RETURN's end: the run's last store is the message's (strm + 48, 8 bytes); under it the run's own-frame stores *)
Local Ltac fb_err_close HDI HAF HFR Emsg :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 8 ?v)) _) |- _ =>
    dia_top HDI HAF M1;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
      lazymatch type of HFR with
      | FRMSD _ _ ?regs0 =>
          let HFR1 := fresh "HFR1" in
          assert (HFR1 : FRMSD sp M1 regs0) by (unfold FRMSD, DEFL_FR6a in *; repeat split; frame_cells);
          let HDI2 := fresh "HDI2" in let HAF2 := fresh "HAF2" in let HFR2 := fresh "HFR2" in
          destruct (err_postD mb M1 X _ v regs0 H1 H1' HFR1 Emsg) as (HDI2 & HAF2 & HFR2);
          exists R, (wbytes M1 (zw (strm + 48)) (Z_to_le_bytes 8 v)), mb;
          split; [exact Hms|]; split; [exact HDI2|]; split; [exact HAF2|]; split; [exact HFR2|];
          split; [own_agree|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; apply Hfr; reflexivity
      end
    end
  end.
Local Ltac fbe1 HDI HAF :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 8 ?v)) _) |- _ =>
    dia_top HDI HAF M1
  end.
Local Ltac fbe2 HFR :=
  lazymatch goal with
  | Hms : mstepsF _ _ _ (mkst ?R _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 8 ?v)) _) |- _ =>
    lazymatch type of HFR with
    | FRMSD _ _ ?regs0 =>
        let HFR1 := fresh "HFR1" in
        assert (HFR1 : FRMSD sp M1 regs0)
    end
  end.
Local Ltac fbe3 Emsg :=
  lazymatch goal with
  | Hms : mstepsF _ _ _ (mkst ?R _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 8 ?v)) _) |- _ =>
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1,
                        HFR1 : FRMSD sp M1 ?regs0 |- _ =>
      let HDI2 := fresh "HDI2" in let HAF2 := fresh "HAF2" in let HFR2 := fresh "HFR2" in
      destruct (err_postD mb M1 X _ v regs0 H1 H1' HFR1 Emsg) as (HDI2 & HAF2 & HFR2);
      exists R, (wbytes M1 (zw (strm + 48)) (Z_to_le_bytes 8 v)), mb;
      split; [exact Hms|]; split; [exact HDI2|]; split; [exact HAF2|]; split; [exact HFR2|]
    end
  end.
Local Ltac fbe4 := split; [own_agree|].
Local Ltac fbe5 :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; apply Hfr; reflexivity
  end.

(** * FB, status FINISH and flush <> Z_FINISH: +0x134 -> ERR_RETURN(Z_STREAM_ERROR) -> the epilogue. The both code
    has written FB's four frame cells before the message's store, so the lemma hands on the memory with DI (at the
    model's err_return), AF and the frame, as fb3_bufA does *)
Lemma fb_errA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> FAREGS regs -> FBPRE X -> flush <> 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status X = 666 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_msg zp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__4 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x134)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.pc_epiA M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR))) /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 256)] m1 m1'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (-2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
Proof using HF HL.
  intros.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [E0|E0].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_3h3.fb_errA_c1 with (ROM := ROM) (mem := mem) (S := S) (p := p) (zp := zp) (ds := ds) (flush := flush) (ra := ra) (sp := sp) (RNG := RNG) (K := K); eassumption.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_3h3.fb_errA_c2 with (ROM := ROM) (mem := mem) (S := S) (p := p) (zp := zp) (ds := ds) (flush := flush) (ra := ra) (sp := sp) (RNG := RNG) (K := K); eassumption.
Qed.

(** * FB3: +0x26c -> avail_out = 0: ERR_RETURN(Z_BUF_ERROR) -> the epilogue; else last_flush := flush and the
    pending test: pending <> 0 -> the flush_pending CALL (the both code calls the function; ra +0x2e0);
    pending = 0 -> +0x380 *)

(* DI and AF across a run's stores: frame stores (both memories), and the last_flush store (S + 76) *)
Local Ltac dia_mix HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_mix HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          first
          [ pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                          ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
            pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                          ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
            clear H1 H1'
          | lazymatch bs with Z_to_le_bytes 4 ?v =>
              pose proof (DI_st_last_flushD mb M1 X v a H1 ltac:(lia)) as H2;
              pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm X) M1 a bs H1' ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo;
                                  apply sub_franges_later; apply sub_franges_here; unfold ds6_SIZE; cbn; lia)
                            ltac:(match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ X |- _ =>
                                    let Eo := fresh in let Ho := fresh in
                                    pose proof H as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _); lia
                                  end)) as H2';
              clear H1 H1'
            end ]
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.


(* the frame cells at FB3's exits that go on: FB's four, and the three FB3 writes (the both image: l.99687 S + 76,
   l.99690 its shadow address, l.99699 the shadow address of S + 40; the stage frame's SP + 80, + 72, + 136) *)
Definition FB3SPL (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 144) 8 strm
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 104) 8 ((strm + 8) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 112) 8 (strm + 8)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 120) 8 flush
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 80) 8 (S + 76) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 72) 8 ((S + 76) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 136) 8 ((S + 40) / 2 ^ 3 + 2147450880).

(* the registers at the exits that go on (the flush_pending call, +0x380): FB's, and s0 = S + 40, s4 / s6 = strm + 32
   and its shadow address *)
Definition FB3REGS (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 8) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 32) / 2 ^ 3 + 2147450880).

(* FB3's model facts *)
Definition FB3P (X : deflate_state) : Prop :=
  0 <= cs_avail_out (ds_strm X) < 2 ^ 31 /\ - 2 ^ 31 <= ds_last_flush X < 2 ^ 31 /\ 0 <= ds_pending X < 2 ^ 63.

Local Ltac fb3_open HDI HAF := open_fb HDI HAF.

Local Ltac fb3_run dirs rds vbx pvx :=
  run_cfg dfCA1 ([(11, EVar 34%nat); (12, EVar 35%nat); (2, EVar 33%nat); (21, ELit 2147450880);
                  (19, EVar 32%nat); (23, EAdd (EVar 32%nat) (ELit 8));
                  (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))])
    120%nat dirs rds vbx pvx.
Local Ltac fb3_run_open dirs rds vbx pvx :=
  run_cfg_open dfCA1 ([(11, EVar 34%nat); (12, EVar 35%nat); (2, EVar 33%nat); (21, ELit 2147450880);
                  (19, EVar 32%nat); (23, EAdd (EVar 32%nat) (ELit 8));
                  (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))])
    120%nat dirs rds vbx pvx.

Lemma fb3_bufA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> FBSPL m -> FBREGS X regs -> FB3P X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_msg zp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x26c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.pc_epiA M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR))) /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 256)] m1 m1'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (-5) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
Proof using HF HH.
  intros regs regs0 m1 m X HDI HAF HFR HSPL (P11 & P12 & P2 & P21 & P13 & P19 & P23 & P24)
         (Hao0 & Hlf & Hpd) Eao HRO HZE Emsg.
  fb3_open HDI HAF. rewrite Eao in Z32. destruct (zerr_shD m HZE) as (SZ32 & SZ56).
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
  pose proof HSPL as (L144 & L104 & L112 & L120). unfold cell in L144, L104, L112, L120.
  destruct (zmsg_cellsD m HRO) as (Q1 & Q2 & Q3). unfold cell in Q1, Q2, Q3.
  assert (Q1' : rdn s6a_segs m (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_3)) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)) by exact Q1.
  assert (Q3' : rdn s6a_segs m (zw (0 + ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 0x38) in exact v))) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7)) by exact Q3.
  unfold pc_epiA.
  fb3_run_open [true; true; true; true; true]
    [RVal (ELit 0); RVal (ELit 0); RVal (ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0);
       RVal (ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7)]
    (@nil (nat * Z)) (@nil Z).
  6: ob_acc.
  5: ob_rg.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  2: solve [change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia].
  1: solve [change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FB3E" g; fail end.
  fbe1 HDI HAF. fbe2 HFR. 1: fr_head6. 1: fr_rest. fbe3 Emsg. fbe4. fbe5.
Qed.

Lemma fb3_goA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> FBSPL m -> FBREGS X regs -> FB3P X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) <> 0 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x26c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x380)) : word)
               else ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_last_flush X flush) /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ FB3SPL M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 256)] m1 m1'
    /\ FB3REGS X R
    /\ ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X =? 0) = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_last_flush X))
    /\ ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X =? 0) = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2e0)) : word))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 8; 10; 14; 20; 22]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).

Proof using HF HL.
  ltac2:(KReplay.run1z (kr_t_DflA6a_3 ()) [] "#I2Ap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1=Q1<g003LS1>Q!sv&!sX&?O1S1@pB1000S1AQ1Ag003ng005TS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Cf2f1f0O<g008JS1D!sY>Q1Cf2O8g009eS1E!s>$f3f5O3g00;?S1Ff4O1g00<bf4f8O2g00>FS1Gg00>aS1H!uJ%?;S1If9g00@BS1JQ!vT$@eS1KQ11Q!vg%LO1S1Mg00ACS1NO3S1O!su$A_S1Pp,5flushO1O3Q1GQ!t#$Q1If9Q!su$Q1K!w7'1!w:+QO1S1RO1S1SQ!sx%TO2Q1Pg00BiS1Up,1p!sP%V!s|A!sv&W!sl&X!sl'D5S1Y!v2$!tN-:!sS%ZO1S1[O2S1\O1S1]!t0>1!s^$!u{$^O1S1_O1S1`!t;&a!t;$!t--!s%J1!s%O!uW&bO1S1cO1S1dO1S1eO1!s$QS1f!s,%gO1S1h!uiA!wd$iO1!u^&j!vs+RS1kg00F4S1lf5!t&&!sq@1Q!|n%mO1S1nO1S1o!s|&p!s|$p,1S!sjC!z=$qO1S1r!sb&s!t`'GRS1tp,1S!sR$8O1S1uO2S1vO1S1wO3!yN<!z:$xO1S1y!sz&z!x<&tg00GoS1{Q1vg00HLS1|Q1W!t['!wV&}O2S1~O2S20Q1gO2O1S21O3O2!s$,g00HiS22f6!}=$JKS23Q1Hg00JdS24g00KBS25Q1lf7O1!sJ$LeS26O3!s2$MCS27Q!#4+$27Q1AQ1A!s/,!}}$M]S28g00NkS29p,3RNGg00PFS2:p,2fxf?!uk$;!}91!z@+!s/8!sJ+mO1S2;O1S2<O1S2=!y^&2>O!yw92?!vg%2@f<g00QMS2AO5Q!tY'2g00RgS2B!#3}$SGS2Cg00SdS2Df;O1Q26O2S2E!u$42!th1!t}'2>O1S2FO1S2G!tT/H!s1,I!t_&J!sz=!u|>2Q1n!sn%KO1S2LO1!s$;S2M!t8&Nn010!s#$20000f1Q2AO5O4!{D$!#8ZJQ1Cf0f1g00UES2Of;!#6`'2O<!sp$!#8eB1O8S2P!sQ$!#8f%1f>!|r$g00VjS2Qf1O1!s5%XNS2Rg00Y[S2Sg00Z;S2TQ24Q24O2S2Ug00Z[S2V!s9%Q1\Q1[O4g00[;S2WQ2UO1S2XO3S2Yf=f0!t4'[[S2Zf;f2O2!~9&2BQ2Eg00]@S2[!}P/3!}P-^O1S2\!vl&]O2S2^!~G%]`S2_f<!w7$3!#<\$!s~2_DS2`!#3O-2^Q!#94$!t773!#54&2aO2!y6C2Q!yz/!xe,b!si&cO3O2S2d!tf'6Q15O1S2e!tn%g00_dS2ff0Q2SQ2eQ2a!s/&!t^&u!sn&g!sF']!sF1!tf%bO1S2h!u-&!sG7!v[$!#7]'2j!sJ7LO1S2k!sJ+lQ2WQ2eO1O3!s$'S2mO3S2nO2Q2`O3S2o!v`,4f1O2S2pQ1IfAf1O2!wR'i201rpB1120!#5Y-!s$%i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2!sr%!s+%f0!tE,;Q1O!#8|%!#?R9<Q!#?#$V!s>5XO2Q!#=z3<Q!#=T$h!s>5!#;4$Q1kQ1lf8!x[&!sL4!#:\=<Q!#:>$!#9u/<Q1zO2Q!#8r2!s_0=!u;:=!u;:=!u;:=!u;29!u;8=!u;@=!u;7=!u;7Q22f:O1Q2!sO$24Q!#:q$;O1!#7{$3O1Q!#:g?Q28Q!#:]&!#8}'CQ2@f@Q!#990Q2BQ1<Q2CQ2Df?!#9&'qQ2JQ!#6zoQ2Of?!#6u2!#6P2B!vQ%!#6K'Q2RQ2YfA!#5[%Q2Zf?!#5V1qQ!#5Q,2^Q1PQ2_f@!#5+9q!}7$Q!#3^'2eQ!}C+!}:%E!}:/!}5;!}-'!}%'!||C?!zE:@!zE:@!zE:@!zE2<!zE8@!zE@@!zE7@!zE8!s]/A!ty:A!ty:A!ty2=!ty8A!ty@A!ty7A!ty5Q22f>!|>5?!|>aGQ2@fD!|>?C!|>+r!|>xC!|>CF!|>9E!|>-C!|>2r!|>8D!|>:r!|>DI!|>wC!z':D!z':D!z'2@!z'8D!z'@D!z'7D!z'6!s[/E!t_:E!t_2A!t_8E!t_@E!t_7E!t_3Q22fB!{b5C!{baKQ2@fH!{b?G!{b+s!{bxG!{bCJ!{b9I!{b-G!{b2s!{b8H!{b:s!{bDM!{bwG!yi:H!yi2D!yi8H!yi@H!yi7H!yi4!sY/I!tE2E!tE8I!tE@I!tE7I!tE1Q22fF!{-5G!{-aOQ2@fL!{-?K!{-+t!{-xK!{-CN!{-9M!{--K!{-2t!{-8L!{-:t!{-DQ!#KJ$u!{1sK!yR2G!yR8L!yR@L!yR7L!yR2!sW/M!su$S2v!sx-S2w!sJ3sO2S2x!s~$S2y!sA0zO2S2z!t+$S2{!zY%J!zY5K!zYaSQ2@fP!zY?O!zY+|!zYxO!zYCR!zY9Q!zY-O!zY2|!zY8P!zY:|!zYDU!#6avO!z0@P!z07P!z0/!sU0Q!sU7Q!sU,Q22fN!yT5O!yTaWQ2@fT!yT?S!yT+}!yTxS!yTCV!yT9U!yT-S!yT2}!yT8T!yT:}!yTDY!yTwS!x_7T!x_1Q!uh%1Gg00a1S2~Q26!xg&RO1O1S30O2g00aMS31Q30Q!#j/+dO1S32O2S3!#52+GQ2~g00aiQ33O1S34Q2_!so$2Q31!s2&Q!sV,!t=&D!sI-!s2$!t4-eO1S35O2S36!u|%!z^3S!z^a[Q2@fX!z^?W!z^'37!z^xW!z^CZ!z^9Y!z^-W!z^137!z^8X!z^937!z^D]!z^ef0!x`-!x$$!|=$S38!xh%38Q!y_2Q!yU%U!yU-U!yU9!sI,!s2$Q!yB+!sq2V!sq-V!sq9!sI,!s2$!sq&!z33W!z3a_Q2@f\!z3?[!z3+9!z3x[!z3C^!z39]!z3-[!z329!z38\!z3:9!z3Da!z3n!xn%X!xn-X!xn9Y!xn-Y!xn<Z!xn-fZ!wHQ]f\f[!w;$g00bFS3:Q29!#n?0!#uT:!s%2RO1S3;!#F&%!s$&S3<!s71!s;%=!t/:!t%$3<O1S3!#x'3S3?!te<!sT7@g00cM!ut>O6S3A!vB1g00deS3Bg00eBS3C!sW$O1!tF$7O1S3DO2S3Ef]f\O;!vQ%fgS3F!w6N^f]g00h?S3Gf\O1g00i_S3H!s2&k=S3If\O1Q1l!zj$?!zb'4g00l[S3J!sD$3J!ti&!#Bc'!sG$n;S3K!sG%K!sG-!yA$3C!s?%!uK'!#XX+!#37SdQ2@fa!#37>`!#37'L!#37w`!#37Bc!#378b!#37,`!#371L!#377a!yf$!#374L!#37Cf!#37^f0Q!}@%3=Q3?Q3@Q!zj3Q3Ef_f^!zF$Q!zAPaf`Q3Gf_O1Q3H!s,%I!s,$1lf_!z20Q3J!sF%!z,6Q3K!sB%!z$7_!z$8!twSbfaQ3G!yc$3H!s,%I!s,$1lf`!tw4`!tw>`!tw;`!tw5!{wVhQ2@fe!{w?d!{w+M!{wxd!{wCg!{w9f!{w-d!{w2M!{w8e!{w:M!{wDj!{wc!yROdfcQ3Gfb!yR%!s,$I!s,$1lfb!yR4c!yR>c!yR;c!yR5g00o^!}mDefdf5!#<b%10iS3N!sY/fe!sR'fdO8!sK%2:S3OQ29!sB%fd!y?$g013JS3P!ys$!s5$4gS3Q!sM'p!sM&Q2R!tT+fe!uS$g0166S3R!su%g017@S3S!un%3Rfeg018NS3Tp,1pO1Q3EO3!x5$!x{%@!sr&0O1g019aS3UQ1?O1S3VO3O1S3W!sP+fg!z,$!s?%!xg%i241x!xl$4!xh1!tK$!v$1f!v$+e!v$$Q!u{%!s=$fe!uT%3Pfe!{8%!uq%f!sV&!uq4f!uV+!sf$Q!ug-fQ!ub4!u;/h!u;4!u65!#3<UmQ2@fj!#3<>i!#3<'X!#3<wi!#3<Bl!#3<8k!#3<,i!#3<1X!#3<7j!#3<9X!#3<Co!#3<b!yi1h!yi+g!yi/i!yi$h!yi+h!yi/i!sV$h!yi5i!yX+i!yi3i!yiAk!yiG!tl+j!tl$i!tl+i!tl/j!tl$i!tl5j!t[+j!tl3j!tlAl!tlD!{UVqQ2@fn!{U?m!{U+Y!{Uxm!{UCp!{U9o!{U-m!{U2Y!{U8n!{U:Y!{UDs!{Uc!yG$l!yG$k!yG+l!yG/m!yG$l!yG5m!y6+m!yG3m!yGAo!yGE!tW%m!tW/n!tW$m!tW5n!tF+n!tW3n!tWAp!tWB!zvVuQ2@fr!zv?q!zv+Z!zvxq!zvCt!zv9s!zv-q!zv2Z!zv8r!zv:Z!zvDw!zvcPfo!y2/q!y2$p!y25q!xy+q!y23q!y2As!y2C!tK+r!tK$q!tK5r!t:+r!tK3r!tKAt!tK@!zUVyQ2@fv!zU?u!zU+[!zUxu!zUCx!zU9w!zU-u!zU2[!zU8v!zU:[!zUD{!zUc!x~$t!x~$s!x~5u!xm+u!x~3u!x~Aw!x~A!t62v!s}+v!t63v!t6Ax!t6>!z4V}Q2@fz!z4?y!z4+\!z4xy!z4C|!z49{!z4-y!z42\!z48z!z4:\!z4Cp+01@!z7b!xl/x!x[+y!xl3y!xlA{!xl?!sh%z!sy3z!syA|!sy<!yeUp+01BQ2@f~!yh?}!yh+]!yhx}!yhBp+01A!yk8!xW%!yn,}!yn2]!yn8~!yn:]!ynGD!#5#bRf|!x`3}!x`@!{4'!xc:!si%~!siDA!si:!yLYFQ2!s|$C!yO>!yt$!yR+^!yRw!t1$!yUFE!yU<D!yU,!ss$!yX2^!yX7!uo$!y[:^!y[GH!y[d!x@$!xbDD!xb:fN!#`[O!sq$!x\%3G!xD'3H!s0+I!s0'1l!s0&O?!#]|$:CS3_Q29!sh$g01;LS3`!u&&1!$dk$g01<ZS3ag01=9S3b!s8$=XS3cQ24!t>&CO1O2g01?0S3d!s=2O7!{i$!t4/@HS3e!t4'WQ3a!s%$b!#tF$fQ!t$&H!si+Q!s{&H!s{?ATS3g!s{-!sn+I!sn4I!sn1g01B`S3h!ss'Q!$z4&!w4&1S!vW&CO1O6!sW%D1S3i!sW'!sN$!sJ-4!sJ%E@S3j!sG83!sG%FcS3k!xUQE!tp&!sq+<g01H?S3l!sU$!w?,!vL,!uf,!s]-5!{0/!#3iXK!#3i%H!#3iA!$NQ'3m!#3izG!#3iEJ!#3i;I!#3i0!$N]13m!#3i:!$N`93m!#3iFM!#3ib!{b'FQ!}h3!|\'Q!}Y/E!{g/!s8,!|W2GQ!}O0!}B1F!}B4F!si9!}==F!}=4!si/!}8'G!}8<F!}8&Q!}3+G!|j/F!}3&Q!}-%!sB4!#=g$!}%RH!ta&!sl+<Q!||1F!||+F!||+F!||+F!||4!vL/H!w7?G!w74G!w76H!w7?G!w74G!w76H!w7<G!w74H!vs/G!w71!sB4!w7X!#<q$!sl-!w73G!w7+G!w7+G!w7+G!w71!#53XO!#53%L!#53A!$TV'3n!#53zK!#53EN!#53;M!#530!$Tb13n!#53:!$Te93n!#53FQ!#53jJ!|,?I!|,4I!|,6K!|,?J!|,4J!|,6K!|,<J!|,4K!{i/J!|,1!sB4!|,XL!ta&!sl+!|,3J!|,+J!|,+J!|,+J!|,2!vJ/L!vJ?K!vJ4K!vJ6L!vJ<K!vJ4L!v-/K!vJ1!sB4!vJXM!ta&!sl+!vJ3K!vJ+K!vJ+K!vJ+K!vJ/!#3OXS!#3O%P!#3OA!$YL'3o!#3OzO!#3OER!#3O;Q!#3O0!$YX13o!#3O:!$Y[93o!#3OFU!#3OjN!{@?M!{@4M!{@6O!{@<N!{@4O!z|/N!{@1!sB4!{@XP!ta&!sl+!{@3N!{@+N!{@+N!{@+N!{@0!u]/P!u]<O!u]4P!uA/O!u]1!sB4!u]XQ!ta&!sl+!u]3O!u]+O!u]+O!u]+O!u],!}uYW!}u&T!}uB!$]m'3p!}u{S!}uFV!}u<U!}u1!$]y13p!}u;!$]|93p!}uGY!}uc!zS'R!zS<Q!zS4S!z7/R!zS1!sB4!zSXT!sq$!sl-!zS3R!zS+R!zS+R!zS+R!zS-!u//T!tk/S!u/1!sB4!u/XU!sq$!sl-!u/3S!u/+S!u/+S!u/+S!u/'!|ZY[!|Z&X!|ZB!$_i+q!|Z{W!|ZFZ!|Z<Y!|Z1!$_u2q!|Z;!$_x:q!|ZG]!|Zc!y}'V!ya/U!y}1W!sB/V!y}[X!sq$!sl-!y}3V!y}+V!y}+V!y}+V!y}+!tf+X!tf/W!tf[!x'$X!sl-!tf3W!tf+W!tf+W!tf+W!tf%!{cY_!{c&\!{cB!$aA+r!{c{[!{cF^!{c<]!{c1!$aM2r!{c;!$aP:r!{cGa!{cc!y\$Z!y\/Y!y\[\!um$!sl&Z!y\6Z!y\+Z!y\+Z!y\+Z!y\&!tHV]!tM$!sn&[!tH6[!tH+[!tH+[!tH+[O1O5!z|Yc!z|&`!z|B_!z|+s!z|{_!z|Fb!z|<a!z|1_!z|2s!z|;`!z|:s!z|Ge!z|c!y>R!u$$^!xd&]!y>$1Gg01IXS3t!wm'1G!s{&!s6+Q2Rg01K6S3u!t2A!t$&^O1O8!v;$!sj%!|\%R!s3$Q!%jr%p,1KO2S3v!s/$!#uZ6a!$&a=O2!{G2_!{G+_!{G+_!{G+_!{G]g!{G&d!{GBc!{G+w!{G{c!{GFf!{G<e!{G1c!{G2w!{G;d!{G:w!{GGi!{G_!s\%f0Q!zZ%a!zZ2b!uW+!zUJa!zU'cp!~i,!zU%bQ!zG>d!zGA!tb/c!tbSb!tb'd!se%!tb-c!tb?e!tb>!|%2c!|%+c!|%+c!|%+c!|%]k!|%&h!|%Bg!|%+x!|%{g!|%Fj!|%<i!|%1g!|%2x!|%;h!|%:x!|%Gm!|%g!z8,e!z8Se!z8'gp!#3>+!z8%f!z8?!$_z>!tPQf!tP'h!y<%!tP-g!tP?i!tP<!{`2g!{`+g!{`+g!{`+g!{`]o!{`&l!{`Bk!{`+y!{`{k!{`Fn!{`<m!{`1k!{`2y!{`;l!{`:y!{`F21!#8cg!y~Mh!y~'j!yT$!y~/j!y~?!$_s<!sg,k!sg?m!sg:!ze2k!ze+k!ze+k!ze+k!ze\23!ze%20!zeBo!ze+z!ze{o!zeE22!ze;21!ze1o!ze2z!ze:20!ze:z!zeG5!#@Jh!y=$m!y=>20!y=In!y=+n!y=+n!y=+nO1O5f0!sZ2o!sZ+o!sZ+o!sZ+o!yq$!v5&4!$24-!vX$2Q3BQ1W!$wF,2S3{!wO%!sX0H!sX-!$wr7!#pa+!sM'K!sM2g01LOS3|g01McS3}!tp%!x/%Q!s5%!sW&1S3~!t'/1tg01OBS40g01ObS41Q24g01PBS42!sm/O2O1S43!%6y$!s<+S4!~-$tQ40Q!sa$Q!s\%!t<'O2S45O1S4!%?U%!tU,47O2S48!zW&~Q26Q!sr$2~Q46Q43!y=/!}vY8!}v&5!}vA24!}v'49!}vz24!}vF7!}v<6!}v024!}v149!}v;5!}v949!}vG:!#Sca!{{52!zz%!{i<3!{iI3!{i9Q3|Q!{_+3!{_%!{P2!zc3!sO'!{A%:!{A,!&8q$4;O2Q!z`2;!z`,:!z`0!uH84!uHI4!uHF4!uHK4!uH,<!uH,!s<$S4=!uH5=!uH,<O!}$b<!}$&9!}$B8!}$+>!}${8!}$F;!}$<:!}$18!}$2>!}$;9!}$:>!}$G>!}$o!z>$6!z>I7!z>F7!z>K7!z>,?!z>,!s<$S4@!z>5@!z>,?!|^>I!yN&!twD8!twK8!tw,A!tw,!&O{$4B!tw5B!tw,A!|5a@!|5&=!|5B<!|5+C!|5{<!|5F?!|5<>!|51<!|52C!|5;=!|5:C!|5GB!|5o!#;1$!ymF;!ymK;!ym,D!ym,!s<$S4E!ym5E!ym,D!{d2!tN/<!tNK<!tN,F!tN,!s<$S4G!tN5G!tN,F!{;_D!{;&A!{;B@!{;+H!{;{@!{;FC!{;<B!{;1@!{;2H!{;;A!{;:H!{;GF!{;e!yD/>!yDK?!yD,I!yD,!s<$S4J!yD5J!yD,I!zj0!t/;@!t/,K!t/,!s<$S4L!t/5L!t/,K!zK]H!zK&E!zKBD!zK+M!zK{D!zKFG!zK<F!zK1D!zK2M!zK;E!zK:M!zKGJ!#6`g!x}8B!x}'!xz,!s9&!xw2!sE+!$mG$!y'+!sx4!sF&!s&$2!sf6D!sfBD!sf,!z&YL!z&&I!z&BH!z&+N!z&{H!z&FK!z&<J!z&1H!z&2N!z&;I!z&:N!z&GN!z&b!x\2F!x\BG!x\,g01Qc!w,C!vm%p,2ra!w:/p,2HH!w%%!z0$p,1K!sF$O2S4O!s7$2sp!%i,%S4P!sO+Q26p,1SO2S4QQ2~Q!&d&,!%h@4!s+%qO1S4R!u-$!s$-S4!sk$T!t2$S4UO2S4V!t5&31Q26!$hM'!v+%1t!$h^+3{O2!tj+W!tj/!$Zu'!s[,e!s[7X!s[1g!s[3!$O:&!#^@%!#B8'2S4Y!sm-Z!sm1T!sm3!$wM,!s[,[!s[0!&n$'2S4\!s^&!s:'!vu02h!vU%]O1S4^O1S4_O2S4`!v_&aO2S4b!t%/g01SES4c!x}$!td-!s8+Q48O2S4d!th+e!sb/TQS4f!sb,31!sb$!s8'!#EV&~O2S4gO2S4h!sm+iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4p!}P%4PQ4p!#4dXQ!#4d%N!#4dAM!#4d'!$C{z2M!#4dEP!#4d;O!#4d0M!#4d1!$C{:2N!#4d9!$C{F2S!#4da!x#%1GQ4VQ4o!x0YU!x0&R!x0BQ!x0+!$@Hz2Q!x0FT!x0<S!x01Q!x02!$@H:2R!x0:!$@HF2W!x0c!x#$1GQ4WQ4n!x0YY!x0&V!x0BU!x0+!$=Tz2U!x0FX!x0<W!x01U!x02!$=T:2V!x0:!$=TF2[!x0c!x#$1GQ4XQ4m!x0Y]!x0&Z!x0BY!x0+t!x0{Y!x0F\!x0<[!x01Y!x02t!x0;Z!x0:t!x0G_!x0c!x#$1GQ4ZQ4l!x0Ya!x0&^!x0B]!x0+u!x0{]!x0F`!x0<_!x01]!x02u!x0;^!x0:u!x0Gc!x0c!x#$1GQ4[Q4k!x0Ye!x0&b!x0Ba!x0+v!x0{a!x0Fd!x0<c!x01a!x02v!x0;b!x0:v!x0Gg!x0c!x#$1GQ4bQ4j!x0Yi!x0&f!x0Be!x0+!$I[z2e!x0Fh!x0<g!x01e!x02!$I[:2f!x0:!$I[F2k!x0c!x#$1GQ4eQ4i!x0Ym!x0&j!x0B!%x#'4!$Ebz2i!x0Fl!x0<k!x01!%x314!$Eb:2!%x694!$EbF2!%x9b!x#$g01U\p!#Wuc!#S\%C!#RM%Cp,1KO2O2g01W7!t,j!wh,S4yQ2~!s6'Q1K!'BI$4zO2S4{!tD$XV!tD^A!tD'g01Z3Q3v!uM$!sL$Q!'=k/qO1S4|O1S4}O2S4~O2S50!tN$[M!tNb31!ve+g01\j!uEdg01^MS51!$:s&2S5!zb$51p!&-T$_eS53O2S5!|V$51!#[@0S55!s='!#Zz-S56!s='!#Z\&4YO2S57!s='!#Z+-S58!s=&!#Yc&g01`oS59O2S5:Q51!#Xv25;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5A!|v%52Q5A!#42W36!#42$33!#42@32!#42&5B!#42y32!#42D35!#42:34!#42/32!#4205B!#42933!#4285B!#42E38!#42a!x#%1GQ54Q5@!x0Y:!x0&7!x0B6!x0+!$%Nz36!x0F9!x0<8!x016!x02!$%N:37!x0:!$%NF3<!x0c!x#$1GQ55Q5?!x0Y>!x0&;!x0B:!x0+D!x0{:!x0F=!x0<<!x01:!x02D!x0;;!x0:D!x0G!%pJb!x#%1GQ56Q5>!x0YB!x0&?!x0B>!x0+E!x0{>!x0F!%n^;3@!x01>!x02E!x0;?!x0:E!x0G!%ndb!x#%1GQ57Q5=!x0Y!%m9%3!%m9A3!%m9'5F!x0{!%m9E3!%m9;3!%m903!%m915F!x0;!%m995F!x0G!%m9b!x#%1GQ58Q5<!x0YJ!x0&G!x0BF!x0+G!x0{F!x0FI!x0<H!x01F!x02G!x0;G!x0:G!x0GL!x0c!x#$1GQ5:Q5;!x0YN!x0&K!x0BJ!x0+!$:kz3J!x0FM!x0<L!x01J!x02!$:k:3K!x0:!$:kF3P!x0c:Q5;!z>$!'^hC!tz%!&V+%b=S5!yY%!u|$g01c[S5JQ29!s;$p,1SQ53!wT%!s=,!#Mt/!sB4e!sB>!#M~,!sB4!#N',!sB3!$$m'59!sB%!'`#$2~!#N1+f1O2S5K!$$@$f2!s5%LQ4dO2S5M!$+O$f2O2S5Ng01doS5O!t,&Qf4f3O4!wB%S5P!wK+000i254len'!wY$5i262P!s2%!%v;%fBS5Q!tu,!'q4&CO2S5R!s6$!w:$O2S5S!u0$g01gYS5T!w:,!uB-f!uB0UQ2~Q5LQ4hO2S5VQ!th1!t`%!tZ/i<S5W!wf5!{2$!s?+!%}]0!s?,!#Qq/3!$/v%4gO2S5X!sK&M!$'R,4g!zk'!ze5!s$'!#3NX!%\T%3!%\TA3!%\T'5Y!#3Nz!%\TE3!%\T;3!%\T03!%\T15Y!#3N:!%\T95Y!#3NF!%\Tb!~k%N!uA%!}7+O!~f9O!~f>O!~f>O!~f>O!~f>O!~f;5KQ5MQ5NQ!~2+T!~21Z!|H>Q!}w+OQ5RQ!}^&Q!}Y%O!}Y/5UQ5VQ!ssBW!v853!s?0!}89O!}83!},+P!},S!vQ/P!x$9P!x$>P!x$>P!x$>P!x$>P!x$MU!x$1[!x$HP!x$5P!x$6[!x$EP!x$;P!x$;P!x$<Q!x$P!#6,X!%`d%3!%`dA3!%`d'5\!#6,z!%`dE3!%`d;3!%`d03!%`d15\!#6,:!%`d95!&HIF3!%`db!{G+R!|v9S!|v>S!|v>S!|v>S!|v>S!|vMX!|v1]!|vHS!|v5S!|v6]!|vES!|v;S!|v;S!|v<T!|vQ!vO/T!wg>T!wg>T!wg>T!wg>T!wgMY!wg1^!wgHT!wg5T!wg6^!wgET!wg;T!wg;T!wg<U!wgN!#5]X!%eg%3!%egA3!%eg'5_!#5]z!%egE3!%eg;3!%eg03!%eg15_!#5]:!%eg95_!#5]F]!#5]jV!|]>W!|]>W!|]>W!|]>W!|]M\!|]1`!|]HW!|]5W!|]6`!|]EW!|];W!|];W!|]<X!|]O!vM/X!wI>X!wI>X!wI>X!wIM]!wI1a!wIHX!wI5X!wI6a!wIEX!wI;X!wI;X!wI<Y!wIL!#4~X!%k&%3!%k&A3!%k&'5b!#4~z!%k&E3!%k&;3!%k&03!%k&15b!#4~:!%k&95b!#4~Fa!#4~jZ!|?>[!|?>[!|?>[!|?M`!|?1c!|?H[!|?5[!|?6c!|?E[!|?;[!|?;[!|?<\!|?M!vK/\!w'>\!w'>\!w'Ma!w'1d!w'H\!w'5\!w'6d!w'E\!w';\!w';\!w'<]!w'J!#4BX!%pH%3!%pHA3!%pH'5e!#4Bz!%pHE3!%pH;3!%pH03!%pH15e!#4B:!%pH95e!#4BFe!#4Bj^!{y>_!{y>_!{yMd!{y1f!{yH_!{y5_!{y6f!{yE_!{y;_!{y;_!{y<`!{yK!vI/`!ve>`!veMe!ve1g!veH`!ve5`!ve6g!veE`!ve;`!ve;`!ve<a!veH!#3^X!%t_%3!%t_A3!%t_'5h!#3^z!%t_E3!%t_;3!%t_03!%t_15h!#3^:!%t_95h!#3^Fi!#3^jb!{[>c!{[Mh!{[1i!{[Hc!{[5c!{[6i!{[Ec!{[;c!{[;c!{[<d!{[I!vG/d!vGMi!vG1j!vGHd!vG5d!vG6j!vGEd!vG;d!vG;d!vG<e!vGF!~zY!%wX%3!%wXA3!%wX'5k!~z{!%wXE3!%wX;3!%wX03!%wX15k!~z;!%wX95k!~zGm!~zkf!{=Ml!{=1l!{=Hg!{=5g!{=6l!{=Eg!{=;g!{=;g!{=<h!{=Fg01j!sS%!y_+!yB$+02oO5g01l3S5m!#5r&Q1v!&}z&fO1S5nO1S5og01m;!uj&!sZ$n[!yI$!sx/hp+030O5Q!ss+i!%4x,2KO1S5pO2S5qQ5o!yR-5g020!t'$j!su/ip+031!su/j!%5o02iO1S5rO1S5sO2S5t!u-'!s%$5oO1S5uO1S5vO1S5wO1S5x!}B&i!tE&1X!t%&k!yT+!|s&!&P@&3jO1p+02IO7!tW,k!%3V39O1S5yO2S5z!uS$5!sd,!t9&2k!z<'!t9<k!t9%J!t9/l!t90!#3F${Q5x!%3>/g024<S5|!sn,O1O2!tE$5]!so&m!tE<l!tE%K!tE/m!uX1uO2S5}Q5o!+A{$!s\&!uP&6o!s[&n!t1<m!t1%L!t1/n!t11yO2!uM'!{R,!%=@23m!uQ&!uU'8A!st&o!tJ<n!tJ%M!tJ/o!x/34]O1!tO$p,1S!t$$9PS5~!~7${!s+$!sa&41f0!wE3Q!w@'4!%oz&5i271zpB0127f3!t8+g029!xm,O1O6!s~,0!#4n,!t,:3o!xG-:Mp!$bQ\HQ5vg02;kS60g02<VS61Q5vQ5x!%:3%K!+~l$62!xj%63g02<nS64g02=SS65Q24Q6!wh$31g02>2S66Q5vQ62g02>TS67!sH$2O2S68!uH$uQ!s:%!sw%9O<g02>nS6:!xR2!vc'S6;O1!$i0%40Q6;!wh$6:Q45O1S6<!sA'6O2S6=g02?SS6>Q1WQ35O2S6?!$80%1WO2S6@!%?5&5!uX%26Q36O!%yI%S6A!s/'B!$jJ&!s\$Cg02@;S6Dg02@WS6E!t,%f1O3pB0000i282Ha!xW$8S6FQ6CQ6D!t9'!t-+pB1!sF$GQ!to%1}O2S6HQ!td+1}!td+1~O2S6I!t^'J!s/'K!t&&!tR%1}!tR,!tL'L!tL0!sn%M!tO1N!tO&4!tO$O!tO,4!tO,4~!v5,!$<}%S6Q!tL04!tL6R!tL0!sk,!tI'S!tI&3!y%$T!tI,32!wX,!%}{'S6U!s/'V!tI032!tI5W!w=13!tI3Xg02A;S6YQ1v!v6&Z!vD'vO2Q6M!s4&20O!+BP/S6[f2Q67g02AlS6\g02BRS6]!y7'O2Q6@eS6^O1S6_Q6Uf5Q!s3%`Q6Pf8!s3&aQ6Jf;!s3&bQ6AQ2Wg02C3S6c!~s$C_S6dQ!s3&D?S6eQ24!s3%]S6f!s3'E;S6gg02E_S6h!s;'FJS6ig02FiS6jQ6jg02GIS6kg02GiS6lQ24g02HTS6m!}H,ng02I7S6oQ!s<%!}J%pO4g02I^S6qO7g02J>Q!t6&Q6kO2S6rg02J`f0!v3$Q2BQ2[O2S6s!#Cx$g02KRf0f2O2Q2[O3dg02L>Q24Q26f1O3O4S6ti294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;Q63f0i2<7__arith!s<$<i2=7__sat85!s7$=i2>!s7&3!s7$>i2?!s7&1!s7$?i2@!s7%79!s7$@i2A!s7&7!s7$Ai2B!s7&8!s7$B!sN'C!sp&0!s7$C!sv'D!s=&2!s7$D!tF'E!s=&4!s7$E!tn'F5cstr!si%Fi2G4cstr!s4$GO4O>Q3R!#7o$g02L]S6u!#E+$g02M:S6vQ2U!#7X$MVp,1K!#8<$!#7y$!#8A,O6Q!,'W'26Q26O4S6wO4S6xO3g02NhS6y!sF&6xO3O3Q1!#JE$~!#:A-OES6zQ1;f0O2S6{!}T%6{Q4`O!yS$|p+026f1!,?{%2O2i2H2Hx!}E$H!s+$4Q1<Q6|!&0`-44f1O!&0`,!sQ$11!uZ$OoS6}!#:m_3bQ5vQ60Q61!s2%!#3Z'!{W%~Q64Q!#:T0Q66Q3b!sI$7!vP%O2S70!#:c$Q68O<Q!#::42!#::%71O1S72!#:=+7!s>&3Q6<Q6=Q6?Q6BQ6FQ6GQ6HQ6KQ6LQ6NQ6OQ6QQ6RQ6SQ6TQ6VQ6WQ6XQ6ZQ6[Q6_Q6UQ6`Q6PQ6aQ6JQ!#36&!~|$Q!#3+%Q!#3#%Q!~z&Q6g!}`,iQ!~f$Q6kQ!~\$!~A&!uU%4Q6oQ6nO4Q6qO7Q6rQ6!|x%!{|%:!s+$;Q6~f!zi%<!z~%!{C%!{`%!{}%!s+$A!s+$B!s8-C!sJ-D!s\-E!sn-F!s+$GO4!wv&5vQ3aQ5xO1S7!#=4%62Q1K!,9b$7!u-$7!x-9!wr'Q75Q7!x7'!sX%8O<Q72Q!wW~!wW]nQ!#6x'!t{%9!wWC77!wW~!wW+O@g02QMS7:Q!#3z$3bg02RZ!#3z?S7;Q6wO4S7<!s\&5vQ!s:&O2Q!~7e!'F_&!~<+!'PN&2S7=!#Al&!'G3$O2S7>!~I?70!su+!sY&!#El&!sg,?O<S7@!~[6!&25%S7AO1S7B!~[-A!s>%C!z&~!z&Z!~P&m!uZ2D!z/D>!z/'S7!yB/!~c{!w\'75O2S7F!#KK&3O1!|1&G!xE:!x<27?!~j&78O<S7HQ7BQ!w^~!w^]DQ6oQ!~WFG!wN,I!v^-!~ZvQ7:Q!}z+!wV+!~#'S7Jg02T3S7K!#Qh%5Q!#Zh,4!#Ed$UGS7L!s8,!%6M%5yO2S7MO2f;!#7J&!sK53BQ1uQ40!#ZX$7NO2S7OO2S7PO2O2O8Q27Q6d!+;b$7QQ7Q!#bI%1>Q7QO1S7Rg02UgS7S!tn&6Q1PQ5qO1S7TQ5oO4g02VmS7UQ7Qf0O2S7!,D5%24g02WOS7Wf0O1!tj,5O1Q7MO2O3O2i2I2bspB012IO2p+042!#e-&!t:$p+0!%tY&!#U%'7Q1tQ5R!%l60!#pX$1O1S7XO2S7YQ5xQ6zQ1;!#d@$49Q2a!uh$5!ssE2Q1cO1S7ZO1S7[O1S7\!t%%]O2S7^!t%6g!t%K1!%j:%!t{'_O2S7`!sx5!,Du$76!,Dh$7!u1E4^!sw%bO2S7c!sw;1KQ2;O!,Ef%7d!u+M1iO1S7!,XW'S7fO2S7g!t66p!w+N!s{$!%mB$7i!s,%jO2S7k!w%6j!s~J!+Z}+S7lO2S7m!ts6!xyLx!ss,nO2S7o!th6l!ssG!%s\&S7pO2S7q!tc6s!tcJ2k!so%r!s,%sO2S7t!sv6z!u[K_!u[,uO2S7v!yU>3!yU,w!t-G5rO1S7!ve$S7yO2S7z!t+>7!,N0&S7{!t+&!t%72LO1S7|O2S7}!st?e!st+~!st%O2!s$7!#tPW4!%6~%4!%6~A4!%6~'80!#tPy4!%6~E4!%6~;4!%6~04!%6~180!#tP94!%6~980!#tPE4!%6~c!y,'9Q!#8;4;!#8;8:Q!#7c4<!#7c8:Q!#7<4<Q7!s|:c!sQ6d!sQ9!#613<!#618:Q!#5\4<!#5\8:Q!#5:4<!#5:8:Q!#4p4<!#4p8:Q!#4S4<!#4S8:Q!#4-4<!#4-8:Q!#3d4<Q!#3Q7:Q!#314<Q!~v5:Q!~c5<Q!~PB!t7/;!y,6=!y,9;!y,6=!y,9;!y,6=!y,9;!y,6=!y,9;!y,6=!y,9;!y,6=!y,9;!y,6=!y,9;!y,6=!y,9;!y,6=!y,9;!y,6=!y,9;!y,6=!y,6;!y,6=!y,@!#8UX!%CK%4!%CKA4!%CK'81!#8Uz!%CKE4!%CK;4!%CK04!%CK181!#8U:!%CK981!#8UFD!#8Uj=!}{6?!}{9>!}{6@!}{9>!}{6@!}{9>!}{6@!}{9>!}{6@!}{9>!}{6@!}{9>!}{6@!}{9>!}{6@!}{9>!}{6@!}{9>!}{6@!}{9>!}{6@!}{6>!}{6@!}{A!t5/?!xX6A!xX9?!xX6A!xX9?!xX6A!xX9?!xX6A!xX9?!xX6A!xX9?!xX6A!xX9?!xX6A!xX9?!xX6A!xX9?!xX6A!xX9?!xX6A!xX6?!xX6A!xX>!#7SX!%Nn%4!%NnA4!%Nn'82!#7Sz!%NnE4!%Nn;4!%Nn04!%Nn182!#7S:!%Nn982!#7SFH!#7SjA!}N6C!}N9B!}N6D!}N9B!}N6D!}N9B!}N6D!}N9B!}N6D!}N9B!}N6D!}N9B!}N6D!}N9B!}N6D!}N9B!}N6D!}N9B!}N6D!}N6B!}N6D!}N?!t3/C!x'6E!x'9C!x'6E!x'9C!x'6E!x'9C!x'6E!x'9C!x'6E!x'9C!x'6E!x'9C!x'6E!x'9C!x'6E!x'9C!x'6E!x'6C!x'6E!x'<!#6QX!%Y7%4!%Y7A4!%Y7'83!#6Qz!%Y7E4!%Y7;4!%Y704!%Y7183!#6Q:!%Y7983!#6QFL!#6QjE!|y6G!|y9F!|y6H!|y9F!|y6H!|y9F!|y6H!|y9F!|y6H!|y9F!|y6H!|y9F!|y6H!|y9F!|y6H!|y9F!|y6H!|y6F!|y6H!|y=!t1/G!wV6I!wV9G!wV6I!wV9G!wV6I!wV9G!wV6I!wV9G!wV6I!wV9G!wV6I!wV9G!wV6I!wV9G!wV6I!wV6G!wV6I!wV:!#5OX!%bV%4!%bVA4!%bV'84!#5Oz!%bVE4!%bV;4!%bV04!%bV184!#5O:!%bV984!#5OFP!#5OjI!|L6K!|L9J!|L6L!|L9J!|L6L!|L9J!|L6L!|L9J!|L6L!|L9J!|L6L!|L9J!|L6L!|L9J!|L6L!|L6J!|L6L!|L;!t//K!w%6M!w%9K!w%6M!w%9K!w%6M!w%9K!w%6M!w%9K!w%6M!w%9K!w%6M!w%9K!w%6M!w%6K!w%6M!w%8!#4MXR!#4M%O!#4MAN!#4M'5!#4MzN!#4MEQ!#4M;P!#4M0N!#4M15!#4M:O!#4M95!#4MFT!#4MjM!{w6O!{w9N!{w6P!{w9N!{w6P!{w9N!{w6P!{w9N!{w6P!{w9N!{w6P!{w9N!{w6P!{w6N!{w6P!{w9!t,/O!vT6Q!vT9O!vT6Q!vT9O!vT6Q!vT9O!vT6Q!vT9O!vT6Q!vT9O!vT6Q!vT6O!vT6Q!vT6!#3KXV!#3K%S!#3KAR!#3K'6!#3KzR!#3KEU!#3K;T!#3K0R!#3K16!#3K:S!#3K96!#3KFX!#3KjQ!{J6S!{J9R!{J6T!{J9R!{J6T!{J9R!{J6T!{J9R!{J6T!{J9R!{J6T!{J6R!{J6T!{J7!t'/S!v#6U!v#9S!v#6U!v#9S!v#6U!v#9S!v#6U!v#9S!v#6U!v#6S!v#6U!v#4!~IYZ!~I&W!~IBV!~I+7!~I{V!~IFY!~I<X!~I1V!~I27!~I;W!~I:7!~IG\!~IkU!zu6W!zu9V!zu6X!zu9V!zu6X!zu9V!zu6X!zu9V!zu6X!zu6V!zu6X!zu5!t%/W!uR6Y!uR9W!uR6Y!uR9W!uR6Y!uR9W!uR6Y!uR6W!uR6Y!uR2!}GY^!}G&[!}GBZ!}G+8!}G{Z!}GF]!}G<\!}G1Z!}G28!}G;[!}G:8!}GG`!}GkY!zH6[!zH9Z!zH6\!zH9Z!zH6\!zH9Z!zH6\!zH6Z!zH6\!zH3!t#/[!t}6]!t}9[!t}6]!t}9[!t}6]!t}6[!t}6]!t}0!|EYb!|E&_!|EB^!|E+!'rhz4^!|EFa!|E<`!|E1^!|E2!'rh:4_!|E:!'rhF4d!|Ek]!ys6_!ys9^!ys6`!ys9^!ys6`!ys6^!ys6`!ys1!s}/_!tP6a!tP9_!tP6a!tP6_!tP6a!tP-!{CYf!{C&c!{CBb!{C+:!{C{b!{CFe!{C<d!{C1b!{C2:!{C;c!{C::!{CGh!{Cka!yF6c!yF9b!yF6d!yF6b!yF6d!yF/!s{/c!s{6e!s{6c!s{6e!s{+!zAYj!zA&g!zABf!zA+;!zA{f!zAFi!zA<h!zA1f!zA2;!zA;g!zA:;!zAGl!zAke!xq6g!xq6f!xq6h!xq+p!z8$1F!uN&!y{0hQ1tQ1\!$aq0;O1S8<O1S8=O1O1S8>O2S8?Q5x!%A7+5!sm;7iO1S8@O2S8A!sX$tQ1{Q5}!%7d$8BQ1gO2S8C!sh:4_O2S8DQ5xQ5}!uZ/!t1/\O1S8EO2S8FQ5x!y7+!#?7]!+EX%4!+EXA4!+EX'8!&`pz4!+EXE4!+EX;4!+EX04!+EX18!&`p:4!+EX98!&`pF51!{WkjQ!y}@kQ!yj%!yT4kQ!yI7kQ!y67!s^/l!sw;l!sw8l!sw5!z,X5!+Dx%5!+DxA4!+Dx'8!&bmz4!+DxE5!+Dx;5!+Dx04!+Dx18!&bm:5!+Dx98!&bmF55!z,kn!xm;o!xm8o!xm6!s\-50!s\750!s\3!yIY7!yI&4!yIA53!yI+I!yIz53!yIF6!yI<5!yI053!yI2I!yI;4!yI:I!yIG9!yIj52!xR83!xR3g02XLS8J!%$o$XjS8KQ5y!u@&!+@?$24!u8$4f0!uW-3!tB$7g02Z8!sW0!%5&45!%5&&8LO1S8M!%5&+8L!s>%N!%5&~!%5&d5yO2S8O!%0UB!%8t$5yO2!%<6~!%<6$S8PQ8MQ!vX,!%UJ$YQ5yQ1!%7%'8QO2!%Rc+!s4$!%:i%|Q1W!s7$S8RO!%Rn&8S!zX&!%Rk-8Q!%Rk2!%Rh/!se,!zk$8!x2qf>!%R0$8TQ8SQ24!xB3g02[LS8UQ2!/J=$8VQ!%R%+[jS8W!xQ7g02\NS8X!xm9!y+>g02]2!s-&US8YQ!%Fx'1WO2S8ZQ10!%14$3S8[O2g02^8S8\g02^_S8]!sP$3O2S8^!yc+!zC?8^Q6oQ8[!sS&S8_O7S8`Q3UQ6jO1Q8`O8!zM;i2J4__x1!wz$J!tH$GQ2~Q34f0!xv$f0Q3!tZ$a!#5,$!sB%!'s8$f!-cb&!xI-J!~^+FO!#e:%!%QM$<i2K!%QG%!%RE$K!zn-!{^fi2L!t,&6!s7$L!t3-!%=y+!#4f$!%6V&53!%6V%S8bO2S8cg02_BQ5yQ8b!sH-8PQ8!v:$8b!#5=-!sl+4!%7D'!#5E$!%9P%8bO2Q7LQ8b!sD$g02`W!tF0!}R1!{x;>!%:V'8d!}],5y!}]+!u7%e!}U'!&2R%S8g!}X05y!%]E38h!}[0!sn%i!}^/S8j!}IQ8f!}I$JQ8T!#6[Eg02a8S8k!|qTQ!|d%!|Y&9!|Y%lg02a\S8mQ74!{r&O6!#7-;!x4$Q7MQ26O3S8ng02bCS8o!uu%!#7B/!zhr!s+$!z]73O6O5O6!ti&8c!#<N,3g02b`!#AJ%4!#AJ%g02cBS8p!sW&!sC03!#Ay+!sU'O2!s:,5!s:&Q2BQ!sg26!sg+!#C^V?!#C^%<!#C^7f!$J,z5;!#CKE>!#CK;=!#CK0!/aL0f!$J+:5!/`|8f!$J'F5A!#CI_1!wy07!wy&S8qg02ceS8rg02dFS8sg02eTS8t!#C`%9g02f`S8u!u5$g02gjS8v!sp$SQ24p,1S!s0%Q1\!s9'!vv%!s='!%xO'!#<X$!%yU%5!+Pf$8w!s>&!#5r'8!#5r%!sV'D!s;'2W!~:$!/`e+O3!{L$hGS8!%a[$iTS8yg02j]S8zO4S8{O3S8|g02kgS8}g02m5S8~g02nCS90g02oQS91!%|j/!s%e75O1S92O1S93O1S94O1S9!s:$6O1S97O1S98O1S99O1S9:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AO1S9BO1S9CO1S9DO1S9EO1S9FO1S9GO1S9HO1S9IO1S9JO1S9KO1S9Lg030_S9MQ5yO1O2S9N!%qt$9OQ1g!t{$bO1Q9MQ26O1O4S9PQ2SQ8sg031mS9QQ2[g033;S9R!sL'!sT/!xf$8sQ8}Q9LQ5yQ5oQ!vk%!tN%TO1S9UO4S9V!sP&9QQ2`Q9RQ9U!so/W!tE+3mS9Xg035;S9YQ8~Q90Q91Q!uU%ZQ9MQ5!+50$9[!uA&\Q1gQ1!'^1$!/x]$9]O3S9^Q9Y!sa$!v3$_Q1KQ8!vz$`Q8>O3S9aO2S9b!u9-\!v3:c!u3'!uf'9X!t&$ZQ5sQ1KQ7xO1S9dO3S9eQ!s}%f!s}-ZQ5p!v8-!v3$gO1S9hO4S9i!sz0!ug&!u_%!+8l$9j!u_&kQ1gQ!uR%l!t5&m!sc-lQ9eO2S9n!tI-k!uH:o!uH3!tv&sQ5x!tv'!tq$pO1S9qO4S9r!x0-[!x0$q!sx/sQ2WQ8sO1O3S9tO3S9uO3S9vO3S9wO3S9xO3S9yO3S9zO3S9{O3S9|O3S9}O3S9~O3S:0O3S:1O3S:2g036GS:3!#41&!#3J+4_Q5zp+01C!#Ov5!+]V%S:4O1S:5!#Ov+:4!s>%6!#ApA8dQ8gQ8hQ!#@S<g037cS:7!#4[%D!#D=&:8!%w-&!s>'O2Q8i!#A_&L!#Fa+!sV&9O2S::!#7s'000S:;!#AY$f3!#Kd$:<Q6Uf6!s3&=Q6Pf9!s3&>Q8ff<!s3&?Q6Jf?!s3&@Q6Ap-0Q!#LC4Q!#L4+Q!#L/8Q!#L&UQ74Q8\Q!#K@'S:Ag038TS:B!s[7f3O6S:CO7S:D!#K6':A!#K6<!#K-$i2M4__p!#K<$MS:E!uY&!#J~$26f0O2S:Ff!xU$!s:'!s3$H!#K1-!s+$MS:If0Q4a!&0E++02YO!%v}$<i2N!#J5%!%vJ$N!#B\,E!#C$,!#C:$!#CRd!t-%!#CX%Q:5Q!zegQ:8Q!ye'Q!y^$Q!yW$Q!yP$Q!yI$Q!yB$!#Wul4_O2S:J!#WuH4_!#Wu1!w,~!w,C!#X2$KQ7[O1S:KO2S:L!#MN+:K!#X,1!sH%MO!&&M0:N!#MS/:K!#MS3:O!#MS/!sh0!sF$P!#O,0!xl-!x`H7!#3j3Q!#4B/F!#4B9H!sV+R!uJ3SQ6Y!#ti':T!#PX&}!&,O-8B!s\3U!z6%p-0!s%%Q!%}m%!#YZ2398S:VQ24Q!#Y`$2O2S:Wf!zA+O4S:X!#4aAg039VS:Y!#4}N!#4H94O6S:Z!#ZGA3::S:[!u&$^Q:JO3S:\Q8\!#ZM&gO2S:]!#PZ&7!tPR5O6S:^!}$A!t=%!#R+-4|O1O3S:_!tE+O7!#Zi+!#879!#SHV!#\V$!0?H%2S:`Q!#S@0S:a!tFD!#9W[:`!#9W'b!v^;6O6S:cO7S:d!tW+!vkR7[!vk%e!uL'8O8!#:;DO4__x!#N&$O!#:A$i2P4__p!s:%Pi2Q4__p!#[4$Q!|#2g03:]S:fQ1Gf!+SY%f0!#6L%g!0<8$2Q1Gf3Q2~Q:gQ4!$$e$2!#\E%2!#T&$!#W-&S:h!#;\+3O2S:if6O2S:j!t%&3!t%$Q!#4o2!#;m3O!#;s$!s+$P!s+$Qf0Q3!+c-+5JO1O1S:k!#`~$:l!t/$!%hK1!s%D1!s%R!se2!+BM$!s$$S:m!s3,!s$YS:!&I>+O2S:oQ4\Q:k!#>g/2p+04_p+04eO!#>`$<i2R8__sat14!&7;$Ri2S!s8'!#b;$Si2T!s8'!#cT$Ti2U!s8'!sn%Ui2V!s8'!y}%Vi2W!s8&5!#;s$Wi2X!s8'!&8,$Xi2Y!s8'!#dg$Yi2Z!s8'!#@c$Zi2[!s8'!&7C$[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8'!u&%_i2`!s8'!u&%`!s+$!#@^~!#@^A!#Fw@!#4/U8^Q8\Q!#8D'8OO3S:p!#4='q!#3jApQ6oQ:\!#8c+!#3S?Q!#FT&f0!~g%5yO2S:rO2S:sQ31Q:rQ:g!#jb%!#j\$!&Mk+S:!s~%!#B1~!#B19O:Q27Q!%z{-7RQ!%zn&5:Q!0Jf%3;7S:uQ!#\=$=Q!#\8g9!uq%vQ!#\819!#\869!#\8:Q8xO3Q8yQ8zO4S:wQ9OO2!0L7%!#SL&O4Q!%|g+Q!%|b%:uQ:w!#Rl'2O3S:x!#__%IO2eQ!#_1+Q8{Q9PO4eS:yQ8rQ8sQ8|Q9SQ:1Q7!+s+&:u!sM$!su'S:zQ:zO3!sn4S!sn${!sn-VQ:0Q!&$q&59Q!&Z-$8wQ8wf}!#nO&wQ!#nO&Q:vf0!#n@'!}_~!}_X!}HDm!#Q&+!|`AS:|!uj+f0!ui%1!s>$}f0!y\,L!y\%~O!#6U$!#K\~!#K\:7LQ8wQ7PO2g03<AS;0!s6%Q60!#=j'Q8wO2S;1Q31!sS'S;!#hK%!s<+!&,l-3DO2S;3O2S;4O2S;5!t+%dS;6Q;1Q;2!s+$5g03=MS;7!s4$1Q67p-0Q;!{6$Q6!#I6$4Q31!vb$!vv$!s4&!#@O$>3S;8Q31!&G<%1i2a1y!sM$!&Uw$4S;9!zH%!#uA&wO2Q7PQ;!sd$QS;:!t1&!s%/1|!t=/!s19!sJ$Q24!s~%g03?7S;;!tg+?ZS;<Q1|!tg&4O2i2b1m!sc$bi2c1n!s1$cS;=Q1WQ1W!&;Z&WO2S;>Q7OQ;3Q!tl83B!tlE!sJ$!tl+Q!tg'Q;<Q3B!tb,!t]%!tX'?Q1uQ1uQ69Q7NQ3Dg03@>S;@!&8Q%!s%%40Q40!tD:65!t>&40f0O!#l|&4S;AQ5oQ3D!sD&!y0%BO<S;COBOBO<O6!~fa>Q1WQ;3!$+L-!s4$!#SE$;4!$+A';D!s/%!#S:/;3!$+A?!se,!$+A&!#3}-QQ:S!#3}2;DQ:>Q6PQ:?Q8fQ:@Q6JfB!#^g$;E!#>kE!#L3O:AQ8_!#N9-!sM<!$&{Fl!#O4+8!#>pG:FQ!$&Q&:H!$&J$7M!$&J6!#5G&OO1O1S;Fp+04j!$&R+d!#^<$9!#EF$d!#4U,!#5]}i2e!#_[%!uW%e!s+$!tK%!&==+3O6!&;R$!#?MA!#=%&LO2Q5yO2O1Q5o!#=R>UO2O3!#=J=VO4eS;G!#<Z,WQ9~p!%;g$3!#=O0UO2Q:zO3O1!sm4W!sm$H!sm-bQ9}g03@cS;IQ5q!&\{$;J!s{,1u!#wN$;KO1S;L!s<&5qQ1t!#8-%1{!s_,M!$+n$!s6+N!#y#+S;Og03ADS;P!sF,Q!#]o&!s4$R!#9[+;N!}l%;N!sB$!}n,Sg03AkS;T!sk,UQ31!tv&2S;VQ!,&N$1u!sk%2~Q;N!$#4%!sk'Wg03BRS;X!sk,YQ;K!uS&;!$&@$!sS'Zg03C8S;[!sS,\!sS-NQ5q!sS,]!sd$!s=$24Q;I!#D8%?!#]y&;^Q23Q8nO1S;_!#{X&!sI$@O1!vr&7MQ1{!s<-!|T%!#E,+!s:'S;`!v}/aQ;P!sH4bQ8!,%:+!si,A!sG+c!w-&c!}c0S;dQ;T!sS4eQ31!$,W%2S;f!w0&7M!t#,B!sR+g!wB&g!wB2hQ;X!sS4iQ8n!z/'!uq'C!#Gd'!wS-jQ;[!sF2S;k!sd,!tW+!#p#';l!s8,!sn,m!t6,!sP,n!sh0E!s>+oQ24f5Q67Q6\Q!&hP$!wZ&8eeO1S;p!#5V%31f0!sA&S;qf=!sY0!{-%Q;R!sY$r!#Xs+8O2S;sQ31f8!sK&S;t!#se5!-u\$2S;uO1S;v!xB&40Q;u!s>%w!#;}5!#GYE!#[U'!s%5Q!#?\424Q2SQ6cg03C^S;xg03DJS;y!#@}$E3S;zQ24Q94O2S;{Q!s?+\S;|!s1%FE!s-&f!#`X&;}Q!s\&3O2S;~O3S<0!sa+GDS<1!s1&mS<!$HG$uO2S<3!s]'2O2S<4O3!sZ%Q!sU$Q!sP&KQ1!&WW$<5!sU&5wO2S<6O3S<7!sX1!sw'5oO2S<8O3S<9!sB33bO2S<:O3S<;O3S<<!$+9+3HVS<=O2S<>!vC%Q!s/+;x!t8&!t/&!u6$?!tL'8!s='nO2S<@O3O3Q!so%A!sf4~!s/'|!s+$}Q!uo-!sl&vO2S<B!uQ3<@O3Q!t}%S<C!t2-D!t{'!s/+A!u53!s/?A!se4!snF!uF,!y:&Q<0Q!td0E!sk4!t7G!vN5!v1$75O2S<F!vE1xO2S<G!tM'@Q<8!#T8%<=!#Tc$6cQ!tUb<E!#Cf&!#UC0!s$US<H!#DQ'!#ns$!s+5!#nv%f7!#o7%6O2S<IO4f7!#o9+f2!sY0!sO%4O2S<J!sM07!sz:7O2S<KO4O4O4S<Lf1!sN23!t,6!wC$M!t,2!#ps+<N!ss%O!#~]}]!s2$ZO2S<P!#^x&<Q!#l7:9O6S<RO7S<S!#mhC!#oGl6p!#o72<T!#m^I!#aR$!#p/$nO2S<U!$TR&pO2S<VO3S<WQ8m!sP%g03IBS<X!tC'^O3Q<PO3S<Y!#n5'S<Z!uqC!#uL9!txEg03IeS<!u'$:`!u-&2;O2S<\O3S<]Q!s-%^Q8\Q<U!#Y\'!uyE!un+4SO2S<_O3S<`!sl$!#uk+S<a!uPw!t|%!wJ&xO2S<b!u/Ob!#wt$<c!t|4d!t|Z!#xJP:O6S<e!uYB!tk$!#yV'S<fO7S<g!}NX!wm%:!zk$h!uj$!vM'S<i!ts;;O6S<j!v5%k!v5~!v5,<O6S<l!v5B`!v52mO7S<n!v5X!v&&!{ZI!tG&!#|g&S<oO7S<p!#|mD!v9h=O6S<q!{{G!v9-r!$#{<!v6G!so,s!te;>O6S<tO7S<u!v#E!zaF1[O2S<vQ6oQ<!#pS&S<w!$#PY!u-=?O6S<xO7S<y!$%t}!1;5%2S<z!#9c3{!$%t|<z!vX+|!uw;@O6S<}O7S<~!$<H+!#9YZQ8^!x-&9]O2O3S=0!#vC+!#9p'<vO3S=1!sP'`O2S=!sS$3!t}'=4!t};AO6S=5!$'$&!s$/S=6!$';D!s+$Oi2f4__x!#ok$fi2g4__x4!s4$gi2h4__x5!s4$hi2i4__x6!s4$ii2j4__x7!s4$j!s+$!116$P!s+$Qi2k4__p!sp%ki2l4__p!sp%li2m4__p!sp%mi2n4__p!sp%ni2o4__p8!s4$oi2p4__p9!s4$p!#P6S!#R@'6O2S=7f7O2S=8Q;K!$+[+=9!#UM&tf6Q5pO2!#\G'f2O2S=:f8O2S=;!#Ti'=<Q:f!$+y$Q1Yf3f5O2S==f5O2f6O!$->&6!#>?$=>Q==O2O2!sZ0!#G?$=?f6O2f8!sZ+8!$-r$=@Q=?!sZ'1Gf<!sE&9!sE&A!$5|$=BO2S=C!u[&:nf9O2S=Df=!sa-?!sa,!t\$E!$/t%S=FQ1GQ=DQ2~Q=EQ4~O2S=G!s`-A!t|,7!t$%Hf9!#x]&!$he&:nQ=HO2S=IfB!s=$31Q1[f:O2S=J!sJ,1Yf9f;O2O2fE!$1+';!$1+1=K!wu,<O2f!s~$L!vU+f;!|V$S=M!td&<!#5n$=N!|D&OO2fJ!$1H9!s+DS=!+\&4!$1{-f!s+$g!s+$h!s+$i!s+$j!$2A4!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!,h3$8?Q1tf!wY,Q!$2z/SO1O1S=R!$2z$=SQ50!wY&!,1Z&!w|&!$?;&3vO2S=UQ!,g+$4`!sE&VQ4\Q31fD!#WY$=Wf!/W\-1Sp,1KQ=R!$`B$Ef;fJp!/3:&Qp+02;p+02Op+02Sp+02Wp+02Xp+04hp+04nOKS=XpB!#jX$q6!#jX$!s6$qi2r!#iI$1!#jh$ri2s!s7&!#yX$si2t!s7&!#kC$ti2u!s7&!$1,$ui2v!s7&!$1+$vi2w!s7&!$1'$wi2x!s7&!$1&$x!#jQ-i2y2H!tL%yi2z2H!s[%zi2{2!'B-%{i2|2q!s2%|i2}2H!$1N$}i2~2H!$1l$~i302H!t-$3!sP%zi312H!tb$3!uC%0i321q!s7$2i332H!u8$33i342H!uU$34i352H!sU$3!tW%yi361H!s7$6!#3$+!#jf%\O2S=Y!{]$!s<-!~a$Z!{[&[!#3B&Q=ZQ8>O2S=\!s4$Y!yl&O2S=]!#kM3bO4S=^e!#kM,cQ9|Q!$V-+p,1SQ4SQ5qp+01W!$%R~!$%R9:EQ!$Ps$U!zc$+02m!$Pn&!s+$!$#~~!$#~3S=_!$Pf~!$Pf|<!#Hh&!$P[BS!$P[~!$P[BS=`!v}0:LQ:NQ:OQ!$O7bQQ:SQ:TQ!$MgIQ!$MCC!#K~RZ!#DWI<_O3S=a!#Kq0=b!$Ln=!$LSA!sr&!$L@N!$KBD!$J3J!tK&!$IxN!#Ec$!#Du4!wx3!$I[3SO2S=c!$I[2=c!$I[+:hQ!$I1-!sW$d!$I4Z!$Hr$:np!,|`$=eQ4QQ:k!#4R&F!$FY4!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!#<4$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!$DU/S=f!$DX~!$DX~!$DX><VO3S=g!{x+h!z7BgQ6oQ=a!{\+!$DXRpO2S=iO2S=jQ31Q=iQ=cO!$DX,!xe$!$:}~!$:}?!$DPG!$'X&\!$BZ;!$B;?cO4eS=k!$B;/9{Q!$A]/fQ9z!z+1!#7K^!z+$!#7K6!#OOH!#r':6!#v+&!'OV'=lO!#r;'=m!s`&!s/~!s/J!#qTH!#q17!#oY&!#p`0<Jf5!#oO,!s2-O4!#p<;!s6'5!sk'M!s_/S=n!#q#%=o!#;iY!#`4E!%<'I!#9U$!#hp-=p!#jn~Q24Q1qO2S=q!tnH!#4l$=q!#jn$=r!t|4s!#dL~!#dL'7O6S=t!viBr!#?Y1u!#dL_!v?+S=v!te;8O6S=w!#?wG!u|P<RQ!#Ag>!u4F!$w$+=xQ<e!tqvjQ!#hM><sQ<l!tDG!#fz^<!uV$y!#e?|!xr-zQ<t!$jhE!{<:AQ<x!v&F!#gZC!#fKqdO2S={O3S=|!ue$3!~rO!#fg&!#TY$}O3!#@|/!#{w%sO2S=~O3S>0!#3;+>1!#fe4!#G}Of!s+$g!s+$h!#H75B012k!s+$l!s+$!$OH$!$OC$o!s+$pi375__p10pB0137!#=?P!#d--1f3O2S>2f3O2f0!#Wj$=cQ>2!#dX32f4O2S>3f4O2f5!#dX'5!#d9$>4Q>3!#c;,7Q!#eS'_!#c24f6O2S>5f8!sX-:!tI$d!sQ43O2!#c8$!sN&=!ta,5f7O2S>6f7!#d=5>6O2f>!#d:,8!sD%=IfA!sN+26f;O2fC!$Vr%sfEO2S>7Q=KQ!#cx1dO2Q=O!#['+N!yP$!sC%5!&2:$!#cxY!#cuQ!#ciSpB1137!$oV1HO1O1S>!1=#$S>9Q4UQ4aQ50Q=TQ=UQ2~Q4T!#c>$>:Q4QQ!#cD$!#c5,KQ>8!%D}&Sp!0:D&Fp+020p+02Dp+02Hp+02Lp+02Mp+02Up+02ip+04]p+04cOJ!|1$!#NXv!$k{'!#`Y1ZO2S>!x>%S><Q!#`F&!#`;$>!x:%S>=O2O2S>>!#Hc3fO4S>?!#`>-iQ9yfs!#J,M!tP$@Q5p!$O3Eh!$O3AiO4eS>A!t]-mQ9xQ;IQ5t!#h4$>BQ!$N%+tQ!$N%/!sI'C!$N%%!s6'D!$J&,>EQ;P!sA,FQ!$Mq->D!|l%>D!$Mq0>GQ;T!s[,HQ!$Ma-!s[$2~Q>D!$IE0>IQ;X!s[,J!$M/+>C!$I/->KQ;[!sN,L!sN-DQ5t!sN,M!s_$!s=$24Q;^Q;aQ;bQ;dQ;eQ;hQ;iQ;jQ;kQ;mQ!$I#$;o!s+$pQ;qQ;rQ;tQ;vQ!$G2~!$G2/!$=+,!$:^D!$9D[!$8VP<UQ!#;G$NQ8mQ!$7z->O!sn+!#{&L!#;F9i!s+$!#zZ5!s+$!#;RA!w-T=8Q!#yb1sO2Q!#yN,>PQ!#t4~!#t44Q!#qo&!s+$q!s+$!+2t$s!s+$!vt%u!s+$v!s+$w!s+$!#pp/!s+$y!s+$z!s+${!s+$|!s+$}!s+$~p!#pF,p!#p@,!s2$!#p%$!#p;$!#p^$5!sz,!#o|5kO2S>Q!#x[$>R!#6I2Q!#{b$>S!#6I$T!#4j3mO4S>U!#6I-nQ9wQ>BQ>EQ>FQ>GQ>HQ>IQ>JQ>KQ>LQ!~0~!~0`!y}9!#X^2!$Pm$5O2S>V!$Kn+!s/&7!$Mr+=lO3S>W!#Vk%<=O2S>X!st&!s/+!s}+!$NZ+?Q<8O3S>Y!s\+Z!tR4!#Z2&!$O`'<7Q<;!t90[!t9'!s/+Z!tK3!s/?Z!se4!sn~!snv!$Mxh!#7oM!#P/:Q!#S/APQ6oQ6p!#K^,\!#8`~!#8`':`!#8`%]!#8`3^!#[Bv!$6e-<U!$ID$>_!s-&!$@C$`!#O_M:`!#rA$>aQ8\Q>!#qM+S>b!u5w!tq%!$I6I!$G;$!tc0c!#Z:s<f!#XG=i!#Yez!vCA!#vn1>d!#\,_!%AV+>e!#ZgI!uFRq!xcG!uF-f!uF`!y#+S>gQ<t!#]/~Q>gQ<xO7S>h!#[6~!#[6G!$BE$>]!~<Q={!#Zj1:]O3S>i!|b-j!#Z_s!#F?Z!#?7O1GQ=7Q31f!$lo'!#FE-3!#Qq%k!#FH,!#Z_/6f5O2S>lf5O2f3!#C2%dQ>l!#[137!#Z>$m!s,%n!$@f&=@Q>m!#Z$,;Q=B!#YJ%Df<!s?->!sT$>!#Z1,>5f!$A>-!$?y,:f9O2S>o!$?y7>oO2!$?v%!$?l1<f;O2S>pO2S>qfEO2!#ZQ/=MQ1tf<!#Z7%!t;%f<!#Zc$1tf;!$6Q'!#Z8O!#ZPZ!#J9Yf0Q!$>j$!#Z0$!#Y},!$>6/!%ww&=Rp,1S!$>6V!#Y{-!#KB~!#KBd>RQ>!/Pa%><Q!#Jy&r!#Jy3nO4S>s!#Jy-oQ9v!$;\6t!$;\$=_Q=`Q!$'@~!$'@~!$'@7!#i%'S>!#t%A>0!$'2asO2S>uO2S>vQ31Q>u!$'2~!$'2~Q9k!$'2XoO4eS>w!$'20u!$'20rQ9t!%Ei/tQ!+z#&!%}j$!s0'f~!%Ew%!sB-!%E~&!%I/'!%F,~!%F,C:|Q!%D_$!t\$LO1!%DW~!%DWD!vF,!+Ja2xO1S>xO2S>yO2S>zO2Q;0!sV->z!%D~/!s?+O2S>{Q31!sQ0O2S>|!#:n%!sC2!tF/!#bu$}O2S>~O2S?0O2Q;6Q>{Q>|Q>{Q?0Q;7!s5${!%E1%>{!%E1A;9!y>7!+c7&!u',Q>zQ>~Q!%Do^!%D&';>Q>yQ>}!%Cw_!%CF->xQ1uQ!%CAM;!&a&$uQ69O<S?1!%Bvh!{W-!%C&$>}!%C&->!+uX+>!+uX+?!s/&!%C&/>}!%C&?>!+uR1!%Bv2?2!|n$U!%Bv4Q!%Bow!#9&B6o!&=o0eO1O3S?!$cE'?4!%CWk!t5+;O3S?5!#9o'!%CeL!&GB$6O2S?6O!%Co/!-f8+:O1S?7O2S?8O!%D&5!|E$O!&GN$eO!%Cz%!s+$!%Co~!%Co,!s+$!%Cda>@!#Fc$1Q5x!#sO>q!#sOArO4eS?9!#:M,!&-F'f!%Z+1q!%C[%S?:!sm4sO4eg03JHS?;!so%O2S?<O6!s$?g03JiS?=!sp/!&01%PQ:2O3O4S?>eQ?>g03L6S??!t%$!tH':Q:wO3S?@!s['s!s/'!&0x'!&3u'!&1e'!&2:&!&2W+!&3E'f!s\4!&4e'!&5:&!&6e&Q!&75+!sS+P!vV'!#aV>S?AO3S?Bf0O4Q!up+:Q:wQ?BO4S?CeQ?Cg03MJS?DQ!&@L$!&@I$>Q1OO2S?E!2uG=!sN&TO2S?FQ1VO3S?G!sG6XO2S?HQ1]O3S?I!sG6aO2S?JQ1hO3S?K!sG6pO2S?L!2QU-?M!sM6sO2S?N!2QX$?O!sG6zO2S?P!2Q^$?QQ6DO2S?RO2S?SO2S?!u@$UO2S?VO2p+052Q?DQ?GQ?Vp+04n!s4$IQ?Up+04j!s4$KQ?Tp+04f!s4$MQ?Sp+04^!s4$OQ?Rp+04Z!s4$QQ6Dp!'=Z$N!$AR$!s$'!tw,!w5$Q!%f+'>!%f+h:O1!s;+!%Cs':!%f%6:!%f%H?WQ91Q9JO1S?XO2!y-1?F!u:&?WQ9L!sD4H!sD-_!sD4J!sD-MQ1gO1S?Y!sL4L!sL-Z!sD4N!sD-!&=2&1!%D_$?!sT5P!sT08~Q?Z!,57$?YO2S?[!sW&6!/iO'!s$%S?\eQ?\eg03MeQ?W!wu%2SQ2T!%2M$O3S?]O2S?^!,%]%?]Q1MQ?XO!x>$!s=0SQ9L!s=6!v@$!s=5`Q?Y!s=6oQ9Z!s=6rQ?!s=7yQ?[O4Q2WQ?^!x[3S?_O3S?`eS?aQ?`Q?DQ1GQ4QQ31p,!/U@5!s%~!s%Q!%z,HS?bO1S?c!sPE!s$?S?dO1S?eO2S?f!#>Z$!#IW'1\O2S?gQ31Q1\Q!sJ%hO2S?i!sM&4y!vj$!}t&6!yf$jO2S?k!sG'\!sc$!~/'!si%lO2S?m!t80!~B+!/qS$?nO2S?oQ31Q?nQ1KQ!ua%pO2S?qO2S?r!sd0!~k+;!%O`&?sO2S?t!sg$s!sg$cO1S?uO2S?vO2S?w!tM1D!tJ'2S?x!#Ks+;!u&+yO2S?z!#6h%{O2S?|O2S?}O2S?~O2S@0O2Q?DQ4QQ?f!%Oi5!/t9%S@1O1S@2Q!%Oi'@!s>&3!#QIf!&7/&G!u~'@4!uX'!s>'!&7/7I!sV+5!#`t0S@6!$ntX30!$nt~!$nt@Q@2Q!vnh@4Q!uvI!&Fur:C!#lZAaQ8\Q!#K3+@7O7S@8!#z7H!#Jt$!$HB$!{C$@!+|>&S@:!#lFGM!&G&'f1Q!$FA$36O2S@;O2S@<!#Jx$!t%%=!#fv3Mf0Q4Q!y=~!y=KO4Q?DQ?iQ@0!s/$gQ?h!yQ~!yQ=!#o%0SQ!$-//@!$/7/3fO2S@>Q<:O3S@?!%RP'!$&f&S@@!$^o?!%OJ63O2S@Af3!$^y,3!$^y7!s+0W!sW;!sc1S@B!{jC!#wy@vQ6o!%;I,8O1S@CO2S@!,0[&S@E!#wcY!#yBE<!#um&@DO!$RO':^O7S@F!tDw!%<b%!%@<'@GQ:cO7S@H!~:I!sf&!$m]'vO3S@I!st+J!#waW!#wI%S@K!zk3!$OQ$1O2S@LQ!#sw-1f2O2S@MO!$Q~$@N!#<Z'!s6%Of6O2S@P!#?O&Yf3!%4E$@Q!$tMGf!#r}-S@Rf0Q4UQ50!%1O&!#rG$!#qz&T!#3p$!$tG-!#:/~!#:/~!#:/~!#:/]!#pS$!#:/,SO7S@!$5@I@IQ6oQ!#9|'!#9yV!#]u%O2S@!%s[$Yf1!yg&VQ?e!#]e0!#9}+O!y>'34!#9~~!#9~GkQ?~Q?DQ4yQ?j!yH~!yH:!#CI+{!#IG&p+02U!#CM~!#CM~!#CM~!#CMj!|D%!%^5%zO2!#yI+!#CONn!|Fa!tG$!'/I%62!|8;y!y'~!y'O!|;&mQ?}!|;$\Q?l!|;~!|;D!&fI0\!|<~!|<~!|<~!|<n!&Y%$!#9Z'O7S@W!|7+!#L$Y:g!#9-'XQ!#Ks:\!xR~!xRP!{c&rQ?|!s/$oQ?qp+02e!xk~!xk~!xk2!&:a/!#QxLp!#66+!xpT8a!#5P&?p!#5P9!#Ew$;FO2Q!&:O&!xn~!xnHwQ?{!s/$tQ?!#jv$!$%;$!&t:$@Y!#^W-!/3w%@ZO2S@[Q31Q@Z!s8%\!sJ,3!#H|$]O2Q;P!,h/%3S@^f1n20!'4m&12!s-%0!,w&%381bpB0138i391a!s1$9!t\&@YQ@!-{Z+138!s+$9!'Af'<O1Q7M!#^e5!0RP%S@_O1S@`!#^e,_!s>%a!#^en!&n>'@b!#^e/H!#^e9J!sV+c!#^e2d!%K`~!%K`-!&B}'!%K`;8e!%KX~!%KX@!|&%36!xv,1GQ@[Q@\!z9$!/{P$@^f0!yo=!yj%!ye4\!yeB?uQ@`Q!y6h@bQ!x>~!x>2!#4t%u!#4t'!%Q$A?u!%Q$~!%Q$B!xN'!#48%zQ6D!s/$xQ?y!#Be~!#BeA!#kw'OO!33#$!$--2!#Bu~!#Bu~!#Bu~!#BuL!$4:/!#BHV?6O2!#B=:!#q8-OO1!x&~!x&SO4!$$q8!#<L%g03PAS@e!$$s%?!$$s_?n!s/'s!$$X/;!$$XH@fQ9HO2S@g!$<>$@gQ?eO2!#wv1@eQ@fQ9IO2S@h!sO&h!sO>JO2S@i!sO&iQ62!sO;KO2S@j!sO&j!sx>TO2S@k!sO&k!#CC$!sO8gO2S@l!sO&l!#5v$!sO8pO2S@m!sO&m!tI'!$$u3@neQ@neg03QKQ@f!$$p%65Q24O2S@oQ2V!$A`%9HQ?eO4S@pQ2SQ!s@0I!s@&q!s@4JQ62O4S@r!s@4K!sZ&s!s@4TQ?pO4S@t!s@4gQ?uO4S@u!s@4p!st&vQ2WQ@oO1S@w!$%'1@xO2S@yeS@zQ@yQ1NQ6DeQ6Deg03RZ!zk&@!$0`h!0o0$!$0`1<!$0`6<!{-HQ@wO2S@{eS@|Q@{Q?Dg03SiS@}!$7Z%>!u6&A!u6i=!u67=!u67=!}>J~Q2Vg03U7SA0Q2BQ9YQ!'K{$9]O3SA1Q2`O4SA2O4SA3Q1GQ!uQ-!sc$Q!s^,L!'i2%8<O1SA4O3SA5!sf&6O4SA7!sf?a!sP&8O4SA9!sP?^!sP&:O4SA;!sP?e!sP&<O4SA=!sP?l!sP&>O4SA?!u^B_Q9dQ1KQ7rO1SA@O3SAAQ2[O4SABO4SAC!sfE`Q9dO3SAD!s^&EO4SAF!s^BZQ5p!s^&G!s^&HO4SAI!t>D!$2X-@C!$/q'AJ!'Na$AK!su&LO4SAM!$+d$ANO2SAOO2SAPO2SAQO2SARO2SASO2SATO2SAUO2SAVQ?!-D='!+0P$z!':e$AW!%'k$AXO2SAYQ!$fT$AW!%u@$?8O2SAZ!#Mk5!0}9$2SA[O1SA\!#Mk+A[!s>%]!#@-&!#?z,!#@:-!#MkO!$+z'A^!#Mk/I!#Mk9K!sV&!#Mh1A_Q6Y!uq'!sZ&5zO2SA`!'=X+AW!s\1!#AV$f4Q6^O1Q6Uf7!&k9$AaQ6Pf:!s3&bQ8ff=!s3&cQ6Af@!s3&dQ6J!#u7,!%oL2!#{L4!#|K/2Q:WO4f2!#{R,!s2/!'>\,!#BiC!#{pU!'9c%!$}P$b!'+Z$A!%ma&!#zJB!t$F!$Qd/!4MR&O3SAf!t23:AO8SAgO8!#{h}!$}x':Z!#[|J!s`%!$tI'SAh!#{ROM!y/-!}S&f1!&lS$2SAi!zS+f!s6$!-jG%SAk!zX&1GQAj!$rg&!sd%!$q8&!sQ'l!#GF3O!#bc+!#h7+QAWf7p+02_O!$k|$!#GA$e!#FE,=!#Fi,!#F{$!$SGp!#GG%SAmQ;I!}[$uO2SAn!%F;,z!%F;0!sI'o!%F;%!s6'p!%F;,AqQ;P!sA,r!%F;/Ap!#Cj$Ap!%F;0AsQ;T!s[,t!%F;/!s[$2~QAp!%F;0AuQ;X!s[,v!%Ek+Ao!%F;-AwQ;[!sN,x!sN-pQ5z!sN,y!s_$!s=$2!&ll,!&h0'AzQ!&ld1E!&ld7!&hI&O2Q;o!v9/{!&lR+!&hm'A|!&lR%::Q31Q:9!#6F/SA}!&l8+!'Mp'A~Q!&l,7!$>0'B!%VU%B0!vQ1B1!&l,+!sS,2!&l,5!#_<&!vg/B3!&l,+!#_\'B4!sd,@5!#8u,!s\+5!s|,!#9M'B6!sV$cQ!%>h1!#;>4M!#;>%B7O1SB8!#;>+B7!s>%9!#TF5!#;2;>Q1WQ?7O2SB:!$cG+?7!$cG'?8!vK,;!s/'<!$cJ/?7!'Sb3B=!$cM/!sk,!~Y$8SB>!#<U-!%@b_!&cx'!&gg+6O3SB!&h['BQ<;O3SB!&hU,B!&cV&!s/]!%=:8!#<D1!&b-,!s+/@A!&ar:f7Q!&at%BB!%N<~!%N<GAe!%<L2BC!tAC!%0r9!&YK<!%7=B!&ZB%!%4+'BD!%6I]!&Wk<<qQ<o!%7Ku!${}A!%??/\Q@DO3!s'$SBEQ!%7d/BF!%;w=x!t3A!sr&!va,G!u_G!$?#D!'V][:bQ<}!#@oJ!%7$$!$lO'SBH!%6--SBI!%65~!%65j!%UE17!'Jd$BJ!%5~1!%hQ&!sI$4_O2SBK!&4;,;Q2~QBK!&4;,!%h\-f7!&4=$BL!#Mg$BM!s\%>!s\$L!s\3@Q2~Q>n!t,-A!s8&!sO+!$@W$7O!&M{&7!&M{1BNQ>!%k'&8!#Nn+!#88'!s+>SBO!s;2!$@Y6!%4ph!%hB-ZO1O1SBP!%hB$BQQ!$B{$3vO2SBRQ=UQ!&7'%o!&LW%F!#A\$BSfF!&LW1!%5K&BPfGf=fLp+02Bp+02Vp+02Zp+02^p+04op+055OGSB!%gx$!#FW$!%5;Mi3:!&KZ%7pB213:i3;!s7&8!s7$;!#F=-!s+$!%5]}O!&XW+!%-r%@~Q9OO2SBU!yc'!#Tr$BU!y&,O2SBVeg03VCSBWQ@~QA1O2SBXeQ2Bp-0Q6y!#W2%A2O3g03WNSBY!#WS-6u!sG-SBZO4Q!so%BZO2!+3U,101SB[eQA3eQ?DQA7QAU!s/$`!te&!#K8+4!tk&QA\Q!#V,+!#o5]A^QA_!#o5~Q!'wL,!#S>Fp!$+sV:GQAi!}N4M!$8#4^!#t0~!#t0A!wy_B:QB<QB=Q!#E]0!#[4+!#Z\&SB!#\F&!s>+!#[47M!sV+]!#[71B^!x}3B;!%'3:!y'\!$8@,!#?TE!&#A'A4O2!%Kn$!%%u+!y>O@X!#8J%!|Y-!yM9!$8z0a!yM0!%%_~!%%_G!#4}6LO2SB_!#XV%!#4}&_!u],O2e!#4+%A5O2!#4r46O3Q!#4m:6O3SB`!#4m+`!#4m2eQA7eSBaQ?DQA9QAT!#di0\!&ZL$BbO2SBcQ!&a1$?8O2SBd!#4x~!#4x;!#A+/!$_Q,!$]{D!#E:D!$\?D!$[KP!{i%@IQ=2O3SB!#b$&SBf!$[K^!u{4LQ@NQ!$Zg+tQ@Q!w|$!#AS9!#A26!#@r%!$Zb;U!#?Q&32O8SBg!tv$!#70~!#709SBh!#73wB\Q!#6;~!#6;+!%hHO@IQ=}O3SBi!#K\1j!#69PU!#3[%@V!&7d$Bk!#6==!$Z/+9O3SBl!s}$!#6<~!#6<a_O2SBm!#4U%nO2SBo!#6B&m!&3y$!#4]$p!#6E+9a!#6E68!#6E=8O3SBq!#6E+q!#6E59eSBrQ?DQA;QAS!#t03q!#t0$Bs!#MG%tO2SBu!ty's!#t0,Bv!{J1!#sYRY!t;,w!tR&5qO2SBx!#rU+Bs!#>z2y!#@+8!$BO'Bz!#@+/J!#@+9L!sV+{!t03|!|o0AaQ6PQAbQ8fQAcQ6AQ!#sBG!#s0&1!#s@4!$p&0!#sJ9!#^-$}!#sE|<W!#r'2!#q~~!'4],SB~!#r%0AhO8SC0!#qWdpO2SC1O2SC2Q!#qD'!#pz@Up,1SQBsf:p+033!#puG!#3Gv!#9-&C3Q;JQ;OQ;QQ;SQ;UQ;WQ;YQ;ZQ;\Q!'\%1AzQA{QA|QA}QA~QB1QB2QB3QB4QB5Q!#j\:B8Q!#j,O!#:&9!#hnh!#h`+?!&$~1C!s['!s/]!#h]8SC5!}b+!#gwf!'G&,!#_^~!#_^p<Q!#\Z~!#\Z-Q!#[$ZpB213!vY$!#Zj~!#ZjJ\O2SC6!#Zj0C6!#Zj/C7!#=O'^O2SC8!#=R4:!#=R=:O3SC9!#=R'C9!#Z`3C:eQA;!#Z`$=QAR!#=R+5tO2SC;!tf%p,1S!%pa$?8O2SC<!#Zi~!#Zi~!#ZiC!&Tl+!#ZiQ!#9+-s!x'%!$fP9!%9\'2O3SC!#7w$!#Zy~!#Zy~!#Zy2!#Jl~!#Jl/!%8}I!&[5$!#J^+C?!#J^P!'<t&1!{d/@!xF9!%8e'5O3SC!wt%!#J\~!#J\aZO2SCB!%{~/QCB!u^/C!#JV,e!#JV6<!#4&=<O3SCD!#4&+D!#JV5=eSCEQ?DQA?QAQ!#JV3t!#IA$CF!#JV$CGO2SCH!ty'F!#JV,CI!{41Y!sc,JQC;!#Is+CF!#Hi1CK!$?__BzQ!#IS1!#4m2A!{V%!#IS<!#H`~>N!#H`?!#GHZC=!#G3PCFfB!#G34!{v~!{v4!#G3'L!&JSM!#G3~!#G3q!#EWq!&T_,!#EW~!#EWo>P!#EW~!#EW~!#EW~!#EW>kO2SCM!#EW1M!#EW0N!#8P'lO2SCO!#8S4>!#8S=>O3SCP!#8S+P!#EW4QeQA?!#EW$CQAPQ!%]~$!#kM/dO2SCR!tq+1\QA@!tq+!sT&9d!s;$SCSQ1HQ2Bg03XXSCT!tf+1PQCRO1SCU!%pM$2[O3SCV!#z4a!#A>l!{D4!#R=18!%Mj+<:!#R2'!#QH+SCW!#m$~!#m$@!#ZyP=tQ@SO7SCX!sg,!#[K[!#gV+{O3SC!$;L&SCZ!#h6I!#wK%!yS$[!#wN27!&CwY!'@]?!#nx-1Gf8Q2~f3!%2%&C\!{f1Yf!'g2%C]!{p&^!}c,]!{p/!#5R1!#o_I!#5F$f0Q4O!#oh9Xp+02Yp+035!#j:$:SC!'?s$!#F\~!#F\KQ?DQCSQCV!#QJ~!#QJ8Q!$|q_={Q8\QC!,J,&!$|i;CS!$|a~!$|a@g03YXSC`!#6E'CRQ5x!#{E~!#{E~!#{EhCZ!#zb~!#zb$d!#zbVQ!#z<~!#z<@!#z9~!#z9~!#z9UCYQ6pO3SCa!$1IUSCb!#VY&!#z9&!#z<$!#8%$c!$@T$Cd!#zD9SCeQ!#z6~!#z6RQ60g03ZmSCf!,;8'5x!#:>%!6%R&!uH$g!/kR+CfQ40Q2~g03[GSCh!s`+1!/kW+!&=c+!#7|~!#7|v7DQ8\!&k3+!#7|<g!#7|&SCi!w+-!}g~!}g/O4SCjQ!0'R'CRQ!0'=,1tQCRQ>xO2SCkO2O2p+03Cf1g03[iSCl!s[-zQ1;f1O2SCmO2SCnQ31QCmQCkO2SCo!#Hm$!s<+!s~%!$dp$O2SCpQ;6QCnQCo!sJ3!&E?-uO1SCqO2SCrO2Q;8QCnO1!&G$@CmQCm!&Fr%!tg%sQCkQCr!&Fn9t!&FnEt!sS&!+bq41t!+bq9C!uB$CR!tX'RO2SCuQ>xQCqQ?1!&Ey$f0O4QCp!$ay5!2i%%SCvO1SC!$$_&40QCv!s>%x!{}f!$$}'!$$M'CyQ!$$}-L!$$}9N!$v98Cz!#l<N!s%+!#L\3!%r~6C{!$%I1:W!+COA<Jf4!$%D,4!$%D1C|!#_bC!#K_UCYQ!+,R-!sSA<zQ6oQC!&YH,!#?pA!stAvQ6o!&o;,C}!#NbYB~Q:c!&I;D!t[A!&ju'`O3SC~!v4T!#<_%~!sg%D0!#NT/SD1!#]-YM!z<3!#4}$!#N+$0!#N+$D2!#=%$D!,xv$31f2Q1tQD3!#:n$D!3YX%1Q!3oG+!|-$f5O2SD5f6!s:+1Yf3f4O2SD!sC$Q31f5!sq$6f!3\%%!|N0D7!#]TE!#e2,!#7$$FO2SD8!#Nu'fD!#Nw&35O8SD!v:%!#DF~!#DF9i3<3Hx!#]:$<!#5t%!0=F%O8!%?z2Q!$9p$!w>%:!$IG+m!#[62!#['&Q!#Z~0D:O1g03\PSD;Q1YQA@!#Go$1!#[5%O!$J-$!#]B/AAO4!#]j4B!#]j=BO3SD<!#]j'D<!#o?5C!#]g$FQAO!#]g%!$Ix$CR!#]L1`!ud&=!uG8BbO1SD>!#]G,D?!#]G~!#]G_!#\n~!#\nY!#\ODBf!#7qF!#[V~!#[V1!#[E1C]!$KV%!yT$^!#[0eQ!#ZZ~!#ZZVD=QD?!#ZZ~!#ZZw2Q8\Q={!#I\BD=!#ZZ~!#ZZ@Q!#ZU,BbQ5xQ!$Oi~!$Oi~!$OiWBe!#TV$D@!#TVVDA!#TV9`O2SDB!#>D%C!#TV:DD!#TV~!#TVT!#OR-Bb!#OR1Bb!#OR$DE!#OR,Q!#OM'Bb!#MZ$DF!#Na%DEO2SDG!#:d$!s<+!so%!#OC'DHQ;6QDFQD!sJ4CqO2SDI!#O3$DFO!#O3GCsQDEQDI!#O$_C!tN$Bb!#NO%BbO2SDJ!#NO6DHQCwQ!#MxgCyQ!#M'X!#L],!#KoxBe!#HaSD@!#Ko4!#HWuD2!|x&K!#HM0K!}/&LO2O2Q!#GRHQ!#F}~!#F}@p!#FvB!$Yh$D:!#DE,!#D::nO1Q!#FV$9d!#>S$!#FV?D!#FV6E!#FV=EO3SDM!#FV+M!#FV5F!#FV$IQAN!#FV&xQC<!#FN'!%QI$2SDN!u:5!0G8%!#FF%O!#FF~!#FFLQ2!%h;nAQ@7!#S:a!'vM%!+4k'DPQC?!&uDN@;!#M:%2QC@!#::0!'0+$!#O{$!&tr~!&trQQ?DQDNQDO!#D3~!#D3v<V!#D3IN!#D3~!#D3L!0SB$!$N8~!$N8{DP!#C>JQ!t=&:GQC!#Bx7RQ!$MJ~!$MJ~!$MJ~!$MJm!#HM$=g!$0$%3DO2SDSO3SDT!#HXWU!#HX&!$Mc%QC1!s{$!#HJ;VQ!$MT~!$MTRQ60Q!#uu-o!#uu0!v=%W!#uu4Q!#up9oQ3DQ;B!#up~!#up~DS!#6,CW!#up'DX!vz-!}Z~!}Z/O4!#MA+5q!#MA15qQ7NO2SDY!#MA%43!#MA-5q!#MA%Z!#MA&YO2SD[!#C`%Z!#Lu+5q!xh$!#MA$\Q;6QDZQD[!sJ3!#L{-DO1SD]O2SD^!#MQ%ZO!#MQKYQD^!#MQb5q!v/$7Q24Q5qO2Q7NQD]Q;C!#MN-\!#MN~!#MN8!uB'!z[2!+Z6D!#C#V=gQ!'g-M`Q6oQDT!#r;5!tIV!+RE%!tIO!'N$,!#NbHQ!#NG-=i!-[G+1tQ=i!#4\%_!#i9+!&cs$!#N_&f1!%Kb$D!%/j0!#N['f0QD8p,1SfD!%?:~!%?:@p!#nKKCB!$wh$DaO2QC!+6x%!#LJ61PQDa!#N^-!+0@$!#N^>G!#N^6H!#N^=HO3SDb!#N^+b!#N^5I!#N^$M!&:8%!uB/1\QAJO2SDcO2QBd!#Nq'!%xE$2SDd!uM9cO1SDe!#nA-f!#nA~!#nA~!#nA~!#nA\!#OuE!$K22!x6$gO3SDh!#P6'iQBj!#n]~!#n]:AJO!$UT,]!%2V+!#ne~!#ne~!#ne:dQDf!#BQ~!#BQvDgQ8\Q=}!#BQCd!#QX~!#QXLDc!$J<~!$J<~!$J<kDi!$J<~tQ@Q!}i&!}NS!$J<~!$J<~!$J<~!$J<tDh!#td%j!#S2Wk!#td8!#9$$l!#j[%m!#S@;n!#td~!#td`Dc!#NI1Dc!#td%o!#td7Dc!#NI%p!#NI&oO2SDq!#CK%p!#M}+Dc!#td,rQ;6QDpQDq!sJ3!#td$s!#N9%pO!#N9KoQDs!#N9bDc!uw$7!y9$cO2SDt!#td7r!#td~!#td~!#tdMDh!#tdTj!#td~!#td-!|x%u!#td0!'ko%Dv!#td~!#td~!#td1!$<\-!ug%wO2QB!3ws%!#Jh:w!#M7'8>!#9z$!#M7?K!#M76L!#M7=LO3SDx!#M7+x!#M75Me!&W|,SDy!&X'+O4g03]0!t%/!&S,$!t+$O2SDzQA2Q2SQDzQA6!s/'8!s/':!s/'<!s/'>!s/'B!s/'E!s/'H!s/'LQ2WQDzO!'`P7SD{O4SD|eQD|Q8rQ2TQ2TQ?]Q24O2SD}Q65O2SD~QD~Q2TQ!s7$p-0f0!sM+p-0f1g03^?SE0!-}Z&VQ1<Q65!'z'+!&Pd$G!&PdhC!&Pd6!,zs+!&Pd,C!&PdGf1!+fl$O1f!-8V$3=1si3>1kn200112a00012113=13>!s:%39!s:&2a12cpB0139SE1Q2V!vC%Q2V!v>%!&QU$O!+~-+4SE!xR%~!sS7LQ5yO4Q5oO4SE3!sN=_Q9dO4Q5xO4SE4!sN@`!sN+5!sN=\!ts46!sS=ZQ5p!ts+7!sN&!s/+!tT8AJ!tT+8!sN=k!tT49!tT@s!s{+:!{L$~O1SE;O3SE<O3SE=O3SE>O3SE?O3SE@O3SEAO3SEBO3SECO3SEDg03_JSEE!zy&!%7>$!z8+1~O2SE!%7D$!sB$Y!sE$YQ4`Q!/@D+EG!sO&HQEFO2!s@,QAX!#k#'4!1Sk'O1SEIg03`[!#<]%EIO2SEJ!#irf!1QzD!$c~-!tv'!#j+'EKQ;I!uu1!-3x,~!-3x$ELO1SEM!s<'!sS+!&Ef$~!uz%7L!vd3!-3y,Q;P!t326I!#8D+E!-3i%EN!sB$!#Dv&Q;T!s[231!tb&2SEOQ!&El%~!sf%2~QE!-3d0Q;X!sf2E!&Gt&EF!&B',Q;[!sN<N!s@+!sT+EF!s@&!&Eo$!&SX&!v>+!&Hx+~QAW!&Hm+!v2$P!v21!sc'!v+0P!v+&P!v+4!t:+!us/P!us&P!us4!sU+!uE'AW!um2!sH4EP!&HU,!sV$!s:$!ua%!{]&!ua,EG!xs-H!ua%!|&+Q!ua1!sc'!ua0!/If%EQ!ua4!t:+!ua/Q!ua&Q!ua4!sU+!u?+H!ua2!sH5QQEG!xD,!s:'!-3g3!th%Q6IeSERO1SESQ!'}[,!sD%SETf=Q!sE%UQ1GQ!-3L'!sE&VfE!sE&W!uu+f@!#CW$@!sL+X!#Gy/!#H9,!%0X3!s%/!%0d<!s/%@>!&E}2=lO3!%\7'!-'+0!sn,6!&FD+!%\k'!&Fm2@!sn7!$dJ&O3SEY!#pI+!&Eb3<I!-&+1<J!'X'3<K!sJ03Q<MO4O4SEZ!#I}Y<R!#owA!'X$$mO2SE[Q6oQ!&Z,'O7SE!+\RZ!,m}VAf!,mm2E]!#UMH!,k[%[!uF-QO2SE!-tU$Q7DO3!-$O'Q!-$J$AfQ<zO3QE[O3SE!+Yx'!%i`}!tg&8O2SE!#t,HE`!wV4a!wVZ!vhK!vA%E!-fh$!vR6:`O3QE`O3SEb!vR~!vR2bO2SEc!vR'<e!$kgD!u}bE^!ur68^O3QEc!'_m'!uo/!uXV>i!#nU+:`!+W]$Ed!#z6H!wl%d!{@&!sl'>i!u%'!s+%z!u%%7DO3!u',!$k~$EeO!+XTx!#7^=1Gf!+Wu&!#8M%fQEL!&Fa+Eg!#BO&YQ>!1nu,!#<a'f4!,q'$SEh!#:e'!#9R'7O2SEiQ31f7!t-+jQ!sz+BJ!sm,5O2f9O2SEk!sm/;sf<O2!sX+f9!sW,6O2f:!#=t,!#WS&f!%fx$SEl!&J2$!s3%m!#r%'Em!u<1!sN$Q1Yf8!$nZ$!sB'O!$nA4En!s5/!s+2!#XA<!%M%;f0!&H0%~O2SEoQ;sf8f?!&H7,f9f@fGf7f>f6fEf5fLO!#XI$!#Y3$!%Lq9!%L_&i3?3H!,mD$3?i3@2r!,jK$@i3A2q!s2%Ai3B3H!,m6$3Bi3C3H!,mT$3Ci3D3H!,mr$3D!sk'E2H!zP$3!#Yg$!%Mer:Q!#T}CB!#T}h>!#T}6>!#T}6>!&~cHEp!-qX8O2SEqeQ!s&'8rQD~QE1QE3QECQ!#Oi+!tv'4_Q!-p7$7Ng03b=!#Nl%7NO2SErQDX!th$!#kt=!$NB9q!#4mF:pQDS!#4m%!-xpQ:s!|o&:r!$?l$!-xd-Q!-xW&!xPAEp!-^c3O2SEseQ!s&'!v],4QEB!v],!,wl$!%A|%>xg03c^SEt!v[&>xO2SEuQCi!#5M%!$5iT!$~o-!%%1V~Q8\Q!%M\'!sSBaQ8\Q!$}m/!$4QM!'q''@MQCc!$p0%dQ1tQ@Mf2O2SEvO!$439!%Ke/CO3SEw!w}K_O2SEx!$yN%Q5x!x$%yeQ!s&'!x$,5QEA!x$4!$kO$>xQEtQ!wp~!wpK!&AP'!sSA!$jb$!wpgD!5,T%DCQ!wf;Q!wTFEx!$^A%!wI+zeQ!s&'!wI,6QE@Q!#\m0p,1S!#:$%{!#;{%|Q!#\k/T!#\k-!/A{%E~QE{!#;}-SF0QBt!#\n'EIg03e?SF1QEJQEKQ;I!t7,F!#Tt+!s;%!#Tu'{O2Q7L!sP-3!&v5,F4Q;P!sB-5!#T}/F!-r?%F3!#T}/SF6Q;T!s\-7!#U+/F!&}Z%F3!&uw0F8Q;X!s\-9!#Ti,{!&ub-F:Q;[!sO-;!sO,F3p,1S!sP,<!sa$4!t:$!#Z\$!&;b$!#Z\,!-jn'~QBs!-jc+!t$$=!#Z\1!sc&!uz0=!uz&=!uz0Q!-jE%!#Wy2F!+l>%F=!#Z\4!sU'!uC'Bs!#Z\2!sH3F=!-iy,!sV$!s:$!#Z\%!yN&F>!#Z_,}!xh-~!#Z_%!sN'?!xg/@Q;P!sA,A!uj1?!uj&?!xf2BQ;T!s[,C!up1?!up&?!xe2DQ;X!s[,E!xd-~!xd0FQ;[!sN,G!u|-?QE}!sN,H!s_$!s=$24QESQETQEUQEVQEWQ!#YiX!#W},!#W/D!#V3[!#UEVE!,|q$!#U:'!#Ty,SFI!tWC!#SV~!#SV0<V!tn&!#S=5!#NK~!#NK:EfQ!#N--!,Z8$S!#lI/!#M|+SFJQ!#Mc-!&pe$pO2SFKQ!#M\,!#K{u!#Kq,p,1S!#Kl6SF!#|t$!#KoG!s8$?!s+$@!s+$A!s+$B!s+$Cp!#KG,p!#KA~!#KA=Ep!,xQ8O2SFMeQ!s&'!#<O+7QE?!#<O'p,!-7f&!#IN'faSFNQ!#IF]!,}SB!$b2$!$RE'SFO!#I>I=jQ2~QD_Q=cO2SFP!#I9&!+y90!vMEZO2SFQ!,Xq-O2SFReQ!s&&SFS!vN1>Q!s808QE=!#DT3!$A>$!#DT~!#DTO!$K,'!wRBj!#DTkl!#DT%m!#DTb!$,~$!#DT&FTeQ!s&'!wI,9QE<!wI,E|QF0QCG!#Cb,Q!#C]'F2QF4QF5QF6QF7QF8QF9QF:QF;Q!#@~5t!#@~2!,]k'~QCF!,]`+~O2SFU!#@~1t!#@~5U!#>:%U!#@~4t!#@~5U!#>4%U!#@~4t!#@\1C!#wK2!sH4FU!,]H,!sV$!s:$24QF>QF@QFAQFBQFCQFDQFEQFFQFGQ!#>O~!#>Oi!#=@~!#=@R=~!#=@~!#=@W!#<m7sO2SFV!#<m~Q!#<G~!#<G~!#<G<k!#<G9WeQ!s&'!#4B+:QE;!#<G4t!#8e%FN!#8e,!#<BS>!'9dG>0Q6p!#^b$!,6nR>v!#^b%>!$A0$!,6b=!vU>FQ!+yf-O2SFXeQ!s&'?;!vH%O2!+x59hBSFY!#7y&p!$5]&2QEDO3SFZO3SF[eSF\QF[Q67Q6d!$4O$F]QFZO2SF^Q1HQF]g03iNSF_Q29g03j[Q@wQ2W!$<O%?]!tm$2SQ?]!0&`%!$3I%F`Q2WQ?]O1O3!#e<&?!s/'I!#f2&!'_/'1Q!8x<+!sC6!s/,!8y&'FO1!s$5!sa7!8x]4!s/-!8{R&!s$9!su42!sr4!s>4!5Ym%1SFa!s}U2!t}11Q!skD2M!#i&8O3Q2Wg03kdO1O5SF!2eX$!s%~!s%~!s%_9pO1SF!+oLa!s$~!s$+SFdQ2[!xD$B!s/-`!s84!s//WQ2B!xh/SFeQ2SQ1>!}0$Q7U!}N$!/_y'Ff!sD6U!#om$!s<'!sJ8h!sJFq!$0\$!s<&!zN1SFgg03loSFhQ2?Q?_Q@x!%qc%2!#r=`!8k2%!#r=0?!#r=6?!#r=:O2QD{O5SFiO7Q!#5o$jdQFjg03nASFkp,2fxQ29QFbQFdQFeQFg!u9&D{p+05D!u;c@!u;-;`!u+0@!u+;SFlQ8x!#tD$Q2!0Jk&AQ2Ag03oRSFm!xg$IO1SFnQ!#7H+b!#7V'F`!s='_!sF,5nO1SFo!s7-oO1SFp!s7-uO1SFq!s7-vO1SFr!s7-wO1SFs!s7'j!s@,75O1SFt!s7%g040aQ5y!yu+?]Q?X!sS'L!s\,95!#9Z+!tF-97!#9q-98!s409!s40:!s4,Z!s/'N!tA'Y!s8'0Q9OQ?Y!t[,!sR'?[!sr-A!t$0B!s40C!s40D!s40E!s40F!s40G!xT%!#;u$!s$KSFu!s?;vQ2Sg041oSFwg043;SFx!$LV$Q5x!u_$k!u_$!,%I$FwQFx!0C8+!,&{&!s=&_Q9`!s\'\!s\5_Q9d!sE$!,&#%Fw!u:,SFyQFcQ!+$U$!+&0'!+%w'!+%f'!+%U'!+%D'!+%3'@vQ!+%<13b!#<$%?d!#66$z!t^%!sJ0!#Qp%!sB8f!s=85n!s=9o!s=9u!s=9v!s=9w!s=9x!s=875!s=892!s=93!s=94!s=9!t&:6!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=%!+1L2!s$cSF{Q2SQA0QA1!s/'5!s/&9a!s/'^!s/'e!s/'l!sS'A!s/'D!s/'G!s/'KQ2WQA0!~S/|!tJ1}Q2!$a~&A0O2SF!+&/&!t1%9e!v#%!s=3a!s=6e!s=9^!s=&WQF~!tW-G0QF|!tK&D~Q?]O2SG!$^C$~Q?]QE:Q9q!su%!s=09!0OI+!sB47Q9h!s=66!sY>3Q9U!s=62!sY/WQG!#Ai2G2O9SG3Q?B!#O'%67Q2Tg044GSG4Q6d!,F7$2SG5Q2VQ!s9,Q!s[$O4SG6O2Q1HQG5g045VSG7!#@T+2[!#@W%!#Bp4Fl!#AH&G8Q!,GF&8QG6O3dQ6sg046]SG9Q16f0O1Q16!0a[&1HQ16f2O!/vL$!$Z6&6z!+Ux$!s/%!0#O$G!0Og%!sI,2f1!sI%!$cr$!0az$6f3O1f!3It%1000SG;QG:!sB&4O1!t$$!sB&g047;!+V}&!+P18i3F2b2pB013Fi3G2b1!s2$GpB012cSG<Q!uM4G;pB113F!s+$GpB1!sO$=f0Q1;Q2@Q1PQ2?O1SG>!,[$&?!w;%!uM$!sK%!uO$Q1;QG>O2O3dO!#Y4$6SG?f6f5f4f3f2Q8JQF]QFZ!s+$!#Tg&!$:i$E!$:ihA!#E=-cQ!#E=-AO!$:ZGG@f0O3i3H1l!vX$HSGAf1QF_!yo6G8O7f0O6ON!0j>+1Gg047_SGBQG@g048jSGCQG3O1SG!2Q'+!9GR%Q2ff0g04:4SGEg04;BQ?_g04<PO2SGFQGDO2O!9Ep%G!,Kk+!+]J%GH!,Kw%G!z2'I!#_u,0!tY%=YSG!3gs%5BQG@QG3O4!0kw:E!#H2%BQ2AO5SGK!0kz'0Q!,F|$!uJ$>cSGL!uJ&MO2O1g04?kSGNQG!se%g04A8SGO!sJ&PO!5:F$O!&4;'!0i0$!vT/QGB!xy&F!xyiB!xy/g!xy0B!xyJQQ!wy0!wH+!w?+!2U#%SGR!w?2Q!w:+CQGQ!w:@!2YI%5!2YI$SGS!w:5QQ!w,%QGNQGQ!s|&!vs9!0q_XI!tR&F!tR&T!0qb-J!0qI%SGU!0qL_E!,Uu'2O<SGV!t^$!0qO4HO3SG!$_{$!0qR4Gf0O3SGX!s;$Z!s|$f2O2SGY!#7D%!#V4%[O3SGZ!wu&!0q\-!#_:$3SG!+eT%!s]1!|v$\!0qc'SG]!0qf8K!}6%^!#7?&!xf%SG_O2!s$3!w]$!1678!{^2H!{^iD!{^/l!{^0D!{^J`!{^C!6/[%SGa!{^<EQG`!{^@!63}%5!63}$SGb!{^5`!{^/`!s|&!{^3!vb0I!vbiE!vb/o!vb0E!vbJcQGDf1!vb51I!#>a$QG^O3SGd!v_<FQGc!v_5!}Q-1!vE'c!vE/c!sb&!vE1!~uYM!wi&J!wi&eQ!~abI!~a1f!~a:LO3SGg!~a:K!~a%h!~a,I!~a%i!v]$!~S7J!~S'j!~S,!~9;O!~9%k!~93l!~9P!zO+K!zOiG!zO-B0!zO0G!zOJmQGDf3!zO86!zO$!uv%!63j%SGn!zX<I!uR&L!uR`>8!s/&:R!uF0H!uFJo!#3d?!69_%5!69_$SGp!|E+4!|E'o!|E/o!sS%!|E3!vJ57!}s%kO3SGq!vA<J!vA&M!xmiI!xm-@5!vM0I!vMJr!#3R5e!v3+5!v3'r!v3/r!uA%!v30!#3PX!60P%5!60P$SGs!#3Pb!6/n/SGt!#3P9PO3SGu!#3P9O!#3P$v!#3P+!$Uk$Gw!#3P;!6/o%SGx!#3PD!6/^5SGy!#3MO!z:29!}^-Q!}^'z!zC<M!zC&P!zC`:!%;'$4QB{!z70L!z7J{!}^@P!y/&M!y/&|!zQ+8!zQ'{!zQ/{!sS%!zQ1!uk/N!uk&Q!}0iM!#6w-]!uw0M!uwJ}!}06s!u]+9!u]'}!u]/}!uA%!u]-!}-Y!65N%5!65N$SG~!}-c!64l/SH0!}-:TO3SH1!}-:S!}-$H2!}-,Q!}-$H3!}-<!64m%SH4!}-E!64\5SH5!}-P!yd+P!yd&S!yd`;F!s/&!#we'O!#we6O!ygIH6!|`@T!xa&Q!xa%H7!z%+<Q!,y&-T!|/iP!#z<6P!uU7P!uUJ8!{o-H8!uA%!{o0!|W/~!uT+=!yD$IO1SH9g04BASH:Q!s%'!yZ$QCUg04CISH;Q5x!'q+$H<O3QD>Q!s9%BtO2SH=O3Q7T!s9$!1g$,SH>O3QDe!sQ&CGO2SH?O3SH!9qo$O4SHA!%TL+!ts>!wI+U!wIiQ!wI7Q!wI7Q!wIJBQFn!wI+B!v[%FyO3SHC!wL7!z<-!2RO%5!2RO$SHD!uq+>QH9Q!wY2SQCUQ!wI+!w>'!w-'!v{$!#P,$!4Em&ef0O1QHAQG<Q!#c%'JQH9!#by&I!#by2J!#by'H9!#by/!#<E&J!sM$IQ1Ng04DFSHF!s7%O2dO3QH9O3Q8JQ1<QH9Q1<!un;X!un&U!t}$!uk+@f0!uj3U!ujC!ug+0138SHGf1Q2Jf0O6!tJ;!58X%5!58X$SHH!tM+?!v;$!tN1T!w:EI!xS'!3u<o7=Q7>Q!3t165!57q$2SHJO1SHK!$L9%40QHJ!s>%L!&y|n`!&y|&H!458'!s>'!&y|7b!sV+NO!%%<0HO!%qVG!3sq%!&3i~!&3i660Q7FQ7GQ7HQHKQ!vchHMQ!ukKI!tc-!uk~!uk1O@SHPQ7J!y{6U!y{'QO!4Aw,HQ!xd$!yuna!#6x'!yr-a!yr:c!yr+!16`1!w&H@KQ!,ka=mp+02np+03J!,ka~!,ka@SHSQ?g!wU6V!wU'T!wU0T!wU^!+H[Cd!wa7d!wa:fO!',S6!%rl~!%rlW@I!,t4$HUQ!+HM\!+9:,1[!+HN?!+97+RO!+HJ~!+HJQSHV!u9&!:BR$!'k;%HW!z%$!#L\Op+05Yp+05Xp+05WO<SHX!sl&!5e7D5YO8SHYg04DiSHZp+05[p+05!s0$YQCRQH<f!1zP6Y!{u'[O1SH!,,Z,H!,,Z$H]!{{{g!#41'!,,f0g!{~:i!{~8SH_!&^Qk!{\@@I!%2]1!$VkB2~QD2QD!4Ln$!$V[%2sp!-`r/!z|HSH!/o@$!%zgx2~Q5R!'<n$HaeQ8JQ65Q5xQ65!{?&CR!0xC'SHb!u:%!#Qk$cSHcQH\Q!y:tH^Q!xE~!xE0!%7O$!1'~I!xE'4f0!xDf!sM%!xD|Ck!wr&SHeeQ41Q1?QH<O2SHfg04FRSHg!#QE+hO6O8SHi!#4`O!#IP%[!#IP&SHj!s9&Z!s9'!#3i$<SHkg04GhSHl!sX&!#4?;Z!#4?&mO1SHn!#4?,m!s>%o!#4?zh!#4?'p!#4?/h!#4?9j!#4?9qQ!}g~GQ!}\0HcQHnQ!v2tHpQHqQ!z`~GQHeeQHfQ!z8$6SHr!#;+CQHjO8SHsQHZ!y|&]!z7,t!s9&\!s9,u!z$%BbQH=!z$8[!z$'vO1SH!'Jb,H!'Jb$Hx!z${!#:i&SH!'Jn0i!z$:k!z$:z!#;A~!#;A2!%B-,!#;AIK!#5{e!$oq$!#;A~BbO2SH|!#;A6Bb!#;A,}!#;A1~QHwQ!y:tHyQ!xE~!xE0!%Fx$!#;AQL!#;AfI!$tw$!xD|DE!#;A&I1!#;A'=O2SI2Q!#;<$BtO2SI3O6O8SI4!#;<RQHt!#]\&SI5!s7$u!s7'!#3`$<SI6QHlQHt!#4/=!5Q%$2SI7O1SI!,:f,I!,:f$I9!#4/z!#:Y&SI:!#4//j!#4/9l!#4/8I;Q!}W~GQ!}L0H~QI8Q!v2tI:QI;Q!zP~GQI1eQI2Q!z,$6SI<!#;1DI5O8SI=g04IT!#dq+_!#dq2SI>!sD,^!sD5?p+05!6ta'Q5q!zE8]!zE'@!#X`-I@O!#X`}k!#X`6k!z<:m!#X`a!#5{^=gQ8m!'-3+!%#JEH!s]$iQ=iO3!#6#+!/6y1!#W]~!#W]EO7SIA!#5LP!z%%I?!#k}'!#}/$!6{W/SIBg04KC!#l+]A!zS&^O1QI>Q5qQH>!zt8^!zt'CO1SID!zw-!s7$EO2SIF!z}{!#5f&SIG!{$0l!{$:n!#6>9H!{'NDQQDR!+RC/V!#^H~!#^HR!#7O&o!#Au+5q!#Au+II!#`k%012cSIJQIDQ!wftIGQ!vqQUQDV!+Pn/!vq~!vqV2~QDY!#b0$IK!#@W'>O2SILQHg!#~f0IMO6!wK/g04LcSIN!81zI5_O1O8!wz-!/@f$cg04N2Q!4zh'3v!5Am$2SQ2U!s=+p,!6,c&!s>1!5wD1!sC3e!sC?!5\b/!sC3!5PG/!sC2!$$>'59!sC5!5:,+I!sa$X!$#u-SIOO3Q5qQ7Ng04OGSI!6:,&QIO!s>%!zv~!zvM!#:n@=h!#:DD=j!#:9~!#:9^!7Sp$S!#]-$IQeQ!s&$!w;~!w;iFO!w;EFP!w;~!w;cQDYQ4TO2e!s2&!+hh%5!&Wh$O7O5Q!#3RL^!#3R&7NO3eQILQIMO6f2!#N#T:p+05`!#FY4RQI>!t8%<Q1G!:8_EQIR!#5<$!:8cS!tV,a!tV5SQIR!8-z$5!8Xo'5!8Xo'5!8Xo'5!:943!sO+!:0j8!sE+!7ta-!sB%C!sB+!:@?4~Q!5H535`!#Aa&TO1SIUQ48O2f!:<3F!up,b!#_>'IV!us,W!v3$!vp_d!vp5X!sD,c!tD,Y!sG,Z!w6&b!w6+b!w6+b!w6+b!w67b!w6Ab!w6>bO!:=Me!uQ,e!$4}3IX!uN&c!uN+c!uN+c!uN+c!uN7c!uNAc!uN>c!uN5!y\9!4v%$2!5W[$!yV$!uoXg!x`5[!sD,f!v54!v2%e!v2+e!v2+e!v2+e!v2'3_Q29QI!6#-,1!'Dz&!$7w%!89c,5fO1O!9Mn/!s8%!9?k,!sq$!9@T;!sg1H!sg<!94l;!sg1I!sg3h!sg&!#@_&!vy&!5Rj&!sR$6!sP$i!sP%!sG$!sC-4!sC$j!s@6!y9$!8iRN!wi,h!zx5[!t$-!8o~15f!x$+f!x$+f!x$+fO!9Mx5!{@/g!{@Ag!{@>g!{@Kh!{@0!#NZ$f!99w%!un,i!zY5!y{Gh!y{4h!y:3!t1+j!|&5\!z>?i!z>4i!z>4\!z>?i!z>4i!z>4\!z><i!z>2\!y|/i!z>/!s@4!z>^k!vC5]!tt$!t'+!zA3i!zA+i!zA+i!zA+iO!9U;:QI]!wD?j!wD4j!wD4]!wD?j!wD4j!wD4]!wD<j!wD2]!w&/j!wD/!s@4!wD^l!~\5]!t$-!wA3j!wA+j!wA+j!wA+jO!9L>3!~Z/k!~ZAk!~Z>k!~ZKl!~ZHm!~Z5!y-=l!y-4l!~P<n!{35^!yI?m!yI4m!yI4^!yI<m!yI2^!y//m!yI/!s@4!yI^o!uZ5_!tt$!t'+!yL3m!yL+m!yL+m!yL+mO!9Rd8QI_!vY?n!vY4n!vY4_!vY<n!vY2_!v?/n!vY/!s@4!vY]60!||5_!t$-!vV3!8]V'5!8]V'5!8]V'!sX$5!|z;o!|zAo!|z>o!|zJ60!|zG61!|z5!xC<60!xC3!s8%!xC/!t#+2!zF5`!x^;61!x^2`!xD-!sC$!x^+!s@4!x^^3!tq5aQI`!t'-!xa261!xa'!s0%I!s0'!sX,!xa0!{N&a!un<2!un2a!uT/2!un/!s@4!un^4!{N5a!t$-!uk32!uk+2!uk+2!uk+2O!9Hr/!{L-63!{L@!sE%!{L9!sB%!{LG4!{L:!zK15!uh4!wX;4!wX1!sh+6!yB5b!wY/5!ws/!s@4!ws^7!tG5cQIb!t'-!wv35!wv+5!wv+5!wv+5O!9Mj4QIc!u$/6!uB/!s@4!uB^8!z75c!t$-!u?36!u?+6!u?+6!u?+6O!9F{,!z5/7!z5A7!z5>7!z5K8!z5:!yK19!uf3!vj/8!w+-!sX+:!x\5d!s[/9!wGa;!t,5eQId!t'-!wJ39!wJ+9!wJ+9!wJ+9!wJ/3jQIe!t{/:!t{a<!yD5e!t$-!tx3:!tx+:!tx+:!tx+:O!9D{'!yB/;!yBA;!yB>;!yBK<!yB:!xe-=!y??<!vea?!xb5f!sD,>!#5p4!tC$=!w$6=!w$+=!w$+=!w$+=O!9H}W!tY,@!x^5f!t&&>!t\6>!t\+>!t\+>!t\+>O!8xY0!x\$?!x\A?!x\>?!x\K@!x\:!v1XB!v14!sA+A!x#:@!vI6A!vI+A!vI+A!vI+AO!8{|:6B!#Cw$!8s#:!sF'!8iEA!sM'K!sM3!8Xo,!sJ$!8XoF6!8Qg'SIg!$z}'!s<%SIh!8Qm3!s9$!8KC$I!0L/%!#@<8C!y3AC!y3>C!y3KD!y39!w?5D!w?BE!w?IE!w?FE!w?KE!w?,i!w?,!s<$SIj!w?5j!w?,i!w?:!uH-F!uHIF!uHFF!uHKF!uH,k!uH,!s<$SIl!uH5l!uH,k!y_=G!y_AG!y_>G!y_KH!y_FH!sO'!vuFI!vuFI!vuKI!vu,m!vu,!s<$SIn!vu5n!vu,m!y=>!tw$J!twFJ!twKJ!tw,!6Df+!s<%SIp!tw5p!tw,o!xl;K!xlAK!xl>K!xlKL!xlFI!sO'!vLCM!vLKM!vL,q!vL,!s<$SIr!vL5r!vL,q!vL2!tN/N!tNKN!tN,s!tN,!s<$SIt!tN5t!tN,s!wr9O!wrAO!wr>O!wrKP!wr<!u{/P!u{KQ!u{,u!u{,!s<$SIv!u{5v!u{,u!u{3!t/8R!t/,w!t/,!;W[$Ix!t/5x!t/,w!w&7S!w&AS!w&>S!w&KT!u&,y!{y71tQIy!uC,!sU&!u@2!sE+!%+1%!uL&!t<5!sF&!s&$2!sf6V!sfBV!sf,!vK3W!vKAW!vK>W!vKKX!zO9!u;2X!u;BY!u;=Z!u;AZ!u;>Z!u;6!$Jk36!$g1&Iz!$Ra/z!t[$!$Jbx6i!$Ra56!$g$96k!%+Ci!s%-!/~P9<J!-4d'=n!1^&3@AO!/$sC!$SV?!'Do/7O2SI!+Uz&SI|!&\zB!%,mE8^QI{O!'GJ,:`Q<zO3SI!++X'!&^/B!&VX8@GQ=t!-f0J!+?u$!tA+!&]rcM!x-6:i!#4:'f1f!9H1$f2f3O2O3Q=!,XH%1tf4f5!yN3!s++!&]TB!,/s,!}~'72O1O1Q47!}|8!sD%O2O1fIfMp+04SO!uc%!$@v~!$@vKi3I4_H12pB013Ii3J4_H1!&,A$!wG%y!,?U$!&,y/!s/&!sL$5!s+$6!sLCi3K4_H!1U-%K!sT+1!sT;L3_H9!s3$L!sSEM3_H!/XV$M!sSEN3_H7!s3$N!sSEO3_H6!s3$O!sS'1!uX<P3_H!v,%P!sS+!t$<Q3_H!%J9$Q!sSER3_H3!s3$R!sSES3_H!x>%S!sSET3_H!x]%T!sSEU3_H!s3%U!sSC!vLEV2_H!s2$V!sr?2135OESI~!${TE:QI>!$_s&O8SJ0QHZQIS!s?$R!s?'SJ!%^@&!740,SJ2QDcQH?!$_?7!4\6$2SJ3O1SJ4!#;U+J!'8+$J5!$_<z!$ff&SJ6!#;[-!$%k%!$_<4o!$_<8J7!${]~!${]2!&y7,!${]Iu!t~$!$v?_J!6W{/!sA-!${]lDcO2SJ9!${]6Dc!$`f+J:!u:%!$`h&J;QJ4Q!y:tJ6Q!xE~!xE0!&~%$!${]Qv!${]fJ!sS%!$U8|o!wr&SJ=!$b+'?O2SJ>!${]%CGO2SJ?O6O8SJ@!$T\SIS!%[S'H:QJ1!s4+J2O<SJAQHl!sM&!#4M'B!#48-ITO1SJC!~F&IUO2SJD!#3tz!$kZ&SJE!#3t/n!#HQ90!#3t9FQ!}D~GQ!}90J;QJCQ!v2tJEQJFQ!z=~GQJ=eQJ>Q!yr$6SJG!#;#GJB!yX'O8SJHg04P[SJI!%sWUh!%bJ%!;hW$SJJ!%sWb!;g{/SJ!2S2$!%sW4gO3SJ!'1t$!%sW4ff0O3SJMQ!%sW'df2O2SJNQ!%sW:!;h0%SJ!-0]%Q!%sW=!;gz5SJ!6N=$!s$0pB!%sW6fMQJI!w#M!7AJ%5!7AJ$SJQ!%fK'O!&B%+!w8`!7@y/SJR!w8:fO3SJS!w8:e!w8%T!w8,cfOO2SJU!w801IfPQ2]O2SJV!wB,!&bs$JWO3SJX!wE-\!tR$!s_$JV!<nL1PQ2aO2Q!<mS%JY!s]&!wv0u!wv&!7AO5SJZ!wvC!#wf$QIW!#6R+[!%j1'J\!x3,!x&=!4sd%5!4sd$SJ]!x&+N!%kO+IZ!%k73J^!xD\QJ^!xE&!4sV/SJ_!sr$!~zCJ^O8SJ`!xk-QJ^!|-%3SJa!xl%QJ^O1SJb!xp0d!xp%c!xp,bfNO2SJd!xp3O!xp&e!xp,!4t4%SJf!xm:e!xm2O!xm$SJg!xp+h!xp61IfP!&/I,!4t]5SJi!xv;!wb&!wZ+jQ?D!xW;!8|5%5!8|5$SJk!xW+MQ2JQJ\!x>ZQJj!sc$!x?$!8{g/SJl!x?I\O8SJm!x?0\!}'%3SJn!x?'\O1SJo!x?0cQJjO3SJp!x@,afMO2SJq!x@3N!x@&r!x@,!8|F%SJs!#=e&t!xC4r!0}Q$Ju!sp0!xF$v!xF$SJwO2SJ!&5r%SJy!xL3O!xL-!8|{5SJzO2SJ{O2SJ|O2SJ}O2SJ~O2SK0O2SK1O2SK2O2f=Q?DQJlQK2f1!s1$mQK1f0!s1$nQK!s/$5mQ29QJ\!%b2%7XO2SK3Q!4ri05d!6Kp%SK4O5SK!4cq+!s`-]O2SK6!s`6g!s`%7O5SK8!s`7_O2SK9!s`5!6'0$SK:O5SK;!s`7bO2SK<!s`6d!s`%=O5SK>!s`7fO2SK?!s`5!5fP$SK@O5SKA!s`7jO2SKB!u^6j!s`%CO5SKD!s`7lO2SKE!tB6!u^&FO5SKG!s`7nO2SKH!tB6l!s`%IO5SKJ!s`7pO2SKK!tB6!-]p$KLO5SKM!s`7sO2SKN!s`6z!s`%OO5SKP!s`7uO2SKQ!w\6w!s`%RO5SKS!s`7yO2SKT!s`6{!s`%UO5SKV!s]4|O2SKW!s]6!+#$$KXO5SKYO2SKZO2SK[O2SK\O2SK!zr$^O2SK!zB$`O2SKaO2SK!yo$cO2SKdg04Q5SKeQJ[Q1\QAJQ7XQ5xQH?QK4g04R_SKfQ29QIWQ!|H%K4!%9?$QKeQIVQ1\Q9`!s['=QK4QKep+05b!s@$d!s@'<QK4p+01YQ!7/z+4T3SKgQ!s%'g04TQSKhQ26!,IT$KiQKhQ1tQ9dQ40QHfO!~[$jQ1[!up%kQ!sT%!~6%lO2!sV&7X!'u9$Km!,ps$KnO2g04TnSKoQKhQKj!sY$!s1$!,lv$O2O!71P%f;f:O;!tt+Q!to-!t<&9!vg$p!tj'`Q40QI2!tj%q!tj+rQ!t_%nO2Q!tD&q!tD0`!tD5SKs!#\r5!':z$2SKtO1SKu!#\r+Kt!s>%v!#O|z!#\B&SKw!#O|/o!#O|91!#O|8Kx!#WSk!%vl:J!#nIH!+{m77XO2O3SKy!%vtI!#X5%26QD!xX$!/&T&!%vy$!zJ%!/&8-!#XU+fRO2SK!'Ji$!%vp~!%vpLK}QKuQ!yXtKwQ!xcO!%|T~!%|T,Ky!+pB$K~!%|TeK{!'Ky$!%|TF]O3SL!+|#-!%4P~!%4PI1tQK3!#5}$L1!u<$eSL2!x|~!x|L!%Hk5Y!&$5~!&$5SL3!%DI+IJ!vQ~!vQN!%HK3!vQ~!vQUQIK!%:W'SL4!%LM/!1i}$L1!%@3$L5Q2~QIIQK3O!#O=&cSL6!w+0CJQ!-ovUBwQBy!$,aD!#:c&SL7!#;;-61!#;;93!#;;8L8!2x&?!s%+!+TO<!-^}8L9!#5v'!2ctx!+H,-8^!2,k$L:!s-$Q!,DEL!2%5$L:!#6b&7SL;!$,CB!1}w[=zQ=tO7SL<!sgZ:bQ=wO7SL=!trD!3CLZ<|Q<RO7SL>!sg+!wdW!#:Z$!$1D+VO3SL?!wYH!s[%L?QDSO3SL@Q8\Q!#A'+7SLA!'g_&!$0ocB!,=|?!$1%%!1}4,0f3O2SLBf3O!'58$2~QD`QLBO2O2SLCQ!-:_$4O2SLDQ=8Q1GQ@Of9O2SLEQ1HQ24f6Q!/md0LFQ1GQEif<O2SL!2RT,!tA%6!#J9$LH!#C8$LI!#=e$FK!tL%1tQFK!,KM$LJQLIO!$2T:!s+5!$2fC!s+$!4GZ765O1O1SLK!/mf$LL!2W&%!$ou+1KQL!7EG+fPp+039p+03Bp+03Vp+05Jp+05PO>SLM!wy$!#8P$!2}{wi3!4EV&6!$'7$Wi3!4EV&6!+LY$!sz%!#8V&:fQ!#80$DY!#80%SLN!#8i'O=!#N6>AJ!#OG'AJQ40QJ>O1O2SLO!#N3&LP!#N33LO!#N3-!,:0$!#N3&SLQ!#OT%?DQK8QKcQ!#Rg/]!#Rg&7Q!#Rb+6Q5xQK7!#Rb6]!#Rb&7!#Rb2]!#Rb&7p+01U!u\7!#R&']O2SLR!#R&+]!#C'%S!zo&T!#P_+j!sT$!u]$S!#Q}KrQ!t+$!sn/q!sn0!#QO6LU!#@u~!#@uK!#P'~!#P'9!3R=$LV!#P'M!#Ox2!x@$W!#JE0Q!#Om~!#OmSLX!#Om~!#Om~!#OmULV!#Om$LY!#OmeLW!#Om>Q!#O\~!#O\Z6!#3W%Z!#O\&[QL3Q!#Hd8Z!#Hd%\!#Hd&6!#Hd-]!#Hd~!yX$L7Q!#GoI!#G>O!#Ebf!#ECD!#D|f!#D]a!{J%!#DOI!#DA$!#5A+7SL^!#DA~!#DA3LCQ!#Ce$LEQLFQ!#C;1LH!#6I%_!#C10LJQL_!#B~zQ!#A{~!#A{$pB213!sb$!#Ac5\!#Ac&!/&T$L`!#Ac@LP!#=t3LO!#=t-!#A82a!#A8,;QKb!#A80_!#A8&:!#A8,9Q5xQK:!#A86_!#A8&:!#A82_!#A8&:p+01Q!#A8?_O2SLb!#A8+_!#4_%c!#A8%d!#A8/_!uR&c!#A8NbO2Q!sn/q!sn0!#A87e!#A8~!#A8~!#A8b_!#A8$f!#A8]!x@$g!#A8~!#A8ch!#A8~!#A8~!#A8Vf!#A8%i!#A8fg!#A8~!#A8w9!#3W%j!#A8&k!#A8<j!#A8%l!#A8&9!#A8-m!#A8~!#A8~!#A8~!#A8~!#A8Ti!#A8T!,3T,Ln!#A8~!#A8U_O2SLo!#A84o!#A8~!#A8~!#A8Bl!#A8&!}/$SLp!#A8D!#=t1LO!#=t-!#A82q!#A8,>QKa!#A80b!#A8&=!#A8,<Q5xQK=!#A86b!#A8&=!#A82b!#A8&=p+01M!#A8?bO2SLr!#A8+!-^7%Ls!#A8%t!#A8/!#Aa%Ls!#A8NrO2Q!sn/q!sn0!#A87u!#A8~!#A8~!#A8bb!#A8$v!#A8]!x@$w!#A8~!#A8cx!#A8~!#A8~!#A8Vv!#A8%y!#A8fw!#A8~!#A8w<!#3W%z!#A8&{!#A8<z!#A8%|!#A8&<!#A8-}!#A8~!#A8~!#A8~!#A8~!#A8Ty!#A8Tv!#A8,~!#A8~!#A8UbO2SM0!#A83M0!#A8~!#A8~!#A8B|!#A8&!}/$SM1!#A8D!#=t1LO!#=t-!#A81M2!#A8,AQK`!#A80f!#A8&@!#A8,?Q5xQK@!#A86f!#A8&@!#A82f!#A8&@p+01I!#A8?fO2SM3!#A8+f!#4_$M!/a[%M5!#A8/f!sO%M4!#A8M!t+$!sn/q!sn0!#A86M6!#A8~!#A8~!#A8bfO2O3SM7!#A8]!x@$8!#A8~!#A8bM9!#A8~!#A8~!#A8UM7!#A8$M:!#A8eM8!#A8~!#A8w?!#3W%;!#A8%M<!#A8;M;!#A8$M=!#A8&?!#A8,M>!#A8~!#A8~!#A8~!#A8~!#A8S!{J%!#A8O!#5A+7SM?!#A8~!#A8UfO2SM@!#A84@!#A8~!#A8~!#A8A!}/%DY!}/&SMA!#A8C!#=t2LO!#=t-!#A82B!#A8,DQK_!#A80j!#A8&C!#A8,BQ5xQKC!#A86j!#A8&C!#A82j!#A8&Cp+01E!#A8?jO2SMC!#A8+j!#4_%D!#A8%E!#A8/j!uR&D!#A8NCO2Q!sn/q!sn0!#A87F!#A8~!#A8~!#A8bj!#A8$G!#A8]!x@$H!#A8~!#A8cI!#A8~!#A8~!#A8VG!#A8%J!#A8fH!#A8~!#A8wB!#3W%K!#A8&L!#A8<K!#A8%M!#A8&B!#A8-N!#A8~!#A8~!#A8~!#A8~!#A8TJ!#A8TG!#A8,O!#A8~!#A8UjO2SMP!#A84P!#A8~!#A8~!#A8BM!#A8&!$Wy$MQ!#A8D!#=t1LO!#=t-!#A82R!#A8,GQK^!#A80l!#A8&F!#A8,EQ5xQKF!#A86l!#A8&F!#A82l!#A8&Fp+01A!#A8?lO2SMS!#A8+l!#4_%T!#A8%U!#A8/!$}U%MT!#A8NSO2Q!sn/q!sn0!#A87V!#A8~!#A8~!#A8bl!#A8$W!#A8]!x@$X!#A8~!#A8cY!#A8~!#A8~!#A8VW!#A8%Z!#A8fX!#A8~!#A8wE!#3W%[!#A8&\!#A8<[!#A8%]!#A8&E!#A8-^!#A8~!#A8~!#A8~!#A8~!#A8TZ!#A8TW!#A8,_!#A8~!#A8UlO2SM`!#A84`!#A8~!#A8~!#A8B]!#A8&!}/$SMa!#A8D!#=t1LO!#=t-!#A82b!#A8,JQK]!#A80n!#A8&I!#A8,HQ5xQKI!#A86n!#A8&I!#A82n!#A8&If|!#A5?nO2SMc!#A5+n!#4\%d!#A5%e!#A5/n!uO&d!#A5NcO2Q!sn/q!sn0!#A57f!#A5~!#A5~!#A5bn!#A5$g!#A5]!x@$h!#A5~!#A5ci!#A5~!#A5~!#A5Vg!#A5%j!#A5fh!#A5~!#A5wH!#3W%k!#A5&l!#A5<k!#A5%m!#A5&H!#A5-n!#A5~!#A5~!#A5~!#A5~!#A5Tj!#A5Tg!#A5,o!#A5~!#A5UnO2SMp!#A54p!#A5~!#A5~!#A5Bm!#A5&!}/$SMq!#A5D!#=t1LO!#=t-!#A52r!#A5,MQK\!#A50p!#A5&L!#A5,KQ5xQKL!#A56p!#A5&L!#A52p!#A5&Lfx!#A5?pO2SMs!#A5+p!#4\%t!#A5%u!#A5/p!uO&t!#A5NsO2Q!sn/q!sn0!#A57v!#A5~!#A5~!#A5bp!#A5$w!#A5]!x@$x!#A5~!#A5cy!#A5~!#A5~!#A5Vw!#A5%z!#A5fx!#A5~!#A5wK!#3W%{!#A5&|!#A5<{!#A5%}!#A5&K!#A5-~!#A5~!#A5~!#A5~!#A5~!#A5Tz!#A5T!#5A'7SN0!#A5~!#A5UpO2SN1!#A53N1!#A5~!#A5~!#A5B}!#A5&!}/$SN2!#A5D!#=t1LO!#=t-!#A51N3!#A5,PQK[!#A50s!#A5&O!#A5,NQ5xQKO!#A56s!#A5&O!#A52s!#A5&Oft!#A5?sO2SN4!#A5+s!#4\$N5!#A5$N6!#A5/!#A^%N5!#A5M!t+$!sn/q!sn0!#A56N7!#A5~!#A5~!#A5bsO2O3SN8!#A5]!x@$9!#A5~!#A5bN:!#A5~!#A5~!#A5UN8!#A5$N;!#A5eN9!#A5~!#A5wN!#3W%<!#A5%N=!#A5;N<!#A5$N>!#A5&N!#A5,N?!#A5~!#A5~!#A5~!#A5~!#A5S!{J%!#A5O!#5A+7SN@!#A5~!#A5UsO2SNA!#A54A!#A5~!#A5~!#A5A!}/%DY!}/&SNB!#A5C!#=t2LO!#=t-!#A52C!#A5,SQKZ!#A50u!#A5&R!#A5,QQ5xQKR!#A56u!#A5&R!#A52u!#A5&Rfp!#A5?uO2SND!#A5+u!#4\%E!#A5%F!#A5/u!uO&E!#A5NDO2Q!sn/q!sn0!#A57G!#A5~!#A5~!#A5bu!#A5$H!#A5]!x@$I!#A5~!#A5cJ!#A5~!#A5~!#A5VH!#A5%K!#A5fI!#A5~!#A5wQ!#3W%L!#A5&M!#A5<L!#A5%N!#A5&Q!#A5-O!#A5~!#A5~!#A5~!#A5~!#A5TK!#A5TH!#A5,P!#A5~!#A5UuO2SNQ!#A54Q!#A5~!#A5~!#A5BN!#A5&!uX$SNR!#A5D!#=t1LO!#=t-!#A52S!#A5,VQKY!#A50y!#A5&U!#A5,TQ5xQKU!#A56y!#A5&U!#A52y!#A5&Ufl!#A5?yO2SNT!#A5+y!#4\%U!#A5%V!#A5/y!uO&U!#A5NTO2Q!sn/q!sn0!#A57W!#A5~!#A5~!#A5by!#A5$X!#A5]!x@$Y!#A5~!#A5cZ!#A5~!#A5~!#A5VX!#A5%[!#A5fY!#A5~!#A5wT!#3W%\!#A5&]!#A5<\!#A5%^!#A5&T!#A5-_!#A5~!#A5~!#A5~!#A5~!#A5T[!#A5TX!#A5,`!#A5~!#A5UyO2SNa!#A54a!#A5~!#A5~!#A5B^!#A5&!}/$SNb!#A5D!#=t1LO!#=t-!#A52c!#>g%!#A+/|!#A+&X!#A+,WQ5xQKX!#A+6|!#A+&X!#A+2|!#A+&Xfk!#A+?|O2SNd!#A++|!#4S%e!#A+%f!#A+/|!uF&e!#A+NdO2Q!sn/q!sn0!#A+7g!#A+~!#A+~!#A+b|!#A+$h!#A+]!x@$i!#A+~!#A+cj!#A+~!#A+~!#A+V!0Y+%Nk!#A+fi!#A+~!#A+wW!#3W%l!#A+&m!#A+<l!#A+%n!#A+&W!#A+-o!#A+~!#A+~!#A+~!#A+~!#A+Tk!#A+Th!#A+,p!#A+~!#A+U|O2SNq!#A+4q!#A+~!#A+~!#A+Bn!#A+&!}/$SNr!#A+D!#=t1LO!#=t-!#A+2s!#=w$!0X%-!s$/QJneQ?DQJoQJ~!'6K/!8yz2SNt!'/U/!8s;+SNu!s@1!8m2'SNv!s@1!8m60SNw!sE0!/zg$5qO5SNx!s@0!1bP%tO5SNy!s=,!/Xh$CGO5SNzO2SN{O2SN!yZ$}O2SN~O2SO0!#Cx/8>!#Cx%!,5J'!#C~'!uh1!#D+5!sb&=!sb-!#D2/!sF&<!sF+fg!#D8>8>O2SO1!#D8'8>!#7_$O2!#D8$O3!#D8-8>!sO%O2!#D8M!t+$!sn/q!sn0!#D86O4!#D8~!#D8~!#D8RBi!#CzVBk!#Co~!#CobO5!#Co~!#Co~!#CoUBi!#Co$O6!#CoeBk!#Co~!#Cov8!%e4%O7!#Co%O8!#Co;O7!#Co$O9!#Co%8!%e4-O:!#Co~!#Co~!#Co~!#Co~!#CoS!{J%!#CoO!#56+7SO;!#Co~!#CoT!#;B$<!#Co3O<!#Co~!#Co~!#CoA!}/%DY!}/&SO=!#CoC!#=S2LO!#=S-!#Co1O>!#x++NuQN~!#A+0@!#A+%8!%e4,!#CH&!#@x6!sV%=!sV$!#@r0!s@%<Q8Cfc!#@l?@O2SO?!#@l+@!#4\%@!#@l%A!#@l/@!uO&@!#@lN?O2Q!sn/q!sn0!#@l7B!#]~~!#]~~!#]~a8@O2O3SOC!#]~\!x@%D!#A5~!#A5cE!#A5~!#A5~!#A5UOC!#A5%F!#A5eOD!#A5~!#A5wA!#3W%G!#A5&H!#A5<G!#A5%I!#A5&A!#A5-J!#A5~!#A5~!#A5~!#A5~!#A5TF!#A5S!#5A+7SOK!#A5~!#A5U@O2SOL!#A54L!#A5~!#A5~!#A5BI!#A5&!}/$SOM!#A5D!#=t1LO!#=t-!#A52N!#A5,vQN}!#A5/4!&uy&5}!#A5,!#]=%!#A55!sV&=!sV$!#A5/!s@&<Q5}f_!#A5>4_O2SOO!#A5'4!&uv%OP!#A5%Q!#A5-4!&^8%OP!#A5NOO2Q!sn/q!sn0!#A57R!#A5~!#A5~!#A5[:JO3SOS!#A,\!x8%T!#A,~!#A,cU!#A,~!#A,~!#A,VS!#A,%V!#A,fT!#A,~!#A,wD!#3O%W!#A,&X!#A,<W!#A,%Y!#A,&D!#A,-Z!#A,~!#A,~!#A,~!#A,~!#A,TV!#A,TS!#A,,[!#A,~!#A,T!#6I$\!#A,4\!#A,~!#A,~!#A,BY!#A,&!}/$SO]!#A,D!#=l1LO!#=l-!#A,2^!#A,,wQN|!#[<0E!#A,$!-?u'!#A2+!#w/-!#[F6!s`%=!s`,!#[K0!sE%!>oM'f^!#[P?EO2SO_!#[P+!%rp%O`!#AA%a!#[P/E!uc&`!#AAN_O2Q!sn/q!sn0!#AA7b!#[P~!#[P~!#[PbE!#[P$c!#[P]!x@$d!#AI~!#AIce!#AI~!#AI~!#AIVc!#AI%f!#AIfd!#AI~!#AIwF!#3W%g!#AI&h!#AI<g!#AI%i!#AI&F!#AI-j!#AI~!#AI~!#AI~!#AI~!#AITf!#AITc!#AI,k!#[P~!#[PUEO2SOl!#AI4l!#AI~!#AI~!#AIBi!#AI&!}/$SOm!#AID!#=t1LO!#=t-!#AI2n!#AI,xQN{!#AI/!0<N$H?Q5q!#AD+!$9-&!#A?5!sV&=Q5qg04UKSO!<ZK%5b!3;T%!s`%C!'65~!'65~!'650CZ!#>LOCc!#>A~!#>Acp!wZ~!wZMCbQCe!#;}~!#;}WC!%z-&OqO9!#G{8Ki!#I%'9d!#<P%r!#I%%s!#H9-9!$\|%Or!#H99tQOpQOq!#=';C!%{?%Ou!#='%CR!#='-v!#='~!#='~!#='~!#='~!#='S!/1J$!#='O!/7>'O7SOw!#='~!#='T9dO2SOx!#='4x!#='~!#='~!#='Bu!#='%!}/%SOy!#='C!~|$!~f-LO!~f/!#='2z!#=',yQNz!#='0`!#='%Bt!#='+!$Nq&!#='%Oo!s>$V!3%i%!sA%DJ!#<d~!#<d~!#<d/Bf!#<dODB!#<d~!#<dc{!wZ~!wZMDAQDD!#<d~!#<dWDE!#<d&|O9SO}QO{QO!%uh<DE!#;^%~!#;^%Bb!#;^,P0!#;^~!#;^~!#;^~!#;^~!#;^S!/1g$!$HDP!8>r'7SP1!#;^~!#;^U`O2SP2!#;^3P2!#;^~!#;^~!#;^B~!#;^%!}/%SP3!#;^Dp!#G\+`!#G\$P!'FN$!#;q/`!sL%P!'-e3P5!#;q%!#;8$J[!2H=%5xQCGQDt!#;8~!#;8~!#;8/Di!#;8Pl!#;8~!#;8bP!'JO~!'JOLDkQDn!#;8~!#;8Xo!#;8%P7O9SP8!$mS0o!$mS$pQJ}g04VgSP9!,$3'IZ!,@7$Q!s:/Y!/=3$!s:-!s?%CRQH<g04X;!s>'O2QOp!#<B&!,Gq&Hb!#iM%012cQOq!/L>&!sN0INQ2Y!/Y;,!-},%QIPQ1\Q1[Q2XQCRQ>!'dy~!/QF~!#3H~!#3Hi!#P{EH!8}5+!#3NB2~QD4Q!2Rq$1[O2SP:O2!#3P$!,JY[!s+$!wexO7!z@,>xO3!/S{+9QO{!{84}!{80|!/@E&!{86!/M2+!{87Bb!{8~Kx!/EM~!{8~!{8~!{8-!#DU$!{8RLQ!{,~!{,n!3Z/$3!/Gw+9QP6!{,3J:!{,/P7!,L$&!{,6!,XZ+!{,7Dc!{,~Kx!,Q0~!{,~!{,~!{,/j!{,Vv!{,~!{,o!2lP$3!,SZ+9SP;Q?DQJqQJ|Q!7?S,fM!7?P$P<!7?P1SP=Q!,@s'!sN%TO2SP>!,@}$P?!sD3XO2SP@!7?M$PA!sD3aO2SPB!7?J$PC!sD3jO2SPDQ1P!=PA'!,2B%!tW$EQ1GQ!Bj/$2y!s+${!sg22gO2SPFQ1PQ5tO1SPGO3SPH!sL3!t5$I!sL$zO1SPJO3SPK!sI0lO2SPLQ1PQAXO1SPMO3SPNO2SP!vD$PO2SPQO2SPRO2SPSO2SP!v5$UO2SPVO2SPWQ!0;_$!,:3$e!v}&X!s9$HQ1<f0!w02pB0138SPYp+05YQP<fEQ1OQ6!=Ak$fQ1OQ2!-9]&6Q?DQP?QPV!t43!tT$Z!t40V!t&,[p+05UQP>fEQ1T!t&-T!t&3AQPU!t&3!xI$\!t&0]!t&,]p+05QQP@fEQ1X!t&-X!t&3CQPT!t&3!y/$^!t&0h!t&,_p+05MQPBfEQ1a!t&-a!t&3EQPS!t&3!x^$`!w@1!yx,b!yx'!t;'ap+05IQPDfEQ1j!t;-j!t;22wQPR!t;3pO2SPb!xU3!7GV$!t0'cp!0lI$vfEQ1p!t0-p!t03yQPQ!t03sO2SPd!t00w!t&,ep!1CM$xfEQ1s!t&-s!t&3{QPP!t&3zO2SPf!t&/2!u--gp+05@Q2zfEQ1z!t&-z!wM3HQPOg04YMSPhQ1<QPF!0IR/e!0IRh!~{$!0IR2!09X+!0IR,a!0IRHPig04YkSPjQFv!<`-&1QPGfIQ2gO1SPkQ67!uG$GO2SPlO6QPH!vc&PG!vV/PG!vV'QPl!,Ot%gO2f0O6SPmi3Y1ApB213Y!vN$KQPNQ!vI&I!vI&PiQ!tV&j!tV'JfIQ2jO1SPn!tV'JO2SPoO6QPK!tV'J!tV0J!tV,o!tV&j!tV'p!tQ&!tH&L!tH4l!tH'MfIQ2lO1SPq!tH'MO2SPrO6QPN!tH'M!tH0M!tH,r!tH&l!tH's!tH%!%B>8q!#Si$tQJ{QGZ!tl&!sg$!<|+$2\Q1NQHF!s2%!0KR$2eeSPtO2SPu!z%0f!z%ib!z%-HN!yr0b!yrJv!vs&Pt!vs&1P!:{l%HNO2O1SPwfJQPtO1!w$'w!|^$!#:6$PuQPw!0N,'!sa,RO2SPxO1!w@/JW!w@'g04[5!uN$!sZ$1PQPx!,]=+!0O~%1<!#]?$Q1PO2f_O8QJef0O!95O$Y!so$V!wW$yQJzQG\Q5~Q!0~R%B!2yW$f0Q6DQ8on01138!:st&i3Z1e!se$ZQ1NQ2`f0O6Q8og04[RSPyQJh!,ug$2136i3[2H!2sq$[!,Xh$fGf1g04\1SPzf1Q2mQ2nQ6sf0O5O2i3\2Hr!sU$\pB0120!ya7O4O4i3]4HAF0!t5$]i3^4HD!/kO$3^i3_4HAF!+}g$_i3`4HDI!s4%!#e:$]!sN%!sF%!s>5i3a3HB!sW%ai3b3HB!t$%bi3c4A01b!s4$ci3d3Hm!{Z%d!uf'e4__rc!s4$!vD%di3f4Hinv!s4$f!-+111!-+]16i3g3Hf!uz%g!sSEh2HR!s2$h!sRC!vn$3!-2#1!sL$124!sL$213Zi3i5Hacc!uL%ii3j4Hac!uF%ji3k4Hsok!s4$ki3l3Hf!v&%li3m3Hv!s3%mi3n5Hpin!sk%ni3o4Hsc!vo%oi3p4Hsc!t>%pi3q2P!tp%qf0O1Q23Q8qO1!7cM,!:q>%!7`/,!7`A'!7`S'!7`e'!:n^4!7aC'!7aU'!7ag'!7ay'!:lr3!:lQ/`!:lQ3P{Q!:lQ+P|O3SP}O3SP~O3SQ0O3SQ1O3SQ2O3SQ3O3SQ4O3SQ5O3SQ6O3SQ7O3SQ8O3SQ9O3SQ:Q!:A81Q9!7yo0VQQ8Q!:'81Q7Q!:&[1Q6!5J1M!8X[~!8X[R!#r`5!s%,!,>p0!8MZ%6O2SQ;!2l:2>VO3SQ<!,?C39!s/'1!s+$3Q<?!2lc,SQ=!,?`'SQ!9sY&!8J:+!8MZ3!8N{'!tG+;{O3Q!sm0?!s[&!s/+!sv5!t9+!tBG!9st'<GQ>Y!t7+!t4s4!vZ,!t4-SQ@!sk'@!t7`!snK!#UM$!#<f0!s$USQA!#V8'!2qq4!4WF08Q<KO4SQBf8!2r-/!-LM/M!sC08!si4!7L&$8O2O4O4SQC!2ri,<J!4XQ2I!ss2!s2+SQD!sf%E!#tvB!,BZ:QQ<eO7SQ!3M7C!9qLD!9aS]4O2SQG!2r_2Q!3ZzC!9p_D!9o'r<jQ<fO7SQI!sH<i!8Jdz<mO7SQJQ!9k/t<t!9$p$<y!t$E!$-dD!t3;s!69C0!$-^[!2<5V!$g<$Q!'s@&SQKQ=5O7SQL!uD[!9gu;BO6SQMO7SQN!$0VB!9fc<CO6O!9f`5O8O8SQO!$0$a!242%i3r4__x!-OK$r!s:$!$0B0B!8jnEB!9#9T!s%+!,KL$8O2SQP!6<e+FKQ1tQ=!8Ib$QQO!1ZY&QR!sG%f5!,L>1QS!$1j,Yf!:+Y$QTf7!9e<2SO2QQTO2!8L015!tQ%Uf8!2rH$!sW&:!$wa$QVQQU!sZ'!6=<&1tf;!9$;+SQW!-e#':nf;O2SQX!8L26f;!3qT$Q!9ZF&Q1GQQXQ2~QQY!6>62C!tp,8!sz%Zf;O!8Lf4QZO2SQ[f!1Wt$!,Ov$<O2SQ\!sJ,1Yf:!9gH$fGO!6>d&<!vf3]!sW&26f>O2SQ^fJO2SQ_!tt$^fLO2SQ`!vY+f=!8l<$Qa!tt&>!#zG$Qb!$62$QcO2fN!$5yK!s+>SQd!s;2!$6NB!2:n,3r!$6`4!s+$!9%@J=QQ=SQ!7'j'SO!7'j$SQe!8N-+!9%&'!9e>8!s`,!9eH/fK!8N:Ni!8N?$OSQ!>%?$!#n%$!8NB~!8NB^=]eQ!9bJ2Q5Q!9K%1Q4!9K%2Q3!9K%~!9K%>!#4X9!#Fu0!8qD+GQ!9Jw-Qg!#Ej&!s/~!s/I!#G8H!#Fm7!#Ev&!#FK36!#EV,6!-ks1!#F43!sl'6!#F>+!sZ0!#F1$h!#F1B!#D,D!9IvD!9HBr=wQ!9GR>=vQ<R!#D&ue!9Fb?=xQ!:3b$!tDrl!#DC$=!#DCg<u!#BGY=z!9D?G!,i6:A!#EKi!#DWD!#Cu,!9C<:!#C>g!#C&Yi3s5__p!-nF%s!#5bV!#>u$3!#>u0!#B%/2f5O2SQif5!,h}/Qi!#BS33f6O2SQjf6O2f7!sP%BKQQj!#A8,9Q!8go$!#A$1!#C-&!sN+!5kj&!:At%Qk!sX44O2!:%W6Q1Yf6!#E>$l!8gz7QlO2f@!s:$!8gz$Q[!9CF&!#A^$=!:$k&!s7'!ss$mfGO2QQ]QQ_Q!#Ah1dO2QQ!3%c%1tQQb!9Ca'=!9Cap!#AeT!#AYY!s+$sf0Q>9!#A\+H!#A\%!9Cq2!9Cf;!s],!9Cp,f@!9CrX^p+04cO!$/G$!$SMv!$4k&>>eQ!9C$2Q2Q!9A[1Q1!93o~!93oz!~e<!s%%!#^p,!#\mD!#\ND!5h?,!#R>jp!#R6~!#R6>!#R+/VQ!#Qz-nQ!#L:~!#L:@Q!#JW~!#JWk>TeQ!9=@2Q0!|O~!|O~!#njR7O2!s7&!#nY+!#nG$5Q<GO3SQoQ!9=C0Qp!#Ip&p!sz3!-/X/?O3SQq!s\+r!sS3!#p0'!#LO'Qo!6;C1Qs!t9'!s/+r!tK3!s/?!tB4!#mY+FQQqO!#ng2!t4j!9?d+G!t4/SQt!sY't!t7`!snK!#ngh!#6rM!9=9D!9<2D!#NBD!9:gD!99LD!:Xar<lQ!97{>>eQ<q!#MFutQ>fO7Q>h!#jc}>g!#L>~!#L>;j!#L>}!#=>`!#6zU1GQ!3[2'!9511>k!#=D,Q!#h#18!#h#$uf7!8=n$Q2~QQkQQu!#LK39!#gx$v!s,%w!#g{&QVQQv!#KL,=Q!#g_&QX!9gd%!6~1&!6~R%!#L,%7O2fAO!#gA4>p!#g81>q!#g,%!#f{1>!#f{,!#K]1QaQ1tf>!94m0>!#Ko$1tf=!t+&!#K\~!#K\?!#A/_!95,$!#f$-!950B!#f%0!95:&!#f$W!#KE-!#BL~!#BL_reQ!94k2P~Q!9,t1P}!9,t2P|Q!8r_-!$4T+f0Q23Q?:!;7+4P{O4eQ!8r>BQ!8r99Q:O3O4SQxeQQxQ!8r4$!8q|'P{Q?AO3SQy!8p25QyO4SQzeQQzQ!8d8$!7b9$!7`2&QA3Q!7W\$AYQAZQAmQAnQAqQArQAsQAtQAuQAvQAwQAxQ!7GR1!680~!680[!#EOM!#Bb'!3zD+FO3SQ!:5f,!#D41|!#@b&!s/\!#A@8!$0N=QB!8Sh/2Q!$/V/!#hy/J!$/Q:f8Q!$/S&}!#Qdd!7AVD!$/4VI{!$/%1!#@/Y!$,s=lQ!7B6_QJ!$+q>!7B6vxQ!7AH?}Q!7@s~!7@sGI|Q=5!#ho\bQQM!sd-!7A+0O8O8SQ~!#BF~!#BF|!#XU-1tf8!<L8$!#B>,!#gv$4!$#m1R0Q:fQ=C!7A$'=A!$%Q/=F!#AY$!:hF/BQ2~QQw!#AA+!#AZ$Qw!7@s29!$%5'8!#i>1!#fA':O2SR1!$%_$GQR1fI!$+B,!7A3O!s+/SR2!#A6~!#A6;BQ!#el+Z!#el&!7A84!7A-=!sb,!7A8&fRp!7A:>0p+055OKSR!-dX-!6Fd~!6FdlBVeQBXeQ!7?@3!71]-!6zJ1BuQBvQ!6p5~!6p5~!6p5+!#>vVQ{Q!7Yg-R!sP'!s/]!#>]8SR!6QW+!#=Xf!$Ef,!#6^~!#6^~QPQQRQ!#3]~!#3]:Q!~7~!~7{C7eQC8eQ!6no3!6aw1CHQCIQ!6[,~!6[,~!6[,+!yP?!|Zr!#qr-!|Z~!|Z~!|Z$n!|Z~!|Z~!|Z~!|Z<NeQCOeQ!6Yr&!4e]0Q!4cw%!3NY$!3NF&!2wK22!3DWL`Q2!3DW3R6QFgQ!3A%+R7dQR7Q!3@|3!sN%!3@|0!3?`;Q!3?[%MO1SR8Q!3:~'!3?[,9MQ2!s4-!3?`&!3?X'!3?P'!3?H'!3?@'!3?84!3?0&Q9LQ!3;S;R9Q!39}$F{QF}Q!3,'$G2O9SR:QQy!/MV%67Q!3&f3!sF$O4SR;!#Fs$G5Q!3&a1!v<%!3&E/R;!3&E$Q!2~[8!2|^6!sl'!2|^6QG!2zv$CQR:O1SR<!2|T7QGEQGFQR!9r7$2`O3SR=Q!2{x3Q!2{s0R:!2K72!2{Y6QGL!tJ&>O2!2Tp%@!sj&O!s@&?!2{JIGQQ!u80R=Q!2yTB!ts5!2y:7!tk-!2y:%!tc:!2ViM!2xx0N!2xx&R@!/SB$!2x3-!2wz2!2wk$!2w_/`Q2[O3SRAQ!2wE5`!w{&B!2wE+RCQ!2vqZG`!w,5!2t{A!w,5!2ta7!w,-!2ta%!w,4!tR'cQR<!2s&,R=Q!2rnB!tR5!2rn7!tR-!2rn%!tR2!xQOeQ!x=+!2qg,!2qV2!2qG$!2q;$RAQ!2py-RCQ!2pMTGmQR<!2nn,R=Q!2nQ?Go!v;6!2ld7!v;-!2ld%!v;3!t@,!2lP>Gr!t@6!2jq7!t@-!2jq%!t@0!wSOs!wS,!2ij,!2iY2!2iJ$!2i>$RAQ!2h|-RCQ!2hSTR=Q!2h6?G{!v%6!2fI7!v%-!2fI%!v%1!s~/NQG}!s~6!2dj7!s~-!2dj%!s~-!w#O~!w#+!2cc-!2cR2!2cC$!2c7$RAQ!2bu-RCQ!2bL\H6!ug5!2`P5H8!ug-!2^b&!ug0!uI1!sf'!2^b$MO1SRDQ!2]N+RE!2]NJHBQR8!tG$!2[P8!2[6/RDQ!2Z]7RE!2Z]/NQR!<3}&2MO!2Z]1N!2Z]'RDO!2Z]<M!%6+&;!sj$dO3QRD!%3Q'RDQ!2Y=$N!2Y=3!2X{0NQ!2XJ+!2PU$!2L+$HVQ!2Dx&!2D:&HYQHiQHkQHrQHsQI4QI6QI<QI=QIAQIBQI~QJ0QJ@QJAQJGQJHQ!/wWLJJ!zD+!/vP-!/v?2!/v0$!/u|$RAQ!/ub-RCQ!/u9p!/tw0N!/tw/!/t2-!/sy2!/sj$!/s^$RAQ!/s7-RBQ!/rg'!/r>E!/qz=!/q`0NQ!/qG/!/pY$!/p3$!/oy$!/oq$!/ob$!/oV$RAQ!/o2-RBQ!/n_'!/n0=!/mz4!/m`0NQ!/m`/!/lq$!/lK$!/l9$!/l1$!/ky$!/km$RAQ!/kI'RF!tZ'!/jp&RGQJzO2SRHO2SRIO2SRJO2SRKO2SRLO2SRMO2SRN!/jA,RN!/jA'RM!/jA'RLQ?DQK5QKd!'uP0!/a7+!'uP,!/a21sQK}QL2!&%V2!/Hw~!/Hw%!&%/<!$dIG!%,N+6!/H09RO!#W]+h!&%fd!$~^E!$6eZ=z!/F5$RP!#ru\<RO7SRQ!trD!${6ZQK!%'B$RR!sgZ<|Q<jO7SR!77t+!/F$0O!$]Ez!ynA!$6H-0f4O2SRTf4!$\?/R!+$>$RUQR0!#rw%6O2SRVQ!4kR$9O2SRWQ1GQD5f;O2SRXQBNQ1GQQmf>O2SRY!s3&@O2SRZ!tB-!$89$!$ty$R[!/FB$R!&q5%1tf9!4F9$R]!$Za'R]!/FL$R^QR!&qJN!#]>T!#]25f0QLL!#s#'!14g$!$Ym+!$YX4!sH$!/Ff/fm!/Fh:Kp+05POBSR!&+d$!&,f~!&,f:!/FB0!/E,dLUQLXQ!/7?4!/6p~!/6pC!{m9!#6+~!#6+Y!#5eD!#5Ff!#5#D!#4`-^!#4`~!#4`I!#46$RVQRWQ!#3p$RYQ!#3\1R[!/6c$R!,ca%!#3H&R^QR`!#3=~!#3=6Q!~1~!~1D!/6h/!/5~dLeQLhQ!/$84!/#i~!/#iC!~1~!~1~!~1~!~1On!~1~!~1s_O2SRa!~15a!~1~!~1~!~1Z!/#a/!-~wdLuQLxQ!-q14!-pb~!-pbC!~1~!~1~!~1~!~1O~!~1~!~1sbO2SRb!~15b!~1~!~1~!~1Y!-pZ0!-opdM6QM9Q!-b&4!-a[~!-a[C!~1~!~1~!~1~!~1N!-a20!~1~!~1gfO2SRc!~15c!~1~!~1~!~1Z!-aS/!-`idMFQMIQ!-R{4!-RT~!-RTC!~1~!~1~!~1~!~1OO!~1~!~1sjO2SRd!~15d!~1~!~1~!~1Z!-RL/!-QbdMVQMYQ!-Ct4!-CM~!-CMC!~1~!~1~!~1~!~1O_!~1~!~1slO2SRe!~15e!~1~!~1~!~1Z!-CE/!-B[dMfQMiQ!-4p4!-4I~!-4IC!~1~!~1~!~1~!~1Oo!~1~!~1snO2SRf!~15f!~1~!~1~!~1Z!-4A/!-3WdMvQMyQ!,}l4!,}E~!,}EC!~1~!~1~!~1~!~1N!,|t0!~1~!~1gpO2SRg!~15g!~1~!~1~!~1Y!,}=0!,|SdN7QN:Q!,nh4!,nA~!,nAC!~1~!~1~!~1~!~1O@!~1~!~1ssO2SRh!~15h!~1~!~1~!~1Z!,n9/!,mOdNGQNJQ!,_d4!,_=~!,_=C!~1~!~1~!~1~!~1OP!~1~!~1suO2SRi!~15i!~1~!~1~!~1Z!,_5/!,^KdNWQNZQ!,P`4!,P9~!,P9C!~1~!~1~!~1~!~1O`!~1~!~1syO2SRj!~15j!~1~!~1~!~1Z!,P1/!,OG[NgQNjQ!,A\4!,A5~!,A5C!~$~!~$~!~$~!~$Op!~$~!~$s|O2SRk!~$5k!~$~!~$~!~$Z!,A,/!,@CMRKQ?DQNtQ!,=}aO4QO5Q!,0O4!,0$~!,0$C!~b~!~b~!~b~!~bN!,/W0!~b~!~bf8>O2SRl!~b5l!~b~!~b~!~bY!,/x0!,/6dOBQOEQ!+yK4!+x|~!+x|C!~1~!~1~!~1~!~1OK!~1~!~1s@O2SRm!~15m!~1~!~1~!~1Z!+xt/!+x2dORQOUQ!+jO4!+j$~!+j$C!~1~!~1~!~1~!~1O[!~1~!~1r4_O2SRn!~15n!~1~!~1~!~1Z!+ix/!+i6nObQOeQ!+[A4!+Zr~!+ZrC!~;~!~;~!~;~!~;Ok!#=F~!#=FqEO2SRo!~;5o!~;~!~;~!~;Z!+Zj/!+Z$d!+PG:!+Ox~!+OxC!~1~!~1~!~1~!~1Ow!~1~!~1r9dO2SRp!~15p!~1~!~1~!~1Z!+Op/!+O-e!+Fr9!+FK~!+FKC!~1~!~1~!~1~!~1NP1!~1~!~1s`O2SRq!~15q!~1~!~1~!~1Y!+FC0!+EF'!+=2;RJQ!'{p'RIQ?DQP=Q!'wz'PXQ!'wM?nO!%Ri$!'wM3PZQ!'w&?!s_1!'w&,P\Q!'v_?!s_1!'v_,P^Q!'v<?!s_1!'v<,P`Q!'u`?!s_0!'u`-PbQ!'u7?!s_1!'u7,PdQ!'tl?!s_1!'tl,PfQ!'tI?!uZ1HQPOQ!'tD1!'oW$R9!'rQ-QPkQ!'r?&Pm!yj$!'qbBR9!'qb-QPnQ!'qP&!'px@R9!'px-QPqQ!'pf&!'p6FRFQRHQRA!'k]&`!s+$!'k]%8oQ6D!'k]0pB!'kX'[!'kX%QPyQJf!'kS+!sI$[!t'$GQJzQRB!{r$uQJw!u8&!2F]$:uQ!'o=$R9Q2]!u8&1VfJQ2]O!'o,&1VO2SRrO6QJu!wx&1VQP[QRr!'n#/!t$'v!t$4a!t$'PQ2bO1SRsfJQ2a!t0+Rs!'p7,JvQRs!%cd+sQ!'zk-c!'tA'!%e;,RsQ2!7r:&2b!%e;1Rs!%e;'2c!%e;0Jg!u3,!5?9%V!'ny+Q!'nt$n!'nt-!sJ$!'nnA!sv$]!s+$^!s+$_!s+$`!s>La!s+$!'n8%!s+$!'n1%!s+$!'n%%!s+$f!'lxF!'mrD!s+$!'mli!s+$i!s+$j!s+$!'mY$l!s+$!}<%n!s+$o!s+$!&~#$qf0O1n10213812001021113Z1112!ux%!+:`$0i3t2LF!s8$ti3u4L12!tl%ui3v4L1!2}J%v!2vh1!'p\5w4L10!xb%w!'q2Dx4L14!sT%x!sT?!'rw$y3F2!2|<$yi3z3F2!w$%z!t6E{3F2!2{t${!sSE|3F2!tb%|!sSE}3F2!|I%}!sSE~3F2!vh%~!sSD403F21pB0140!sSE13F!wx%41!sSE23F19!sS$2!sSE33F18!sS$3!sSE42F!t#%4!sRE52F!s~%5!sRE62F!v%%6!y<D474C76rpB2147i483A01!s3$8i493A0!~L$49i4:3MZ!|G$4:i4;1T!s1$;i4<2Z!sr$4<i4=3Z!??b$4=i4>3Z24!s3$>i4?2Z!|J$4?!sR'@3Z!&9Y$4@i4A3C4!sl%Ai4B3C7!sl%Bi4C2C!s_%C!uS$Ri4D3SST!uT$D!~d7!v$/!s+$S!sLHT!sLHU!sLHV!sLCi4E3SSS!u;$E!sSEF3RT!uu$4F!sS?!x>%G2A!~S$4Gi4H2A!t`$4H!s^+0!vHH0!vHH0!vH~!vH+I2A!{2%I!sREJ2A!s2$4J!vFEK3HFK!yp$Ki4L3HHI!s3$Li4M3Hfl!s3$Mi4N3HKF!s3$Ni4O3HIN!t/$Oi4P4HOU!zG%P!v1Ci4Q5Hstrm!sU$Q!u@ER3HPB!sS$R!sSES3HHD!sS$!{RDi4T3HPV!sS$!{YDi4U2HW!sR$!x=Di4V2H!{8%!xCFW3Hsp!sS$W!wpEX3Hol!sS$Xi4Y3Hao!s3$Y!w;EZ4Eout!sT$Z!sTE[3Ein!sS$[!u8E\2Lh!sR$\!sRE]2L!uc%]!sRE^2Lw!sR$^!v7E_2H!~u%_i4`4HGR!yu%`i4a2MF!s2$a!t@C!s+$O!sLHP!sLH!{CD!wOC!s+$R!sLH!#4_Ci4b2Zs!v$$b!sxH!#8U~!#8U/!#M5'Ri4c2MP!tr$c!y6Ed2M!|t%d!tRH!#;C~!#;C[e3Hsc!u;$e!sS'!#@-<f3HS3!sS$fi4g3HRZ!s3$g!xiEh2H!#6A$!#Jr+0!t4;i3E!#3]%ii4j3Hpd!s3$ji4k3Hlf!s3$k!tAEl4Hao!s4$4l!u~Em3P!#G`$4mi4n3P!#G@$4n!s`Eo3P!#Ei%o!sSEp3P1!t$%p!sSEq3P!#Gm%q!wb?!sS%r2P2!sR$r!t#Es3P!#M,$4s!sSEt3P!'\P$4t!sSEu4HSPL!sT$ui4v3HFR!s3$vi4w3HA!#5_$wi4x3HDI!s3$xi4y1X!s1$!?LT$bi4z2m!t@%zi4{5regs!x6%{i4|4reg!#3L$|o").
Qed.

End Walk.
End FXG.
