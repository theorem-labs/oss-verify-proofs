(*            (P deflate_huff,           ): deflate_huff on the dsl PLAIN image (D6P), the loop blocks; the P twin of
            's D6U/DeflHuff6u_1, walked on P's code (AddrP.f_deflate_huff, 0x3b8 bytes; no UBSan checks; frame 80;
   flush_pending inlined at each FLUSH_BLOCK). The cfg [dhCp], the callee-saved register invariant [HREGS], and one
   lemma per straight-line block: the lookahead test (+0x5c), the return from fill_window (+0x6c), the literal step
   (+0x74), the FLUSH_BLOCK(s, 0) set-up (+0x108), and the inlined flush_pending of each of the three flush sites, in
          's D6P/DeflSlow6_6p style (fb1b .. fb1e): block_start := strstart and _tr_flush_bits, the length and memcpy,
   the stream / pending updates, and the loop's avail_out test (+0x50). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_5p DeflSlow6_6p.
(* the generic (K, FR) kit last: its region / DI lemmas shadow DeflSlow6_1p's slow-frame ones of the same names *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p
  Lmatch6_runp FillWin6Ap FillWin6Dp DeflBlkApi6p DeflKit6p DeflCall6p DeflHuff6p_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflHuff6p_1 () := KReplay.lz_vm "#%YgC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P9DeflKit6p2DI!sue!t|$Huff6p_M=DHUFF_FRAME6p!t'r:!t''6pC;!t$o13FXG5HREGSC56Stdlib6ZArith6BinInt1Z2le!zq>Z01C!xmx;ds_strstart!tN@2!tNy<ds_lookahead!v;<3ad!sC>mul!tky9ds_w_size!wC~ym_next!t0y>ds_lit_bufsize!#3k15Logic3and!~V^!tN@:!uX&en!x-=2lt!xJ=powI!zU?!u-m6ZIface7arr_get!yh~indow!t-y?ds_dyn_ltree_fcC9!t4Z2E17BitsLib2BR!#6g`2DP5DPImg5psegs!#9XoFd!supRZ!w^y7ds_prev!t+}head!t+}strm!#3C72eq!#3Bz<ds_hash_!#4h;2ex00I8!tKZ6CatSim6msteps00C!so[8PropExec4mkstK!#CrC!#E/,!uC-4True!#=}]!{5+6Segs6p7s6p_romC<!swc!#@Y34Walk6lit_pc!t~e!#Bb/7hlit_st!wSfgetr!#5V^:SymEx2Expr2zw!#Hn;4bool00!t8_9!t8%Tac6reg_inK!t;<list!#K;-!sF81K!t{A2!#8ef6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#4Kk9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#FV7notK!#S\B2!vDf5cell!xyi8p!#DM%!u/<3na!~_?!sE$1!#G;wlen!uZh6p!#AA$!srjhea!z_aZ!#43&z!#43q6p_strm!tkh9zsl_input!#<_iBlkApi6p8zsl_outA!#Gnn6RZmisc!syo3CST!uqr5rod!#\3f!ts-GDo!#R&<sub!#4W75proj!#D#e:TreesRod6pAtrees_rod_clear!#^jk!vZ';got6p!t'%!uK=2!#47r3arr!#K4x8cs!|n&!x-;6of_natC!#9I;length!tmy:cs_out_!#PR{<cs_avai!~k$!x@86eq_in!#Svo<region_facts!#5~g6zp!#Elc!sr'5zp_i!#;:`!}H'@!#B#$!}G$apart!~Lp3R!~>g!sw-9trod_ok6pI!#Qa<0I4!|8&9micromega:ZM!s1';!|M%!tY$!#oE=!#Kx$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#QR=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#Yk72eq!#S4C1!t:A=!t:0C!zh<4find!v^E!w%F7!#^K8or!#W+`!#4['5tr_lo!sqlhi!sqh8tr_sdes!#\`jSlow6_1p6wf_lbs!#4/?3!sD@!|nF5!u'p2p4hide!szr6hidden!#=vn9dsh_flush!s|o8!#<;%i!|{6;ZifyClasses;rew_iff_rev!#@`2Peano2lt!siB5mkrelI!#St?0!#D`24Znat5Nat2Z6inj_lt!#6\H5!#E1;3fs!#Br,5Lists7ListDef3nth!#:2<prod!$'[f!#Is/3ZRFK!tAA1!uB=sndC!#jB?;bv_unsigned!~Kvwsz!$'e`2DP2Zd4DS6p;ds6!#ZQ&!#\8e4cell!tkl=!tk$!$'d&!s}l>!s}$!$';+!s~kA!s~$match_!#Ma~?ds!t41!u7k<!w6%ym_buf!s|vend!y2s!$,S%!#4NH1!#O}78!#O}$_r!wt}!$$`+dl!t4~yn_d!$%n&!t4~!t4'!uB{=ds_bl_!u@~!t21!u>{;!t2%coun!$0\y!$%n%p!t+y8ds_dep!#4um;LmatchModel2wb!s~x6wb_ge!~p7!#U2:2!#3DC5Psatz06!sOK2!tLN1!u|x8wb_range!#aD<modul!#fl<9mod_smal!|+m!#d2%5wrap8!#?T^9Bits!u^$:!sr$_mod'!#Hpoapart_ij!tt_:FillWinMem5!#^ri!#FD/:zr_!#b^$s!x4<8eqb_spec!#H0;7reflec!#I}5!#lg+eqbK!#I496Forall02I!#Dl^!$+n$8sidecond!#U^`!st+c_deno!#dz_!$-X+3mkE!#J2<app!t5i6NoVals!#JUq3dfF!u}jF0'K!xYo5!st_!$4Q,4e!#`L$!sto3!u`p!stg6!~O%01!u^p>!stp9!vTp1K!$^3?5Instr;branch_!sX$!xrq1!#Rue<cell_read_a!$=pe3rd!#r4_!$=o-ed!$3%C1!$bU:?!s<26BvBase=bytes_le_to_Z!#AjJ5!sOK7!#kGE6!#B_M3!#;>;7add_0_!$A{_7TreeMem8wb!xo$1!u]K4!#ek=3Pol!$eu>1Z!uL5!#`c,9is_nonneg!uq<>pow_po!sND:pow!sJ'!vDgp!vD%4!#?UB1!#>_e9scs!#>`n=!tj%_of_rev!#qe73and!u2a!t=,7pins_okI!#5Dn0!#lyD4!#4%jvv!v#i8vb_go!#Ak^!#M`?p!#M`&!umi3vf!xoj8f!un'!yfirg!su$!#I?e!#@4&!#I=f7flat_ok!sqf6sok_ok!#:mJ>Riscv!sE+8store!tXb!w5,>symex_!s{'I!#r>8e!#qTEe!#rbA7!#sM%!sMB9and_morph!#dU8!#t7$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#u5Dapp!#X2<to!$:P$!u$Aeq!v=$!}Ki!|T&!}Kj;!y<&ou!#jZb3!$]_7dhCp!#H}e9sym!$|/%1!#3Ffsentry00K!srm!#MHp<I!vSp!#6#f3run!z3j!vP$!ti%!$t'=N00!#{N@5bv_eq!#8Rfregs!#8Rj_reg!#;yjchang!$[f`!st-sr_pi!$_:`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#I+d!vF+_log!#T@[7CatExec6wbytes!#S-RZ_to_le_!sc%!#4Mh6szwrap!}OA4BvWf!#bAq5dfF_0!#s1xpb!t{w2!#mHnBDI_st!$++~!$++%@se!t5j!u<6>!u<%!%0b~te<se!t1f!#ql6!u4%pb!u-y?set!$k;/!#unq7arr_se!%4x}!u3/3!#3#$7tactics<f_equal_help!||smm8_8!xXvfcK!vJx7tree_id!#}3m!$v;+4toff!s~v5t!%<W_!x%96addm16!s|r8sx!s~b!x,@;set!$2]~!y7'!t+n!~a&6wrap!w5g!#7y4!$A<&!#7y}!t1c!u46?!u4%!$BK+!u5x=se!t2-!$Xw9x!%3bf!uP,7DI_eqs!wWz@set!%@W0!#Zr7!#8C%2!#VYu9HREGS_via!$Al;tra!#L\g6s!%EH$!#NDg:!%3H$_sub!#soE!$\y85False00".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* stops: every block boundary of deflate_huff and the four callees. *)
Definition dhCp : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrP.f_deflate_huff + 0x4c)); (addr! (AddrP.f_deflate_huff + 0x58)); (addr! (AddrP.f_deflate_huff + 0x68));
       (addr! (AddrP.f_deflate_huff + 0x70)); (addr! (AddrP.f_deflate_huff + 0x104)); (addr! (AddrP.f_deflate_huff + 0x138));
       (addr! (AddrP.f_deflate_huff + 0x150)); (addr! (AddrP.f_deflate_huff + 0x174)); (addr! (AddrP.f_deflate_huff + 0x1c0));
       (addr! (AddrP.f_deflate_huff + 0x1f0)); (addr! (AddrP.f_deflate_huff + 0x228)); (addr! (AddrP.f_deflate_huff + 0x240));
       (addr! (AddrP.f_deflate_huff + 0x264)); (addr! (AddrP.f_deflate_huff + 0x2ac)); (addr! (AddrP.f_deflate_huff + 0x2f0));
       (addr! (AddrP.f_deflate_huff + 0x308)); (addr! (AddrP.f_deflate_huff + 0x32c)); (addr! (AddrP.f_deflate_huff + 0x374));
       (addr! (AddrP.f_deflate_huff + 0x384));
       AddrP.f_fill_window; AddrP.f__tr_flush_block; AddrP.f__tr_flush_bits; AddrP.f_memcpy] [].

(* the callee-saved register invariant: s0 = S, sp, s1 = flush, s4 = 0xffffffff, s5 = S + 5888 (sym_buf's cell), s6 =
   S + 212 (dyn_ltree) *)
Definition HREGS (S flush sp : Z) (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw (sp - 80) /\ getr R 9 = zw flush /\ getr R 20 = zw 4294967295
  /\ getr R 21 = zw (S + 5888) /\ getr R 22 = zw (S + 212).

Lemma HREGS_via : forall S flush sp R R' L,
  HREGS S flush sp R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 20; 21; 22]%bv = true ->
  HREGS S flush sp R'.
Proof using .
  intros S flush sp R R' L (A8 & A2 & A9 & A20 & A21 & A22) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X20 & X21 & X22 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

(* the tail's (and the tail flush sites') invariant: s0 = S and sp only *)
Definition TREGS (S sp : Z) (R : bvmap 5 word) : Prop := getr R 8 = zw S /\ getr R 2 = zw (sp - 80).

Lemma TREGS_via : forall S sp R R' L,
  TREGS S sp R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2]%bv = true ->
  TREGS S sp R'.
Proof using .
  intros S sp R R' L (A8 & A2) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & _).
  unfold TREGS. rewrite !Hfr by assumption. split; assumption.
Qed.

Lemma HREGS_TREGS : forall S flush sp R, HREGS S flush sp R -> TREGS S sp R.
Proof using . intros S flush sp R (A8 & A2 & _). split; assumption. Qed.

Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (20, ELit 4294967295); (21, EAdd (EVar 32%nat) (ELit 5888));
   (22, EAdd (EVar 32%nat) (ELit 212))].
(* S, sp, flush and s4 pinned: the literal step pins s5 / s6 to their own variables *)
Definition HPINST : list (Z * expr) := [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (20, ELit 4294967295)].
(* the tail: S and sp *)
Definition TPINS : list (Z * expr) := [(8, EVar 32%nat); (2, EVar 33%nat)].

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
Local Abbreviation SP := (sp - 80).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DHUFF_FRAME6p DHUFF_FR6p.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DHUFF_FRAME6p DHUFF_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DHUFF_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DHUFF_FRAME6p DHUFF_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DHUFF_FRAME6p DHUFF_FR6p).
Local Abbreviation HREGSs := (HREGS S flush sp).
Local Abbreviation TREGSs := (TREGS S sp).
Local Abbreviation FPR := (DeflSlow6_6p.FPR S p).
Local Abbreviation fp_tower := (DeflSlow6_6p.fp_tower S p zp).
Local Abbreviation fb_bufp := (DeflSlow6_6p.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6p.fb_len.

Let HL : ZRH6p DHUFF_FRAME6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via S flush sp _ _ _ HRG Hfr); reflexivity.
Local Ltac tregs_via HRG Hfr := apply (TREGS_via S sp _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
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
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dhCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.
Local Ltac runW fuel dirs rds pinsx vbx pvx X := run_gen TPINS fuel dirs rds pinsx vbx pvx X.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6p_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPImg.psegs _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPImg.psegs _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  unfold DHUFF_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DHUFF_FRAME6p, DHUFF_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  let P21 := fresh "P21" in let P22 := fresh "P22" in
  pose proof HRG as (P8 & P2 & P9 & P20 & P21 & P22).
Local Ltac open_tregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in pose proof HRG as (P8 & P2).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 | rewrite sxm16 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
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

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* ------------------------------------------------------------------ *)
(* +0x5c: the loop head, lookahead == 0 ?                              *)
(* ------------------------------------------------------------------ *)

Definition head_pc (X : deflate_state) : word :=
  if ds_lookahead X =? 0 then ((waddr! AddrP.f_fill_window) : word) else ((waddr! (AddrP.f_deflate_huff + 0x70)) : word).

Lemma head_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x58)) : word) m s6p_rom) (mkst R (head_pc X) m s6p_rom)
    /\ HREGSs R
    /\ (ds_lookahead X = 0 -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate_huff + 0x68)) : word))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  unfold head_pc. destruct (Z.eqb_spec (ds_lookahead X) 0) as [Hz|Hnz].
  - rewrite Hz in C180.
    run 6%nat [false] [RVal (ELit 0)] NoPins NoBounds (@nil Z) X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros _; split; reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros; exfalso; lia|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x6c: back from fill_window, lookahead still 0 -> +0x1cc           *)
(* ------------------------------------------------------------------ *)

Definition fillr_pc (X : deflate_state) : word :=
  if ds_lookahead X =? 0 then ((waddr! (AddrP.f_deflate_huff + 0x1c0)) : word) else ((waddr! (AddrP.f_deflate_huff + 0x70)) : word).

Lemma fillr_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x68)) : word) m s6p_rom) (mkst R (fillr_pc X) m s6p_rom)
    /\ HREGSs R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  unfold fillr_pc. destruct (Z.eqb_spec (ds_lookahead X) 0) as [Hz|Hnz].
  - rewrite Hz in C180.
    run 6%nat [true] [RVal (ELit 0)] NoPins NoBounds (@nil Z) X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - run 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x74: the literal step (match_length := 0, _tr_tally_lit, strstart++, lookahead--), then sym_next == sym_end ? *)
(* ------------------------------------------------------------------ *)

Definition lit_pc (X : deflate_state) : word :=
  if ds_sym_next X + 3 =? ds_sym_end X then ((waddr! (AddrP.f_deflate_huff + 0x104)) : word) else ((waddr! (AddrP.f_deflate_huff + 0x58)) : word).

Lemma lit_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x70)) : word) m s6p_rom) (mkst R (lit_pc X) M s6p_rom)
    /\ DI m1 M (hlit_st X)
    /\ HREGSs R
    /\ getr R 10 = zw (ds_strstart X + 1)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  ltac2:(KReplay.run1z (kr_t_DeflHuff6p_1 ()) [] "#<X\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&!sX$@O1S1AO1S1BpB1000S1CQ1Cg003nS1Dg005TS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Fg008@S1Gf2f1f0O<g009ZS1H!s]%5flush!sW$f4O4g00;3S1Ig00;OS1Jg00;mS1Kf2O1O2Q!s?$=OS1L!uc$g00=mS1Mf3!sD,?PS1NQ1Kf4O1Q1Mf4O1O2g00?mS1OQ1L!vG/Pg00@JS1Q!u+$O1O2S1R!so$Q!tI$AjS1Sf5!t'&Q1NQ1Sf6O1!sm$1!sm+TO2Q1OQ1Tg00CLS1U!su+!tH$E1S1V!sz+ELS1Wf7!td&FmS1XQ!s7%g00GIS1YQ1P!tv'1Q!x;%ZO1S1[O1S1\O2S1]!t$&GfS1^Q!t''f0O2S1_Q1Xf0Q1RO2O2Q!tG-HDS1`Q1^g00I\S1af:O1f1O3S1bO2Q1XQ1b!tE'2Q!yF%cO1S1dO1S1eO2O2!y#%i201jpB1120Q!tL&!tB'!v4%!u-%!s%+8O1!s$/S1f!th0Q!tc'K<S1gf;!tc'h!tc&h!tc-!s%5!tk$i!t-1jO1S1kO1S1l!u+/11i!u+$1f9Q!{#HQ1FQ1Gf<f;f:O<Q1Vg00LbS1mg00MiS1n!th11!s+1!s%2!sM/!yM&oO1S1pO1S1q!u71r!s5/!s9%s!t:7!s/%rO1S1t!sW3u!tk:!sO4vg00O6!uy=O6S1w!vF1!{S$!{K'!t6$!zc$xO2S1yf<f;O;!vL%PES1z!w0M=f<Q1af;!{q$QTS1{!s2&S2S1|!s2&TPS1}f;O1O?!t3%UnS1~!zH$Qf;O1Q!~+,3!y{$~!yu%VHS20!sG$20!sG-!s`%U!s`%!}o+3O2!|q&WkS21Q1>Q1>Q21Q1C!s%$Vg00XES22Q1ng00YNS23p,2fxfAg00ZUS24Q1<!zx71!x'1c!wK$25!s,%6!wc227g00[8S28O3S29f?g00[TS2:O5Q!t?'1g00\eS2;f>O1f0Q2:O5!up&!{KN@f0g00^DS2<f>O1!{U$Q!#7J61O4S2=!vw'=g00_[S2>f1Q24Q15!ui'4O1S2?O1Q!u1%@O2S2Ag00`bS2BQ!#7G$>!yS&3O1O2!wT%6Q15O1S2CQ1~g00alS2Dg00bLS2E!tp$cYS2FQ2CQ2@Q!s/&!tE+1!tE&G!tE&!sG4pO1S2H!sB91Q!}F$2I!sc;!x&+!}t%2JO1S2K!sT&g00d9S2LQ2C!yT$!s$&S2M!y[$dYS2NO3S2O!vT%Q2>f3f1O2S2PQ2>fCf1O2O3!#4X&21rpB112!zB$O2O2i231MpB0123O2i241R!s3$4O2f0Q1mQ1nQ1sQ1uQ1vQ!}c5yf>f=!}I$Q!}DO@f?Q1a!wl%{!s,%|!s,%}!y9$?!|l+Q1Q!s?%!}06Q20!sB$!}'8>!}'7!tvSAf@Q1af?!tv%!s,$|!s,%}f?!tv4?!tv>?!tv;?!tv5Q!~t7Q!~o$!}Q+EQ29fCQ!}e1Q2;fB!}`^Df0Q2<fB!}['!}C-Q2AQ!|l+B!|l42CQ!z?,!z6$G!z6/!z11!z+'!z#/!w[NCfBQ1afA!w[%!s,$|!s,%}fA!w[4B!w[>B!w[;B!w[6!s{/C!s{>C!s{;C!s{3!xVGIQ29fG!xV6F!xV^H!xV%F!xVCF!xVFK!xVQ!v`'E!v`>F!v`;F!v`4!s]/G!s];G!s]1!w=GMQ29fK!w=6J!w=^L!w=%J!w=CJ!w=FO!w=V20fI!vB;J!vB1g00e9!#8JCLfKf=!#F=&fDS2Q!sY/fL!sR'fKO8!sK%gUS2RQ1n!sB%fKO4!s>%heS2SfKO1!s5%jBS2T!sM'p!sM,kQS2U!tY+fL!wJ$g00l^S2V!sz%g00mhS2W!we%2VfLg00o6S2Xp,1pO1Q1yO3Q1=g010IS2Y!uy$B!sw&0O1g010bS2ZQ1AO1S2[O3O1S2\Q!sP'fNf1O1Q!s?%!#<D&51x!wJ$5!wJ'O!#9e'!v22M!v2+L!v2$Q!v,%!s=$fL!u^$Q2SfL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!|6GRQ29fP!|66O!|6^Q!|6%O!|6CO!|6FT!|6P!ws2O!ws+N!ws/P!ws$O!ws+O!ws/P!sV$O!ws5P!wb+P!ws3P!wsAR!wsG!tl+Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!y_GVQ29fT!y_6S!y_^U!y_%S!y_CS!y_FX!y_Q!wQ$S!wQ$R!wQ+S!wQ/T!wQ$S!wQ5T!w@+T!wQ3T!wQAV!wQE!tW%T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!y$GZQ29fX!y$6W!y$^Y!y$%W!y$CW!y$F\!y$QSfV!w</!v]$fW!w<5X!w'+X!w<3X!w<AZ!w<C!tK+Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!x_G^Q29f\!x_6[!x_^]!x_%[!x_C[!x_F`!x_Q!w0$[!w0$Z!w05\!vw+\!w03\!w0A^!w0A!t62]!s}+]!t63]!t6A_!t6>!x>GbQ29f`!x>6_!x>^a!x>%_!x>C_!x>Fd!x>Q!vs-_!vb+`!vs3`!vsAb!vs?!sh%a!sy3a!syAc!sy<!wlGfQ29fd!wl6c!wl^e!wl%c!wlCc!wlFh!wlQVfc!v^3d!v^Af!v^=!sf%e!sfAg!sf:!wDGjQ29fh!wD6g!wD^i!wD%g!wDCg!wDFl!wDSg!vKAj!vK:f!#`#PjfiQ1afhO1Q1{!s,%|!s,%}fh!#l-'11DS2]Q1nfjg012MS2^!ti'!#x3&13[S2_g014:S2`!s8$4YS2aQ1^Q1afi!#wF$`!s5/O7!vs$!s~+61S2b!s~'PQ2_!s%$`!#fI$cQ!sr&{!sr1{!sr97=S2d!sr-!se+|!se1|!se-g018IS2e!sj'9ZS2f!sj%!v[&1SQ1}!sX$6!sV%:fS2g!sV$!sH$!sD'!#Sl$1<5S2h!sA23!sA%=MS2i!wmMkfj!sg'<g01>`S2j!sK$!vk&!u~&!uF&!sQ'!#Q<SoQ29fm!|T6l!|T^n!|T%l!|TCl!|TFq!|TQ!x}$lQ!zl3!yn'!y&'afk!z]1k!yi3mQ!zX0!zK-l!zK1l!s`6!zF:!s`0|!s`0e!s`&!z<7l!z<&Q!z7%m!yt+l!z7&Q2h!s<2!#7f$!z,Nnfm!sb'<Q!z$-!wi$!u[$!u$&!sL'!#SI4!us$n!vU<m!vU1m!vU3n!vU<!s`0|!s`0e!s`&!vU7m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'!#U2QsQ29fq!}U6p!}U^r!}U%p!}UCp!}UFu!}UVp!y:<o!y:1o!y:3q!y:<p!y:1p!y:3q!y:9p!y:1q!x|+p!y:-!s<1!y:Trfq!sb'!y:0!u<${!s,%!u$$!sL'5!|g7r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'!#X5OwQ29fu!|'6t!|'^v!|'%t!|'Ct!|'Fy!|'Vt!xV<s!xV1s!xV3u!xV9t!xV1u!x@+t!xV-!s<1!xVTvfu!sb'!xV0!vC${!s,%|!s,%!sL%!#YO0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$|!s,%!sL%!#Z9M{Q29fy!zc6x!zc^z!zc%x!zcCx!zcF}!zcQ!wr$x!wr9w!wr1y!w\+x!wr-!s<1!wrTzfy!sb'!wr0!ua${!s,%|!s,%!sL%!#Z{-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$|!s,%!sL%!#[RJp+01@Q29f}!yZ6|!yZ^~!yZ%|!yZC|!yZEp+01B!y]Q!wP$|!w:+{!wP-}!s<+|!wPW~f}!sb'!wP0!u>${!s,%|!s,%!sL%!#\/+hf~!tJ+}!tJV!wr$f~!se'!tM0}!tM%!s,$|!s,%!sL%5!xuLDQ29!w1$!xx5p+01A!x{]p+01C!x~$!so&!y%@!sJ&!y+GF!y+Qh!t%$!wJ'!vm$!wMZC!vG%!sk%A!wS2!u7+{!s0+|!s0+!sX+!#]\&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!x~JH!x~&F!x~9E!x~aG!x~+E!x~FE!x~IJ!x~Q!wAQF!tW$!vg&D!u'&g01@0S2k!sG$O1Q1V!sz&!s6+Q2Ug01AES2l!t1@!t#&EO1O8!v?$!si%!z\%V!s3$g01BUS2m!s\'O2S2nQ!sK%!#`[/!x,$!#rUA!yL0F!yL+F!yL+F!yL+F!yLNL!yL&J!yL9I!yLaK!yL+I!yLFI!yLIN!yLM!sJ%f0Q!x`%H!x`2I!x`'Q!x[IH!x['J!sd%!x[-IQ!xI=K!#snB!t`,J!t`RI!t`'!v_$J!t`/J!t`>L!#t@?!z%0J!z%+J!z%+J!z%+J!z%NP!z%&N!z%9M!z%aO!z%+M!z%FM!z%IR!z%U!x:,L!x:RL!x:'N!tp%!x:-M!x:>O!#u_B!tNKM!tN'O!tS$!tN/N!tN>P!#v4=!y`0N!y`+N!y`+N!y`+N!y`NT!y`&R!y`9Q!y`aS!y`+Q!y`FQ!y`IV!#4cV!x$KO!x$'Q!wW$!x$/Q!x$>S!#wVA!w%&!sf<T!#wV;!xf0R!xf+R!xf+R!xf+R!xfNX!xf&V!xf9U!xfaW!xf+U!xfFU!xfIZ!xfW!w@$T!w@>W!w@IU!w@+U!w@+U!w@+UO1O5g01C2g01CMS2o!t%$O1g01DlS2p!s5&f>O3Q!sC/FG!s5&XO1Q!sM%XO1f?O3!s4-!~\3X!tZ+X!tZ+X!tZ+X!xt$!w2&^!#qN'p+01Y!#^#$R!xB&!sF/{!sF-!$Qy7!#^k%!sM,!$N1/VQ1~g01FbS2qg01H6S2r!t^&YO!w#$!s5$!sW&1S2s!t'/1Ng01IUS2tg01J5S2uQ1^g01JUS2v!sm/O2O1S2wg01L6S2x!sA/S2yO2Q1NQ2tQ!sf$Q!sa%!tA'O2S2zO1S2{Q!s_%!s?/|!t\&IQ1JQ!so%IQ2{Q2w!yx'O!#VSL_!|i&]!|i9\!|ia^!|i+\!|iF\!|iIa!#J\O!yo5[!yoB\!yoI\!yo9Q2qQ!ye+\!ye%!yV2!xd3!sO'!yG%}Q!yB+!s<$S2~O2Q!xd2~!xd,}!xd0!uH8]!uHI]!uHF]!uHK]!uH+30!uH,!s<$S31!uH4!s9$!uH%30!{+Tc!{+&a!{+9`!{+ab!{++`!{+F`!{+Ie!{+]!xB$_!xBI`!xBF`!xBK`!xB,2!xB,!$0w$33!xB53!xB,!zb?!tw$a!twFa!twKa!tw,4!tw,!s<$S35!tw55!tw,4!z9Rg!z9&e!z99d!z9af!z9+d!z9Fd!z9Ii!z9]!wq$c!wqFd!wqKd!wq,6!wq,!s<$S37!wq57!wq,6!yh2!tN/e!tNKe!tN,8!tN,!s<$S39!tN59!tN,8!y?Pk!y?&i!y?9h!y?aj!y?+h!y?Fh!y?Im!y?S!wH/g!wHKh!wH,:!wH,!s<$S3;!wH5;!wH,:!#3X2!t/8i!t/,<!t/,!s<$S3=!t/5=!t/,<!xONo!xO&m!xO9l!xOan!xO+l!xOFl!xOH21!~hV!w%8k!w%'!v~,!s9&!#@H2!sE'l!sE&!#@T%!sx4!sF&!s&$2!sf6m!sfBm!sf,!x-I23!x-%21!x-820!x-`22!x-'20!x-E20!x-I5!x-Q!v`1o!v`A!tv$!v`&g01MYS3>!#8X,a!vI$!sg%^!$-4$!vc&!$Ak9f0!$A^'!v-$!t&$7i261z!tr$6ftQ1RfEO6!st,2!$Ba<1R!su0!ty%7Q!tr0{!t7+!tr04!$901!th,!sW$!w:%7!tc&q!#BB+fB!tj/3!$9v2!sN+!st02!tg7|!t6+!tg05!$1l1!tg,!sW$4!tg0n!#<p+f?!tg/4!$2Z30!tg2!tM,O7g01N5!{0C!%83'ra!{=/,2HH!{1%!}V&F!sD$!yj$!sN&!%F/'!%@{&2JO1S3?!#6{$@O1S3AO2S3BO2S3CO2S3D!sv-Jp,1SO2S3E!s5$Np,1S!st$2!%@M6!s+$2GO1S3FO1S3G!t3%H!{-$!s$&S3IO2S3JQ!t@%KO2S3L!t@'X!|-$!z0&O2S3M!tE%!zD-RO2S3N!sd&OO2S3P!t~/!y&+O!%J3&!y;,!sa$Q!sa$O2S3R!s^1d!s^3!x2+O!x5$!#BL'!sc$S!sm+T!sm1X!u3,U!sp'!$Ue,2S3V!u3&WO2S3X!sd1f!tS3f!}4-!w7'2K!vm+2S3Y!tX+Z!sr/g01ONS3[!y\$!sx-!s8+Q2|O2!sb+\!s_/PZS3]!s_-X!s_$!s8'!|R&2sO2!sg-^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3e!#9>$3DQ3e!#8aI;!#8a%9!#8a88!#8a`:!#8a'8!#8aE8!#8aH=!#8aO!v'%1VQ3LQ3d!v4J?!v4&=!v49<!v4a>!v4+<!v4F<!v4IA!v4Q!v'$1VQ3PQ3c!v4JC!v4&A!v49@!v4aB!v4+@!v4F@!v4IE!v4Q!v'$1VQ3RQ3b!v4JG!v4&E!v49D!v4aF!v4+D!v4FD!v4II!v4Q!v'$1VQ3TQ3a!v4JK!v4&I!v49H!v4aJ!v4+H!v4FH!v4IM!v4Q!v'$1VQ3XQ3`!v4JO!v4&M!v49L!v4aN!v4+L!v4FL!v4IQ!v4Q!v'$1VQ3ZQ3_!v4JS!v4&Q!v49P!v4aR!v4+P!v4FP!v4IU!v4Q!v'$1VQ3\Q3^!v4JW!v4&U!v49T!v4aV!v4+T!v4FT!v4IY!v4Q\Q3^g01QeS3fg01S;S3g!#IX%Vp,1SQ3Ig01TLS3hfnp+01bQ28g01UcS3ip-0Q1^Q2Lg01V?S3jO1g01VkS3kQ!s3&WKS3lQ1^f1O2S3mg01WiS3nQ1^!sE$XGS3og01XkS3p!s;'YVS3qg01Z5S3rQ3rg01ZUS3sg01[5S3tQ!sQ&Q3qQ!sG$Q!sB%YS3u!sB:\=S3v!#v@$\hS3wQ1^Q1JO2S3xg01]KS3yg01^2S3z!sA$3O2S3{O4g01^US3|O7S3}g01_5S3~!t27f3O6S40O7S41Q2ZQ3rO1Q3}O8g01_Y!sX,sO2S42g01`;f0f!s/$mS43Q2Dg01aGS44O2S45Q1~!s9&gf0f2O2Q44O3dg01bS!u2%f1O3O4S46i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!xs$:i2;4__p!s4%;S47!xA&1VQ1_!wz$48!#GX$!s3%9!yn-:!s+$;S4:f0Q3Kp!%Hx$3i2<7__arith!t@$<i2=;liafast_de!td%=Q28Q!yW-!yE$Q!yM&Q3mQ!y9&Q3o!w47Q!xs9Q40Q!xq9Q!xl'c2S4;Q1^Q3{Q!xu%3IO2S4<O3S4=Q!xu$cUS4>!sA$!y>%PO2S4?Q10Q3@O1O3S4@O4Q!y'$4AO7S4B!x`,!tL>Q!t-$Q!t%%4?Q1!tB$C!sq&O8Q42Q46!x5%!x%%!wx%!wp%!wh%!we+f1!#LY$f0!u7$!#N+$4DO2S4!#Q|%f1!uQ&F!#R~,;O1S4GO2S4HO2!x:5f0Q3E!x7'!x+%!wu%O:!$Eu$d8S4IQ1IQ3Jg01dRS4JQ3gO1O2Q!s>$g01e]S4K!s;$!#S]$!sT$I!||%4LO2!sQ'!si%fhS4M!si0Q1NQ!s9&!#Ow,!%n^%S4NO2S4O!t%&!sv%O2Q3fQ!#4f'W!#QB-Q3hfop!$#i$8Q3iQ47Q!zo%!sM,f<!uc1g01h6!#7W%3HWFO2S4!#T-$I!#[g'!%v`,S4QQ1X!%nM-!w5+9O1S4RO2S4SO2S4TO2S4U!{a0!{d5g01iLS4V!z?$lQ1^f2O2S4Wf!s@$jS4X!yv$O4S4Y!|5Z!#4q94O6!{#B!|H&g01jHS4Z!s4$!#6/$!%zp%2S4[!|E'xO2S4\O3O3S4]!{`$!|E,^O7!|BJ!s`%!|4Ki2>4__x!#;%$>!|B1!|E$2!|E+1Of1!ts$O2S4_!#U9%!|I+1Of2!u9&`O2S4aQ!|@8>!|F,U!xp-!yp+=O4!yp/i2?1H!s1$?!|`$!{p'VQ!|V2Q!|Q&!#Ya,!ti$y!|V&b!|V/VQ!|Q34O!s_/!sT%O2g01jkS4c!tG-J!|q'1!#^+3!s85ZO1S4d!#]~-!s$1S4e!}{,L!s_-!%z,1!s;-4dO1S4fO1S4g!s{;h!~K0!u0-s!#39-1sQ!~z%i!~z2S4jf!#h'$l?S4kQ4jO1Q!u{0VQ!u/-4h!vY5!sO,!tB-4i!w&7S4lf!s6$kQ4l!~'$mU!#c~d!#c'$!sN%O2S4mQ1I!s6'!w1$4O1S4nO2S4oO2p+02H!%5~Np+02\p+02[!#i^%ZO!$;U%!s0%|!s0+}!s0&!%j\$!#g3'\!%-CD!t,$!{-%`!s82!${|,!ss&!$|a8!si4{!si>!$tG8!si4|!si3e!si,!$mM5!sT'!$mP+!sR$!sI$!sE-!$gE%!sB83!sB$!$[tO2]!t`%!sk,!$`712[!ww+[!ww+[!ww+[O!%6+Tp+02a!#Lm%_!#Lm8^!#Lm``!#Lm'^!#LmE^!#LmHc!#LmO!yG+^!{#I]!{#4]!z<6_!{#?^!{#4^!si9!{#=^!{#4^!{#6_!{#<^!{#4_!zc/^!{#1!sB4!{#W`!t`%!sk,!{#3^!{#+^!{#+^!{#+^O!%7':!t'$!w6?_!w64_!w66`!w6?_!w64_!w66`!w6<_!w64`!vr/_!w61!sB4!w6W!vr$`!sk-!w63_!w6+_!w6+_!w6+_O!%7dRp+02e!#35%c!#358b!#35`d!#35'b!#35Eb!#35Hg!#35Xb!z0?a!z04a!z06c!z0?b!z04b!z06c!z0<b!z04c!yl/b!z01!sB4!z0Wd!t`%!sk,!z03b!z0+b!z0+b!z0+bO!%8Z8!t%$!vI?c!vI4c!vI6d!vI<c!vI4d!v,/c!vI1!sB4!vIWe!t`%!sk,!vI3c!vI+c!vI+c!vI+cO!%92Pp+02i!}Q&g!}Q9f!}Qah!}Q+f!}QFf!}QIk!}QYf!yC?e!yC4e!yC6g!yC<f!yC4g!y#/f!yC1!sB4!yCW!sp%!sk-!yC3f!yC+f!yC+f!yC+fO!%9w6!t#$!u\<g!u\4h!u@/g!u\1!sB4!u\Wi!t`%!sk,!u\3g!u\+g!u\+g!u\+gO!%:FNp+02m!{w&k!{w9j!{wal!{w+j!{wFj!{wIo!{wQ!xV'j!xV<i!xV4k!x:/j!xV1!sB4!xVWl!w:%!sk,!xV3j!xV+j!xV+j!xV+jO!%;&4!s}%!tj-k!u-1!sB4!u-Wm!sp$!sk-!u-3k!u-+k!u-+k!u-+kO!%;KO31!z\&o!z\9n!z\`30!z\+n!z\Fn!z\H33!z\Q!x$'n!wd/m!x$1o!sB/n!x$Y30!vf%!sk,!x$3n!x$+n!x$+n!x$+nO!%;{/!sx%!te-o!teZ1!sp$!sk-!te3o!te+o!te+o!te+oO!%<;M35!ye%33!ye832!yea4!ye'32!yeE32!yeI7!yeQ!w_$2!w_-31!w_Z4!vG%!sk%2!w_5!u7%{!s0+|!s0+!sX+!%<;W35!tL$!sm&3!tG63!tG+3!tG+3!tG+3!$zHL39!x~&7!x~96!x~a8!x~+6!x~F6!x~I;!x~Q!wAQ7!tW$!vg&5!u'+k!sB$O!%6T/!s6&!%%4K!uz$8!v5$!sd%!zR%V!wE&!$|2:39!%;wM!tb%{!s0+|!s0+}!s0&!y0L=!y0&;!y09:!y0a<!y0+:!y0F:!y0I?!y0M!sJ%f!%;w%39!xI2:!xIR9!xI'!v:&!xI-:!xI><!%;wK3;!t`R:!t`'!w'$;!t`/;!t`>=!%;wK!t`%{!s0+|!s0+}!s0&!z%LA!z%&?!z%9>!z%a@!z%+>!z%F>!z%IC!z%U!x:,=!x:R=!x:'?!tp%!x:->!x:>@!%;wi!vV$!tN$@!tS$!tN/?!tN>A!%;wI3?!y`+?!y`+?!y`+?!y`NE!y`&C!y`9B!y`aD!y`+B!y`FB!y`IG!#4cV!x$K@!x$'!wW%!x$/B!x$>D!%;wD3C!sf>E!%7]G3C!xf+C!xf+C!xf+C!xfNI!xf&G!xf9F!xfaH!xf+F!xfFF!xfIK!xfW!w@$E!w@>H!w@I!%S^'3!%S^'3!%S^'!u\$5g01nkS4p!vHC!$$A=Q2c!$4P$g020@S4qg020kS4r!s?$_!s%4cO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO!$_A$!$5f$8O1S4yO2S4zg021CS4{g021hS4|Q1^Q4rQ2tQ1Xg022GS4}Q2cQ1PQ43Q1!$<u&~Q4xQ4y!s:&!sr$50O<!$?%3!$5|%!$5w+!$3k??g022iS51!$4j%!s~%2!$3{%!$3y:Q4zf0!$2=$O4i2@7!$@t%!s9$@O>Q2V!wH%g023PS5!u=%^g023mS54g024IS55!s<%O2S56Q2cg024iQ1F!w|%2sp!x%1O6S57g026<S58!s`%Q1JQ1JO4S59O4S5:O3g026\S5;!sF&5:O3!z6%1VQ1I!#{q'g0279S5<Q1<f0O2S5=!ws%5=Q3NO2O2S5>f4f1!'5M%2S5?O2i2A2Hx!{K$A!s+$5Q1=Q5>!{70!%VR1!sQ$!{7$!zXa4s!$=[&qQ4rQ4sQ!yv+T!wz&@Q4{Q!yd1Q4}Q4s!sI$!wH%TO2!y\&!yQe!$;2%TO2S5AQ51Q!yLE5@!yL,!yA4Q!y<'Q54Q56Q4sQ57Q!xH%BO3Q!xC,B!xC2!#u#&!x4/Q!x4%Cf6f1Q5?!#4K%!w~/C!w~0M!w~zt!w~1t!w~,x!w~&D!w~:t!sI$!v2%xO2S5E!x%l4\!wvJD!wvOt!wv,F!wv0F!wv2d!wv6S!wv%Gf8!wv;G!wv0O!wvzv!wv1v!wv,L!',{$5H!w~&I!w~:vQ5H!w~&5H!|~t5HO2S5J!x-JI!x-Ov!x-,K!x-0K!x-2f!x-6Y!x-%Lf:!x-;L!x-0Q!x-:!}B$!'4k6p+03!&gO%!#@$%>p+03S!'2D%4y!'4\$5MO2Q2Bp,1S!#_,&!sU71P!sU&N!sU$Q!%l{'!$w--?O1S5OO1O1S5PO1S5QO2S5RO1S5S!t%>L!$D^$5T!t1&U!t`&!$@S%!td?LQ5OO1S5V!sa&W!tl%1L!$Du0!s%d3@!$EI8!s$CS5XO1S5Y!utA1!vY&!u|$[!uA&\!uA&!%#J8!s%'!%#:%5]O1S5^!tG/_O2S5`O1S5aO3!tI<2!%$-$5bO1S5c!tI&d!tI:1!sV$I!t-%e!t7'fO2S5gO1S5h!'5+&!#h}KV!#IN%T!#IN8S!#IN`U!#IN'S!#INES!#INH!&qmP!w>/UQ!|{BVQ!|m$!|;7VQ!{}FVQ!{g$!z,7VQ!yg$!xz4VQ!x\$!x%0!sa2W!td=W!tdGW!td=W!td:W!td3!yeJZ!ye&X!ye9W!yeaY!ye+W!yeFW!yeI\!ye\Y!w^=Z!w^GZ!w^=Z!w^:Z!w^4!s_2[!tGG[!tG=[!tG:[!tG1!x}J^!x}&\!x}9[!x}a]!x}+[!x}F[!x}I`!x}\]!wAG^!wA=^!wA:^!wA2!s]2_!sx=_!sx:_!sx/!x9Jb!x9&`!x99_!x9aa!x9+_!x9F_!x9Id!x9\a!vr=b!vr:b!vr0!s[2c!s[:c!s[,!wMJf!wM&d!wM9c!wMae!wM+c!wMFc!wMIh!wM\e!vU:f!vU,g027c!uA&!$ln$!t}$!$c[$iO1S5i!%cY,2S5j!sC$!%H#+LQ1jO1S5kO2S5lO2Q4PQ4Ug029!w-$g!vR++03fp+03GO5g02:NS5m!$/~$3g!#C/&4NO2S5nQ4x!%Cz+5g02;V!u~$!sq/gp+03HO5Q!sl+h!#Cu65Z!#D~+oO2S5pQ4t!wE&g!t+&<mp+03i!t+/hp+03I!t+/i!t+8b!t+,qO2S5r!t+$M!si$!t+&>Ep+03j!t+/ip+03J!t+/j!t+15P!sz%sO2S5tQ4tg02?`!sa$!s|&AFp+03k!s|/jp+03K!s|/kQ5`Q4xQ!%EH/U!sR$!z0$5!%Lq%!s:%kO1Q1^!sd,m!sd5f0O2O5!z'$6f0!$lr+p+03PO6!sb,l!tH9!y\,u!u<$B\!t7$!u</lp+03M!u</m!%K+<5]O!#Kq/vO2S5w!wJ$W!ss$!vL&D2p+03n!t6/!xb$N!t6/n!#JM71Q!#K[0xO2S5y!t1$S!sn$!#lr$8Q3iQ!$}tA!$stD!$}D15_O2O3S5z!#f$&RO2S5{O3S5|g02EIS5}!sZ4vO2O3!#U}A!x0$:!xi$!%\/&1Nf0!t?$S5~!t7$!s8&v!#4%%12:f0p,1SO1!#V^$!s+$=!sg,5`!tn%60Q5wO3g02F0S6!yi%w!yo/41f0!wi+40O1!yh+2Q60f0!y^-40Q6!sR,3o!w2o!vt+2HO2S62O3S63Q!vo6x!voY5~!t$&4!vh&x!vhAS65!vk0!sc%6Q5yO3Q!vf&y!vf03!vf&Sp+042!vf-3Q66!vf12Q66!sR,1!sR$+03O!'B3$!ss$!|'$!so$!$?|$!$Pr%44Q5gQ1xQ2cQ1f!$P]&g!sY$O1!$[0244!|S21Q!#Sm&O2S67!so2g02FNS68!stK!#Ts,!$vA&S69!t-,:!t-'!'u0&3?O1S6;!sO%<!tC+H4S6=!u9M!t1/>!t1&!st-IZS6?!u9N!#Z7-2!#:@,O1S6@!t8,A!uC,4fO1S6B!t@+K@S6C!u6N!s|-D!u6'!st,LdS6E!wIQ2Q!%Zb/2S6F!$W$%4R!s~+NHS6G!s~S!vB+3F!t/-!t5+HQ1x!{/$!yX,OjS6I!t5/!wBM11Q!#`|%6J!t:5K!s^$!%ch/!tD,QHS6L!tD-!#Bp&!s$%!#EcH4!$@&%4!$@&84!$@&`4!$@&'4!$@&E4!$@&H4;!$]@W46!#3L;5!y367Q!#313Q!#3+$6!sT9:!}L2Q!~=%!sT:!}z3Q!}u%!sT:A!|@2Q!}1%!sT:!|n3Q!|i%!sT:!|D3Q!|?%!sT:!{c3Q!{^%6!{^37Q!zz>Q!zu%6!zu8!xy%7!#D8$1Mp+048!s3&Sp+049!s3$g02RgS6M!$'1$4:O1f!sc$^g02T?!s<&;!s^&!+,F+!$yS,4<!tM$2O2p+044f1Q!%o034=O1!s{$Q!#KV%Jf2O2S6NQ1Xf2f0!z0+6f0Q1Rp+02RO6O2i2B2Hj!s@$B!s+$0f!#<-&1R!su04O2S6OQ1Xf4!su/!#?G+!s%%2FQ3jg02U[S6Pg02VGS6Q!uc%W0S6!sz$4sO2S6SQ!s?$Q!s:%2cO2S6T!s4'`O2S6UO3S6VO3S6Wg02WYS6XO2S6Y!#@Z&O3S6Z!#s3+V!t&$Wf1!%:{%3O2S6[O4S6\!%:lC!%::F!%:/&!'{m%2S6]O3S6^Q3yQ!%:P$4?Q4[O3S6_!#A8&!%:$'!tFV!$##%!#3l&S6`Q3yQ6]!%;1&6a!t,D}!sH,!%=F9}!tRB{Q51Q!uF+O7O8O8O8S6b!%E&E>i2C4__x3!s4$C!y;,!%;o%!za%c!%m8$f!uY$dO2Q!%AB+f3O2Q6N!zC,!xA$eQ1Xf3!s\&!zU$f!zN%!#6c%!s+/!%<<0Cf0f4!%uf,5!}i$!}a$!}Q%6!#H|/!|n/;O1!%5U$PO6O4!#ER$!%x`04;!u#$3O3g02XES6g!}t,f4!#V$+JQ!~j+!s@&S6!+7v%6hQ!+9C$!}9%g02YcS6if2!%D#%4yO2S6j!~G&!tQ%f3O!v~%6g02ZCS6kf2Q6j!#IoH!%CbP!yBH!zt&eO2S6l!yM+S6m!zIi!%LR+@!#K-'!%CCDQ1!+<z0!w'$S6nQ1VQ49Q1Xf1Q6j!y\012:f0f4f!s:$!%Ku,3g02ZfS6of2O1g02\<f2!$jL$~Q1^Q!s>%f2!sN$]MS6!$;w`!%30&c!$&U/!s=,!$&Z+3O1!$:g$6q!$&W8!#:y'!sS&!$/a%!#3e+r!$;[&~!$&ib6`!wq$?!$&^B6q!$&^2!u]1cQ2_Q4xO1S6s!u`&PQ5TO2S6t!u[:!u8&Q6sQ5!$7=&!sX%u!$=bd!{F,!sy%v!uWDt!$,73@g02^bS6w!$,,%!w]&g02_o!$=3?6x!$,S$6y!s`'cQ!s:+zO2Q!z%i4u!z%84u!z%14nO2S6{!z%I6rQ4uQ4n!$B:&!sb$|!y|i!#[3%!sy$}!wVD{!z/@4uQ!z#'4n!xR&~!$459!uF$6|!z#&!yte6}Q51Q!yiF~!u93S70O@Q6wQ!y0+4u!y0+71!y0ec!y'4c!x~,P!wB%72!}GB!vO'!}<i!xYE72!xY4!vF+zQ71O2g02aIQ1Nf7!$BD$73!#_L%AO!sD&kS7!#>%%Q!sC03g02bNS75!s=12O2Q75Q1Nf8!sx&6!sD&BO1O2Q2DQ!sv+1Nf9!sK&7!sK&C!#PV$!#RjGJ!#Rj%H!#Rj3DQ1=f3Q!+H22!%S23!+G}$!s$1S78!$21$79Q!+Hs5!%Tf&!+HY37:!s]&;n010!s#$20!$QY%!#T>ZI!#T>'G!#T>>f?!#T6FL!#T6M1!wh,:!wh&<!wh&DO1O3S7=g02bkS7>g02cLS7?g02dZS7@!#P`%Fg02efS7A!wh$g02g0S7BQ!#M4$1^p,1S!s0%Q5R!s9'!%Sx%!s4$f=!s-&<!s-&;!sU&!#m4'!s5%!%[\,!sE%^!sE1!u&$E!s6+5g!s/'`Q2L!|n$O3O3S7C!+Hc+!s$,g02gMS7D!s0$hZS7E!#F3%EO!$Ux%!s0%g!s0'!#VC$EO1O4g02imS7FO4S7GO3S7Hg02k7S7Ig02lES7J!$UE6!s%U6sO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bQ4NQ4xQ!u?>!sO%cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO4S7lQ2FQ7?Q7IQ7bQ5oQ4tQ7JQ!sa%mO4S7n!sH-!tI-!sj%oO1S7pO1S7qO1S7rQ2H!sh'!tA$sO4S7t!sh-rQ1JQ4xg02mSS7u!sP$hO1!s-$iO1O2S7vO4S7w!sZ%g02naS7xg02ooS7yQ7uQ7kQ7mO2S7zQ1J!}@+3S7{Q7yQ!vF%1LQ5!vh$|O3S7}O2S7~!tT-!s`$2!#A<&31;S80Q2`!s~%81O4S82!sU'x!s|$!u-$5VO3S83Q!tV&vQ7sO2S84!tV$TO3S85O2S86!sa,83Q!tL$87!su1!uo%pO1S88g032IQ8!#Gq$O2S89!sv$PO3S8:Q!sy%;!sy-:Q83O2S8<!s:0!t5%=!u[,!sm%2cQ80!s+$1O2S8>O4S8?!tZ-}!t/&@!xv1q!x4'fO1S8AO4S8B!x404R!sH'oO1S8CO4S8D!wz'33WS8EQ2Ng034eS8F!ug$sg035WS8GQ1T!xX$8HQ!s_%IQ2LQ7?!x4$8JO3S8KO3S8LO3S8MO3S8NO3S8OO3S8!v4$QO3S8RO3S8SO3S8!w@$UO3S8!wf$WO3S8Xg036eS8Y!#5v&Q!$$D0!s/+fN!#\j%!%Y%+!#s&&!sI+0!#RM&!#u1d3{Q5}Q3{!#t]GS8ZQ!#S|,0!#tL&S8[f0!$&_+!#x>06i!uA-!%qr$OQ4yQ2tQ4x!#>p$S8\O2Q6k!sO,8\!%q~2!s%22FQ3jQ6P!#_#/4wO2S8]!s:'!#_D'T!#_M0!'rw%2S8^Q6!wn$_O3S8`O3O3Q6XO2!#_C+!#_@2!s+/!#C8$f4Q!%sT-7O2S8af7!sE'O4O4f2!sC&6O2S8bO4f1!sZ0!{W$cf3!sZ/S8d!#WIZ!x]@xQ51!x],S8e!#a-I!#`k'!#a7%!u^$fO3S8gO3S8h!%t008i!#a-E!%v<O9O6S8j!t{H!to$5OO2S8kQ4<O3S8l!tm2m!#bua!t8/14O2S8nQ5AO3S8o!#d8+5A!sH'oO2S8p!#ZJ'S8q!#dC`xQ3yQ8n!su+r!uCf4[Q6]O3S8s!t'$g!t'+t!t'C!#eZE!uDE4[!t?+u!#^diC!#f/1!s$'!#f4F!#f+$i2D4__x4!s4$Di2E4__x!$%j$Ei2F4__x6!s4$Fi2G4__x!&Z6$G!s+$;!#4j;1!&Ve%f0O2S8vQ!%{z+Q1Pf3O2S8wO2S8x!&,N$8yO2Q1Vf!&2I$Nf7!&,P$8z!sE&{!#gV%Nf6!#Hz$8|!+yd$f7!#6[$}!#g`%!}j$~!sR&5f6O!+z4$P!s?$90O2S91!#hH-!s=$2Q8~Q1V!s+$Xf7Q4H!#h7;!s+;!#hO1!s+$D!s+$E!s+$F!s+$G!s+$!&/K+!#IQ+f=!#h~,>f?!#8u'p+028p+0!#M:$@p+04Ap+04Bp+04C!#Kt$?!#:'-O3O6O8Q21Q3k!+Ur$93Q9!$D`'?Q93O1S94g0385S95!#=C%G!#M~$g039;S96Q!#LD$IQ!#L?O>Q!#LG7!#L?WFO1Q!#Ky8Q7DO3Q!#Ko'!$zi'!s0%g!s0'!#Ko$FO1O4Q7FO4S97Q7bO2S98Q4NO2O1Q4xO4g03:ES99Q93!zk$9:!$C^%^g03:gS9;f0O1Q96Q97Q7kO2O3O2i2H2bs!{j$HO2eQ!#Oz+Q7GQ7lO4eS9<Q7>Q7?Q7HQ7nQ8WQ!#AP-pQ4tf=f=fM!#AB$f=!uq$~!ve$!#A438ZQ8[f0f?!#?_3f=!#?X3tO1S9=!{~$9>O2Q6kf=Q9>!#?TA!#?W3g03;dS9?!s1%<MS9@!sN$PO2S9A!#?u&vO2S9BO3S9CQ6W!#?C%S9D!ss&!s/]!#@,&!xj2!#@;L8af8!#?U/9Ef2!s7,!#@/'!#?}$!so-8b!s_/f8!#@W/8O2S9F!sG/S9GO4!t/%H!#@^Ag03=6S9I!#:_Z8k!#@3+6]O3S9JO3S9KQ3y!#<v%3FO2S9L!#Fi&!szF9L!sz&8nQ!&6'%9MQ3yQ8k!#:M&9NO7S9O!#;IB!uN]!u2%4dO2S9P!#@^$9QQ3yQ!u@J!u#%9P!#;T'S9R!t|w!tc%!v7-S!sVBK!tf4T!#Dbp:O6S9U!tTA6]!y6$!#o7$kO2!t\-V!#B4e8f!#DF$9W!#DF/8nO3S9X!vI+Y!#D>ff!su+Z!#F[f{!$'N$9[!wm$J!t'+\!t'`!$'G$!#Ct+9]!suD}!#{|r0Q1:O1!#|%,S9^!#DQ0!#DUP!#DM$!#DE$!#D=$!#D5$i2I4__x8!s4$I!#DCB^!&;t'f6!#Bv%2O2O2f7!#Cf'7Q1Of4!%'1$9_O2f6O2S9`O2S9a!sd/3IO2S9bf8!s`+8Q1Of5!s`&cO2S9df6!#;L$e!s`&8z!#7f$f!sY+6fO2S9g!#Du%9hQ1Vf;Q1If5!|9%2S9iQ1IQ7!$,_$T!sf%jO2S9k!#EI%!s8$l!tg'!#E$$m!uT&!sB$nO2S9o!#EL-!s=$pQ9l!$-q+9O2S9qQ1Xf9!&I5,:O1O2S9r!tX%s!#EiO!#EuZI!#E{'5j!#C@,!#Ef&!#F5?f6f7f8fR!#F&<B!#F&8!#Ez-94Q!#Em2Q98Q5o!#C:$tO4Q!#C'+Q!#B~0m!#B~$!#Bx;nO4eS9t!#Bx,tQ8V!#Bx-66Q4tf;f;fC!#Bx%!%'G$~Q1^f<!#Bx+S9u!#B{1=!$Q219vQ6if;Q9>O2S9wQ6k!s3$!#BfD!#[B:7KO2S9x!s:&9B!#Zx$9y!#BT'z!#Av&!s/\!#BTc9Ff9!#AR-{O4f2Q!#[X/!#BO4a!sZ/f9!#BO/!|#$|!s{1}!#BO&~!$=Hh5AO3S:0Q5}Q8p!#7]&:1!#A#|8kQ8gO3S:2!#@t09NO7S:3!tGD!#@lZ!#@?B!t^&!#@?,:4!#@?p;O6S:5!tTA8p!#:k3[O1O3S:6!wc+7!#]ua:0!u`$!#@-':8!#=;N!sH9!#\6f!#[a,9^O8S:9!#=C&S::!#=Pn!#=H$i2J4__x!s^%J!#=VD1!$_s+f0Q1TO2f5O3S:;!#<P%9g!}g$:<!#;V%9Q9cO2f8O2O2S:=!#=X+8!#=X$:>f:O2S:?!s=&:Q1Of6!#=[$:@!s`,A!s`,9!s`&Bf:!#>:':!#<^%6O2S:CO2f9!s]%DQ1Vf=!#<D%]O2!sW+5Q!,Vp+!u$%E!sB&J!sk%F!tv'!sD%G!t/&!t{$HO2S:I!#=g-!s=$J!sf&!s3$KQ1VQ:KQ1Xf:Q!#=W$!#=T[!#=ZZJ!#=`'!tg$!#YO%GO1O2S:L!#=r:!sK'!&b--!#=z/=f2!#=~$p+04?!#>%<D!#>%Y!#=`$rO2S:MQ2H!#>4Es!#>40S:N!#>73tO4S:Oe!#>7,wQ8U!$g&&`Q1^!tj?HQ2Bf1!#[x%!tV65u!tN/!#>_%:P!#[8/`Q4xQ5uQ5ufI!tF'u!|_,5u!#?B,:Q!$S7/!$5`3Y!#uPH9[Q5}Q9!#KP&!#3;FS:R!~F4f!yG$SQ:S!#ud&!zG%S:T!$t_-!&\|,!#A>/:UQ6iQ5uQ8\O2S:VQ6k!s4%!#]$Ig03=ZS:W!#A-&xQ9?!s/$!#\~$xO2S:XQ6UO3O3S:Y!#Al+!sM0TO2S:Z!#Ai$:[!sH0:Z!#B?&PO2O3S:\!sE38]O3S:]!s=1XQ9BO3S:!s7-!#^S%uO2S:_O3S:`O3S:a!#A|%6X!#4D$b!#Ce2!tU3LO2S:cO3S:d!sH&:_!#xT0tO2S:eQ:[!uk%f!#D1&:g!t&&!s/,!t<':WQ!v;/!uz+:dQ!tp%!tn+h!tnCOO2S:iO3S:j!sk']Q:f!sk+S:k!tC'!s/+h!s/3!tX,\!wv65!}~$l!t@'MO2S:mO3S:n!tb96sO2S:oO3S:p!tY&!t[+q!tI'q!t[4b!sA4q!sA-!$\-':r!#G92O!#GGD9E!#Fx%S:sf1!#G\75Q9GO4S:t!#{`1:u!#FWB!#_Sb5ZO2S:v!#b-+8nO3S:wO3S:xQ3y!#|/,:y!s}B]Q3yQ:!$Ei&S:z!#BzD!u5W!#{%$!tf-{!tfG!#`<'O7S:|!tf}!uv-!#ZJA!v~%!tf-!#H0Z!#[W?!#`}$iO2S:~Q!#|:/;0Q9U!tD]}Q4^O7S;1!u,xxQ51!vj-;2!vjG!$%,+;3O7S;4!tiz!#f{/;5Q8mO7S;6!#KO_!#Ow%p!#Q;$;7!#ds/4[O3S;8!#=V&!t6_!u5&!#R=';9!u,f6]Q8fO3S;:!{i$w!t'+;!t'`!#dp$!#fl+;<!uqf!$j0+;=!su,!xw\!#B4'S;>!sVA9[!$'2?!#O;>S;?!#O>X!#O0D!#Mf'7Q6fO2f0!#Ln$4_f7O2S;@!&y]'8zf1!sB&a!sB%AO2S;B!sE&:>f9O2S;C!#N]':CO2S;D!#Ny$!#ch%5if7O2f;!s7%6O!sS&4Q9cO2S;E!'WG&;F!$+i+<O2S;G!sP&<!#N?%!t:$H!'Wx'!#do+!sT$!uJ'<!'3Z+O2S;J!sk,TO2Q9j!#OR'=O2S;K!sE&;f<!$+^'=!#P;'!#OI%=O2Q;K!t>+!su$!se%LO2Q1XQ;L!$+gV!#OZr;S;Mf0Q5l!#O</!$,53!'+X5!#f9+1l!$,LFES;N!#OH5!%6#$1JO2S;Og03>FS;PQ5`O1S;QO6!#OhF:M!sf$!#N,<!#O]%v!#O]1;R!#O]3wO4S;S!#O]-~Q8T!$zY&!'c8+!x8%T!|#/!sE0>O2S;U!$VB+Q5n!#VJ&p,1SQ7|O2S;Vf0O2S;W!${<:!#LI3!#G'+!$Bq':e!#I`&SQ8^!#FF,!sX7V!$Bl3!#Eb9!#dz$4O2S;X!#El&;Y!#ei08aO4S;ZO4!#ER|6]Q4<O3!#CN/!s^G3{Q:w!s^%!#7m'!#;Va!#<X1!#G<$2!zu$[!$?m+;!#xYC!#<6g4[Q8f!uV%!#<3'!tGD!#;[C!#b&-!wy\9[Q6`O3S;!':f$!x5'!$jn%NO2S;^!%Bi+!xrI!sc%!|B%_!um%!#<='!#;e0!#cndQ!#;D@2!#b+$;`!#;G&1Nf0!#;X$!%14$8}Q!$>O'4f6O2Q90O2Q92Q:F!#32+9m!$uy,;aQ1Nf!$8t%!#z=+7|O2Q9m!#8qM!#8MI!#Y{-!#880p,1S!$>K,!#`A$!#7u8=!#7r-Q1NQ;T!#7l%bQ;PQ;TO1S;cO6!uj-6Q7GQ7zO2S;d!#5q,!sA,bO2S;e!y<&f!v%'Q;e!xj&g!s4$d!#8<$2!#wU5~O4eS;h!#7e+82Q8S!#7e%!#7U$!#`DF!$R,&!#9B6!$>F'G!$>F'G!$>F'G!$>F'GO1Q2`f?O6S;i!#`{4g03>g!u1+!$T{+R!$d<+f=Q;Tp+02D!#8e>!#8h+Y!s/Z6Z!#WB9!$9UC!#u#`6_O3S;jQ!#u#3!#4UB!#t|{!t[&P!#9#K!$3kD!$3>,6b!#4Un!s+$I!y&<!$-x,6d!$/W%9`O2Q!$-Z$!$-P,8w!sE%!#4i15!sY$:CO2Q9p!$Kv%9lQ1Xf8Q;!#F5Z!#EuOf0!$+|Df>!#4l,?!#m|+!#4a8@!#4a/!|cA!|i0!#BS2g03@4S;k!s1&]S;l!s1%A>S;m!#7}'nQ9BO3!#h8%!#b:$;o!sz3!#ew%xO2S;pQ!$&{+;!#b7&!s/,o!s/4!sJ~!$'b:!s$3!$'r>!#cB/:Q9|O4S;r!$GX-:!$`c1!sY16!si4!#En$:O2S;sO4O4S;t!$+X,!#d[2!#e-%F!t51S;u!#dm1;v!#5@|:v!$'A$;wQ!$G\'1qO2S;x!#A;M;x!$G\&pQ4\O3S;yO3S;zQ!#b$-O7S;{!#5rY!tR@!#c8$!u#J!tc%!#du-;!#duZ!#dHB!vr%!t90!$&SC!#Z`\!x&%6;O2S;~!#Ig&<!'eW@Q;~Q51Q!%?Y'S<1O7S<2!#KQ`~!$mw/S<!$1wC!$dLD!$cwD!$-+q6mO!#]iG!#]f]Ji2K5__x10!s5$KQ!#8;@!#]x,8w!$+y$Q1IQ9d!#;e%!#]u'9!#Hs'9Q:@O2S<4!sI,!#]o,!#[`$5O2S<!s'$6!#]y+;IQ1Xf<!%G~&!$>+$=f4O3Q1IQ77!$,@%:O2S<7O2S<8Q:KQ:IQ:JQ!$+Z0!-[,-!s+\!$+ZZKf0f<!$C;R!%Kd/G!+nh$!#\<%:f;p!$+NH!#=U%:RQ:Tf0!#Kz,!$#30O;!#\/C;U!#IhJ!$a0CQ2`f>O6S<9!$DC0;bQ;c!#]bH!#]A%zO2!#]j&!ti?!sT%81!$E\@82O4eS<:!#M,,6Q8R!#]l+5uf;O2S<;!{m/Q5`Q5VO2S<!&X{$<=Q!#]~'5uf<O2S<>!$%^$<?Q;OO!%Ys'S<@!$/O/!sx%<<Q<>!|H%<?!sx%A!sX,B!$aeRQ:o!#Ad,<C!sE&!s/+!sN,p!#~@&B!s8'`!$'0,^O3S<DO3O3S<E!su+F!su'!s/4!$$s49xO3S<G!s=3;pO3S<H!s=1lQ8]O3Q<E!#As%!#`7,!u90!#BZ+S<I!#BM=!#_z,:t!#_z%O4S<J!#@_~!#~C+;[O3S<KO3S<LQ!$W'-!#][I!so%6]!#@b$<MO3S<N!#@b2<!$a@x=!u#N!tc%!#<`'O7S<P!tc}!#zm+<Q!tfBL!tf4R!#A7v!#~Q$;!vK+9UO7S<S!#@T_!$`N16]O3S<T!up+U!#SaM!tMW!#W-%nQ8p!#b0$<K!tJ+!$c,`!#z+%!#|$'<W!#B[M!}N]!&%B'5VO2O3S<XQ!#eW'8s!#|f$<Y!}VN<Y!$#J$<ZQ3yQ5z!y{+!#C=FS<[!#C@]!#z$J:CO2S<\f1O2Q;AO2S<]!sE&4Ff!#dz+2Q1Of3!$=Q$<^O2f!%59$<_!sS&;`!#CZ/9nO2S<`!#fO$S<a!#z2+9O2S<b!#;s$cQ!$`6-6O2S<dO2S<eQ!$`+':!sP%f!#D8%<!sv%g!sD$!#xu%<O2S<hQ;I!#sN-f9!&1<$<i!x;$Q1NQ<f!sQ%!#z%&NQ<j!#<k%kQ<i!#D2_!#y+V<l!#y+0!$I&2!#y$5p,1S!$`?ES<m!#Co/;OQ;QO6!ui$;!#h1$<nQ;PQ<;O1S<o!#h15rO2S<p!#@L%q!s?,84O2S<r!sk&s!vi,r!vi&t!s4$p!sG&u!wv%v!#B-36O4S<w!#xt,87Q8Q!#A&85nO2Q!#x16!%>]=!~cW!~M/3{Q;^O3S<!#VaN3{Q;_O3S<y!~M2!%i:D!#Da+~!zo'f0!#o500!#o5$5~!zh&!&9A:!x\'!v^&qQ!#lv&;gQ!wW%!wT47O4eS<z!wT-;Q8P!wT&!#FR11NQ5gQ1OQ<!$im'PO2S<{!xY%|!s5&}!#Ev$~!tR$?!y'$|!y'%=!%y[,S=1!#Gj,!s}$!%QELQ2`f=O6Q!tI&=2!yL-}!#GP$!#GF,=3!%c'%!%q['E!$#k%=4!#PN':Q=4O3S=5eS=6Q=5!%jj&S!#Ke%!sO+<!s:-3S=7eS=8Q=7!sV'Mp!$Te&!sV&>!s:-3S=9eS=:Q=9!sV'Kp+04H!sV-@!s:-3S=;eS=<Q=;g03A\S==!+o814I!&0{%=>O1S=!$Z9$JQ2tQ=>!s>%@Q==Q2zO1S=A!sD'{O2S=Bg03BAS=CQ1PQ3AO2S=D!$2+$!x7%=!+=q$J!sB$!s?&3B!#6%0S=!$Yr$!sY'GQ3ig03BiS=H!s}%f1O3pB0000i2L2Ha!wZ$LS=IQ!sS$!t1'!s~/!sF$JQ!tg%!s~%KQ=EQ=G!tT&<{!tT3L!st&!tD%1P!tD,!t>'M!t>0!sh0!sF$N!t>&4RO2S=OQ!ut+!&CQ$!tF$4S!tF3P!tF04R!tF5Q!tF0!sh0!sF$R!u^'\O2S=S!tF,1\!tF+1]!tF3T!uf1\!tF5U!tF0!sh0!sF$V!$apB^!#Nr9!$S?&7NO2S=WO3S=X!#P&&c!sQ3:oO3S=YQ9yO3S=Z!#Nu'S=[!t,&!s/+!t6+;k!s+$l!s+$mQ!#W>$Q=WO3!t5'd!t50!$Q:$2HO2Q;p!#P-2S=\!t7'!s/>!t[/!$pdS9Ff4!$ox,!#kN:9|f:Q!#k?$O4f1Q!$1sF!#cPE!%$I+=]!#Mlw!#:~$!$Q>$bO2S=^!%MS38O2S=_O3S=`O3S=aQ!$2Y-!t,G6]!#kh&f!%4F&=bQ3yQ=^!#<8+!#PA{!tyJ!t`%!#P>,!t`}!um+!t`Ba!t`R!#jZE!#R?[=!&57'!$sT9<O6S=c!$8Xa!%QG18f!$4}+!#P6L!#RQ]pQ;[!#RQ$=`!tGJ!#RNE!#Us+!srB!$:_,!~']!s+/!&TT+fO2O3S=d!~<'[!$w{0!/I{&O3S=e!}X%fQ4?O3S=g!#Gc+;:!$]2$=h!~\N=hQ5A!vs&f!#S/=!#S39=i!#S3]!$vE$K!s+$!$vKC!%,0&9f!u}$j!#EI&`f3!#Hz'3Q9_!$u&&!#S$+4!#HV%E!$:G%!#T5'3!$:q$=kf;O2S=!#R[&;Q:HO2f!&p}';KQ1Xf=!&6B$=mO2S=n!#S`+<O2f?!t0%7<Q!$ut,!sz$!%4<$Nf=f>O2S=!/Ed$Pf?O!$MK1?!s]+?O2S=q!#Io/!tb$5fO2Q1Of<!#HG'rQ1PO2Q1NQ=p!s]%!#P#+=s!$O$$=!$vOf!#@H&!#pyY!#T#%=tf0Q5lfI!#T%6KfLfJ!#T%5!#JU+TO1fLO2S=up,1Sf>fCfDfEfGf_p+04Mp+04Np+04Op+04Pp+04QOFS=v!#Nc$i2M9__sat5905!s9$Mi2N!s9+!{;%Ni2O!s9+!{H%Oi2P!s9+!#PM$Pi2Q!s9+9!s9$Qi2R!s9'1!&%\$Ri2S!s9+!#P8$Si2T!s9+!#rK$Ti2U5cstr!s[%Ui2V4cstr!s4$Vi2W7heq_!s7'Wi2X6heq_la!s6$Xi2Y!s6$sn!s6$Yi2Z5heq_c!s5$Z!y[,=2!#IB%wQ<;!y;+<;!y;&!#[v$=xe!sR'JO2S=yQ;PQ=2O1S=zO6Q<nQ!#WZ689O2S={!t-&|Q!#WD&!#W9$={!ss&}!t1%~!#Rc3;O4S>0!#W9-<Q8O!#W92!#R0%<Q!#Q}-!sK&!#Q815`O2Q<=!sK+!#P`$!#P6$!#Od$=<Q=;Q=?Q=@Q=AQ=BQ=DQ=FQ=IQ=JQ=KQ=LQ=MQ=NQ=OQ=PQ=QQ=RQ=SQ=TQ=UQ=Vp-0!#I8J:WQ6U!$5K,U!#H70nQ:cO3S>1Q8]O!$sa,>!#pk&!s/]!#GrS!$4O$!#Gr,!$3i/;u!#q\+>3!#GcB!#G6x!$i;$!$3FX;[!#F\&>4Q!#q_1>5!#D}|!t|J!tc%!#ow->6!tcZ<QQ:yO7S>!$nxZ=cQ<1!#AFE!$UIe!$ivD!$TlD!$ht,!wmW!#Ay$!#am'!#Gh:=O6S>8!#AQ8!$1sp!#AL-i2[4__p!#4z$[!#3~G!#AQ'1Nf8Q<5O2S>9!#m=/1Of7!#mj$>:!%8H'>;!#Ah+!%8>0f8!+j[&><!#mq%>!%9W&=k!sS090!#Ao&S>>Q1Vf>Q=m!#AS'!#n/$;!sE%?Q!#AS'9f:O2S>@!#AS%!sG&!#^o$!#AV%;O2S>BQ=o!#AO2:!#AO';!#AO&>C!#AO&f:!&y|$2fEO2!#A5~!#A5D!s+$[!%8p$<<!#eN+=u!u,+D!#D2'IO2fI!$3d4!$3`,J!#Ar0Q!#AL2!#AJ=!zY$!#i+$M!s+$!$hk$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#?V&=w!#<r$!#=G%!$WW%=yQ=zO6!#jF1=|Q<u!sR&qQ!#>d$!#>a3<O4eS>E!#>a,=Q8N!#><9!#nt1!#><~!#><\:c!#>-2!$0t&!s/]!#>-A!#=Jf!#;nD!#:SD!#:4[<0Q=cO7S>G!#:7~!#:7~!#:74>8!#::@!#u%$!#TGA!#9t|!#9lP>;Q>=Q>>!#S:$f>O2S>HQ!#87$>AQ!#7e&f!,-4&:!#vX$>CO2!#7D~!#7DR1NQ>D!#98$!$tj$XfIQ1e!#79~!#79~!#79'!$w-%;V!#793!#71'!#zQ,!#719=O4eS>I!#71,?Q8M!#71/!$h6Gc!$h1ccQ;iO6!$h/7CM!%J'+gQ1f!#zd,=4!#<i,4!#<i%f?!#8uT!#8i8!|3B!#7S$!$C#+!#qi&8]!%GU$>J!#pH&>K!sS3>1!$C|,>L!#8G&!s/+K!s/4!sJ~!$^bS!$\WD!$TzD!$[%D!$YfD!$XuD!#kmD!$VR~!$VRY!%t{_!&s$%f!%zO->M!#9`~!#9`-!|AB!#fs&0O3Q4IQ!%^-$<4!$VO%4IQ!%]h,!#L<+Q:DQ=nQ!$V;=fO!$V;~!$V;DG!$V;CH!#9F,If!&zD,RO1fJO2f<fAfBfCfEp+04Kp+04L!#9Z1!$V8/!#9PF!#9DAS>!s~$;Q=4Q>NO2!%Y2g=f!'EN+!#oh+\Q4[O3!'EQI!z8%!yH/Q!'IK'fO2S>O!,=Z$!#8=$Q1NQ!s8$Q1x!$AG$!%Yd0f0!w2,!$ZD$2p,1SO!$YVR<|!#;0E!$YQEcQ<9!#;00!#=Q+!$YOK89O!$YO+c!$YJ>>!$YJA?O4eS>P!#>A,@Q8L!$9l2;W!}_$?Q5nO!$9-+>Q!$X<J!$W~4!$WA=<FQ!$V'$S>R!#9q&S>S!zI+!$UlD!$SqD!$RVD!$Q8D!$PGD!$Odf!$O+D!$NW~!#K~,!$N3I!$M}$!$C9'!$M}I>T!~`5!#9rK!#yd?<]Q<_Q<aQ<cQ!$LC$<gQ!$Kq0f9!#L&$!$K\&<k!s;%!$D$$O!$KX~!$KX4>UQ!$JX1!#qa0;g!#qK-;f!#Vo$V!~74@O4S>W!#q@-BQ8K!%jy/rQ4tf<f<f!~N&f<Q!#6p&f=!&G3;>!&G34<Q!&Fp&<!&FpUQ9C!#YH&SQ8_O!$9#'>X!#Ey&!s/\!#Y=A!%2:E!$`DD!%1>D!&?dC!&>PD!%0rO!sH:!$-OF[Q3{!%?A%!&=/'>!&?'`!$0g$!$x6+>!tw,!%}=+!#Ekw!~w@9aQ9eQ9hQ9iQ9k!$X<+7!%@<$nO2S>[Q92Q9qQ!&8R~!&8Rf?f>!&8R~5q!%yDD8A!#?PABO4eS>\!#4?,DQ8J!&8R/!'dz,EO1!s0,fE!$QW&!sB,!#DI'!&W]&!#4_:!%}V,!&mU3!sv,!#4o%!s80!$X3G!{x;!#O&^!&1#+>]!#w`,9^!'B$R]O2S>^O2Q!'B$,!&&4112:!vB/p+04?!#GC1!yAL:MQ4R!yAFC!yABD!yA$_!yA-!&v6'!'xd%^!$--&HO2!s1'!s|$S>`!su4IO4eg03DZ!st%O2S>aO6!s$Ag03E;S>b!so/!&xd%lQ8XO3O4S>ceQ>cg03FHS>d!sB$!tG'GQ97O3S>e!s[&8I!s/'!&y1%Q!&y\'!&z/'!&zL'!&zz'!&{?'!&{\'!&|L'!&|i'!&}U+!&~5'!'#8%Q!'#u+!'$h'l!vf'!#;Y2!s$1S>fO3S>gf0O4Q!u{+GQ97Q>gO4S>heQ>hg03G\S>i!wX$!'|~%4JQ5MO2S>j!+;a<4JQ5NO2S>kQ5SO3S>l!sG6UO2S>m!+/h1S>n!sQ6WO2S>oQ5YO3S>p!sG6dO2S>qQ5hO3S>r!sG6\O2S>sQ5aO3S>tQ3iO2S>uO2S>vO2S>wO2S>xO2fdQ>iQ>lQ>xf`!s1$nQ>wf\!s1$pQ>vfX!s1$rQ>ufS!s1$tQ3ifTQ28!$P|$!s$%!tP,!vE$Q!&fw'J!&fwP?Q!&g#7!&fwWG!&fwJ!#fLC!&fw&>yQ7b!'8F%!ug,k!ug&>yQ7JQ7cO1S>z!sL4m!sL1dO1S>{!sL4o!sL,8GQ5XO1S>|!sL4q!sL-8!sD4s!t8-r!sD&3iO!'9x'O2S>}eQ>}eg03H7Q>y!wo%2FQ55!%Fm$IES>~O2S?0Q!+`&$>~Q4!us$4Q2FQ!s=/1PQ>z!s=55TQ>{!s=6VQ>|!s=6cQ88!s=6[Q7rO4Q2LQ?0!~@1S?1O3S?2eS?3Q?2Q>iQ1VQ3EQ1Xp!'nw<!s%~!s%CkO1O1S?4O1!s${S?5O1S?6O2S?7!#;h$1!%nc&5RO2S?8Q1XQ5RQ!sJ%9O2S?:!sM&4m!vX$!}C&5HO2S?;O2S?<!sn/f@O2S?=Q1Xf@Q1lO2S?>O2S?!0V@$VQ=qQ1X!'AY%1Q1j!te%!s[$AO2S?B!ss0!sa$CQ1Xf>Q1LQ?4O1S?DO2S?EO2S?!%r`$VQ3UQ1!07o,!u3%GO2S?H!uZ0!~s+O2S?IQ!,zg0!tz$JO2S?K!s[0!%9T+S?L!t6$^!t60MO2S?N!t61Wp!$ju&S?O!t6$!s8'Q!u5%PO2S?Q!s[05gO2S?R!wG$g!t&&SO2S?!-P^05`O2S?!ug$5`!sM&VO2S?W!#7i$?XO2S?YO2S?ZO2S?[O2S?\O2S?]O2S?^O2S?_O2S?!sn$aO!|#$3EQ?7!#D%%!,~s'Kp!+#9$2?O3S?b!#Dv/!#RM-!#DWT!-+sJ!#lL-!u`%c!#DS&?d!#MNG!#L|&4E!#D7$?6!#D50!#KC'!&{l$!ud+e!#D;/4Q>iQ?:Q?a!s/$8Q?9!uxb!&0v\!#4e2[!~=/fO2!#Q-/Q40!$@T-!t+@xQ3yg03JSQ!$Z7/QO2O3S?!'-@&!w<P!zs%?ff0!%'?$!|`'mf1!t#$S?h!wU;C!+a9&2CO3!z9n!w?:!-5cA!v-$!&2[,!vsK?gQ51Q!zt+!v[Rf1Q1If0!&$N'XQ?h!{$=!w0$!vT$O2!v[;!{0&<Q?`Q>iQ4mQ?;!~U24o!'Yr'+01a!wC~!wCR!'YW'!{8L{Q51Q5J!wCa4n!wC&f1Q5!-8W:4m!vS>!w;&?Q?_!s/$=Q?>p+04E!#akT!$sx$AQ:_O3Q8`!#ak&?i!sP&!s/]!#ak8S?j!#an~!#an~!#ana!&w?D!&vj-!$$1Kl!$$1'S?k!#a>~!#a>R9oQ9p!%lR$1l!#lmW!#a'{@!#a',AfBf9f:f;fUp!#`t'!|[$p+04FOA!}/6BQ?^Q>iQ=qQ?A!#]v^!#fC,3}!#],G!$N}+0O2S?lQ!-J30f0fA!u-%2!#6d;!s%8!}M~!}M~!}Mf!#k]D!$2r-!#E2K@!$2X+!}J~!}JS>[!%vv'?@!}J~!}JbBfA!}J>G!}J8FQ?]!s/$CQ?!sM$B!#;SY:Z!#;S$!$?6%e!$?,$?m!#;a'n!#;'&!s/\!#vNc!&vdf!&us[!'6qB8n!&uX39O1O3S?o!#:H'p!$d9D!&u'D!$>/r!~;LD!#<b,q!~>~!~>B!$&X'6!&&W'!&&v4>9!%me%!'2;$Xf7Q4SO!%Gr+4!&Ju,!#=I$!#3$'D!#3$~!#3$14Q!#3$B!#=J1@!#3$%T!#3$'!#=G$!#3$<HQ?\Q>iQ3UQ?G!#WA2!-W6+!/5M$!#Kk8!s%+Q!#3YI!%f1':`!#3k0XQ:eO3S?rQ:[O3S?sO!%f@+!~}'!~o+!&e$D!%4U\!&WO+?t!&_A^!'%NB!%O~+y!$%P$!#RY7!tAP=c!tAA!%}h$!t6e>8Q!'b0F!$L2~!$L2Y?d!#4F+S?u!#4QyB012[i2\4__p!#~{$\i2]4__p!'_@$]!|HH1!%1t&3O2S?v!%{x$Vf:!#4V%1Q:@!&Y0-f!$K|$6!s8->Q1IQ:B!'^u$?w!#59$76Q:EO2S?xQ9q!sr&7!t'$;HO2S?y!#Gz-9O2S?zQ!'?r&!#Xh/!#5^~!#5^%!s+$[!s+$\!s+$]f0Q3EQ3MQ3U!&Xe2!#L><!&Xe+Up+01op+0!-%0$?!#LP6!#6/$E!#6/5KQ?[!s/$IQ?J!#ZGx>Z!#b/1}!#aER?!-[8%!-p&5f0Q4T!vE-T!#\i~!#\iM51Q!#AA'!ur-?k!#\?UXf0!#=f'Xf1!#Sq0!v$0Q!v$=!x^&NQ?Z!s/$LQ?M!v<y8e!x^c8v!x^?3O!|2,+02;!#=^?!#468!#J379A!%SR$>JO3S?{!#=?:!'w{[?tQ8j!#:?[9UQ!'w8]:5!#:}0!#8v&!#8ti!$oX&B012\!#8UBVQ?v!'Ro$Vf9!#8H'6f!#8H/;Q1IQ:>!s8'!#\]-!#F:'6!#F:~!z,%!s+$!#7T%!#7N'5l!#7BB^!#7B,!#7=CB!}]6QQ?Y!s/$OQ?P!#FF1!#xg'JO1Q1]O2!s5,p+04B!#5X~!#5X,!$;w/?q!#5-T!$;u$Xf1!#KL0!~I/!#{_-J!%gV$!ua>!vZ&TQ?X!s/$RQ?S!uub!/,A-!#u^CQ=d!#mLV!/+-&!{n%5fO2S?|!v/7Q!#|=~!#|=;=d!#t<\4EQ1XQ?|!#t-9Q!#{x7WQ3i!s/$UQ?V!x-~!x-5!%tr+!u[HS?}!x19_O2S?~!uh7S@0!x4~!x4>5z!x4d~!x4L!$<r0!$<~3!$,k%g03K6S@1!$=$%K!$=$P@Q!$=07!$=$WH!$=$JH!$=$'H!$=$'H!$=$'H!$=$+@2Q7aO2S@3!#|q$@3!v[$O!$5T0@1Q@2Q7cO2S@4!sO&4!sO>dO2S@5!sO&5Q5H!sO;eO2S@6!sO&6!#sG$!sO8fO2S@7!sO&7!#iI$!sO8gO2S@8!sO&!#[~$!sO9hO2S@9!sO&9!uC>iO2S@:!sO&:!tr>jO2S@;!sO&;!sx>oO2S@<!sO&<!tr>pO2S@!,g{%@=!sx>qO2S@>!sO&>!sO'!$@C0!s$/S@?eQ@?eg03L@Q@2Q!$@J$4|Q1^O2S@@Q58!+[c%7aQ?6O4S@AQ2FQ!s@0c!s@&B!s@4dQ5HO4S@C!s@4eQ1lO4S@D!s@4fQ?@O4S@E!s@4gQ?DO4S@F!s@4h!tP&G!s@4i!t6&H!s@4j!sZ&I!s@4o!t6&J!s@4p!sZ&K!s@4q!s@&LQ2LQ@@O1S@M!}W7O3O3S@NO2S@OeS@PQ@OQ>!$vY$!x:'!}t+!0Q7'!s0%g!s0'!}t%JO1Q2`f0O6S@Q!xa&Q!+p1&@RpB112!0?I$!t&Z!&Mm$!t/%S!t/&S!{^&S@T!t/%S@U!t2_c!t,%V!t,&V!t,+W!t,'X!t,^4s!t,%Y!t,&Y!t,+Z!t,'[!$>N$@\O2S@]O2Q1^Q!+xP'J!#zq$Q@RepB0125Q>iQ@UQ@]!$IU$MOS@^!tR,!sR%T!sR/XQ@\Q1^Q@^!to,!sM%W!sM/[!#}D%@^!u4,!sM%Z!sM'!#:B+!v/2g03NmS@_!#:5%M!#:5PB!s-&AQ!#:E/!#:5WJ!#:5J!x$D!#:5'`!{I%3S@a!x2&a!&Zo+!{F6@_Q@`!zy-3S@!27o%@bQ!25Q'!s_=c!sZ%!+wF%@c!sZF!y{$3S@d!sZ&d!sZ1!#6{+S@eeQ@eeg03P8!wt&L!wtQ!wl2!#?3&!wtXI!wtKI!wt+I!wt+I!wt+I!wt+Q!#5j12`Q1e!s=6!+sk&l!sB6c!s=84s!s=%!#6Q,2S@feS@gQ@fQ>ig03QGS@h!$\}%KQ@`Q58g03RUS@iQ2DQ7}Q2NO4S@jO4S@kQ1VQ!sU3Q!sP%83!sP&lO4S@m!sP>7{!sP&nO4S@o!sz?5!sP&pO4S@q!sP?:!sP&rO4S@s!tL?yQ7bQ5!2;K&!,Bz$S@tO3S@uQ44O4S@vO4S@w!skB!+bO$RO3S@x!s^&yO4S@z!s^A!+`A%!+aq'@{!sc&|O4S@}!scE!+y[%1PO3S@~!sc%A0O4SA1!scEP!+ac$A2!s^&3O4SA4!vwA!sP%5O4SA6!vwEo!$Jc/!,][,A7O3SA8!su&9O4SA:!suEqQ7|O3SA;!s^&<O4SA=!#9t$A>O2SA?O2SA@O2SAAO2SABO2SACO2SADO2SAEO2SAFO2SAGO2SAHO2SAIQ>!&8K&!%I,,4!sB$J!#Q@~!#Q@3!%'\+!#VH\!%&3$!#dq8!$Sl'AO3SAK!#QG~!#QG9!%-i$!'PC'SAL!#QJS!#ap%7|O2!wk&M!ud9E!ud0!'IK04!#9v+!%7[$@`!'7~$AO!&Jo/QAO!t8/PO2eg03SaSAQ!sY$}O2eQ2Dp-0Q5;!zi&@jO3g03TlSAR!{203!sG-SASO4Q!sl%ASO2!+y1,101eQ@keSATQ>iQ@mQAH!%wH/1!$t0$IQ<<!tf&UO!%_h&!#Y8$A!/Ws%Q?}Q@0Q!xY~!xY>X!xY0!xVXQ?!&OP%!/^U8Q!xD4!&Tt'!xL5rO2SAV!'='%!xL'V!t,,O2e!wV&83!xD7lO3Q!x?;lO3SAW!x?,W!x?6meSAX!x?$oQAG!'Nj5BO2SAY!xO0!'Nm1CO2!'?w,!'TE&0126SAZ!#4t+AYO2SA[!uZ'Y!sZ2SA\!#p=G1!'3_68_!$;4&A]!sE&A]!$:V-!y`+!&mE%s!+577!&Cx%8Q!+P4&!$E/C!''A9!'jKA!+hm$!'hc~!#7c'!'>\,!$0:\8eQ:5!sd\;5Q!&>uF!$-M~!$-MY;>!$;s2!#366SA^!#393!$-MS!s+$!#t]C!$<2&9bf0O2SA!}E$8xf!#[{'9l!%x4$!'`e&2!'a>+9qf=O2Q!$,n$?yQ!$,N%!}R$>@!$,O~!$,O@SA`f0Q3KQ3O!$:u/!#u,0B!#u,,CfD!#4++=p+021p+02!s0$Ap!#u$0p+04Hp+04IODSAa!#9h7!w6<!#}12B!$\`+!#|{n8j!#|=^9U!$8<~!$8<]!$;1?!/ko2!|o?!|lX!%nwFVf7Q!+o4&9Q8{!'I='91Q9!#HA$!/l81!{pm!%n-+3EQ3M!{UJ!{NA!+ms0SAbO4!#<Z&JO2SAcQ;PQAYO1SAd!#?u8zO2SAe!#?u1e!#=u3SAf!#?}&7{O2SAg!#@$4n!#@$=nO3SAh!#@$+h!#@$2SAieQ@oeQ>iQ@qQAF!'0~/@O2SAj!x1%!#?z/5ufAO2SAk!$JC$!#?r0l!#?r,jO2SAm!uW'j!sU,SAn!#?m1!#?pM!$Gd+_Q?sO3SAo!#?~'p!#?~&p!s\3!&^M1:Z!'Lh$AoO3SAq!sg+r!sg'rQ!$2Q7:ZQ:mO3SAs!s=1lQ:o!$Uu+]!s~&tO!%MG'Au!t$'!s/8!$US8SAv!$IeM!'0?h8pO3SAwO3SA!+/\0Q:zO7SAy!#4LB:!'GrzA!+,<2SAz!#7uY!$LqFp!#CZ-SA{!t9[}Q:5O7SA|!sgZ;2!&&m$A!'JWZ;5Q>8O7SA~!sgD!yAE6]!&W,'!+'L'SB0!t$C!+$/-!tJ\8fQ8n!tJ%A!+&w'B1!t$`!'/q%!+2i'B!%tDC!$gd-!#J9D!u0%9!,06%B!'q='B4!#Ft4SB5!#=4o!#Fz6B!$N9K!$\7'7!&@&$B6f0O2Q;@O2SB7Q!+%e$!'Jj,90O2SB8!&@4%B9!#;@%5if8!#GF$SB:Q1VQ6Of=O2SB;Q1VQ;Gf?O2SB<!s3$IfAO2SB=Q!'K$$9jO2SB>Q:KQ1IQ;L!&?]%>!t/%!%t=$!$Nb%>O2SB@Q?C!#<[+;L!s<%!sy$B!#HG[!#?g`!$O&?!#H\&!$O&3!#?|-fB!#nL-!$O&&;f<f=fW!#HeKHSBC!#@E/BD!#U_\!$im+BE!sE&BE!#:b-SBF!#:VM!#7l[9U!+<g$BG!sgZ!$]5BA!+<:1BHO7SBI!t<Z=c!+;e$BJ!sgC!#6ND!#5LD!#4wl!#4q$B3!#8G'!#fB+BK!#4r2!#4i}!#TeL!+v;%B6!+uE%BL!$JY'4a!+5Z&BM!$JU'B8!s;+N!+^^$?wO2SBOQ1IQ!,;_'5!sH%P!&$v,!#G9&:Gf:O2SBQ!#Fb+!#3_~!#3_8!$[]-!#3VR!#U7;!#3K-CSBR!#3K0S!#Lj%j!#Lj$BTQ;PQAjO1SBU!#Lj784O2SB!#ea$SBWO2SBX!ve&BV!#J?,BYO2SBZ!#em'5O2SB[!#Ln4p!#Ln=pO3SB\!#Ln'B\!#Ln3B]eQ@q!#Ln$sQAE!'6&;!$0WE`fB!'6&+B!zQ%!#MN1!sz1K!sz+K!sz+K!sz+K!sz%C!sz+!&@w$!#P$%B_!{z$6SB`!'6t2J!#gu%BaO!'5C&?QBaO3SBbeSBcQBb!'6t/K!'5l,A!s:-3SBdeSBeQBd!'6t/L!sV-C!s:-3SBfeSBgQBf!'6t/M!sV-E!s:-3SBheSBiQBhQ!'6o4NO1O1O2SB!yb$!,#?%Q2tQBj!s>%l!&OyB!'3n$GO2SBm!'3n,G!$,;$1J!}[4SBn!'3n0G!'2N3Bo!'3n0!#nX0LSBp!&QA=!#4e;!s%%!#<U1!'1V27!um%q!'2v&QO2SBr!#Q%'!$sG+cO3SBsQ9y!#Q2+Bt!#R'9XQBrO3SBu!s=&=W!su4mO3SBv!$^529x!#RK+o!'y5%!s$%!t@&w!#T-3!+]i&!+^_'!#SW'!'3{-!$ug&?r!sL36SO3SBx!s=4TO3SByQ!'^_$!#?c$z!tY-!#@-&t!s/3!th+!ut+BvQ>J!u:-{!sY'w!sk<!sA,{!sJ=!sn8!#UG8!s$,SB|!u<&!#B#&!&Un~!&Unp!'/g[;0!#o'G!+Wt\}Q4AO7SB!#SQC!&W@~!&W@Y!#tM\!&W='SB~!sVA!',|%!#Cf'C0!',9:!#Cr8SC1!#Cu]!',=Q!&Wp-!''o$<b!'&~$!#qO&=O2SC!%-R&=Q:!+S+08~Q!,XU,=!+{F-!#Pq$C3Q?CQB?Q!#Ph%!#@\,!sW$!&iG&>!#>5&C4O2SC5!#>1%C4!#=J-!#D>U!#D\r!''m0C6!''m$P!&X{?Q!#Dl,RfS!#?N+[O1fSO2SC7p,1Sf@fJfKfLfNffp+02Lp+02Pp+04Tp+04Up+04Vp+04Wp+04XOHSC8!#Dy,!&YCMi2^!'&z'!$fK$^i2_!s9+!--1$_!s+$!&GKBC9!xB,B^!#kQ'B^!#BJ/C:e!s<'JO2SC;Q;PQB^O1SC<!#Fb89O2SC=!sU&>!s~+C=!s~1?!#F\':O2SC@!#F\4r!#F\=rO3SCA!#F\'CA!#F\3CBeQ@s!#F\$wQADQ!%mq$!t|%5t!tf'p,1SQ@t!tg+!#ZV&s!s;$SCCQ!0nw%3V6SCD!t\+2BQ5tO1SCE!&#9$44O3SCF!&K3-!$3$TB}!#5Fe!'<c2sO2SCGO3SCH!#5/'I!#RRF!si+!v$%J!#R]1O!-F}M4DO2SC!+^l01!ti&LO2SC!1>0%f1!wR/!~K/!'\{$!$:3$2SC!$4m/Q>iQCCQCF!wB&!w?3!$0C%!wD,!ur?CGQ3yQC!%]#&!uX;QCC!-87&!s+$@g03W6SCO!y8+5tQ!/P5&p!$A<eCI!$@jRC!$=u5!$:p~!$:p<!yf%CH!'y=$CPQ!$:~dCLQ1x!$:~J!y-&4qg03XKSCQ!$Ol'4!~g'!$J+&xO2SCR!-?;+CQQ2tQ1Ig03XeSCS!$PN+!sX&6!/#5$xQ5E!-E0e3yQ4\!z9DR!-Bj3CTQ!/O/'5t!/O%-1NQ5tQ9=O2SCU!|d$+03Yf1!#S@2LO1f!}\$V!#Ro,CVO3SCWeSCXQCW!#S@/M!#Rh0!s:+3SCYeSCZQCY!#S@/N!#Rh0!s:+3SC[eSC\QC[!#S@/O!sV-G!s:-3SC]eSC^QC]g03YGSC_!un-<Q1<f5O2SC`O2SCaQ1XQC`QCUO2SCb!#8,$!s<+!v9%!'+c$O2SCcg03YnSCdQCaQCb!sO4^f!#Ri$5Q1xO1SCeO2SCfO2g03ZWSCgQCaO1Q4{Q!#C'%X!sY0X!s=&CgQ1X!/b^$O1i2`1y!sH$`!sN%SCh!u#$!#X$&!u>%iQCUQCfg03[5SCjQ!#D@5N!t;0!s19N!sS&!t%$g03[[!s7%g03\>Q1N!td&4O2i2a1m!s]$ai2b1n!s1$bSCk!w+$t!-R@&tO2Q9=QCeg03\bSCl!|D&!s%%2t!|J$!tZ84|!sj&2tf0O1!$%y%5SCm!|]-SCnOBO<O6f4O4QCc!#Xy5Q!#Xy%CoO1SCp!#9U%2tQCo!s>%q!&o}S!}z4!0z4[!#9^?H!~K$!+0_I[Q51QC!+W`6!#>fV{!tI0SCr!tLG4=!tL+SCs!#ibH!xz'!#>5$Nf0!#>2%t!%y_$Xf1Q1NQC!};,!sQ%f!-nj%Xf2Q4F!}S%u!#Iq4f0!~O&?O2SCvp,1Sf9O3SCw!#8K,!&gvMi2c3Hx!#6Y$!'Jz$!#G^5!zh&!/^A%O8!$}=2Q!$RZ$!u^%xO!$Rm,!#E<1!#E1&Q!#E+0CxO1g03]GSCyQ2mQ@t!sr$O1!#E;%O!$N-$!#G>/@uO4!#Gf4v!#Gf=vO3SCz!#Gf+z!$N65weSC{Q>iQ@zQAC!#Gf/66!uO%60!#G]0!$`X$2SC|!uR866O1SC}!#GX-~!#GX~!#GXI6!$#~'D!%E@A5|!#G%U!#Fv0Q?!/3:%D1O2SD!y6'?!/77%!#Fx4Q!#Fk5|QC~!#Fkf62Q3yQ5!-?qBQC|!#Fk0Q!#Ff,!/3{$!#FfkD0!#FfRD2!#Ff~!#FfT63!#Ff$D3!#FfeD1!#FfN!#D5-66!#D5166!#D5$D4!#D5-!#C`$!#C6$!#Bd$C^QC]Q!#B5'66!#?k$D5!#AD%D4O2SD!~`$VQ!s<+!t/%!#B''D7QCdQD5QD6!sJ3CeO2SD8O2QCgQD5!#Ai?!#AD'CiQD4QD8Q!#A4^CkQ66!zo$!#Fz$6!#@M&Q!#?O/D7QCpQ!#>x~!#>x_63!#>xSD3!#>x4!#=ZW64!#=P/64!#=P+!#=86Q!#<yZ!s+$!#<r`V!#6e%!'Oy'QAV!#6b-Q1VQ!#:F9D9O1Q!#<m$4R!,[y%!#<m>x!#<m6y!#<m=yO3SD:!#<m'D:!#<m5zeSD;Q>iQ@}QAB!#}3%!$Jq+!#|L,Ak!$Ll+SD<!#=%0!$u{,2SD=!uf3LQ2Bf0!ue+!#Rf'JO2O1SD>!um-!w4$6SD?!#>I%!$Kc/!t1,@!#`q&DAQ1VQ!tA5!w%$AjO!+XI-44O3SDBO2SDC!#7S/!s%8!#v\2i!#un&!+UX'_!%yY$DD!#u$+DE!s^4dQ!$Ll+D!&}<&!s/,!sW49xQDD!sW+G!sv4jQAt!sE+H!sm'!s/+G!s/3!#xn5!,W5&:p!tj$!u5-I!sd'I!sv4E!sA4I!sA-!#vk&SDJ!#vn:!s$%SDK!$9oN!$L:e!$:[D!$JXD!,PG[;2QBHO7SDL!t1D!#xeC!$I:f!$:4r!ul9B4!#@RFB3!,7L$DM!#ui0DNO!,K5ND!#85$!$:^Z!~a>!$Gj$B9QB:Q!,I[$!,IQ,!#uA,SDPQ;JQ!$G-$!#t{-BB!#4l%BA!#4l-Q!#t_t!$:7USDR!,HC4!$FXvESD!#s`$!#J|,D=QDB!#J|f!#Mt%`!#J|BD=!#J|0SDT!#K#-Aj!#eK'!$HFL!$Gjq!$GKD!$FWD!$F8~!$F8YDN!}{E!}x`B!$EXNBLQBMQBNQBOQ!$DW4BQ!}^/U!$9x3!}D}!s+$!$DU%Q!$CK1DV!#ms'Q!#mn,!-ig'!u3$!#B3&!u5,W!#mx4Q!#ms8!s95!#m}h!}MFW!#m}3DX!#Pn+Ak!#Pn1AkQ2t!up+1SDY!#J8$p+03U!#PxF!$j<$FO2SDZ!#Q&%[!#PH+DZQDYO2SD\O2SD]!#Q5%!sG1!w$-^!#8L$_QCdQD[QD]!sR4!#P%,!s]&1SD!tD$a!#QR%[!#QRL\QDa!#QRbDZQDZ!#QR%DZO2QDYQD`Q!#jtMCm!yF8SDb!#R=-_!#R=Y!s%8!#FH2o!#GI-c!sE3<G!#HA-d!#E|&!s/+c!s/4!sJ~!$?-D!#G>&e!|x,!%0U$!++Z$X!+M`5!->K$!,wF<{O4!+,8+Df!#Uwv!#\u%^!+we$Dg!#V,S!sg%Dg!#D2%h!#n55!#9Q9!$pS[=^QAwO3SDiQ!,ZkU<MO3SDjQ!+NM~!+NM%!$rQ'<O3SDk!t|N!tn%!+0_,!tnw!t`%!+N[I!w3%!t`N!v9F;[!$^$'!+x<'!s}`!#Dt$!+KEK!#M\~!#M\+!#v1HDj!vx+!#BF2SDl!#BKqJQ!#7L=!#<O'6cf6O2SDm!#`V/D!,\]-D!&j'$!'Ml%D!&r2'Nf1Q<^!+JW1:B!+w-/!+Jw31Nf:Q3I!%7J&!s7$;!'Ds$Dof:!#]?$IQ7<Q<dO2!'vB/!u&$!+/\$Q!'cT$!+1L%;!#bS'!#D0TSDp!#D9]J!/0B,p,1SfP!#NS,QfR!#NQ,Cv!#NT+9fIfJfKp+04Sp!$C\5OBSDq!#E,,!#dWySDr!#dZ%BTQ!$bA'VQ!$a{/!xu,s!#b#,!#`T9BWO1Q!#a[/SDt!#dM3{O4SDu!#dP4|!#dP=|O3SDv!#dP+v!$C#3DweQ@}eQ>iQA1QAA!#z?/D@!#ft+j!+HC$Dx!#bw'y!sO'!#Hg&!sF$z!#g28@!#c/5{O2SD|!#c/D!#_7~!#_7~!#_7A!#^p~!#^p~!#^pX!#:<EDM!#^_'}!#_EI4?O3SD~Q!$#62!s$9!#_B5E!#N[$!#_B~!#_B$!#_$:!|x&QO2SE!26;%QBA!|[%E2!#_-~!#_-LE3Q!#]w5zQD{!$%ug!$BO$!/gWCD!0{]'SE!#SQ&E5!#]z-D@!#V9+8!%=1J!%:>O!#3d~!#3dN!%70D!%6iD!%6JD!#3d~!#3dYD}!~55SE6!~>;!~;`B!%3zW!~V/B;QB<QB=!~V3E1!~0~!~0F!s+$!%2&/Q!%0j0!#gG~!#gG~!#gG~!#gG\!#:jEDMQ6`!$Zz2!#:]C!{El!#g|aD!-6C-!#gy~!#gyLE7Q!#e>-D<!#e>1D<Q!#e1SD!$Op%E8!#d2,^!#e#$E9O2SE:!#I_$!sG2!v:+O2O2SE;QCdQE8QE:!sO3D!t+$<!#dg$E8!#dgKE9QE<!#dgc^QD!$QL%QD^!#dg'!#c|/E;!#c|n!#aH,!#`RxDh!#`DZh!}E$!#Zq4!#Vo~!#Vo:Dn!#Ve0n!yg1Q!#T;`Q!#S;~!#S;'E=!$8o5D!+y:+BV!#Fq%>!#S6-!#P[9s!$6$+P!v&-!$8l-SE?!#SH3~O4SE!$oI4A0!#SH<A0O3SE!$oI+E!$oI4EBeQA1!#SH$4QA@!#SH0xO2QAnO2SE!#Id'P!,Lu$ED!uS9x!#S04EEO2SEF!#S0~!#S0~!#S0~!#S0~!#S0~!#S0a!,{`'EGQBK!#RPP!2U@$!#RP~!#RPFE!#cw'QBA!%e\0!#>yS!#?9mSEI!#RJ5EDQEE!#RJf4?Q3yQ5A!#RJBED!$1C1EJ!#RG/x!#RGU!#wW$!%g}4<GQ!%gd'!#ws-!#3QM!#3/E!#R1~!#R1~!#R1~!#R1$EG!}n5SEK!#R,~!#R,M4IQ!%~|$4_!%Q@%E!3>1$IQ5if6!#ng$SEMQ1VQ6Nf;O2SE!'ki$X!//]%f=O2SEOQ1VQ:Kf?O2SEP!+@z21!$P?&<!#h6$!~ed!#Rsg!%]wa<!$>AMFSEQ!#3|/!#T/~!#T/~!#T/~!#T/~D~!#T/~!#T/~Q!%TI$BQ!,#p%!#T7~!#T7VR!#T7/!$Xx%PO2SES!#TB1ESQ!$:MVDZ!sv&T!#TM%U!#S[+ET!#TM%VO2SEW!#TM%!sG1!#TM1XQCdQEUQEW!sO3!#TM$Y!#TM%U!#TMLVQEY!#TMbETQE!0QK&ET!#TM9X!#TM~!#TMs!$58'4?O3SEZ!#T[YEZ!#T[~!#T[Q!$+6%!zN$[!#Tf/E[!#Tf~!#Tfz\!#Tf5E>O2QBY!|[&!#Q~8E>!#TS+T!#=j$!#TN0]!#TN2A2O4SE^!#TN43!#TN=3O3SE_!#TN+_!#TN4`eQA4!#TN$6QA?!$fB%!%ce'B_Q1VQ=G!$ejBP!$ee&Ea!$ee4Eb!#UM/!%dX'Ba!%Mn&Ec!#L^'Ec!%Gk/Ed!tO9!ve%cO!+dr%!#U`$eO2SEfQC9Q>iQ=GQEe!$Uzl!#w%D=G!#K]2g!#K]-EcQ2cQ!%ev$!%eL$!%dz$!%dP$BkQ!%cyD!,4t>!#;hA!s%%!#LK1!,n1'!/^`'=YQ?{!$E%$!$G#$E!/?b3!&50'!&60'<GQ!%_y6!t5/=Z!sw+!'x<&!t$+!s/,i!s/4h!$G#6SEjO!%^w~!%^w|>!%zgZ;0Q>8!&Ob\2!,G2:>O6!s|\3}!s|;?!s|G!%_h~!%_hYB~!#P{4!#F]<SEk!~X%!#;tX!s+$!,7E0B!#Q5Q!s%%!%^e->HQ!%^e$@!#9v$C2fB!s0%8~fDO2Q!%^11C5!#G&U!#GHr!,7g5!s+$!#Pw%SEl!#Pz'5lQ1XfN!,7l$N!%]o?O!#Q<,PfQ!%I}+YO1fQ!+y@$f>fHfIfJfLfdp+02Jp+02Np+04Rp!$A@5OKSE!+lN-!,81r!#8k^BmQBnQBoQ!%tR?!yg?!#7\1!%tO$Bq!-OU$!#8A%^Q?m!#86,!#7B&!$VzJ7!s64!$Vd$!-iwC8b!0Lk1!-it/!#8Md!#5998j!,Y6G!sd:9UQ;3!sd\:5Q4A!#6EE!#5YpC0O!#U+v!#T~O~Q1^f6f!+UB$f8!'t,$!-bE&!'fZ%<\!'fS2=k!'U1'!'U''!#UU&1Nf7!%l<'8!&&O3!#56{!&1581IQ1JfPO2fP!#4g,!%kL/!%k;'N!%k30!%k%-!'t\-!#48R!&dZ$!%jdHEn!$mV8cO2QDz!$m<L!1%9+E4!$ku'Eo!#XL/!#J7$!#7Q'K!&o?%!#JE&p!#Xb2pQ2t!2?u$Eq!#Xj+Y!$l9J!t<1PO1fH!t<-r!#Y$%s!#X6,rQEqO2SEtO2SEu!#OK%!sG1!#ey$O2SEvQCdQEsQEu!sJ4!#Wg,PO1SEwO2SExO2g03]g!sZ$sQ43p-0QEsO2Q1~!s1%QEsO3eO3!#YRJtQEx!#YRcrQEr!#YR&rO!%]H%!s=%O3eQEqQEw!$lqR!x{+!#Z?-v!#Z?<!#LuD!uZ7!s%1!#K]2!&/3&B!&ZJ1X!#;9%U!#Lw/y!sf3:m!#;p2:c!#;p-!sf2!0+b&!s/,y!s/4!sJ~!$m`J!#=a7!#=16;Q9|O4!-<cG!sY,!-<h,!t-;!/%V$;O2f;!t%-!s2/!/%L,;!#>S1!#?5$!#_u|!,@e'!1EH+9O1O2SE{Q!-1G%E|!#`8Z|Q4?!#`86!u<;!t#?!-?}$E!$le'!srB!&2V~!&2VN!#O{~!#O{YCs!#OwJ!s+$!#Ot_i2d5__x1!3kb$dQ!#5%C!#:i'!,G?$:!#:Z'}!#e40}!#:4'!#B=%:f;!,NF$!$j_$!,rY%><!$j8+!-5\,1Of9!$iG%!-5c%!$jX'4!$jX/Dof4!#Bs%Q!+if'!#C?%!sr'!&0S+!4L1$;I!#{0,VQ1I!/\C&Xf<!sY%3IO!$jgW!#CEc!#QU4d!,Jq-\O1fTO2fQ!#Q>?R!#Ca,SfT!%fN%A!#Q7%;f?fKfLfMfOp!&/n5!#Qf$!,b5j!#iNK~!#iN+C:!#eW=B^!#eW-!z8$F0eQC;Q!&/a&C?!se>C>O1Q!#gX/SF1!#ip28:O4SF!'634A5!#ip=5O3SF3!#ip'F3!#ip3F4eQA6!#ip$:QA>!#hq/5p!zp'p,1SQA7O!&/c2o!s;$SF5!uO85pO1SF6!%g+,F7!&/^~!&/^YoO2SF8O3SF9!$;9&F:!#;MF!si+!u{%;!&/^W!&/S4!t^$<O2SF!/'/%f1!wB/!}z/!%gY5F5QF7!#l_fF8Q3yQF;!#l_BF5f!%gY;!2'#$!$E&-!%gY_F:!#9gG!%gY,F=!#5I3!%gY~!%gYCF9!%gY$F>Q!%gYdF<!%gYZ5!#PQ25p!%gY$F?O!#PLN5p!#P'$F@!#O>%F?O2SFA!#3$$!s<+!t/%!%gY'FBQCdQF@QFA!sJ3CeO2SFC!$%u$F@!$%uKF?QFC!#OIb5p!zo$!&%$$p!%gY8FB!%gY~!%gYcF9!#HESF>!#H:4!%~5]oO2SFD!#BV/FD!%gc~!%gc`O!u$&!-Q^&!s9$!#;01!#:}9FE!#~8'A7!0[l%!%gc=A8!%gc5A9!#=U=9O3SFF!#=U+F!%gc4A:!#=R$=Q!+'b$!#=R+rO2QAJ!#=A+q!/di$F!#?j85rO1SFH!#=A-I!#=A~!#=AYqO2SFJO3SF!/1Z'FLQAL!#<YZ!sv$MO2SFNQAM!#<JDGQFI!#<JgJQ3yQ;_!#<JCG!#<J=r!#<JpL!#<JSN!#<J~!#<JUK!#<J%O!#<JfM!#<J[r!#<J2r!#<J%P!#<JP!#eO%FQ!#<J&PO2SFR!#4B%Q!#;~,r!#<J,SQCdQFQQFR!sJ3!#<J$T!#<J%Q!#<JLPQFT!#<Jcr!zo$!#<J$r!#<J9S!#<J~!#<JdK!#<JTO!#<JoqO2SFU!#<J0U!#<J~!#<Jc!u$$VO2QAP!zv&!#9v8FV!#<:'7|!,_T%!#<:>;!#<:6<!#<:=<O3SF!'av+F!'av5A=e!+$L%SFXO!+;m7g03^M!t//!+3N$!t2$O2SFYQ@jQ2FQFYQ@l!s/'n!s/'p!s/'r!s/'v!s/'y!s/'|!s/&A0!s/'3!s/'5!s/'9!s/'<Q2LQFY!&p/?FZO4SF[eQF[g03_\SF\p,2fxQ1ng03`nSF]Q7!u'$2DQ2NQ2LQ2!1a~$F!'~,$?Q>~O1Q99Q>~Q7k!$:7$!s<2m!s<8s!s<8v!s<781!s<8>!s<8A!s<8C!$&i$!s<&!v25SF_Q?1Q@NQFZp+04NQ2!+$[HC!s-&!+,Y1!+$[WK!+$[;SF`Q7D!'%-MO4SFaQ7FQ27!1k3%LQ2:g03bFSFbQ8GQ78O1SFcQ2F!w?$J!#zP%!s4+!%f?&!s9&>z!sB,4s!sP/4t!s40u!s40v!s40w!s4,b!s~'{!s8'uQ7mQ8G!%e],FdO2SFe!sG'm!sP,8AQ8GQ!/vC&1O2SFf!sD&8H!s/'C!tH,7P!tV/7Q!s40R!s40S!s40T!uw,|!s='r!t/'8!sO-X!s]0Y!s40Z!s40[!s40\!s40]!s40^!s40_!s40!ws$L!{4%3!s$aSFgQ2Fg03cUSFhg03daSFi!1`L+Ff!+-K$FhQ!s=&o!s=$e!s=/!1a['7ug03emQ4R!}X%FdO2!sO04Q1P!$%3'81!t&0!1fu&8H!sY3!$%[%!s^+GQ1!+5y$!sc57uQ7s!sH$PO1!tK5J!skN!u33!+-&$4t!sa/LQFh!wK9SFjQ2_Q7qO1SFkQ!+2-$!+Di'!+DX'!+DG'!+D6'!+C}'!+Cl'!+C['!+CJ'!+C9'!+C$'!+Bo'@LQ!+445LQ12Q?!7?6$Fl!+4A<!sB8c!s=84s!s=9t!s=9u!s=9v!s=9w!s=9x!s=86!tX97K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=%!+K0<!s$cSFm!tC$iQ7}!s/&83!s8'{!s8'5!s/':!s/&@u!s/'x!s/'!sS'@~!s/&A2!s\3A8!s/';Q2LQ@i!#@:6n!s3/oQ!#E>'@iO2SFpQ!+6u$!u#%85!vR%!s=/!1rD$!s=783!s=9!sk73!sk93!sT87{!sT&LQFp!uJ3SFqQFn!u>&!s%%>~Q1^O2SFrQ4|O2SFsQ>~O2SFtQ58Q!s4$!s/$rQ4|Q58!sV%!1sV$O4!#]@$8C!tU&!sYAbQ5q!sY+A!sYG89Q1JO4!#w|$8>!t4Hz!sY&!%5o'!#;@'!uGC!s^$4xO4Q7v!sYJ2H!uG'7s!uzKo!sY+m!sYJ4N!tg+k!xH&t!zl7uO9SFvQ>gQ43Q55g03g;SFwQ3k!,|Y$2SFx!t0$!s9+Q!sU$O4SFyO2Q1~QFxg03hJSFzQ1nQ!#K[$44QF^QF_g03iQQ27!#I6%!&lH$F`O2QFZO5SF{Q!,}j&8QFyO3dQ45g03jcSF|Q16f0O1Q16f1O1Q1!,uM$6f2O1f1f0!-&~'5<f3f2O2!s/%1O2O3SF}!#SW$!sI,!,c?$!s/$0O2!sc&6f3O1!sA$!218%SF~QF}!sB&4O1!t$$!sB&g03kA!3Un%3f0n20!#Q=&12!s-%0i2e2b!#Sg$ei2f2b!$//$f!s+$bSG0Q!uM4F~pB112e!s+$f!s+$bSG1f0Q1<Q29Q2BQ27O1SG2!&p\&7O!$?i&5<!sK%!uO$Q1<QG2O2O3d!$E4%?SG3f4f3!u&&L!27h+1Vg03keSG4!+OL%O!+OLPDQ!#Mw7!#MoWL!+OLJL!#Mn'L!#Mn'L!#Mn'LO!+OL&SG5g03m0SG6QFvO1SG7!yD%VQ2!&kW&!7W>$3n:SG8g03oHQ?1g040VO2SG9QG!,CC$2NO3SG:!w4$=Q2>!y[%SG;!-&\%!5,z%SG<!#Z],2!v|$41_SG=!#Vo%MQG5QFvO4!2;u4!50h%4!50h$SG>!2;x'0Q!,}s$G5g042iSG?!uD&@O2O1g0441SGAQG5!se$g045>SGB!sJ&CO!4/^$!#Y{$!#[:%4O!2iG,1VQ!xl+P!xlQE!xt9!xlXM!xlKM!xl+M!xl+M!xl+M!xl-DQ!x_0!x-+!w}+!62b%SGE!w}2Q!wx+NQGD!wx:!65K%4!65K$SGF!wx5DQ!wk%QGAQGD!sv&!wY9Q!2B4HR!tC&!7D>$SGG!2B7,79!2@\%SGH!-+M%!2@_PQ!2@_'!7DF?fG!%L}/!2@_9T!|1%IO!2@b5SGJ!un&!34Z1!zM1R!zMQG!s-&F!z]1!zMXO!zMKO!zM+O!zM+O!zM+O!zM-K!zM=GIO3SGL!zD<PQGK!zD/!xe-!z&+K!z&/K!s\&!z&3!v}0S!v}QH!w,9!v}XP!v}KP!v}+P!v}+P!v}+P!v}-MQG7!$^i%!v}0!zO+!5;9%SGN!w-<QQGM!~L:!5=z%4!5=z$SGO!2L@-!wH%M!wH/M!sv&!wH1!~DJ!3VC%4!3VC$SGPQ!~0Z!3V-'4!3V-?fK!~0GX!~0%Q!~09R!~08!z'+U!z'QJ!s-&I!z;1!z'XR!z'K!6:c'!s0%g!s0'!z'%R!z'-SQG7f3!z'6>f6f1O2QGQO3SGT!z$<T!v5&V!v5QK!v=9!v5XS!v5KS!v5+S!v5+S!v5+S!v5-U!#4S/P!|1+4!|1'U!|1/U!v#%!|13!vq57!vq$!zC%!5C%%SGV!vz<U!vz&W!vzQL!w&9!vzXT!vzKT!vz+T!vz+T!vz+T!vz-W!#4G9!5H5%4!5H5$SGX!w<+5!w<'W!w</!tn$U!w<1!#4EI!3\{%4!3\{$SGY!#4EZ!3\f'4!3\f?fO!#4EF!3\^;SGZ!#4B7!yt29!yt-[!yt'[!yt<X!yt&Z!ytQO!s-&!#tb%fM!yt^W!ytKW!yt+W!yt+W!yt+W!yt-\!}p0Y!yZ+8!yZ'\!yZ/\!v#%!yZ1!vC/Y!vC&[!vCQP!vK9!vCXX!vCK!6F3'!s0%g!s0'!vC%X!vC-]!}9:[!{~&Y!{~&^!v]+9!v]']!v]/]!sS%!v]-!}7J!3a5%4!3a5$SG_!}7[!3`x'4!3`x?fS!&DS,G`!}:=!3`s;SGa!#>V8!y@'[!y@&]!y@Q!s<&fQ!yP1!y@XZ!y@K!57v'!s0%g!s0'!y@%Z!y@-b!|]0_!x~+<Q!-X8-^!ujQS!ur9!ujX[!ujK!55i'!s0%g!s0'!uj%[!uj-c!{I/cp!ze$!{I0!{43!6K_%4!6K_$SGd!vE+=Q2B!$%2$Geg046GSGfQ!s%=!sk%CEg047OSGgQ4t!'gz$GhO3QC}Q!s9&NfR!%M3/3!{L%Q!&h[$RO2SGi!%HN%QGg!$}R+!sq$j!sq5P!sl0Gi!#:L-Q!sW7T!sW4P!t;3!w?+\!w?+\!w?+\!w?+\O1Q2`fTO6SGk!uA2gQ1OQGk!%'d'!uG,cQ1Ng048LSGlQ4R!t;PcQGkO6O2!v`2F6!uX,!%X3/SGmO3QFH!sE,S!$+:'!sa$SGn!y1&SGo!$>j'!|A&!xz2!|A+_!|AQT!|I9!|AX\!|AK!vkD!|A+pQFc!|A+p!{,%FjO3SGq!|D<`!|D&^!|D&r!vH+>QGeQ!|7D^QCEQ!|#1G`!wV%s!{v0SO2SG!|W'u!{87S!{i&SGv!{;,t!{l/SGw!s]8!{o$SGx!s]0!{r$SGy!{u8]!vs+]!vs+]!vs+]!{u%UO6SGzO2SG{!{x6z!{x1SG|!{{+Q!{v2!t<FcQGz!{v3SG}!{y2U!sE1~!{y2T!{y/SH0O3SH!6:;$!#<;&ef0O1QGo!3G7%G!']i$!y'3!5EC%4!5EC$SH2!y'+?!y'H_!y'0mO3SH3!%W@&!x-4!%Y_%2SH4!#6A1TO2SH5!xo0H6!sg8!xo%H7!sg+H5!xo'H8!xo8^!wY+^!wY+^!wY+^!xo%VO6SH9O2SH:!xo5H9!$xd&H!0V;%H<!#5o,!xr3!t?FcQH9!xr4H=!xr2V!sE1>!xr2U!xr1?O3SH@!xr+0!3L?$GtQ;PQGtO1SHAO6!#5}&!~[K!~8$Gt!x</vO3Q!}T/xO3QGyQ!|H$G|Q!{0+!zq&!zZ%B!#4E&!zL%H<!zL8!3zy%4!3zy$SHC!tt+@!zLH`!zL0~!x8+5ufUO2SHD!zT7U!#<~2HD!#<~@U!#<~2HD!#<~>!5Cq'!s0%g!s0'!x}%_!z>%WO6SHE!sz&!|L%!yt:!suFcQHE!#<`AW!yq1F!yq2V!#<`1HG!yn3H;Q;PQH;O1SHH!yn+!#3FJH!vY$H5!v}-!~r$!~S-!~A$H8Q!}G'H;O1Q!|1'!{r'!{[%I!ys'G0Q!#{?&79QGe!#{7%78!#{717!#{7,eO!#{7-!#Kf&4!sM$8Q28g049ZSHJ!s7%O2dO3QGeO!3Ua$=QGe!sV$!{03d!{0&b!{0&K!v6+Bf0Q!{/Db!{//!wd$!{/+WO2SHL!zV7W!{/4L!{/AW!{/+SHM!sZ-!#6M%N!{58a!z>+a!z>+a!z>+a!{5%YO6SHO!tY-!#6G%O!#6G%!{F>!t-FcQHO!{FBY!{F1P!{F2X!#690QO!#K3&i2g1b!{K$gSHR!#ur%!{E+!xO-!6g}%4!6g}$SHS!xO+A!z:$!xPCa!xP0>!xP/VO2SHT!ww7V!xP4T!xPAV!#4Y3T!#4Y>`!wB+`!wB+`!wB+`!xJ%XO6SHU!xJ5U!xJE!t-FcQHU!xJBX!xJ1V!xJ2W!#4j2W!#9r1O!#9r7!5SN%4!5SN$SH!#d=+C!x?Hc!x?0V!x?/XO2SHY!wf7X!x?4Y!x?AX!}i-Z!sZ-!}i&[!xE-!$3l%!wj-f0!wiE!5P5'!s0%g!s0'!wi%bO!,bo&!wh@Z!wh1\!wh2Y!}41]O3SH^!#9W2!%83'aO1fYO2SH_g04:=!#3,JfYO5SH`!#:9+!#7%,!x?3HMQ!#5D0H_!{F5_!#4jj_!v\9!#4S&HQO3SHa!zs1!wfP!vZ,bO1fZO2SHbO6SHc!{_8!4:#%4!4:#$SH!#SH+D!{_Hd!{_0P!{_/!w}$e!{-7Y!{_4e!{_AY!#4x3e!#4x5!uo+cO1f[O2SHf!x75f!x7;!1d}$!{<<!&%W,SHgO2SHh!{?2Z!#4%2i!{<2g04;RSHj!x#-HbO2SHkg04<j!xRLHbO5SHl!{C,!#4\=HZQ!~v0!t@$!v23b!{C<Hk!zk8!~2&!}s%m!u]'+04b!#gyRe!y[$!w{%<SHng04>?!3TC]!{:$!t#,Q1JQ5tf0!%#wH!$qN>CHQ5}Q!+Ex'!$~sD!#EI$CtQCtO!41#=OCSHo!vTS!}4'e!}4'g04?^SHp!uk'O2O<SHqg04AESHr!vobg!t=&f!t='SHsQ!t;%!,;,$SHtQHgQ66f0Q65OCSHu!uISg!zl$sQC}QH!uG%B`SHvQ!t$$!uE%wg04DCSHx!uEbh!#4m+g!#]m41Nf\!~J/y!~'%zQHv!uj&f!uj$QHyO2SH{!#5D%\O2SH|Q1N!%KB,!s:$}Q1JQ1J!zB/1!$ys7!3w4-!zH?B!48n08s!/r;O!s+$!3sy-!ze$1NQ:Sf2O2SH~Q!2X8$N!+5:$SI0O!/r61!s+$Cf0f!#d1/!#dJ%!-?S6!ug'!%`O0!3B`'!%a-+^O3!2IX%!%u81SI!$};O!%'zD4!'Ds$SI2Q3!1|C-{!1|8+I!1W{D!/~wC!26$I!%]j${!%,]$I4!%I>,!$~1P!%I'%1TO2SI5!%U>%0O!x5$6!3y#-Q1Nf2f3O2SI!-2K%I7Q4`O!%U=4!xd+!x^1p+04!#:M%!66,/!+%/&i!t3$!1VZ,!s9&6jO2SI8QI8O3eSI9OGSI:!#32R!}w$HzQ2BQH|!#>n%g04EXSI;QH{g04G>SI<Q1^g04HVSI=QH{O1QH}Q6o!$kc%O2O<SI>Q!#5sci!#AF/h!#3W7]!#3W,I?!#<o-uf]!#A%'SI@QI;!#3n+g!#3n$I?O2SIAQ!uG$QI=QIAO1!#3o0]O2!uP/SIB!tD&PO2SIC!#7?,ID!w3S!uV$I@!uF,IC!u7$HvQIB!s3%<SIEQ!#7=cj!#E22i!vj8!3wA-IF!vj1^O2SIG!#Dp6!37,%IHO2O3SII!u5$!w2-h!w2&FO2SIJ!w2-J!w23!t2$K!w5/QIHO2SILQ1NQI!$Kl,SIM!s9$!$@u,SIN!#8]rDM!#8]/!s/%8s!&JU$!#8hgH~!u7,!#8k&QI0!#DF0!#8o7`!#8oCSIO!v#4FQ!0Np%!%r=06S!%r='6T!#8u'!#9D'!0O9'eQ6T!#99'O!3TfC!%p'%2Q6[!%p#$!%o8&!#9\_I2!2vZ/!#9@B!#9bf!%FUE;!1'kH;]Q51Q!#9~1SIP!%k<NQ!y^2I5f2O3!#:A%2!%hV-!yW$Q6e!#:;-Q1Nf3!0y#$!|I,!-<s%IQQ<^O!%h_:!zC4!#|v%jO1!zM/!/,;$cp+04d!44L1I9OG!#5{RjQGfQIIQ2BQIM!#4-&I;QIL!#3Q,LO1QIN!#9y2R!#9ydkQ!#TG4j!#6;7_!vn/S!#6;0_O2SI!#bX7_!#6;%!#a--I!#b[4SIV!#6R%!#6X-!$/B$QISO2SIW!v,-W!#6X2!tO$X!#6X0UO2SIY!s\-Y!s\%I!#a>,!#;A0Z!u$&TO2SI[!#;A-\!xDS!vv$IV!#;A,[!#;A'Z!s3%<SI]!#;Adl!x/2!x2&k!x28`!x2/^!x21`O2SI_!x27`!x2&`!x2/_!#Ym@`!vd&a!#;{$b!xI,!xO/!,>[$QI^O2SIc!wq-c!xO3!tl$d!xO1!s:$e!s\-e!xO&d!xO9QIaO2SIf!u6'!uK$g!sX'!s4$h!#[P+jO1fbO2SIif_!#<am~!#<a84?!#<anP!#<\1P!#<W=b!#NHP!#MdO!#::~!#::,!vd%9[!&d_$Ij!#:HGIj!#:H5!#MHM!#M+3QI7!y\&k!#9d%k!#M-Db!#M-0ep+04f!#M-1!&`$$6i!1yr/!z]%3SIl!14C$Im!xt,6if`!&M?$!0&<'g04J;SIn!u3&6if_O1Q6iQIlO1Q1eQ1eQ!sD+1^!tz%Q6i!sP$QIl!+n}&!sC,!sI+O2!#TY>!1%['8^!&6X%!&J`;!#TK`!3t$$!+fw+Io!yp+Io!#RjP~Q1^f0!$er$!s2$1f!$JJ0!x-+!wY0lO1fdO3faf`!|O1O8!v]'eO2O8!w=$m!s3$g04JX!wJ$!4F++if_Q6jO2!sM$i!4G&$3eOGSIp!#9|RlQGfQIbQ2BQIg!#ih0IiO2!#?O%f!#6A,fO1QIhQ6of_!#?N+qg04Km!#:Gam!#:G4!#:J%l!#:J7a!#:J-r!#:J0aO2SIs!#9n6a!}9&t!#:J-s!#:J@a!#:J%u!sZ2!#m<<kO1fcO2SIv!#:}$w!#:z/!#;$-k!#;$%rO2SIx!w/-x!#;$2!uJ$y!#:N0tO2SIz!s\-z!#;$%y!#;$:uO2SI{!sX-{!sX,P!sS$f`!#@}&|Q!#l6'Iv!$9`&I}g04MBSI~f`Q!#l;+!#n8&kO1Q!ul$!#H,-J0!uA$!{q%!sM'f`O3!sJ/1f0!{l&Iv!#Zx&f`QIvO3SJ2eQJ!%+U&!+|]$!8gx%!sL$b!s:-3SJ3eQJ!1b1&!+|Z$m!sS-d!s:-3SJ4eQJ4!sS'Kp+04n!sS-f!s:-3SJ5eQJ5!+w/5!7QM%SJ6O!'gs$JQ2tQJ6!sp$!&F2a!#Qj+!0y\0!#67'!#QI1!sU:6T!#Qm5!#6\,!4_Wa6]!#6\/!%iZH!0[]:6]!#@{,!#P$]!%4n$!#A1+?|!6r$$!$G\&!s8&Q1x!&:[$!#7j6!#A>'o!~=+5:O1fr!&a^&!#<{/!&a-r!#R?%}!|N$Np,1Sg04NbQI~!zc%!u2$`!u2%e!%u1^!4[2,>M!%t#F!4Z#0!0eB1!/a0$bf`O!/a,0!#AD&f`O2Q1Xf`g04P:!uD&O2e!#@Y,N!#@_,!#3`'!#@r1!#6e$3!#;}$3SJ7Q1lO2SJ8!#\C-!s8$9!y&+!t'&!t$/lO1fa!#4;0!-s&$!3>C,J;!tj0J7!t14<QJ;!#3N%J<O2QJ9g04QS!sQ0O6!sf&!#64$J8!#5}-!sn$g04RiQ!u8/!#>7,QJ1Q4S!#>8$J!/<V%3eOHSJ=!#>8RmQGfQIwQ2BQI}!#}3'J0O2O3g04TASJ>QI|QI~Q!#id&UcSJ?!s:%O2!x%$WASJ@QJ1O1O4O3O<SJAg04XX!#>Han!#>H7!#>K%m!#>K7b!x'/B!#>K0bO2SJC!#=o6b!#>K$JD!sW-JC!#>K@b!#>K$JE!sZ2!#>K<!#C}$2SJ!#gx/gQ1OQJF!$%U<j!z\,Q!sa$!$%d1SJGQJ>!#??;l!#??$JBO2SJH!#>/+JH!#??2!v>$I!#>e/JDO2SJ!#hz,J!#hz%JI!#??9JEO2SJK!sX-K!sX,!#??%a!#??%JL!ym+QJ?Q!s5$O2faQJ@QJ:!yc%SJMQ1Nf!#TX,SJNQ5p!$&NfF9Q5}Q!&@h'!$&NJFDQFD!$&NAJO!}?S!{S$JG!$2/+JNO2SJP!}=$Z3SJQQJM!s;$O<SJRg04[V!|nbo!|n;!|q&n!|q8c!wQ/!#`n1cO2SJ!#`n7!'1&$SJ!#`n-J!$DKAc!|q&V!sZ2!|q=mO1feO2SJW!|q5W!|qEmO1Q!sa$!$6d>!$8V,SJX!}8%YQJQ!};?m!};&SO2SJZ!|'-Z!};3!v`$[!|a1UO2SJ\!s\-\!|a&[!};;VO2SJ]!sX-]!sX,!};&b!};'^!};1^!};%bQJ@Q!#;f1m!#VI$!w{/O4O3QJXO2SJ_!}^%!2fY+J`Q5r!}^hK!}^$K!}^SUQFU!}^Ca!}^S!|C$JY!$<E+J`!#;r%]2SJbQJ_!s8%<SJcg04^VSJd!${HE5!7wh%5!$dS$SJe!${HY52!${H&5!7wS?fh!x6/SJfO!${H85!7wN;SJg!${H2fOQJd!u[>2!u[&!%H\%Jh!$>T'P!%Hs+!ulX1!$~6'o!ul'!:'l6P!5u|0fPQ2@O2SJi!v3&g!~;/jO1SJk!v63>fR!%/~+54!v<=l!v<'!#6e=!#6h%o!#6h-J!$Ey/dO2SJm!#5u6!#hZ%Jn!#5u-m!#6Q@d!#6Q%o!sZ2!#6Q<nO1ffO2SJp!#6Q4p!#6QDnO1Q!sa$!#6Q>f!w</q!sE%!$F4,e!#3[-r!#6p$sQ>i!yv5!6dP%4!6dP$SJt!yv+OQ79QJs!yw]0!sd$<!uJ&O<SJu!y{;OO4SJv!y~0O!y~&wQ2BQJqO1SJxO3SJy!yr3Q!yr-!6dk5SJzO2SJ{O2SJ|O2SJ}f;Q>iQJuQJ|g04_0!uKUJb!#:\AnQ1JO2SJ~!#?z$K0!#9O+K0!#:_2dO2SK1!#:,0nO2SK2!s\-2!s\%K1!#:_:oO2SK3!sX-3!sX,!#:_%c!#:_%K4!#:_/!s5$O2fc!#:_5n!#P6&!#5O,K5!#:b$qO2QJrO2SK6!xU,f0!-1F&!#oa'!#9U%D!vUE!uF$2SK7!#;g$K8!uE-8!vU3eO2SK9!u{0!#?R$PO2O2SK:!sc-:!v&&9!v\:!s_%!$t7$K;!s_-;!s_,!vc&d!vc'<!vc1<!vc%d!vc6o!#i4$!vc1=!vc%j!tL%f!}g-K>O2!vJ%g04`DSK?!vO6K7!t4$S!t-&!#31-SK@!u8+!sE+Nf0!sT,O2SKA!#}7/KB!su2PO2SKCO!zA/B!v&&A!vc9SKD!sj2TO2SKE!sj0D!sj,!vn%!sh$!#W?,!s_$K!tv'3O1SKF!wk&!sl%!vq+QKF!w29QKF!#BQ32!sN$K!vL4SKGO2Q2m!#c`%!sB2H!#3S$0126!$ZS$fc!{4E!wD-QK@!zt2!wJ1!#PI0KCO2SK!#PI,K!#PI%K!#PI,SK!$:D0KEO2SK!$-O,KL!s[,!x3$M!zt0N!zt1N!zt'!zN&!v,$!z?,Q!z:5!ys6!u>/SKOO2SKPQ!yS2PO1Q!u11SKQQ!y42QO1Q!t~$Q6of!89G$!xg7!sC%!xk:!s`&!xo5!uQ%!xA-g04akSKRQ1D!si$D!uj<HvQJ~!{C,n!|~3S!v10n!xb9n!x,%T!vJ/UO2SKV!t$2!w|$WO2SKX!s~&KU!x@$!#Oc,SKY!sn/Z!{G&!sk,!}2$[O2SK!#Lu&KZ!sk'!t/$]!#8`'SK^O2SK_!w-0nO1fcQK5O4SK`O2SKa!|P,!uv0SKbO2!vU,!t=/!t2$!t5'1SKcO4SKdO2SKe!t:3!sL&!#9x8!si'!xB2SKfO2SKgQ!tP%r!}},!to2hQ!xS0QQKaQ!s]$!s%$!sA$2qQ1DQK?QK_QKeQK`QKf!sA0!uQ%K\QK^QK!-B;$DQK\O!5ES%!~w+2q!xz'!u|%O!{\0SKiQKMf0O4SKj!sI'i!{Z%!zu$4!#3v'!s}:!sg%dO4QKj!sR+43!sG-ZQK]fc!{Y$!vV%f`O6!s1-O:!t&;!#:L,!~n$!s=40!#:{90!#RA4!th0K`!t[0O:!#fl%KbO2!s3,h!s3$!#6[-!#4+5!|y,QKSO1Q!|^/O2Q!|F%k!sK-kO1Q!|;/O2Q!{~%l!sK-lO1Q!{x-O2SKm!ut+QKm!{s+O2!z+'!#5y7!}h+I=QKV!tH4SKn!tK$!sK-n!tH%K!ww%Kf!t/'KhO2SKoO3e!#9e2Km!#7i0m!#CD&!#Bv%!tn,!se&!#<L,n!#<L'nO1O3fbO6Q1U!s6&p+04S!#jR%DQ!#C[-O3eO?Q>iQJvQJ{g04bI!#I:3!#Pa$OQ2!}8$lfGQ45O9!s[$yQJzg04cfQ1=Q!#IG$!%Bc&51!%BcPf!s-&e!s-&d!%Bc]n!%BcJ!7-N'!s0%!#4E+!#8=&!%Bc%g04dDQFgQ2@!#OJ%JxfKQ2@O!,{=$=QJxO2O6QJy!%,A%JkQ1!5u>$=f0QJf!|F&g!sU'k!#|=%!sP$JkO3eQJif0O6i2h1!'K2$h!#L~$fIf1g04eNf1Q2MQ2MQ45f0O5O2i2i2Hr!s~$i!s+$2!&V|$SKp!s/%i2j4HDI!&gA$ji2k4HDI!#[=$!'_3$j!s2Si2l3Hms!s3$l!s+4?!s8/i2m4__r!&[a$!,xI$li2n4Hinv!s4$n!,xl$n211100001012!s/$0!%I]$?i2o3Hf!uW%o!sSEp2H!:XA$p!sRC!s+$4!sL'0!sL-125000i2q1!/oz$qi2r4Hso!uu%ri2s3Hf!/r^$si2t3Hv!s3%ti2u5Hpin!v9%ui2v4Hsc!w2%vi2w4Hsc!wN%wi2x3Hb!&1\$xf0O1Q2YQ7=O1!3g',!55Y'!13V'!13h'!13z'!144&!14F'!14X+!14j'!14|'!156'!15H'!15Z'!15l'!15~'!168'EQ44Q8FQ!5/|&Kq!&6@'3SKrO3SKsO3SKtO3SKuO3SKvO3SKwO3SKxO3SKyO3SKzO3SK{O3SK|O3SK}O3SK~O3SL0O3SL1Q!4m_1L0Q!4Qw1K~!4QwB9uQ9vQ!4Q:5!'fOA!$<#1:]!,9c,L!$+g&!s/~!s/J!$,r+!s$?!#gs'!4PECg04f_!#h47:1O!'EQC!0W@~!0W@C:5Q!0VXF!sd:=cQ!4Mp/!4K9-!'E;w!1~JK:;g04gC!$Ch%:=Q:AQ!4IU,8!0>@'Vf?!,-|%!4If'8|Q<7O2Q8~!,/S/=oQ1Xf;!4Hlh!#_]&!'CVX!/7`+:L!0U^=Wp!1;3&!#My+!'CU'!4Hi/fQp!4Hk@!'CL-!1H#&:NeQ!4GJ2K}!/T@+!4FOG:QQ:UQ!4ClT!4<z,!4@RT!-_G'!-bC,!3?N':^!s/'!0W#1ZQ:e!sU+BxQBy!#371!$:Z$SL3!th<!sA,h!u4=h!uX?!4?AK!4+y`Q;MQ!3~-7!/VG&;ReQ!3|X2K|Q!3l'1K{Q!3F61Kz!xj&<;Q!3E>-!3DpF!1jj-!34M_Q<lQ!3-e9!1c;&<veQ!3,:2KyQ!3$v1Kx!uD,!3#t'=2Q=3!2=Iy!v:<!|%/!2up4!2t_4!+/n4!'aI'!+/w-!{g/9A!'b:$9yO3SL4O!{]/SL5!t94!tK'L5!#<a:!x=+!2eWlQ=tQ!2^m&!s+$!$@~r=x!1uN+!yC'=~eQ!2[D2KwQ!2Cs1KvQ!23z1KuQ!1tq1Kt!yg,!1tUL!x;+!x%+;pQ!wh%!wd&6!sP&!1tv4L6Q!1t]+!wW+!1o>`Q!1l{<>VeQ!1lM2KsQ!1_F1KrQ!1Y=-!#GO+f0Q2YQ>`O1!1X|2KqO4eQ!1XoDQ!1Xj9L1O3O4SL7eQL7Q!1Xe$!1XU'KqQ>fO3SL8!1VX5L8O4SL9eQL9Q!1Km$!00G$!/y5&Q@kQAIQ!/i+-!/cw4AYQ!/c1$A[Q!/bfR!/bP'!#;0+o!y#'B!1nX-!$Mm7!/\&lQA`Q!/X/1AbO4QAcQAdO6QAfeQAgeQ!/Mp9AjQ!/M8$AmQ!/LrU!/LN/!%5Q'L:O3SL;!ud+!+c9OB5!#FDq!+5CZELQEMQENQEOQ!+^b:<jO!+^Z~!+^ZKQ!+]F0SL<QBS!,LC,BZeQB[eQ!/,v9B^QB`!+2l~!+2l%!w2<!yj/!-{R7!-z[3!-rvlQC6Q!-mRZ!s+$!+%RNL=QC:!'cw+C?eQC@eQ!-jx3!-JD-!-4a7!-39$DAQ!-2;L!-/:+!-1N<!-/g+!sJ5G!sJO!t:7!-0;CL>!xN+!-%]`QDRQ!,}\:!,|8;L<QDVQDXQ!,Uj3DteQDueQ!,Sf6DyQ!,RUF!uQ-!,Kl`Q!,I6=!,Gge!#7]ZE6!#7]~!#7]q!+oA%!#{m+!#7j~!#7jYQ!,;:$!,0y'E?eQE@eQ!,-`6ECQ!,,gF!zB/!,#^_Q!+}-=!+{beL:!zB7EK!yv~!yvM!$c3$5if5!3{6&VQ4!,eh%!+vf&9O2!'z1$VQ9qf>O2QBP!#]q0!%9++Q>@!'{T$P!zG`!zAh!+vaaW!-5zL!{P1R!{P$!+cc&E]eQE^eQ!+ab<!+`o$EdQEfQL!z:$!+_c$!+^?~!+^?^!+\`-!+\:1!+U&~QElQ!+PN~QEnQEoQ!'~<'!'}a-F1eQF2eQ!'{}&!'P6:Q!'N/$Q!'N&+Q!'M}-44Q!'M}+L?Q!'K`3!'J&$!'IU5Q!'IP%:O1SL@QFgQFjQFkQFmQFoQ!'0r$FuO9SLAQL8Q43Q!''?3!s@$O4SLB!#{1$FxQ!'':1!t`%!'&t/LB!'&t$Q!'#2<QG4QG5QG6QLAO1SLC!&|]7QG8QG9QLCO2!&|I&LDQ!&|%3Q!&{|0LA!&Mf+!&{b6QG?!tD&E!$Nh$!&{X'QGB!s@&FO!&{SHGDQ!u20LDQ!&xqB!tm/!&xW7!te-!&xW%!t]:!&Ua>!&x=0;!$VH%SLGO3Q!&vQBGK!uK5!&sxA!uK/!&sx7!uK-!&sx%!uK4!tL'MQLC!&qU,LDQ!&q>B!tL/!&p|7!tL-!&p|%!tL2!vi@PQ!vU%!&nv;GSQLC!&lS,LDQ!&l??GU!u%0!&it7!u%-!&it%!u%3!t:,!&iW>GW!t:0!&fr7!t:-!&fr%!t:0!v;@Y!v;&!&do;LDQ!&dR?G\!to0!&b/7!to-!&b/%!to1!&b/0G]!sx0!&_J7!sx-!&_J%!sx-!ug@_!ug&!&]DCGb!tU0!&Zy4Gc!tU/!&XV%!tU0!s`%!&X<2:O1SLHQ!&Rs+LI!&RsDGpQL!&Yk%!&P@1!&DI/LHQ!&Ju7LI!&Ju5!&>;/LHQ!&Ec7!&E[:LHQ!&DS>!&D9/LHQ!&?w7!&?o:LHQ!&>b8;QL!7^n&7:O!&>b1;!&>b'LHO!&>b<:Q28Q!&>]%:!&>]$LH!&>]'LHQ!&9=$;!&9=,!&8{0;Q!&4P>!%~X0;Q!&074H_Q!&/M;;Q!&,_2!&+s-!&+Y0;Q!&$}3QHkQ!&$4;;Q!%~v1HnQHoQHqQHuQHwQI:QI>QIDQ!%h$hIIQILQIMQ!%eV,!%bX1!%M&8IP!%Jlc!$J|'LJO2Q1XQLJ!%JqD`!%Jq0!%]?%!%Jq0I9OGQIRQI\QI]QIpQIqQJ=QJAQJOQJRQJaQJcQ!$p0=Je!#4-$!$n&I!$mh0;!$mh+!$kT,!$gb-!$gH0;!$gH,J}f;Q!$?;&!uD$!$>wS!s24!$>|A!s+$!$>t%!s+$n!$=kGo!sLH!$>_c!tl$!,4b$!3Uy$!$>5$!7z6$u!s+$!#x`$wi2y4Hn!$>+%yf0O1n10212g12201021112q1112!$?-$g!s+$2i2z3A2!3Y#$zi2{3A1!s3%{i2|3A!3Wl%|i2}3Ec!$B@$}i2~2R!s2%~i302E!s2$30i311!s1%1i322!3WZ$32i332!3Wv$33i343!3X;%3!'>bJ<!#K4%:!y;$!yP+!7,\&9!7,\`;!$tq'9!7,\E9O!7,\G>!$tN:!#=e4ei352_HpB0135i363Cfc!s3$6!y'7!yQ'212?i375C59!s5%37!s;'8!s;$!|K$3!#4@$?!sG,38i395C588!sA$39!s+%i3:4C16!sp%:i3;4C18!s4%;i3<4C17!xw$3<i3=3C96!s3$=i3>4Wlb!zQ$3>i3?3Ww!s3%?i3@3P2!u\$3@i3A3P21!s3$A!$H,C3B3P2!s3$3B!sSEC2P9!sR$C!vN?!sR%D2P!t`%D!sREE2P8!sR$E!wNEF3MZm!un$Fi3G1T!s1$Gi3H3MH!s>%H!s9'I3MP!s9%I!s9'J3MW!s9%J!s9'K3_H!uL%Ki3L3HGR!s3$Li3M3_H!tf%M!u:EN3_H7!sS$N!sSEO3_H6!sS$O!sSEP3_H5!sS$P!sSC!sF+0!ss;Q3_H4!ss$Q!sSER3_H3!sS$R!sSES3_H!x`%S!sSET3_H!zb%T!uwEU3_H!zb%U!sSC!sL$5!y\EV3Hfl!xp$Vi3W4RODP!s4$Wi3X4RO!#g/$3X!s:%!s2%i3Y3HIN!t0$Yi3Z4HOUT!s4$Z!ufE[5Hstrm!sU$[!uhE\3HPB!sS$\!sSE]3HHD!sS$]!sSE^3HPV!sS$^!sSE_2HW!sR$_!sRE`2HS!sR$`!sREa3Hsp!sS$a!sS=i3b2RF!wB$bi3c2Ch!s2$ci3d2Cp!s2$di3e2!+4Q$3ei3f3Hol!s}$fi3g3Hao!s3$g!weEh4Eout!sT$h!sTEi3Ein!sS$i!ubEj2Lh!sR$j!sREk2L!v5%k!sREl2Lw!sR$l!{TEm4HGO!#6$$mi3n3HR!s3%ni3o2HC!sm$!vJ%Ri3p2MF!s2$p!|{HS!sLH!~DFq3HR!tY%q!sSC!wiC!sl$U!sLH5!x]Er2Zs!sR$r!sxHc!v/Hd!sLHe!xJC!v{%i3s2MP!s2$s!w/Et2M!}`%t!tRH!#6rCi3u3Hpb!sS$u!syH5!syEv3Har!sS$v!sSEw3Hs!#CO$w!sS'1!{s<x4El!6L3$3xi3y3Eh!s3%y!xxEz3Ew!sS%z!sS=i3{3HS!#;}${i3|3HRZ!s3$|!t/E}2H!#8E$}!u>+0!u>;~3H!#F<%~i403Hw!wH$40i413Hse!s3$1i424Hsn!t\$42i434Hsn!t=$43i443Hsl!s3$4i453Hl1!s3$5i463Hs!sM%6i473HRG!s3$7i483HDI!s3$8i491X!s1$!#T6$ai4:2m!sj%:i4;4reg!vM$4;o").
Qed.

(* ------------------------------------------------------------------ *)
(* +0x108: FLUSH_BLOCK(s, 0) argument set-up (buf, stored_len), jal _tr_flush_block (ret +0x13c) *)
(* ------------------------------------------------------------------ *)

Lemma fba_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> getr regs 10 = zw (ds_strstart X) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 63 <= ds_block_start X < 2 ^ 63 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x104)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_flush_block) : word) m s6p_rom)
    /\ HREGSs R /\ getr R 10 = zw S /\ getr R 11 = zw (fb_bufp X) /\ getr R 12 = zw (fb_len X) /\ getr R 13 = zw 0
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_huff + 0x138)) : word) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Q10 Hstr Hbs. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (ds6p_window _ _ _ _ Hsc) as C96.
  destruct (DeflSlow6_6p.bs_facts (ds_block_start X) Hbs) as (Hsx & Hw32 & Hbsu).
  pose proof (DeflSlow6_6p.len_fact (ds_strstart X) (ds_block_start X)) as Hlen.
  assert (RD152 : exists bs, rdn DPImg.psegs m (zw (S + 152)) 8 = Some bs /\ bytes_le_to_Z bs = ds_block_start X mod 2 ^ 64)
    by exact (cell_read_at DPImg.psegs m (S + 152) 8 _ _ C152 eq_refl).
  pose proof (DeflSlow6_6p.wrap32_range' (ds_block_start X)) as Hw32r.
  unfold DeflSlow6_6p.fb_bufp, DeflSlow6_6p.fb_len.
  destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
  - run 20%nat [true] [RVal (EVar 36)] [(10, EVar 35%nat)] [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64)]
      [ds_strstart X; ds_block_start X mod 2 ^ 64] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat split; reg1 HR Hfr.
  - run 20%nat [false] [RVal (EVar 36); RVal (EVar 37)] [(10, EVar 35%nat)] [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63)]
      [ds_strstart X; ds_block_start X mod 2 ^ 64; W] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat split; reg1 HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* the loop's flush site: +0x13c block_start := strstart, strm (s7) / state (s2), jal _tr_flush_bits (ret +0x154) *)
(* ------------------------------------------------------------------ *)

Lemma fbb_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= ds_strstart X <= 2 * ws ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x138)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) M s6p_rom)
    /\ DI m1 M (set_block_start X (ds_strstart X))
    /\ HREGSs R /\ FPR 23%bv 18%bv R /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate_huff + 0x150)) : word) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 18; 23]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hstr. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (zsl_state DPImg.psegs _ _ _ _ _ Zs) as Z56.
  apartF 1%nat 6%nat A16.
  run 20%nat NoDirs [RVal (EVar 35); RVal (EVar 36); RVal (EVar 32)] NoPins [(35%nat, 2 ^ 63); (36%nat, 65537)] [strm; ds_strstart X] X.
  clear_aparts. rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KBlockStart].
  lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end.
  split; [exact Hms|]. split; [the_DI|].
  split; [hregs_via HRG Hfr|]. unfold DeflSlow6_6p.FPR. repeat split; reg1 HR Hfr.
Qed.

(* +0x150: back from _tr_flush_bits: len := MIN(pending, avail_out) in s3, len == 0 -> +0x4c, else memcpy(next_out,
   pending_out, len) (ret +0x174). zlib 1.4 (                  , plain listing                     , deflate_stored+0x348 ..):
   `ld s3,40(s2)` (pending), `lwu a0,32(s7)` (avail_out), `bltu s3,a0` (pending < avail_out keeps s3), else s3 :=
   avail_out; the length lives in s3 and a2 only (1.3.1 also kept it in s8), as Defl6x_2np.nfc_blk *)
Lemma fbc_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> FPR 23%bv 18%bv regs ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x150)) : word) m s6p_rom)
      (mkst R (DeflSlow6_6p.fpa_pc X ((waddr! (AddrP.f_deflate_huff + 0x4c)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ HREGSs R /\ FPR 23%bv 18%bv R
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 19 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_huff + 0x174)) : word) /\ getr R 2 = zw SP)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG (F23 & F18) Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_pending _ _ _ _ Hsc) as C40. pose proof (ds6p_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out DPImg.psegs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out DPImg.psegs _ _ _ _ _ Zs) as Z24.
  destruct (DeflSlow6_6p.fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold DeflSlow6_6p.fpa_pc.
  Local Ltac fbc_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [unfold DeflSlow6_6p.FPR; split; reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + run 30%nat [true; true] [RVal (EVar 36); RVal (EVar 37)]
        [(23, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [strm; ds_pending X; cs_avail_out (ds_strm X)] X.
      fbc_fin R Hms HRG HR Hfr.
    + run 30%nat [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(23, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [strm; ds_pending X; cs_avail_out (ds_strm X); zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X] X.
      fbc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + run 30%nat [false; true] [RVal (EVar 36); RVal (EVar 37)]
        [(23, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [strm; ds_pending X; cs_avail_out (ds_strm X)] X.
      fbc_fin R Hms HRG HR Hfr.
    + run 30%nat [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(23, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [strm; ds_pending X; cs_avail_out (ds_strm X); zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X] X.
      fbc_fin R Hms HRG HR Hfr.
Qed.

(* +0x174: back from memcpy: next_out / avail_out / total_out, pending_out / pending, pending == 0 -> pending_out :=
   pending_buf; to +0x4c (1.4: the reads are next_out, avail_out, total_out, pending_out, pending, pending_buf) *)
Lemma fbd_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> HREGSs regs -> FPR 23%bv 18%bv regs -> getr regs 19 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x174)) : word) M0 s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x4c)) : word) (fp_tower M0 X len) s6p_rom)
    /\ HREGSs R /\ FPR 23%bv 18%bv R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 M0 X len HDI HRG (F23 & F18) Q19 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_pending _ _ _ _ Hsc) as C40. pose proof (ds6p_pending_out _ _ _ _ Hsc) as C32. pose proof (ds6p_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (zsl_avail_out DPImg.psegs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out DPImg.psegs _ _ _ _ _ Zs) as Z24.
  pose proof (zsl_total_out DPImg.psegs _ _ _ _ _ Zs) as Z40.
  apartF 1%nat 6%nat A16.
  unfold DeflSlow6_6p.fp_tower.
  Local Ltac fbd_fin R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [unfold DeflSlow6_6p.FPR; split; reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - run 30%nat [false] [RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 38); RVal (EVar 41); RVal (EVar 42)]
      [(23, EVar 35%nat); (18, EVar 32%nat); (19, EVar 36%nat)]
      [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [strm; len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB] X.
    fbd_fin R Hms HRG HR Hfr.
  - run 30%nat [true] [RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 38); RVal (EVar 41); RVal (EVar 42)]
      [(23, EVar 35%nat); (18, EVar 32%nat); (19, EVar 36%nat)]
      [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [strm; len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB] X.
    fbd_fin R Hms HRG HR Hfr.
Qed.

(* +0x50: the loop's FLUSH_BLOCK(s, 0) tail: avail_out == 0 -> return need_more (+0x388, a0 = 0), else the loop head *)
Lemma fbe_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x4c)) : word) m s6p_rom)
           (mkst R (DeflSlow6_6p.avail_pc X ((waddr! (AddrP.f_deflate_huff + 0x384)) : word) ((waddr! (AddrP.f_deflate_huff + 0x58)) : word)) m s6p_rom)
    /\ HREGSs R /\ (cs_avail_out (ds_strm X) = 0 -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hav. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia. pose proof (zsl_avail_out DPImg.psegs _ _ _ _ _ Zs) as Z32.
  unfold DeflSlow6_6p.avail_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in Z32.
    run 8%nat [true] [RVal (EVar 35); RVal (ELit 0)] NoPins [(35%nat, 2 ^ 63)] [strm] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; reg1 HR Hfr | fr_weak Hfr].
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run 8%nat [false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [strm; cs_avail_out (ds_strm X)] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
Qed.

End Walk.
End FXG.
