(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_5p DeflSlow6_6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6_7p () := KReplay.lz_vm "#%OvC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P!t,$Slow6_1p2DI!sxr5HREGS!vM25Logic3and00C56Stdlib6ZArith6BinInt1Z2lt!y+>Z01C!w$xBds_match_available!tq<3pow!tr@2!uT>e!u6y;ds_strstart!u/=mul!tMy9ds_w_siz!uU~sym_nex!uU>add!tMy>ds_lit_bufsizeI!xk?0!tQl6ZIface7arr_get!x$~indow!t-y?ds_dyn_ltree_fcC9!t4Z2E17BitsLib2BR!#4^`2DP5DPImg5psegs!#6MrFd!sxsRZ!wdy7ds_prev!t+}head!t+}strm!#9\72eq!}@n!tF0<ds_hash_!~i1!tK0x00I8!tKZ6CatSim6msteps00C!so[8PropExec4mkstK!#@mC!#B&,!uC-4True!#<e]!{8+6Segs6p7s6p_romC<!|1n7p3FXG4Walk9break1_st!#C4;4bool00!#49^9SymEx2Tac6reg_inK!t;<list!#EY-!sF81K!t{A2!xtfgetr!#6}f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!~]l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#K%7notK!#NiB2!vDf5cell!xyi8p!#Be%!u/<3na!#3N>!sE$1!#ESwlen!uZh6p!#?S$!srjhea!z_aZ!#43&z!#43q6p_strm!tkh9zsl_input!#E'iBlkApi6p8zsl_outA!#F'q6RZmisc!s|r3CST!uwr5rod6p!tvsGDo!#QX<sub!#4`75proj!#BBe:TreesRod6pAtrees_rod_clear!u`l!v]';got6p!t'%!uK=2!#4@r3arr!#IOx8cs!|w&!x-;6of_natC!#9R;length!tmy:cs_out_!#Nm{<cs!#^<$_out!x@86eq_in!#R<r<region_facts!#62g6zp!#Exc!sr'5zp_i!#;F`!}K'@!#B3$!}J$apart!~Op3R!~Ag!sw-9trod_ok6pI!#P#<0I4!|;&9micromega:ZM!s1';!|P%!tY$!#j^=!#Ls$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#RM=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#X172eq!#T/C1!t:A=!t:0C!zh<4find!v^E!w%F7!#\i8or!#X#`!#4['5tr_lo!sqlhi!sqh8tr_sde!#E5s6wf_lbs!#4/?3!sD@!|nF5!u'p2p4hide!szr6hidden!v}r9dsh_flush!t#r8!#<A%i!}%6;ZifyClasses;rew_iff_rev!#@i2Peano2lt!siB5mkrelI!#T-?!#zv34Znat5Nat2Z6inj_lt!#6bH5!#E:;3fs!#B{,5Lists7ListDef3nth!#:8<prod!#~zk!#I|&3ZRF!syr<DSLOW_FRAME6K!uEA1!vF=sndC!#ij?;bv_unsign!#^#`:!#g2$Expr2zw!#4GuwszC;!s|_2DP2Zd4DS6p;ds6!#\Y&!#^@e4cell!tkl=!tk$!$$V'!s}kD!s}$!$'e2!t+k<!u'%ym_buf!v%s!$%&%!#3;H1!#Ns78!#Ns$_!#S<y!#}w0dl!t4~yn_d!$#,&!t4~!t4'!uB{=ds_bl_!u@~!t21!u>{;!t2%coun!$,sy!$##%p!t+y8ds_dep!#ZNm;LmatchModel2wb!s~x6wb_get!#EDD4!tMx8wb_rang!$:}<6modul!#d3<9mod_smal!zUm!#aQ%5wrap8!#:t^9Bits!u^$:!sr$_mod'!#=ho2p;sx32_u64_nz!#?]i6szwra!#iAr8apart_ij!tt`FillWinMem5!#^2i!#D[/:zr_!#av$sK!#G<96Forall02I!#@~^!w4%8sidecond!#Sl`!st+c_deno!#c0_!$,a+3mkE!#G6<app!t5i6NoVal!$;<r3dfF!u}jF0'K!xYo5K!}]i4e!#^Z$!tjo1K!$S6?5Instr;branch_!sX&!uDo;!stp<!stp!u`q3!stp>!xtp3!stf6!#6E$!vTr9!#Pse<cell_read_at!$:gd3rdn!#UFjed!$3/C1!$]h:?!s<26BvBase=bytes_le_to_ZK!#hE?!#pm/2!#P4C5Psatz06!sOK5!sOK7!sOK2!uFN!#m;F6!svN3!#Ei;7add_0_!$@l`TreeMem8wb!zi$1!v1K4!#IA=3Pol!$c&>1Z!uL5!#bQ,9is_nonneg!uq<>pow_po!sND:pow!sJ'!t~59SatDivModCZ_mod!sP&!s,&!x6F!#o485False!#BI`!w^+p!w^%4!#DUB1!#C_e9scs!#C`n=!tj%_of_rev!#ts73and!u2a!t=,7pins_okI!#8Xn0!#6rjvv!u\i8vb_go!#FH^!#S/?p!#S/&!umi3vf!xLj8f!un'!yCirg!su$I!#?il!#Mrf7flat_ok!sqf6sok_ok!#=^J>Riscv!sE+8store!tXb!w5,>symex_!s{'I!#t{8e!#t9Ee!#uGA7!#v2%!sMB9and_morph!#hM8!#vt$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#wrDapp!#]Y<to!$=>$!u$Aeq!v=$!}Ki!|T&!}Kj;!y<&ou!$<]q2p5dsC6p!#K7e9sym!$z0%1!#3Cfsentry00K!srm!tfg!u]-!#5-f3run!y:j!uZ$!ti%!$tA=N00!#|6@5bv_eq!#7Yfregs!#7Yj_reg!#;$jchang!#~c`!st-sr_pi!$a8`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#Ghd!vF+_log!#V8[7CatExec6wbytes!#T~RZ_to_le_!sc&!|Y?4BvWf!#e/q5dfF_0!#u:xpb!t{w2!s{r>DI_st!%+/+!#yDw<se!t1f!#q@9!u7%pb!u1y?set!$j3/!#w>q7arr_s!%,Xz>ds!u303!|o%7tactics<f_equal_hel!#uxr5mm8_8!x[yfcK!vMx7tree_id!$lZm!$u6+4toff!s~v5t!%8&_!w/96addm16!x,ssx!s~b!$0C@set!$2Y~!y7'!t+n!~d&6wrap!w5tE!|<%!$=32!v8xCse!t84!$Ug9x!%-pf!u_07DI_eqs!#6Cy@set!%;n0!#Tz7!#6J%!#=7r9HREGS_via!#H1h:!%/z$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)




End FXG.
Ltac unhide H := unfold hidden in H.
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
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DSH ROM mem S p zp ds flush ra sp.
Local Abbreviation DI := (DeflSlow6_1p.DI ROM mem S p zp ds sp).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflSlow6_1p.Fd S p zp ds sp) mem S p PBL).
Local Abbreviation RZ := (DeflSlow6_1p.RZ ROM mem S p zp ds sp).

Let HL : ZRH6p DSLOW_FRAME6 mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflSlow6_1p.HREGS S sp).
Local Abbreviation DI_eqst := (DeflSlow6_1p.DI_eqst ROM mem S p zp ds sp).
Local Abbreviation LOC := (DeflSlow6_2p.LOC4 sp).

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via S sp _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

(* [comment removed for export] *)
Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
  end.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs DeflSlow6_2p.dsC6p fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
(* [comment removed for export] *)
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

(* [comment removed for export] *)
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
  pose proof (region_facts _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPImg.psegs _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPImg.psegs _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6 in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P21 := fresh "P21" in let P22 := fresh "P22" in
  let P27 := fresh "P27" in let P20 := fresh "P20" in let P23 := fresh "P23" in let P24 := fresh "P24" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P21 & P22 & P27 & P20 & P23 & P24 & P26).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 | rewrite sxm16 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflSlow6_1p.DI _ ?mem ?S ?p ?zp ?ds ?sp ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

(* [comment removed for export] *)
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


(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _);
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.


Local Abbreviation PLR := (DeflSlow6_2p.PLR).
Local Abbreviation ins_str := (DeflSlow6_2p.ins_str).
Local Abbreviation ILS := (DeflSlow6_5p.ILS).

Local Abbreviation slit1 := (DeflSlow6_3p.slit1).
Local Abbreviation fb_bufp := (DeflSlow6_6p.fb_bufp p).
Local Abbreviation fb_len := (DeflSlow6_6p.fb_len).
Local Abbreviation FPR := (DeflSlow6_6p.FPR S p).
Local Abbreviation fpa_pc := (DeflSlow6_6p.fpa_pc).
Local Abbreviation fp_tower := (DeflSlow6_6p.fp_tower S p zp).
Local Abbreviation avail_pc := (DeflSlow6_6p.avail_pc).

(* [comment removed for export] *)
Definition TREGS (R : bvmap 5 word) : Prop := getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 21 = zw (S + 5888).
Definition HPINS_T : list (Z * expr) := [(8, EVar 32%nat); (2, EVar 33%nat); (21, EAdd (EVar 32%nat) (ELit 5888))].
Local Ltac runTT fuel dirs rds pinsx vbx pvx X := run_gen HPINS_T fuel dirs rds pinsx vbx pvx X.
Lemma TREGS_via : forall R R' L,
  TREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  reg_in 8%bv L = false -> reg_in 2%bv L = false -> reg_in 21%bv L = false -> TREGS R'.
Proof using . intros R R' L (A8 & A2 & A21) Hfr E8 E2 E21. unfold TREGS. rewrite (Hfr _ E8), (Hfr _ E2), (Hfr _ E21). repeat split; assumption. Qed.
Local Ltac tregs_via HRG Hfr := apply (TREGS_via _ _ _ HRG Hfr); reflexivity.
(* [comment removed for export] *)
Local Ltac open_tregs HRG := let P8 := fresh "P8" in let P2 := fresh "P2" in let P21 := fresh "P21" in pose proof HRG as (P8 & P2 & P21).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma fb2a_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> LOC m ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 63 <= ds_block_start X < 2 ^ 63 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x3f4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_flush_block) : word) m s6p_rom)
    /\ HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw (fb_bufp X) /\ getr R 12 = zw (fb_len X) /\ getr R 13 = zw 0
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_slow + 0x52c)) : word) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG (L16 & L8) Hstr Hbs. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  destruct (DeflSlow6_6p.bs_facts (ds_block_start X) Hbs) as (Hsx & Hw32 & Hbsu).
  pose proof (DeflSlow6_6p.len_fact (ds_strstart X) (ds_block_start X)) as Hlen.
  assert (RD152 : exists bs, rdn DPImg.psegs m (zw (S + 152)) 8 = Some bs /\ bytes_le_to_Z bs = ds_block_start X mod 2 ^ 64)
    by exact (cell_read_at DPImg.psegs m (S + 152) 8 _ _ C152 eq_refl).
  pose proof (wrap32_range' (ds_block_start X)) as Hw32r.
  unfold DeflSlow6_6p.fb_bufp, DeflSlow6_6p.fb_len.
  destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
  - run 20%nat [true] [RVal (EVar 36); RVal (EVar 35)] NoPins [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64)]
      [ds_strstart X; ds_block_start X mod 2 ^ 64] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat split; reg1 HR Hfr.
  - run 20%nat [false] [RVal (EVar 36); RVal (EVar 37); RVal (ELit 4294967295); RVal (EVar 35)] NoPins [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63)]
      [ds_strstart X; ds_block_start X mod 2 ^ 64; W] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat split; reg1 HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma fb2b_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_strstart X <= 2 * ws ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x52c)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) M s6p_rom)
    /\ DI m1 M (set_block_start X (ds_strstart X))
    /\ HREGS R /\ FPR 25%bv 18%bv R /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate_slow + 0x544)) : word) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 18; 25]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hstr. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (zsl_state DPImg.psegs _ _ _ _ _ Zs) as Z56.
  apartF 1%nat 6%nat A16.
  run 20%nat NoDirs [RVal (EVar 35); RVal (EVar 36); RVal (EVar 32)] NoPins [(35%nat, 2 ^ 63); (36%nat, 65537)] [strm; ds_strstart X] X.
  clear_aparts. rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KBlockStart].
  lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end.
  split; [exact Hms|].
  split; [lazymatch goal with H : DeflSlow6_1p.DI _ _ _ _ _ _ _ _ _ _ |- _ => exact H end|].
  split; [hregs_via HRG Hfr|]. unfold DeflSlow6_6p.FPR. repeat split; reg1 HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma fb2c_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> FPR 25%bv 18%bv regs ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x544)) : word) m s6p_rom) (mkst R (fpa_pc X ((waddr! (AddrP.f_deflate_slow + 0x84)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ HREGS R /\ FPR 25%bv 18%bv R
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 19 = zw (fp_len X) /\ getr R 19 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrP.f_deflate_slow + 0x568)) : word) /\ getr R 2 = zw SP)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG (F25 & F18) Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_pending _ _ _ _ Hsc) as C40. pose proof (ds6p_pending_out _ _ _ _ Hsc) as C32.
  pose proof (cell_low4 _ _ _ _ C40 ltac:(lia) ltac:(lia)) as C40l.
  pose proof (zsl_avail_out DPImg.psegs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out DPImg.psegs _ _ _ _ _ Zs) as Z24.
  destruct (DeflSlow6_6p.fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold DeflSlow6_6p.fpa_pc.
  Local Ltac fb2c_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [unfold DeflSlow6_6p.FPR; split; reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - replace (fp_len X) with (ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + run 30%nat [true; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(25, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [strm; ds_pending X; cs_avail_out (ds_strm X); zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X] X.
      fb2c_fin R Hms HRG HR Hfr.
    + run 30%nat [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(25, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [strm; ds_pending X; cs_avail_out (ds_strm X); zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X] X.
      fb2c_fin R Hms HRG HR Hfr.
  - replace (fp_len X) with (cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + run 30%nat [false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(25, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [strm; ds_pending X; cs_avail_out (ds_strm X); zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X] X.
      fb2c_fin R Hms HRG HR Hfr.
    + run 30%nat [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(25, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [strm; ds_pending X; cs_avail_out (ds_strm X); zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X] X.
      fb2c_fin R Hms HRG HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma fb2d_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> HREGS regs -> FPR 25%bv 18%bv regs -> getr regs 19 = zw len -> getr regs 19 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x568)) : word) M0 s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_slow + 0x84)) : word) (fp_tower M0 X len) s6p_rom)
    /\ HREGS R /\ FPR 25%bv 18%bv R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 M0 X len HDI HRG (F25 & F18) Q19 Q9 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_pending _ _ _ _ Hsc) as C40. pose proof (ds6p_pending_out _ _ _ _ Hsc) as C32. pose proof (ds6p_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (zsl_avail_out DPImg.psegs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out DPImg.psegs _ _ _ _ _ Zs) as Z24.
  pose proof (zsl_total_out DPImg.psegs _ _ _ _ _ Zs) as Z40.
  apartF 1%nat 6%nat A16.
  unfold DeflSlow6_6p.fp_tower.
  Local Ltac fb2d_fin R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [unfold DeflSlow6_6p.FPR; split; reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - run 30%nat [false] [RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 38); RVal (EVar 41); RVal (EVar 42)]
      [(25, EVar 35%nat); (18, EVar 32%nat); (19, EVar 36%nat)]
      [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [strm; len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB] X.
    fb2d_fin R Hms HRG HR Hfr.
  - run 30%nat [true] [RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 38); RVal (EVar 41); RVal (EVar 42)]
      [(25, EVar 35%nat); (18, EVar 32%nat); (19, EVar 36%nat)]
      [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [strm; len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB] X.
    fb2d_fin R Hms HRG HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma break1a_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> ds_match_available X = 0 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x5bc)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_slow + 0x640)) : word) m s6p_rom)
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hma. open_di HDI. open_hregs HRG.
  pose proof (ds6p_match_available _ _ _ _ Hsc) as C168. rewrite Hma in C168.
  run 4%nat [true] [RVal (ELit 0)] NoPins NoBounds (@nil Z) X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Definition break1_st (X : deflate_state) : deflate_state := set_match_available (slit1 X) 0.

Lemma break1b_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 < ds_match_available X < 2 ^ 32 ->
  1 <= ds_strstart X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x5bc)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_slow + 0x640)) : word) M s6p_rom)
    /\ DI m1 M (break1_st X)
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_7p ()) [] "#8v5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&!sX$@O1S1AO1S1BpB1000S1CQ1Cg003nS1Dg005TS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spf2f1f0O:g006fS1F!sM%2spf4O3g008;S1Gg008VS1Hg0092S1Ig009PS1Jf2O1O2Q1HQ!s2%g00;9S1Kg00;VS1L!ue/MQ1LQ!u\%NO2S1OO2O2Q!t&$<4S1P!sE$3!sj$<PS1Qf3!t&%PQ!s2%g00>2S1RQ1Mg00>OS!tv$dsO1O2S1T!st%PQ!tk$?oS1Uf4!sg&g00AQS1VQ1Uf5O1!t7$1!tf+WO2Q1RQ1Wg00AnS1X!s|+O2g00CSS1YQ1G!t&%f0O2S1ZQ1Hf0Q!tC'G!tF+D1S1[Q1Yg00EIS1\f8O1f1O3S1]!vE&]Q!v4&2Q!x[%^O1S1_O1S1`O2O2!x<%i201jpB1120Q!tL&!tB'!u2%2!s+$!s%+8O1!s$/S1a!th0Q!tc'FiS1bf9!tc'c!tc&c!tc-!s%5!tk$d!t-1eO1S1fO1S1g!u+/11i!u+$1f7Q!z<I:f9f8O:!xv%HOS1hg00IVS1i!tb11!s+1!s%2!sM/!xE&jO1S1kO1S1l!u11m!s5/!s9%n!t:7!s/%mO1S1o!sW3p!tk:!sO4qg00Jc!us:O5S1r!v=1!zH$!z@'!t3$7O1S1sO2S1tf:f9O;!vI%L5S1u!w#G;f:Q1\f9!|O$MGS1v!s2&NeS1w!s2&PCS1xf9O1O=!t,%QaS1y!z9$Sf9O1Q!|z,3!yl$y!yf%R;S1z!sG%z!sG-!s`%X!s?%!|^+3O2!|b&S^S1{Q1>!s%${Q1C!s%$Gg00T8S1|Q1ig00UAS1}p,2fxf?g00VHS1~Q1<!w@-!y&5!s529O1S20!wR&2!wa0!wi+22g00VkS23O3S24f=g00WGS25O5Q!tN'1Q!tI3!t@7!t/;6Q!t&%7f0Q25O5S28!vd&!|0H>f0g00XXS29f<O1!|:$Q!#7N-1O3S2:Q16Q15O1S2;Q1yg00Z:S2<g00ZZS2=!sj$[gS2>Q2;!uD$5!uD'4O1S2?O1!tt$Q!sG31!sG&@!sG;kO1S2A!sc<jO1S2B!sc;!ve+!}k%2CO1S2D!sT&g00\GS2EQ2;!yT$!s$&S2F!y[$\gS2GO3S2H!z/$=g00]GS2If3f1O2S2JQ2IfAf1O2O3!#4N&21rpB112!zG$O2i231MpB0123O2i241R!s3$4O2f0Q1hQ1iQ1nQ1pQ1qQ!}`5tf<f;!}F$Q!}AI>f=Q1\f<O1Q1v!s,%w!s,%x!xH$=!|i+Q1S!s?%!},6Q1z!sB%!}$7<!}$7!tpM?f>Q1\f=!tp%!s,$w!s,%xf=!tp4=!tp>=!tp;=!tp5Q!~k7Q!~f$!}9+CQ24fA!|N$Q!|NQBf0Q29f@!|I'2:Q2;Q!yL'Q!y>%E!y>/!y9/!y4'!y//!viHAf@Q1\f?!vi%!s,$w!s,%xf?!vi4@!vi>@!vi;@!vi7!s{-A!s{>A!s{;A!s{3!wdGGQ24fE!wdWF!wd%D!wd@I!wdO!ut'C!ut>D!ut;D!ut5!s]-E!s];E!s]1!vQGKQ24fI!vQWJ!vQ%H!vQ@M!vQUzfG!uV;H!uV1g00^N!#5tCJfIf=O<!#=o$_YS2K!sY/fJ!sR'fIO8!sK%`jS2LQ1i!sB%fIO4!s>%b:S2MfIO1!s5%cWS2N!sM'p!sM,dfS2O!tY+fJ!vs$g00f3S2P!sz%g00g=S2Q!w6%2PfJg00hKS2Rp,1pO1Q1tO3!#9C$i^S2S!uy$B!sw&0O1g00j7S2TQ1AO1S2UO3O1S2VQ!sP'fLf1O1Q!s?%!#9l&51x!wH$5!wH%!s$'!tP$!v21K!v2+J!v2$Q!v,%!s=$fJ!u^$Q2MfJ!v$$Q!u{%K!sV&!sC%!uv-K!u[+!sf$Q!ul-KQ!ug3Q!u;/M!u;4!u65!{JGPQ24fN!{JWO!{J%M!{J@R!{JN!w/2M!w/+L!w//N!w/$M!w/+M!w//N!sV$M!w/5N!vv+N!w/3N!w/AP!w/H!tl'O!tl$N!tl+N!tl/O!tl$N!tl5O!t[+O!tl3O!tlAQ!tlD!xsGTQ24fR!xsWS!xs%Q!xs@V!xsO!ve$Q!ve$P!ve+Q!ve/!v-$fQ!ve5R!vT+R!ve3R!veAT!veF!tW$R!tW/!z\%R!tW5S!tF+S!tW3S!tWAU!tWB!x<GXQ24fV!x<WW!x<%U!x<@Z!x<OMfT!vP/V!vP$U!vP5V!v?+V!vP3V!vPAX!vPD!tK'W!tK$V!tK5W!t:+W!tK3W!tKAY!tK@!wsG\Q24fZ!wsW[!ws%Y!ws@^!wsO!vD$Y!vD$X!vD5Z!v3+Z!vD3Z!vDA\!vDB!t61[!s}+[!t63[!t6A]!t6>!wRG`Q24f^!wRW_!wR%]!wR@b!wRO!v/-]!uv+^!v/3^!v/A`!v/@!sh$_!sy3_!syAa!sy<!w$GdQ24fb!w$Wc!w$%a!w$@f!w$OPfa!ur3b!urAd!ur>!sf$c!sfAe!sf:!vXGhQ24ff!vXWg!vX%e!vX@j!vXQe!u_Ah!u_:fV!#THIhfgQ1\ffO1Q1v!s,%w!s,%xff!#d1+jYS2WQ1ifhg00kbS2X!tc'!#nf'm0S2Yg00mOS2Z!s8%nS2[Q1YQ1\fg!#n=$!s50O7!vD$!s~+oFS2\!s~'MQ2Y!s%$Z!#^L$]Q!sr&v!sr1v!sr810RS2^!sr-!se+w!se1w!se-g011^S2_!sj'2oS2`!sj%!vU&1SQ1x!sX$6!sV%4;S2a!sV$!sH$!sD'!#NB$15JS2b!sA23!sA%6bS2c!wgGifh!sa':g0188S2d!sE$!ve&!ux&!u@&!sQ'!#KdSmQ24fk!{\Wl!{\%j!{\@o!{\O!x3$jQ!yz3!x|'!x8'\fi!yk1i!xw3kQ!yf0!yY-j!yY1j!s`6!yT:!s`0w!s`0_!s`&!yJ7j!yJ&Q!yE%k!y&+j!yE&Q2b!s<2!#6&$!y;Hlfk!s\':Q!y6-j!y6%!s,$!tz$!sL'!#Mk4!um$l!vO<k!vO1k!vO3l!vO<!s`0w!s`0_!s`&!vO7k!vO1l!v9+k!vO-!s<1!vONmfl!s\'!vO0k!vO%!s,$!tz$!sL'!#ONQqQ24fo!|]Wp!|]%n!|]@s!|]Tn!xH<m!xH1m!xH3o!xH<n!xH1n!xH3o!xH9n!xH1o!x2+n!xH-!s<1!xHNpfo!s\'!xH0n!xH%!s,$!tz$!sL'5!{o7p!uk<o!uk1o!uk3p!uk9o!uk1p!uU+o!uk-!s<1!ukNqf!s\+!uk0o!uk%!s,$!tz$!sL'!#REOuQ24fs!{3Wt!{3%r!{3@w!{3Tr!wd<q!wd1q!wd3s!wd9r!wd1s!wN+r!wd-!s<1!wdNtfs!s\'!wd0r!wd%!s,$w!s,%!sL%!#SY0!u/$t!u/9s!u/1t!tq+s!u/-!s<1!u/Nuft!s\'!u/0s!u/%!s,$w!s,%!sL%!#T=MyQ24fw!ykWx!yk%v!yk@{!ykO!w$$v!w$9u!w$1w!vj+v!w$-!s<1!w$Nxfw!s\'!w$0v!w$%!s,$w!s,%!sL%!#Ty-!t_$x!tI+w!t_-!s<1!t_Nyfx!s\'!t_0w!t_%!s,$w!s,%!sL%!#UJK}Q24f{!x_W|!x_%z!x_?p+01@!xbO!v[$z!vE+y!v[-{!s<+z!v[Q|f{!s\'!v[0z!v[%!s,$w!s,%!sL%!#Uv+bf|!tD+{!tDQ}f|!s\'!tD0{!tD%!s,$w!s,%!sL%!#VAHp+01BQ24!vx$!w}Vp+01A!x$%~!x$CD!x$Obf~!vI+}!vIP!ta$!uF%1x!td&!vO-~!vO%!s,$w!s,%!sL%!#Vv&!t2KB!t7$Q1!vb$@!t52!s:&Q1v!s0+w!s0+!sX+5!whJF!wh&D!whZE!wh$p+01C!wkCH!wkO!vIKD!tI$!uo&B!tQ&g019KS2e!sG$O1Q1G!st&!s6+Q2Og01:`S2f!t':!sy&CO1O6!u_$!sc%!yC%P!s3$g01<3S2g!sV&!$C<11Q2?O1S2hO1S2i!#W'$j!s,%kO2S2lQ2kO!#Z/2!wY$!#e[@!xx1D!xx+D!xx+D!xx+D!xxNJ!xx&H!xxZI!xx+G!xxCL!xxK!sH%f0Q!x:%F!x:2G!x:'Q!x5CF!x5'H!s^%!x5-GQ!wQ=I!#j-B!tZ,H!tZLG!tZ'!{|%!tZ/H!tZ>J!#gI>!y'1H!y'+H!y'+H!y'+H!y'NN!y'&L!y'ZM!y'+K!y'CP!y'S!wB,J!wBLJ!wB'L!tb%!wB-K!wB>M!#keB!tHEK!tH'!u$$L!tH/L!tH>N!#i@<!xb1L!xb+L!xb+L!xb+L!xbNR!xb&P!xbZQ!xb+O!xbCT!~gU!w0EM!w0'O!v_$!w0/O!w0>Q!#mJA!v1&!sf<R!#mJ:!wn1P!wn+P!wn+P!wn+P!wnNV!wn&T!wnZU!wn+S!wnCX!wnU!vN$R!vN>U!vNIS!vN+S!vN+S!vN+SO1O5g01<Pg01<kS2m!t%$O1g01>JS2n!s5&f>O3Q!sC/?e!s5&VO1Q!sM%VO1f?O3!s4-!|r3V!tZ+V!tZ+V!tZ+V!x&%!$@1&!#h4&p+01W!#VU$T!wh&!sF/v!sF-!$AW6!#WA&!sM-z!sM2g01@@S2og01ATS2!{n'WO!w#$!s5$!sW&1S2q!t'/1Vg01C3S2rg01CSS2sQ1Yg01D3S2t!sm/O2O1S2ug01ETS2v!sA/S2wO2Q1VQ2rQ!sf$Q!sa%!tA'O2S2xO1S2yQ!s_%!s?/z!t\&PQ1IQ!so%PQ2yQ2u!yv%!#<W&!{wH]!{w&[!{wZ\!{w+Z!{wC_!#FJM!x}5Y!x}BZ!x}IZ!x}9Q2oQ!xs+Z!xs%!xd2!wr3!sO'!xU%{Q!xP+!#v;%|O2Q!wr2|!wr,{!wr1!uH7[!uHI[!uHF[!uHK[!uH,}!uH,!s<$S2~!uH5~!uH,}!z:Ta!z:&_!z:Z`!z:+^!z:Cc!z:[!wP$]!wPI^!wPF^!wPK^!wP+30!wP,!s<$S31!wP4!s9$!wP%30!yp>!tw$_!twF_!twK_!tw,2!tw,!s<$S33!tw53!tw,!yGSe!yG&c!yGZd!yG+b!yGCg!yG[!w#$a!w#Fb!w#Kb!w#,4!w#,!s<$S35!w#55!w#,4!xv2!tN/c!tNKc!tN,6!tN,!s<$S37!tN57!tN,6!xMPi!xM&g!xMZh!xM+f!xMCk!xMQ!vV/e!vVKf!vV,8!vV,!s<$S39!vV59!vV,8!}t3!t/8g!t/,:!t/,!s<$S3;!t/5;!t/,:!w]Nm!w]&k!w]Zl!w]+j!w]Co!}+T!v78i!v7'!v4,!s9&!#:^2!sE'j!sE&!#:j%!sx4!sF&!s&$2!sf6k!sfBk!sf,!w<I21!w<&o!w<Y20!w<+n!w<B23!w<O!un1m!unBn!un,g01G7S3<!#6&,\!uW$!sg%Y!#y^$!uq&!$3M9f0!$3@'!uZ$!t&$7i261z!tr$6ftQ1TfEO6!st,0!$4C<1T!su/1!$#>&!tr0v!t7+!tr02!$'b1!th,!sW$!ul%7!tc&q!#>z+fB!tj/1!$+P2!sN+!st00!tg7w!t6+!tg03!#}>1!tg,!sW$2!tg0n!#:B+f?!tg/2!#~+2!sN+!st0!u]&g01GS!zVC5flushp,2ra!zc%,2HH!zW%!|^%2k!s>$O2S3=Q1P!#WE%KQ!%0G%!%%b&2CO1S3>!#5<$?O1S3@O2S3AO2S3BO2S3C!sy,1Ip,1SO2S3D!s5$!$SE$!#hD4!${L/@O1S3EO1S3F!t3%G!{'$!s$&S3HO2S3IQ!t@%JO2S3K!t@'H!|'$!z,&O2S3L!tE%!zA-TO2S3M!sd&NO2S3O!t~/!y#+!|c%1V!y8-!sa$P!sa$O2S3Q!s^1^!s^3!x/+R!va$!#?s'!sc$R!sm+S!sm1R!u3,T!sp'!$FL,2S3U!u3&VO2S3W!sd1`!tS3`!}1-!w7'2D!vm+2S3X!tX+Y!sr/g01HoS3Z!yY$!sx-!s8+Q2zO2!sb+[!s_/J;S3\!s_-H!s_$!s8'!|O&2qO2!sg-]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3d!#8I$3CQ3d!#7lI9!#7l$27!#7lY8!#7l&26!#7lB;!#7lM!u9&GQ3KQ3c!uBJ=!uB&;!uBZ<!uB+:!uBC?!uBO!u9%GQ3OQ3b!uBJA!uB&?!uBZ@!uB+>!uBCC!uBO!u9%GQ3QQ3a!uBJE!uB&C!uBZD!uB+B!uBCG!uBO!u9%GQ3SQ3`!uBJI!uB&G!uBZH!uB+F!uBCK!uBO!u9%GQ3WQ3_!uBJM!uB&K!uBZL!uB+J!uBCO!uBO!u9%GQ3YQ3^!uBJQ!uB&O!uBZP!uB+N!uBCS!uBO!u9%GQ3[Q3]!uBJU!uB&S!uBZT!uB+R!uBCW!uBO[Q3]g01KFS3eg01L\S3f!#Bm%Tp,1SQ3Hg01MmS3gfnp+01bQ23g01ODS3hp-0Q1YQ2Eg01O`S3iO1g01PLS3jQ!s3'lS3kQ1Yf1O2S3lg01QJS3mQ1Y!sE$QhS3ng01RLS3o!s;'S7S3pg01SVS3qQ3qg01T6S3rg01TVS3sQ!sQ&Q3pQ!sG$Q!sB$U:S3t!sB;^S3u!#jQ$VIS3vQ1YQ1IO2S3wg01VlS3xg01WSS3!#OG$3O2S3zO4g01X6S3{O7S3|g01XVS3}!t27f3O6S3~O7S40Q2TQ3qO1Q3|O8g01Y:!sX,rO2S41g01Y\f0f2g01ZNS42Q2<g01ZhS43O2S44Q1y!s9%[Hf0f2O2Q43O3dg01\4!u2%f1O3O4S45i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!xs$:i2;4__p!s4%;S46!xA&1GQ1Z!wz$47!#@p$!s3%8!yl-:!s+$;S49f0Q3!%,S$KO3i2<7__arith!t@$<i2=;liafast_de!td%=Q23Q!yW-!yE$Q!yM&Q3lQ!y9&Q3n!w47Q!xs9Q3~Q!xq9Q!xl'\SS4:Q1YQ3zQ!xu%3HO2S4;O3S4<Q!xu$]6S4=!sA$!y>%MO2S4>Q10Q3?O1O3S4?O4Q!y'$4@O7S4A!x`,!tL>Q!t-$Q!t%%4>Q1<O3S4B!sq&O8Q41Q45!x5%!x%%!wx%!wp%!wh%!we+f1!#Eq$f0!u7$!#GD$4CO2S4!#K<%f1!uQ&E!#L>,;O1S4FO2S4GO2!x:5f0Q3D!x7'!x+%!wu%O:!$6l$]YS4HQ1PQ3Ig01^3S4IQ3fO1O2Q!s>$g01_>S4J!s;$!#Lu$!sT$H!||%4KO2!sQ'!si%`IS4L!si0Q1VQ!s9&!#I7,!%P]%S4!wS$N!t%&!sv%O2Q3eQ!#4f'U!#JZ-Q3gfop!#l^$3Q3hQ46Q!zo%!#K%+f<!uc1g01aW!#6}%3HW!vM$!#MF$!%X}'!%7>,2S4PQ1H!%PO-!w5+9O1S4QO2S4RO2S4SO2S4T!{a0!{d5g01bmS4U!z?$kQ1Yf2O2S4Vf1g01cKS4W!yv$O4S4X!|5[!#4q84O6!{#B!|H&g01ciS4!u4$!#6/%!%\`%2S4Z!|E'sO2S4[O3O3S4\!{`$!|E,]O7!|BJ!s`%!|4Ki2>4__x!#;%$>!|B1!|E$2!|E+1Rf1!ts$O2S4^!#NQ%!|I+1Rf2!u9&_O2S4`Q!|@8>!|F,T!xp-!yp+=O4!yp/i2?1H!s1$?!#=Z$!{p&UQ!|V2Q!|Q&!#Ry,!ti$t!|V&a!|V/UQ!|Q34N!s_/!sT%O2g01dLS4b!tG-I!%Ow,!#WD1!s887O1S4cO1S4!%]1/!s$1S4e!~',!%V64!%\--!s+'4dO1S4fO1S4g!s{;h!~S0!u8-n!#3A-1nQ!#3&$i!#3&1S4jf!#aH$e`S4kQ4jO1Q!v'0UQ!u/-4h!va5!sO,!tB-4i!w27S4lf!s6$kQ4l!~3$g6!#]C^!#\E$!sH%O2S4mQ1P!s6'!w'$4O1S4nO2S4oO2p+02H!$x#Hp+02Zp+02!#cf&XO!$/b%!s0%w!s0+x!s0&!%M[$!#`D'Z!$q6D!t,$!{&%!s83!$gg,!ss&!$hL8!si4v!si>!$a&8!si4w!si3_!si,!$[$5!sT'!$['+!sR$!sI$!sE-!$Us%!sB83!sB$!$LaI2[!tZ%!se,!$P+12Y!wq+Y!wq+Y!wq+YO!$x,Tp+02_!#Kq%]!#KqY^!#Kq'\!#KqBa!#KqM!xO+\!z/I[!z/4[!yD6]!z/?\!z/4\!si9!z/=\!z/4\!z/6]!z/<\!z/4]!yk/\!z/1!sB4!z/Q^!tZ%!se,!z/3\!z/+\!z/+\!z/+\O!$x~:!t'$!w0?]!w04]!w06^!w0?]!w04]!w06^!w0<]!w04^!vl/]!w01!sB4!w0Q_!tZ%!se,!w03]!w0+]!w0+]!w0+]O!$y_Rp+02c!~7&a!~7Zb!~7+`!~7Ce!~7W`!y8?_!y84_!y86a!y8?`!y84`!y86a!y8<`!y84a!xt/`!y81!sB4!y8Q!sj%!se-!y83`!y8+`!y8+`!y8+`O!$zO8!t%$!vC?a!vC4a!vC6b!vC<a!vC4b!v#/a!vC1!sB4!vCQc!tZ%!se,!vC3a!vC+a!vC+a!vC+aO!${#Pp+02g!|S&e!|SZf!|S+d!|SCi!|SWd!xK?c!xK4c!xK6e!xK<d!xK4e!x//d!xK1!sB4!xKQf!tZ%!se,!xK3d!xK+d!xK+d!xK+dO!${f6!t#$!uV<e!uV4f!u:/e!uV1!sB4!uVQg!tZ%!se,!uV3e!uV+e!uV+e!uV+eO!$|5Np+02k!zy&i!zyZj!zy+h!zyCm!zyO!w^'h!w^<g!w^4i!wB/h!w^1!sB4!w^Qj!vB%!se,!w^3h!w^+h!w^+h!w^+hO!$|k4!s}%!td-i!u$1!sB4!u$Qk!sj$!se-!u$3i!u$+i!u$+i!u$+iO!$}4Lp+02o!y^&m!y^Zn!y^+l!y^B31!y^O!w0'l!vl/k!w01m!sB/l!w0Tn!un%!se,!w03l!w0+l!w0+l!w0+lO!$}a/!sx%!t_-m!t_To!sj$!se-!t_3m!t_+m!t_+m!t_+mO!$}|M33!xg%31!xgY32!xg'30!xgC5!xgOb!sy$!vg/o!vgS32!uO%!se$!tm&!vg030!vg'!s0%w!s0+!sX+!$~<Q33!tF$!sg&1!tA61!tA+1!tA+1!tA+1!$giL37!x$&5!x$Z6!x$+4!x$C9!x$O!vIK5!tI$!uo&3!tQ+e!sB$O!$x{/!s6&!$mWE!uB$6!uU$!s^%!yH%P!vG&!$iG:37!$}NM!t\%v!s0+w!s0+x!s0&!x2L;!x2&9!x2Z:!x2+8!x2C=!x2K!sH%f!$}N%37!wQ28!wQL7!wQ'!to&!wQ-8!wQ>:!$}NK39!tZL8!tZ':!s^%!tZ-9!tZ>;!$}NK!tZ%v!s0+w!s0+x!s0&!y'L?!y'&=!y'Z>!y'+<!y'CA!y'S!wB,;!wBL;!wB'=!tb%!wB-<!wB>>!$}Nc!uv$!tH$>!tM$!tH/=!tH>?!$}NI3=!xb+=!xb+=!xb+=!xbNC!xb&A!xbZB!xb+@!xbCE!~gU!w0E>!w0'@!v_$!w0/@!w0>B!$}ND3A!sf>C!$y~G3A!wn+A!wn+A!wn+A!wnNG!wn&E!wnZF!wn+D!wnCI!wnU!vN$C!vN>F!vNI!%9O'3!%9O'3!%9O'!u0$5g01hOS4p!unC!#uW7Q2]!$%h$g01igS4qg01jRS4r!s?$Y!s%4]O1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO!$Mq$!$&~$8O1S4yO2S4zg01jjS4{g01kOS4|Q1YQ4rQ2rQ1Hg01knS4}Q2]Q1MQ42Q1!$25&~Q4xQ4y!s:&!sr$50O<!$4A3!$'<%!$'7+!$%'?>g01lPS51!$&&%!s~%2!$%;%!$%9:Q4zf0!$#U$O4i2@7!$64%!s9$@O<Q2P!wB%g01m7S53!u=$Yg01mTS54g01n0S55!s<%O2S56Q2]g01nPg01ocS57!w{%!w`$!x$/O6S58g021?S59!se%Q1IQ1IO4S5:O4S5;O3g021_S5<!sF&5;O3!z5%1!$Y?$!#r2%g022<S5=Q1<f0O2S5>!wx%5>Q3MO2O2S5?f4f1!&d0%2S5@O2i2A2Hx!{J$A!s+$5Q1=Q5?!{60!%=:1!sQ$!{6$!zW[4s!$2r&qQ4rQ4sQ!yu+W!wy&AQ4{Q!yc1Q4}Q4s!sI$!y^%WO2!y[&!yPe!$0I%WO2S5BQ51Q!yKE5A!yK,!y@4Q!y;'Q54Q56Q4sQ58Q!xB%CO3Q!x=,C!x=2!#l8&!x-/P!x-%Df6f1Q5@!#4D%!wx/D!wx0K!wxtt!wx1t!wx,s!wx&E!wx:t!sI$!wx%sO2S5F!w{l4[!wpJE!wpOt!wp,G!wp0G!wp2^!wp6R!wp%Hf8!wp;H!wp0M!wptv!wp1v!wp,L!&]6$5I!wx&J!wx:vQ5I!wx&5I!|rt5IO2S5K!x$JJ!x$Ov!x$,L!x$0L!x$2`!x$6X!x$%Mf:!x$;M!x$0O!x$:!}6$!&c8-p+03P!#@P%!#?c$Ip+03Q!&aO%4y!&d_$5NO2g022fS5Op,1S!%#/,!sZ41M!sZ&PO2Q5OQ!%S$-^O1S5QO2S5RO1S5S!sl>LQ2hO1S5T!st&U!st%!$jW9!s%'!$jG$O1S5V!$8t,5WO2S5XO1S5Y!tA@12!$k;$5ZO1S5[!tI&\!tI:1!sV$BO1S5]O1S5^!t='_O2S5`O1S5a!t=A1!se$O!&e;$S5b!uZ=!t:$!$;M&S5!%%@$1O2S5dO1S5e!uMD?O1S5fO1S5g!t<&h!t<&L!$<o0!s%43?O1!s$5S5iO1S5!}k$k!tL@3EO1S5l!tD&m!tDJ!s%~!s%:5i!u^7!s$qS5nO1S5o!wuAlO1S5p!vO&q!vO,!$Aa':!sv,rO1S5sO3!ss;!zY%t!ss&u!ss&WO1S5v!&hd&!s$'!#LqIT!#Lq%R!#LqYS!#Lq'Q!#LqB!&PaN!uw/SQ5N!ua$!#4\:TQ!#4N$S!sA8UO2Q!#316TQ!~k%a!sA8!}u$e!sA8!|z$k!sA8!{w$o!sA8!xi$!xJ3TQ!x4%!x+6!sg1U!uY=U!uY=U!uY=U!uY=U!uY=U!uY=U!uY:U!uY9!z]JX!z]&V!z]ZW!z]+U!z]CZ!z]ZW!wa=X!wa=X!wa=X!wa=X!wa=X!wa=X!wa:X!wa;!se1Y!u<=Y!u<=Y!u<=Y!u<=Y!u<=Y!u<:Y!u<7!yuJ\!yu&Z!yuZ[!yu+Y!yuC^!yuZ[!wD=\!wD=\!wD=\!wD=\!wD=\!wD:\!wD9!sc1]!tw=]!tw=]!tw=]!tw=]!tw:]!tw5!y;J`!y;&^!y;Z_!y;+]!y;Cb!y;Z_!w#=`!w#=`!w#=`!w#=`!w#:`!w#7!sa1a!tZ=a!tZ=a!tZ=a!tZ:a!tZ3!xYJd!xY&b!xYZc!xY+a!xYCf!xYZc!vb=d!vb=d!vb=d!vb:d!vb5!s_1e!t==e!t==e!t=:e!t=1!wwJh!ww&f!wwZg!ww+e!wwCj!wwZg!vE=h!vE=h!vE:h!vE3!s]1i!sx=i!sx:i!sx/!w=Jl!w=&j!w=Zk!w=+i!w=Cn!w=Zk!v$=l!v$:l!v$1!s[1m!s[:m!s[,!v[I40!v[&n!v[Zo!v[+m!v[B42!v[Zo!uc940!uc,g0240!tg&!$vB$!u;$!$m#$dO1S5w!%bz,2S5x!sC$!%Jh+LQ1eO1S5yO2S5zO2Q4OQ4Tg025Fp+041!ux++040p+03SO5g026[S5{!$>F$41!#YU&4MO2S5|Q4x!%Ff+5g027c!u|$!sq/1p+03TO5Q!sl+2!#[T62h!#TE+}O2S5~Q4tQ1Q!si$!t+&9:p+043!t+/2p+03U!t+/3!t+-2jO1S60O2S61!su$J!sZ$!su&:Xp+044!su/3p+03V!su/4Q5XQ4x!%G#0!s_$3O1O2O5!%NM%!s:%4O1Q1Y!sd,6!sd5f0O2O5!xv$6f0!$u9+p+03[O6!sb,5!tH9!xO+62!u<$;n!t7$!u</5p+03X!u</6!#_g71Q!#`x/63O2S64!vG$U!sn$O1O5!#hD%!%,'A!${'D!%+S15WO2O3S65!s6&2AO2S66O3S67g02=ES68!sZ363O2O3!#h%A!vx$!s^$1!%[a&1Vf0!t?$!t4&9!s8%!su%!}\$:f0p,1SO1!#hb$!s+$=S6:!sj,5X!sc&;Q64!}D$=lS6!xi$64!xb09f0!va,8O1!x[+1Q6;f0!xQ/8Q6;!sR,7!sR$+03W!''h$!ss$!xF$!so$!$HB$!$W<%4:Q5`Q1sQ2]Q1a!$W#&b!sY$!$`T44:!xn21Q!#eG&O2S6=!so2g02>JS6>!st=5d!sY'!'Y~&!%T9$O1S6?!sk+@0S6@!taN!#eo+6A!t-&!st-AVS6B!stK!${_02!#b|'S6C!t3,D!u;,4fO1S6E!t;+C<S6F!u1M!s|/G!u1'!st,D`S6H!u1N!#kU$!%Vo-2S6I!$\m%4Q!s~+FDS6J!s~S!v=+3E!t/-!t5+KQ1s!zR$!x{,GfS6L!t5/!w=J!xE&f!t54!t7$!$,G$!%_o/!tA,IDS6N!tA-!#<4$!s$'!#>7I!$=a%4!$=aY4!$=a'4!$=aB4A!$HrN!v\'<!}z<;!x>6=Q!}_4Q!}Z%<!sT8!}Z+!|R'Q!}C%!sT9!}$4Q!|{%!sT:D!{K2Q!|<%!sT:!{y3Q!{t%!sT:!{O3Q!{J%!sT:!zn3Q!zi%<!zi3=Q!z0>Q!z'%<!z'9Q!sf$!#=q$!#7Q$>!s3$g02JcS6O!$7^$4?O1Q2gf!$|3'O2S6PO2!sO%L;!sL&@!sn&!'iB+!$|R,4A!tP$2O2p+04;f1Q!%jH34BO1!s{$Q!#D,%If2O2S6QQ1Hf2f0!z3+6f0Q1Tp+02YO6O2i2B2Hj!s@$B!s+$0Q2gf2!t{/RQ!#:o$1T!t,/Q2gf3!sM/SO2Q1HQ6S!t;/!#>e+!#>h5!%;^\!$1QE!tg,TQ3xQ3z!%:r&6U!sfBzQ3xQ!%;{$4>Q4ZO3S6V!%:v&!%;U,!tjWwQ3xg02MWS6W!t;&6TO3S6X!tm+Y!siA6XQ51Q!t_-!%EgG>S6Z!wL&1!%AV-f0O2S6[Q1Pf0!%g2$f!vR$\O2!#Jh+IQ6PO2S6]!xN$P!sN&!yu$^!xY%!#55'!%<\%S6_f0!%o>,4!|+%!%CD/!z|0@O1!%5d$WO6O4!#B>$!%r-0!|0$6RO3O3g02N:S6`!|',Q!z<%!t}+O!sA2S6a!z\&aQ!'sP$!{:%g02OXS6bf2!%D;%4yO2S6c!|X&!tT%f3O3!{4%g02P8S6df2Q6c!#G$H!{>Q|!zYD!$@9'1`O2S6e!xu+S6f!zYD!t,H!%Lf+@!#G|'!y|EQ!#4k0!w'%S6gQ1GQ48Q1Hf1Q6c!yD3f0f4f!s:$!%L1,3g02P[S6h!'{z$2R1f2!$nV$y!{g$!s>$f2!sN$SB!#N|%CO1!wWw!~'B51!#3_-i!v}Q0!$#[$!w&'S6jO7S6k!x4+6k!w;KH!'|j&6l!wE&OO2S6mO2S6n!sH,1!{j$f1!sE&o!wR3!vi&EO1!#9G$!w]12!$4}&YQ6bg02T]S6pQ1N!wG,O2Q4GO2Q1IO3!x$$UkS6q!$KSY!%8x&]!$:>/!s=,O!$:C'3O1!$JC$6r!$:@8!#=m'!sS&!$?D%!#8p+s!$K7&~!$:Rb6T!xR$>!$:GB6r!$:G2!u]1]Q2YQ4xO1S6tO!$M`,4cO1S6uO2S6v!uc:!u@&Q6tQ6u!ub&!sX%w!$MFd!#4-+!sy%x!u_Dv!$=$3>g02WCS6y!$<v%!we&g02XPQ!$Lj>6z!$=D$6{!s`']Q!s:+|O2Q!z'c4u!z'84u!z'14nO2S6}!z'I6sQ4uQ4n!$Qp&!sb$!y~j!$Qk%nO2S70!wPD}!z1@4uQ!z%'4n!xL%71!$Cx9!uF$6!yy'!yne70Q51Q!ycE71!u93S72O>Q6yQ!y&+4u!y&+73!y&_]!x}4]!xx,M!w<&4!};B!vI'!}0i!xSE74!xS4!v@+|Q73O2g02YjS75g02ZKS76g02[YS77!#L~%Hg02\eS78p+04Jg02]oS79Q1YQ2>Q1Yp,1S!s0%Q5R!s9'!%R<%!s=%2gf9!#6Z,7:!s>&!#8t$GO1!s6%f8!sV'!#cK&!sM&!%Z:+!sE%X!sE1I!s/35`!s/'XQ2E!v^$!+%D+O3O3S7;!s5/g02^LS7<!s0$_YS7=!#DZ%G!$_<&!s0%b!s0'!#R}$GO1O4g02`lS7>O4S7?O3S7@g02b6S7Ag02cDS7B!$^g6!s%U6tO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZQ60Q4tQ!u?2!sC%[O1S7\O1S7]O1S7^O1S7_O4S7!wH$!y`$dRQ2Gg02e`g02fRQ4Fg02g`S7aQ1NQ7_O2O2S7bg02hnS7cQ1IO1O4S7d!sh%Q7AQ7ZQ5}Q4tg02j<S7eQ7BQ!t?%fQ7c!yp+1S7gO2S7hO4S7i!se-!wI=!u$%jO1S7kO1S7lO1S7!+:N%S7nO1S7oO1S7pQ1IQ4xQ!tJ&kO1!s-$l!{6%qO4S7r!t?-pQ2A!vR&!t'%sO4S7t!uH04M!sw$BQ7mO1S7uO4S7v!sH-eQ7uQ7fO2S7w!{A$!#;Y'kJS7xQ2Z!sD&yO4S7z!w6+lXS7{g02mfS7|Q!u0&QO3S7}Q7|!s~$qQ7sO2S7~Q1IQ1WO3S80O2S81!tM'{!sP'BQ!u{$82g02o2Q7yQ1!$a?$83!sb$MO3S84Q!se%5!se,84Q7}O2S86!uH,!sY%2]Q7x!s+$yO2S87O4S88Q2EQ76O1O3S89O3S8:O3S8;O3S8<O3S8=O3S8>O3S8?O3S8@O3S8AO3S8Bg030@S8C!#4Y&Q!#qu-!}k$!s0'fD!#WZ&!sB,!#lh'!s9$HO1f0!#O>&!#o3d3zQ68!#J&+!#I,@S8DQ!#Pm,0!#n+&S8E!#HS'IO1!#n50Q6b!uD/!%ny$RQ4yQ2rQ4tO1S8F!wt%GO2Q6d!sS-8G!#M1^!#KX,!#Pf<6jO7S8H!#KwF!#KX$48Q!#KG;I!#KG$F!#O~2O6O8Q1{Q3j!+#G$8IQ8IQ!#~_%?Q8IO1S8Jg031PS8K!y<&I!$Tm$g032VS8LQ!#:x$KQ!#:sR:!#:s,8MQ!#:s-H!#:s'9Q!#9c0Q7<O3Q!#9Y'!&~;'!s0%b!s0'!#9Y$HO1O4Q7>O4S8NQ7ZO2S8OQ60O2O1Q4tO4g033`S8PQ8!#OT$8Q!#~V%Yg034BS8Rf0O1Q8LQ8!#6k%3O2i2C2bs!wE$CO2eQ!#>$+Q7?Q7`O4eQ75!}m$@Q7dQ8Af3!#OP+8L!sL$bO2!s1'!#7[%2O3O1!st4d!st1iQ8@Q!}f-5~Q4tf9Q1VQ7!vn-fE!}d%f9!}\-VQ8M!sI-!}bn!#y5$6XQ6TO3!}mN!tk02gf0!tm,!tw3!#X&%;!}y4f9Q!}V&!s0$!uC%!%uO,!s%12>Q3ig035?S8Sg035kS8T!x]%6TS8U!s1%7=S8V!sX$MO2S8Wg037fS8X!ub$uO2S8YO3Q!s_$Q!s<%!#9U%O2S8Z!s9'!z,$[O3S8\O3g038OS8]O2S8^!tU%Q!s/]!wn%!#Bt0O3!#G/+U!tx$!%|7,3O2S8_f7!sA65O2S8`f7Q!%|M+8a!sP+!sJ%7O2S8b!sJ1cO4O4f1!sN04O2S8df2!t566O2S8e!si/!su1fO4S8gO4S8h!#6>Ag039;S8i!#\NT!$$u%!z0$4dO2S8j!#he+!%}e%1!#4A'kO3S8lO3S8mQ3x!sF&5!xD$n!{E'!t=F8nQ!%~n/!vB$oQ!%~^%8pQ3xQ8j!#]I&8qO7S8r!#8o+!#998!utc12Q4c!u]%sQ4;O3S8t!tW$!uPI!u+&s!#dZ+8u!u%w!tc&!v<,v!sVBm!tf4w!tfC!&+XP9O6S8x!tTBk!yF$!$0M$yO!$pr&S8y!#oS-n!x0b!}J$zQ5BO3S8{!#pp+5BQ8oO3S8|!tF+}!tD`3w!vs$!#el'8~!vqZ!#s-H8l!t7'90!vN-8HO8!s$/!#qYFi2D4__x!#;-$Di2E4__x4!s4$Ei2F4__x!$2R$Fi2G4__x6!s4$Gi2H4__x!&_]$H!s+$;!#9I;!&&^&f5Q6\O2f6O!&/r&6Q1Rf3!$|c$91O2f5O2S92!&':,f5!&9`$93f7!s]+7Q1Rf4!s]&4O2S95f5O2O2S96!s`,6!s`&7f7O2S98!sc-Q1Mf3O2S99O2S9:f6!#t%%f:Q1Pf4!zR$S9;!tv/WO2S9<!+g~$!sw%=!sE&I!s5%>!#u<1!u\%!uY$Q1M!sJ%?!ts%@Q1GQ9>Q1Hf7Q!+jU$S9A!#En'!s+G!&3'0D!s+$E!s+$F!s+$G!s+$H!s+$;f0Q5x!#XD,!#X-%!$/U$!#XK&f:!#v;,;f2f3f4f!#k,$p+04Dp+04EO?!#GE8!#G=-8JQ!#G02Q8OQ5}!#E''Q!#Dt+Q!#Do0h!#Do$!#Di;i!#Cs0rQ8?!#N4%5X!z+$!tY=JQ5!${V$4x!tP86!tH0!#D#%!#Dw-XQ4xQ62Q62fB!tC&6!#wZ+Q6!#D_7!$#iA!#4zEz!#~M$9BQ68Q9B!#DeG!~;%!}8'!#Dn%f0f1O2S9CQ9C!#D_&!yZ%!$CC-!&3w,!#Dv1!ud$!#Oj1xO1!z|%D!#Og$62Q9D!#E8I9_S9E!#DR/6tO2S9FQ8U!s:$!#E7$!~C$GQ8!#>L$9HQ8S!s['!sM/!}V$I!sM$S9J!sH09I!t-&7GO2O3S9K!sE94vO2S9L!#F7+!sE%GQ8YO3S9M!s7-!sV%!t}$NO3S9OO3S9P!#E;%8]!v2%Q!#Ef&S!t]:CO2S9RO3S9!sH'9N!v/04!us$TQ9J!t%-S9U!t#&!s/,!t9'9EQ!v@/!v#<H!v#%V!v#:xO2S9WO3S9X!sp'M!s/'O!sZ39TO3!sh32!tv$!vU$Z!#HO/!v:'[!u94!s/+[!uBB9SQ!w1%!ss+\!ss=\!v@4!v[8!#JM8!s$3!#J]7!s+&!#Hv$f3Q8cO4S9]f2Q8`!#Iu,8df7Q8fO4S9^O4!#XOB!#F<b5fO2S9_!#I2+8oO3S9`O3S9a!$3b09b!s}B\Q3xQ9_!sV+c!#C&D!u5]8j!#H;$9d!tt2e!ttG!#G-'O7S9f!ttw!tf%!v+-g!sVBa!tf2!#H;Z!#DE?!#Go$wO2S9h!t>$o!tn+iQ8x!tD]|Q4]O7S9j!u,xwQ51!vj/k!vjG!&OP+9lO7S9m!tiz!#Mm/9n!y,G!ti-oO7S9p!#L:ljO2S9q!#L:$9r!#L:/!#>]$!#O8&!#L7e9q!u=+t!v{w!$@l$!#ME'!sSA8z!ta$`!~7-!#SO,!xI\!#B#'S9!#S8A9BQ51!&U|,7!#M|0!#N&L!#Mz$!#Mr$!#Mj$!#Mb$!#MZP6Q99O2f0!#KC$4^f6O2S9w!#MI'97!$62$PQ4`!sB%xO2S9y!sh,7!#M-%zf8O2S9{!s=&8!#Ko%5O2S9|O2S9}f7!$B1,5wf6O2f:!s7+1If4!#M8'4Q1Rf5!#C4%~O2S:0!'#p&:1!$7u+;O2S:!sZ';!t@&8O2S:3!'$I'!t,,!sT$4!sT+!&bk'O2S:5!sk,WO2S:!#M~$W!ss%!#P9&If<O2S:8!#NY1!#O?$!tN+<O2!sz%9!$Bm+1Vf:!tN%!ug$HQ::Q4GO!$>J-!s+Y!#NwSz!#Nn/!#Nd0!&[]6!#Nw+20p+02<p+02@!#O-2B!#O-6VQ5X!&[K$:;g03:KS:<Q5XO1S:=O6!#ONG!#O,$pO2S:>!sq$!#N/<!sR&q!#OYAr!#OY0tQ8>!#NU-6;Q4tf8f8f!#Op%f8!|A$yQ1Yf9!#NQ38DQ8Ef0f:!#jE48!#jE'8!#jEI!#IP6YO3S:?!#IE,[O3S:@!#I2&:A!sa&!s/]!#iQA!#gDC!#B|a!#E$'zO3S:BO3S:CQ!#dG/8qO7S:D!#B]C!#d?Z!#cjB!t^&!#cj,:E!#:fY!#cOCo!$GF39O1O3S:F!tL-G!#>Ff!#cO$!uP$!#c>':H!t$D|!#=X}k!#=XHkQ3xQ:!#</+S:I!tc+!#c;V!#<7h5Q6^!#bk%92O2S:JQ!#at$!#a`34O2S:KO2S:L!#a`$S:M!#ac%Hf6Q4!%^O$:N!#;Q+WO2Q9=O2S:O!#9~%5O2S:P!#9~1!#:E$f7Q:3O2S:QO2S:RQ!#a@~f0Q4P!#a@B!#a>/:!#9G%I!#a@i:>Q2A!#a@Es!#8eAt!#8e0vQ8=!#`</!$}h/!s/+fF!#`H%!&`u+!#^_&!sI+!#9%9!$~]+!$/J3!ss+!#^E&!s7-!#9>>!#9;19L!s/'YQ8\O3S:S!#9,%!#8C+!#W%78_f6!#Vl3!#yY08ef6!#yO,!s2-S:TO4O4S:U!$VoY!$VBB!#4n'!#8{$V!#M@0:W!#QT\!#t/88O6S:XQ9o!#sRg8o!#N3$:Y!#N3/9q!$XS+:Z!#N3e!#Ta+:[!suC!#6>,!$^u`!#LC6!#7$c!#6z:GQ6l!#5y%0Q6^O2S:\!',2$:]!#q4$7Q1PQ97!s;&^!#J{'5Q!,Z2+f6O2S:_O2S:`!#6Z%!s8$a!#6Z1!'fs$f5!#7j%!sJ$bO2S:c!#K$$:PQ1Hf5!#IKJ!#6dH!'-c+!#pf:!#6q+!#Hi;<!#6WX8OQ4M!#H>Eu!#6WAv!#6W0zQ8<!$@#&!'Te,7:O2S:d!s=$!#q&E!$1t&!tf7!$9a'I!$9a'I!$9a'I!$9a'IO1Q2ZQ2gf;!$:u,:eO6S:f!#qq4g03:l!uO+!#8=+T!$MQ,7:Q:dp+02H!#89%6ZQ!$lt1;!wZ%!$lt1!#r<,!s%8!#8#9g03<9S:g!s1&bS:h!s1%=CS:i!uI+jQ!$5T$[O!#la':k!#K83!#kp$wO2S:l!s:'Y!#K5%m!s^+n!#JW&!s/+k!s/4!sJ~!#jxo!#:h%bf9!#:\-oO4f9!#;D0!s_14!s629!$6-%9O2S:pO4O4!#;r4!t0-f9!s=&!s\%8O2S:q!tQ1rO4O4O!#lC}9_!#<'%sQ!$5~'3EO2S:t!#HQG!sl%:t!#:^%9qQ4!y>$uO3S:vQ!#iH-O7S:w!#NWY!#_-@dQ3xQ!u#J!tc%!#l=-:x!tcZ!#khB!vr%!t90y!#MJv!#=}$!$;J'2D!~K%!#oH':{!tvBzQ51Q!$v<'S:|O7S:!$4#`:!$Oi0S:!$4#C!#@zD!#@MO6fO!#dxsi2I4__x8!s4$Ii2J4__x!sf%JQ!#7[=!#e9,6^O2!$36&95!$2=%!#e6'8O2S;!'rX$Vf8Q9~O2S;1!sL,!#e%,:K!so%!#?Z%4Q1Hf;!$}e&!#]:$<f4O3!sW+!#@w,9O2O2S;!#cP&9O2S;3!#@t18!#@t$!#f:&!sJ$4!s^%5!#dv+!u#$6Q1Hf8Q!,s[-!#Pv{I!s+$Jf0f9!$3=P!%%t/IO1Q:eO3!#Q8%7f8!#Aa2A!#=,;!$0Cc!%-j$4ZQ6TO3O3S;7Q68Q;7!#4m&!$0NV!%,j$;8Q;8!$0O2!#DH,!$VA1;!#D'F!#@n'8!#D1$!#BNG!$U1CQ2ZQ8MO6S;9!#Da01VQ:dQ1IO2Q:<Q:!&wa%!#gEKwO2!#gB&!tw?!sT&y!#F/Az!#F//81Q8;!#F/+62!{d%:!~@/Q5XQ4QO2S;;f0O2S;<!s>&!sW%!|T$=!#mn$;>Q:;O!%8&+!$8{-!su%;;Q;!$=a%;>!su%?O!%8Y/!#gkJ9WQ!#C@+;@!sE&!s/+!sN,X!#Cv,!$0c'!#hP'ZO3S;A!zs%B!su+C!su'!s/>!tA/!$R_M!#BM28cO4!$-}2!$/F,e!#Ab~YQ!$-t-!#<\$2CO2S;DO3S;EO3S;FQ3xQ4Z!#ApM4Z!sz&8k!#Ap$;GO3S;H!#Ap1!#Amv!'Z7%!t|I!t`%!#=f'!t`~!$'=,;I!tcBF!tcR!#B<V!$-v$;D!vE'!$-sG!sw?!$OW2kO3S;J!t,'!vuC~!uZw!#k<$!$&|'!v/Bq!v/$E!w<5!|i]!%]9'!#6;$KO3S;L!vE$:!|:0!vK%M!#s%$;N!|wN;N!#oL'65!u1+O!#m9~!#m9=6Q9|O2f1O2Q9x!'S[+Ef2!#]1'2Q91!sI%!$Q'-2!$&A$;O!#C#%!#DW%?O2S;Pf!%Mb%!$&4&8!$&4&!#n3&WO2S;QQ:_O2S;RQ;6!#C{1!sS%f:!#C{%;!$$M%;S!#;#+!so$5!so$T!wt$!s;&8f9!t<%S;U!tA'Q;U!#EM$;T!#DIS!$$\]!#m|0!$$X5p,1S!$PUGQ:;Q!$$/$VQ;:!$$O$;VQ:<Q;:O1S;WO!$U++!$m%&pO2S;!#>D&Y!s?-~O2S;Z!sk&[!vB,Z!w^&\!s4$!$%]%;]O2!#?x481!#?x05Q8:!#>w%!#?n11VQ5`Q1RQ;9!$M1&MO2S;^!x?%_!s5&`!#?=$a!#?J$!tO$_!tO&b!#@&3!sz+!%+TLQ2ZQ7:O6Q!tG'c!tt,;`!#@m$!#@c,!%<N%O!#_0/O2S;d!#LC'7Q;dO3S;eeS;fQ;e!%?f&U!#E0%!sO+9!s:-3S;geS;hQ;g!sV'Qp!$yN%!sV';!s:-3S;ieS;jQ;ig03=aS;k!+Ae14J!%_I%;lO1S;m!w=$IQ2rQ;!%%Q$;nQ;kQ2xO1S;o!sD'yO2S;pg03>FS;qQ1MQ3@O2S;r!$43$!w[&s!sU&3@O!%5v$!+:`$!|//S;t!sK&!sY%uQ3hg03>nS;v!s}%f1O3pB0000i2K2Ha!w$$KS;wQ!sS$!t1'!s~/!sF$xQ!tg%!s~%yQ;sQ;u!tT&;^!tT3z!st&!tD%1M!tD,!t>'{!t>0!sh0!sF$|!t>'NO2S;}Q!ut+1N!ut+1O!tF3~!tF1N!tF4<0!tF0!sh0!sF$1!tF&4FO2S<2!tF,4F!tF+!'is/000S<3!tF04F!tF54!tF04GO2S<5!tI16g03?RS<7Q!%Ii-T!yM$<8!sZ&9!sh&<8O2Q<!$9J$IQ6b!sZ0VO!%JE&S<:!tz3;!uX'QO2S<<!uX-Q!uX,R!s\3=!uX1Q!uX5>!uX1R!vx3?!#;E;!s%+!#K=1!$Wd17!wY$@O3S<A!#hb/7DO2S<B!s\39WO3S<CQ:mO3S<DO!#iR'<E!t8&!s/>!tS+:g!s+$h!s+$iQ1!,S_$<@!$Yk2IQ<BO3S<F!s=0!$[2$2AO2Q:lO3Q;B!#LE%!tW%G!tE'!s/b!uGA!#j0d!s+-!#hc$:O2S<Hf:!#hc,<I!$xX/4!s2-2!s2-!#jQ85!s6&:qf:Q!#jB%!#NxJ!#bOE!#L<'S<J!#Khw!$Lh,2hO2S<K!$y|38O2S<LO3S<MO3S<NQ!$4?L!#~W%k!#Oz&z!$ya&<OQ3xQ<K!#N=~!#N=%!tyJ!t`%!#Ow~!#Ow'!um+!t`BN!t`Qg03@C!tbU!xT&:O2Q68Q3w!t='6S<P!#hnC}!#QX|<L!vD+!$-<8<O6S<Q!#Qsa!$-'18z!&+Z+!urC[!#Qp|!#TL+!sS@;D!vG$M!#Qpn!s+/!&0G+_O2O3S<R!~{'Z!$Bh0!-bH&O3S<S!~?%TQ4>O3S<U!#RT28k!w+$!$dV$<V!#3NM<V!#RQ'<T!#RQ9!#RWoI!s+$Ji2L5__x1!#>p$L!s+$;!#>SD!#HU$8f!v4$W!#JC&Pf3!#Qx'3Q94O2f8!#Rq,;O!$UA&:0!#R]%!#S2'3!#S2$<X!#:d$Y!s=&:Q;4O2f3!#p8,=Q1IO3g03@gS<Z!#AA&!+WO+f=O2S<\Q1Hf=!%mB$<]O2S<^!#Sr+<O2f@!tX&!$UH&!tE$_O2Q!$U>3>O2S<`Q1Pf>!#Sr%?O!u41!#S]%:!yb$Q1Rf;!#MZ&<aQ1M!#S~'<f=O2!sv%b!#Pb'<b!#S~$<aO!$Un~!$Un4!#qU%!s+$L!#TJ-!#F71X!#F7,cfH!#Ti6JfI!#Ti5!#P'+XO1Q2gfJ!$1%+O2S<dp,1Sf@fAfBfCfDfFfYp+04Rp+04S!#H5$E!#U8$i2M9__sat590!$An$Mi2N!s9+!#p9$Ni2O!s9+!$0y$Oi2P!s9+!%[]$Pi2Q!s9+!|U%Qi2R!s9+6!s9$Ri2S!s9+!|u%Si2T!s9+!}&%Ti2U!s9+9!s9$Ui2V!s9'1!%]#$Vi2W!s9+!u4%Wi2X5cstr!sH%Xi2Y4cstr!s4$Yi2Z7heq_!s7'Zi2[6!s7$n!s6$[i2\5heq_c!s5$\!zF,;c!#Or$<eQ;!#\;'Q;:!#Zx%c!#WN$!sO&IO2S<fQ:<Q;cO1S<gO6Q;VQ!#Xw683O2S<h!t'&iQ!#Xa&!#XV$<h!ss&j!#XV75!#XV06Q89!#pO2!#W{%;Q!#Wp5!#W,15XO2Q;<!sK+!#VW$!#V,$;jQ;iQ;mQ;nQ;oQ;pQ;rQ;tQ;wQ;xQ;yQ;zQ;{Q;|Q;}Q;~Q<0Q<1Q<2Q<3Q<4Q<6Q<9Q<;Q<<Q<=Q<>Q<?p-0!#M9J9EQ8[!#M?,[!#Ks0j!#KR%kQ9!'&D$!$yn%<l!#J4&!s/~!s/I!#KZi<I!#KJ-!$6q-!s=-O4S<m!#r~3!#KF/!$6q2!#KK&S<nf:!sB26!#Kr-!#Ln,o!$6S$S<p!#KxB!#KKx!$st$!$6_X;D!#Jq'qQ!$6\1<r!#I:|!t|J!tc%!#I:,S<s!tcZ;IQ9bO7S<!$s0C!#I-D!#Ep9<QQ:|!#Gwa!$v11;D!$N|+<!$beC!$u\D!$tA,!x'W!#Ee$!#p?'!#Jy:=O6S<v!#E26!#E0p!#E#-i2]4__p!#7Z$]!#6RG!#E+':L!#pM/1Rf6!$s#$<w!$5l&S<x!#E9+9!sS+9Q1Rf7!+Lp&<y!#EJ$S<z!sS&<X!sS0:b!#E@&S<{Q<[Q1Gf?Q<]!sI+!#<5$S<|!#Da%;O2O2Q:4Q!#q&0!st%!#D9&:Q;^O2S<}O2!#D9&f9!&T\$2fD!#Cw]!#Cqa!s+$]f0!#<g%!#mF'<d!#F:%!um&IfHO2Q!#D#$!$7&2!$6~,I!#D<-Q!#Ca4!#C_9!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$!#AQ&<e!#>v$!#?K%!#A>%<fQ<gO6!#s?'!sR&iQ;!xb&;YQ!#@b96!#@b0!%lI'!#@B/!$R1G]!$R+c]Q:fO6!$Qr7AD!$cQ+`Q1a!#rU,;d!#s~,!xb'f;!#B-N!#Az:!#jJ0R!#jJ$~!&58%!#jG$~!#jG1!#ji%!{u1!#Bf-!#34A!#@R$!#BZ'!#hF'9L!$R&$=0!#f]&=1!sS4k!$6/,=2!sE&!s/,1!s/4!sJ~!sJ~!sJZ!#DCH!s$C!#Dc7<mf:!#D/0<n!$SL4!#Dz-:Q!#CX&!#CUB!$KKE!$QWC!$P<D!$OKD!#bGf!$MEq!$fl_!&Gj%a!%^m'O7S=3!#?3~!#?3+Q!~cA!#]'&0O3!#7r%9:!#>z&;1!$MW%!s?&z!#>9/!#?1+!#]$+8!#]$$=4!sP09|O2S=5!#]n%<[Q<^!sB+1WO2S=6Q<_!#<&':O2S=7!#\?1!sv%f9!#\<%!sJ$!sv$S=9Q1GQ;3Q1Hf9!w'%!#>_~!#>_9f0Q<:fF!$N2CG!#>2,H!#[3+V!#[3$H!$e6,=:O2f>f?!#>P%Dp+04Pp+04Q!#8p$C!y2$!#>L^!#>@;S=;p+04?Q;dQ=;O2!$OFg<TQ!&p\'!#g_+[Q4!%Pu$!#HO%!$OCTQ!&ph$_O2S=<!+l-$!#=/$Q1VQ!s8$Q1!-Kw$2!%Y23!wF+!$RO%2p,1SO!$OlR;_!#?{E!$OYE]Q;9!#?{0!#BN+!$OIK83O!$OI+]!$OD=87!$OD@88O4eg03BQ!#C8$O2O6!s$7g03C2S==!sb/!&1P%`Q8BO3O4S=>eQ=>g03D?!s?$!t7'IQ8N!/?1$76Q88!s/'!&29&!&2V'!&3F+!&4<%Q!&5#+!&5R'!&5}'!&7G'!&87'`!#EB&!#<W8S=?f0O4Q!u;+IQ8NQ=?O4S=@eQ=@g03ESS=A!vf$!'%N&LQ5NO2S=B!'Pt<4LQ5PO2S=CQ5SO3S=D!sG6hO2S=EQ5kO3S=F!sG6mO2S=GQ5oO3S=H!sG6qO2S=IQ5sO3S=J!sG6uO2S=KQ5vO3S=L!sG6\O2S=MQ5aO3S=N!sG6UO2S=OQ5YO3S=PQ3!u'$QO2S=RO2S=SO2S=TO2S=!sO$VO2fhQ=AQ=DQ=Vfd!s1$FQ=UfT!s1$HQ=TfP!s1$JQ=SfL!s1$LQ=RfK!s1$NQ=Qf\!s1$PQ3hf`Q23!#@R$!s$,!tt,!wI$Q!&0}'L!&0}P:eQ!&0n-IO!z'$1Yf:!&0n@!#K,C!&0n&=WQ7ZO2!y61=C!u&&=WQ7BQ7[O1S=X!sL4E!sL-cQ5jO1S=Y!sL4G!sL1nO1S=!t@5I!sL1rO1S=[!sL4K!sL01WO1S=\!sL4M!sL,82!sD4O!sj-p!sD&3hO!&o9/O2S=]eQ=]eg03EnQ=W!x&%2>Q55!$wC$G<S=^O2S=_Q!'yx$=^Q4yQ7ZO4Q2>Q!s=/1MQ=X!s=55gQ=Y!s=6lQ=!sk65pQ=[!s=6tQ=\!s=6[Q82!s=6TQ7pO4Q2EQ=_!#3x4S=`O3S=aeQ=aQ=AQ1GQ3DQ1Hp!&{l<!s%~!s%C!,fa$=b!&|+5!s$+S=c!sE?!s$ES=dO1S=eO2S=fO!$N^$!%O4&5RO2S=gQ1HQ5RQ!sJ%hO2S=i!sM&4m!v[$!~0&5IO2S=jO2S=k!sn02gf<!#B;-lO2S=mQ1HQ=lQ1gO2S=nO2S=o!s\0!~p%J!sY%pQ1H!s8,Q1LQ=cO1S=qO2S=rO2S=s!sc&!$n+'LQ=bO1S=tO2S=uO2S=v!sI&3TQ1!#[d,!uO%wO2S=x!tP1!'6',=y!tP$!%>'+!u,$zO2S={!uc1!$iF'S=|!t6$X!t60}O2S=~!w-1`O2S>0!w-$`!sM%>1O2S>!wU2XO2S>3!sM$X!sM&4O2S>5!#8a$>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><O2S>=O2S>>O2Q=AQ3DQ=f!&XF&!,6B&!/D|$+02CO3S>!$Q#0!$fU-!&E4T!,<BJ!#Nu-!u[%@!#i'&>A!,<BO4D!&i{$=e!$D5/!,;`2!ud+!%U404Q=AQ=iQ>>!s/$gQ=h!uxb!$|-W!':{$kO2!#n{/Q3~!#m2-!sh@wQ3xQ!&y{'!$2c%QO2O3S>C!#Rs&!,@:PQ1PQ2kf0!$[m%!~E+1!t#$S>D!w7;B!'0&&2G!%2|6!vyt~!z&D!%B5-!vqK>CQ51Q!zV+!v[Rf1!&|s$!%`F&HQ>D!zb>=!vQ;!z`&kQ>=Q=AQ4mQ=j!~,24o!&c{'+01e!w9~!w9R!&cf'!{+L!~t$5K!w9a4n!w9&f1Q5I!w8:4m!vS>!w;&oQ><!s/$mQ=n!vgy6U!~C$S>!%Y|+6Y!}^S6[f1O2S>FQ6]!uc8!$84$TO2f>p+04H!y9:!#uV>!#eQ$!&,k'!$Qb2!$?6'2Q9NO3Q8\O3!$,L59LQ8YO!$,>,>!$Pg&!s/]!$wtM8_f8!#fG28!#fG,8!$'6+!s=-O4!%PL?bf5!si1!s^/!$xZC!$%hD!%aAD!&E<q:O6S>HQ!&D_c!$Q[%@!$Kn$!$O<+!uEC!#hHC!$t1\!ug9;O6S>IQ!&Cx/!uP@!'6s$!#hC%gO2S>!$v<&!#h?~2;!s+$!$$8B!#gR'6!&DA$!&Cb-91!%`e$!#gy$!%7O-4!s?/!%7L,99!%7L,f;Q!&C@$!#iJ%5!%7D$;QQ:7O2S>K!$r/$f@Q:!$`p%2gf8!#J4,>L!vN$!#g^~!#g^'!$#3+<`!&C&<!,4Z,4L!$kS$!#gq'=!#gq,>f5f6f7fMp!,8U%4Fp+04G!#6N$!#E'6sQ>;!s/$pQ=r!#94yi!#DQ1|!#91HS>M!#94,!,L`%!,aZ6>Nf0!#NS+LO!'32$!s5,!#Y~$!#?W~!#?W+6j!#?,P!#J{%q!#rr+!#?5S6m!#?-&=q!#?-9!$m6%J!yV-!v;>!y1&vQ>:Q=AQ:4Q=up+04E!%5dP!&>^+N!$gC'9T!$#;$>O!#~t&>P!#;l&!s/\!#<JA!%vND!%uAf!%tPD!%sLD!%rlD!#z%-!ysLt!ys-!#8Cs!$WX<!%qF$:MQ:NQ:OQ9@!%p|$=t!#6YK!#6MN!%p$S>f=!#6+%L!#6#'HO>!{o6xQ>9Q=AQ3TQ=w!#WL2!'iH+p+023!#F3<!#;W>!|H<F!|H+!&#y+!&HN1GQ9TO3S>QQ9JO3S>RO3S>S!#F='!t&<:lO3S>TQ>!%nb4!#Eo99]f7!$,J&8gO!%>AZ!&CPC!$a[&:uO3S>UQ!&Av~!&Av$!&Ak%!%SM'>V!&Ak^>H!#TbAU!#UA;!t6Q!%=NA!%Xg$!t6e<Q!%qBG!$09q>A!#4V$S>W!#4cuB012]i2^4__p!%x|$^i2_4__p!&d'$_!}kE!$/5%3f0O2S>X!#Ec%0!#E|$!+yS'!$c}$3O2S>Y!$/x$!&bC$Q1Vf2Q<w!&;<-f<Q1PQ=5!s8->!sQ&9!$/y$>Z!sB';2Q;3Q;5!%Uk$!#ZR/!#F-x!#F$%!s+$^!s+$_f0Q3DQ3LQ3T!&:E2!#Ew:!&:E+6!#E|$3p+02?p+02C!#F-2C!#725{Q>8!s/$yQ=z!#CLa!#Wu,!#EjJ!t:&>F!#E`7f0Q4!up/L!#]|~!#]|M51Q!&4=,!#?$N!#PA,!#]|SHf0!&0%%!'To%g!#]|:P!vR=!xe&~Q>7!s/$|Q=}!#<q%>MQ>Nf0Q3N!%w:/?!#<q?Q!#<kC9W!#;p&YQ:!#<6B8W!%-F$=0O3S>[!#<6<!&&{D!#;tY!&&m$!%it->\!#9FZVQ:X!#8t[8xQ!&+9]>H!#9Z0!#8C+!#8Ac!#W7&B012^!xw?4HQ!#7m$:\!&sT%>]Q1GQ>Y!#WE$Gf9!#7_':K!#7_/;Q1PQ=4!&%/$>^O2Q!#Ve$:R!&rB$!#7FS!#7@H!#7:/!#74'5z!#7$@!|;&!#U~&!#6{8@!}<5>2Q>6!s/$0Q>1!#w&b0!#46IwQ3xQ<R!#46V!-8m&Q1Vf1!$=r$>_!#436Q!#yU~!#yU;<R!#qr\4DQ1HQ>_!#qd9Q!#y86>5Q3h!s/$3Q>4!x-~!x-5!%Ub+!#[AI`!x19WO2S>a!uh7S>b!x4~!x4>65!x4da!x4L!$:]4!$:c,!$&|%g03HJS>c!$:e%M!$:eP=lQ!$:e-J!$:e';!$:e@J!$:e'J!$:e'J!$:e'J!$:e+>dQ7YO2S>e!#eS$>e!ut$O!$,80>cQ>dQ7[O2S>f!sO&f!sO>\O2S>g!sO&gQ5I!sO;]O2S>h!sO&hQ!0h{$!sO7^O2S>i!sO&i!#`1$!sO8jO2S>j!sO&j!#Ye$!sO8kO2S>k!sO&k!uC>lO2S>l!sO&l!tr>mO2S>!#a5$Q>m!sx>nO2S>n!sO&n!sO>oO2S>o!sO&o!sO'!$<c4!s$%S>peQ>peg03ITQ>dQ!$<d$4|Q1!xQ$qQ59!'bH%7YQ=eO4S>rQ2>Q!s@0[!s@&s!s@4\Q5IO4S>t!s@4]Q1gO4S>u!s@4^Q=qO4S>v!s@4!wb$4S>w!s@4k!tP&x!s@4l!t6&y!s@4m!sZ&z!s@4n!s@&{!s@4o!s@&|Q2EQ>qO1S>}!#c>2!s$%S>~O2S?0eQ?0Q=A!}G$!wq'!}&+!/H2'!s0%b!s0'!}&%LO1Q2Zf0O6S?!'vD$Q?1!'{'&?2pB112!&#J$!t&Z!%xH$!t/%3!t/&3!zl&S?4!t/%S?!t2`]!t,%6!t,&6!t,+7!t,'8!t,^4s!t,%9!t,&9!t,+:!t,';!$:0$?<O2S?=O!%^x$`!t0,f0O2Q?2epB0125Q=AQ?5Q?=!$EP$JcS?>!tR,!sR%4!sR/8Q?<Q1YQ?>!to,!sM%7!sM/;!$Y/%?>!u4,!sM%:!sM'!#8i+!v/2g03LAS??!#8^%O!'VDS>!#ur,?@Q!#8m-L!#8m'=!#8m@!wRD!#8m&?A!zs%3S?B!w\&B!&-r+!zp6??Q?A!zK-3S?C!s_&CQ!0z&'!s_=]!sZ%D!sZ&D!sZF!yM$3S?E!sZ&E!sZ1!#6++S?FeQ?Feg03M!$Pe&N!wFT=!wF,!wC0K!wC+<!wCAK!wC+K!wC+K!wC+K!wC+!#4^22ZQ1`!s=6!'x|&g!sB6]!s=84s!s=%!#5E,2S?GeQ?GQ=Ag03N[S?H!$Y,%MQ?AQ59g03OiS?IQ2<Q7|!'h`%!$LI-5Z!$Iq'?JO3S?KQ2GO4S?LO4S?MQ1GQ!sz3Q!su&}!sP&NO4S?O!sP?|Q!'iT$!wI'3S?P!sc&QO4S?R!sc>80!sP&SO4S?T!sP?4!sP&UO4S?V!t_B!'l+$QO3S?WQ43O4S?XO4S?Y!s^B~!u?2Z!sc&[O4S?\!scE!s`%!'js$?]!sc&^O4S?_!scEM!'l7$?`!s^&aO4S?b!v2A!sP%cO4S?d!t0BZQ60Q5}O3S?e!s^&fO4S?g!#7f%!s'$iO2S?jO2S?kO2S?lO2S?mO2S?nO2S?oO2S?p!$Jp$!~M%5!/J~%!+O@%?J!%Gt%!#MR~!#MR3!%RS14M!+[@,!#Rm]!sn$!#_w8!$MQ+EO3S?q!#Ml~!#Ml9!uk2?JO2!%Si$!-brX!-bV,!x3+!uq9D!uq0r!#N>1!#8W'!$jG$?A!'ii$?s!vm&!t4%Q?s!t5,O2eg03Q5S?tQ?AQ?KO2eQ2<p-0Q5<!{#&?LO3g03R@S?u!{H03!sG-S?vO4Q!sl&vO2n010!s#$20101eQ?MeQ=AQ?OQ?p!'LB0!+@1$PQ;;!%Or$?wO!%HR&!#Ud$?!#zu&>`Q>bQ!x`~!x`=!&,_%!'0e'?x!xPXQ>a!%q0$!u`%y!#S\5!xD4!&#e'!xL5pO2S?z!$op$!xL+z!t0/{O2e!w\&7}!xJ7NO3Q!xE;NO3S?|!xE,|!xE6O!xE%RQ?o!&_n5?@O2S?}!xV0!%:j$!sI+2gf?!#CI-~O!'lj,!%1s'!x}'!#@w%}!ue,}!sT2!#jqD1!&oA@[O3S@0!#jw9!#kF-@0O3!$$+J8_!$F2+!%ol'!'ja'!'GZF!#jW[!#7kE!'%S,!$#?\6iQ>H!sd\9nQ>I!#}]~!#}]+!vFW!%h1$!&BtJZQ!'#9-S@1!#u-K!wU$!&O,'O!$FGv!#n0K1YQ!#my$9>!#~Z%Q!';,$2!';o+;6f<!#mf/!#=Y&7Q>LO!&7V~!#mt3JQ3N!$4`/!#m}0?!#m},@!#m}+9p+025p+02Ap+02Ep+04Hp+04Ip+04J!&Tr6!#wUM8!&{q$!#3&1!#3$<!&{l26Q!&{E$!#|lY:X!#uL^8x!$0$~!$0$/!#vv<!|JM!&C%%7!+#k$!#Bk0!#wU~!#wU81Gf6Q!&y0&8Q:^O2Q:`Q:a!$/p$!&x6$!#;S%f5Q2gf6!#:g+!#;I3!|Hj!|B31!%92+@O2!#wG$!|EH!|>=!$?I2!#=9%!&Z&%?}!-KU&!#@Y2wO2S@2!#@Y0@!#>H4!#@[&?P!#@[6Q!#@[=QO3S@3!#@['@3!#@[5R!#@[$TQ?n!&ZB/=O2S@!/2\$!#@T06!%q+$@!&~A%!#@<8@4O2S@6!uK'4!sR,S@7!$A{Y>T!#?w&NQ>RO3S@8!$K:&@9!sS&@9!#3y+S@:O3S@;!#4%7!#?~07!&Xp78df3Q8fO4O4S@<!#4>B!']4D!$@W\!&Pp+8xO7S@=!t9[|Q>HO7S@>!#@AZkQ>IO7S@?!#A&\<QO7S@@!sgD!#5OD8k!%~#'!'X|'S@A!t$`!#DL%!$am&S@B!#B:|!'3$'!sSA8oQ3!+rj,9qO3S@!$v\'7S@D!#BHN!vY%9!&Y7%@!&W5&S@F!#BY0!#B[yB!$BjK!$1q$4^!$1q%@!#ur&5wf5!&%D$S@HQ1GQ6Qf:O2S@I!#C5+9O2f<O2S@JQ1GQ;3!#4a$KQ!&Tk$;S!#4U%;UO!$BD~!$BD=!#C@&!$BD3!#9p+f?!%~F5f8fO!#CEACS@L!#:0-S@M!#P/Y!$Zs+@N!#6_&N!#O^-S@O!#6\'!#5xD!&~MY!zo&_Q@CO3S@PQ!$;e1@Q!#Cs\4]O7S@R!#C2\!u0@!tz%!'AP+@SO7S@T!t<[IQ9oO7S@U!sgC!#5YD!#39J!wB%@E!#6f'!#[U+@V!#Ng~!#NgE!$Nm'!+3D-:KO2S@W!#3:&X!#Ea$1PQ4`!'bG&@Y!$Nq-8Q:bO2S@!$NF&S@[!#F,$>^O2S@\!t2$!+2D&!s|&]Q;5!#AG+1Vf6f7!#4@&^!#@y+!#3T~!$>^/3T!#3KQ!#Oh;JO@S@_!#FN4@4!&,m$@`Q:<Q@4O1S@a!#FT8~O2S@b!sU&cO2S@d!#D5&b!#D5-e!#FX+80!#FX6S!#FX=SO3S@f!#FX+f!#FX5T!#FX$VQ?m!&_o;!$%#EZQ?@!&_o+@g!so$!#G90!s{2M!s{+M!s{+M!s{+M!s{&~!s{+!%tz$!#Go$S@h!{c$!&`b3L!#b9&@iO!'-#'Q@iO3S@jeS@kQ@j!&`b/MO!&`2+>!s:-3S@leS@mQ@l!&`b/N!sV-@!s:-3S@neS@oQ@!&`$$!&`]0O!%&]$S@pO1S@q!x|&2rQ@!%?N$@r!&2\Z!%o`0Y!st%s!yS&!&`T&@s!&[+=[!#d}/!}&,S@u!&3]1!#3g81!#;`9!%,\27!tj%v!&Yd&!{`$wO!+3;39RO3Q:m!#dp'S@xQ!$fK8GQ@wO3S@y!s=&<@!sF3<BO3S@z!$Qr2!$h-,9W!'EF%!$#h%!t@%{!#=^&!s/+x!s/3!#>@+!+2k&!+5u4!&Z},!$i5'>Q!s8'ZQ!'$|$O3S@|!tM0}!t;'}!tME!ut+@zQ=!#hF+S@~!sY'~!sk<!u^G!sJH!t:G!t^\!$u>8!s$S!#B`'!&6Vf!&4zD!&3_D!&3@f!&UH[9iQ!&T[F!+,;\|Q4@O7SA0!u[D!&45p!#PuV!$Sr%!&Q{&SA!$QwBU!#Cj0A2!&4J6!#Cxo!&4P5!#77D<WQ<xQ<zQ!&2{$!&P^-9O2SA3!&Pa$!#Ot&=O2SA!+#\&=Q=8!+$$/;6Q>!']0+=!'C7->O2O2SA!#9V%f>O2SA!&~:2!'8x$f=!%t0%!sY$O2SA7!#AS/1Vf<!&46'=!#?4&A8O2SA!$\s%QA8!#>H-!#QNU!#E8f!&Q@J]!#<K'SA:fM!&4??N!#Eh,O!#@a+]!#{Q$O!#{Q,A;O2SA<p!&4`$FfGfHfIfKf^p+02Pp+02Tp+04Wp+04X!#>V$G!#F+,!&4l}SA=!x?,@g!#f/+g!#CE/A>e!s<'IO2SA?Q:<Q@gO1SA@!#GV783O2SAA!sU&B!s~+AA!s~1C!#GS'4!#GS6U!#GS=UO3SAD!#GS'AD!#GS5V!#GS$YQ?lQ!%b\$!#B1%;O2Q?w!|\&P!$:F%2SAEQ!/s;%3SJSAF!tH+5OQ6;O1SAG!'rm$43O3SAH!%x{-!$-1T!#6k-!#5][6!#yY&SAIQ?xO!,J+M4CO2SAJ!x,0>a!,jS$AKO2SALQ?y!$400!,k<$!$4#$2SA!zY%!#vS&=AQAEQA!'c+&!v03!#hf%!v5,!#b&?6Q3xQ;!&l['!uJ:QA!-[W'!s+$@g03TJSAN!x%+!,kv$!$;PkAI!$:kRAL!#4a3;Q!$:L~!$:LA67!'DJ$AOQ!$:GcQAKQ1s!#Up2!$4r:!y-&4qg03U_SAP!$Hr'4t!#3%%!$CB&sO2SAQ!,=X+APQ2rQ1Pg03V9SAR!$IT+!sX&6!,b1$sQ5F!,CGe3xQ4[!z9DQ!,A%3ASQ!-]1'6;!-]'-1VQ6;Q8FO2SA!':^$+03]f1!#Rp2N!#95$@!#95-UO2SAV!#RV,AVO3SAWeSAXQAW!#S#/O!#RO0!s:+3SAYeSAZQAY!#S#/P!sV-B!s:-3SA[eSA\QA[g03V[SA]!uN-=Q1<f4O2SA^O2SA_Q1HQA^QATO2SA`!#6V$!s<+!uq%!&M;$O2SAag03WBSAbQA_QA`!sO4Yf!&mB$5Q1sO1SAcO2SAdO2g03WkSAeQA_O1Q4{Q!#Ap%H!sY0H!s=&AeQ1H!-p-$O1i2`1y!sH$`!sN%SAf!u#$^!v'&!u>%gQATQAdg03XISA!'pI7V!t;0!s19!+`8$!w-&g03Xo!s7%g03YRQ1V!td&4O2i2a1m!s]$ai2b1n!s1$bSAiQ6;Q6;!y3';O2Q8FQAcg03Z6SAj!{|&!s%%2!,F\$!tZ84|!sj&2rf0O1!#zr%5SAk!|=-SAlOBO<O6f3O4QAa!#X`5R!#X`%AmO1SAn!#9#%2rQAm!s>%o!&I6\!,%e$Ap!#BV%!#Ye&Ap!#XT=\!sZ%r!#XW6As!&IN5!~p4!,iWw67Q!$8lO51QAO!#lc'!#>M`z!tI0SAt!tLG4<!#n1+Au!#LnH!z8'!~l%9!,]R,VQ69!~G+!sG%f1!'KL$Hf2Q4E!~_%v!#I:4f0!#3[%AO2SAwp,1Sf<O3SAx!#97,!&=O_i2c3Hx!#7W$!&o=$!#G0/!|$&!-m;%O8!$t]2Q!$Gx$!#AS$yO2Q?{!#5=%!#Db%Q!#D]0AyO1g03Z[SAzQ2gQ4Q!+8^%!#Dl%O!$/&$!#F[/?WO4!#G'4X!#G'=XO3SA{!#G'+{!#G'5Y!#G'$\Q?k!#gX%!$/$+!#fp,@5!#9i-|!|g&!uv-!sC,}!uh3NQ5Of0O1Q!ub%!#=\'IO2O1SA~!uj-!v~$!$/z$GQ!$/r/!t-+B0!tK-!t;5!v}$@4O!'ek-43O3SB1!$XA1!s%5!#]<$!&TG+!#b`'YQ:@O!#_s'B!$Ie4SQ!$0g+B3!sE&!s/,!sW5FQ!+L|+B4!sW4!s/+4!s/4!sJ>2!sJ=2!#_`JSB5!#z}d!#xpE!%|%+9cO7SB6!#[]C!$32C!#{[D!$2cD!+fb[9kQ@SO7SB!#_mD!+d?C!#zjE!$0pC!#{4-!u$9@F!#{NI6TO3SB8!#^e0B9O!+a:~!+a:B@Wf0O2Q9wO2SB:Q!+`h$!%j'$@Z!&k\%B!2\r$PQ5wf7!'[w%B<Q!+_p$!+_f,;4!+_8+B=Q!+_;$=6!%jH$B>Q!&SG3<O2Q1Pf!#{h$Mf=!#F9%B?!#8^/::f<O2SB@!#X-'B!#I--BA!#^3h!#|9O!+_14!#|#D7f8f9!$0PCBSB!%1^/Q=AQA}QB1!#UEf!#Ws%T!#N2C}!#UE0Q!#U@,@4!#O|'!$2;I!$1_O!#4'E!$0AC!$/MD!$/-qB9!}qxB!$-NK@XQ@YQ@[Q@\Q!$,9-@^!|8/C!$,1~!$,1'Q!$+30!#W5'Q!#W0,!,N>'!~m-!tx/D!#W:4Q!#W58!s95!#W?h!|3EBD!#W?3BE!#W?+@5!#W?1@5Q2!,vQ'O1SBF!#5F$p+03Yf1Q!#Vd$!#V:$A\QA[Q!#Uc'!$Li$BO2SBG!#SK$BH!#T|+BGQBFO2SBIO2SBJ!#CX$!sG2!vz-K!#6c$LQAbQBHQBJ!sR4!#RB,!s]&1SBMO2SBNO2QAeQBH!#Uq?!#UL'AgQBIQBNQ!#U<^Ai!uX$G!#Si%BGO2QBFQBMQ!#TPMAk!y@8SBO!#TB,BLQAnQ!#SkOAqQ!#Rg7!s%8!#EYM!sJ~!sJ~!sJc!$$chSBP!$S~>!s+-:p!+Hj2!s2-:o!+-75!$Ti/4Q:r!'^J,SBQ!#X<v!'Pg-3zQ8kO3Q;DO3SBR!#XUS!sl%BR!#Eb%S!#Xc5!u/9!'Ss\<K!$Gc$B!-Dt0!saG3zQ;GO3SBUQ!'_0~!'_0%!$Ia&4;O3SBV!t|N!tn%!+1q~1YQ!t`%!'_>I!w3%!t`N!'<>E!v[E;D!$Hz'!+/CK!#F-E!'[p+!#Njc!#`=HBU!vV+!#NS0SBW!$-;rQ!#8~=!#>;'1V!0p&$f5O2SBX!#aB/BX!#=s-YO2O!&{c'}!&Q<'Vf1!&:h$!'Y~-=4!+-90!'ZF2>Z!+,`,:!+-/$BZ!+Jh$!$D4'1IO3Q!'Yv&Q1PQ<|Q9=!';V'!#b|$8!&{r$Hf9Q!'=S&:!#cH'!#NxNSB[!#EwW!+Ja'!#iX2!1Uk$4GO2SB\!#O7/fO!#O9,!%mk,QAw!#O:+<!$,<%!sr$!$,'$!#k2$ASB]!#G+,!&{Sd!#d{J@`Q!$M4'GQ!$Ln/!y<,^!#a1EcO1Q!#b2/!#dv3Z!#dv6[!#dv=[O3SB_!#dv'B_!#dv5\!#dv$_Q?j!$+{/B0!#UU'@4!'W#$B`!#dm1!#Jf&!sC$a!uM8B0!#cX5b!#cXC!#`[O!#_j~!#_jp!#_K~!#_Kp!#8uEB8!#_:'c!#_xI4>O3SBd!#_x/!#_u~!#_u=!#_c$B;Q!#_@$!#^~$!#^s$!#^N-BA!#^D/!{P$e!#^?~!#^?9Q!#]<4BaQBb!$3[g!$+H$!-OiCBa!#T/&SB!1+C$!#]?/B0!#Vm+!$xCH!$wV,!$vrf!}XE!$ubD!$uCD!$t|D!}XrBc!|'|B!$qcT@GQ@HQ@IQ@JQ!$ps4!+Ef%!#;@&!$q$~!$q$:Q!$ox0!#d`~!#d`~!#d`q!#7FEB8!%2y>!#e=~!#e=SBC!yz,!#e:~!#e:;!#bW-A|!#bW1A|Q!#bJMBK!#b@%g!#aK,K!#b@%hO2SBi!#b@%!sG1!|s-O2SBjQAbQBgQBi!sO3!#b$$k!#b$%g!#b$LhQBk!#b$cKQBK!#b$&K!#b$'!#a=0j!#a=~YQ!#]5,!#[xxBS!#[_ZS!+n_$!#V43!#RV~!#RV:BY!#RF0Y!yy1Q!#Oq`Q!#N^~!#N^=1!$4[,B!$[A'Q@b!#CS%l!#LB,!#L2:^!$1z+!-Ch,!$4c@]!#Nk6^!#Nk=^O3SBm!#Nk+m!#Nk5_!#Nk$bQ?i!#Nk0`O2Q@7!#NX+M!'Rs$Bn!uG9`!#NS5o!#NS~!#NS~!#NS~!#NS~!#NSxd!#NS'pQ@V!#Ms~!#Msee!#Ms/W!$d>j!#MpcnQBo!#Mpf4>Q3xQ5!-1,BQBn!$+-<B`!#MmS:!#FLN!#MK~!#MK~!#MKAp!{YzB!#MIT!{V%5wf4!&{2&GQ4!#ey%!$nu&8O2!,nW$GQ;6f=O2Q@]Q9>Q=9!#Mp+!#hg$7!sR$!sc$MO!%\0~!%\0/!s+$!%?t`!$6HC!}=0!#Nu~!#Nu~!#Nu~!#Nu8d!#Nu~!#Nuo!$57%MO2!#N}~!#N}Q!$OK%MO2SBq!#O01BqQ!$2TPBG!sp&r!#O;%s!#NI,r!#O;%tO2SBu!#EI%!sG1!#O;1vQAbQBsQBu!sO3!#O;$w!#O;%s!#O;LtQBw!#O;crQBr!#O;&r!#O;9v!#O;~!#O;~!#O;%!$'A'!#i'$x!#OIZx!#OI~!#OIQ!#z]%!yR$y!#OT0y!#OT~!#OT~!#OT<lO2Q@e!|v&!#Lx9l!#OA+W!#<?$!#O<?`!#O<6a!#O<=aO3SBz!#O<+z!#O<5b!#O<$dQ?h!$\y&!%Dh&@hQ1GQ;u!$\IBM!$\D&B{!$\D:!#?,'!%EX$@i!%,o&B!&5>'QB|!%#o-!tI9!vV%|O!'ry%!#PK$}O2QA=Q=AQ;uQB}!$Ljl!#nTD;u!#Gb=|Q2]Q!%Fn$!%FD$!%Er$@qQ!%EC[@tQ!%DB3!#D/B!s%'!$<$$!$_O+!+vy&9R!s8'CQ>!%Bg%!$^b%!%>f&!s/+!''S4!%Dy%EO2SC0!%BJ'!+v;'9SQ!%B80C!+3?&!s/+!t`/<D!sN+!$_>&!s/+!t\5!s/5!s\5!snB!$?'H!y[+!%@H~!%@H~!%@H6!#:69:{!%?~G!%@d=v!sd]k!'Jb:>O6!s|\3|!s|;?!s|G!%AUqA1O8!s$9!#=#p!s+$!%@7&B!#PGU!s%'!%@R11GQ<\f?!#7H$A3fA!s0&4fC!#PQ'EO2QA5QA6QA7QA9!#P4O!#HTl!+L/;!s+$!#Pd25zQ1HfMQ1`O2Q!%>hQ!%>GPJ!#9$,!+L5~!#9q~!#9q-Q!#9eF!%W2$@v!'$D$!#8k%MQ>O!#8i,!$OD&C3!#7?-!$N]C8c!,--/3Q8a!,-%G4!%|K4eO4!/$J0O4!#8?e!#71Z8x!+\mH!sd9>HQ9l!sd]IQ4@!%QUE!#5/,2!#UP~!#UPE!$E<$5f1!+8>&f7!$EH2Gf9!'%M$!,i~&!'%w%1Vf7Q:b!'&8/=!s?&4!':_$C4!sB'!&;Q%!%jr'!%ME'7!%dV3!#5+u!%jx81PQ1IfM!#4i'!#4`'!#4T6IfK!#4L0Y!'&S/!#4B~!$f^7]O2QBa!$fDL!/at+Bf!/T#'!#YJ-!#K+$!%<o'MO1Q?~O2!#K;&C!$eD2C!$eD$]O1SC6!#Yi+]!#YiC!t72Q!%>$$!$+O,SC7!tF-8!#Z7$C9!#YE+C8QC6O2SC:O2SC!#e\%!sG2!#eB$O2SC<QAbQC9QC;!sJ4!#Xv,MO1SC=O2SC>O2g03[!sT$C9Q42p-0QC9O2Q1y!s1%QC9O3eO3!#ZaIC:QC>!#ZabC8QC8!#Za%C8O!$P-%!s=%O3eQC6QC=!$f/R!y'+!#[N,C<!#[N<!%lIH!%:,%!#Qw%Ar!%:^-B\!~?1!+\iM!%-v=!%jJ19GQ!-w~$!#NX/C?!sf3C0!#<W2<B!#<W-!sf2!,k6&!s/,?!s/4!sJ~!sJ~!sJZ!%iYq!$gq@<Hf;!#@,,!s2/!+{?,!s=-!$h';!s+-!,H^$;O2!t&<!#A#2;!,H/&;!s?2!+{_,!tS0!&Ku]!#cuE!+Rs'!'u0%0O2SCAQ!,;G%CB!#d3YCBQ4>!#d36!u7;!t#?!,Jd$CAO!$bCH!%nd~!%ndp!#RDru!#R@~!#R@-i2d5__x1!2Ss$!-C]$!s%A!#=S&=<Q<}O2SCC!#h\/CC!#<_'!#Du%9f;!+aT+}!+`i&<y!$d/+!,>z,1Rf8!$c5%!,?%%!s_%C4!$dO&BZf4!t+->!#E{3QA6Q1Hf>!#E|'!,>q,<!#EY$8Q!-la&!-l[$Q!+BN$Vf:Q3HO!$dWQ!#Ejc!#Sp4d!+\K-`!#AM$R!#AM-DO2!$e52`!#w9'fP!#T'?Q!#FU,R!%K'%C!+]R$f>fAfIfJfKfLfNp+04Zp+04[p+04\!+y7}!#m:MA>!#iR=@g!#iR-O2O2eQA?Q!%kZ&AC!sb>ABO1Q!#kJ/!#mY284!#mY6c!#mY=cO3SCE!#mY'CE!#mY5d!#mY$g!'Hr%!#l]'6!$mg%5~!$eQ0!&{u$2SCF!u=861O1SC!%k\-C!%k\~!%k\J!$y\'!0&o%0O2SCIO3SC!$tl&SCK!#;,F!+D-+!u{$L!$%u2!%l]G!%lR0f1!t^&MO2SC!-fL&1!t0$!$:4212:Q!%lS4CFQC!%lSgCIQ3xQCL!#pHBCF!#pH<!/n#$!$CV-!%lN_CK!#9pG!%lN,CN!#5]3!%lN~!%lNCCJ!%lN$C!%lNfCM!%lNN!%iu/1!%iu21!%iu$CPO!#S9H61!#R`%Q!#Qs%CPO2SCR!#RU%Q!#R1+61!%h,+CSQAbQCQQCR!sJ3AcO2SCT!$,a$CQ!$,aKCPQCT!#Q~b61!zi$!%fO$1!%fO&Q!%eQ/CS!$,ak!%cv~!%cv+CJ!#H6SC!%cv5!%bXW!-E@$0O2SCU!#Br0U!%bb+!%bJ6Q!%b3l!s+$!%b+Zs!u4&V!#V1%!s9$!#7+,!{L$!#;=8CV!$&0'5}!/t6%!$+<>e!#=a6f!#=a=fO3SCW!#=a+W!#=a5ge!'ZG;g03[a!t$/!'S8$!t'$O2SCXQ?LQ2>QCXQ?N!s/'Q!s/'S!s/'U!s/'X!s/'[!s/'^!s/'a!s/'c!s/'fQ2EQCX!#TO:SCYO4SCZeQCZg03]0p,2fxQ1ig03^BSC[Q2!0,v4oO1SC\!+e\,C]Q2>Q2<Q2GQ2EQ2<O1O3SC!te$1?Q=^O1Q8PQ=^Q7_!'FO%!s<1h!s<8q!s<8s!s<8u!s<8y!s<787!&ym$!s<&!v93SC_Q=`Q>~QCYp+04PQ!'I,I?~Q!'Hy-MO!'Hy&>!'Hy1SC`Q7<!&OtMO4Q7>Q22!0fO%NQ25g03_WQ7cQ26O1SC!xg$=^Q7B!#g@%!s4+!%L7&!s9&=X!sB,4s!sP/4t!s40u!s40v!s40w!s4,Z!s=,6!sg-eQ7aQ4Q!w2%7gO2SCb!sB-~Q7c!#eD%c!wi%!x^$!s/&83!sQ-sQ=\O2SCd!t7,7H!t\/7I!s40J!s40K!s40L!u},Y!s='p!tC'!tU'=!uI'=[!sa-R!sa,\!s=-T!t-0U!s40V!s40W!s40XO1Q2E!z>%3!s$aQ2>g03`fSCeg03b2SCfQ!0;#+!09r&Q2>QCeQCf!04a+Cb!s=/!'H~$!#mK&7y!sB0!08J&Cd!sY3!#ms%!s^+!t>5!09/+!x<$CcO2!sk3I!sfN7g!sf%EQCe!v[5SCgQC!wg$>qQ!'bV'!'bE'!'b4'!'a{'!'aj'!'aY'!'aH'!'a7'!'`~'!'`m'>|Q!'S>5LQ12Q=d!#5i$h!'SK<!sB8]!s=84s!s=9t!s=9u!s=9v!s=9w!s=9x!s=86!tA97C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=%!'i-:!s$cQ2>Q?IQ?K!s/&7}!s8'P!s/&80!s/'4!sA'W!s/'Z!s/']!s/'`!sS4eQ2EQ?I!#350SCi!tR1!#Br$?IO2SCjQ!'Vh$!sm%7}!v4%!s=280!s=57}!s=&EQCj!t?'QCi!t/&!s%%=^Q1YO2SCkQ4|O2SClQ=^O2SCmQ59Q!s4$!s/$kQ4|Q59!sV%!#7_$O4!,<J%7!tJ&!sY@7w!sY&!$rT'!#8#'!s^AZQ4MO4!/,+$7u!sYHpQ2AO4!#\k$7s!sYJ!tl$!t4%q!tgJ5}!t4+h!sYJ60!sY+_!wb&m!#9239SCnQ=?Q42Q55g03c>SCoQ3j!,=T$2SCp!t'$!s9+Q!sU$O4SCq!#h`$Cpg03dMQ1iQC[QC]Q43QC^QC_g03eTQ22!#E,%!&8\$C`O2QCYO5Q!,>_&8QCqO3dQ44g03ffSCrQ16f0O1Q16f1O!/X`$yQ16f2O1f1f0!,B<'5=f3f2O2!s/%1O2O3SCs!#j4&!sI'!+{4$!s/$0O2!sc&6f3O1!sA$!1'D%SCtQCs!sB&4O1!t$$!sB&g03gD!2/O%3f0n20!#Lu&12!s-%0i2e2b!#OW$ei2f2b!#mt$f!s+$bSCuQ!uM4CtpB112e!s+$f!s+$bSCvf0Q1<Q24Q5OQ22O1SCw!&<m&!#lq'!#i9$Q24!uO$Q1<QCwO2O3d!$-[%?f4f3!u#&L!1/],Gg03ghSCx!'kg%Q!'kgPAUQ!#I`-N!#Ca$1Yf?!'k[@N!#I_'N!#I_'N!#I_'NO!'ox'Cyg03i3QCnO1SCz!xY%GQ2;!#R_%!5_q$3j=g03kKQ=`g03lYO2QCzO2O2Q2GO3SC{!vC$=Q2I!xj%SC|!,B5%!3P,5!v3%mbSC}!#Qb%OQCyQCnO4!12y4!3R$%4!3R$%!s@&f0!,<k%!u5$nl!u5&~O2O1g0404SD0QCy!s_$g041A!sG%D1O3!sn$!#T^$!#V,%4O!14V-GQ!wr+R!'p[SA!$hF,!w~/O!w~+@!w~AO!w~+O!w~+O!w~+O!w~,D2Q!wt0!wI+!w@+T!w@8Q!w;+PQD2!w;:!4F]%4P!w;9D2Q!w1%QD0QD2!ss&!vz9!18PI!1vl%4!1vl$SD3!18ST!1vo'4!1voB4V!zb$D4O!1OgI!y,1T!y,QC7!xy0Q!xy+B!xyAQ!xy+Q!xy+Q!xy+Q!xy-5!xy=!uZ3!xp0RQD5!xp/D3!xY55!xY/5!s\&!xY3!v=0U!|DTD!|D:R!vI+C!vIAR!vI+R!vI+R!vI+R!vI-6QCz!$Dk$!vI1!y1+W!|DBSQD6!|D:!3]?%4S!|D11!vi'6!vi/6!ss&!vi1!|<J!1xK%4!1xK$SD7!|<U!1xN'4!1xNB4!3Wt$D8!|<J!xw+W!xwTF!xw:T!xw+E!xwAT!xw+T!xw+T!xw+T!xw+QCzf3!xt6If6f1O2Q!uc3!xq0V!uV&X!uVTG!uV:U!uV+F!uVAU!uV+U!uV+U!uV+U!{O-9!~707!zL+4!zL'9!zL/!xw$V!zL5!v=4!/we$!y-%[!|9BW!vF&Y!+CjQ!0u60V!v:+G!v:A!4P~'!s0%b!s0'!v:%V!v:-:!}w:Y!|e&W!}w15!vQ':!vQ/:!sP%!vQ0!}uJ!1|K%4!1|K$SD;!}uU!1|N'4Y!}uC!5RTO!x\19!x\-]!x\BZ!x\&\!{|TK!{|:Y!xh+J!xhAY!xh+Y!xh+Y!xh+Y!xh-<!{|0;!xQ+8!xQ'<!xQ/<!uN%!xQ2!uj-[!uj&]!ujTL!uj:Z!uj+K!ujAZ!uj+Z!uj+Z!uj+Z!uj-=!{T:!4Ua%4[!{T19!v%'=!v%/=!sP%!v%-!{RJ!1~b%4!1~b$SD>!{RU!1~e'4!1~eB4!1~eN!x4+]!x4&_!x4TN!x4:\!x4+M!x4A!3J&'!s0%b!s0'!x4%\!#:N,!zu->!wr+<Q!,g9-`!#PiQ;!u&0]!u&+N!u&A!3G|'!s0%b!s0'!u&%]!z8-?!yX/?p!xt$!yX0!yC3!4Ux%4!4Ux$SD@!u`+=Q5O!#t/$DAg042JSDBQ!s%7!se%AGg043RSDCQ4tQ1V!''^-O2O3Q!,sT$!&A=$OO2SDD!%$o%QDC!$\~+IO2SDEO3QAGQ!sq/M!sl0D!#F>,O1Q!sW7W!sW4M!t;3!v~+^!v~+^!v~+^!v~+^O!/bF&P!$BI,DFO6SDG!uQ1!$]O$DG!$c8'!uW,]!uq$pQ4Q!tFP]QDGO6O2!vk2C!uc+!vO$H!xP+SDI!$0]+!z{%!xA2!z{+a!z{QDF!z{0^!z{+O!z{A!u[D!z{+JQCa!z{+!t3$_QCg!z{>b!z{&`!z{&K!u`+>QDAQ!zn>`!yE0P!v|1SDL!zl0PO2SD!%0]$SDN!z-7P!z_&SDO!z1,!%[^/SDP!s]8!ze$SDQ!s]0!zh$SDR!zk8_!vn+_!vn+_!vn+_!zk+Q!tM-6SDSO2SDT!zk6S!zk1SDU!zn<!tIF]QDS!zn3SDV!zq&!zf,!#8~$ef0O1QDI!1`Y%DN!yv$!xU3!3Ua%4!3Ua$SDW!xU+?!xUBa!w50Q!xU3X!%61&!w`4Q!x?+Y!#4i1QO2SDZ!xI1[!sg8!xI&\!xI,Z!xI+]!xI8!3Rz'!s0%b!s0'!v~%`!xI%CDO6SD^O2SD_!x=6^!$j5&D`!zp&a!#40=!t@F]QD^!x@5b!x@60!1e/$DMQ:<QDM!'zV$!#42$!}PH!}+$DM!wV/OO3Q!|H/QO3QDRQ!{/$DUQ!yo6!ya'a!ya8!2;[%4b!#B`0@!y^Bb!xJ0R!#:x762fRO2SDc!yf7R!#:`3c!#:`@R!#:`3c!#:`>!3V/'!s0%b!s0'!x6%a!~s+S!~s1d!t/&!{k%!y::!t&F]QDd!#:D9!y77`!y7$`!y7/!~2HX!y7$Z!vN/YO3Q!}6/\O3QD]Q!|%'D`O1Q!zk6QCuQ!#nD'7QDA!#n<&6!#n<27!#n<'DAO!#n<-!#G/%!6Nu$26Q23g044O!s4%O2dO3QDAO3Q6<Q1=QDA!sS$!zN3f!zN&d!#51%e!u}+Bf0!zP?d!yD0T!zP;TO2SDf!yw7T!zP4f!zPAT!zP+SDg!sZ-!#5$%h!zV8c!yR+c!yR+c!yR+c!zV+!&+O,SDiO6SDj!ti-!#51%j!-Wu&!zj=!t>F]QDj!zjDi2g1b!zo$gf1Q27f0!zi+!x+-!4p<%4c!#3T0A!yi$!x&=c!vv0S!x&;SO2SDk!wQ7S!x&4k!x&AS!#3T3k!#3T>b!vd+b!vd+b!vd+b!w|+T!#3T0l!wy5l!wyE!t;F]QDl!wyD!#8G&j!#8G7!3d8%4!3d8$SDm!wt+C!wtBe!vh0U!wt;UO2SDn!wC7U!wt4n!wtAU!|x-o!sZ-!|x&p!wz-!#~'%!w:-f0!w9E!3b`'!s0%b!s0'!w9%dO!+pv&!#7wJ!$ha'cO1QDiO2SDqg0452!}LLDiO5!#8[+!#5\,!wc1gQ!#3n0Dq!z15q!#3+jq!z1K!vvP!vK,!s6$gfV!t1/SDrO6!{#8!2P+%4f!#3r0D!z|Bf!yp0V!z|;VO2SDs!zK7V!z|4s!z|AV!#3r3s!#3r5!u|+e!u|%W!u|1t!xF5t!xF;!0cA$!zfFg046GSDu!w`-DrO2SDvg047_!x3LDr!zk/!#3P;oQ!}a0!t:$!uK3r!zk<Dv!uLC+04d!#`aLg!x|$!w8%:g0494SDw!1g<W!zL$!sy,Q1V!x+/SDxQ6;f0Q6:OA!tmMh!zn&g!yb,DxO2O3g04:RSDy!t:%!s:$:g04<5SDz!u5\i!t<&h!zx0!&_l-D{!#6~$|Q!tI%gQD{O2SD}!|?&XO2SD~Q1V!$v?,XO2SE0Q1IQ!5V5$!$pi&1!$bF8!%+J$Vf1Q8_O4SE!$lyI@EQ!2I5-;M!-WLO!s+$D!td,!#Fj$1VQ9Cf2O2SE2Q!4D_$V!'D~$SE3O!-WG1!s+$Df0fZ!%wy5O!0@g<!%24$!'=N+Y!%6P28ZO3!1,p%!+Tm1SE4!$evN!$liD4Z!+3Y+!tk$5BQ3!/G;+SE5!%-N_!$u2%!'JA'E6!$v%B!0s;IY!xd&4[O3SE7!$u3,!$g>P!$tx%!'nj,0O!x\$8Q6!4uL$!$uZ&2f3O2SE!,/8%E9Q4_O!%%=4!y3+!y,1p+04c!#65$!4J9/!$lL&b!t3$!04k,!s9&6cO2SE:QE:O3eSE;OE!#3PLiQDBQD|Q5OQD~!#:?%g04=MSE<QD}g04?3SE!,0_$4@KSE>QD}O1QE0Q6h!$V_%O2O:Q!#5u]j!#<o+i!#3i/!2&P-E?!#<r0Y!#<>'SE@QE<!#4$%hQE?O2SEAQ!u'$QE>QEAO1!#4%0YO2!u4/SEB!t<&MO2SEC!#78V!u:$E@!u5,EC!t~$DyQEB!s3%:Q!#7&]k!#@6/j!vE0!#_F,SED!vE1ZO2SEE!#?`6!#_E$SEFO2O3SEG!ty$!ve'iQEDO2SEH!ve-H!ve3!t&$I!vh/QEFO2SEJQ1VQEE!te/K!s9$!'Nm-EL!#8JJ!#8:JB8!#8:/!&wI%M!099%!#8EfE!&&V-!#8H%QE3!#?`0!#8L7\!#8LP!#7hO!#6}D!#6PD!%,SK9B!'&%$EM!$wCGEMQ51Q!#6z\!#6a3QE!1~j-E!/pN%EN!#6hD\!#6h0ep+04f!#6h1!#6;P!}K$EGQ5OQEK!|r'E<QEJ!|E-JO1QEL!#6+ll!#K{2k!~50[!v</O!~k1[O2SEP!~k7[!~k&Q!sW-EP!#L%3SER!#3&$!#30+jQEOO2SES!ui-S!#302!tG$T!#300QO2SEU!s\-U!s\%E!#Xv,!#7L0V!tx&WO2SEW!#7LV!vZ$ER!#7L,W!#7L'V!s3%!#7L_mQ!#Pb4l!w/0\!we/X!we1\O2SEY!we7\!we&Z!we/Y!we4!sZ3!vG$[!#8-$\!w|+!x&,kQEXO2SE]!wL-]!x&3!td$^!x&1ZO2SE_!s\-_!x&&^!x&9QE!xp$`!u-'!uC$a!sX'!s4$b!#RC+k!#RC$]!vI/cO2SEd!6d5$!#8|id!#8|84>!#8|nM!#8w1M!#8r=^!#8r~!#8r~!#8r54>O3SEe!#8rHe!#8rv!yl$!,]S%Ef!#8mD^!#8m0gp+04h!#8m1!&2{$6b!0S-/kO1QEcO3SEg!/de$Eh!xu,6bf\!s<$!0zv+g04B0SEi!u4&6bf[O1Q6bQEgO1Q1`Q1`Q!sD+1Y!t{%Q6b!sP$QE!01S'!sC,!sI+O2!#PR>!/YF'8Z!%_s%!#PG1!#PDj3!/zE1E!&[I+Ej!#N9PyQ1Yf0!%ou,1f!$;F0!x/+!wZ0m!#3I$_!#3I-kO3f]f\!|`1O!%fB&1`O2O8!wM$h!s3$g04BM!wZ$O!2U^'bf[Q6c!%O\$Ed!2V\$3e!#>qNmQDBQE\Q5OQEa!#`s0E!#yV$E<QE`!#6Y,`O1QEbQ6hf[!#>}&g04Cb!#:C[n!#:C1!#:F%m!#94/!#6{/l!#:F0]O2SEm!#9j6]!},&n!#:F-m!#:F@]!#:F%o!sZ2!#d3<l!xK%!'ZH-EpO2SEq!#;1$r!#;--!#;4+lQElO2SEs!v{-s!#;42!uR$t!#:Z0nO2SEu!s\-u!#;4%t!#;4:oO2SEv!sX-v!sX,M!sS$f\!#@d&wQ!#cg'E!#kT&SExg04E:SEyf\Q!#cl+!#ec&lO1QE!,j1%!uz,z!uA$!{l%!sM'f\O!2jQ-E{f0!{W&E!$pz%1Yf\QEqO3SE|eQE!+&w&!+0q$!6Z7%!sL$^!s:-3SE}eQE}!sS'Q!yo$!sS-`!s:-3SE~eQE~!+'F5!7Sf$2SF0O!5-4$IQ2rQF!5WF$!+\zf59!t-%1!%oi-F1!+'I<5;!tJ$!&d54!%p$;!#6d$!/i;4!1e/$!-bb$F2!sM<!#7<'9T!#`Z'O2SF!&+w&!s/,!'vI3!%kpI8d!04-/!s2;!&,C08_O!03r`8k!#8S/!%f:CP!%P[H!/?$:8k!#C=,!%e~V!xB0!{'%2!#9n,4Q!%ch1!#Cl&1Vf2!-$l$F4!1{V$!$=x&VQ!s8$Q1s!%dZ$!#:V,!#:\1!#D1$!s+$E!'HA35=!zP+fm!#5\'5=!#5\$o!#V{-p!&%R$iO6!#;&,!&%A~!u|%Ex!v#%p,1Sg04FZQEy!~j%!us$\!us%e!%^=^!2n%,=3!%\KF!2lv0!/J01!2;r$^f\O!1u|0!#Dr&f\O2Q1Hf\g04H2!uD&O2e!#D/,V!#D5,!#7:'!#DH1lO1QEpO3!#?C$3SF5!-fI$F!,;Q,!s8&7!z4+!t+&!t%/mO1!7+F$!#7n'F8!s^$!#E'+SF9!tk0F5!t14:QF9!#7V%F:O2QF7g04IK!sQ0O6!uS'pQ4QQF!#}j/!sn$g04JaQ!u8/!#AU,QE{Q4R!#AV%z!->~$3eOF!#AVLnQDBQErQ5OQEx!#x6'EzO!#u3$L9SF;QEwQEyQ!#hd&M[SF<!s:%O2!wy$O9SF=QE{O1O4O3O:g04PP!#Af[o!#Af4!#Ai%n!#@W/!#?v-F>!#Ai0^O2SF?!#A56!#R^%F@!sW-F?!#Ai@!+zU$SFA!sZ2!#Ai<mO1QEkO2SFB!sZ-!#?\$FB!#|E<u!z@,Q!sa$!#|T1SFCQF;!#BN8mQF>O2SFD!#A>+FD!#BN2!v7$E!#At/F@O2SFF!s\-F!s\%FE!#BN9FAO2SFG!sX-G!sX,!#BN%]!#BN%FH!yR+QF<Q!s5$O2f]QF=QF8!yH%SFI!%lj$!#Vl-!#4b>!%\zA68Q!%k#'!#4hD!|[%CUQCU!#V#&!3C[6!#^6N!{%$FC!$%J&g04R5SFJQ!u^$!#Jp%S_SFK!$cxE5!4`y%5!4`yY5!4`y'5!4`yB5!4`yIfMQFK!u$>!%T\%50!$2+0NQ!7l1'!u9R1!$f0'o!u9'!7l/-NO3!uF1IfP!$n$+54!uLA!#3u7!#3x%o!~f0!#R=-FL!#3x0_O2SFM!#3D6!0c]%FN!#3D-M!#3x@_!#3x%O!sZ2!#3x<n!#@,$`!#36-SFP!#4+4P!#4+DnO1Q!sa$!$1Z9SFQQ=A!xf5!6#Z%4o!xf1MQ27QFQ!xgW0!s^$9!tc&O:SFR!xk3MO3SFS!xn3O!xn-!6$-5SFTO2SFUO2f9Q=AQFRQFUg04T9!tgOFJ!#73;nQFLO2SFV!#5{,V!#732!yJ$W!#6Y0NO2SFX!s\-X!#6Y%W!#73:OO2SFY!sX-Y!sX,!#73%^!#73&Z!#730Z!#73$^QF=Q!#A:1nO1f^!#A:-O1SF[O4O3Q1IO2SF\!w^,f0!,2b&!#d~'!#6V%D!vB?oQ1V!zo3!#j9,F!#j93`O2SF!#j90!sh%!$]d$F!#j@,F!#j@%F!#j@:!s_%!$]\$F!#[F,F`!s_,!v\&_!v\'a!v\1a!v\%_!v\6o!xL$!v\2b!v\+QFJg04UPSFc!v9=!#UU%oO1!vA1d!t{+!sE+Vf0!sT,O2SFe!#r$/Ff!su2MO2SFgO2!um-f!um&e!vN9SFh!sj2WO2SFi!sj0h!sj,!vY%!sh$!#Ho,oO1Q2g!#WQ%!uO13O1SFj!wc&!sy%!vi+QFj!w&9QFj!w'1!xI%I!~M%0126!$FC$f^!zOB!vs-QFd!z62!vy1k!}41gO2SFl!sd-l!u{&!$Qk,SFm!s[1iO2SFn!s[-n!s[,!wb$o!z60p!z61p!z6+!yh0Q!yc5!yB6!u6/SFqO2SFrQ!xz2rO1Q!u%1SFsQ!x[2sO1Q!tv$Q6hf!8+R$!x%7!sC%!x,:!s`&!x1Ag04W7SFtQ1!#rS$D!ub9!#6v&!zd+n!|G3u!v'0n!xT9n!ww%v!vD/wO2SFx!t$2!wn$yO2SFz!wb'w!x2$v!xg/{!sn/|!#WL$!sk-!|S$}O2SF~!sk'|!sk'MO2SG0!#7e'SG1O2SG!w$1nO1f^QF[O4SG3O2!v5&!ss/!sh$!sk'1SG4O4SG5O2SG6!sp3!sL&!#8[8!si'!wr2SG7!wu$Q1IQ!wi%2o!wi$cQG2QG6QG3QG7!sA0!to%F~QG1QG5Q42!sV$~O!3H?%!}b+2o!wv'!uB%q!zR0SG8QFof0O4SG9!sI&!s9$!yk'4!~a+!s}:!sg%_O4QG9!sR+42!sG,!v\$f^!zO$!ut%f[O6!s1-O:!t&;!#8T,!}\$!s=40!#9'90!{s4!th1!xT$!tP0!#g8%IO2O:!#59,!~j5!#jp,FuO1Q!{J/O2Q!{2$G:!sK,G:O1Q!{#/O2Q!zj$G;!sK-;O1Q!zd-O2SG<!ud+QG<!z_+!~4&!tk3!|L+E>QFx!t@4SG=!tC$!t@-=!t@%G4!sz$!z>&O2SG>O3e!#83/G<!#67/!s5$!#@}$!#@W+Q!s]&!#:D,n!#:D-!#3L03f]O6Q!3qi$n!#zW$U!#Z-%DQ!#AI-O3eO=Q=AQFSQFTg04WU!#F1'!#L@$MQ2Fp+04lfEQ44O8!#F@$fGf1g04Xnf1Q2FQ2FQ44f0O5O2i2h2Hr!x{$!,L4$2!&&F+i2i4HDI!&:{$ii2j4HDI!#Qt$j!s:%!s2Gi2k3Hms!s3$k!s+4?!s8/i2l4__r!&-q$l!t]$ki2m4Hinv!s4$m!+tK$n211100001012!s/$0!%'F$?i2n3Hf!uF%n!sSEo2H!88j$o!sRC!#QY%!sL&0!sL-125000i2p1e!u-$pi2q4Hso!uJ%qi2r3Hfb!s3$ri2s3Hv!s3%si2t5Hpin!v9%ti2u4Hsc!v~%ui2v4Hsc!wB%vi2w3A2!#Vn$wi2x3A1!s3%xi2y3A1!#d-$yi2z3Hs!&3F$zi2{3Ec!vj%{i2|2R!s2%|i2}2E!s2%}i2~1!s1%~i302!0^`$30i313!0^}%31i322_HpB0132i333Cfc!s3$3!v+7!vR'212?i345C59!s5%3!$ra%!s2%i355C5888!s5$!uB$35i364C16!s:%6i374C17!uQ$37i383C96!s3$8i394Wlb!vW$39i3:3Ww!s3%:i3;3P26!to$;i3<3P24!s3$<!xP+0!x|:3=3P23!sS$=!yQD3>3P2!s3$3>!sSE?3P27!sS$?!sSE@3P22!sS$@!sSEA3P21!sS$A!sSEB2P!t#%B!x%?!sR%C2P8!sR$C!xUED3MZm!wF$Di3E1T!s1$Ei3F3MH!s>%F!s9'G3MP!s9%G!s9'H3MW!s9%H!s9'I3_H9!tL$Ii3J3HG!}\$3Ji3K3_H!tf%K!u:EL3_H!w=%L!sSEM3_H!yN%M!sSEN3_H5!sS$N!sSC!sF+!z6<O3_H!zc%O!sSEP3_H!zc%P!sSEQ3_H!x`%Q!sSER3_H!ya%R!uwES3_H!{e%S!sSC!sL$2!y\ET3Hfl!xp$Ti3U4RODP!s4$Ui3V4RODS!s4$V!s:%!s2%i3W3HIN!t0$Wi3X4HOUT!s4$X!ufEY5Hstrm!sU$Y!uhEZ3HPB!sS$Z!sSE[3HHD!sS$[!sSE\3HPV!sS$\!sSE]2HW!sR$]!sRE^2HS!sR$^!sRE_3Hsp!sS$_!sS=i3`2R!~&%`i3a2Ch!s2$ai3b2Cp!s2$bi3c2Cw!s2$ci3d3Hol!s}$di3e3Hao!s3$e!weEf4Eout!sT$f!sTEg3Ein!sS$g!ubEh2Lh!sR$h!sREi2L!v5%i!sREj2Lw!sR$j!{TEk4HGO!#6$$ki3l3HR!s3%li3m2HC!sm$!zZ%Pi3n2MF!s2$n!|{HQ!sLH!~DFo3HR!tY%o!sSC!wiC!sl$S!sLH2!x]Ep2Zs!sR$p!sxHa!v/Hb!sLHc!xJC!v{%i3q2MP!s2$q!w/Er2M!}`%r!tRH!#6rCi3s3Hpb!sS$s!syH2!syEt3Har!sS$t!sSEu3Hs!#DV$u!sS'1!{s<v4El!3DZ$3vi3w3Eh!s3%w!xxEx3Ew!sS%x!sS=i3y3HS!#;}$yi3z3HRZ!s3$z!t/E{2H!#8E${!u>+0!u>;|3H!#GC%|i3}3Hw!wH%}i3~4Hsn!tO%~i404Hsn!t0$40i414Hst!vw$41i423Hma!s3$2i433HRG!s3$3i443HDI!s3$4i451X!s1$!31P$ai462m1!s8$6i474reg!v4$47o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition break2_st (X : deflate_state) : deflate_state :=
  set_insert X (if ds_strstart X <? 2 then ds_strstart X else 2).

Definition break2_pc : word := if flush =? 4 then ((waddr! AddrP.f__tr_flush_block) : word) else ((waddr! (AddrP.f_deflate_slow + 0x67c)) : word).

Lemma break2_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> LOC m -> getr regs 9 = zw flush ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 63 <= ds_block_start X < 2 ^ 63 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x640)) : word) m s6p_rom) (mkst R break2_pc M s6p_rom)
    /\ DI m1 M (break2_st X)
    /\ TREGS R
    /\ (flush = 4 -> getr R 10 = zw S /\ getr R 11 = zw (fb_bufp X) /\ getr R 12 = zw (fb_len X) /\ getr R 13 = zw 1
                     /\ getr R 1 = ((waddr! (AddrP.f_deflate_slow + 0x6b4)) : word))
    /\ (flush <> 4 -> getr R 10 = zw (ds_strstart X))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG (L16 & L8) H9 Hstr Hbs. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6p_insert _ _ _ _ Hsc) as C5932.
  destruct (DeflSlow6_6p.bs_facts (ds_block_start X) Hbs) as (Hsx & Hw32 & Hbsu).
  pose proof (DeflSlow6_6p.len_fact (ds_strstart X) (ds_block_start X)) as Hlen.
  assert (RD152 : exists bs, rdn DPImg.psegs m (zw (S + 152)) 8 = Some bs /\ bytes_le_to_Z bs = ds_block_start X mod 2 ^ 64)
    by exact (cell_read_at DPImg.psegs m (S + 152) 8 _ _ C152 eq_refl).
  pose proof (wrap32_range' (ds_block_start X)) as Hw32r.
  unfold break2_pc, break2_st, DeflSlow6_6p.fb_bufp, DeflSlow6_6p.fb_len.
  apartF 0%nat 1%nat A01.
  Local Ltac b2_fin R Hms HDI HRG HR Hfr v :=
    clear_aparts; norm_sx Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KInsert];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split; [lazymatch goal with H : DeflSlow6_1p.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; st_close idtac|];
    split; [unfold TREGS; repeat split; reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_strstart X) 2) as [Hs2|Hs2]; destruct (Z.eqb_spec flush 4) as [Hf4|Hf4].
  - destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
    + run 30%nat [true; false; true] [RVal (EVar 35); RVal (EVar 36)] [(9, EVar 34%nat)]
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64)] [ds_strstart X; ds_block_start X mod 2 ^ 64] X.
      b2_fin R Hms HDI HRG HR Hfr (ds_strstart X).
    + run 30%nat [true; false; false] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (ELit 4294967295)] [(9, EVar 34%nat)]
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63)] [ds_strstart X; ds_block_start X mod 2 ^ 64; W] X.
      b2_fin R Hms HDI HRG HR Hfr (ds_strstart X).
  - run 12%nat [true; true] [RVal (EVar 35)] [(9, EVar 34%nat)] [(35%nat, 2 ^ 31)] [ds_strstart X] X.
    b2_fin R Hms HDI HRG HR Hfr (ds_strstart X).
  - destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
    + run 30%nat [false; false; true] [RVal (EVar 35); RVal (EVar 36)] [(9, EVar 34%nat)]
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64)] [ds_strstart X; ds_block_start X mod 2 ^ 64] X.
      b2_fin R Hms HDI HRG HR Hfr 2.
    + run 30%nat [false; false; false] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (ELit 4294967295)] [(9, EVar 34%nat)]
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63)] [ds_strstart X; ds_block_start X mod 2 ^ 64; W] X.
      b2_fin R Hms HDI HRG HR Hfr 2.
  - run 12%nat [false; true] [RVal (EVar 35)] [(9, EVar 34%nat)] [(35%nat, 2 ^ 31)] [ds_strstart X] X.
    b2_fin R Hms HDI HRG HR Hfr 2.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition fina_pc (X : deflate_state) : word := if ds_sym_next X =? 0 then ((waddr! (AddrP.f_deflate_slow + 0x808)) : word) else ((waddr! AddrP.f__tr_flush_block) : word).

Lemma fina_blk : forall regs m1 m X,
  DI m1 m X -> TREGS regs -> LOC m -> getr regs 10 = zw (ds_strstart X) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 63 <= ds_block_start X < 2 ^ 63 -> 0 <= ds_sym_next X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x67c)) : word) m s6p_rom) (mkst R (fina_pc X) m s6p_rom)
    /\ TREGS R
    /\ (ds_sym_next X <> 0 -> getr R 10 = zw S /\ getr R 11 = zw (fb_bufp X) /\ getr R 12 = zw (fb_len X) /\ getr R 13 = zw 0
                            /\ getr R 1 = ((waddr! (AddrP.f_deflate_slow + 0x778)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG (L16 & L8) Q10 Hstr Hbs Hsn. open_di HDI. open_tregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6p_sym_next _ _ _ _ Hsc) as C5900.
  destruct (DeflSlow6_6p.bs_facts (ds_block_start X) Hbs) as (Hsx & Hw32 & Hbsu).
  pose proof (DeflSlow6_6p.len_fact (ds_strstart X) (ds_block_start X)) as Hlen.
  assert (RD152 : exists bs, rdn DPImg.psegs m (zw (S + 152)) 8 = Some bs /\ bytes_le_to_Z bs = ds_block_start X mod 2 ^ 64)
    by exact (cell_read_at DPImg.psegs m (S + 152) 8 _ _ C152 eq_refl).
  pose proof (wrap32_range' (ds_block_start X)) as Hw32r.
  unfold fina_pc, DeflSlow6_6p.fb_bufp, DeflSlow6_6p.fb_len.
  Local Ltac fa_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|];
    split; [tregs_via HRG Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_sym_next X) 0) as [Hz|Hnz].
  - runTT 8%nat [true] [RVal (EVar 35)] [(10, EVar 36%nat)] [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31)] [ds_sym_next X; ds_strstart X] X.
    fa_fin R Hms HRG HR Hfr.
  - pose proof (sx32_u64_nz (ds_sym_next X) ltac:(lia)) as Hsxn.
    destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
    + runTT 30%nat [false; true] [RVal (EVar 35); RVal (EVar 37)] [(10, EVar 36%nat)]
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64)] [ds_sym_next X; ds_strstart X; ds_block_start X mod 2 ^ 64] X.
      fa_fin R Hms HRG HR Hfr.
    + runTT 30%nat [false; false] [RVal (EVar 35); RVal (EVar 37); RVal (EVar 38); RVal (ELit 4294967295)] [(10, EVar 36%nat)]
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 63)] [ds_sym_next X; ds_strstart X; ds_block_start X mod 2 ^ 64; W] X.
      fa_fin R Hms HRG HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma b84_blk : forall regs m,
  TREGS regs ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x808)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_slow + 0x80c)) : word) m s6p_rom)
    /\ TREGS R /\ getr R 10 = zw 1
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HH.
  intros regs m HRG. open_tregs HRG. open_min.
  runTT 3%nat NoDirs NoReads NoPins NoBounds (@nil Z) ds.
  exists R. split; [exact Hms|]. split; [tregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
