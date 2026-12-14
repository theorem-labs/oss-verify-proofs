(*                   (zlib 1.4): the P twin of flush's 1.4             (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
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
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6_2p () := KReplay.lz_vm "#$w[C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P9DeflKit6p2DI!suj6Apip8DEFL_K6p!s{e8!s{$_1p4FR64!wB25Logic2eq00C8!w:[PropExec4getrK!xnD!z'>1Z!y|/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!t5_8DSLayout6p_strmC!{Tx9ds!{O$us!xb9or!}@/!wP60!wn@1C!s|73not!uEy;cs_avail_in!t0y7!vO$rm!vM83and00!y%<2le!sB>t!ya=pow!uDy<!vN+ou!wYz:ds_pending!t/zcs_next_in!v`=add!}C`Z!}C&5zp_in!sq_7BitsLib2BR!#7]`2DP5DPImg5psegs!#:FoFd!vi=mul!x7y>ds_lit_bufsize!uGpRZ!#6>|wind!}W{7ds_prev!t+}head!v:~_!x9`!#4k@ds_hash!t1$!#@A9x00I!#@AZ6CatSim6msteps!#A2gmkst!{>e6Segs6p7s6p_ro!#>Xy>set_last_flush!u+e!#E9'5HREGS!#IV;4bool00!#6b^9!#C%$Tac6reg_inK!t;<list!#D}3!sF31K!t{A2!#8_f6BR_out!#Dbg;dsl_scalars!swh:dsl_arrays!z,l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#C+&_bufK!#T'B2!v'f5cell!x`i8p!#<t%!u/<3na!~F?!sE$1!{Al6ZIface7arr_len!s~xget!#Pnjprev!srkhea!#H9h;z!#4ri!sw'9zsl_inpu!#<qe<DeflBlkApi6p8zsl_outA!#F1n6RZmisc!syo3CST!uqr5rod!#\nf!ts-GDo!|>s3arr!#A\x8cs!yi&!#MF:6of_natC!#6P;length!tmy:cs_out_rev!#Z$76eq_ind!x-o<region_fact!}ni6zp!#WE_!ts69dsh!#FVj!s|,8!#=t$_iI!#b|<0C4!y?&9micromega;ZifyClasses;rew_iff!wy7Peano2lt!siB5mkrelI!#;1?!#];34Znat5Nat2Z6inj_lt!#e972eq01I!tN5:ZM!tY,!sw$!vj$!#l5=!#H$$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#MCA1!sxA=!sx0C!xo<4find!#6T;3fs!#6q,5Lists7ListDef3nth!x;=prod!#rTf!#;m/3ZRFK!tAA1!uB=snd!#o:@;bv_unsigne!#7rj6Apip4dp_S!swo7d!#o3a!sz65dp!#l\^!sx:za!#EJip_zalloc!totf!toh8zp_zfre!#eEe!#[#'9frame_img!#AL<eq_dec!}=26Specif7sum!#[K$!#9z8or!#Z03!s@,2!v5h<zsl!#ml$!#UOh4cell!thm!#u:'!#N#k!#pPB7add_0_r!t@h=!u:,outC;!z8_2DP2Zd4DS6p<ds6!#Wm'!s|l?!s|$!#d8e!#Hx?=ds!t2/!z0e<cell_read_a!#Kd=modulo!#iQd3rdn!#[|C1!$3w:?!s<26BvBase=bytes_le_to_Z!#Qqrzrh_O!#Ivoapart_ij!x,_:FillWinMem5!sv$!umr:zr_!#Na$s!#Oy78!#Oy$_rK!#Au96Forall02I!zc_!#kh$8sidecond!#l^`!st+c_deno!#7W_!#mR+3mkE!#Bs<app!t5i6NoVa!#d6`!ss,2F!#pGi3F0'K!xOo1K!$?S?5Instr;branch_!sX$5!tN_!$6d,4e!#MH$!sto2!v:p5!v:T1!#S>?2!#RxE8!sJF6!#Q?D2!#Q?H!#QfI3C!wki2ed!v?@3!uOE3!#;z;9mod_small!#Z#A9and_morph!sOB6eq_iff!#768!#[S$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#\QDapp!#\2=9is_nonne!#Iy<>pow_po!sND:pow!sJ&K!#V8?!#\g/!zVE5Psatz!{J8!sO82!tLN1!|kF5!sJF!zfF7!smF7!#bo75False!#M{-!#>#81!#=1e9scs!#=2n=!tj%_of_rev!#Os73and!u2a!t=,7pins_okI!#9:n0!xKE4!}>69SatDivModCZ_mod!|&&!|UC=mod!|}$bound!#6fjvv!w#i8vb_go!#A=k8f!sup7rg!su$!#Fpe6!#HJ$00K!srm!}Wg7flat_ok!sqf6sok_ok!#ORJ>Riscv!sE+8store!tXb!x%,>symex_!s{'!#5_2!#pa%e!#owEe!#;ZA7!#qp%!#Sr<to_na!#5Wi8!zQ&!{Hj;!vE&!~z$!#a@l3dfC!{Of9sym!$_6%!#I=p<!~0gsentry!~0i!sr&1I!vSp!#Scf3run!z&j!uZ$!ti%!$[b=N00!#o\@5bv_eq!#5Rfregs!#5Rj_reg!#9mjchang!$>,`!st-sr_pi!$AY`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#F#d!vF+_log!#e3[7CatExec6wbytes!#dkRZ_to_le_!sc%!#7{l@DI_s!$OB-!$+X9x!$f=98eq_tra!zHh6s!$@Wc!|0,:!$OS$_sub!#O{J4!#I:=3Pol!$nFA3!#[?S2".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6p ROM SSAFE.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p FR64 := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p FR64).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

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
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6p in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  pose proof HRG as (P8 & P2 & P9 & P20).

Local Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Local Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold FR64; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Local Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6p.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold FR64; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* [comment removed for export] *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Local Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Local Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Local Ltac st_close extra := dsred; st_peel extra.

(* [comment removed for export] *)
Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : forall x : reg, reg_in x _ = true -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
(* [comment removed for export] *)
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* [comment removed for export] *)
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.


(* [comment removed for export] *)
Lemma zext32_small : forall a, 0 <= a < 2 ^ 32 -> (a * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = a.
Proof using .
  intros a Ha. rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma pro_b : forall regs m1 m X,
  DI m1 m X ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status X) ->
  (flush = 0 \/ flush = 3 \/ flush = 4) -> (flush <> 4 -> ds_status X <> 666) -> (cs_avail_in (ds_strm X) = 0 -> flush = 4) ->
  0 <= ds_status X < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> 0 < cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_pending X < 2 ^ 63 ->
  0 <= cs_next_in (ds_strm X) -> INP + cs_next_in (ds_strm X) < 2 ^ 63 ->
  (cs_avail_in (ds_strm X) <> 0 -> 0 < INP) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x70)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xe4)) : word) M s6p_rom)
    /\ DI m1 M (set_last_flush X flush)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS R /\ getr R 12 = zw (ds_pending X) /\ getr R 13 = zw (ds_status X)
    /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 14 = zw (cs_avail_in (ds_strm X))
    /\ (forall r : reg, reg_in r [9; 12; 14; 15; 22]%bv = false -> getr R r = getr regs r).
Proof using HL HP.
  ltac2:(KReplay.run1z (kr_t_Defl6_2p ()) [] "#78mp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003ng005TS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Cg0088S1Df2f1f0O<g009HS1E!tJ%9bS1Ff4g00:iS1GQ!uQ$;LS1H!tY$S1Ig00;jS1Jg00<FS1KQ15Q1IO2dO3O2g00<iS1Lp,1SO1O3Q!s~$Q1Ff5Q!st$Q1H!v0/MQ1JQ!sj&M!sj&Q1Lg00>3S1N!u/$!sY$!vH$OO2S1PO1S1Q!t%/6!t%1!wX$RO1S1S!t+-S!t+1PS1Tp,1p!tU%U!su/7!su-1!su&VO1S1W!su-W!su,p,5flush!uf18!sl12!s+$!ul&XO1S1YO1S1Z!sy-Z!tp0?\S1[f5O1O1O3g00A<S1\Q1Eg00AVS1]!tD'g00B4S1^O3S1_Q!sI$Q!sD,!tM'!tG&`O3S1a!sI6!zX$bO3S1cO2!x5$BRS1dQ1cO1S1eQ1d!s[%Q1[f8O1!w1'!uO+!s/%!w;$f!u%$!s$&S1gO3O1!zv%!si%g00BkS1hg00DMS1if!{H$Q1^O3Q1c!sP%g00EkS1jg00FFS1kQ1^Q1[f9O1!tj$FbS1l!s7&g00G>S1mQ1M!uc'!s%+!ul&nO1S1oO1S1pO1S1qO2S1rO2O2Q1jQ!t'&hQ1if:!sV%sO2Q1lQ1sQ!sM-lQ1^g00G[S1tQ1if;!sR%u!sR&uQ!sy2g00I>S1vf<O1!sJ&!s2$Q!ty0!t_$wO1S1xO2S1y!si%!sf&J_S1zQ1if=!vk$2Q1lg00L@S1{g00L]S1|!~B$O1Q!sN%>!sN'yO2!wy-!uR$?!w++O1!uD%Q!se+O2S1}!w@%f?Q!#3TGQ1CQ1DfBfAf@O<Q!wq$MhS1~g00NoS20!y9'2!y?12!wh1!yQ+2Q!{|$21O1S22!yY023!s5/!s9%4!t,7!s/$23O1S25!sW36!t^9!sO57g00P<!ul=O6S28!v91g00QKS29g00QhS2:!sV$O1Q1bO2S2;fBfAO;!vA%SMS2<!v}MCfBg00T\S2=fA!{R$V<S2>!s2&WZS2?fAO1Q1ifAO1O?!z<$!|s&Y8S2@!sD$2@!t`&O3!sG/ZXS2A!sG%A!sG-!yJ$2:!s?%!uB'O3O2!~w&\;S2BQ1=Q1=Q2BQ1A!s%$jg00\US2CQ20g00]^S2Dp,2fxfGQ1GQ1;!wF-!xi2!#3K12Q1o!wU,E!wf1!s='FQ1JO3S2GfEg00^eS2HO5Q!tA'1!tA42!t241Q!t&;I!t&&Jf0Q2HO5S2K!vW&!|#NFf0g00`6S2LfD!#8p'2!|9'a[S2M!sh,!sE%!sf$f1O5S2N!wo'<Q1F!uF&5Q1HQ2!}|$!tn$OO2S2PQ1LQ1vfD!u4$3!s]9Z!sX&QO2S2R!sX$[!sXAS!sX&SO2Q1UO3S2T!sO9W!sO&U!#;Q3S2V!u;;12Q1nO1S2W!uC+XO2S2Y!ti$hQ1i!tl&!tn$6Q15O1S2Z!#;D$blS2[g00cLS2\!w+$dYS2]Q2Z!#<`07O1S2^O1S2_!t2&`Q!sM%2O!s/'XQ!s_3o!t`&!s?42Q1VO!wC,ag00e9S2bQ2Z!|,$!s$&S2c!|4$eYS2dO3S2e!ux,3f1O2S2fQ1FfIf1O2O3!#6s$i201rpB1120!|u%!s$,i211MpB0121O2i221R!s3$2O2f0Q1~Q20Q24Q26Q27Q!#4F2Q2;fDfCO;Q1jQ!#3}NFfEQ2=fDO1Q2>!s,%?!s,$!w_&!#3n+Q2@!sF%!#3i5Q2A!sB%!#3d6D!#3d6!tvSGfFQ2=fE!tv%!s,$?!s,$1ifE!tv4E!tv>E!tv;E!tv5Q!#5U6Q2C!wR$!#40%KQ2GfIQ!#4D$!#3EUJf0Q2LfH!#3@1Q!~w/!~Z+H!~$3!~B+!s@-!}w%!}J/!|}/H!|}+2ZQ!zr+!zi%M!zi/!zd9!z_'!zZ-!x6OIfHQ2=fG!x6%!s,$?!s,$1ifG!x64H!x6>H!x6;H!x66!s{/I!s{>I!s{;I!s{3!y1GOQ2GfM!y1]N!y1%L!y1HL!y1<L!y1KL!y1>Q!y1X!w;+K!w;>L!w;;L!w;4!s]/M!s];M!s]1!wpGSQ2GfQ!wp]R!wp%P!wpHP!wp<P!wpKP!wp>U!wp_AfO!vu;P!vu1g00f9!#:3CRfQf=!#AA&gDS2g!sY/fR!sR'fQO8!sK%hUS2hQ20!sB%fQO4!s>%ieS2ifQO1!s5%kBS2j!sM'p!sM,lQS2k!tY+fR!vl$g00m^S2l!sz%g00nhS2m!w/&lfRg0106S2np,1pO1Q2;O3Q1<!#Mn&@!sr&0O1g011IS2oQ1?O1S2pO3O1S2q!sP+fTf1O1Q!s?%!#>0&31x!wM$3!wK1!tK$!v,1S!v,+R!v,$Q!v$%!s=$fR!uY$Q2ifR!u{$Q!uv%!sV'!sC%!uq-S!uV+!sf$Q!ug-SQ!ub4!u;/U!u;4!u65!|dGXQ2GfV!|d]W!|d%U!|dHU!|d<U!|dKU!|d>Z!#;aX!xN1U!xN+T!xN/V!xN$U!xN+U!xN/V!sV$U!xN5V!x=+V!xN3V!xNAX!xNG!tl+W!tl$V!tl+V!tl/W!tl$V!tl5W!t[+W!tl3W!tlAY!tlD!z:G\Q2GfZ!z:][!z:%Y!z:HY!z:<Y!z:KY!z:>^!z:Y!x+$Y!x+$X!x++Y!x+/Z!x+$Y!x+5Z!ws+Z!x+3Z!x+A\!x+E!tW%Z!tW/[!tW$Z!tW5[!tF+[!tW3[!tWA]!tWB!y[G`Q2Gf^!y[]_!y[%]!y[H]!y[<]!y[K]!y[>b!y[Yif\!wo/^!wo$]!wo5^!w^+^!wo3^!woA`!woC!tK+_!tK$^!tK5_!t:+_!tK3_!tKAa!tK@!y:GdQ2Gfb!y:]c!y:%a!y:Ha!y:<a!y:Ka!y:>f!y:Y!wc$a!wc$`!wc5b!wR+b!wc3b!wcAd!wcA!t62c!s}+c!t63c!t6Ae!t6>!xqGhQ2Gff!xq]g!xq%e!xqHe!xq<e!xqKe!xq>j!xqY!wN-e!w=+f!wN3f!wNAh!wN?!sh%g!sy3g!syAi!sy<!xGGlQ2Gfj!xG]k!xG%i!xGHi!xG<i!xGKi!xG>n!xGYlfi!w93j!w9Al!w9=!sf%k!sfAm!sf:!wwGpQ2Gfn!ww]o!ww%m!wwHm!ww<m!wwKm!ww>r!ww[m!v~Ap!v~:fV!#`XOpfoQ2=fnO1Q2>!s,%?!s,$1ifn!#`X%g011kS2rQ20fpg0134S2s!ti&1HQ13O1g014BS2tg014aS2u!s8$5@S2vQ1]Q2=fo!#~H$16XS2w!s:/O7!vx$!t'+80S2x!t''MQ2t!s%$uO1O1S2yQ!sw&>!sc%Q!sr&>!sr99<S2z!sr-!se+?!se1?!se-g01:HS2{!sj$Q!$,J&!v[&1SQ1i!sS$6!sQ%;YS2|!sQ$!sH$!sD'!#Wl$1<hS2}!sA23!sA%>@S2~!wmMqf!sg+<g01?SS30!sK$!vf&!uy&!uA&!sQ'5!y|/!}/GuQ2Gfs!}/]t!}/%r!}/Hr!}/<r!}/Kr!}/>w!}/Y!yS$rQ!{G3!zD'!yX'=fq!yX/!s5&!z?/sQ!{-0!zy-r!zy1r!s`6!zt:!s`0?!s`0!zo$s!zo9r!zo&Q!zj%s!zO+r!zj&Q2}!s<2!wC%!z`Ntfs!sb'<Q!z[-r!z[%!s,$!u$$!sL'!z[1!us+t!vU<s!vU1s!vU3t!vU<!s`0?!s`0!vU$t!vU9s!vU1t!v?+s!vU-!s<1!vUTuft!sb'!vU0s!vU%!s,$!u$$!sL'5!~0QyQ2Gfw!~0]x!~0%v!~0Hv!~0<v!~0Kv!~0>{!~0^v!ym<u!ym1u!ym3w!ym<v!ym1v!ym3w!ym9v!ym1w!yW+v!ym-!s<1!ymTxfw!sb'!ym0v!ym%!s,$!u$$!sL'5!}B7x!uq<w!uq1w!uq3x!uq9w!uq1x!u[+w!uq-!s<1!uqTyfx!sb'!uq0w!uq%!s,$!u$$!sL'5!|^O}Q2Gf{!|^]|!|^%z!|^Hz!|^<z!|^Kz!|^=p+01@!|a^z!y4<y!y41y!y43{!y49z!y41{!xv+z!y4-!s<1!y4T|f{!sb'!y40z!y4%!s,$?!s,$!sL&5!{}0!u5$|!u59{!u51|!tw+{!u5-!s<1!u5T}f|!sb'!u50{!u5%!s,$?!s,$!sL&5!{ALp+01BQ2G!y,$!{G\p+01A!{J%~!{JH~!{J<~!{JK~!{JAD!{JY!xY$~!xY9}!xY0!vP$!xF+~!x\,!s?5!x_S!vm$!wX%!sh&!xe0~!xe%!s,$?!s,$!sL&5!zr-!tq'A!tX'!sv$!tt1!sB4!twWB!sp$!sk-!tz/!s:&Q2>!s0+?!s0'!sX,5!zkNF!zk&D!zk`E!zk$p+01C!znG!sO$!zq;!sC2!zt@!sR,!zw<H!zwY!x^'C!xB/B!x^1D!sB/C!x^ZE!wD%!sk,!x^3C!x^+C!x^+C!x^+C!x^+!te+E!te/D!teZ!vZ$E!sk-!te3D!te+D!te+D!te+D!te%!zCJJ!zC&H!zC`I!zC+G!zCKG!zC?G!zCNG!zCAL!zCY}!uC&!x=,F!x=ZI!v}%!t{,!x=3G!x=+G!x=+G!x=+G!x=&!tGUJ!tL$!sm&H!tG6H!tG+H!tG+H!tG+HO1O5!y\JN!y\&L!y\`M!y\+K!y\KK!y\?K!y\NK!y\AP!y\Y!wwQ!uq%!t_&J!ww$1jg01@cS31!sG$O1Q1j!sz&!s6+Q2kg01B8S32!t1@!u`-8!w5$!si%!v>%l!x,%!$i8'CO2S33Q1CO!#f82p+01N!#ui@!y}1L!y}+L!y}+L!y}+L!y}NR!y}&P!y}`Q!y}+O!y}KO!y}?O!y}NO!y}AT!y}U!sR%f0Q!y9%N!y92O!y9'Q!y4IN!y4'P!sd%!y4-OQ!y#=Q!#{jB!t`,P!t`RO!t`'Q!sd%!t`-P!t`>R!#wl>!z_1P!z_+P!z_+P!z_+P!z_NV!z_&T!z_`U!z_+S!z_KS!z_?S!z_NS!z_AX!z_]!xp,R!xpRR!xp'T!tp%!xp-S!xp>U!#}^B!tNKS!tN'U!tS$!tN/T!tN>V!#yx<!z>1T!z>+T!z>+T!z>+T!z>NZ!z>&X!z>`Y!z>+W!z>KW!z>?W!z>NW!z>A\!#5w]!x^LU!x^'W!x5$!x^/W!x^>Y!$#XA!w_%!sf=Z!$#X:!yD1X!yD+X!yD+X!yD+X!yDN^!yD&\!yD`]!yD+[!yDK[!yD?[!yDN[!yDA`!yD_!wv$Z!wv>]!wvI[!wv+[!wv+[!wv+[O1O5f0!sZ2\!sZ+\!sZ+\!sZ+\!xR$!v2&]!#wx'!tb$!#c@$9Q1M!$]?,2S34!w5,!sX+>!sX-!$]k7!#d>%!sM-A!sM2g01CHS35g01D\S36!tp&]O1O1Q!s5%!sW&1S37!t'/1{g01F;S38g01F[S39Q1]g01G;S3:!sm/O2O1S3;Q1t!s</S3<O2Q1{Q38Q!sa$Q!s\%!t<'O2S3=O1S3>!s_&!tU,?O2S3@!tZ&kQ1^Q!sr%kQ3>Q3;!y4/!|WJc!|W&a!|W`b!|W+`!|WK`!|W?`!|WN`!|WAe!#LmW!z]5_!y\$!zK=`!zKI`!zK9Q35Q!zA+!uH$Q!z23!yE3!uq+!y{$A!y{,!s<$S3BO2Q!yB2B!yB,A!yB0!uH8a!uHIa!uHFa!uHKa!uH,C!uH,!s<$S3D!uH5D!uH,C!{bTg!{b&e!{b`f!{b+d!{bKd!{b?d!{bNd!{bAi!{be!xx$c!xxId!xxFd!xxKd!xx,E!xx,!s<$S3F!xx5F!xx,E!{@>!tw$e!twFe!twKe!tw,G!tw,!s<$S3H!tw5H!tw,G!zoRk!zo&i!zo`j!zo+h!zoKh!zo?h!zoNh!zoAm!zoe!xO$g!xOFh!xOKh!xO,I!xO,!s<$S3J!xO5J!xO,I!zF2!tN/i!tNKi!tN,K!tN,!s<$S3L!tN5L!tN,K!yuPo!yu&m!yu`n!yu+l!yuKl!yu?l!yuNl!yu@21!yu[!w~/k!w~Kl!w~,M!w~,!s<$S3N!w~5N!w~,M!yL0!t/;m!t/,O!t/,!s<$S3P!t/5P!t/,O!y,M23!y,%21!y,_22!y,'20!y,J20!y,>!sC/!y,C!sR&!y,<5!#3|]!w_8o!w_'!w\,!s9&!wY2!sE'!tp&!we+!sx3!sF'!s&$2!sf61!sfB1!sf,!xdJ7!xd&5!xd`6!xd+4!xdK4!xd?4!xdN4!xdA9!xdY!w>13!w>B4!w>,g01H\S3Q!#:J,=!w#$!sg%]!$7A$!wA&!$L19f0!$K|'!v|$!t&$7i241z!tr$4frQ34fEO6!st,6!$M#<34!su0!tX$O7Q!tr0>!t7+!tr08!$Bs1!th,!sW$7!sq%!tc&o!#Dj+fB!tj/7!$Ca3!sN'!st06!tg7?!t6+!tg09!$:y1!tg,!sW$8!tg0l!#>b+f?!tg/8!$;g3A!tg2!tM,O7g01I8!{~C!{d%p,2ra!|3/,2HH!{w%!~4&C!sD$!yj$!sN&yO2S3RO2S3S!sN-^p,1SO2S3T!s5${p,1S!%M\6!s+/V!{y&!s$0S3UO!%W-$S3VO2S3W!t4'lQ1^!yT+!{L%1{!ye,34!s^&O2S3X!ti/!xE+!s[,x!s[7Y!s[1z!s[3!wJ'!#[\%!#CV'2!sj-Z!sj1n!sj3!$_p,!s[,[!s[0!%b='2S3\!s^&!s:'!vq02W!vS,]O2S3^!vV&_O2S3`!s{/g01JQS3a!xq$!t%%b!t%&!s;+Q3@O2S3c!te+d!tb-!%[7,3e!wR${!s;,!{k&37!v%0fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2Q1jQ3SQ3m!#8XI?!#8X%=!#8X_>!#8X'<!#8XJ<O!#8X=!sC-!#8XC!sR%!#8X;A!#8XW!va%1jQ3WQ3l!vjJC!vj&A!vj`B!vj+@!vjK@!vj?@!vjN@!vjAE!vjY!va$1jQ3XQ3k!vjJG!vj&E!vj`F!vj+D!vjKD!vj?D!vjND!vjAI!vjY!va$1jQ3YQ3j!vjJK!vj&I!vj`J!vj+H!vjKH!vj?H!vjNH!vjA!%RwX!va%1jQ3ZQ3i!vjJO!vj&M!vj`N!vj+L!vjKL!vj?L!vjNL!vjA!%PXX!va%1jQ3[Q3h!vjJS!vj&Q!vj`R!vj+P!vjKP!vj?P!vjNP!vjA!%ORX!va%1jQ3`Q3g!vjJW!vj&U!vj`V!vj+T!vjKT!vj?T!vjNT!vjAY!vjY!va$1jQ3dQ3f!vjJ[!vj&Y!vj`Z!vj+X!vjKX!vj?X!vjNX!vjA]!vjYdQ3fg01K]!#L|d!#LQ$!v4'S3nQ1k!s6'Q1H!&'s$3oO2S3pO2p+02B!%%uNp+02\!x9&=!wS$!$$G&!s0%?!s0'!vM%Z!%ca&!#P1'\!$y_D!t,$O1O2!#Sm/[!#R+%!ss2!$oJ8!si4>!si>!$fR8!si4?!si3{!si+!$^q6!sT'!$^t/2\!sI$!sE-!$WI+!sB5!zQ%!$J1O2]!t`&!sk+!$O&12!$,t'2!$,t'2!$,t'!sX$!%%{Rp+02a!~8&_!~8``!~8+^!~8K^!~8?^!~8N^!~8Ac!~8X!y}+^!{]I]!{]4]!zr6_!{]?^!{]4^!si9!{]=^!{]4^!{]6_!{]<^!{]4_!{A/^!{]1!sB4!{]W`!t`&!sk+!{]3^!{]+^!{]+^!{]+^O!%&}:!t'$!w6?_!w64_!w66`!w6?_!w64_!w66`!w6<_!w64`!vr/_!w61!sB4!w6Wa!t`&!sk+!w63_!w6+_!w6+_!w6+_O!%'^Rp+02e!#3k%c!#3k_d!#3k'b!#3kJb!#3k>b!#3kMb!#3k@g!#3k`b!zf?a!zf4a!zf6c!zf?b!zf4b!zf6c!zf<b!zf4c!zJ/b!zf1!sB4!zfWd!t`&!sk+!zf3b!zf+b!zf+b!zf+bO!%+W8!t%$!vI?c!vI4c!vI6d!vI<c!vI4d!v,/c!vI1!sB4!vIWe!t`&!sk+!vI3c!vI+c!vI+c!vI+cO!%,/Pp+02i!~/&g!~/`h!~/+f!~/Kf!~/?f!~/Nf!~/Ak!~/af!yy?e!yy4e!yy6g!yy<f!yy4g!y]/f!yy1!sB4!yyWh!t`&!sk+!yy3f!yy+f!yy+f!yy+fO!%,t6!t#$!u\<g!u\4h!u@/g!u\1!sB4!u\Wi!t`&!sk+!u\3g!u\+g!u\+g!u\+gO!%-CQ2m!|U&k!|U`l!|U+j!|UKj!|U?j!|UNj!|UAo!|UY!y4'j!y4<i!y44k!xp/j!y41!sB4!y4Wl!wp%!sk,!y43j!y4+j!y4+j!y4+jO!%-j72l!tj/k!u-1!sB4!u-Wm!sp$!sk-!u-3k!u-+k!u-+k!u-+kO!%-jO31!{:&o!{:_30!{:+n!{:Kn!{:?n!{:Nn!{:@33!{:Y!x^'n!xB/m!x^1o!sB/n!x^Y3!t4$o!sk-!x^3n!x^+n!x^+n!x^+nO!%-j2!sd$!te+o!teZ1!sp$!sk-!te3o!te+o!te+o!te+!%['%!zCJ5!zC%33!zC`4!zC'32!zCJ32!zC>!sC/!zCC!sR&!zC<7!zCY}!uC&!x=+31!x=Z4!v}%!t{,!x=232!x='!s0%?!s0'!sX,!%-jW35!tL$!sm&3!tG63!tG+3!tG+3!tG+3!$jTL39!y\&7!y\`8!y\+6!y\K6!y\?6!y\N6!y\A;!y\Y!wwQ7!tW$!t_&5!%-j%!%$R$37O!%$R/!s6&!$qvK!uV$8!w'$!sd%!v4%l!w{%!$l>;39!%-SM!tb$!yf%7!yf+7!yf+7!yfN=!yf&;!yf`<!yf+:!yfK:!yf?:!yfN:!yfA?!yfU!sR%!%-S&39!y#2:!y#R9!y#';!sd%!y#-:!y#><!%-SK3;!t`R:!t`'<!sd%!t`-;!t`>=!%-SK!t`$!z_%;!z_+;!z_+;!z_NA!z_&?!z_`@!z_+>!z_K>!z_?>!z_N>!z_AC!z_]!xp,=!xpR=!xp'!w`$>!xp/>!xp>@!%-Si!v2$!tN$!s}$?!tN/?!tN>A!%-SI3?!z>+?!z>+?!z>+?!z>NE!z>&C!z>`D!z>+B!z>KB!z>?B!z>NB!z>AG!#5w]!x^L@!x^'B!x5$!x^/B!x^>D!%-SD3C!sf>E!%%[G3!%S0'3!%S0'3!%S0'3C!yDNI!yD&G!yD`H!yD+F!yDKF!yD?F!yDNF!yDAK!yD_!wv$E!wv>H!wvIF!wv+F!wv+F!wv+FO1O5g01M3S3q!w>C!$/'=!&-|&!s%%yO1S3rO1S3sO1S3tO1S3uQ1Jg01NHS3vg01NdS3wg01OOS3xQ3u!sa&3uO1S3!sf$zO!',q$H!'&]$3{Q1IO2S3|g01OgS3}g01PLS3~Q1]Q3xQ38Q1lg01PkS40Q3uQ3{g01QMS41!sH${O2S42Q3zQ1IQ!s:%!sw$43O<Q2bg01QgS44O1g01RSS45Q!s3&S3S46Q1]!s3%QS47!s3+oS48g01TSS49!s;'U>S4:g01U]S4;Q4;g01V=S4<g01V]S4=!%/c$WHS4>!tf,?g01WkS4@Q!s<%!th%AO4g01XRS4BO7g01Y2Q!t6&Q4<O2S4Cg01YTf0f2Q41Q2[g01ZFS4DO2S4EQ1E!s9&ff0f2O2Q4DO3dg01[R!t2$^f1O3O4S4Fi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q3|f0i287__arith!s<$8O4i297liafas!sO%9O>Q2l!yg%g01\1S4G!tH$]g01\NS4Hg01\jS4I!s<%O2S4JQ3ug01]JQ1C!zC%2sp!zH1O6S4Kg01^]S4L!s`%Q1^Q1^O4S4MO4S4NO3g01_=S4O!sF&4NO3!|U%1!$6k$!#bw%g01_ZS4PQ1;f0O2S4Q!z5%4QQ3^O2O2S4Rf4f1!'?9%2S4SO2i2:2Hx!}j$:!s+$!t#$4R!}V0K!}V1!sQ$!}V%!|w`3yQ1JQ3vQ3w!{\$yQ!|8/nO1S4T!yU&UQ3}Q!|-1Q40Q3yQ4T!{h&4TO!{y+!{n%!{\$Q!{d&Q!{_&Q!{Z&Q48!z@,:Q!{F$Q4<Q!{<$!zy&!sy$4@Q4AO4Q4BO7Q4CQ4F!yq%!ye%!y\&4Uf0!yQ'!yF4Q!yA'Q4HQ4J!u+$KQ!xM%VO3Q!xH,V!xH1!$\]+!x:/c!x:%Wf6f1Q4S!#6p%!x+/W!x+0M!x+:g01`D!wz3HPO4!$au$p,1SO2g01aU!sK=!$_g,g01bi!sP83eg01d;!sl9!'=K'1eMS4X!ug&!ud&!s5'!'<}&OO2S4YO2!t<$f\!sxCgnS4Z!sx1!s5'Q!sm+i<!{&Sp,2HFO:Q1!$bP'!'G%,2!s%1!&b:&!s$$S4[O2S4\Q4[O2!sT7!s%2:!sc/!sk,!$7H$1k!sh1!'=M1!sq21Q2!sr6!s$/Q4\!v0&jQS4^!#>Y+Q!tD%_Q1^!sE$k1S4`!yu$]Q!s<%3S4aQ1dQ4!$+O$!sD+!si+R!t/$!sP%b!sP$bO1!'G,'!sN,S!t9%c!sQ&dQ1}O2f0Q4dg01kQ!sU3T!s}-eQ1}f0O3i2;2UZ!{s$;f0O1!t<$dO1g01kkQ!sM$p!#Hh$O1O3!sN,i2<1si2=1ei2>1nn200112<00021012=1012>!~9$<Q1\Q4a!tj$g01lE!#jm$3S!#s%:3RO1p+02DO7g01mWS4f!sY,!$h~022O1S4gO2S4hQ3z!$hB1!$tS2!vv%!$yS%5g01n_!t#&T!tZ<S!tZ%EO7Q!tU+T!tU1IO2S4iQ3sQ4cO5g0201!sO&U!s}<T!s}%F!s}/U!s}1^O2S4j!uL&!'G;1!x<+O2O5!$s4%4j!s+$!st'Wf0!sb=V!sb'!x?$4f0!#;\,21B!#4U+1S4kO6!s|,V!to,!t'<U!t''g021c!t]'!v%<V!v%%H!v%/W!$nW39O1S4lO2S4mQ3s!$z6'!u@&5g0236p+03X!#4@'+03Wp+032O5!t#,X!$sF1fO1S4nO1S4oO2S4p!uL$v!sb$!s}&4Lp+03Y!s}/Xp+033!s}/Y!$tE41Q2^O1S4q!#35$S4rO2S4sQ3sg025eS4t!sq$!t4&7IS4u!ss&ZQ!sM$Q!sH%Y!wZ$8YS4v!s8,!#8/%29Q1I!{N$sO1S4w!#;0$xO2S4yf0!#>#&yO2O8Q2BQ45!&~K$4zQ4z!#LI&>Q4zO1S4{g0299S4!#uD%3[Q1LQ4!s~$}Q3sO4g02:?S4~Q4zf0O2S50O!'&Q%g02:aS51f0O1Q!tu+Z!tu+!w~$52O2O3O2i2?2bs!z6$?O2g02;^Q1C!#9D-!#C|3p,2HLO8!#<1%!$sp,g02=3!#L&buO1Q3u!#B9/!s=,!#B>+3O1!#I$$53!#B;8!s['!sS'!#K/%!s4%O2S54!#Ka$Q42!#BMh!t%-5Q4@Q4?!#BUB53!#BU2!#E$0uQ2tQ3zO1S56!up%3{Q2_O2S57!#E$9!uH&Q56Q2_!uj&2_O!uYe?Q!#M%'!sv$!uQC7!#E$3@g02>H!#Ds%!wd&g02?U!#J~?58Q4MO4!#ER&uQ!s7&O2Q!#=|-\!~3$59Q1^!#=Y-!s7%3S5:Q1dQ5:!#=w9]!#<x+5;!sP$;O1!#Y3I!%W/%3!%W/_3!%W/'3!%W/J3!%W/>3!%W/M!sR%S5<!#Y6<!%W2^!t5+^!w'-=p+03V!#@o$cg02@oS5!|S%^!yx$!w@Hf!w@&d!w@,S5?!wCVe!wC+c!wC/S5@!wF?c!w%%S5A!wI9!sF+B!wL>f2!w<=h!w<5S5C!w?C!#?%$!#?k%5<!#?k/bQ4iQ3sf0!#?P'<!#V{$!#?9,a!sJ%Q1^!#@Y'!x1+!%X]$1]!#Fz'f0!x?&DQ1}!tJ'f?Q1^f2O6!#GI,^!sN&E!sN$!s~3b!z@%F!s;$dQ5DO1Q!'ac&!sz%p+03RQ1^f3O6!sI$E!sI-!su3!w@$S5!#Qm$!$fP%!#;j$HQ1lf0Q1rO2S5IO2S5J!t-,XQ1^f4!$:l$!%/2%^O2S5K!#P;&!s\$L!u55!%U3$5M!w8$D!'h/'!t$,[Q1^f5O6Q5E!'hM,2AMS5Ng02AnS5Og02C<S5P!wM&fg02DHS5Q!xx$g02ERS5R!|'$]Q1]p,1S!s0%Q1P!s9'!zy%!s='!#C5&!s5&!zR$e!s6,!#Hi@!%Us%S5SO1S5TO2S5U!s`'^!s/4t!s\/S5V!s>'v!tB1!#?r'eO1Q52O2S5WQ2bQ1]O!'X+%S5X!'X5+!s$%g02EoS5Y!s0$G<S5Zg02HES5[O4S5\O3S5]g02IOS5^Q2dg02J]g02KOS5_Q3oO1S5`g02L]S5a!#dK0!s%a56O1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5!to$pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O4S5|Q2]Q!yU$MkS5}Q!u\%!sG%~O1S60Q4gQ3zQ!uu+!s=%1O1S62O1S63O4S64!sm%Q!vc'O9S65Q63Q5_Q1^O1O4S66!sJ'}Q60Q1IQ3s!sE/7!si,4DQ65!sB'!sJ/8!sJ4{!sE$bO1S69O4S6:!t304l!t3$!x$-!u&%;O1S6<O1S6=O1S6>O4S6?!u9/Q65Q6>!tI/@!t#,5aQ!vj$6AQ4o!v:,!sr%BO1S6CO4S6D!tY-AQ4r!tY,!sK%EO1S6FO4S6GQ2bQ5OO1O3S6HO3S6IO3S6JO3S6KO3S6LO3S6MO3S6NO3S6OO3S6P!#Ct%1]!#Bz2g02OkS6QQ1]f1O2S6R!#C+&g02PIS6S!#C16g02PmS6T!#CM8!#Cd=g02QQS6U!}j$3O2S6Vg02R4S6W!#FZ&^O2S6X!#C|%S6YQ!t5VQ6VQ!sx,`O2S6Z!sx+[!saNbO2S6\!sa+]O7O7S6^Q2oQ4;!#FHB!uR%[S6_!su&3o!#FM'O8!#FO:i2@4__x1pB012@S6`!tW$\Q5D!#;R/`!#NB&f0Q1bO3S6aO2O2S6bQ1kf1!t:$!#=f,@S6cf!%VU'p+03!v4$d!#G`$i2A;!#l3%_de!#lo$AQ1kg02SBS6eQ5\Q5{O2S6fQ!s4&`O2O2eQ!#9<+!s<$|O4eQ5N!{1$]Q64Q6OQ!#R='fQ!#ZJ$5UQ5UfBQ!#Bf$5!x{%!%V%'!#8y=!$Z_$!}L$gO2S6hf0!#]0%4!{G,!{J8TLS6i!wZ$!{P$!vG$jf!#K`'O4S6k!#KeGg02TjS6l!y@'!u3%!++0%2S6mO3S6nQ6WQ6n!#L$A!xO%i2B4__x!#@_$BS6o!u:&!v/'f0!}N%pQ6pO3!x:%!s+$BS6qf0!vD6g!#<?%6rO1S6s!#S=-!x\%!xM&4v!wB$!#VN1zO1S6tO2S6uO2S6vO2g02UMS6wQ5UQ6vQ3w!#@D+5UO2S6xQ1l!sC%O2S6y!$#c$!s<+!t//1IO2S6zO2S6!yd$|!t+$V0S6}Q6xQ6y!s+$|g02VYS6~!s4$xQ41p-0Q6xO2O3Q3}!v?'l!{c$!vV$3!s4%!wf%W?S70Q1l!#qs$O1i2C1y!sM$C!sS%S71!zB%!#Ql%5UO2Q6vQ6{g02W]S72!t1'!s%/m!t=0!s19m!sS&!s~$g02XCS73!tg+XfS74Q1m!tg&4O2i2D1m!sc$D!s+$>Q1MQ1M!#V@&MO2Q6uQ6zQ!ta829!taE!sJ$!ta+Q!t\'Q74Q29!tW,!tR1I!#rz$Q6tQ1Ig02YJS75!#UZ%!s%%38Q38!tA:3~!t;&38f0O!#JN&3S76!#s|,OBOBS77O<O6g02YoS78Q5SO1S79!yr'TO2S7:Q78Q3=O1S7;!s?&3>O2S7<g02ZTS7=!vQ$xO2S7>!#Gd&MO2S7?!#H$&x!#Zi%!%Q?$!#5j'000S7@!sK'!sY$AQ3vg02[<S7B!s}%f!#iq$000i2E2Ha!uA$ES7CQ!sS$!sd'!s~/!sF$DQ!tg&OO2S7EQ!t\,O!t\+4Y!t\3F!s|&!tL&O!tL,!tF'G!tF0!sh0!sF$H!tF'qO2S7I!tF-qO2Q5L!t>1J!t>1q!t>5K!u^1r!t>3L!t>&!~2$7M!t>,6!#z?&^Q6{!u^3N!tF06z!tF5O!tF0!sh0!sF$Pp-0p-0!{{7]Q44g02[`S7Qg02\LS7R!}6%]5S7S!zW$sO2S7TQ!s?$Q!s:&rO2S7U!s:02yO2S7V!s4'uO2S7WO3S7X!#JM%]^S7YO2S7Z!tF%Q7Q!s{1!sg$[!s:1tO2S7\Q!sp%]O3Q!si%^!#:U&O3O3!#^y'!#:T%!s+$!#:K%f2!s<0!#:p$5O2S7_f6!#:p+!s2/S7`O4f1!sX04O2S7af3!ss66O2S7b!sg1c!s5/O4O4!#;u'!#DQ8!#AQAXQ6_Q6m!#B8&7d!#B1'!suX!#<u$!+;&%2S7eQ6WQ!#C?+7f!t,aXQ4@Q6V!su+g!suBg02^JS7h!sB;nS7i!sB7f8O6S7j!t\B!#?c'l!ur-2!#n4$7kO2!s9&4!~b$lO3S7mO3Q6_g02_RS7nQ!#go+MO2S7oQ10Q1wO1O3S7p!u[+qO7!vTa!tm%m!tp'!z/$rO3Q6WQ7!xh,s!t3C!ve9!wxG7r!t4+tQ!w8:9O6S7u!uaE!{L[WQ!#L;+7v!t4+7fO8S7w!s6,!u[Y6_!#E>+S7x!sVBn!v3$!xn$7oQ1;O3S7y!#KW&7S7zO8!s$/!#F7@!s+$Bi2F4__x!#HT$Fi2G4__x4!s4$Gi2H4__x!#a7$Hi2I4__x6!s4$Ii2J4__p!#LT$Ji2K4__p!#>h$K!#8&;!#_E$!~?${!#Lk%3!#Lk$7|!#9c$f2O2S7}Q1jf!#?-${f3Q1{f7f8O2S7~O!%g0&!#H-+5f7O2Q1{f8f9O2S80!#i_%!su$8O2f<O2Q5E!t>&9!t>%8!$Au%!#G1+!t&%lQ7~!$/X%S8!#;</!s+D!#IN'!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kf0!to$!#^L%40O1O1S83Q1rO2Q3bQ3?Q3>Q83!#`8'!#JE34!%{v'S84!#JB+f:f@fEp!&nX%21p+03df;O?!#P7&L7__sat77!s7$Li2M!s7&!#Ju$Mi2N!s7&9!s7$Ni2O!s7%8!#q]$Oi2P!s7&1!s7$Pi2Q!s7&!#Kg$Qi2R!s7&3!s7$Ri2S!s7&!#rA$Si2T5cstr!sy%Ti2U4cstr!s4$UO4O3O6!#{@%!#{8,4{Q!#{''gQ1LQ1{Q6eQ!#d#$iQ!#czdf!s6+6!sN+!#cI<f!w{%5Q!#cI-f!#cI4f!#cI%!#cF186!#cF2Q5YO3Q5ZQ5[O4S87Q60O2S88Q4gO2O1Q3zO4Q!#}S+Q!#}N%6eQ87Q63!#}<$!}9$?!#U1464!#U106Q6NQ79Q7:Q7;Q7<Q7>Q7@Q7CQ7DQ7EQ7FQ7GQ7HQ7IQ7JQ7KQ7!$BV']!#Ad3TQ7X!#A@%!#A=+S89!#A>2jf1!#@2%3O2S8:O4S8;!#?pB!#?CD!#>^D!#>1CQ!#7s+g02`5S8<!#7xUn!#9#/O6S8=!#74N!#7+$!w,,7{Q7|Q7}!#4n+6Q1b!#rG&S8>!#5]+4f5O2S8?Q1^O3g02`YS8@!#4cR!#\P+!#W>5n!#3w+A!#3w,8f>fCf9O!#3W$!#3L$L!#3R$!#3G$!#3<$!#31$!~~%!~S%!~K%!$B`&]!#]/%63O2!#]:&!#eh%2S8BO3O1!{946!{917Q6M!#]D/!#tL%Q1^f4Q!#y+-!#sq&!#\n3!$%0B7v!$$V<E!$$V&!s+$9Q4vQ1^Q4xO2Q6w!s1%!t4K!#?3\!z9'!#B=G!#?0'0Q19!}h%C!#?s&8D!$':=1jQ!#uB'52O2S8EO2!uu1!#7iL88Q1I!#57$s!#57=!x|+!#5<?7!y%18Q6L!#Z+&^!#>t'8BQ8BO3!sc48!sc1:Q6Kf5!z\'!#dh&69O2!sb6:!sb1?Q6J!zJ0mQ3sQ5VQ5Vf>!#dh&V!zJ,85!#d:6!y?3!#lL+!#izF!#L_'!#4%@S8F!tV+f0!tU%1!s>$Gf0!#;5+g!#;5$HO1!xU-!#bd$V!{L+!s1$!u6H!#JKP7g!ugD!{73pO1O3!{4+IO7S8J!#H}f!#PT'8K!tbG!|`+O7S8L!#8UB!wO$!#F;&0O2S8MQ5IO2S8NQ1jQ7{Q1lf!#?5$O2S8O!#7o-f0Q8Hp+03[!#gO0!}@P4l!}@E6>!};B?!{r1@Q6I!y&%!#J5%!y,o!#O}93O6S8P!#O},!#=e96YO6S8Q!#=5GJ!#LD&jQ8Mf1!#3U&f!+l\%!#<]3!#<K&J!#Id$8H!$+F$8R!wn+3!|Y0!#;P2>O2Q!#;@9@!w$1DQ6H!#3t/!$FM,eO1!s0,f=!#;N&!sB,!#;U'!#F?&!#4838FQ!~j%v!~g+!~b3!sv,6v!#;7%!s8-!~pv!}4I!#X]+8SO7S8T!~`C!s}J!#S|,8U!~3J!$2q'yO2S8VO2S8W!~3/!#Q,$!~02!w9+p+03Z!~7[!}n&AO2S8XQ4o!#JmEC!~BBD!z@1!$$e'f;!#3pGXQ4r!#3pEF!tTBGO4eg02a6S8Y!tY%O2O6!s$5g02aWS8Z!sc/!$'8%|Q6PO3O4S8[eQ8[g02bdS8\!sB$!t;'gQ87O3!sX&6G!s/'!$'|&!$+_'!$,/'!$,r'!$-E'!$-r'!$/B'!$/o+|!$+B+!#P%$]!#P#0S8^f0O4Q!u6+gQ87Q8^O4S8_eQ8_g02d8S8!$ED$<!$=k%j!+fm&!+lp%8aO2S8bQ!,$]-j!sX9M!sX&cO2S8dQ1QO3S8e!sU52SO2S8f!+jr$8g!sG6UO2S8h!+jj28i!sQ6QO2S8j!$@d+!#{N$3S8kQ3vO2S8lO2S8mO2S8nO2p+03eQ8`Q8eQ8np+03d!s4$gQ8mp+03c!s4$iQ8lp+03b!s4$kQ3!|]$aQ1J!#i{$O4!$d7%!tY$!v;$!#VQ+j!#VQeg!$;M86sO2S8oQ!#Vc:8HQ!#VT-g!#VT4g!$:w&8p!#VW2qO!#VW@r!~h$!xo18d!uq&8rQ5aQ5yO1S8s!sL4f!sL,60!sD4h!sj-{!sD4j!t0061O1S8t!sL&3v!$E=+S8ueQ8ueg02dSS8vQ8r!y8&]Q4I!#ri$eaS8wO2S8xQ!$rm$8wQ1IQ6AO!|c$!s=0MQ8s!s=6SQ60!s=6WQ5{!s=6ZQ8tO4Q2bQ8xO!+p/-8yO3S8zeQ8zQ8`Q1jQ3TQ1l!$[Z1!s%~!s%N4!'&Q$!s$<S8{O1S8|!sLA!s$CS8}O1S8~O2S90O2S91!xs$!$Fh'PO2S9!#yS$PQ!sM%3O2S9!}?%jQ3nQ!&j6+!$Yp$95O2S96!sG'\!sc$!|}'!si%7O2S98!t81!}8$hO1O2S99!sZ$!s8'Q1HQ!uc$9:O2S9;O2S9<!sc1!$49@!&oX%S9=O1S9>O2S9?O2S9@Q1lQ9?!xi&8}!v/$9AO2S9BO2S9C!t31t!su/S9DO2S9E!si$DQ!ti%FO2S9G!s\1v!uN-H!uN$!s8'!v'&IO2S9J!s[0!#3?'h!#3?&9KO2S9L!t<$K!v/$|O1S9MO2S9NO2S9O!#6v$9!ww$QO2S9RO2S9SO2S9TO2S9UO2S9VO2Q8`Q3TQ90!#I\x8KQ8PO7S9W!#ID+K!#I$HS9X!#I'+5Hf!vQ$YQ7{!#Hs4S9Zf0Q3Vp,1Sp+01!#Hl3!uQxP!#xzI!$?#%UO2O3S9[Q6_!#FZ,9\O7S9]!v<+!#F@E!sv%!yD%^!sn+_!#LvQf1!#q[%0Q!&^`+9`O2S9a!#FS$!t0%b!#M&73T!w2:O4Q8`Q94Q9V!s/$2Q93!wFy!vH@!%$j%[O2!#UO09cQ!#Pi/!#V4Dg02fo!x801O!x8%d!s{+e!#Q:R1kQ4[f0O2S9ff!${/&^Q1Nf1!$3~$9g!#Jm0!w?,R!$d0$+01_!{L~!{LMV!{62h!v|K9dQ4@Q!{$-i!{$W!#NS&9j!#xR$9g!zv$!#Tw8kQ4[!v]$O2S9k!vg;!{%&6Q9UQ8`Q3nQ95!#Rd%9XQ!#3q$!,5@++01A!wO7!wLY!$KfL!$mS/!vXCS9!#4;$b!~8%3!$7;0@S9m!$K#0c!#Qd1!v0%8Q9T!v0$\Q97!v03!&9],+01G!#7$~!#7$Z]O2O3!zm2nO7S9o!w;+!#6E_]!#6E'!yw$qQ!#6;:\!vJ?!w3&<Q9S!s/$9Q9;!w32!#AE'jO1!$#^$!s5+p+03`!wC~!wC/8I!#6HK!#:W,9:!$SP'S9r!#>JJs!w8/5I!~K$f1!ss$!#>N6t!&zk+!v8'!vDB!w=&CQ9R!s/$@Q9BQ78Q9=O!xQ%^Q9>O2!#|`6=!${v'9u!$A}+4lO2Q8E!#b7-S9v!$Au/4l!$Au39w!$Au/!#Ct$x!uY-ES9y!#}{:g02gRS9z!#D]$42!$$L&!t_&!s;'O2Q9x!#E21!x{$!t<%!$Cz1!w<$!#R8$!#~R+!#~8~!#~8XQ7x!#}Eg8>!v8&8?O!$2d>!#|mM4!'%^'S9|!#|m,;fDfIf?!#|mSR!s+$Si2V!$0h%!u\%V!s+$!#}2'!~S&!$755!$+02!$G`'V!$Gi0!+WE%2S9}Q7W!#W6%!$+V0!$FkM7af5!$Fa,!s2-!$F^,8:f5!s\1_!s\=O4!#n:Z!#n787O6S9~Q!$AtF!$A1[7tQ7j!#65Kn!#65,A!#65+:0!{OS!s+$G!s+$H!#:`%B!$=F=jf5!#:u'1{f3f4O2S:1!$<q52f3O2Q8?!$<h-!sS$2f8!#Bp$:1!u2$!|SG!s+$!$<#-!$;y73jO1O1S:!$;y2:3!#UC5!&4`$2S:4O1S:5!}4,p+01Cp+01kp+03^O:!};-!#8[&GQ9Q!s/$EQ9Fp+01e!#<w&sQ!#9Y$lQ1^Q:3O2Q:3!sn%!#9K6JQ9P!s/$HQ9I!#=b5v!#=b'yO2!s5,p+03]!#=b~!#=b-S!zS-!#A<V8VO2!#A#:!#XJ-!#<x%!uZ>!vS&OQ3v!s/$LQ9N!zW&8M!#Xd-f2f!xI$6O2S:7!z&$6!s8%8!sJ,3f2O2S:9O2g02hC!%U/%3S::f1n20010!s#$12!s-%0!$[y&W1b!u[$Wi2X1!$\'$XS:;!tW,:7!ub-W!s+$XS:<f0!#ZK%iO1Q52!x\&!$2UB8D!$1#;8!$3c1S:=O3i2Y1H!s6$Y!v90:7Q:8!v$$9f2O2Q::f0!u\=!uW%!uR'>!uR-8!uR7?!uR09M!uRJ!#SjB!#59+M!%8AD!}$%9M!$3z2S:@!y\&YO4!#m:/!#mB/!yS&g02hjS:A!#mD%k!#mDeh!s6+9?Q!#m2:9DQ!#m2-!sZ-K!#lx1:B!#lx@:CQ5xO2S:D!#6d%DQ8~!#7A$!#ap,:AQ:CQ5yO2S:E!sO&E!sO>zO2S:F!sO&FQ3{!sO;~O2S:G!sO&G!sx=6!}E$H!sO&H!#Is$!sO8!}\$!#IN$Q:I!#;5$!sO8=O2S:J!sO&J!sx>BO2S:K!sO&K!tr>EO2S:L!sO&L!zE%2!#o>/!s$'S:MeQ:Meg02j4S:NQ:CQ!#oA$3~Q1]O2S:OQ4L!$k6%5xQ8~O4S:!y]$!s@0y!s@&Q!s@4zQ3{O4S:R!s@4~!sZ&S!s@361Q9:O4S:T!s@42Q9AO4S:U!s@4=!sZ&V!s@4B!t6&W!s@4EQ9MO4S:XQ2bQ:OO1S:Y!zn'Z!zj/S:[O2S:\eQ:\!#3+$eQ3veS:]g02kCS:^!}0&l!}0fi!%3uJ!'[q+:_O2S:`Q!}^;!#?Q'!'\6$:aQ!}m/i!#wy4i!$OO8:b!}|@Q:YO2S:ceQ:cQ8`g02lRS:d!#~h%k!vB&m!vBfj!vB9:5O2S:e!u~<:3!uo0j!uo5j!uo:f!uo@S:gQ4Lg02m`S:hQ2[g02nlS:i!%2Q%!#q9$7k!wD%jO3S:kQ2dO4S:lO4S:mQ1jQ!vG-!su$Q!sp$Q:iQ!%1$$!sk%4n!sk%nO3S:o!sk&pO4S:q!skErQ!s^%rQ4DO4S:sO4S:t!#pj$:u!#pL$!#?P%iO!'Gz&!wG+:jO2Q4!xQ$v!#C?a!#pN,!$@7F!#^7'A!$A>'!#CXO9Y!#C:&{f!%^'$!#h]:!#a,0I!#F+o!#_~,!#`vN:j!#`v'!$7R&S:w!uvQq!#Lm%!x3-!uv9\!uv?!#?[%!vh&Q6eQ:g!$Zx$:x!vt&!yJ&:x!t7,O2eg0308S:yQ:gQ:kO2eQ2[p-0Q4O!z^'lO3g031CS:z!{#0G!sG-S:{O4Q!sl&{O2n!#D5&20101eQ:meQ8`Q:qQ:u!{0-pO2S:|!tg%p,1SQ:n!{-+}!{-~!{-?!#r,$oO2!$IN+:~!{9^!sq$!xA:!#y=']O3S;0!{7o]!{7YnO2S;1!{:3;2!uwQa!{:,!x?+;3!uz9T!uz04!{;EAO2S;5!vv&!{;&;5!t8/6O2e!zK'o!{97pO3S;7Q!{7;!sE$8!{7+;8!{76q!{7%t!#PI%!tv+4sO2Q:}O2S;9!s<&!#8&$2S;:Q!&%o%32MS;;!tK+!%d0%Q4DO3S;<O2!#r6^!$%U<9\O7S;=!#cM+!$QU\!|<2rO2S;>O3S;!#s,&S;@Q;2O7S;A!$F7L9`O2S;B!xc/f1!t+&CO2S;DQ;3!$F;2!yU,!%9o08`Q;:Q;<!#PIf;>Q6_Q;1!#PAB;:!#P91;Eg033MS;F!x[,sQ3s!#52l;@!#4JR;D!}?5Q!#4'~!#4'A;?Q6\O3S;G!#3{1H!#3{WQ;CQ1b!#<8;Q!#3i0!y4&3wg034bS;I!#hZ&Q3sO!%}l'3O!-9O%;J!%hv+;IQ38Q1kg035<!s]+!sU'54!xU$b!$aN&!sd$K!%i,b55!}5$\!zGDJ!%h}2S;LQ!&-H'4s!&-A-1{!s7$wO2S;MO2O2S;Np!&h^$g035^!s[-PQ1;f1O2S;OO2S;PQ1lQ;OQ;MO2S;!sx$jQ!s<+!s~%1b!#R/%;RQ6}Q;PQ;Q!sJ4!%=y,bO1S;SO2S;TO2Q70Q;PO1!%Bo=71!tP$O!w/&;OO2Q;MQ;T!%@]81{!%@]D!sJ$Q!%@]71{!%@]94s!s%$!%ui$sO2Q4wQ;SQ!%@`M76!yH&;KO<OBO<O6f0O4S;UQ;RQ7!#Pr3!+#\%S;V!#y,'38Q;VO1S;W!#y579uQ9vQ9wQ!#w~<Q!#wy'7!#wy67!#wy99!#wy&;X!#wy7!#3J3k!#:eY!#7M@?!%8>/!#4'AmQ4@Q;G!#K{&7S;Y!#;a`V!tLT9[!tL-Z!#ptH!yc'!#;j${f0!#;g%[!$7D$lf1Q1{Q;[!}/-\!sT%f1f!x>$lf2!#<H$3U!sH%!#p34f0!~J&>O2S;]p,1Sf<!#K8/!#y4M!s+$!#y%/i2Z3Hx!#4P$Z!|W&!&;8%O8!#dp2!#Cf%!u\%^O2Q;6!#3o%!#B-%Q!#B%,1LQ;^O1g036EQ1NQ:n!$[I%S;_!#B@%O2O2e!#D&1:rO4!#DU4sO3S;`!#DU;!sE$a!#DU+a!#DU5te!#gH'g036eS;b!ss/!#``$!sv$O2S;cQ:lQ2]Q;cQ:p!s/'sQ2bQ;c!#X?$S;dO3S;eO4S;feQ;fg0384S;gp,2fxQ20g039FS;hQ5vQ2]Q2[Q2d!s/34D!s/32dQ2bQ!'P1$O3S;i!#YS%;jQ2]Q1>Q8wO1Q4~Q8wQ63O2S;k!s?5!$v:'!sZ6>!s<8C!s<8F!#[&%!s<%!#[/';l!s,%mQ8yQ:[Q;ep+03nQ!#]C^k!#`_Jk!#`_';nO2S;!$YK<!#`_'!+9V$!#]k-k!#]k4k!#]k8;p!#]k2S;qQ5Y!#]l$Q2!,1-%3lQ2Hg03:US;rQ5_Q2IO1S;sQ2]!wW$a!'Ov%!s4+!,Ze';t!s<&8!sS-3rO1S;u!s7-sO1S;v!s7-tO1S;w!s7-uO1S;x!s7-yO1S;y!s7&6A!s/'0!s/35{!s8'C!tY'!tb'!%k-&!s4$g03;dQ4l!y-&!t6'5h!uO/5i!s40j!s40k!s40l!s40m!s4,{!s=-o!sK0p!s40q!s40r!s40s!s40t!s40!wP05v!s40wO1Q2b!{V%3!s$CS;z!sGC{Q2]g03=2S;|g03>>!%l_,{!$\P$;|O1O3S;}Q2tQ6EO1S;~Q!#kM$!#m\'!#mK'!#m:'!#m%'!#lp'!#l_'!#lN'!#l=':XQ!#lF12uQ9!$^|%!s=0!#Gc%!sB8y!s=83r!s=9s!s=9t!s=9!t]93!tA:z!s=856!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9!y#95!y#95!y#95!y#95v!s=9w!s=%!#tI&!s$cS<0!s5/!t=$hQ:k!s/'o!s/'rQ2bQ:!$oL$<!s'$2O3Q2b!#?3%:hO2O1S<3Q<1Q!#?I$!s%%8wQ1]O2S<4Q3~O2S<5Q8wO2S<6Q4LQ!s4$!s/$4Q3~Q4L!sV%!#3A$O4!#]:$6FO4S<7Q2]Q!s\EoO4!$xO$6CO4S<8!s\F0Q4l!t:+>O4S<9!s\H1I!s\&S<:!%{l+!t?Ig!tu+3O4Q2bQ<6!vy%;!wS+9S<<Q8^Q41Q4Ig03?JS<=Q45!$vO$2S<>!t&$!s9+Q!sU$O4S<?O2Q1EQ<>g03@YS<@Q20Q!#B~$4DQ;jQ;mg03A`S<AQ2F!#@j%!#?d$;qO2Q;eO5Q!$w`&8Q<?O3dQ4Eg03C2S<BQ16!&9,$6f1O!$iz$EQ16f2O1!$3E$!$;G%4P!$3f$!s/%1O2O3S<C!#Nc&!sI'2f1!sI%2f0O2!sc&6f3O1!sA$!%CY&<DQ<C!sB&4O1!t$$!sB&g03CP!$4i&!$208i2[2b!#Ik$[i2\2b!%TN$\!#SP$S<EQ!uM4<DpB112[!s+$\!s+$>S<Ff0Q1;Q2GQ1LQ2FO1S<G!&Cj&FO!$>9&4P!sK%!uO$Q1;Q<GO2O3d!#Xh%YS<Hf4f3!u&&L!&<[+1jg03D4S<I!#{e%o!#{eel!s6,!#EH@!+Vt%S<JO1S<KO2S<LQ!#EKCl!#EK3!t?,!#EK'l!#EK8<M!#4=0!#|82<Ng03E?S<OQ<<O1S<P!yv%jQ2Z!#NH%!-gC$3FIS<Qg03GWQ8yg03HeO2S<RQ<PO!tE$dO3S<S!$wY%1F!$;d%<T!$}=$41!s5%UO3S<V!#QS,0!wY%InS<W!#M\%mQ<NQ<<O4!&AE4!+^D%3!+^D$S<X!sC'f0!$xr%!uG$K8S<Y!uG&ZO2O1g03L@S<[Q<N!se$g03MMS<\!sJ&]O!'CB$!-dn&!zt$2!'D/-1jQ!yI'40!yIfm!yI9;WO2S<^!y&E!+\7$<_!y,0m!y,5m!y,:`!y,BaQ!xx0!xG+!x>+!xM&!%Oy'!x;+Q!x6+nQ<a!x6940!x6&!-,c$S<c!x65aQ!x%%Q<[Q<a!sv&!wo9!&GrH42!tC%4!-t<%<d!&L7Y41!&Gr'o!%,s'!&L7A!+\Q$!&L79!sC-!&L7;^!#:\$e!&Gm744!wT%fO3S<g!wW/O!$991!vO$!&L11!{D12!{Dfo!#5gJ!+_s'S<hO2S<i!{`E!sY$S<j!{`0o!{`5o!{`:k!{`Bl!{`=<f!{T=40Q<l!{T/<d!{:5l!{:/l!s\&!{:3!wT03!wTe40!wT984O2S<m!w8<8!$6|/!sl-!#gH'0!w%:n!w%BoQ<Pf1!w%5!{5+5!{5%pO3S<q!w8<1Q<o!#3f9!+j5%4!+j5$S<r!wR+1!wR'o!wR/o!sv&!wR1!#3^I6!t;&4!t;&s!#3^Z5!#3^&43!#3^I43!#3^=!sC/!#3^-!#3K:8!w<%tO!&XSR!zl+5!zlf2!#3BI42!#3B&O2S<u!{,<!%oQ'2!#A}2!t9-!{9+2!{9:v!{9@Q<Pf3!{651Ff!$Uh$<wQ!vu3!{004!v^&6!v^f3!v^K3!#6z+xO2S<y!vaE3!va43!va53!#s>&<z!vd3{!vd@S<|!#6?/s!}k+4!}k'|!}k/|!vY%!}k3!wK57!wK%}!{N&9!s5%~!wW>5!wW&7!wWf4!wW99|O2S=0!w;E4!w;4!sx,9{!w%2=1!w%A=2!#609!+sY%4!+sY$S=3!wC+5!wC&=2!wC-=2!sS%!wC0!#6-I:!t9&8!t9&4!#6-Z9!#6-'7!#6-J7!#6->7!#6-P<f!&gXV!zZ2!zK%=5!sz&!$&h$=6!zZ>8!zZ&:!zZf7!#33J7!#6k,=7!zsE7!zs47!#3047!#6k8=8!{&B9!{&/=4!zh+8!zh'9!zh/9!vS%!zh1!vo/9!vo&;!vof8!voK8!vo/:!voE8!vo48!vo58!#6y&=;!vr3<!vrB=!~v:;!}c&9!}c&>!w4+9!w4'=!w4/=!sS%!w4-!~tJ>!t7&<!t7&?!~t[=!~t+;!~tK;!~t?;!~tQ!-7aX!zK+;!zK&=!zKf:!zKK:!zK/@!zKE:!zK4:!zK5:!~<:A!zH@!~90?!z'+<Q!%Xn,4>!v;f;!v;K;!v;/B!v;E;!v;4;!v;5;!v;:C!v;@S=D!|z/!{U$<!|z1!|e3!+xo%4!+xo$S=E!vq+=Q1L!$#C$=Fg03NVS=!sP&4}g03O^Q3!'-I'O2S=HO3S=!+nB$O3S=J!&U@+!ws%!t$2!ws+?!wsf<!wsK<!ws,!wpE<!wp4<!wp5<!wp8!wmBKQ;s!wm+K!vt%;}!wm>@!wm&>!wm&L!vk+>Q=FQ!w`%>Q4}Q!wN%!+n~$!#3m&ef0O1Q=JQ<EQ!#j`'JQ=F!#jX&I!#jX2J!#jX'=F!#jX0=N!#@'&G!sP$IQ!/dH%;!sm$dO3Q=FO3S=OQ5>Q1<Q=FQ1<!uH5!-@B%4!-@B$S=P!uH+@f0!uG&@!uG,Q!uG+012Wf1Q2Jf0O6!s~5!'mM%4!'mM$S=R!s~+?!uj$!sC&!t#+S!t#'!v_$!#9BQA!tt$!sx$O<g03P[S=T!'JkW!v1$!sy-!{['4sf0!$U1G!$@tCWQ;!'6LB!v{$!$Sc$!x{$;[Q;[O!&&T%!$S=$!%v_0S=UOA!vSSB!wK&A!wK,V!#=$%!,%I,S=WO<S=Xg03R7S=Y!#>bF!$59%4!-?A_4!-?A'4!-?AJ4CO1O1S=Z!#>b:C!#>bP!-?$SfBQ=Y!v7>!'o2%4!'o2$S=[!{{+CQ!/^~+=\!vNX!'oI'4!'oI/S=]!tZ$!/^}9CO5S=^!vM,1FfCQ2OO2S=_!vw,B!vw%`!vw/!sP%QO2S=a!w%,!sP&b!sP5!/^Z'=c!sA3!/^L5=d!sK3XO2S=eQ!#k+'!wz01FfE!#NR$!x''G!s5%g!x-G!{p&B!{p,hQ8`!x-5D!x-&B!wo&i!x-+BQ2JQ=h!#9/&!x+UC!sd$!x,$A!}4/jO<S=k!x0?BO5S=l!vL0B!x0&m!x0,A!w^%nO3S=o!sS3!x3$p!x3,!sS&qO3S=r!sS3SO2S=s!x9&t!sD3UO2S=u!x<4v!sN3!x<$w!x<,S=x!x?3D!x0%y!x?&F!s5%z!x?1S={O2S=|O2S=}O2S=~O2S>0O2S>1O2S>2O2f2Q8`Q=kQ>2f0!s1$lQ>1Q!%{T,fBQ8aO2S>3!%{C,S>4!u'28cO2S>5!%{5$>6!uI3`O2S>7!v7%>8!sA0!t'$9!v43>:O2S>;O2S><!#=<%!ua%D!t]$!s6$EQ1<f0!te-!#<h$S>=p+04?Q>3f:Q8aQ41!#~C$Q8aQ2c!{C%S>>O6Q8`Q>6Q>;!t03c!t02Q!t&,?p+04>Q>5f:Q8c!t&-c!t&-@!t&&8Q>:g03RQS>AQ1<Q>7!#E-/D!#E-eA!#E-JA!#E-NA!#E-3A!#E-4A!#E-U>Bg03RoS>CQ;{!y-$O2O1Q1Uf>Q2`O1S>DQ41!wC$UO2S>EO6Q>8!wf'U!w\0U!w\,FQ>E!#5b%`O2f0O6S>Gi2]1ApB212]Q!wF&!#UH&>BQ!tP&a!tP'!z>-f>Q2aO1S>H!tZ'!z[/2S>IO6Q>:!td'!sC-!zV3!{8,!tx'JQ>I!tx&a!tx'K!ts%!%;m%=le!}@$oQ>0!u-&!#4\$!u-0O!u-&=nf>Q2OO1S>!&H<$<Q=nO2S>MO6Q=o!#F`&`!th/=Z!t^'!sX'`O2Q=_f0O!#BE$]!tO$rQ=~!|$22Q!|$1=b!sp'p+04;Q=pf:Q2Q!{},2Q!{}-N!{}%=tQ=}!t#3SO2Q>!s3$=Q=sf:Q2S!sl-S!sl-O!sl&vQ=|!sl3UO2Q>Jp+04<Q=uf:Q2U!sl-U!sl-P!sl&xQ={!w+'w!w+4X!y4+Q1^!y/%XO1S>Q!y/+!&S,&>RO6Q=x!y&+!$OR$!x}0!#7u%!w@&>RQ=e!w8-2ZQ2ef<f1g03T9f1Q2cQ2cQ4Ef0O5O2i2^2Hr!sb$^!s+$0S>S!%BC4O4i2_4HDI!#G'$_i2`4HDI!$]'$`i2a3Hms!s3$a!#MD$i2b4__rc!s4$!%H@$ai2c4Hinv!s4$c!$gA$n211100001012!s/$0!#SD$Yi2d3Hf!ti%d!sSEe2H!/t#$e!sRC!s+$!'xV%n20!sL-123!sL$212=i2f4Hsok!s4$fi2g3Hfb!s3$gi2h3Hv!s3%hi2i5Hpin!ut%ii2j4Hsc!vE%ji2k4Hsc!sy%ki2l4Hai!#P^$li2m3Hai!s3$mi2n4HIN!sO%ni2o5UINP!sl%oi2p2C!#K>$pQ5<f1O6i2q2E!'}~$qi2r2H!,^H$r!'ld&5=O1Q4!,'L'!$rB%`Q1cQ1e!s1-!#ba8!'Rf$!'Qw-!'Q]$!'QC?Q5GO1O3Q!'PsDf0Q1c!&?O&!&<~&c!$>u%e!$04eb!#:[I!'PI$O2S>TO1S>UO2S>!'KE&5F!si,!'j65!s`+W!#;&1!'QE%>X!#;,-!t`-!$0U'b!#;,VYO3S>ZQ!'I-&!&?W+!'H,8aQ6;O1S>!sb$!&AU'!'F`&>[!'F`,>]!sg1^!'FX%6<O1S>^O4S>_!sg4^!sg/`Q6LO3S>aO3S>bO3S>cO3S>dO3S>eO3S>f!#T}%6`Q!'@H2!%#v21kQ6eQ>Y!'@1$>g!s4'!'@12c!s<$!'@1,>ZQ64Q>e!&MQ+c!'@1%>VQ>Vf?!&MC%>!&ZG,!y;Bc!#cm,>!'@-46oQ!'=L9!-'S%S>iO1S>j!t3,O!'=L3>V!&M{'!s1$!'=%/>VO2S>kQ1l!sN'S>l!#qa$!s<,!vF$mO2Q6}Q>kQ>l!s+$mQ6~!s/$k!'<a%>kO!'<a@71!vH%!#^_%>V!'<7&Q!'8%$Q78Q!|=%n!tm'!|F$o!&n2M7MQ7NQ7OQ!'2S&p!%c25!s%$!'19756O2S>p!'190uO2S>q!%iF%!'16$>r!sf4\!&oD,!s/%U!'1l$>sO3S>t!sa+u!sa&!sj+>u!#\r&O3S>!$-t%Q!%jE6!%jK07!'1=/7O2S>wf7!%jC/2Q7_!%jJ,!'1x37b!sW/!sc1O4!%qg~!%qg&!&pGV7r!'&H0>xO6S>y!t[Dg!%kHZu!%<kI!s/%7l!'/'&fO2O3S>z!&#&2>{!'0<qXO2S>|!'0<$>z!t5+}!ugZ!%91B4@Q>|!t4+~!%p+::O6S?0!%p%E!%:_[!'1j+?1!tT;;O6S?2!'1j[>x!%#t+fO8S?3!s6,zO8S?4!'/n0!%pr_Ii2s4__x!sR%!'{E$!%q-%i2t4__p!#8p$t!#53A!%z:$1EQ1]f5Q1^O3S?5!&bR'S?6Q!%q-$3O2S?7Q1jf!'GV${f4Q1{f9f:O2S?8O!%qt46f9O2Q1{f:f;O2S?9!#^_%!su$:O2f>O2S?:!#9Y'!sp%;f@O2S?!#Jz$]f;!ta&=!s6,bO3S?>!tn%!#:>+!tQ%lQ?8!&^/2!s+S!%&1'!s+$!'0?:s!s+$!%sJ%!s+$!%qj&!'jr&!$Ts$??!&et$?@Q1lQ<_!%s^1<_Q??!#D}';W!#=6+f:f;f>fBp!-}3&np+03ap+03b!#=o$C!#=W,!%'cR!%']%!'/9FdQ1!'/90f!#GDec!s6+>!sN'5GQ!#Fk>!#A8%S?AQ!#Fk1!'p;$?!#~;'v!t/1!#Fk'c!#FkU?C!%SZ$?D!'/TD?C!'/T>cQ>Y!'/T/>ZQ66Q>dQ>nQ!#@HN!~%3!#?E1>qQ>s!#?%&?E!sE&?E!#>x+O3S?F!#>t2j!#>90!#=t,S?G!#=u~!#=u&!#=+}!#8@<6O6O7S?H!t#C!#7q,!'0H$S?I!#7k_J!x43!#7-$?6Q?7!#5h+7O2S?Jf8O2S?K!#5X%8!#5h%L!s6,!'10+?M!#6~-!se$N!&sL9!sU$O!#5^WJ!#5@1!%dy$?P!#5@%QQ?!,l['Q;n!#5%,8f9f<f@p+03`p+03bO;!#4rQ!'1T6>Y!'1T'>Y!'1T,?R!&u:1!}9%6!}90>\Q>c!#Ng/iQ3sQ5FQ5F!'&0+!'$X+Q5G!&tv;5M!'$S5F!'$S+F!'$Sx8K!&@|0!&~MDS?!#L2$JQ!&~%0S?T!u=$p+03YO!&rsQ!#8v&?D!'0FD?CQ>[!#6%@>\!wn1]Q>bf3!xg3>[O2Q!xW9>]!sg1_Q>a!&zD&!#:1&1]!uH?eQ1Lf1!#8B<!#:G8!+&&$?UO2S?V!uX/!yJ&!z&-!tV+3zQ>WQ>Wf<!#Uq&W!z0,?A!#UF;?U!-3t-!z:3>W!#U#+W!&{u'!#96A7\!#96-W!#96&W!#96-!zr+!#8iE!#8Ge!'wP9>xQ7gO7S?X!#M8`n!&}h0?Y!#9]C!#;5C!#9H,!#Il0!#8{h!#8H$2!#G2%Z!s6&4!#8h%[!#I5,\Q1\Q?5Q7}O2S?]Q!&;:$!&7q$k!+1J$2!#9f+8O2f9O2S?^!sy&!+>{%?_Q!'QP'!'Q5k!#9<%5M!#9,%`Q5M!#9,'!{?/f2f5fBp+03Up+03Vp+03Yp+03[O<!#4Q54jQ4kO6!#4YJ^!#C\D>^!#4YA_!#3p0`Q6L!|zB>t!|o&a!|o'a!#C#0b!|r~!|r7!|SE!{\-!#A3r?ZQ?\Q?!'Z$&4O2S?cQ!#@+]!ycG!y^/!#?m-A!#9Z3^!#9Z<`!#IF0:Q6Kf!%0l&!#gX'!'By3!#?o$:!sb1!'By0c!'By%>XQ>Xf;!#8e&X!~]+Q?B!'5g<t!#:&0d!#?~4>X!#?~'!s1$!zn3!#@+3!#b;-jf2!#aB,!+$}-?e!zkC!'@|,!#@uP!%ndF!#]z$7O2S?f!#7v'!'<{;4O6S?hO7S?i!#As/!{=NJS?j!vS,!'AD$!{'%2O2S?k!#Y-$lQ1jQ?k!%Z#$52!#WE5!{51JS?m!{+'Q?dp!+[%&YO5!#5G5!#5?H!'AxC?C!'Ax>!zq%?!zq1!'Ax/!yR=!y'E!#d}:gQ?h!#aL[!xg=5O6S?nO7S?!&+4+8Q!xgQ!s+$KS?p!#_D0jQ8M!%_[$jQ?k!#4y$q!#=G+!#NI-S?r!xtA!s+$KS?s!xz%1lQ?d!#\-$!y,36!#4n>6>!#4n;!'C7->Z!'C72c!'C7/bO1!s0,f:!'C7/!sB$!'C70c!'C7CdO!'C7;bO!'C72!s8%!#4TB!#4,ET!#;PC!~k-U!~kSt!~k-WQ!~W1!#bv7!~W4u!~W+!vD+p!+g`&!~^\!~=&AO2S?v!'BGD?C!'BG>!yP%D!yP1!'BG+!#4?Hv!'BGD?C!'BG>!tT%GO4eQ!'BB$>Z!'BB8O6O6!'@1+!s]$!'@n'>fO3O4S?weQ?wQ!'B<1dQ?CO!'B<W>`!s/'!$$=&!$$h'>\Q!'A}+S?x!#bW+S?y!'B+0dQ?CQ?yO4S?zeQ?zQ!'B#1g!$ET$?{!'Aq=g!$ET$?|!$ET$?}!sG52SO2S?~!$EW$@0!sG6UO2S@1!$E]2@2!sQ6QO2S@3Q!$J1&!$#e%3S@4!&@#$@5O2S@6O2S@7!'Ac$bQ8`Q?}Q@7p+03aQ8`Q@0Q@6p+03`!s4$2Q@5p+03_!s4$4Q!'Ac$^!'Ac9!v,$!#h{+g!#h{ed!$1A8>jO2S@8!sA&5M!s/&?!$14&?dQ!#h`-d!#h`4d!#h`U@9!'A]5?|!uk&@9Q!'AU4?~!sD,!'AU4@1!sD,5{O2S@:!sG23!t'-tO2S@;!sG$!'AS/@<eQ@<eQ8vQ@9!z8&yO3S@=eQ@=Q8`Q!'<^$!'<=$!';z$!';^7eO1O2S@!+;{$!s8'!'9k$@?O2S@@!s[&!+CP'9AO2S@!s'$B!sw1!#c#&!+Z4$@CO2S@DQ1lQ@C!sx&EO2S@F!s\1!#Zt7!+[U&@GO2S@H!sk$!&VZ$S@IO2S@!':u05VO2S@K!tp$V!t:&LO2S@M!t:1v!ui-NQ!&eF'e!';y&@OO2S@P!t&1WO2S@Q!t&$WQ9MO2S@RO2S@S!|r&TO2S@!}k$!tT$!sU$XO2S@YO2S@ZO2S@[O2S@\!';i6!#CMu8KQ?hO7S@]!#<jC!#Bn,K!#BnW@^!#Bn25Hf!z_$_Q?qQ?k!#BQG@`!#iY1!'h4$@a!#WR$@bQ3VQ@ap!&9@%Xp+03\!#Bd2!vo}?h!&=1$@c!voN9_O8S@d!vrWe!vr2f2!&<h$@fQ?q!#@k$!'4G+S@g!v|Chf0Q@bQ3T!vbB!'<_'@\Q!'<_3!vvv9c!#K6G!vs/e!zdYi!zd39ff2O2!vm$!~x%Nf2!';u$@j!#DcB!vu'k!vu&R!vu$!'8O%\!zZ~!zZ;!vbRi!vbYl!zT6j!vb&lQ@j!';s0!vX@m!vX%9k!vXC!'<-'@[Q!'<-0!vl@!$<=01Q6jO4S@n!w%C!#6/D!$5#]e!$sU&?nO7S@!#6xdpQ@`!z@&p!vf$!#B8$f}!z@<Q9lQ9mQ!+`}&!w%08Q@ZQ!'=#1@^!t1,_Q@a!#C5'p+0!+zg$!{O~!{O7!vX$q!vX+!#6\Xr!{-6pO2S@sQ!#6IDt!v,&\!v,G!vy%@@Q@Y!s/$>Q@?!wP'!'<m2gO!'<m/g!&~1=!'#Y+!#CN,g!#@c$u!sf@!t_&BQ@XQ8`Q6xQ@A!+7d;!&?sN!%[#+!tb%!s;+!&?s71!%;`&@v!#381!w],!#II$F!#k]N!$/<~!$/<M!$-]O!'9`$S@wO!$-]{?KQ?M!$<e&N!w71S@x!#7X1!#7d<!$,i=41!#C6$y!{%%@y!#OM'!$lk41!$Ry&S@z!$-&,;f?fBfFp+03fp+03h!$-&S!&@[;!#4D-!vG3!#4S%!#s-$Z!#rr+!$NdE6Q7c!$NH$a!'9l06Q7`!$M|F!z'F!#e~9jQ!$K/F!$JD[>~Q!+RjF!$7e<!$J:/!'9X&O!$Gha!#7l-!s+$!$GR??rQ1jf7!{^${f1Q1{f5f6O2S@{!$F{53f5O2Q?N!$Fr-6O2f:!#}E-!sd$|f<!$F8$@{Q!':&;!|SI!+O75!s+$!#9Z%8R!+O%,HQ@aQ!+q|-f8p+0!/sj$hp+03[!#9v$>!|C-!#8=&FQ@W!s/$DQ@E!#9v1@bQ@a!sa%!#9`D@aO2S@}!sX9!t;&JQ@V!s/$HQ@I!#gf2!wa&!#|[~!#|[c!#71r!#|['?cQ!#6l]!wo%!$kb'z!#S/0~!#|`,5f8fEp!#|[&\p+03^!#|`0p+03V!wv&MQ@U!s/$KQ@Lp+01b!#CK~?h!$;B0!ww;!#Kt,r!#GDWA0!#Cl45I!#Kt&f2!'UD0!wG7!#Cy&A1!wD%!'8|$8HO2Q@a!+6y&p!#C{;PQ@T!s/$NQ@O!#Gv4!#\i'gO!$2>%@a!s8,p+03Zp!#H-~!#H-7!'C?/!#H'WA2!w=58VO2!#H$DA3!v7&!#`7,!#FR$A4!v:H!w>&SQ!&rN$@QQ@RQ:;Q!'A},!+Y9$Q:=!#4h%YQ:>Q!'?q,f!'?q$!'>=CO!&XO2!'><'h!#iue!,?e+!,@P'@C!s/'GQ!,?W4!#i#0A5!'=d$A!,T0%A6!':M9A5!'=d$A7!sO&7!sO>zO2SA!$ZR%A8!'=d9A5!'=d$A9!sO&9!sx=6!xI$:!sO&:!'<j9A5!'=d$A;!sO&;Q!'=d8A5Q6;O2SA!#=4%A<!sx><O2SA=!sO&=!tr>=O2SA>!sO&>!sx>BO2SA?!sO&?!sx>EO2SA@!sO&@!'>^>O!un$AeQAAeQ:NQA5Q!&F\$!&OcX!&G:'6;!'=D$AB!s@4<!'=D$ACQ!'<q0O3O3SADO2SAEeQAEQ:]Q!'<e'!+d`z!#g1&!+dN$A!$|I@!sK&GO2SAHQ!+dBBAI!';t$AJeQAJQ8`!'7a+h!uL&!+7[p!+7I'@a!u=7@!|C$KQ!+6qBALQ!'9L/0!yo$jO3SAM!':+$ANO4SAOQ!':+-hQALQ:pO4SAP!s?6sO4SAQ!#o1$ARO2!$N25!&~;$:v!$M&&SAS!#[q%!':'&!#:y'!#l3-!'A#$AT!#l3$AUQ3_QAT!#Y+/Fp+03^!#7o0SAV!#;-g!#[o,!#?MD:w!#?MXW!ts0@s!#gx&{f2!'8=5!#;G?Xf0QAUQ3\!vC;SAY!#;71!$Gb&1!#vK,6eQAL!$d4$AZ!$GV$!'0S&AZ!'8h/Q:yQALQAM!'0P5ANO3SA[!&jy+!yC$!&jy'!sE%\!&jy$ALQA\!&jy4AOeQ8`QAPQAR!|r$|Q!'8B,!xH`!#u/N:~!xHY]!xH1_!#mB,{f2!'8D2!xH@^!xH&VQAT!#q6&Z!xC+_!xC/!v>i!#tVN;2!v>Y`!v>1f!{`0!'7Q'Aa!vAIb!vA&T!vA8c!{^2!{V6AO2SAd!'9'0Ad!tX/e!{Y,!'9'-!'8u-!{K$!'8g&!s1%!{=5P!{=%Q!#E?%!'8T$!&uA4h!'8D0AfO2!#Rm2!xHU!'8',!xH;!$;U+;A!xHQSAg!tj,;B!$;U%!{Z/rO2SAhO2SAiQAa!$;cCAj!xD%!xA4!$;]/!vc$:QAfQ;EQ!'6F'h!'6F1!#36~!#36/;@!{vYk!#365Ai!{dIlQ!~d~!~dIH!ulYm!~d;QAh!'7L5!u|@nQ!~G1Q!'5$$!'4Z$0f1Q!'07':4O!'/x&:5!'/pd4!#n{544!#n{96!#n{&Ao!#n{=!#z08!$w],8:!$w]0!~XD!$cmC!#gu[?1Q?n!#UP,;Z!#^>W!#^80;!,\S&3!$br$Ap!$M_'Q1jQ?c!$cQ+!'xb$Q1l!%,z$3!'-u4!yS=!#^e$!#nM26!#EP$q!#nM$AqQ!'/H&fGp+03k!+%]Z!s+$!#mr/!s+$!'/HGAd!#6>%!ta$e!us%!#9,61LQArO1Q!'/6:!#I,$!'/6,!'/$-!#:`$a!#:`+!'-r5AQ!'-r+Q!'-m'!s`$!'-P$ANQ;dO3SAsO4SAteQAtQ!'-?+Q!'-:@!s//!',}&O3SA!&IK$!'+w%!',t6>[O!',C5>^O2Q!',0$O3SAvQ8yQADQAs!x7$!#N^_!'pu6!#L&&!0EJ$!#Nj5!#Q%'!+Ti%Q!'pl4SAw!'+85iQ2HQ;rQ!'+'9!''v4!''n'!''f'!''^'!''V'!''Na>[Q!'$9CAxQ;}Q!'#aa!#Vk'ACQ!&vB0O3O!&vF&AMQ<2O3Q!&um'<6Q!&tw'!&tJ'!&suJ^!&s:&>^!&sm4<:Q>[O4Q!&sG,3O9SAyQ?yQ41Q!&s43!s@$O4SAzO!&s4%Q!&s/1AuQAvQ!&s&'AD!#{?%AwO2QAs!&s&/Az!&s&$Q!&o@<!&T6'!'o>q!'nh'ATQ!{E?!#Tk%{O2Q!'n8ASA|Q<OQAyO1SA}!&n07Q<QQ<RQA}O2O!&mt%A~!$Ku%!&hS&3!1q+5Q!&hP-jQA|QAy!&m`6l!|r&!1t-&!%wU%!&`9&A|Q<Y!to%B0O!&2$%A|!sX%<\!s@&1!&mNN!'pXq!'pF+!#4/&j!#4/C!+3U%Q!'p-4SB2!wh1B3Q!w`0!wC5o!wCBkQB3!wC:!/Dy%3k!wC9B3Q!w;,B3!ss&1!&ljS<X!-9aZ!0RF'3!0RFJ3!0RF>3!0RFM!sR%SB!$,&$!&,U1<UO!&E0R!zC2!&{6p!&z]'B4!z7@!&{?%Q!&z,BB5!z44!&x|3!yx,mQB5!yx/!&x]5B5!ya/5!s\&!ya3SB6!vC/!&x0q!&wv'??!vC@!'Tk%Q!&wCBB7QA}!&j^,!}Q+2fQ!&w7AB7!vN0!&vu+!$[h&B7!vN/7!s\&!vN1!}%@r!&7<Z2!&3l'!0VBJ4!0VB>4!0VBM!,Wl%B8!}%-!&n60!|vF!&v?y!&ui+!~~'!&uW$B9!yb@!0W9&!&uEBB:QA}!&i2,!#85+wQ<p!yb=41!ud&!&tOp!&t='B8!uU?!,\1&Q!&sqBB;!{V0!&re+!&gx&B;!{V/;!uP%!{V3!v93!&go&6!#;H@42!vB&4!vBf!#=q/!$hp+@z!&-O'@y!vQ@!$A;%!sJ't!s=/!s;'v!t81@vQ!$i,MB<!#>+844!&:{%2!#>+0!&g~&B<!wI/<!sP%!wI0!#3w>=3!#3wZ!0]U'4!0]UJ4!0]U>4!0]UM!sR%SB=!#=z7~O!&gzU!z\+=5!&sr@!&oAx!&o/'B=!zD@!+\:%Q!&nfBB>!yc/!&nL,!&fb&B>!yL/>!uP%!yL1!ul/6!ul&8!ulf5!}A9!$K>4!3-R$!&9'/h!sA/!vH@5!}f95!}f4!t],!#bO'5!$s|UB?!}u:8!}u&6!}u1!&8[&B?!wO/?!sP%!wO-!}s@>!}s[:!}s+8!}sK8!}s?8!}sN!3CP$B@!}s7!#8g$=!&g&`!&r@x!&qm+!u?'7!zCD!&rU%Q!&qIBBA!yS$SBB!xH-!y?&!&f90!&psp!&pH'B@!u>@!&p|%Q!&omBBC!{3/Cp+049!{31!|+3<!|+&:!&Nx$BD!un+=!&`G+:!&Of&!sm&SBE!&dl1!s^0!vN/<!vNf9!#4_J9!#4_<9!yBD9!#4_89!#4_3!t],;X!#4POF!&e+,B!|w$:!&e+@!/Wj%4!/Wj$SBG!w'+!&e+,;!wc2!}l%!&e%$BEQ=NQ!&cq7!&if,@f0Q!&j8'!xE$!&cG3!&o1,!&c,,<!&Un'BH!se'!t`$!#5dQ>!uc$!sx$O<Q!&c$]?!st-!yo'4sf0Q!&a>V?Q=M!#7K%=!#7K/!&`{H!0d}%4!0d}$SBI!#8zZBf0Q=W!#8k@@!#7z$J!#8n:!sF&K!#8qI!sU&LO1SBM!#8t:!&\F$BNO!&a?b=PQ!&`iYA!#<5'!%yY'O2SBO!vK%!&`M-!&`C-?!uT%P!vK/!&`9-!sF&Q!sF%!&_|$!&_]-!&_S%!vK'!sU$O1SBR!vH2!&_Y'!2+YKQ=SQ!&_F'!&m1,!&_+$!&ly&!vGV@!sd$!vH$!/[n/SBS!uT$!&^e,!&^[->!uO%TO3SBU!sI-!&^Q,!/[w%SB!yd$!&^6$!&]l-!&]b%!vK'!sx&WO1SBXO3SBY!vQ1!&]k&!/\'5SBZO2SB[O2SB\O2SB]O2SB^O2SB_O2SB`!&]h&BSQB`!&]h'B_Q8`Q>4Q!&\:1A!&\:$!&[v$<Q>3Q!&[\<A!&[\$!&[F$;Q>5Q!&[+/Q!&[#7A!#;Ae>!#;AJ>!#;A3BW!#;5?>!#;58>!#;53>!#Hn4>!#HnVaQ>CQAx!&aE$BbO2O1Q1UQ>DQ!&[-&>GpB!&ZN6!sa,aO2SBc!sa%!&Yo->HQ!&Z5&!&YF8BUQB^!&YF2!s~,OO2SBd!s~$BTQ!&YB'BTO2O6QBU!x{&BPQ!&U&,BJO!&Y?0BP!&Y?5BVQB]!yc2!&Y?2B!&bA'p+048Q=pQ!&X},B\!se3!&X}+:Q=sQ!&Xc,B[!sR3!&Xc+9Q=uQ!&XI&BYQBZ!&XI2!v/,XO2SBe!v/%XQ!&X@'BX!v/%Y!v/'R!u=0M!v/3RO2!&X60!&W\8!sC$!$7u$`!s+$!&WE%!s+$!&W=%!s+$c!&V4Gd!sLH!&W$i!s+$!&U:$g!s+$!/Sg$!&V0$j!s+$k!sp$q!%vP$e!$:H6!%tO/g03UJSBf!s1%V3!s-&T!-Mz&BgQ7VO3SBhQ7W!%tv&Bi!sl&!s/+!%uF'!sp$QBgQ7UO3SBj!s\,!sY-!$wl&!}q&!$7'&!%1xD!,x,:]O6!$6[B!&F-We!&F-0Bk!t6E!$@[D!%2z,!sH:!s=:Bk!s_,]O8!slD!,J?+!%xA96YQ6[O7O!%vPV!$x8&!yq/6a!$9;+?rQ?qQ!$9A$6O2Q?!-01%f5!%vf$Bl!sO&!%vP$!-o['5!-o[$BlO2O2!s=,6!$:E$Bm!s6,`O3O!%v<J!$@a7!%[a$3p!%oC,f2f5fzp!%o1'p+03]!,2O0!tb$_Q1a!%Sw$[!'y,$!%aZ&!#nQ$cO1Q!3ls$!&]j2eQ@9O3SBn!&ZO>!&Z6'!%X6+!%XH'!%XZ&!&Yh'5{Q69O4SBo!s@,4Dg03W2Q8tQ5_Q1gO1SBpO4SBqQ6KO3SBrO3SBsO3SBtO3SBuO3SBvO3SBwO3SBxO3SB!/\<&!&Z95_O!&Z93@:Q!%RR%!&Z-2!s<%!&Z-,BnQ64QBx!%dH+e!&Z-%@8Q@8fA!$]y%@8!vo$!%]]$U!&';;6g!&Y<>@8!%d$'!s1$!&Y</@8O2SBzQ1l!sN'SB{!#d;$!s<,{O2SB|!&Y<$BzQB{!s+$|Q6~!s/$z!&Y<%Bz!&Y<D!uV$!&Y<%@8!&Y<6iO1SB}!tm&>jO2SB~!&Y<w!#8W3Q9}QBh!#80&C0!sE&!s/+!&Yg2cO2SC1!#8>+9}O3SC2!sg+3!sg'3!sg3C1!t7/4!sN'4!sN7j!sN+5!tV4[!&BA+7]O3SC6!sS+7!tK3!s8,7!un7!t5,8!un3!s/,!uH4!u2>!vC&eO2!&]%0zO2SC9!&]%/C:!tr4!u+=!sS,:!sJF!s84!#==+h!ww$!tP&;!siF!tPa!tG,j!tG/<!sN'!tP~!tP&!t1,!s\P<!t:~!t:3!uN>!y$G!zL4!zp6!{<55!t:O8!t:[!#Cx&SC=!#N~8!s$~!s$p!%>wE4!s<'QQ1]f8O2f8!&fZ2b!&fZ-_!&fZ1>w!sW/!sc1O4SC>!%GPd!#G3V?f!/5H,g!/4Q+6SC?!#EaCT!#FO:!#HNF!/7;'C@O7SCA!uTZ7fO6SCB!$ZFe!&RX[0Q>{O7SCC!tSD!%Cb]?2O7SCD!tr[!&TL;<O6O7SCE!t#C!%Lm,!#LNP!wb-C?O8SCF!yn]!s@:C@Q7fO7O7SCG!t'+!-ox&SCH!#Ly-O!%FSjsi2u4__x8!s4$u!#MU/B!&g;E!%OW$!#Lf$4Q1g!&-s-CIQ1\Q?[!sE,`O3O2SCJQBl!sM-KQ?L!s5-LQ!%G'$5O2SCMQ1jf!,cR${f6Q1{f<f=!#N=$!%Gn18!%GD${f=f>O2SC!%Gw/=O2fAO!%Gw,=O2fC!se'f>!#O$$CO!s6&=!#On$CP!#On%CP!$b`,!sH$?!ub1!#P>+CO!#P#+>!/@s->!sz$O2!tT-QCNO2Q1lQCN!&hYb!#PkH!&hq@u!#Q7-!s+$!&hw%B9!%[f%lQ<j!&he2j!sE$!$@<&!#fJ'<h!&ho1<f=f@fDp+01Hp+0!#Mt$cp+03dp!%T$&gp+03hOH!#M@,!&h}}fQ1!&/Y&A5!%%,$CQ!&f;DA5!&f;>!%|i$4!#Pa06QBwQB}Q!#MGN!}%6!#@B$!#I?2bO2SCRQ!/1?+CS!sP3C9Q!#Lm,T!#A3&!sN7!#Lm,U!sN'T!#Am38!sA3!si0!#Ky+V!sN'!sr>S!s/4!#Ey'<!sJ=!s\>S!s/X!se><!s\X!uW+!ui+!u{+!v]4!vG,!s\>S!sA4S!#c62!s${SCW!#E477a!&IV1!#Df,!&m/-CX!#DGd!#CQD!#B]D!#BA~!#BAD1Q9~O7SCY!#@5d!#?fD!#?',!-wi+SCZ!#>}i!&\X4]Q7{QCIQCJQCKQCLQCMQ1jQ?;f;O2SC[Q!&}1':!#<M%\!#:E$SC]QC\!#<P2<!#<P6SC^Q1\!sp$!#<S&;!#<S$?>O2O2SC_!#7V%?9!&o4<!sx1`!#<9iJf0Q?@Q??!#;T%m!#;T,!&}E/8f9!&}I,!&}:%p+03ep+03fO@!#;EQ!&oP6@9!&oP'@9!&oP,Ca!&IS1!sQ%6!#:N/>\QBv!#d1/!&oP$MQ5Mf@!&oP&M!xd$!t?$@C!&I7;AF!&oP5M!&oP+M!&oP+?SQ?T!sY$p!-lrV!#=e&CQ!&mlDA5!&ml>!v2$!&ml-BnQ>]QBuf5!w'3>[O2Q!vs9!&ml-BnQ>_QBt!&mlPg!&mlAAHO!&mK=e!t5,3zQ?VQ?!-w_+?!'D>,@G!#i6;AG!$%h+!#i64?!'CL+!s1$!%9Z2!#@F1!#f,4CR!#?}-b!sE6!#?t,c!#<'3!sW8!#?b+d!#<A3!sW'!sr+7^!sr4^!s/E!#>3'!sA6<!s\W!sS>!sw>!t1c!ui4!w%,!vG+!#Cw4!sA+d!s\6!#_$~O!#]x-!#?6D!#>l~!#>lN!%loD!&sLf!#?9,!#V#4!#=|q!#<e$3!#UC2eQ1\QAp!sE,!#UC%f!s8&4Q1b!sW0g!s?&7!#T'%h!sB-iQ1\Q?LQ:2O2SCjQ!%uK$1yO2Q?J!#Tt+;!/F[%!#>p'!so$kQ!'=K'?>!#?=2=!#Tg;k!#?:+<!#Tg-<!#Tg51{f;f<O2SCl!#Tp%l!#Tpn!#?QF1lQAF!%X-$Cm!s1$[!#>}$!#?\+!#7e-f2f3f4f7fDp!&[j&Xp!$#,'p+03^p+03_OA!#<d5!&v#E!#<l-^!#SHD!&v#=!#<'$_!#<'0`QBs!#9VA7QQC6!#8J%n!s:,!#w/%p!#9a-o!#4a&!sN7!#9j,p!sN'o!#5g2!sW0!#9j+q!sW4!#67'!sr=!tT+!s/,;!sA=<!s\X!s/G!seP<!s\F!uW+!ui+!u{+!vG>!s\>n!sA4n!#R`~!#R`0r!#9t~!#9t~!#9t?!#9R,!#P&~QCeQCfQCgQCiQCjQ@|Q!#N7o!#5YT!#5T8!#N:-A!#Ic3^!#Ic<`!#4^/BoQBrf!4wZ,!$3J'!&}x$!sg5Bo!sg1q!&~^%!sg+;!sg&Bp!sg:q!#bR0!&~c0e!&~c%?dQ?d!/5Z'?dQ!#=g&Q5V!#O&;85!#O&4?d!#O&'!s1$!#O&&jQ?m!wV+85p!%{y&[!&nOR!#9G,!&z/CA5!&z/>!w>%?!v=1!&z/+Q?pQ?s!u&%1lQ85!%Ny%!u526!y0?6>!y0<!&v7-Bn!&v72e!&v7/dO1!s0,!'=8'!sB-!&v70e!&v7CfO!&v7;dO!&v72!s8%!v3'tQ?u!|g,!st'p!'/0+!x>Z!wu&AO2SCs!&sgDA5!&sg>!w$%D!w$1!&sg+:!ywHs!&sgDA5!&sg>!tT%!&sg,Bn!&sg<!&si-!s_$!$@h%|QByO3O4SCteQCt!&si2fQA5O!&siNBq!s/'oQ!&sC-O3SCu!&sE0fQA5QCuO4SCveQC!,yk$E!$R\'3i!&sE$Cw!&sE=i!&sE$Cx!&sE$Cy!sG52SO2SCz!&sE$C{!sG6UO2SC|!&sE2C}!sQ6QO2SC~!$^}'!05p%3SD0!%yF$D1O2SD2O2SD3!$FL$dQ8`QCyQD3p+0!/5t$C{QD!&sa+C}QD!{G$aQ8`Q!so$p+03`!&sE9C!$UD&AI!&pv5Cx!sD,!&pv4Cz!sb-!&pv3C|!sD,!/3M4C~!t$-!/3E7D4eQD4eQ8vQAI!wc&yO3SD5eQD5Q!&pp@@uQ!&U0/9:O2SD6O2SD!'V-$!#Lr&8oO2SD8Q1lQ8o!&pi$D9O2SD:!sp'}Q1lQ@a!si&;O2SD!/,y0AKO2SD=Q1lQA!-Eq$SD>O2SD?!t81HO2SD@!t8$!-Gc$SD!t=$!&q{&A!0yZ$v!u&'!sp%CO2SDD!sp1pO2SDE!sp$p!&ow$DFO2SDG!yL&!t8$IO2SDJO2SD!tn$LO2SD!sQ$NO2SDOO2SDP!&ow3!&#n$!%jl7Q@eQ@hQ!%sR3!&i$$D!-Xc$!&i$+Q@iQ@k!%tD%RQAT!&bF'^p!&$B4!sZ'lQ@m!sZ%9k!sZC!&bz'DOQ!-x&1!&`&&AUQ3p!sn$!$M2'!0~b$^!&`,<!$M`0bO!-v<8DNQ!&`;'!&&N&Q@rQ@tQ!&#L38`QD7QDMQ8`Q@uQD6!t='!&\r2iO!&\r/i!#:H$!-~Z7!&\r7iO1!scB!t\&:QDL!s/$8QD9Q78Q6rO!%m#&6s!%m#d1!%m#6!$h0$!%m#'<zO!&\j?1]Q!#wV,!#vz~!#vz~!#vzX!#v[~!#v[7!-q#+SDQO!#v[~!#v[2C[QC]QC^QC_!y/&?9!#\o<SDR!#N-m!%oY-!5G|$DS!}7%DS!$q%%3!$2+-x!&^n1@fAfDfHp+03hp+03jp+03kp+03l!#uVS!&^|]!s%%!#VJ$!+/'+!s/@>!,7%,!|r,>!#Uhe!|-f!$B\f!$B=D!$A^D!|--!&_&-!|#d!$?[%!s+$!$?SWCeQ7|!#g:+Bm!%xi-!+#W'3Q!+#N75f9O2Q?9O3Q?:Q?<Q1\Q?!5Sj+f9!#g]$81!s]%lQ80!&_OH!}:U!$<fDAUQ1lQ:a!$<^1:aQAT!#;/,!}X':_!}X-5f7f:p!4'y&!}R$!#Xs+b!'~M/!#;^&<QDKQ8`Q@}QD!/0w2!&0V$!-rv4!#<~7ATO2!sU9!t8&?QDJ!s/$=QD>!~A+!xW4!#`=~!#`=~!#`=K!#9d~!#`=5!#95o!y$$!zD6A!%&A,f5f6f7f:!&%o$[!z>+`p!+,t'!#`=0p+03X!y;&BQDI!s/$@QDAp+01d!z'&A0QA1!|,+1^Q:a!z-$Q:a!{M,!#GT6DDQDHQ8`QA4QDC!#Ij-!st,v!uF&!#tX$AT!s8,p!&cV+!#Ge6A2QA3!sn&!#El$!s_'!snJ!tr&GQ!&=p$DEQDF!&\11h!&\1Ah!&\1]AL!&ZX$DT!#5O$DT!&VG:L!&ZX$DU!sO&U!sO>zO2SDV!sO&V!&ZX:L!&ZX$DW!sO&W!sx=61O2SDX!sO&X!&Xd:L!&ZX$DY!sO&Y!&ZX:L!&ZX$DZ!sO&Z!sx><O2SD[!sO&[!tr>=O2SD\!sO&\!sx>BO2SD]!sO&]!sx>EO2SD^!sO&^!&ZXCD_eQD_!&ZX$LQADO2SD`eQD`!&Y3/!-x|&Aw!%3f/!&WE$DaeQDaQ!&WE-!%|2$NO4SDbQ!&Tz-!s?$:pO4SDc!s?6sO4SDd!#TM%e!&U;4!&U#<?QQ3_Q?P!sR+!$PJ&3`!};9WQAX!s^&\!s^G!&Q}=|!$Ov$Df!&Q}0Df!&Q}4|!&Q}/!&Qo-!vQ%!&Qa&|!&Qa7Dbe!~O$cQD!-[<$!&Qa+QA]QA^!uG&VQ?Pp!&FI%\!uB&SDg!u}7`QAb!s\&T!s\8h!u{2!us6AO2SDi!&LB0Di!&LB,Dj!uv,!&LB:!uv$!&LB'|!&LB7Dc!uv%dQ!&LB@j!&LB0DkO!-]`&AgQAj!uf%!uc4!&Id6Dk!&Id/j!&Id-QAkQAlQ!vv9mQAnQ!v[1!&DV/2!&DV-<J!#VU'<K!#VUd6!#VU66!#VU0=;!#VUC!&DJ2!#B9D!&D'D!#M0~!#M0,Y!#KzM;!#{P~;\QCI!#B9%?^Q1\QCh!#Jb+7!$3A-7!$3A1!+;p$Q1lf7!$cV$!&EE?!#ByX1lQB@!#JS$B@!#Ty%8!$KQ-!&Ef&DfFfIp+03m!#]9$!+%X-!&Eo~!&Eo,Di!&Eo$DlO2QDj!vE%!~Z71LQDl!&Eo=!#9a$!&Eo9!#45$a!#45+!&Eo5Dd!&Eo6!#7g$sO4SDmeQDm!&Ea=AuO3SDnQ!&DU1mQB2!&Bp5kQ2HQAyQCu!&>1:CuO4SDoO!&>19!t8%!&>14B2!&>14Do!&>1Mn!&$De!-KR+!-L:'?!se&!%M[8!-Lq&Q!-Kb4!%Lk0Dp!&9DA40!&9DAlQDp!&9D9n!wc&l!%oG0!&2a&Dp!%g:,Dp!sP%!&=QEB!0ag$!,c\J!2PY%3!2PY$SDq!%^,Z!2P\'3!2P\J3!2P\>3!2P\M!sR%SD!4y`$!%^37!5pJ$DsO!&9~`41!znfn!%Us88A!%U,'Dr!z}@n!%UZ7!s=%!s;'v!t81!'lH'n!%UZUDt!{m=!vq3!{d0oQDt!{d/Dq!{M5t!{M/!'L{$!{M5!wJ&!&2U$1!tW/!-+f0!tL/40!sV$!&0V,!-$i+!&9-':!%q/-:!s\&!tL1!|WJ!2Rm%4!sa%SDu!|W[!2Rp'4!2RpJ!,yJ%!|W9!sC/!%ggC!sR$SDv!|W=!,tC$Dw!|WT<IQB<!&7\<!sx3!x803!}4&!,}?p!,|l'Dv!|}?!,}H&Q!,|<ASDx!{R0u!z++!&7\&Dx!{R/!yL$3!&7\E!,|r~!,|r9!,|D'DS!v9@!3h:&!,{iBDy!}?0!,{i+!&6L&Dy!v9/y!uP%!&6LK!}=-!2VN%4!2VN$SDz!}=[!2VQ'4!2VQJ4!2VQ>4!2VQEAq!}-7!,vT2!|zF!&6W1!}p%:!&>5A7!y`&9!y`f6!%ivJ!v4%!%iv-Aq!z0@6!#;B7!s=%!s;'v!tQ1Ao!#;3O{!}|0z!zi+!&7i&D{!zi/{!vY%!&7i3!&,i+!,x7+!%j7'A!#9l-A!z+$!&4&JBG!{7[!2Wz'4!2WzJ4!2Wz>4!2WzM!sR%SD|!#9N<?!&4&`:QBF!w~/!&&R,!&2#0!,tOp!,s|'D|!zt@!,tX%Q!,sLASD}!yr/}p+04;!&2#5!&'],=Q=FQ!&'M'SD~!,oF2!sQ/!v#/!,t;p!,sh+!xa'!,sV/!v38!,tP%Q!,sDBE0!&0O,E!x]$<!&0O5!&/@,!&05$!&/A+1!&0$'D~!&0$<!%}N+@f0!%}M+!vm$!&0$4!,oQ+!&0$$!,oA'!y{$!%}~Rp!&/+'!&/p`!,lh,!x/+!&/p[AQ=QQBO!&/a@=[!#4?'!,e0%!#3S0!,dS02RQ!,d:&!#3;C!2U>%SE!#;[6gO!&-=ci!&-=ZCf0Q=j!&-'7=n!ud/=aQ=q!v:&!&,eBA!ud'2O!&,e3!,`s2!ud9Q=VQ!&,\'BI!z^+!&,\$V!|<'1jQ=XQ!&+l4BJO3SE!u4/pQBKO3SE4Q!&+Q:BMO3SE5!&+:2!&2{2SE6O2SE7O2SE8O2SE9O2SE:O2SE;O2SE<!,bs'XQE<!&+1'E;Q!&+17C!&+1->!&+1@C!&+1-=!&+1IC!#5re@!#A9J@!#A93BL!#66?@!#A98@!#A93!tQ,!&+1'@!#UUUE=Q!&'~OE=Q!&'sWE3QE:!&'s2E=Q!&'h&J!&'h,JO2O6QE3!#7n&nQ!&$_,=`!#7\&Q>M!&'`3E4QE9!y:2!,]y3qO!&'`,:!&'`1E8!se3!&'`+<!&'`1E7!sR3!&'`+;!&'`-E5QE6!&'`2E=Q!&'U&M!&'U,M!ut%5!t%&E!u20E!,\]+!sU%E2!&'U~!&'U~!&'Upi2v3Hs!uz%v!s+$qi2w3Ef!1Ge$wf0O1!2GD'1021112=11!2GD'i2x3Hn!,Zj$x!sSEy3A1!t;%yi2z2H!#o9$zi2{4RD7!s@%{i2|3C!s3&|i2}3C4!uH%}i2~3C3!$R2$~i303C0zpB2130!s+,2pi313C2!x%$3!,]#&323FRI!s9$2i333Pz!v7$33i343Pz!xD$34i353Pin!s3$5i365Pstrm!s5$6i372PS!s2$7i383MO!s?%8i391T!s1$9i3:3MZ!s>%:!s9';3_H9pB013;i3<3HGR!s3$<i3=3_H8!s3$=!x:7!x`/i3>3_H7!sS$>!sSE?3_H6!sS$?!sSE@3_H5!sS$@!sSC!sF+0!ss;A3_H!yR$3A!sSEB3_H!}N$3B!sSEC3_H2!sS$C!sSED3_H1!sS$D!uwEE3_H!s3$3E!sSEF2_H!sR$F!sR?2!sR$G3Hfl!xv$Gi3H3HIN!s`$Hi3I4HOUT!s4$I!uDEJ5H!zG%013J!tqEK3HPB!sS$K!sSEL3HHD!sS$L!sSEM3HPV!sS$M!sSEN2HW!sR$N!sREO2HS!sR$O!sREP3Hsp!sS$P!sS=i3Q2RF!wB$Qi3R2Ch!s2$Ri3S2Cp!s2$Si3T2Cw!s2$Ti3U3Hol!s}$Ui3V4Hao!y&%V!wfEW4Eout!sT$W!sTEX3Ein!sS$X!ucEY2Lh!sR$Y!sREZ2L!v6%Z!sRE[2Lw!sR$[!{,E\2HC!sR$\!s+$Bi3]2MF!s2$]!t8C!sL$C!sLH!}`F^3HR!tY%^!sSC!wNC!sl$E!sLHF!xBE_2Zs!sR$_!sxHR!v/HS!sLHT!x/C!v{%i3`2MP!s2$`!w/Ea2M!}F%a!tRH!#66Eb3Hpb!sS$b!syHF!syEc3Har!sS$c!sSEd3Hsc!sS$!#Bc?!{X%e4El!2U=$3ei3f3Eh!s3%f!xxEg3Ew!sS%g!sS=i3h3HS!#;A$hi3i3HRZ!s3$i!t/Ej2H!#8'$j!u>+0!u>9!sX$ni3k4Hni!#;T$ki3l4Hni!st$3li3m3Hpd!s3$mi3n3Hao!s3$n!sb$mi3o3Hs!#50$!s?$2li3p3H!#_7$3pi3q2Hf!s2$qi3r3P1!uJ%ri3s3P1!tB%si3t3P1!sY%ti3u2P!#=^$ui3v2P!#A8$vi3w3HDI!s3$wi3x1X!s1$!2t\$Di3y2m!su%yi3z4reg!w'%zo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma pend0_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS regs -> getr regs 12 = zw 0 -> getr regs 11 = zw flush ->
  getr regs 14 = zw (cs_avail_in (ds_strm X)) ->
  (cs_avail_in (ds_strm X) = 0 -> flush = 4) -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x1a0)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS R /\ getr R 12 = zw 0 /\ getr R 11 = zw flush /\ getr R 10 = getr regs 10 /\ getr R 13 = getr regs 13
    /\ (forall r : reg, reg_in r [12; 14]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P12 P11 P14 Hai4 Hai. open_di HDI. open_hregs HRG.
  destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz].
  - pose proof (Hai4 Hz) as Ef. rewrite Hz in P14.
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat); (12, ELit 0); (14, ELit 0)] 12%nat
      [true; true; true] NoReads NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat); (12, ELit 0); (14, EVar 36%nat)] 12%nat
      [true; false] NoReads [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma pendnz_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS regs -> getr regs 12 = zw (ds_pending X) -> 0 < ds_pending X < 2 ^ 63 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xf0)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P12 Hpd. open_di HDI. open_hregs HRG.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 36%nat)] 8%nat
    [false] NoReads [(36%nat, 2 ^ 63)] [ds_pending X].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition fpa_pc (X : deflate_state) (pz pc : word) : word := if fp_len X =? 0 then pz else pc.

Lemma fpc_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS regs ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xf0)) : word) m s6p_rom) (mkst R (fpa_pc X ((waddr! (AddrP.f_deflate + 0x170)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS R /\ getr R 10 = (if fp_len X =? 0 then zw strm else zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))))
    /\ (fp_len X = 0 -> getr R 11 = zw (cs_avail_out (ds_strm X)))
    /\ (fp_len X <> 0 ->
        getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 18 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x11c)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X HDI HRG Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (DeflSlow6_6p.fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  pose proof (zext32_small (fp_len X) ltac:(lia)) as Hzx.
  unfold fpa_pc.
  Local Ltac fpc_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + run 30%nat [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fpc_fin R Hms HRG HR Hfr.
    + run 30%nat [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fpc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + run 30%nat [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fpc_fin R Hms HRG HR Hfr.
    + run 30%nat [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fpc_fin R Hms HRG HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition fp_tower (M0 : word -> option byte) (X : deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X) + len)) in
  let M4 := wbytes M3 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5.

Lemma fpd_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS regs -> getr regs 18 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 31 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x11c)) : word) M0 s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x170)) : word) (fp_tower M0 X len) s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS R /\ getr R 11 = zw (cs_avail_out (ds_strm X) - len) /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 M0 X len HDI HRG Q18 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  apartF 1%nat 6%nat A16.
  unfold fp_tower.
  Local Ltac fpd_fin R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat)] 30%nat [false]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 31); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fpd_fin R Hms HRG HR Hfr.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat)] 30%nat [true]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 31); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fpd_fin R Hms HRG HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition avail_pc (X : deflate_state) (pz pnz : word) : word :=
  if cs_avail_out (ds_strm X) =? 0 then pz else pnz.

Lemma fpe_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS regs -> getr regs 11 = zw (cs_avail_out (ds_strm X)) -> getr regs 10 = zw strm ->
  0 <= cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_status X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x170)) : word) m s6p_rom) (mkst R (avail_pc X ((waddr! (AddrP.f_deflate + 0xd98)) : word) ((waddr! (AddrP.f_deflate + 0x1a0)) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (cs_avail_out (ds_strm X) <> 0 -> getr R 13 = zw (ds_status X) /\ getr R 11 = zw flush)
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P11 P10 Hav Hst. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_status C8.
  unfold avail_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in P11.
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, ELit 0); (10, EVar 35%nat)] 6%nat [true]
      NoReads NoBounds (@nil Z).
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (10, EVar 35%nat)] 10%nat [false]
      [RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)] [cs_avail_out (ds_strm X); ds_status X].
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [intros _; split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* unit-d (finding 4,           ): fpc_blk / fpd_blk with a2 at the end, the pending count left by the flush. The
   zlib header path uses a2 as s->pending, so deflate()'s walk at status 42 needs it once dliveh no longer pins
   pending = 0 there.
                     , zlib 1.4 (plain listing                     ): the flush starts at +0xf0 (the return of
   _tr_flush_bits at deflateResetKeep+0xec), the copy's memcpy returns to +0x11c (jal at deflateResetKeep+0x118), and both paths reach +0x170
   (through `sext.w a1,a1` at +0x16c) with a2 = pending (ld 40(s0) at deflateResetKeep+0xf4) or a2 = pending - len (deflateResetKeep+0x150 / the
   li a2,0 at deflateResetKeep+0x160). The length lives in s2 only (1.3.1 also kept it in s3), so the s3 conjunct and premise go. *)
Lemma fpc_blk_a2 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS regs ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xf0)) : word) m s6p_rom) (mkst R (fpa_pc X ((waddr! (AddrP.f_deflate + 0x170)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS R /\ getr R 10 = (if fp_len X =? 0 then zw strm else zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))))
    /\ (fp_len X = 0 -> getr R 11 = zw (cs_avail_out (ds_strm X)))
    /\ (fp_len X <> 0 ->
        getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 18 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x11c)) : word))
    /\ (fp_len X = 0 -> getr R 12 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X HDI HRG Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (DeflSlow6_6p.fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  pose proof (zext32_small (fp_len X) ltac:(lia)) as Hzx.
  unfold fpa_pc.
  Local Ltac fpc_fin_a2 R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + run 30%nat [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fpc_fin_a2 R Hms HRG HR Hfr.
    + run 30%nat [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fpc_fin_a2 R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + run 30%nat [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fpc_fin_a2 R Hms HRG HR Hfr.
    + run 30%nat [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fpc_fin_a2 R Hms HRG HR Hfr.
Qed.

Lemma fpd_blk_a2 : forall regs m1 M0 X len,
  DI m1 M0 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS regs -> getr regs 18 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 31 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x11c)) : word) M0 s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x170)) : word) (fp_tower M0 X len) s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_2p.FXG.Walk.HREGS R /\ getr R 11 = zw (cs_avail_out (ds_strm X) - len) /\ getr R 10 = zw strm
    /\ getr R 12 = zw (ds_pending X - len)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 M0 X len HDI HRG Q18 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  apartF 1%nat 6%nat A16.
  unfold fp_tower.
  Local Ltac fpd_fin_a2 R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
    split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat)] 30%nat [false]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 31); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fpd_fin_a2 R Hms HRG HR Hfr.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat)] 30%nat [true]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 31); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fpd_fin_a2 R Hms HRG HR Hfr.
Qed.

End Walk.
End FXG.
