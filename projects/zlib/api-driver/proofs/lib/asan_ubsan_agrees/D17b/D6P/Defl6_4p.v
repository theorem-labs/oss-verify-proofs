(*                   (zlib 1.4): the P twin of flush's 1.4             (                                ) on the dsl plain 1.4 image, by        's route:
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
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_2p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6_4p () := KReplay.lz_vm "#$w?C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C!tR[4D17b3D6P9DeflKit6p2DI!suj6Apip8DEFL_K6p!s{e8!s{$_1p4FR64C<!svj4p3FXG4Walk6FPREGS!xc25Logic3and!x~4!sA%2eq00C8!xv[PropExec4getrK!zRD!{g>1Z!{`/!tp-4True01C9!trZ2E1:SymEx2Expr2zw!sp_8DSLayout6p_strmC56Stdlib6ZArith6BinInt1Z3sub!sC<2lt!v#@1!s`>eC!}kx:ds_pending!uJ=pow!tLy<cs_avail_out!t1y7ds!wx%!t+x>!v],!u9$!va<add!sC=mul!tm}lit_bufsize!x3}tota!x3$!#3s9x00I!#3sZ6CatSim6msteps!#90b2DP5DPImg5psegs!#5Yemkst!#8xd6Segs6p7s6p_rom!#9qk2p8fp_tower!#>W;4bool00!#5w^9!#6i$Tac6reg_inK!t;<list!#8B3!sF31K!t{A2!t{_7BitsLib2BR!#?moFd!supRZ!}gy9ds_wind!#7|z7ds_prev!t+}head!v:~_!#6'}ds_hash!t1%!{&f6BR_out!#@kg;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#A5'bufC!#KK7notK!#QIB2!vDf5cell!xyi8p!#5w%!u/<3na!#:c>!sE$1!{Zl6ZIface7arr_len!s~xget!#M8jprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#D+e<DeflBlkApi6p8zsl_outA!#?4n6RZmisc!syo3CST!uqr5rod!#Ynf!ts-GDo!|>s3arr!#>]x8cs!yi&!#P;:6of_natC!#6P;length!tmy:cs_out_rev!#8:76eq_in!#G+o<region_fact!}ni6zp!#Ahc!sr'5zp_in!ufo9dsh_flush!s|o8!#?$$_iC4!yn&9micromega;ZifyClasses;rew_iff!xP7Peano2lt!siB5mkrelI!#;`?0!{E34Znat5Nat2Z6inj_lt!#aJ72eq!#^c4!sb-9is_nonne!#]c<>pow_po!sN'I!#bY<0!sj<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xr$!#lN=!#S@$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#X[A1!sxA=!sx0C!xo<4find!#9O;3fs!#9l,5Lists7ListDef3nth!x;=prod!#rOf!#>h/3ZRFK!tAA1!uB=sndC!#nt?;bv_unsigne!#:mj6Apip4dp_S!swo7dp!#iV`!sz65d!#:tm!sx+za!#HEip_zalloc!totf!toh8zp_zfree!tne!#y5'9frame_im!#:O82or!|olSlow6_1p6wf_lbsC;!s|_2DP2Zd4DS6p<ds6!#V+'!#UEe4cell!tll@!tl/_out!t$zbu!y{i=zsl!#v9,!syg<zsl_next!sxl!ts$!#ry'!#JP78!#JP$_r!#{_?3!#7S@4BvWf!#GUoapart_ij!u}_:FillWinMem5!sv$!#;Hq:zr_!#M3$s!#E6;8eqb_spec!#=4;7reflect!#E{=3eqb!#u~[7CatExec6wbytes!$67:?!s<26BvBase=Z_to_le_!sc$K!#?e96Forall02I!#3]^!#tp$8sidecond!#uf`!st+c_deno!|^`!#vZ+3mkE!#@c<app!t5i6NoVa!#dy`!ss,2F!#yOi3F0'K!xOo5!st_!$2z,4expr02!tjp1K!$?H?5Instr;branch_!sX$!tNq3!stf6!#4L$!$7&`!#>+%<cell_read_at!#R@?3!sD@2!#OoD3!sIE2!#P:H!$76<6modulo!sF<9mod_small!#YdA9and_morph!sOB6eq_if!#qY88!#[8$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#\6DappK!#R8?!#Xg/!w[E5Psatz06!sOK2!tLN1!#Y1E8!yMI3!sqF5!zcE7!$4Jd3rdnC!#5{h2ed!#xTC1!#>\Rbytes_le_to_Z!vTF!~9F5!y3K4!sr>3Pol!#\bF4!u&F6!#A+B1!#@6e9scs!#@7n=!tj%_of_rev!#fJ73and01!#<qo3!stp1!v%i7pins_okI!tjo0!zdK!{5L7!~Fkvv!vVi8vb_go!#E]k8f!sup7rg!su$I!#A]l!#K6f7flat_ok!sqf6sok_ok!#79J>Riscv!sE+8store!tXb!w5,>symex_!s{'!#^C2!#tI%e!#s_Ee!#?]A7!#uX%!#CA<to_na!#5~i8!y]&!zTj;!vE&ou!#|sf!#b\'3dfC!#J-e9sym!$`k%!#8Fp<!stp4!~2gsentry00K!srm1I!wIp!#3uf3run!zxj!uZ$!ti%!$fw=N00!#aA@5bv_eq!#6Hfregs!#6Hj_reg!#9ojchang!$CS`!st-sr_pi!$G#`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#GDd!vF+_lo!#og_!#4`,6szwrap!#rYo2p=!#eG&_sx3!$j|82ex!#GGj:!$[7$_sub!#L}E7!#uW75False00".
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
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition FPS (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell DPImg.psegs m (SP + -8) 8 (bv_unsigned (getr regs0 1))
  /\ cell DPImg.psegs m (SP + -16) 8 (bv_unsigned (getr regs0 8))
  /\ cell DPImg.psegs m (SP + -24) 8 (bv_unsigned (getr regs0 9))
  /\ cell DPImg.psegs m (SP + -32) 8 (bv_unsigned (getr regs0 18)).

Lemma FPS_write_other : forall m regs0 (b : Z) bs,
  FPS m regs0 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (SP <= b \/ b + Z.of_nat (length bs) <= SP - 32) -> 32 <= SP <= 2 ^ 63 ->
  FPS (wbytes m (zw b) bs) regs0.
Proof.
  intros m regs0 b bs (C1 & C8 & C9 & C18) Hb0 Hb1 Hd Hsp. unfold FPS.
  repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia | lia | cbn; lia]).
Qed.

Lemma FPS_agree : forall F m m' regs0,
  FPS m regs0 -> agree_out F m m' -> disj_franges F (SP - 32) 32 -> 32 <= SP -> SP <= 2 ^ 63 -> FPS m' regs0.
Proof.
  intros F m m' regs0 (C1 & C8 & C9 & C18) Hag Hd Hsp Hsp'. unfold FPS.
  repeat split; (eapply (cell_agree_out DPImg.psegs F m m'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | assumption]).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fpn_a : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_4p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_flush_pending) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) M s6p_rom)
    /\ DI m1 M X /\ FPS M regs
    /\ getr R 8 = zw S /\ getr R 9 = zw strm /\ getr R 2 = zw (SP - 32) /\ getr R 22 = zw flush
    /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrP.f_flush_pending + 0x24)) : word)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_state) C56.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 18)) as U18.
  apartF 0%nat 6%nat A06.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat)] 20%nat NoDirs
    [RVal (EVar 32)] NoBounds (@nil Z).
  clear_aparts.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KFrame; KFrame; KFrame; KFrame].
  ex2. split; [exact Hms|]. split; [the_DI|].
  split; [unfold FPS; rewrite P8, P9; rewrite !u_zw_small by lia; repeat split; frame_cells|].
  repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition FPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (9, EVar 35%nat); (2, EAdd (EVar 33%nat) (ELit (-32))); (22, EVar 34%nat)].
Definition FPREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 9 = zw strm /\ getr R 2 = zw (SP - 32) /\ getr R 22 = zw flush.

Lemma fpn_c : forall regs m1 m X,
  DI m1 m X -> FPREGS regs ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_flush_pending + 0x24)) : word) m s6p_rom) (mkst R (fpa_pc X ((waddr! (AddrP.f_flush_pending + 0x90)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ FPREGS R
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 18 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrP.f_flush_pending + 0x48)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI (P8 & P9 & P2 & P20) Hpd Hav Hpo. open_di HDI.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (DeflSlow6_6p.fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  pose proof (zext32_small (fp_len X) ltac:(lia)) as Hzx.
  assert (P2' : getr regs 2 = zw (SP + -32)) by (rewrite P2; f_equal; lia).
  unfold fpa_pc.
  Local Ltac fpnc_fin R Hms HR Hfr :=
    exists R; split; [exact Hms|]; split; [unfold FPREGS; repeat split; reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + run_gen FPINS 30%nat [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fpnc_fin R Hms HR Hfr.
    + run_gen FPINS 30%nat [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fpnc_fin R Hms HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + run_gen FPINS 30%nat [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fpnc_fin R Hms HR Hfr.
    + run_gen FPINS 30%nat [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fpnc_fin R Hms HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fpn_d : forall regs m1 M0 X len,
  DI m1 M0 X -> FPREGS regs -> getr regs 18 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 31 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_flush_pending + 0x48)) : word) M0 s6p_rom) (mkst R ((waddr! (AddrP.f_flush_pending + 0x90)) : word) (Defl6_2p.fp_tower S p zp M0 X len) s6p_rom)
    /\ FPREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6_4p ()) [] "#2|gp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007AS1Eg008VS1Ff3f2f1O<g009fS1Gf5O1g00;AS1Hg00;\S1I!tf%<6S1Jf6g00==S1KQ!up$=`S1L!tu$S1Mg00>>S1NO3S1OO2g00>ZS1Pp,1SO1O3Q1HQ!ss$Q1Jf6Q!si$Q1LQ11Q!v=%QO1S1RQ!sg%SO2Q1Pg00?dS1Tp,1p!v%%U!so>!w5,V!sl&W!sl'A0S1XQ1X!u{$!sS$!wD$YO2S1Z!s6$!wY$[O2O1S1\O3!t0<1Q!xg%]!t8%^!t8&_!t8$p,5flushO1O3O2O2!sl,7!sl1!ub$`O1S1a!sg&b!sg$f3!vI&g00AMS1cg00AiS1df4O2S1eg00BGS1ff4g00BcS1gf5O1!t9%cQ1gf6!x-$DDS1hQ1V!v~'!s%+!v>&i!s,%jO1S1kO2S1lO2!vu$f!xP$DaS1mg00FDS1nf7!sS%o!t2&oQ1l!t?%fQ1dg00GbS1pf8O1!s:$g00IGS1qQ1pf9O1f8!xx$IdS1rg00JAS1s!zM$O1!tk$!xh$tO2S1u!tQ'!s|%KfS1vQ1nf:!tM%w!tM&wQ!uP&!x&$xO2!t-$MIS1yQ1>!s%$Hg00McS1zg00NlS1{g00P9S1|p,2fxf?!wQ$<!wQ'!s%/1!s+'1!s8-!vD$}O1!s$%S1~!s1'!s9+20!x3%21f=g00Q@S22O5Q!t?'0!t?7!t9/!sx63!sx&4g00RQS25!~/0f=f<f;O6Q22O5!{x&Gf0O1Q16Q15O1S26Q1Ig00SeS27g00TES28f0g00URS29Q2!{=24O1S2:O1!tE$Q!sG3]!s?;!uB+!yo%2;O1S2<!sT;1Q!sG%=!su>iO1S2>!sG&g00V2S2?Q26!|a$!s$&S2@!xd$VRS2AO3S2B!|w,2f1O2S2CQ1JfAf1O2O3!#67$i201rpB1120O2O2i211RpB0121O2!sH%!s+Gf0!t9,8Q1O!~U&!#5959Q!#4s$U!s>5WO2Q!#3k09Q!#3H;!sa-:!sy::!sy7:!sy9!sG,;Q!#3{&7!u3+cQ1df8!~#$f8Q1gf9!#3d/!y7$!#32+:Q1mQ1nf;!xk%D!sN%2D!#3$/Q1pf<!~{&Q!~v%=O1f<O2Q!~R0Q!~M%>!sr%E!sr&EQ!~B%Q!~=-Q1zQ1{!|m+CQ21fAQ!}%224Q!|C3Af@f?!|C726Q!yY+!yP%E!yP/!yK,!yFa<!x,:=!x,7=!x,;!s_->!s_7>!s_7!sE,?!xd+;!xd1!wW$ff<Q1gf=!xd0>!xd1>!xd&?!wp%F!wp&F!xd4@!xd1AO1f@O!xd9B!sr%G!sr&G!xdEGQ21fE!xdFEfDfC!xdII!xdw@!wk7A!wk$S2H!wn2S2I!sK,B!wq+>!wq1?!wq%?Q1g!w'%!wq+A!wq1A!wq&!v}&J!v}&J!wq4C!wq1DO1fC!wq:E!sr%K!sr&K!wq&fDQ!#EXGQ1EQ1FfHfGfFO<!#=C$W2S2L!xK$!#;h72!#@R0!#=5&2<O1S2M!#;~0NO!#<93O!s}7!s/$2NO1S2P!sW3Q!tV9!sO5Rg00X9!u_=O6S2S!v+1Q1ufHfGO;!up%YHS2T!vTMIfHg00ZWS2UfGO1g00\7S2V!s2&]US2WfGO1Q1nfGO1O?!#34&Cg00_3S2X!sD$2X!#B`%!#46+Cg00`SS2Y!sG%Y!sG-IQ1CQ1s!s~%!#CB&!#:;$!}W@LQ21fJ!}WFJfIfH!}WIN!}WAf0Q!y^%2OQ2QQ2RQ!wE7JfI!wE$Q!w@OLfKQ2UfJO1Q2V!s,%W!s,$1nfJ!w10Q2X!sF%!w+6Q2Y!sB%!w#7J!w#9!tvQMfLQ2UfK!tv%!s,$W!s,$1nfK!tv4K!tv>K!tv;K!tv5!xu>PQ21fN!xuFNfMfL!xuIR!xuE!vQNOfNQ2UfM!vQ%!s,$W!s,$1nfM!vQ4N!vQ>N!vQ;N!vQ7!s{-O!s{>O!s{;O!s{3!wL>TQ21fR!wLFRfQfP!wLIV!wLD!uV+Q!uV>R!uV;R!uV5!s]-S!s];S!s]1!v3>XQ21fV!v3FVfUfT!v3IZ!v3KYfU!u8;V!u81g00b6!#5+CXfWf=!#<?&cAS2Z!sY/fX!sR'fWO8!sK%dRS2[Q1{!sB%fWO4!s>%ebS2\fWO1!s5%g?S2]!sM'p!sM,hNS2^!tY+fX!v7$g00i[S2_!sz%g00jeS2`!vR%2_fXg00l3S2ap,1pO1Q1uO3!#\M$mFS2b!uy$A!sw&0O1g00m_S2cQ1@O1S2dO3O1S2eQ!sP'!w4$1Q!s?%!w9%i221x!w>$2O!s$0!tP$!v21Y!v2+X!v2$Q!v,%!s=$fX!u^$Q2\fX!v$$Q!u{%Y!sV&!sC%!uv-Y!u[+!sf$Q!ul-YQ!ug3Q!u;/[!u;4!u65!{+>]Q21f[!{+F[fZfY!{+I_!#6_D!vi1[!vi+Z!vi/\!vi$[!vi+[!vi/\!sV$[!vi5\!vX+\!vi3\!viA^!viH!tl']!tl$\!tl+\!tl/]!tl$\!tl5]!t[+]!tl3]!tlA_!tlD!xU>aQ21f_!xUF_f^f]!xUIc!xUE!vG$_!vG$^!vG+_!vG/`!vG$_!vG5!v6,`!vG3`!vGAb!vGF!tW$`!tW/!sx$f`!tW5a!tF+a!tW3a!tWAc!tWB!wv>eQ21fc!wvFcfbfa!wvIg!wvE\fb!v2/d!v2$c!v25d!uy+d!v23d!v2Af!v2D!tK'e!tK$d!tK5e!t:+e!tK3e!tKAg!tK@!wU>iQ21fg!wUFgfffe!wUIk!wUE!u~$g!u~$f!u~5h!um+h!u~3h!u~Aj!u~B!t61i!s}+i!t63i!t6Ak!t6>!w4>mQ21fk!w4Fkfjfi!w4Io!w4E!ui-k!uX+l!ui3l!uiAn!ui@!sh$m!sy3m!syAo!sy<!vb>qQ21fo!vbFofnfm!vbIs!vbE_fo!uT3p!uTAr!uT>!sf$q!sfAs!sf:!v:>uQ21fs!v:Fsfrfq!v:Iw!v:Gs!uAAv!uA:fV!#QHOvfuQ2UftO1Q2V!s,%W!s,$1nft!#QH%g00nAS2fQ1{fvg00oJS2g!ti'LQ13O1g010XS2hg0117S2i!s8$1VS2jQ1CQ2UfuO1O2g012nS2k!s:/O7!x%$!t''14FS2l!t''VQ2h!s%$!#y<$2mQ!sw&V!sc%Q!sr&V!sr95RS2n!sr-!se+W!se1W!se-g016^S2o!sj$Q!#~N&!v[&1SQ1n!sS$6!sQ%7oS2p!sQ$!sH$!sD'!#K~$19>S2q!sA23!sA%:VS2r!wmMwfv!sg'<g01;iS2!#Nt$!vf&!uy&!uA&!sQ'5O!#@V/!{J<zQ21fx!{JFxfwfv!{JI|!{JE!wn$xQ!yb3!x_'!ws'Ufw!ws/!s5&!xZ/yQ!yI0!y<-x!y<1x!s`6!y7:!s`0W!s`0!y2$y!y29x!y2&Q!y,%y!xj+x!y,&Q2q!s<2!#5R$!x{Nzfy!sb'<Q!xv-x!xv%!s,$!u$$!sL'!xv2!us'z!vU<y!vU1y!vU3z!vU<!s`0W!s`0!vU$z!vU9y!vU1z!v?+y!vU-!s<1!vUT!tK$!sb%!vU0y!vU%!s,$!u$$!sL'5!|KH~Q21f|!|KF|f{fz!|KHp+01A!|NJ|!x3<{!x31{!x33}!x3<|!x31|!x33}!x39|!x31}!wu+|!x3-!s<1!x3T~f}!sb'!x30|!x3%!s,$!u$$!sL'5!{`7~!uq<}!uq1}!uq3~!uq9}!uq1~!u[+}!uq-!s<1!uqSp+01@f~!se'!ut0}!ut%!s,$!u'$!sL'5!{#Ep+01CQ21!z3$!{,E!sM$!tZ&!{3LE!{3I!tQ&!wa9!tB$!wd0!s8+!wg-p+01B!wj8!t'$!wm0!sR$!wZ'!sE'!ws&!sB8!wyWC!t`&!sk+!x#/!s:&Q2V!s0+W!s0'!sX,5!{#0!u\'C!u\<B!u\4C!u@/B!u\1!sB4!u\WD!t`&!sk+!u\3B!u\+B!u\+B!u\+B!u\,!zgAG!zg&E!zgIE!tj,!zjLI!zjE!wI'E!wI<D!wI4F!w,/E!wI1!sB4!wIWG!sp$!sk-!wI3E!wI+E!wI+E!wI+E!wI/!u--G!tj/F!u-1!sB4!u-WH!sp$!sk-!u-3F!u-+F!u-+F!u-+F!u-'!yOAK!yO&I!yOII!th,!yOLM!yOE!vs'I!vW/H!vs1J!sB/I!vsZK!sp$!sk-!vs3I!vs+I!vs+I!vs+I!vs,!te'K!te/J!teZL!sp$!sk-!te3J!te+J!te+J!te+J!te%!xXAO!xX&M!xXIM!tf,!xXLQ!xXE!vR$M!vR/L!vRZOp+01N!sk&M!vR6M!vR+M!vR+M!vR+M!vR'!tGTP!vl%!sm%N!tG6N!tG+N!tG+N!tG+NO1O5!wqAS!wq&Q!wqIQ!td,!wqLU!wqE!v4QR!u#%!uZ%P!v4$1Hg01=9S2t!sG$O1Q1H!sz&!s6+Q2^g01>NS2u!t1@!t#&QO1O8!vA$!si%!yO%_!s3$!$Ur+EO2S2vQ1EO!#[e2p+01T!#f7@!x:1R!x:+R!x:+R!x:+R!x:EW!x:&U!x:I!tC$T!uX$!x:LY!x:A!s>%f0Q!wN%T!wN2U!wN'Q!wIIT!wI'!v4$U!wI/UQ!w<=W!#jMB!t`,V!t`RU!t`'!wd$V!t`/V!t`>X!#h4>!xt1V!xt+V!xt+V!xt+V!xtE[!xt&Y!xtIY!tn$!uI$!xtL]!xtI!w,,X!w,RX!w,'Z!tq$!w,/Y!w,>[!#l;B!tNKY!tN'[!tS$!tN/Z!tN>\!#j:<!xS1Z!xS+Z!xS+Z!xS+Z!xSE_!xS&]!xSI]!tl$!uG$!xSLa!~IK!vsK[!vs'!t\%!vs/]!vs>_!#n/Ap+01^!sf>`!#n/:!wY1^!wY+^!wY+^!wY+^!wYEc!wY&a!wYIa!tj$!uW$!wYLe!wYK!v3$`!v3>c!v3Ia!v3+a!v3+a!v3+aO1O5f0!sZ2b!sZ+b!sZ+b!sZ+b!vg%!$=1'!#h-%!tb$O1O2Q1rQ1V!$>=,2S2w!v8&!sX/V!sX,!$>i8!#WY,!sM&Y!sM2g01?^S2xg01A2S2y!tp&cO!v9$!s5$!sW&1S2z!t'/1qg01BQS2{g01C1S2|Q1Cg01CQS2}!sm/O2O1S2~!$S^$!s<+S30O2Q1qQ2{Q!sa$Q!s\%!t<'O2S3!sM$2!s_&!tU+33O2S34!tZ&fQ1dQ!sr%fQ32Q2~O!#_O'!#HqBh!zl&f!zlIfp+01ep+01d!zlLj!#C~C!xr5e!wq%!x`<f!x`If!x`9Q2xQ!xV+f!xV%!xG2!wZ3!sO'!x8$35!x8,!s<$S36O2Q!wW26!wW+3!#ld3!uH5g!uHIg!uHFg!uHKg!uH,7!uH,!s<$S38!uH58!uH,7!ywKl!yw&j!ywIjp+01ip+01h!ywLn!ywQ!w5$i!w5Ij!w5Fj!w5Kj!w5,9!w5,!s<$S3:!w55:!w5,9!yU>!tw$k!twFk!twKk!tw,;!tw,!s<$S3<!tw5<!tw,;!y+H20!y+&n!y+I!tN$mp+01l!y+K22!y+Q!vd$m!vdFn!vdKn!vd,=!vd,!s<$S3>!vd5>!vd,=!x[2!tN/o!tNKo!tN,?!tN,!s<$S3@!tN5@!tN,?!x2G4!x2%22!x2H22p+0!sW%0!x2L6!x2G!v;-21!v;J22!v;,A!v;+!s<%S3B!v;5B!v;,A!}>3!t/83!t/,C!t/,!${7$3D!t/5D!t/,C!wBE8!wB&6!wBI6p+025!w{$!wBL:!|NJ!ut85!ut'!uq,!s9&!un2!sE+6!sE&!#@Q%!sx4!sF&!s&$2!sf67!sfB7!sf,!vyA<!vy&:!vyI:p+029!wZ$!vyL>!vyE!uS19!uSB:!uS,g01E2S3E!#51,Up+02;!sg%C!#x,'2=!$1e;f0!$1X'!v0$!t&$7i231z!tr$3frQ2wfEO6!st,<!$2[=w!su0!tX$O7Q!tr0V!t7+!tr0>!$&11!th,!sW$!$yh$7!tc&o!#=f+fB!tj/=!$&w3!sN'!st0<!tg7W!t6+!tg0?!#{b1!tg,!sW$>!tg0l!#9I+!%#1$!uU-!#|P1Y!tg2!tM,O7g01EN!#dPB!$xd$p,2ra!#d]-,2HHO<!zW$!|I%E!sD$!yj$!sN&!%7a'}O1S3FO2S3GO2S3HO2S3I!sa-dp,1SO2S3J!s5$qp,1S!%5-3!$w-1]!z`$!s$2S3KO2Q!t4%LO2S3M!t4'cQ1d!yg+O!$yZ&!yx+2w!s^&O2S3N!ti/!xX+!s[,l!s[7O!s[1n!s[3!w]+!#Q=$!#>P'2!sj-P!sj1!$Ci%O2S3Q!sm'!$C},!u_'RO2S3S!sa0!%?Q'2S3T!sa&!s:'!vw0!yn$!vY&UO2S3V!s{&WO2S3X!s{/g01FgS3Y!y2$!t%%Z!t%&!s;+Q34O2S3[!sk&\O2S3]!sh/H3S3^!sh-_!w`$qQ!s;+!|4'z!v70`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3g!#7k$3IQ3g!#76@D!#76%B!#76HBp+02Ap+02@!#76KF!#76C!tv&HQ3MQ3f!u#AH!u#&F!u#IFp+02E!u`$!u#LJ!u#E!tv%HQ3NQ3e!u#AL!u#&J!u#I!tP$I!u`$!u#L!$|qD!tv&HQ3OQ3d!u#AP!u#&N!u#INp+02M!u`$!u#L!$x{D!tv&HQ3PQ3c!u#AT!u#&R!u#IRp+02Q!u`$!u#L!$vVD!tv&HQ3SQ3b!u#AX!u#&V!u#IVp+0!#=s$T!u#L!$uJD!tv&HQ3XQ3a!u#A\!u#&Z!u#IZp+02Y!u`$!u#L^!u#E!tv%HQ3]Q3`!u#A`!u#&^!u#I^p+02]!u`$!u#Lb!u#E]Q3`g01I>!#?=d!#>W$!%9K%2S3hQ1f!s6'Q1L!%Ic$3iO2S3jO2p!#7x$T!#~/N2bp+02a!#Du%`O!#h-%!s0%W!s0'!#G8$`!%&a&!#BJ'b!$QTD!t,$O1!$?~+!s8,!$H<,!ss&!$Hy8!si4V!si>!$AT;!si1W!si3o!si+!$:S9!sT$!$:S/2b!sI$!sE-!$4V+!sB5!yq$!$&lP2c!t`&!sk+!$,z12!#m['2!#m['2!#m['!sX$!$X3Ip+02f!|M&d!|MId!tp,!|MLh!|MD!x:+d!yrIc!yr4c!y/6e!yr?d!yr4d!si9!yr=d!yr4d!yr6e!yr<d!yr4e!yV/d!yr1!sB4!yrWf!t`&!sk+!yr3d!yr+d!yr+d!yr+dO!$Y/:!t'$!w6?e!w64e!w66f!w6?e!w64e!w66f!w6<e!w64f!vr/e!w61!sB4!w6Wg!t`&!sk+!w63e!w6+e!w6+e!w6+eO!$YhIp+02j!~$&h!~$Ih!tn,!~$Ll!~$Mh!x{?g!x{4g!x{6i!x{?h!x{4h!x{6i!x{<h!x{4i!x_/h!x{1!sB4!x{Wj!t`&!sk+!x{3h!x{+h!x{+h!x{+hO!$ZX8!t%$!vI?i!vI4i!vI6j!vI<i!vI4j!v,/i!vI1!sB4!vIWk!t`&!sk+!vI3i!vI+i!vI+i!vI+iO!$[,J2n!|D&l!|DIl!tl,!|DK30!|DMl!x6?k!x64k!x66m!x6<l!x64m!wr/l!x61!sB4!x6Wn!t`&!sk+!x63l!x6+l!x6+l!x6+lO!$[092n!u\<m!u\4n!u@/m!u\1!sB4!u\Wo!t`&!sk+!u\3m!u\+m!u\+m!u\+mO!$[0H32!zj%30!zjH30!tj,!zjL4!zjE!wI&30!wI<o!wI331!w,-30!wI0!sB5!wIV32!sp$!sk-!wI230!wI'!s0%W!s0'!sX,!$[0532!tj/1!u-1!sB4!u-W3!sp$!sk-!u-31!u-+1!u-+1!u-+1O!$[0F36!yO&4!yOI4!th,!yOL8!yOE!vs'4!vW/3!vs15!sB/4!vsZ6!sp$!sk-!vs34!vs+4!vs+4!vs+4O!$[0236!te/5!teZ7!sp$!sk-!te35!te+5!te+5!te+5O!$[0D3:!xX&8!xXI8!tf,!xXL<!xXE!vR$8!vR/7!vRZ:p+039!sk&8!vR68!vR+8!vR+8!vR+8O!$[0Y3;!vl%!sm%9!tG69!tG+9!tG+9!tG+9!$EvC3>!wq&<!wqI<!td,!wqL@!wqE!v4Q=!u#%!uZ%;!$[0%!$V[$3=O!$V[/!s6&!$KUK3<!$KU%3>!sd%!yE%_!s3$!$G`<3?!$ZqM!tb$!w{%=!w{+=!w{+=!w{EB!w{&@!w{I@!tp$!uK$!w{LD!w{A!s>%f!$Zq%3?!w<2@!w<R?!w<'!vk$@!w</@!w<>B!$ZqK3A!t`R@!t`'B!sd%!t`-A!t`>C!$ZqK3!$yU'3!$yU'3!$yU'3A!xtEF!xt&D!xtID!tn$!uI$!xtLH!xtI!w,,C!w,RC!w,'E!tq$!w,/D!w,>F!$Zqi3D!tN'F!tS$!tN/E!tN>G!$ZqI3!$x%'3!$x%'3!$x%'3E!xSEJ!xS&H!xSIH!tl$!uG$!xSLL!~IK!vsKF!vs'!t\%!vs/H!vs>J!$ZqD3I!sf>K!$WdG3!$v_'3!$v_'3!$v_'3I!wYEN!wY&L!wYIL!tj$!uW$!wYLP!wYK!v3$K!v3>N!v3IL!v3+L!v3+L!v3+LO1O5g01JTS3k!#=AB!#sb=!%Ik&!s%%mO1S3lO1S3!s0$nO1S3og01KiS3pg01LTS3qQ3o!sV&3oO1S3rO1S3sO!&-&$L!&=b$3tQ1MO2S3ug01LlS3vg01MQS3wQ1CQ3qQ2{Q1cg01N0S3xQ3oQ3tg01NRS3y!sH$tO2S3zQ3sQ1MQ!s:%!sw%{O<g01NlS3|!$<S13!&+b$2S3}O1!$2R&{Q3!%9]$3|Q!$ZJ$~!sA&32O2S40g01OQS41Q1VQ3FO2S4!u?%dQ1VO2S43!sU'!&5#%1dQ3G!x^'S44!s/'5!$31&!s\$6g01P9S47g01PUS48!t,%f1O3pB0000i242Ha!yT$4S49Q46Q47!t9'!t-+!y/$4S4:Q!to%1YO2S4;Q!td+1Y!td+1x!td,<!s/'=!t#&!tO%1Y!tO,!tI'>!tI0!sk,!tI'?!tI'kO2S4@!tI-k!tI,l!tI,!&QF&4B!tI1k!tI5C!tI1l!tI3Df1Q3yg01Q9g01Q_!v}'O2Q43eS4EO1S4FQ4Af4Q!s3%GQ4<f7!s3&HQ44Q2?g01R@S4IO1g01RlS4JQ!s3&SLS4KQ1C!s3%jS4L!s3'THS4Mg01TlS4N!s;'UWS4Og01V6S4PQ4Pg01VVS4Qg01W6S4R!$b9$WaS4S!{%+4Tg01XDS4UQ!s<%!{'$4VO4g01XkS4WO7g01YKQ!t6&Q4QO2S4Xg01Ymf0f2Q3yQ27g01Z_S4!xm$ZQ1I!s9%[?f0f!v,$YO3dg01[k!t2$df1O3O4S4[i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q3uf0i287__arith!s<$8i297__sat26!s7$9i2:!s7&4!s7$:i2;!s7&2!s7$;i2<!s7&1!s7$<!s='=!s=&3!s7$=!se'>!s=&5!s7$>!t5'?5cstr0!s5$?i2@4cstr!s4$@O4O>Q2_!#5K$g01\JS4\!ut$Cg01\gS4]g01]CS4^!s<%O2S4_Q3og01]cQ1E!#6#$2sp!#6+0O6S4`g01_6S4a!s`%!z6$dO4S4bO4S4cO3g01_VS4d!sF&4cO3!#89$1!$'-$!#^>%g01`3S4eQ1<f0O2S4f!|A%4fQ3!{-$S4gf4f1f2f1!sG%hO2i2A2Hx!|2$A!s+$2Q1=Q4g!#9:/Q!#9:0!sQ$1122Q!#8[`3rQ3pQ3q!s/$!#7y+1iO1S4i!z{&jQ3vQ!#7o0Q3xQ3rQ4i!#7Q%4iO2!#7b&{O<Q!#7R4O!#7R%4k!#7R-4!#iA$3~Q40Q42Q45Q49Q4:Q4;Q4=Q4>Q4?Q4@Q4BQ4CQ4DQ!~]$Q!~V$Q!~O'!~=$Q!~E&Q!~@&Q!~;&Q4M!|y,OQ!~#$Q4QQ!}u$!}Z&!u4$4UQ4VO4Q4WO7Q4XQ4[!|R%!|F%!|=&4jf!z[%8!zp%!{5%!{R%!{^/!{S/!{H/!{?%!{76Q!{2'Q4]Q4_!v{$`Q!z>%lO3Q!z9,l!z91!$Di+!z'/[!z'%mf6f1Q4h!#@E%!yu/m!yu0S!yu:g01`]!yk3HPO4!#8W$p,1SO2g01an!sK=!$Gs,g01cB!sP83_g01dT!sl9!$KE%g01efS4!#kp$!yN$1cQ!s5+!&EV%g01g5!smChGS4o!sm1o!sm4iU!|hSp,2HFO:g01jjS4p!$IS%!&bL-!$NN-2Q2=!$N:/4qO2S4rQ4qO2!sT6!s%3;!$Ny0!sk's!uI%f!&F;81!&]k-!sD-2<!st7!s$,Q4r!v5&kD!ut&3HWFO!$[?'!$0s%!&4^+2S4t!w7$!s8'!$R-,9O1S4uO2S4v!s|&lZp+03!&1@'p+03X!#oy$5g01n0S4w!#g[%Y!$R>3!$Yc%1S4xO2S4yQ3sQ1g!si$!#G[%o8p+03Z!t+/Y!#ou$5Q!t#+Z!t#+[O2S4!#Eb$!$P@-!s^%O1O2O5g020Rp+03[!s{/Z!#o[$!s{-[!s{'!ue%{Q3!%n9+!sl$1l!sP&\!#pT:3[O1p+02GO7!s~,\!$QH0!u$$|Q3m!$]8'3[!v3$5g023?!s[&]!t1<\!t1%H!t1/]!$RS22MO1S4}O2S4~!v;&!#4++!$^A33\!tO$2!vN+4Q!t#&^!tU<]!tU%I!tU/^!tU0!xQ$50!tM$v!s\,!u`&5dS51Q1=Q1\!s+$IQ1=f0Q1P!sj$Zg026BS52!&lT$53O2O1S54O3i2B1bpB012BQ3yQ1=Q54O2!#Oo%aQ1WO2p+03PO6!#P4%!s@+!&c9$VQ1Ng026`S55!s7%O2dO3O2Q54O3g027C!#NqbiO1Q3o!#=D%!s7,!#=I+3O1!#EY$56!#=F8!s['!sS+!#M{$!s4%O2S57!#NU$Q3z!#=X7_!x>%S58O1S59!#=[+58!s>%:!#=^61Q1V!{c%5!#L5,4u!#Jj'4v!#Jj'5!#L5&5!#L504u!#Jj35!#L50!sk,!#Jj%5?!#?%J5<f:!#J_$5@!#?6i!vr-AQ4UQ4T!#?>B56!#?>&i2C!#GA%!#?I$C!#?OXi2D!sm&7!s7$D!ss-!#?f'!#D&&oQ2hQ3sO1S5B!w^%3tQ1RO2S5C!#D&9!y?&Q5BQ1R!ya'RO2O<Q59Q!xy85;Q5=Q5>Q!wbOQ!w[gTQ!#NM+RO2!wSDC!#Ck/!wHZ!s+$!w=8O@g028X!#Cp%!}M&g029e!#Kl?5DQ4bO4!#DO&oQ!s7&O2g02;?Q1X!#;<%`O1!}f%2S5EQ1d!sG%aS5FQ1IQ1CQ!s<%3g02<DS5G!s6&2O2Q5G!sm,a!sm%`O2!sD$Q27Q!sh+!sK+b!sK%a!sK%3!#`D@!%4I%3!%4I77Q1Bf2g02<aS5HQ!s%1!s\%1PQ4~O1S5Ig02=iS5J!#9}%!#:$Ae!#:$+S5Kp+03!ud$O3!sx$|O1S5LQ5JQ3m!uO$m!s]/S5M!sW250O1S5NQ!tL,v!sW1O!t03zO1S5P!sW-!#?<3e!tj%Q!s`3yO1S5R!s`'!w;'e!w;%!sO&S5SQ!t++!$ij,5TO3Q5Sn010!s#$20101!#d'I!%80B1!xv3c!ta%b!xv&S5Ug02>fS5Vg02?GS5Wg02@US5X!#=m%eg02AaS5Yp+03gg02BkS5Z!w}$9Q1Cp,1S!s0%Q1Z!s9'!$Wa%!s=&!#>Q&!sC%+03c!s@'!x|Ad!#:f&[O1S5\O2S5]!s`,!w_2d!sQ%^!sG'm!sk/S5_!s>'v!s>1`!s>'g!s;&!s6&!t++2?Q1CO1O3S5a!&zo+!s$,g02CHS5b!s0$DUS5cg02E^S5dO4S5eO3S5fg02FhS5gg02H6S5h!#fY0!s%d5BO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5!{8$!{w${O1S5!}3$}O1S5~O1S60O1S61O1S62O1S63O1S64Q4}Q3sQ!uW+!s=%5O1S66O1S67O4S68Q29Q5WQ5gQ64Q1[Q3m!sX-!sN$9O1S6:O1S6;O4S6<!sX04x!t2,!sK%=O1S6>O4S6?!sP,5hQ!ts%@!t2$!sX$!t#%AO4S6B!sz-@!sz1!su$CO1S6DO4S6E!sP%g02IDS6FQ2Ag02JRS6GQ6D!s|$!uW$HO4S6I!sR+KDg02LRS6J!t-$u!#Ls%!&od$S6KO3S6LQ6J!uH$}Q!s7%MO2S6N!th1u!th-!tc$OO1S6PO4S6QQ2?Q5W!z[$6RO3S6SO3S6TO3S6UO3S6VO3S6WO3S6Xg02M^S6Y!~3'Q!#J8$5]Q5]f7Q51Q1CQ5]!{q$!#9q$Kf0O3pB0123Q3|Q!};$6!$u^$dQ!}D$6[!#>{q!#Y/$!#?%1g02NnS6\Q1Cg02OLS6]Q1Cf2O2S6^f!#?H'O4S6_!#?MGg02OjS6`!s1%PMS6!#b+$3O2S6bQ!s4&!'9R%2S6cO3S6dg02Q0S6eQ6d!#?}Ai2E4__x1!vZ$Ei2F4__x!#78$FS6f!u\&!#7=%qf0f!t4$gQ6gO3pB112E!s+$FS6hf0!#5m44!%55+6i!#6>+O!#f^$!#A@wg02QWS6j!y7$!#Ur$rQ1MQ2{!#Ec$6kO2S6lO2S6mO2g02R7S6nQ5]Q6mQ3p!#Vx&dQ5]O2S6oQ1c!sC%O2S6p!#WA$!s<+!t//1!{x$qO2S6rO2S6s!t+%ZS6tQ6oQ6p!s+$sg02SCS6u!s4$oQ3yp-0Q6oO2O3Q3v!w7'cQ1Cf0!#_@&c!s=%g02SiS6vQ1c!#fh$O1i2G1y!sM$G!sS%S6w!|7%!#Ge%5]O2Q6mQ6rg02TGS6x!t1'!s%/h!t=0!s19h!sS&!s~$g02TmS6y!tg+UPS6zQ1h!tg&4O2i2H1m!sc$Hi2I1n!s1$IS6{!vQ$V!#IU&VO2S6|Q6lQ6qQ!tl9r!tlFr!tl/Q!tg'Q6zQ1r!tb,!t]%!tX'}!w}%Q3{Q6kQ1Mg02V4S6~!#Ka%!s%%2{Q2{!tD:3w!t>&2{f0!{=%!wJ$7!#VI$!#i,$S71OBOBS72O<O6Q6ZQ!#4:\1Q1VQ!yz$73!#RV+6q!#RV'6r!#RV'7!#yK&75!#RV/6q!#RV376!#RV/!sk,!#RV%77Q4FQ74Q4GQ4AQ4HQ4<Q5@Q5<f=!#RD$78!#5j+!vY,9Q4Ig02VYS79g02WES7:!yE%WnS7;!wv$nO2S7<Q!s?$Q!s:&mO2S7=!s4&2iO2S7>!#@N%XWS7?O2!t&%Q79!s_1lO2S7@!s:02!ss$A!s:1!&J~%2Q7>O3S7BO3S7CO3S7DQ!t+%!#7}$O3S7EO3!#P/'6\Q1C!s+&!#7q%f2!s<0!#8>$5O2f5!#8;+!s2/O4f!sn1!s^/4O2S7F!sa03!sm;S7G!#98&g02YCS7H!#9=8!#VXEdO2S7Ig02YgS7JQ6c!#9+%S7KQ2cQ4PO1Q!t,9g02ZNS7L!tIU7IQ7JQ6b!t9+M!sVA6`!s+$b!s/'!#;@$1!'Q=$2!s6'`O2O3S7NO3Q7Jg02[2S7O!u`-VO2S7PQ10Q1}!xN%Q!tO+RO7!udB!uHH!tW%!x9$S!t&+T!t$`!ui&cQ7SO3Q6eQ7N!t$+U!t$,!wL]!#>e&S7V!tXBdQ4UQ!vq%7PQ1<O3S7W!sd&O7S7XO8!s$%!#?X:pB012E!s+$Fi2J4__x!#C@$Ji2K4__x4!s4$Ki2L4__x5!s4$LQ!#3a11f!$$-$2S7YQ1HQ7Y!#o~$f1Q1qf4f5O2S7Z!%9b'!sV&!w[$[!#@]%7ZQ1qf6f7!#Rv$!#>5&!s\$1c!sE$xO2O2S7\!#5c'!s+5!#A8'!s+$J!s+$K!s+$Lf0Q33Q!%el'+046O1O1S7]!#A_5!%K~'S7^!#A_+fAp!&4I&mp+021O!#A-$8i2M!#_p$3!#\C$M!#A?,!#B%_i2N!#`q%!s=%N!t,-!#\Z+3O6O8Q1yQ4J!&|,$7_Q7_!vc$IQ1?Q7_O1S7`g02[US7a!#I?%f!#jR$g02\[S7bQ!#TU$hQ!#TPad!s@&5K!s/'Q!s/'M!s/'OQ!#SA-eO1Q!#S$8Q5bO3Q5cQ5dO4S7cQ6!yJ$dQ4}O2O1Q3sO4g02]eS7eQ7_f0O2S7fO!'&>%g02^GS7gf0O1Q7bQ7cQ6!yu$O2i2O2bs!{3$OO2eQ!#WY+Q5eQ68O4eS7hQ5VQ5WQ5fQ6<Q6WQ!#Lr-|Q3mQ5_Q5_f8!#Lr&_!uJ$!#Lr$M!#Lr,!#?K_!#L_<!#d_2!#:T$!}<$i!#ddH6bQ6e!#8D+!#3'@S7j!uV+f0!uU%1!s>$kf0!|d,!%X{$7lO!$2C$!#JtwQ6j!w4$!#Jo1mO1S7mO2S7nO2S7oO2Q6nQ5_Q7o!#Jj0_O2S7pQ1c!sC%O2S7q!#Jj$!s<+!#Jj/tO2S7rO2S7sO2S7tO2Q6tQ7pQ7q!s+$tQ6u!s/$p!#J`%7p!#J`A6w!yS%!#J6&_O2Q7oQ7sQ!#J1^!#ID'6|Q7nQ7r!#I9_!#H`-7mQ1tQ!#H[M70Q3!sZ$!#Jw%!va$uO<S7vOBOB!#HK?!#H#$7rO2!#G|+!s4$!#G|$7s!#G|+w!s/%!#Gy/7r!#Gy2!#Gv/!se,!#Gv$!}=]7wQ78Q44p-0Q!}F6!}<-!#?M97M!#?oB!#?+8g02_DS7x!sB7f3O6S7y!~WD!#>w/0Q1jO1O3!#?_'zO7S7{!#@[B!#DTC!t55:!t5-O7!#@%Di2P4__p!#Xa$P!w0&!#>~$0O2S7|Q1Hf2Q1cf!'R+$S7}!$-/+df2O2S7~Q1cf2!~1'[O2!#i^$!#>x7Pf0Q1fp+045Q7]O2S80Q7]!#>1&3cO!$@l$!#5,$!#=~k!s+$!#=sA!#=k-7`Q!#=^2Q7d!uR%1Q3mO4Q!#;N+Q!#;I0;!#;I$!#;C;<O4eS81!#;C,?Q6V!#;C-!$&z$5`Q5`f6!#;C&`!w_$!#;C$O!#;C~44Q7jQ!#9k$v!#9k/82!#9k~Q6jQ5`Q6m!#9M%`!#]93`O2S83Q1c!sN'S84!zK%!s<,rO2S85!#97$83Q84!s+$5Q6u!s/$3!#97%83!#97E`Q5`!#97&`!#\G&Q!#X$e73Q75Q76Q!#Vi<Q!#Vb'!#5MU!#3T_!#LN&S86O7S8!#P4+87!#3SB!vh$HQ7|Q1cf0Q1xO2S88!#>8%Y!#3K%x!~|012E!z#/!#JR$89p!#{|$!t'$!~j~!~j^4x!#GI'!~j=>!~jB?!~j$:!~j-BQ6U!#G//z!~j$^Q5^f:!~j'^!~j-Q!~j~Q44Q6fQ6hf0!#wr$43O1!#{f,!vW$!~k}^!~k,^!~k4^O2S8;!~U$!sN%S8<!~k&!s<+!~k$=!~k&;Q8<!s+$=!~k$;Q8;!~k';!~kF^Q5^!~k'^!~k~!~k=!#=3&!#DM'!#aK1!#b5'AQ!#aw$Q!#ar7=!s/'@Q7B!sM-!#a;&!#a8C7FO4S8>f!#M$&3O2S8?O4S8@!#4Hz!#^L%g02_hS8AQ!#^Q'2;O2!#^+&tO2S8BO3S8CO3Q7JQ!#^++8DO7S8E!#],h!#_s+!#t5$8F!t=%8C!t=+G!#ENCK!#EpX!#]vC4UQ8F!tV+HQ!#FC96O6S8I!#a9-!#]aO!s+$J!s+$K!#Dh0!s%+!#8U$fQ1qf0Q1rf3!wg&J!%rR&8KO2S8L!sJ&2!y]%MQ1rf4!sQ&NO2S8O!#E@%!sE$!%sc$cQ1df5O2f7O2Q!#]FY!#E^-1g!#9q&2S8Q!$MD+!sD&p!sD&!#5O'p!&`:%3ap+03b!#YZ$!#]A%!s+$!#:J~!#:JT!#:%$@O2S8R!#FA'!#:U?A!#:UABO4eS8S!#:U,EQ6T!#:U/!$Oh,dO1!s0,f;!#:c%!sB-!#|a'!#]E&!#:q+S8T!#F`~!xi&3O1!#FX~S8UQ6j!uh-!#:M$VQ6n!s;0!#;#/!s?+O2S8W!{[$!sf2XO2S8YQ1HQ!sF4rO2S8ZO2S8[Q6tQ8WQ8X!s+$ZQ6u!s/$W!#;B&W!#;BD!x56!#Vu&!ts,!#;W/S8\!#;Z~!#;Z6!#;,0g02`KS8]!s1%a4Q1CQ5!$+g'8^Q7@O3Q7B!#;D3!#;B+_!#:kB!$-HAaUS8_Q!#a<%c!#o0%I!#7A'`!#8OCz!#8q|!#uJ+8a!#8q:4O6S8bO7S8c!#Iy/!#8rO!#8f-!$@<%!$/}$!$@1$8dQ7}!#7z+3O2f!#O8&PQ1cf3!#JM2!#8'<Pf0Q8Q!#7w1fB!z^$!#3]$!tr%!#7H~!#7HY8R!#JlHD!#7=0S8e!#7@3EO4S8fe!#7@,IQ6S!#6Av!}0-!#jF2!|HD!{cF!{A98b!#C&Ac!#|U08gO7S8h!t<+!#ktF!|%,i!{Q[8dQ1Hf3Q1f!+@R%8jO2S8k!#lK%2f3O3S8l!{6D!{|$p+042O2!s,$!#:N+f?p+03bO!tb%!#NBx!zB&b!yp$DO2!s1'HO2O3S8m!z<4IO4!z9/NQ6R!z9`!yvZg02b8S8n!#5tT!$&U'!%#5%K!u`%oQ!$+V-!#JEI!si&UO2S8p!#J@$!zW+!#HG,!tuf6KO2S8qO3S8r!t5$!tQ14}O2S8s!#g='!u6J8q!u'&!t;14u!v2%t!#h3,!|2GQ!x;%!$qI&f0!v|$S8uf!$p:&qf1!vM&vf0O2O2!sS,1!uZ&wQ1qf2!#z=$!s['2!sB$!sL%4uO2S8!#\P3!|e%f!%]{-1Sf?O!%%G$8i2Q!#~D$4!#D3$Qi2R!s7&!#X1$Ri2S!s7&!sY%Si2T!s7&!#h~$Ti2U!s7&!ux%Ui2V!s7&!v'%Vi2W!s7&!$aE$Wi2X!s7&!}u%X!}30!$tj'!}'&@O2S8y!ub'!s<'4O2S8z!v/0Q8z!sL+8y!wv%2!#I;5N!}c1!$K9'!#I=/!$p;/!s/+f9!#I;%!$TX+!#=v&!sI+!#hp~!#hp+!#\z'!#hg~6j!u_,!#]$&!s7-!#I,%3QQ1c!sO1S8{!#@\$!sB3rO2S8|!#]/$3QQ8{!s+$|Q6uQ3Q!s%$yp-0Q3Q!#HkD!wc4!$BC&!#`4'!#]A~!#]AY=Q7D!#HI3S8}!#\h1!#\S$!s1%?f4!$=g/8~!#?LC!#[6f7S!#I3$!#Z~/90!#@NCT!#@pZaQ!#Z6/!#H@&!#Z6j!#Yg'3f2O2Q8NO2S91Q7[Q1HQ1ef7O2S9!#kw$[Q1cf4!#HP>!#Y[F!#YG-!#YB+!#Hv$!#YG~!#YG|8R!#6S$!#H}BP!#Y<AQO4eg02b\!#7%$O2S93O6!s$1g02c=S94!s_/!$\3$68Q6XO3O4S95eQ95g02dJS96!ss$!t7'fQ7cO3S97!s['Q!s/'!$\z&!$]o&Q!$^L&Q!$_#'!$_Z'!$`5'68!$]-+!s$'S98!s/'9f0O4Q!t{+fQ7cQ99O4S9:eQ9:g02e^S9;!vK$!$}V&iQ1OO2S9<!+_b9!sJ&SO2S9=Q1UO3S9>!sG6WO2S9?Q54O3S9@!sG6_O2S9A!+TR29B!sQ6bO2S9CQ1P!zG%!sN$DQ4!|%$EO2S9FO2S9G!%#w$`Q9;Q9>Q9Gp+03\!s4$@Q9Ff7!s1$BQ9Ep+03W!s4$DQ47p+03VQ1NO4!s$'!tQ,!u}$Q!$>''i!$>'be!s@'!$kU@!&|s'!#mE$1!$kL6f!sD/m!s_/!s;'v!s;7g!s8&!$?$G9HQ6@!tV$!xr-9=!v2&9HQ64!sD4?!sD+g02f9S9IQ5hQ61O1g02gGS9JQ5!#[<$9K!sc4A!t%,5hQ62O1S9L!sL4C!tO-H!sD&4!&}B,S9MeQ9Meg02hUQ9H!x%%29Q4^!#[Q$icS9NO2S9OQ!%Ev$9NQ1MQ6@O4Q29Q!s=0RQ64!s=6VQ9K!s=6^Q9L!s=6aQ6HO4Q2?Q9O!}c1PO3S9QeS9RQ9QQ9;Q1HQ3JQ1c!%760!s%~!s%O4!'1%$!s$<S9S!sGA!s$ES9TO1S9UO2S9VO2S9W!xh$!#e]'ZO2S9XQ1cQ1ZQ!sM%YO2S9Z!sM&3h!v[$!}?&3tO2S9[O2S9\!sG'T!sc$!}R'!si%]O2S9^!t8/!|6%2S9_Q1c!s3$Q1LQ9SO1S9`O2S9aO2S9b!tk1!~5A!',`%S9cO1S9dO2S9eO2S9fQ1cQ9e!x\&9T!u}%gO2S9hO2S9i!t33!~i2g!s|%jO2S9k!sr$jQ!se%lO2S9m!se1m!t\/S9nO2S9o!s\$nQ!uP%pO2S9q!s\1v!s\1rO2S9s!s\$r!t:&!w0$u!s\1g!tm-v!#j2+gO1!t9&wO2S9x!w`'!#Hd0!w`%yO2S9z!#8<%{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5Q9;Q3JQ9VQ3|Q!w;$:6!th&!wD$:7!#_iw!$2?n7yO7S:8!#F;+M!#EOGPS:9!#E@&HQ7|f!v>$:Q7Y!$=W4S:;f0Q3Lp,!'Tk$a!#T5&!#C$,!#Nzl:6Q!w=~!w=i!$D;A!#\m$!$$[+:<O7S:=!#c[K!%67'!{G$:>!sn+?!xJI!xG+f1Q1fQ8u!#}V$:@O2S:A!$7<$!t%%B!x\5f0Q3J!xY~!xY,O4S:CQ9;Q9ZQ:4!s/$XQ9Y!xp~!xpl!x0@!#_]%qO2!#ay/!}a$!xrI!$c=$!#t;'!$/U%YO2O3S:D!#`V&!xzQQ1fQ4qf0O2!#`N'dQ1Xf1!%if$:E!#_h5!x{$H!%;`$+01e!~W~!~W~!~W~!~W26b!~W0!x]K:DQ4UQ!~F+!~CWf0!$g1'cQ:E!~=$!x=8!xt$!x@$O2!xG~!xG-O4S:F!~<$\Q:3Q9;Q3hQ9[!x^wQ:9Q!#:K$j!%OC'+01G!zv~!zv~!zv~!zv8!#of%i!%H{'!z~K!#:Q%T!z~bi!z~&f!%SZ$!#4<8h!xG~!xG1O4S:G!zv$^Q:2!zv$TQ9]!zv~0Q3W!#oX++01M!zw~!zw~!zw~!zw3!#uA&8pO3S:H!#BV1IO7S:J!{'+!#AvY!#uR$U!$@U&:KO2S:LQ!#As:T!x1~!x12O4S:M!za$bQ:1!s/$_Q9a!#Ax~!#Ax~!#Ax'!$4b%!#Ap8!#LPJ!#A0,c!$cd%f1O2!#LQ7!$3Q+p+03!#@v~!#@v~1!$;^8k1!s-&Z!sH$tO2!$;S%C!$;S=!%13-^!%0u/!#r?,!s=-O4!~A[!$:'85O6!y:BS!$j%39!$j%/!#sRe!$O_%7O2S:NQ6b!#s]%A!tN&8B!$'%+!t;_!#Ie$:N!sr3!#P6L`!#=J'S:O!#t+W!#s~1Hf3!$lR$!%s3$!#5]%!|O%8JO2!$=E'9`!$=CGJ!|v+4t!#se;fNp!#sY'O!$&R$!#65{PQ9;Q9iQ:0!s/$fQ9h!}P~!}M0C!#|52:Q!$<9M!$VG[7MQ8bO7S:R!sg,V!$;7Z!%3]&f3!#PZ'8MO2S:S!xu@Pf0Q3\Q!%1z/>p+01I!$:v~!#6q~!s%-7E!#;]+G!#5dp7O6S:TQ!%<rF!$$WEU!#3hId!#3h,gO2S:U!#3k'V!$$q]L!#3w6!#3}&5!#BP'1qf3f4O2S:W!%:G+8P!#}P%:WQ1qf5f6!%:=$cQ:W!ts&X!$%&QL!zX,Z!%:0%7]!za0!%9[9!z#-!#4IoYQ9;Q9mQ9~!s/$kQ9l!{$~1CQ!#4-O!#3E-!#4PD!#3g[!#hd$2O2Q7~Q!#3\FR!$`F>b!#3e~!#3ey!|-3!#3e,!$k>[8IQ8DO7S:Z!x3C!$iHE!t1:HQ:T!#4U,!#31_Pi2Y4__p!$0b$Y!v461Hf4Q8KO2S:[Q8OQ92Q!~`TP!s+$Y!$4j$3!$g6Se!~o~!~o$!$,z$qQ9}!s/$oQ9pp+01^!#ON~!#ONT!%4K+:O!#SnUcf0!%36$:]!#[L&!#E2/!#Nj/!%2a%3c!#Sd~O4S:^!w8$uQ9|!s/$sQ9t!#[G~Q1cQ89Q1xO2Q!%%J&!#[I~!#[I~!#[Il86!#M'P!#@6'!zEU!%-;$!z;$g!#j`<1dQ89!wi~!wi-O4S:_!z:$xQ9{!s/$vQ9w!#Kr~!#Kr-:Q1CQ8]!s+$^Q7A!$jbc!$a@D!$hL,7M!$_w_!#[?%2O2S:`f3O2Q7~!#?/C!$gy9e!#?$~p+03UO!#{I$zQ47Q9;Q3QQ9y!#h;~Q3R!#:o0!#3p~!#3py!#>L2!$P_,!$P=D!#A;D!$O]~a!#A]1?!$O]a!#AW::[Q!$OU-!#56%4!#xp0!#Adg!$OSO!yL%!#61yQ1NO4S:a!$H@+!$HJ1!$96%g02lCS:!$HL&j!$HLbf!s@&9!$HU&9j!s/'n!s/'rQ!$GO-g!$GOI:cQ60O2S:d!#}y%d!x/$!$\[$!$;U':bQ:cQ61O2S:e!sO&e!sO>2O2S:!&\p%:fQ3t!sO;3O2S:g!sO&g!sx>5O2S:h!sO&h!#bw$!sO86O2S:i!sO&iQ9g!sO;9O2S:j!sO&j!sO>:O2S:!&oU%:k!tI>=O2S:l!sO&l!sx>CO2S:m!sO&m!sx>OO2S:n!sO&n!v='!$JP-!s$/S:oeQ:oeg02mMQ:cQ!$JW$3wQ1!t@$pQ4a!%Zu%60Q9UO4S:qQ29Q!s@01!s@&r!s@42Q3tO4S:s!s@43!sZ&t!s@45Q9`O4S:u!s@46Q9gO4S:v!s@49!s@&w!s@4:!st&x!s@4=!sZ&y!s@4C!sZ&z!s@4O!u+&{Q2?Q:pO1S:|!|@7O3S:}O2S:~eQ:~Q1NQ47eQ47eg02n\!~B&k!~Bcg!s@'!$HY@h!$HY$!$Sh?h!$Sh6!s_$!s;'v!s;7g!s8&!#3?FQ:|O2S;0eS;1Q;0Q9;g02okS;2!$ZR%j!v6&l!v6ch!v6Ii!$Ki%;3O1S;4!v<>i!v<7i!v<7i!v<4i!#6UI;5Q4ag0319S;6Q27Q6MQ2AO4S;7O4S;8Q1HQ!vI-!sU$Q!sP&L!sP&9O4S;:!sP?!&=p&1[O3S;;Q4YO4S;<O4S;=!s^D1[!$TS&`O1O1S;>O3S;?!sk&@O4S;A!tKEx!&?=$;B!s^&CO4S;D!s^B@Q1[Q4xO3S;E!s^&FO4S;G!s^D!t>+H!s^&IO4S;J!$M{$;KO2S;LO2S;MO2S;NO2S;OO2Q9;!#6U%4~O2S;P!#g1$!z&,!$u;$xO2S;QQ3|Q!yZ%R!s[&;4O2S;S!#R+~!#R+M!$Mi,!#xJE!$-F+sO3S;!$5`&S;U!#QyO::!v&&!${b$}O2S;VO2S;W!#R$7!$341OO3S;!$z2$!#BvwS;YQ;RQ!wi8!w]/!wu0!wi75!wi$4!widJ!wiI!%&B$!%]}+;Z!w[QLQ1fQ8w!zx&[!wQ9T!wQ5\!sy$!#GI{!$[5,7bQ;5!%#B$;]!yN&^O2S;_!}9&;]!}3/`O2eg032ES;a!s_$MO2eQ27p-0Q4d!~g&;7O3g033PS;b!#30/\!sG-S;cO4Q!sl%;cO2!&XF0eQ;8eS;dQ9;Q;:Q;O!#3$,{O!$#{%p,1S!tk/e!yz<!~e~!~ej!%02+!~TX8x!$A+:!$Yr'cO3S;!'3/$!#U>x!~?~!~?U!$Y%+!}jSAQ!}_;J!vi0g!si$!#6,yh!}]9@O2S;i!%1^%!}W'i!{j/jO2e!|d&6L!}R79O3Q!}M;9O3S;k!}M,k!}M6:e!}J$=Q;N!}J$HQ!#=D$4|!$~|%!u-&!#A'$2S;lQ!':m%34ZS;m!#ES+I!$|B$4YO3S;nO2!yWwQ!#h^oMQ:IO7S;o!#[@+!sP9;U!$ESI!$Z>%!vG$pO3S;q!#9g/O!%pUM:KO2S;r!wX$W!y2%f!'#Q%;s!%pY9!#9n/2S;!'>e$!~}y9;Q;lQ;n!#7Kv!xR4!&swO8sQ7JQ;p!$<3&!w7:Q;lf!&so}g035ZS;u!|/+!&`&$!#Ap~!#Ap}!{H%;TQ4VO3S;v!{=1!#A{T1qQ;VQ1M!#5?%!#7G4Q!#Ak~Q3pg036oS;w!&RA&!'Av%!'5a,MO2S;x!&|o+;wQ2{Q1fg037IS;y!s`+!sX'57!&Ws,!{}~!{}Z5AQ7J!'A[E;x!{}~@O4S;zQ!'A6'4~!'A/-1qQ4~Q6kO2S;{O2O2fLf1g037kS;|!sX-eQ1<f1O2S;}O2S;~Q1cQ;}Q;{O2S<0!#:R$!s<+!s{%1M!#`A%<1Q6tQ;~Q<0!sJ4!%B?,MO1S<!sV$3O2Q6vQ;~O1!%Bm@;}Q;}!%Ba%!tg$<4Q;{Q<3!&>%9q!&>%Eq!sS&!&`<5q!&`<9<5!vB$~!sZ&4~O2Q6kQ<2Q71!&=t$f0O4Q<1!'3'5l!#Zr%<6O1S<!&=,&2{Q!s7%8O2S<9!{;r!uH%!{A3!$F}E!$VMU;TQ!%T}McQ4UQ;v!$PV5!tIV!$e0$!%\Q+<:!tLG:H!tL+S<;!#sYH!yv'!#EF$qf0!#On$<!|A$!&0X%qQ<<!{z+!sQ%f1f!{V$=!$OU$8v!|=%>!#sO4f0!}9&AO2S<?!#?^'f?O3S<@!t`$!#3Cwi2Z3Hx!#4L$ZO!'M+/O8!#rq,!#RL-1[O2S<A!#FL,!#FA&Q!#F<,1PQ;^O1g038RS<BQ1XQ1[!&R&%!#FS%O2O2e!#H:1;;O4!#Hb4<!#Hb=<O3S<C!#Hb'<C!#Hb5=!#Hb$AQ;M!#Hb%!#S1%|!#JD'!#_0';>!#<1%!#Hx'1[!s;$S<D!u]55L!&?h$4YO3S<E!#Hs~!#HsR!#HTD!#S}E;q!|m+F!#I%O!vP%G!&+k%!#H~P!#Hs$!wi%;sO2S<!}0'!we0!|V/Q!#Hi~Q9;Q<DQ<E!#?j~!#?jX;pQ7JQ<G!#?jB<D!#?j~Q!#Hd-|Q3m!#\W~!#\W^<F!#H%HS<I!#\0+<H!#Gt4S<JQ!#g7~!#LB~!#LB~1CQ;qQ8BO3S<K!#LBfs!$jt$!#LB~!#LB<Q!#L=-m!#L=1tO2S<L!#L=4Q!#L89mQ1tQ7u!#L8~!#L8`8B!#3LCL!#L8~O4!#L5,|!#L52|Q7mO2S<M!#L5&Q!#L0+|!#J=%N!#KD%<MO2S<O!#=X$!s<+!sl%1t!#K~&PQ6tQ<NQ<O!sJ4!#JO,tO1S<QO2S<R!#K~$<N!#K~H<4Q<MQ<R!#Ks_<5!v%$|!#KB&|O2Q7mQ<QQ7v!#KB-PQ<7Q!#Jh~!#Jh~!#Jh$q!#IE1S!#IEF<K!#Jk4!#IM\!#FY$Tf1O2S<U!#IP+T!yL+Q!#I56Q!#Hq~!s+$!#Hj>!#A^$<A!#FI';]!#FC2!#F861PQ<AO1Q!#Hj$;>!&?t%!#Hj>?!#Hj6@!#Hj=@O3S<V!#Hj+V!#Hj5A!#Hj$DQ;L!#Hj/50O2Q;Q!#HT'!$%n$2S<W!#HT5N!#jI,<X!#HT~!#HT~!#HT;!%~u2xO2S<!ub$Z!|=+[Q;ZO7S<\!#H0R!$%G$!sy$]O2S<^Q;!{m$_!#H-~!#H-4WQ<X!#;`~!#;`X<YQ7JQ8q!#;`CW!#;`~S<`!#H1-!&hb$!#H1~!#H1^[!#H1Ja!#H1,^!#H16b!#H1~!#H1~!#H1~!zT$Z!#mM$<c!$0M0<d!#H4X<]!#mP+S<e!#H7~!#H76!#i6-50!#D#150!#i6$<f!#D#450!#D#%g!#D#&fO2S<h!#;<%g!#C[+50!#i#,iQ6tQ<gQ<h!sJ3!#ho$j!#Co%g!#CoLfQ<j!#Cob50!~8$!&c]$0!#h39i!#Co~!#Co~!#Co'<Z!#gYS<c!#f3,k!#Coe!#;5$l!#f>0l!y9-m!#Co~!#Co_!#Cg$!u7%nO2Q;`!{T&W!#Cj8n!#Cj'6K!&LI%S<o!#Cm>B!#Cm6C!#Cm=CO3S<p!#Cm+p!#Cm5D!#Cm$GQ;K!#eY0zO2S<qQ1fQ4y!#eN3!u]%r!#Cx5P!#Cx-s!$/C~!$/Cm<O7S<t!#D?B!#e@B!|O%!$/&X@O2S<u!yF$!w&$<]!$-x7!$7/+2S<v!sr$!#D$|rQ<s!#e0~!#e0_Y!#D$Cr!#e0~!#e0/z!#C}yQ<IQ<JQ!$@K~S<w!#BN~!#BNT=!#cYQ!#BN$x!#cY]AQ!#cY+!$0u>!$A-}!#BH/4z!#_I2z!#BH%y!~o$!,?=$!#_L,z!#BK%z!#BK&yO2S<!&G|%!s<+!so%!#<8+|Q6tQ<zQ<{!sJ3!#BK$}!#BK%z!#BKLyQ<}!#_<cz!|^$!#_<$z!#BK9|!#BK~!#BKj!#^gIx!#^g4!sw;!$&#G8o!#Br,~!#BgR!#_D1!$%n,!$%e&!&W%$K!y]&=0!$%l7<?!&V<&S=!&Q+}!s+$!#ByHi!#a{$=!u'$3!~Q'i!#@X$=4!#_{-r!#C77=2!#C7'4x!#_{EE!#C46F!#C4=FO3S=5!#C4'=5!#C45G!#C4$J!%%g%!#C4+yO2Q;e!#EH<5R!#Bv,=6!#Bv~!#BvR!#BW,!#^cH<uQ!#^C1!#AA~!#^C%=6Q!#[30!&}T$!#>4waQ<bQ!$WY~!$WY~!$WY^!#XvRAQ!#Xc8!#=A~!#=A/y!#=A2y!#=A$=7!#=A8y!#=A$=8!#<_%=7O2S=9!}n%!s<+!so%!#=A'=:Q6tQ=8Q=9!sJ3<!sF$;!#=A$=8!#=AK=7Q=;!#=Acy!{k$!#=A$y!#=A8=:!#=A~!#=AS!#WK-!#;bP<mQ!#;26Q!#:}~!#:}I=4O2Q;j!#Vm?=4O1Q!#V]@H!#:O6I!#:O=IO3S=<!#:O+<!#:O5Je!&Tt/S==O4O4g0392S=>!s~/!%+@$!t%$O2S=?Q;7Q29Q=?Q;9!s/'<!s/'@!s/'C!s/'F!s/'IQ2?Q=?!&O8/=@!s,%AO4S=BeQ=Bg03:AS=Cp,2fxQ1{g03;SS=DQ5}Q29Q27Q2AQ2?Q27O1O3S=EQ29Q1?Q9NO1Q7eQ9NQ67!$}B%!s<1;!s<8>!s<8A!s<8D!s<8P!%Dl$!s<&!uU/O3S=FQ9PQ:}Q=Ap+03mQ!%$b[iQ!%$bGj!%'rEj!%$\6j!%$\6j!%$\3j!%$\;S=GQ5b!%$]$Q!-NM&3kQ22g03<bS=HQ9JQ23O1S=IQ29Q9NQ5!,oy&!s4+!/O5'=J!s<&9K!sE,3lO1S=!s7/mO1S=L!s7-nO1S=M!s7-oO1S=N!s7-rO1S=O!s7&6@!s/'4!s/'P!s/%g03>1Q1[g03??S=PQ6;!&Y8$2S=Q!tj'IQ6>!s<$S=R!s:-A!s:&S!sz'D!tN,5n!ug/5o!s40p!s4+6H!s=-r!sK0s!s40t!s4+9!u~-5v!sK0w!s40x!s40y!s40z!s40{!s40|!s40}!s40~O1Q2!{j&3!s$KS=T!s?9Q29g03@MS=Ug03AYS=VQ!+Fq'6P!&[|$=UQ!s=%!+Ff$=PQ6D!w?&W!sH2!s_%=S!s=0!+HC&=R!s=2!+I4$=Q!sT3}Q3s!xN$7!xx%4Q2?Q=U!#5%0XO3S=YQ2hQ6OO1S=!~?$:pQ!%;>'!%;,'!%:t'!%:c'!%:R'!%:A'!%:0'!%9w'!%9f'!%9U':{Q!%9^12iQ9g!u4%!s=0!|}&!sB8m!s=83l!s=9!sT:n!s=9o!s=9r!s=9s!s=85B!s=9!ua95j!s=9k!s=9!u\95!u\95!u\95!u\95p!s=9q!s=9!v295!v2:t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=%!%Aa:!s$cS=[Q29Q;6Q6M!s/'L!s/&;;!s/'?!s/'B!s/'E!s/'HQ2?Q;!0U10=\O!#4v$!#At%;6O2S=]Q!%9T$!t1%6MO!#3I$]O1S=^O3Q=\!sX&!s%%9NQ1CO2S=_Q3wO2S=`Q9NO2S=aQ4aQ!s4$!s/$_Q3wQ4a!sV%!+Sf$O4!#VW$!#6''!sYDx!sY+D!sYJ1[!sY+A!sYH4!t4/>!sYJ!t4%mO4Q6;!t4K}!t4+7!w%&a!wd1bO3O9S=cQ99Q3yQ4^g03BeS=dQ4J!&xs$2S=e!t+$!s9+Q=!&xa%=fO2Q1IQ=eg03D4S=gQ1{Q!#E{$4YQ=EQ=Fg03E;S=hQ20!#D1%!#C0$=GO2S=iQ=AO5Q!&z/&8Q=fO3dQ4Zg03FMS=jQ16f0O1Q16f1O1Q1!&r-$6f2O1f1f0!&}L'4e!'%C%!s/$1O2O3S=k!#L~$!sI,!&4[$!s/$0!&#K$!ss$3O1!sA$!+e>%S=lQ=!'C-$6f4O1!t$$!sB&g03Fk!,8E%3f0n20!#Jp&12!s-%0i2[2b!#M&$[i2\2b!'|F$\!s+$IS=mQ!uM4=lpB112[!s+$\!s+$IS=nf0Q1<Q21Q1PQ20O1S=o!'27&0!w@%!uM$!sK%!uO$Q1<Q=oO2O3dO4i2]1HpB212]S=pf4!0m3$f0OL!+m5-g03GOS=q!%JS%n!%JSb!%Xm&!#HoAk!#HoEk!#Ho6k!#Ho6k!#Ho3k!%JMI=rg03HZS=sQ=cO1S=t!yl%HQ26!#Q`%!0e?$3IdS=ug03K2Q9Pg03L@O2S=vQ=!%YY$2AO3S=w!w\$!+l0+4!,~j%S=x!#TK,0!w>%MIS=y!#Pr%lQ=rQ=cO4!+qe4!-$`%3!-$`$S=z!+qh,!&zs$!u;$NSS={!u;&|O2O1g03O[S=}Q=r!se$g03PhS=~!sJ%>0O3!+nD%!#Zf$!z^$1O!,nN0!y-+o!y-ck!y-7<8!xm>l!xm7l!xm7l!xm4l!xmJ>1Q!x`0!x/51!x/&>2!x/2Q!x&+mQ>1!x&:o!x&&m!x&%>3!x&4>1Q!wu%Q=}Q>!sS&!wc:!+w}?4!#Pz&!-xI$S>4!+x$0!+ws7nQ5IQ!+wfJm!}j,!w&%2O2O3Q!+w[7!sR$!sL0!+wP6!sL5!+wE?m!tI4!+w:3m!sv0S>5!sy$T!vm+!vX$!+vp<4!-z{7S>6!|-,f0!|&241!|&cm!|&7!wF5n!#62En!|C7n!|C7n!|C4n!|CK7!|CC!#<q&>8!|C<oQ>7!|C941!{/&!00<$S>9!|C57!|C/7!sv&!|C3!wk02!wkcn!wkIo!wkFo!wk7o!wk7o!wk4o!wkK:Q=tf1!wk51J!#AX$!wq&!-2?%S>;!wq;40Q>:!wq:!-40%4!-40$S><!wq+1!wq':!wq/:!sv&!wq1!#5-@!/%E%4!/%E$S>=!#5-D42!#5-M41!wy,S>>!tp$!#51=!sU%S>?!sO0!#545!sO'@!sO0!#57>!sX$2S>A!sX0!#5:24!#62$!sG'S>B!#5:Q!/+'7S>C!#5:/!|G+4!|Gb40!s@&>>!s/'A!s/'?!s/'@!{J/41!{JKDQ=tf3!{J86!{J-7!{J'E!{J<3!ud&5!udc!}d+!z2A2!#3,D42!#3,5!s_%!s;'v!s;7g!s8&!vaIF!~8:5!}+&!yk%S>G!}++4!~8'F!~8/F!sS%!~84!w_47!w_-!-8s%S>H!w_<4!w_&6!w_c2!w_76i!wF>3!wF-7l!s/&82!w-03!w-KI!w-:!-<y%4!-<y$S>J!w-+5!w-'I!w-/I!sS%!w-0!#6>@!/4A%4!,v0$S>K!#6>E6!#6>N5!#DF/44!#6;>5!#Cx%!sL,!#686!sL5!#65?5!tI4!#6235!sv0S>L!#62Q:f1O2S>M!#654N!#65/!{S29!{S$>MO3S>O!{J<7!{J&9!{Jc5!{J77^!{J>6!{J/!,<-&89!{J06!{JKP!{J:9!z@&7!z@&Q!z@+8!{J'P!{J/P!sS%!{J2!vO-8!vO&:!vOc6!vO7!{H57!#7TE7!#7T67!#7T67!#7T37!w$KR!w$:!-Cm%4!-Cm$S>S!w$+9!w$'R!w$/R!sS%!w$-!#3J@!/<j%4!/<j$S>T!#3JE:!#3JN9!#Bb-U!tl$!#3M>!sU$S>V!sO0!#3P6!sO&W!sO0!#3S?9!tR%X!sX0!#3V39!#3V$!sG&S>Y!#3VQ!/?P7S>Z!#Bb0!{V':!{V&<!{Vc8!s@&>U!s/'X!s/'V!s/'W!zY09!zYK[!zY:=!yQ&;!yQ&\!yQ+!'^#/4=!uRc!#4c'!z$A:!~&F:!~&7:!~&7:!~&4:!vOK]!}G/]!vA%!}G0!vh3!-J?%4!-J?$S>^!vh+=Q1P!$,&$>_!}C9<!}CO;!}C/`!uK%!}C1g03R1S>aQ1[!}N0!1D%$>b!sZ,!}P<!sQ&c!t,0!}P@;!t_%d!sX0!}P4;!}P%!sG&S>e!}P2S>f!$>#+!w%$!vg3!zQ+>!zQc:!s@&>!,PW&>!+|i&>b!s/'c!yT0;!yTKgQ=IO2O1S>h!yW$!sd$<Q=Y!yW>?!yW&=!yW&i!un+>Q!yO;=!yOO<!#D80;!#7i2!yG5<!#Cp&;!yDA!sN2!yAC<!tQ4!y>4<!sv0S>j!y>2!#7A$ef0O1Q>fQ=mQ!#qH'4Q>!+xd&23!#q@24!#q@'>_O!#q@$!#q;%>k!#DG&K!sP$3Q1NQ55!s2%O2dO3Q>_O3S>lQ!,oe$>_!sT$!x53A!x5&?!x5&m!x5+@f0!x49?!x4O>!x41=!v@'n!x7?>!wg'=O2S>oO2O2S>p!x=;!sT/O2S>q!x@D>!t]0S>r!xC8>!s|0sO3S>t!xF4012Bf1Q24f0O6!v}5@!v}&>!v}&u!v}+?!#@z;>!v~O=!v~1<!|4E=!vM'<!|4A!sN2!vrC=!tQ4!vo4=!sv0S>v!#@v23EQ7_Q>pQ7_!vi5!-Xl%4!-Xl$S>w!vi+A!vi<@!viO?!vi1>!tu'xQ5Lf0!vE;?!vE'!sV$S>y!vHD?!t00S>z!vK8?!s|0{O3S>|!vN2i2^1l!zA$^f0!x^'oO2S>}g03S?Q>oO1S>~!zW+!~</!vR6!}K%>}!ua%!|V'!|+'!{h$?0!tR2g03T\S?1!#If=!0WS%4!0WS$S?2!#IfEA!x#O@!x#1?!{j3!{d/@!wu'?!{b?!sL5!x@@@!tI4!x=4@!sv0S?3!#IZQ!0Z07S?!%q^&1fAQ9;!xU'!|%A!{7$!v96!{01!xs&!{5&!zc'!zG$?!#u_9A!u321JfC!#`/,!-bZ5S?6O2S?7f0!u4$!si%?6Q!+'[,fA!+'X$?8!1d<:A!+'U$?9!+'U$?:!sD3WO2S?;Q1\O3S?<Q2IO2S?=O2!#;`%!tl%B!1eH%!-+Q-!t='!#85$p+049Q?8f9Q1OQ3y!$'V$Q1OQ2@!#6I%!u0$?:Q?=!t&3S!t&2U!s|/5Q?9f9Q1S!s|-S!s|3<Q2I!s|3W!s|2\!s|/1Q?;f9Q1W!s|-W!s|/!ss2_!uu5!#Ei$!uy10Q2Hf9Q1_!s}-_!s}-!&d6&!x;$e!y#%f;f1g03U6f1Q2@Q2@Q4Zf0O5O2i2_2Hr!t+$_!s+$0O4S?>O4O4i2`3HmspB212`!s+-]i2a4__rc!s4$!-R^$`i2b4Hinv!s4$b!%zd$n211100001012!$5q%!sF$]i2c3Hf!tE%c!sSEd2H!1l>$d!sRC!}C&!sL&0!sL-122000i2e1e!u-$ei2f4Hsok!s4$fi2g3Hfb!s3$gi2h3Hv!s3%hi2i5Hpin!v#%ii2j4Hsc!$_1$ji2k4Hsc!%'D$ki2l2H!/l+$l!#3Q$bQ5UO!,1R-!,oz&!+6B+!+6T'!+6f'!+6x'FQ4YQ!,n<$6HO4S??!$;e'3S?@O3S?AO3S?BO3S?CO3S?DQ!,G,1?CQ!,2z1?BQ!,#H1?AQ!+l'1?@!+l'Z8TQ8UQ!+iB88YQ8[Q!+g1~!+g1-!tf$!':\Q!+e:[8aQ8gO7S?!+E:+87!&rMJ!tx']Q1HQ:`Q8!$dN%!,;O'!+BP6!$za,p!&zp0p!+ci+!,;C~!,;C<8eeQ!+bS/!zv,!xi_!$pX%1!$jkUg03VGS?F!x&9`O6!xeC!+aj,!sl;iO6!'$]\g03VkS?G!xM%Q8kQ8lQ!s5'!xh;!s+$Pf!+aN+3n!$5i$!}1'oO1f;p+03^!'$m/Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!+W%02bQ8mO1!+F72??O4eQ!+F&0Q!+Ey9?DO3O4S?HeQ?HQ!+Et$!+Ed'??Q98O3S?I!+Dg5?IO4S?JeQ?JQ!+:K'9WQ:5Q!'~e-!'sR-!'kf-!'d7-!'U4-!'Gu-!'<8-!'8%-!'0p~!'0p-!#4`V!#3w,!'d$I!%KQ-c!,a>%!&2H$!+_K$!'d/5!#3j8!'d6~!'/Z'!&}|9!&vb%Q!&rk%!&od&Q!&lB@!&ik&6KO3S?K!&lP$?LO4S?MQ;OO2Q!&\|$!s4$Q9;Q<qQ;eQ<wQ!&T[&=3Q!&T,-?K!&T,5?L!$t7<?LO3S?N!$t7'?N!$t74?MeQ!$t&$Q!$s}3!$sr-?LQ!$s3%?OO4S?PeQ?PQ!$s-+Q!$s%-4Y!$s%,?QQ!$q<'?Op+03mQ!$ni;Q=HQ!$n\9!$nO4!$nG'!$n?'!$n7'!$n/'!$n#==WQ!$iu;=XQ=ZQ!$]-4?KQ!$\G%=^Q=\Q=bO9S?RQ?IQ3yQ!$WW3!s@$O4S?S!#`{$=eQ!$WR1!v<%!$WM-=iQ?O!$WB/?S!$WB$Q!$SS<Q=qQ=rQ=sQ?RO1S?T!$P[7Q=uQ=vQ?TO!$PG'?UQ!$P03Q!$P'0?R!#qT'!$Oi7Q={!tD&V!#nT&!$O_%Q=~!s@&W!$1S/!$OZ<>1Q!u20?UQ!$LnB!tm-!$LT8!te,!$LT&!t]:!#zh5!$L:2>5!#Rd&!$Hh:>7!u85!$EcA!u8/!$EI7!u8-!$EI%!u84!tL':Q?T!$B[,?UQ!$B>B!tL/!$A|7!tL-!$A|%!tL2!vV7!$Ab1>B!vV+!$>+3>DQ?T!$<;,?UQ!$;v?>F!u&0!$8n7!u&-!$8n%!u&4!t:+!$8Q>>I!t:0!$5z7!t:-!$5z%!t:0!v<7!$5`1>L!v<+!$233?UQ!$1w?>P!tp0!$/H7!tp-!$/H%!tp2!$/H/>R!sx0!$+@7!sx-!$+@%!sx-!uh7!$'~1>Y!uh+!$$H;>[!tV0!#~=4>]!tV/!#{O%!tV0!s`%!#wL->_Q>e!sF&S?X!#ww>!#uv1X!s~4!#u\1>!0Ww$!#r_0?XQ>kQ!#qO7!#q51>t!se+!#m~6!#md2>v!t\'!#jg4!#aJ2>|!t%/^f0Q>}Q!#gQ=?0!t&'!#fj4!#fP2?!v4+!#b~H?!#6@'?7f0Q!#[D$pB!#[=2!s+$!#[5%!s+$b!#Z+Gc!sLH!#Zxc!tl$!#Zy$!%D|$!%AO$!/%5$i!s+$j!s+$ki2m3Hn!#ZE$mf0O1n10212B12001021112e1112I!sU$B!s+$0!$5i?3d!#Af%b!vg$!wT1!/9r5bp!'Fm&`!/9rKf!#hO6!}^,ei2n3A1!#Ie$ni2o3P2'!s3$oi2p3Z4!v?%pi2q3Z!/'y%qi2r3Z3!,$b$ri2s3C!sg&si2t3C!s@&ti2u3C!sg&ui2v4Wlb!#^L$vi2w3FR!vH%wi2x3Pz!wD%xi2y3Pza!s3$yi2z3Pin!s3$zi2{5Pstrm!s5${i2|2P!#Q=$|i2}3MO!s?%}i2~1!#QO$~i303MZ!s>$!-'9%~i313_H9pB0131i323HGR!s3$2i333_H8!s3$3!yG7!ym/i343_H7!sS$4!sSE53_H6!sS$5!sSE63_H5!sS$6!sSC!sF+0!ss;73_H4!ss$7!sSE83_H3!sS$8!sSE93_H!y^$39!sSE:3_H1!sS$:!uwE;3_H!s3$3;!sSE<2_H!sR$<!sR?2!sR$=3Hfl!x|$=i3>3HIN!s`$>i3?4HOUT!s4$?!uDE@5H!zG%013@!tqEA3HPB!sS$A!sSEB3HHD!sS$B!sSEC3HPV!sS$C!sSED2HW!sR$D!sREE2HS!sR$E!sREF3Hsp!sS$F!sS=i3G2RF!wB$Gi3H2Ch!s2$Hi3I2Cp!s2$Ii3J2Cw!s2$Ji3K3Hol!s}$Ki3L3Hao!s3$L!weEM4Eout!sT$M!sTEN3Ein!sS$N!ubEO2Lh!sR$O!sREP2L!v5%P!sREQ2Lw!sR$Q!{+ER2HC!sR$!#4g$8i3S2MF!s2$S!t8C!sL$9!sLH!}_FT3HR!tY%T!sSC!wNC!sl$;!sLH<!xBEU2Zs!sR$U!sxHH!v/HI!sLHJ!x/C!v{%i3V2MP!s2$V!w/EW2M!}E%W!tRH!#65EX3Hpb!sS$X!syH<!syEY3Har!sS$Y!sSEZ3Hsc!sS$Z!sS'1!{X<[4El!-<v$3[i3\3Eh!s3%\!xxE]3Ew!sS%!zA>i3^3HS!#;@$^i3_3HRZ!s3$_!t/E`2H!#8&$`!u>+0!u>;a4Hto!#4G$ai3b4Hpo!#;[$bi3c4Hpo!s|$3ci3d3Hav!s3$di3e3Hpd!s3$ei3f4Hle!#4^$fi3g3Q1!#@A$gi3h3P2!sh%hi3i2P!#=4$i!tf?!u:%j2P!#AH$j!x#Ek2P!t?%k!sREl3HDI!sS$li3m3!u-'mi3n1X!s1$ni3o2M!u'%oi3p2m!v/%pi3q4reg!x%%qo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fpn_e : forall regs (regs0 : bvmap 5 word) m1 m X (r : word),
  DI m1 m X -> FPS m regs0 -> FPREGS regs -> getr regs0 1 = r -> ret_ok r ->
  getr regs0 8 = zw S -> getr regs0 9 = zw strm ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_flush_pending + 0x90)) : word) m s6p_rom) (mkst R r m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_4p.FXG.Walk.HREGS R /\ getr R 1 = r /\ getr R 18 = getr regs0 18 
    /\ (forall r' : reg, reg_in r' [1; 2; 8; 9; 18]%bv = false -> getr R r' = getr regs r').
Proof.
  intros regs regs0 m1 m X r HDI (C1 & C8 & C9 & C18) (P8 & P9 & P2 & P20) P1 Hret Q8 Q9. open_di HDI.
  rewrite P1 in C1. rewrite Q8 in C8. rewrite Q9 in C9. rewrite u_zw_small in C8 by lia. rewrite u_zw_small in C9 by lia.
  pose proof (u64_range r) as U1. pose proof (u64_range (getr regs0 18)) as U18.
  assert (P2' : getr regs 2 = zw (SP + -32)) by (rewrite P2; f_equal; lia).
  run_gen FPINS 20%nat NoDirs
    [RVal (EVar 36); RVal (EVar 32); RVal (EVar 35); RVal (EVar 37)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)]
    [bv_unsigned r; bv_unsigned (getr regs0 18)].
  exists R. split; [exact Hms|]. split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS; repeat split; reg1 HR Hfr|].
  repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition FP_CLOB : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
Definition fp_pre (X : deflate_state) : Prop :=
  let X1 := tr_flush_bits X in
  BINV PBL X /\ 0 <= ds_pending X1 <= PBL /\ ds_pending X1 < 2 ^ 31 /\ 0 <= ds_pending_out X1 /\ ds_pending_out X1 + ds_pending X1 <= PBL
  /\ 0 <= cs_avail_out (ds_strm X1) < 2 ^ 31 /\ 0 <= cs_total_out (ds_strm X1) < 2 ^ 64.

Theorem call_fpn : forall regs m1 m X (r : word),
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_4p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 1 = r -> ret_ok r -> fp_pre X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_flush_pending) : word) m s6p_rom) (mkst R r M s6p_rom)
    /\ DI m1 M (flush_pending X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_4p.FXG.Walk.HREGS R /\ getr R 1 = r
    /\ (forall r' : reg, reg_in r' FP_CLOB = false -> getr R r' = getr regs r').
Proof.
  intros regs m1 m X r HDI HRG P10 P1 Hret (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (wf_lbs _ HWF) as Wlbs. pose proof HRG as (Q8 & Q2 & Q9 & Q20).
  (* [comment removed for export] *)
  destruct (fpn_a regs m1 m X HDI HRG P10) as (R1 & M1 & Hms1 & HDI1 & HFPS1 & A8 & A9 & A2 & A20 & A10 & A1 & Hfr1).
  (* [comment removed for export] *)
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH R1 m1 M1 X ((waddr! (AddrP.f_flush_pending + 0x24)) : word) HDI1
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) A10 A1) as (R2 & M2 & Hms2 & HDI2 & Hfr2 & Hag2).
  assert (HFPS2 : FPS M2 regs).
  { apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
    eapply (FPS_agree (Fbits S p ds) M1 M2 regs HFPS1 Hag2); [| lia | lia].
    unfold Fbits, ds6p_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia. }
  set (X1 := tr_flush_bits X) in *.
  assert (FR2 : FPREGS R2).
  { unfold FPREGS. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
  (* [comment removed for export] *)
  destruct (fpn_c R2 m1 M2 X1 HDI2 FR2 ltac:(lia) ltac:(lia) ltac:(lia)) as (R3 & Hms3 & FR3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - (* [comment removed for export] *)
    destruct (fpn_e R3 regs m1 M2 X1 r HDI2 HFPS2 FR3 P1 Hret Q8 Q9) as (R4 & Hms4 & HRG4 & B1 & B18 & Hfr4).
    exists R4, M2. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
    split; [exact HDI2|]. split; [exact HRG4|]. split; [exact B1|].
    destruct HRG4 as (C8 & C2 & C9 & C20). unfold FP_CLOB. reg_frame.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B18 & B1).
    pose proof (DeflSlow6_6p.fp_len_eq X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    (* [comment removed for export] *)
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R3 m1 M2 X1 n ((waddr! (AddrP.f_flush_pending + 0x48)) : word) HDI2 ltac:(apply ret_ok_even; reflexivity)
                ltac:(lia) ltac:(lia) ltac:(lia) B1 B10 B11 B12) as (R4 & Hms4 & C10 & Hfr4).
    set (M3 := wbytes M2 _ _) in Hms4.
    assert (HDI3 : DI M3 M3 X1).
    { subst M3. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 _ HDI2). rewrite fbytes_length. lia. }
    assert (HFPS3 : FPS M3 regs).
    { subst M3. pose proof HDI2 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC) & _). destruct HC as (_ & _ & _ & _ & Eout & Hao & Hol).
      apartF 0%nat 7%nat A07. apply FPS_write_other; rewrite ?fbytes_length; [exact HFPS2 | lia | lia | lia | lia]. }
    assert (FR4 : FPREGS R4).
    { unfold FPREGS. rewrite !Hfr4 by reflexivity. exact FR3. }
    (* [comment removed for export] *)
    destruct (fpn_d R4 M3 M3 X1 (Z.of_nat n) HDI3 FR4 ltac:(rewrite (Hfr4 18%bv eq_refl); exact B18)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & FR5 & Hfr5).
    assert (HDI5 : DI m1 (Defl6_2p.fp_tower S p zp M3 X1 (Z.of_nat n)) (fp_tail X1 (Z.of_nat n))).
    { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
      cbv zeta in HD6. subst M3. unfold Defl6_2p.fp_tower. cbv zeta. exact HD6. }
    assert (HFPS5 : FPS (Defl6_2p.fp_tower S p zp M3 X1 (Z.of_nat n)) regs).
    { apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06. unfold Defl6_2p.fp_tower. cbv zeta.
      destruct (ds_pending X1 - Z.of_nat n =? 0);
        repeat (apply FPS_write_other; rewrite ?length_Z_to_le_bytes; [| lia | cbn; lia | cbn; lia | lia]); exact HFPS3. }
    (* [comment removed for export] *)
    destruct (fpn_e R5 regs m1 _ _ r HDI5 HFPS5 FR5 P1 Hret Q8 Q9) as (R6p & Hms6 & HRG6 & D1 & D18 & Hfr6).
    exists R6p, (Defl6_2p.fp_tower S p zp M3 X1 (Z.of_nat n)). split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
      eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5 | exact Hms6]. }
    split; [exact HDI5|]. split; [exact HRG6|]. split; [exact D1|].
    destruct HRG6 as (C8 & C2 & C9 & C20). unfold FP_CLOB. reg_frame.
Qed.

End Walk.
End FXG.
