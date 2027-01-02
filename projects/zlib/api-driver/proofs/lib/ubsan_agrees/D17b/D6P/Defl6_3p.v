(*                   (zlib 1.4): the P twin of flush's 1.4             (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_2p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6_3p () := KReplay.lz_vm "#$},C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/V4D17b3D6P9DeflKit6p2DI!spe6Apip8DEFL_K6p!sv`8!sv$_1p4FR64!sqi5HREGS!wz25Logic2eq00C8!wrVPropExec4getrK!yID!z^>1Z!zW/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!skZ8DSLayout6p_strm!u_@1I!sD?!{;X!|D@:ds_pending!t&t9ds_w_bits!t%t;ds_strategy!t't8ds_level!u,{startC56Stdlib6ZArith6BinInt1Z2le!sB<3mu!tdu>ds_lit_bufsize!~f83and00!{hZ7BitsLib2BR!#4_[2DP5DPImg5psegs!#8+jFd!spkRZ!|Oyindow!t%t7ds_prev!t#xhead!t#xstrm!#4Uysize!t%t<ds_hash_!|f<2ex00I!#<NU6CatSim6msteps!#=:bmkst!{o`6Segs6p7s6p_romC<!sr^!#?~%3p3FXG4Walk6hdr_st!#E+;4bool!#4M[9!#=|$Tac6reg_inK!t6<list!#?s3!sF31K!tvA2!#6Ea6BR_out!#?ub;dsl_scalars!src:dsl_array!#>&g9TreeM!s0$tree_len!tqd9dsl_pendA!spZ6MemRel9!s7$!wG^!sn&6mapped!uMc8dsl_SIZE!soc=p!#D7&_bufC!#>C7notK!#O@B2!v5a5cell!x[d8p!#<#%!t}<3na!~$?!sE$1!{2g6ZIface7arr_len!sysget!#K^eprev!smfhea!{7\Z!#4E&z!#4Ed!sr'9zsl_inpu!#:{`<DeflBlkApi6p8zsl_outA!#Dgi6RZmisc!stj3CST!ubm5rod!#WVa!ti-GDo!#LG<sub!|%n3arr!#CTs8cs!yc&!u<<add!sC<6of_natC!#6?;length!u,t:cs_out_!#Idv<cs_avai!{x$!#9&76eq_in!#M|j<region_facts!wM=pow!#Se=t!#3]b6zp!#B_^!sm'5zp_in!v8j9dsh_flush!swj8!#@-$_iC4!vh&9micromega;ZifyClasses;rew_iff!yv$!xp2Peano2lt!siB5mkrelI!#<z?0!x?34Znat5Nat2Z6inj_lt!#aZ72eq01!sb>9is_nonneg!yH<>pow_po!sN'!#O-7!#bi$0!sj<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xm$!#kU=!#Kw$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#Q:A1!sxA=!sx0C!xo<4find!#:p;3fs!#8c,5Lists7ListDef3nth!x;=prod!#qya!#@W/3ZRFK!t<A1!u==snd!#mz@;bv_unsigne!#;0e6Apip4dp_S!srj7dp!#^y[!su65d!#:Vh!ss+za!#I_dp_zalloc!teof!tec8zp_zfree!td`!#wN'9frame_im!#9z82or00C;!t8Z2DP2Zd4DS6p;ds6p!#qq&!#T|_4cell!tag=!ta$!#rQ'!sxf:!sx$!#rF$!too!#r;$!sxf@!sx$!#Z2-!#C_iapart_ij!xIZ:FillWinMem5!sq$!#7Ml:zr_!#IX$sK!#9-96Forall02I!zWZ!#fk$8sideco!#u']!so+c_deno!#J+Z!#hK+3mkE!#9z<app!t0d6NoVa!#_C[!sn,2F!#k1d3F0'K!x1j5!soZ!$'e,4expr02!sok1!uQk1K!$84?5Instr;branch_!sX$3!sXT4!sXT6!sXT!v/l3!soa6!#3e$!vvV!#iNa<cell_read_a!#Xx88!#Xx$_r!#JtH1!#\W<modul!#_R<9mod_small!#TFA9and_morph!sOB6eq_if!#mK88!#Ur$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#VpDapp!#QqE5!wSI3!#P;D7!#}8_3rdnC!#4Kc2ed!#qvC1!$E-:?!s<26BvBase=bytes_le_to_Z!xq,7!w1&?Relation!#[v+flexivity!sTEBPreOrder_R!s]&!$53<;le_preorder!#Wx?2!wtE!sI7!#YU:3!y:D5Psatz!s{P2!s{K6!sOK5!sOK7!tuN1!w/@3!|pF8!wSE!|lF5!t8F6!#_:<add_0!#6x7!sk37!#N975False00!#F4B1!#EC`9scs!#EDi=!t`%_of_rev!#di73and!u$\!t8,7pins_okI!#B:i!#bPF!yHF4!#6Mevv!v<d8vb_go!#Hdf8f!spk7rg!sp$I!#BIg!#Mwa7flat_ok!sla6sok_ok!#:zJ>Riscv!sE+8store!tS]!vy,>symex_!sv'!#3S2!#p?%e!#oUEe!#@qA7!#qN%!#DU<to_na!#3Pd8!yD&!z6e;!v;&ou!#y#a!#^p'3dfC!#JO`9sym!$[Y%1!{vbsentry00K!smh!t\b!uN-!}Wb3run!xie!uK$!t_%!$Wi=N00!#kP@5bv_eq!#3xaregs!#3xe_reg!#73echang!$>#[!so-sr_pi!$A?[!uM&5sr_id!v9binv!v~d4s_pc!sia9mem!#B,_!v2+_log!#OFV7CatExec6wbytes!#N9RZ_to_le_!sc%!#gEh=DI_st!$`c{;se!t'`!#iG6!u$&b!t{t?!t{-!#kHZ!$B[>set!u&t>!$eh+!u%r5wrap8!#=/h;!wz%adle!$<Wuset!$[2x:cse!u+^!u~5<!u~%statu!$i]t:!v#%atus!$539x!$KkX!}<67DI_eq!$[Ma!#{1+HREGS_via!#dZ;tra!#:kb6s!$Lo^!#<I+:!$[>$_sub".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p FR64).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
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
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma d42_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_3p.FXG.Walk.HREGS regs -> getr regs 13 = zw 42 -> ds_wrap X <> 0 -> - 2 ^ 31 <= ds_wrap X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1a0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_3p.FXG.Walk.HREGS R /\ getr R 10 = getr regs 10 /\ getr R 12 = getr regs 12
    /\ (forall r : reg, reg_in r [13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P13 Hw Hwr. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_wrap C48.
  assert (RD48 : exists bs, rdn DPImg.psegs m (zw (S + 48)) 4 = Some bs /\ bytes_le_to_Z bs = ds_wrap X mod 2 ^ 32)
    by exact (cell_read_at DPImg.psegs m (S + 48) 4 _ _ C48 eq_refl).
  assert (Hwm : (ds_wrap X mod 2 ^ 32) <> 0).
  { intros E. apply Hw. apply Z.mod_divide in E; [|lia]. destruct E as [k Hk]. assert (k = 0) by lia. lia. }
  pose proof (Z.mod_pos_bound (ds_wrap X) (2 ^ 32) ltac:(lia)) as Hwb.
  assert (Hsx : szwrap 32 (ds_wrap X mod 2 ^ 32) mod 2 ^ 64 <> 0).
  { destruct (sx32_cases (ds_wrap X mod 2 ^ 32) Hwb) as [[? E]|[? E]]; rewrite E; lia. }
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 42)] 10%nat
    [true; false] [RVal (EVar 36)] [(36%nat, 2 ^ 32)] [ds_wrap X mod 2 ^ 32].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma d113_blk : forall regs m,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_3p.FXG.Walk.HREGS regs -> getr regs 13 = zw 113 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1a0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xcc4)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_3p.FXG.Walk.HREGS R /\ getr R 10 = getr regs 10 /\ getr R 11 = getr regs 11
    /\ (forall r : reg, reg_in r [12; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG P13. open_min. open_hregs HRG.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 113)] 16%nat
    [false; true; true; true; false; false] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma d666_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_3p.FXG.Walk.HREGS regs -> getr regs 13 = zw 666 -> getr regs 10 = zw strm -> cs_avail_in (ds_strm X) = 0 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1a0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xccc)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_3p.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 11 = getr regs 11 /\ getr R 12 = zw 0
    /\ (forall r : reg, reg_in r [12; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P13 P10 Hai. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_avail_in) C8. rewrite Hai in C8.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 666); (10, EVar 35%nat)] 12%nat
    [false; false; true] [RVal (ELit 0)] NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition hdr_st (X : deflate_state) : deflate_state :=
  set_status (set_strm
    (set_pending_buf (set_pending (set_pending_buf (set_pending X 1) (arr_set (ds_pending_buf X) 0 (wrap8 120))) 2)
                     (arr_set (arr_set (ds_pending_buf X) 0 (wrap8 120)) 1 (wrap8 30876)))
    (cset_adler (ds_strm X) 1)) 113.

Lemma hdr_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> ds_w_bits X = 15 -> ds_strategy X = 0 -> ds_level X = 6 -> ds_strstart X = 0 -> 2 <= PBL ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_3p.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6_3p ()) [] "#1?op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005OS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006YS1Eg007iS1Ff2f1f0O<g0094S1G!s],5flush!s[$f4O5g00:@S1H!tn%:ZS1If5g00;\S1JQ!ux$<?S1K!uf$!v3$LO1S1Mg00<]S1Ng00=9S1OQ15Q1MO2dO3O2g00=\S1Pg00>aS1Qp,1p!uc%RO3Q!t;$Q1If6Q!t1$Q!t+&2Q11!vr+SO1S1TO1S1UQ1NQ!t/&U!t/&Q!t&$?hS1VO1!sy$g00@FS1Wg00@df4O1Q1V!t:&Wg00B@S1Xf5O1!t;$1!s%'!t;&YO1S1ZO1S1[!sZ-C[S1\f6!sq3E8S1]f7!sq&!tv$^!sE-FRS1_f8!s\&g00GoS1`!uZ'!t?&ag00HKS1bg00HhS1c!x8$!sy&!ye$dO2S1eO2f9Q!xoHQ1EQ1Ff<f;f:!xe$JHS1fg00JcS1gg00KeS1h!w1-!w4%!s+/!s%22Q!wF%iO1S1jO1!s$'S1k!s3,!s9'l!t$7!s/%kO1S1m!sW3n!tY:!sO4og00L!ul>O6S1p!v91Q1ef<f;O;Q!ux$N7S1q!vaM=f<g00OAS1rf;O1g00P\S1s!s2&R5S1t!s2&SNS1uf;O1O?Q1f!xp+TgS1vf;O1Q1v!xF&O3!sG/VBS1w!sG%w!sG-HQ1WQ1c!s?%!y$'O3O2O2!|a$W`S1xQ1>!s%$xQ1B!s%$fg00X:S1yQ1hg00Y>S1zp,2fxfA!|m$<!w/41!s5-!wG2!{j${!wA'|!wR1!s='}Q1NO3S1~f?g00Z@S20O5Q!tD'1!tD@!s+/!s>+ZO1S21O1S22!t@7!tD$23!tD%24f0Q20O5S25!vt&!|,N@f0g00[LS26f>O1O<!sg$!#5t91O5S27!x#'=Q1I!uS&5Q1M!t\&8O2Q1RO3S29!sO9K!~R$!sT&:O2!v<4!v9/!s/+!w@92;!sn&<O3S2=!t?<!sj%7O1S2>O1!tL+?!tz+@Q16Q15O1S2A!#6:$\bS2Bg00]BS2C!vC$^JS2DQ2AQ2:Q!s/&8!s/&!t8,1!#8b$2E!t3+F!sJ1U!s=&G!sa7SO1S2H!sa&!sG42Q1YO1S2I!sG8[!s:/2?g00^jS2JQ2A!|B$!s$$S2K!s1,L!|R$_JS2MO3S2N!vY,3f1O2S2OQ1IfCf1O2O3!#<|$i201rpB1120!};%!s$%i211MpB0121O2i221R!s3$2O2f0Q1gQ1hQ1lQ1nQ1oQ!#4I6>f=O;!x'$!#4DM@f?Q1rf>O1Q1s!s,%t!s,%u!{0$!#40+Q1v!s?%!#4'5Q1w!sB%!#3~6>!#3~6!tvSAf@Q1rf?!tv%!s,$t!s,%uf?!tv4?!tv>?!tv;?!tv5Q!#5o6Q1y!wR$!#4G%EQ1~fCQ20O5Q!#3BVDf0Q26fB!#3=&!~y%!~V%!}C%2@!zK$!yq'!yh%G!yh/!yc5!y^'!yY/!w5NCfBQ1rfA!w5%!s,$t!s,%ufA!w54B!w5>B!w5;B!w57!s{-C!s{>C!s{;C!s{3!x0GIQ1~fG!x0]H!x0%F!x0RK!~~%P!x3Q!v='E!v=>F!v=;F!v=5!s]-G!s];G!s]1!vrGMQ1~fK!vr]L!vr%J!vrRO!{|U!ut'I!ut;J!ut1g00_j!#73CLfKf=!u1$g00a0S2Q!sY/fL!sR'fKO8!sK%b<S2RQ1h!sB%fKO4!s>%cGS2SfKO1!s5%d_S2T!sM'p!sM,eiS2U!tY+fL!w9$g00g1S2V!sz%g00h6S2W!wT%2VfLg00i?S2Xp,1pO1Q1eO3!#No$jMS2Y!uy$A!sw&0O1g00jfS2ZQ1@O1S2[O3O1S2\Q!sP'fNf1O1Q!s?%!#;1&31x!wN$3!wN/!z7%!v22M!v2+L!v2$Q!v,%!s=$fL!u^$Q2SfL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!{hGRQ1~fP!{h]Q!{h%O!{hRT!{hT!wM2O!wM+N!wM/P!wM$O!wM+O!wM/P!sV$O!wM5P!w<+P!wM3P!wMAR!wMH!tl'Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!y9GVQ1~fT!y9]U!y9%S!y9RX!y9U!w'$S!w'$R!w'+S!w'/T!w'$S!w'5T!vr+T!w'3T!w'AV!w'F!tW$T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!xZGZQ1~fX!xZ]Y!xZ%W!xZR\!xZUSfV!vn/!v7$fW!vn5X!v]+X!vn3X!vnAZ!vnD!tK'Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!x9G^Q1~f\!x9]]!x9%[!x9R`!x9U!vb$[!vb$Z!vb5\!vQ+\!vb3\!vbA^!vbB!t61]!s}+]!t63]!t6A_!t6>!wpGbQ1~f`!wp]a!wp%_!wpRd!wpU!vM-_!v<+`!vM3`!vMAb!vM@!sh$a!sy3a!syAc!sy<!wFGfQ1~fd!wF]e!wF%c!wFRh!wFUVfc!v83d!v8Af!v8>!sf$e!sfAg!sf:!vvGjQ1~fh!vv]i!vv%g!vvRl!vvWg!u}Aj!u}:fV!#WWOjfiQ1rfhO1Q1s!s,%t!s,%ufh!#WW%g00kHS2]Q1hfjg00lLS2^!ti'!#e#$g00mUS2_g00n4S2`!s8$nSS2aQ1WQ1rfiO1O2g00ofS2b!s:/O!va%!t''119S2c!t''aQ2_!s%$`!#eG$dQ!sw&s!sc%Q!sr&s!sr92@S2e!sr-!se+t!se1t!se-g013GS2f!sj$Q!#v&&!v[&1SQ1u!sS$6!sQ%4SS2g!sQ$!sH$!sD'!#Pj$15]S2!sA33!sA%70S2i!wmMkfj!sg'<g018>S2j!sK$!vf&!uy&!uA&!sQ'5!y|/!|-GoQ1~fm!|-]n!|-%l!|-Rq!|-U!xR$lQ!zF3!yC'!xW'rfk!xW/!s5&!y>/mQ!z,0!yx-l!yx1l!s`6!ys:!s`0t!s`0!yn$m!yn9l!yn&Q!yi%m!yN+l!yi&Q2!s<3!#6r$!y_Nnfm!sb'<Q!yZ-l!yZ%!s,$!u$$!sL'!yZ2!us'n!vU<m!vU1m!vU3n!vU<!s`0t!s`0!vU$n!vU9m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'5!}/QsQ1~fq!}/]r!}/%p!}/Ru!}/Zp!xl<o!xl1o!xl3q!xl<p!xl1p!xl3q!xl9p!xl1q!xV+p!xl-!s<1!xlTrfq!sb'!xl0!u<$s!s,%!u$$!sL'5!|A7r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!{]OwQ1~fu!{]]v!{]%t!{]Ry!{]Zt!x0<s!x01s!x03u!x09t!x01u!wr+t!x0-!s<1!x0Tvfu!sb'!x00t!x0%!s,$t!s,%!sL%5!zy0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$t!s,%!sL%5!z=M{Q1~fy!z=]z!z=%x!z=R}!z=U!wL$x!wL9w!wL1y!w6+x!wL-!s<1!wLTzfy!sb'!wL0x!wL%!s,$t!s,%!sL%5!yY-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$t!s,%!sL%5!y1Jp+01@Q1~f}!y4]~!y4%|!y4Qp+01B!y7U!w&$|!vl+{!w&-}!s<+|!w&W~f}!sb'!w&0|!w&%!s,$t!s,%!sL%5!xg+hf~!tJ+}!tJV!wL$f~!se'!tM0}!tM%!s,$t!s,%!sL%5!xOLDQ1~!w5$!xR\p+01C!xU$p+01A!xXUF!xXUh!t9$!vv'!vA$!vyZC!us%!sk%A!w#2!s:&Q1s!s0+t!s0+!sX+5!xX&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!xRJH!xR&F!xR`G!xR+E!xRUJ!xRU!vmQ!s'$E!v;&D!to&g019IS2k!sG$O1Q1f!sz&!s6+Q2Ug01:YS2l!t1@!t#&EO1O8!v'$!si%!z0%V!s3$g01;dS2m!s\'O2S2nQ1EO!#]M2!wY$!#i{@!xx1F!xx+F!xx+F!xx+F!xxNL!xx&J!xx`K!xx+I!xxUN!xxQ!sN%f0Q!x4%H!x42I!x4'Q!x/IH!x/'J!sd%!x/-IQ!wu=K!#nrB!t`,J!t`RI!t`'K!sd%!t`-J!t`>L!#ku>!yU1J!yU+J!yU+J!yU+J!yUNP!yU&N!yU`O!yU+M!yUUR!yUY!wf,L!wfRL!wf'N!u$%!wf-M!wf>O!#p]B!tNKM!tN'O!tS$!tN/N!tN>P!#mx<!y41N!y4+N!y4+N!y4+N!y4NT!y4&R!y4`S!y4+Q!y4UV!#3cZ!wTKO!wT'Q!w'$!wT/Q!wT>S!#rNA!vU&!sf<T!#rN:!x:1R!x:+R!x:+R!x:+R!x:NX!x:&V!x:`W!x:+U!x:UZ!x:[!vl$T!vl>W!vlIU!vl+U!vl+U!vl+UO1O5f0!sZ2V!sZ+V!sZ+V!sZ+V!wH%!$Fu&!#kf&!tb$O1O2Q1bQ1a!$H%,2S2o!w@&!sX/s!sX-!$HU6!#Z1&!sM-w!sM2g01<AS2pg01=PS2q!tp&WO!v9$!s5$!sW&1S2r!t'-g01>jS2sg01?GS2tg01?gS2u!sA%@GS2v!sr/O2O1S2wg01AcS2x!sA/S2yO2Q2sQ2tQ!sf$Q!sa%!tF'O2S2zO1S2{Q!s_%!s?/|!ta&`Q1VQ!so$1`Q2{Q2w!y;/!{TJ]!{T&[!{T`\!{T+Z!{TU_!#GGS!yZ5Y!#_g$!yH<Z!yHIZ!yH9Q2pQ!y>+Z!y>%!y//!x86!sO'!xs%}Q!xn+!s<$S2~O2Q!x82~!x8,}!x81!uH7[!uHI[!uHF[!uHK[!uH+30!uH,!s<$S31!uH4!s9$!uH%30!zXTa!zX&_!zX``!zX+^!zXUc!zXa!wn$]!wnI^!wnF^!wnK^!wn,2!wn,!s<$S33!wn53!wn,!z6?!tw$_!twF_!twK_!tw,4!tw,!s<$S35!tw55!tw,4!yeRe!ye&c!ye`d!ye+b!yeUg!yea!wE$a!wEFb!wEKb!wE,6!wE,!s<$S37!wE57!wE,6!y<2!tN/c!tNKc!tN,8!tN,!s<$S39!tN59!tN,8!xkPi!xk&g!xk`h!xk+f!xkUk!xkW!vt/e!vtKf!vt,:!vt,!s<$S3;!vt5;!vt,:O!~X3!t/7g!t/,<!t/,!s<$S3=!t/5=!t/,<!w{Nm!w{&k!w{`l!w{+j!w{Uo!}h[!vU7i!vU'!vR,!s9&!#>H2!sE'!%',$!#>T'!sx4!sF&!s&$2!sf6k!sfBk!sf,!wZI21!wZ&o!wZ_20!wZ+n!wZT23!wZU!v41m!v4Bn!v4,g01CAS3>!#7+,r!uu$!sg%W!#~W$!v7%!$9B:f0!$95'!ur$!t&$7i241z!tr$4frQ2ofEO6!st,0!$:8=o!su/1!$00&!tr0s!t7+!tr02!$1,1!th,!sW$!ul%7!tc&o!#@B+fB!tj/1!$1s2!sN+!st00!tg7t!t6+!tg03!$&71!tg,!sW$2!tg0l!#;D+f?!tg/2!$&}2!sN+!st0!u]&g01C]!ztC!%+n'ra!{%/,2HH!zu%!}&&E!sD$!yj$!s0$g01E1S3?Q1aQ1KQ22O1S3@O2S3AO2S3BO2S3C!sf-Vp,1SO2S3D!zT$sp,1S!%0A0!%0;11Q2E!ze$!s$2S3EO2Q!t4%FO2S3G!t4%g01ENS3H!{o$!yq&!{i&s!z&,2o!sc&O2S3I!tn/!xb+!s[,c!s[7J!s[1e!s[3!wg+!#UD$!#@U'2!sj-K!sj1!$L4%O2S3L!sm'!$LH,!ud'MO2S3N!sa0!%?P'2S3O!sa&!s:'!v|02I!vZ%P!s,%QO2S3R!s~&!w]$T!s~/g01EjS3U!y?$!uS-!s8+Q2|O2S3V!uH+W!sb/G1S3X!sb+S3YQ3H!se$!s;'!|;&2r!v40ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3a!#8S$3CQ3a!#7vI9!#7v$27!#7v_8!#7v&26!#7vT;!#7vS!uW&fQ3GQ3`!u`J=!u`&;!u``<!u`+:!u`U?!u`U!uW%fQ3IQ3_!u`JA!u`&?!u``@!u`+>!u`UC!u`U!uW%fQ3JQ3^!u`JE!u`&C!u``D!u`+B!u`U!%2-T!uW&fQ3KQ3]!u`JI!u`&G!u``H!u`+F!u`UK!u`U!uW%fQ3NQ3\!u`JM!u`&K!u``L!u`+J!u`U!%-LT!uW&fQ3TQ3[!u`JQ!u`&O!u``P!u`+N!u`US!u`U!uW%fQ3WQ3Z!u`JU!u`&S!u``T!u`+R!u`UW!u`UWQ3Zg01H7!#DTd!#Ci$!sN%O2S3bQ1`!s6'Q1K!%G]$3cO2S3dO2p+02B!$e]Np+02V!w/&r!vI$!#qB&!s0%t!s0+u!s0&!%>H$!#Ga'V!$^HD!t,$O1!$Km+!s8,!$TO,!ss&!$U48!si4s!si>!$M@8!si4t!si3f!si+!$Fl6!sT'!$Fo+!sR$!sI$!sE-!$A2%!sB8!zy$!$6aP2W!t`&!sk+!$:P12!#vo'2!#vo'2!#vo'!sX$!$ecRp+02[!}-&Y!}-`Z!}-+X!}-U]!}-T!xs+X!zSIW!zS4W!yh6Y!zS?X!zS4X!si9!zS=X!zS4X!zS6Y!zS<X!zS4Y!z7/X!zS1!sB4!zSWZ!t`&!sk+!zS3X!zS+X!zS+X!zS+XO!$f\:!t'$!w6?Y!w64Y!w66Z!w6?Y!w64Y!w66Z!w6<Y!w64Z!vr/Y!w61!sB4!w6W[!t`&!sk+!w63Y!w6+Y!w6+Y!w6+YO!$g=Rp+02_!~a&]!~a`^!~a+\!~aUa!~a]\!y\?[!y\4[!y\6]!y\?\!y\4\!y\6]!y\<\!y\4]!y@/\!y\1!sB4!y\W^!t`&!sk+!y\3\!y\+\!y\+\!y\+\O!$h,8!t%$!vI?]!vI4]!vI6^!vI<]!vI4^!v,/]!vI1!sB4!vIW_!t`&!sk+!vI3]!vI+]!vI+]!vI+]O!$h]Pp+02c!|}&a!|}`b!|}+`!|}Ue!|}]`!xo?_!xo4_!xo6a!xo<`!xo4a!xS/`!xo1!sB4!xoWb!t`&!sk+!xo3`!xo+`!xo+`!xo+`O!$iD6!t#$!u\<a!u\4b!u@/a!u\1!sB4!u\Wc!t`&!sk+!u\3a!u\+a!u\+a!u\+aO!$ikNp+02g!{K&e!{K`f!{K+d!{KUi!{KU!x&'d!x&<c!x&4e!wf/d!x&1!sB4!x&Wf!vf%!sk,!x&3d!x&+d!x&+d!x&+dO!$jI4!s}%!tj-e!u-1!sB4!u-Wg!sp$!sk-!u-3e!u-+e!u-+e!u-+eO!$jjO2k!z0&i!z0`j!z0+h!z0Um!z0U!wT'h!w8/g!wT1i!sB/h!wTZj!v:%!sk,!wT3h!wT+h!wT+h!wT+hO!$k</!sx%!te-i!teZk!sp$!sk-!te3i!te+i!te+i!te+!%99%!y9Jo!y9&m!y9`n!y9+l!y9T31!y9U!w3$l!w3/k!w3Zn!us%!sk%l!w36l!w3+l!w3+l!w3+!%6j%!tGVo!tL$!sm&m!tG6m!tG+m!tG+m!tG+m!$SaL33!xR%31!xR_32!xR'30!xRU5!xRU!vmP31!tg$!v;&o!to+k!sB$O!$fA/!s6&!$YyK!uf$8!uy$!sd%!y~%V!vq&!$UK:33!$k8M!tb%s!s0+t!s0+u!s0&!x\L7!x\&5!x\`6!x\+4!x\U9!x\Q!sN%f!$k8%33!wu24!wuR3!wu'5!sd%!wu-4!wu>6!$k8K35!t`R4!t`'!vo$5!t`/5!t`>7!$k8K!t`%s!s0+t!s0+u!s0&!yUL;!yU&9!yU`:!yU+8!yUU=!yUY!wf,7!wfR7!wf'9!u$%!wf-8!wf>:!$k8i!vB$!tN$:!tS$!tN/9!tN>;!$k8I39!y4+9!y4+9!y4+9!y4N?!y4&=!y4`>!y4+<!y4UA!#3cZ!wTK:!wT'<!w'$!wT/<!wT>>!$k8D3=!sf>?!$gJG3=!x:+=!x:+=!x:+=!x:NC!x:&A!x:`B!x:+@!x:UE!x:[!vl$?!vl>B!vlI@!vl+@!vl+@!vl+@O1O5g01IHS3e!v4C!#zm=!%^N&!s%%dO1S3fO1S3gO1S3hO1S3ig01JXS3jg01KCS3kQ3i!sV&3iO1S3lO1S3mO2Q3HQ1^Q1KQ18O1S3nO2S3og01K[S3pg01L@S3qQ1WQ3kQ2tQ3Hg01L_S3rQ3iQ1^g01MAS3sQ1WQ1^O2S3tQ3mQ3nQ!s:%!sw%uO<g01M[S3v!$Hu13A!$Hu$S3wO1!$>j&tQ3wO1O2Q3vQ2zO1S3x!sA'{O2S3yg01N@S3zQ1aQ!$Bo${!u?$VQ1aO2S3|!sU&3@!uX&!$=[$!x#%S3}!s/'~!$?I&aO2S40g01NhS41g01ODS42!t,%f1O3pB0000i252Ha!yT$5S43Q40Q4!u''!t-,!y/$5S44f1Q3sg01Ohg01PN!t7'O2Q3|eS45O1S46Q3}Q2Jg01PoS47O1g01Q[S48Q!s3&R;S49Q1W!s3%YS4:!s3'S7S4;g01S[S4<!s;'TFS4=g01TeS4>Q4>g01UES4?g01UeS4@!$oK$VPS4A!wy+4Bg01W3S4CQ!s<%!w{$4DO4g01WZS4EO7g01X:Q!t6&Q4?O2S4Fg01X\f0f2Q3sQ2Bg01YNS4GO2S4HQ1H!s9&nf0f2O2Q4GO3dg01ZZ!tH$Vf1O3O4S4Ii264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3of0i297__arith!s<$9i2:7__sat14!s7$:i2;!s7&3!s7$;!s='<5cstr0!s5$<i2=4cstr!s4$=O4O>Q2V!}K%g01[9S4J!t|$Wg01[VS4Kg01\2S4L!s<%O2S4MQ!|}$\RQ1E!~#%2sp!~+1O6S4Ng01]`S4O!s`%!x|$VO4S4PO4S4QO3g01^@S4R!sF&4QO3!#49$1!$-9$!#^m%g01^]S4SQ1<f0O2S4T!{J%4TQ3RO2O2S4Uf4f1!&ac%2S4VO2i2>2Hx!zx$>!s+$!t#$4U!#5:/E!#5:0!sQ$1123Q!#4[`3lQ3jQ3k!s/$!#3y&K!&On$4!z''XQ3pQ!#3o0Q3rQ3lQ4W!#3Q%4WO2!#3b&uO<Q!#3R4C!#3R%4Y!#3R-4!#zC$3xQ3yQ3{Q3~Q43Q44Q!}3'!|y$Q!}%&Q!||&Q!|w&Q4;!{],=Q!|c$Q4?Q!|Y$!|>&!th$4CQ4DO4Q4EO7Q4FQ4I!{6%!{&%!zy&4Xf!z7%9!zL%!zX/!zO%!zG6Q!zB'Q4KQ4M!v3$NQ!yN%ZO3Q!yI,Z!yI1!$L9+!y;/V!y;%[f6f1Q4V!#;U%!y,/[!y,0G!y,:g01_G!x{3HPO4!#6p$p,1SO2g01`S!sK=!$OC,g01ab!sP9Yg01bo!sB81f!so%g01d<S4\!ug&!ud&!s5'Q!$Tr'1;O1S4]O2S4^O2!tD$eF!t$CfSS4_!t$1!s5'Q!sm+g\!|3Sp,2HFO:g01hlS4`!$Rt&!%Av&!$V612Q2H!$Ut%4a!s/'bO2S4cQ4bO2!sW6!s%3;!s[%d!$Vm34e!uO$1`!sk1!&gk1!st21!&gq$4f!sk'g!s~3!s$%Q4cO2O2p+03I!&_}:p+03N!%,0+=!#CV%O!&[_%3n!&\`$4hO2Q1P!yq$!$pC+!sU41a!sU&i!sU$!vq+!xf%jO1S4k!sd>KQ2>O1S4l!sl&mO!&_I$!sT;12!$Ze%S4!tv'o!tv&!$>j%!&WwLp+03R!#Go%P!#Go_Q!#Go'O!#GoT!&FFT!v:/QQ!woBRQ!wa$!wL7RQ!w69RQ!vs<!sg1S!t&=S!t&:S!t&9!wuJV!wu&T!wu`U!wu+S!wuUX!wu`U!vP=V!vP:V!vP;!se1W!se:W!se7!w5JZ!w5&X!w5`Y!w5+W!w5U\!w5`Y!v3:Z!v37g01i!u#%!uI++03Xp+039O5g01jVS4p!#u8$3Y!$hB41Q1LO1S4q!#7K&rO2S4sQ3gQ1!sl$XO1O5!$lM%!s8%YO1Q1WQ!s|+[Q!sV$f0O5!uH$4f0Q1[p!zh$6!sM,Z!sM%Q1[!tf$kY!sb$!u+/Zp+03;O5!t%/!u#,4gO1S4tO2S4u!sn$\!sZ$!tm/!s8$[!tm2]Q!sV$!tm1Vp+03T!tm/\!sM%Q1V!tm$lk!sb$!tm/!t+$=!tm/]!vn5!&{y%S4vO2S4w!sx$]!sd$!tw/!s8$]!tw2_Q!sV$!tw1^p+03U!tw/^!sM%Q1^!tw$n:!sb$!tw/!sZ$?!tw/_!xg7!xb'O1S4xO2S4y!s}$_!si$!t|/!s8$_!t|2aQ!sV$!vu6V!t|/`!sM%!vu'oL!sb$!t|/`p+03A!t|/a!t|/9O1S4zO2S4{Q3m!$m>+5g020aS4|!#Xvb`O1Q3h!#KI%!s7,!#KN+3O1Q3cO2S4}!#KK8!s['!sS+!#X<$!s4%O2S4~!t/$c!#XA&cO2S50!#Kh7!#C?$2S51O1S52!#Kk+5!s>&3!#Kn5!#X6$4]O2S54Q!#X''4]!#X''4^!#X''55!s/'6!#WF%!#Wn$4]!#Wn+!#Wh%57!#Wh/!sk,!#Wh%58Q46Q55f4Q45O1S59!#MFi!vY,5:Q!#Vt+!vV$;!#MYC}!#MY&i2?!#U8$2!#UI$?i2@!s7&2!s7$@i2A!s7&1!s7$A!s='B!s=&!#Uq$B!se%!#N?0!#Qk&hQ2_Q3mO1S5<!w7%3cQ4lO2S5=!#Qk9!x{$50Q5<Q4l!#Qt&!sX$>O<Q52Q!xU854Q56Q57Q!w>'Q!w7f5;!w#,!tQ%?!w#C5=!#QZ/!v5%@!v^/!vS=O@g0221S5@!#Qb%!|J&g0239!#Xn?5A!#R0$5B!#RD&hQ!s:&O2Q!~eji!~e3i!~e11^O2S5C!~eI4~!#d1$Q3t!~J8!%<E%S5DO1S5E!~J-D!s>%F!xs~!xs1!|t%B!xhDC!xh]!|='iQ!|5'1^!z0&G!|5:!v[&!|5&!|&%EQ!v5~!v524BQ4CQ!{wFG!{w_Q5@Q!{;,i!{;,g024NS5Hg024oS5Ig0268S5J!#;l%dg027?S5Kp+03fg028D!yu$DQ1Wp,1S!s0%Q4j!s9'!$hV%!s=%!%%W'!s5%!%&I'2J!v+$!'/h&O3S5Lg028aS5MO3S5Ng029iS5Og02:mS5!}I$QO3S5Rg02<2S5Sg02=;S5T!#nD0!s%[5<O1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lQ4rQ3gg02>DS5mQ1!t4$nO4S5oQ2DQ5IQ5SQ5lQ4tQ3gQ5mQ1VO1O4S5p!sE%g02?MS5qQ2Mg02@V!sI$!#:x%1S5r!sY/s!sx1v!sx'!uA$tO4S5u!sH'qQ4Gg02AHQ5t!sJ$!uV$vO4S5w!sJ2B:!sJ$!sf$x!sB3lS5y!sE,z!tO1zQ3mQ!x12!v5%{O1S5|O1S5}O1S5~O1S60O4S61!sh1x!v3162!v3+C^g02DgS63Q5lQ3n!#Ek0f!#Ek'64O3S65Q63Q60!#p'%3S66O2S67!uD/Q5y!t8'!t@/8!uh2En!sL,rO4S69!sG&68Q2JQ5IO1O3S6:O3S6;O3S6<O3S6=O3S6>O3S6?O3S6@O3S6AO3S6BO3S6CO3S6DO3S6Eg02F`S6F!}U'!#L]'Q1[f9g02GkS6G!}2$[!s+$H!s2%f0O3!#Gh$!#8r5!%Li%S6HO1S6I!#8r+6H!s>%J!#5c~!#5c/!#Bx$[O2S6Kg02HIS6LQ6K!#5sB!u]'Q1[O3!#5~Zg02I0S6MQ1[!#f%&bQ3nQ2tQ3gO1S6NO2S6OO2S6PO2g02IPS6QQ1[Q6PQ3jQ1!%8:'!u6$RQ3H!sC%O2S6S!#W>$!s<+!t//1dO2S6TO2S6UO2S6V!t+$J3S6WQ6RQ6S!s+$Vg02J\S6X!s4$RQ3sp-0Q6RO2O3Q3p!uw$W!t+$Wf!#H'$3!s4%Q1Wg02KBS6YQ3H!#qF$O1i2C1y!sM$C!sS%S6Z!v`%!#Jy&[O2Q6PQ6Ug02K`S6!yg%!s%13?!t=/!s19!sJ$!sS$s!tY%LFS6\!tg+LiS6]Q3?!tg&4O2i2D1m!sc$Di2E1n!s1$ES6^!vQ$a!tn'aO2S6_Q6OQ6TQ!tl81b!tlE!sJ$!tl+Q!tg'Q6]Q1b!tb,!t]%!tX'`Q3n!#ra$Q6NQ1dg02MMS6a!#?G%!s%%2tQ2t!v2;q!t>&2tf0O!#ZE&3S6b!~,$d!uZ'!y0$cO<S6dOBOBS6eO<O6Q6IQ!}K8!#Nc$!ya%f!#Nc+6T!#Nc'!yx%g!#N]%6h!s/'i!#Nf/6T!#Nf36j!#Nf/6U!#Nf16k!~q96hf7!#Nx$6l!~~Fg02N2S6m!#3'8!#3BEVO2S6ng02NVS6o!#3B-!sc?6KQ4Cg02O=S6p!st-!yz$qQ10Q1:!#7`$r!sv&!#4<>!~F5K!sf%2S6sO2O2!#PK+F!#Oj%!sh%F!#4bFi2G!s[&5!s7$G!sa-!#Cy+3O6O8Q1xQ48!'6k$6tQ6t!#dJ&?Q6tO1S6ug02O`S6v!#9G%eQ1PQ2sg02PaS6wQ!#D#$gQ5NQ5OQ5PO4S6xQ5lO2S6yQ4rO2O1Q3gO4g02QfS6zQ6tf0O2S6{O!'\g'2RHS6|f0O1Q6wQ6xQ5nO2O3O2i2H2bs!yw$HO2eQ!#EM+Q5QQ5oO4eQ5HQ5IQ5RQ5pQ6DQ!#;A-!#_1%Q1Vf7Q!#;<%V!s+$!#5M$V!#;<,!|@;!#:ew6nQ6LQ6n!#:UIVQ1V!#:U\Q6M!}G$PO2Q6Q!s1%!#:,0!{y$}!~_'PO2S6~!#:,%}Q6gO2Q6W!s1$~!s7%Q6X!s/$}!#9Z&}!#9ZA6Z!t6%!#4d&VO2S70!#93$Q!#4aA6fQ6iQ6jQ!#3G<Q!#3@GQ!#3;V6nQ6o!wp,S7!xHE4CQ!~cK!w:+!~S0!s+$F!xUL!~=<S72!~@%!~8/6uQ!~'3Q6yQ4t!}`+Q!}Q,Q!}L1!#FT%2O3S73!#:1%!}N7p!}N1sQ6C!|n~!|n:oQ5:!w|+4!wM=!{i%!#`z'75!|vUS7!sz%=Q1`Q6w!uz$!vJ'S77!s9'rO2S78!vN6s!vN1uQ6B!#4v/!#k0%Q1^f5!#4v&^!#4v,^!#4v~!#4v>4BQ6L!#ZQE!tv'Q1^!#4va^!#4v+^!#4v3^O2S79!#Zt%6PO2S7:!#4v$!s<,UO2S7;!#5%$79Q7:!s+$;Q6X!s/$9!#5%%79!#5%E^!#[a%!#4v~!#4vo!wp-!#\aD!#4sI!vy,!#4sw!#4pLv!#4pEt!#?>$!#4h;u!}@1wQ6A!#4h~!#4h5q!wn2!#4e=a!{X$!|]\!#4Z+vO2!s1'tO2S7<!v86w!v81xQ6@g02SE!|-$`g02T3!s1,hO3Q1^O4Q1`Q7<Q!sw8x!sw1zQ6?Q3t!w|&!s[%3!s[4z!s[061Q6>!#6$/!#wD/!s/+f2!#64%!%eb+!#6:&!sI+!#6@\1W!xa3g02UMS7=Q1Wf1O2S7>!xkHg02UkS7!#Rl$3O2S7@Q6LQ7@!x{Bi2I4__x1!u6$I!uR+f0!uK%112If0!#zR+1S7A!yIZ6!'W~,!#XP2mO1S7BO2S7CO2S7D!#7L$!sU+7D!#7R%3LQ3H!s>/O2S7E!#7M$!sB2!t1/3nO2S7FO2S7GO2S7H!#7i$3LQ7E!s+$HQ6X!sg$L!#7i%3L!#7iD!yA4!#S|&!%l7+7IQ7DQ7GQ!#X-^!#WA'6_Q7CQ7F!#W6_!#V]-7BQ3nQ!#VXM6b!$J},S7JOBOB!#:W?!{^/!#V>$7FO2!#V;+!s4%H!s1$G!#}x'7K!s/%!#V5/7F!#V52!#V2/!se,!#V2$Q46Q7KQ59Q55!#;b%!uV&DQ47g02VNS7Lg02W:S7M!s?$!';F%2S7Ng02WcS7Og02XOS7P!|p%Y8!s-&!%8|$dO2Q!sa&`!#FW$QQ!sQ$!s<&3fO2Q7NO3O3g02ZJS7RO2O2!~P'O3S7S!~U-[6S7TQ1W!#8C&f1Q!s612Q!~u%2O2S7UO4O4S7V!#X&,[TS7W!#3%7!#>4\!#3G'S7X!#4/B\8S7Y!uu$@g02\[S7Z!s4$!#4C$YO2!#XG&dO2S7[O3S7\O3Q6oQ!#Xe$!#XZ$22!v9%]!tG+^O7S7_Q2ZQ4>O1Q!uZ:!#;aE7\!sz+`!su+!v::!ueBQ7@Q4C!u/-<O3S7a!#A+'O8O8!#6r:!#6j$i2J4__x!#?6$!$Qu&!#Ef&f0O2S7bQ1`Q2sf0Q1bf1!vV&cO!%xX%7!s5$e!#=e&bf2!sH&fO2S7g!sr,!yF$hQ3Hf2!$NK%!|7+!|='I!s+$Jf0!'m`+!#4v'p+0!$5,$eO4!#8J,!#B~~!#B~3z!#B~$m!#B~=60!#B~@61!#>>02Q6=!#>>/y!#[8+3Q!#R]Nx!#Dk1!#R>>62!tT17Q6<!#?G5!$RJ&p,1SQ64O2S7if0O!&#E'!sQ+aO2S7j!sP'!#;/$k!$BA'!#?wH!#8I+DQ47Q7L!#5+&dO2Q7O!#5&&!#531g!#53'Q!#5-2!#F='!#4n$!s+0=Q1Wf3O2S7lf3!#51&O4f2!s2-!#Fv'O4!#A3'!~T9g02]>S7!#55U!#4X&!$6Y&E!#7h$!#5K$!#4`$2!#U-'o!#LiG!sy&oQ!#5N/8O2Q!#5C$p!#5C$!#6Q'O7!#5&fp!tj'!sr+!v+e64!v+%!t0%!utR6q!u^&!sz+DO3S7r!#5rM!#5j$i2K4__x!#H&$KQ!ze+!|''f0!w}$S7sf!$Z:%2sf1Q7fO2f0!zP$!#5q'3Q1dO2O2S7t!se,2!u^$f!&O;&sf3!|^$!sA%3n!$Kq&!#6%8!s+$K!#6/8,1Sf8p+03`O!#jd$9i2L8!#ju$0!$<V$Li2M!s8'!$<y$Mi2N!s8'!$<c$Ni2O!s8'!#6x$O!#6B-!~g1VO2S7ug02]b!#H}/vO6!uh+!#Ng&lO2S7w!ut$!s<,60O2S7x!sp$!#3o'7x!v1'Q7w!v2+!#5'37!#5'08Q6;Q7!&Cj&77Q77!#NN468O4eS7y!s^-9Q6:!#S9rg02^C!#A4XL!#a<+O6!#k-E!#a>%3g02^!#u[%!#Sg[!$h,%!v\%8O3O1!v^49!w;3!$+1%Q7yg02_!$+h$RO2O6!s$;g02_eS7z!s}/!$,H%oQ6EO3O4S7{eQ7{g02`m!s?$!tR'eQ6x!+?/$!$,V%!s/%9!s84!$-g&!$/f&Q!$06+!$1%'!$1Q'!$1v'!$2K'!$2v'p!ti,!$-j'!s$;S7|f0O4Q!uQ+eQ6xQ7|O4S7}eQ7}g02b<S7~!w'$!$V]&hQ4hO2S80!$_~=hQ4iO2S81Q4kO3S82!sG6mO2S83!+Db$84!sG6oO2S85!$Wn1S86!sQ528O2S87!sr&8!sG6GO2S89Q1P!#gZ$3S8:Q41O2S8;O2S8<O2S8=O2S8>O2fFQ7~Q82Q8>fB!s1$4Q8=f>!s1$6Q8<f=!s1$8Q8;p+03b!s4$:Q41p+03aQ1NO4!s$,!t[,!vP$Q!#wx'h!#wx-8?Q5lO2!vj181!sW&8?Q5TQ5{O1S8@!sL43!sL1}O1S8AO2O1S8B!sO05!sO1|O1S8C!su47Q!s]29!s]-!#n^'1O3!v_$!s$,S8DeQ8Deg02bWQ8?!w@&DQ4L!#Lg$c`S8EO2S8FQ!$z[$8EQ3nQ5lO4Q2DQ!s=/1aQ8@!s=54lQ8A!s=6nQ8C!sk6M!sT81U!$8K+Q2JQ8F!|21S8GO3S8HeQ8HQ7~Q1fQ3DQ3H!$Xf1!s%~!s%N4eO1!s$~1S8IO1S8JO2S8K!$en%!#l{&4jO2S8LQ3HQ4jQ!sJ%MO2S8!&G]&3b!vU$!&-V&^O2S8OO2S8P!sG'OQ3H!$E9+!si%QO2S8R!sH'!#]E0!sH%SO2S8T!}v&UO2S8VO2S8WO2Q7~Q3DQ8K!$;i5!&]^%S8XO1S8YQ!$;i'8X!s>%Z!#<=Lp-0Q!#bs4Q!#bd,!#VaP7Xg02diS8[!sE7f3O6S8\O7S8]!#F>+X!#SADP4__p!#c;$PS8^!u+&1fQ7bf!ui$_!#RZ%1!#[\/!#CB$PS8`f0Q3!$zt$+01fO3!#==Y8YQ!v|~!v|D8\!#HbA!#L=$!#YA'8aO7S8b!w1+!#X0E!#J/$!z]%c!sn+d!#I8GP!w^+f1Q1`Q7s!#W`$8eO2S8fQ3Hf!{`'g!wl5f0Q3D!widO4Q7~Q8NQ8W!s/$LQ8M!w}~!w}H!#v?@!$\x$bO2!#P;/Q8\!#OJ,!#`HDg02eMQ!#O;-4]O2O3S8h!#FR&!x1QQ1`Q4bf0O2!#N+&1VQ2mf1!$eN$8i!|x7f0Q3B!%$N&1j!|v~!|v~!|vF@!|v0!woK8hQ4CQ!|e+!|bWf0!&XG%Q3HQ8i!|\$!wM8!x+$!wP$O2!wWe!|d&PQ8VQ7~Q3bQ8O!wkSQ8^Q!#7/$d!$b{'+01L!y;~!y;~!y;K!$l,'!y;K!#7,%B!y;bc!y;&f!$fB$!}a9b!wOh!y3&RQ8U!y3$OQ8Q!y3]S!%ze++01R!y4~!y4~!y4F!#bn1Q!#7S$j!#=W1kO7S8l!yP+!#<wY!#^z$Q!#m`&8mO2S8nQ!#<t:O!wIi!y-&TQ41!y-$LQ8S!y-]M!#n_0!y-~!y-71WQ!#wc+Q!#w,+!y+S!#G=84O6Q7^O7S8o!#gIB!#tx,8d!#e0J!y'1!y-$2Q7dO2S8pQ7g!#s1$!#9A/!#d+6!y2$L!#s8@5!w\YO4!#Vk/!#N\-g02f0S8q!#Vk%i!#Vk/rQ5kO2S8s!#;W%s!u<$!#OE18qQ8rQ5{O2S8t!sO&t!sO>|O2S8u!sO&uQ1^!sO;}O2S8v!sO&v!sx>~O2S8w!sO&w!sO'!#Vt-S8xeQ8xeg02g5Q8r!#Vm%3qQ1WO2S8yQ4O!$'=%5kQ8JO4S8zQ2DQ!s@0{!s@&{!s@4|Q1^O4S8|!s@4}!sZ&}!s@4~!s@&~Q2JQ8yO1S90!#V\,91O2S92eQ92Q1NQ41eQ41eg02h?!wr&j!wr-Q90O2S93eQ93Q7~g02iIS94!#`>%i!sX&k!xL/95Q4Og02jRS96Q2BQ65Q2MO4S97O4S98Q1fQ!sh-!sU$Q!sP&6!sP&9O4S9:!sP?3Q8A!#X\,iO1S9!%IM$9<Q1KQ4aO1S9=O3S9>!s{&?O4S9@!s{A5!,1a-L!#W&%9!t8$9;O1S9BO3S9CQ4GO4S9DO4S9E!sxA!$m%%!#hD&S9F!sc&!s'$H!scE!$}i&aO3S9I!sc&JO4S9K!sc>9>!sP&LO4S9M!ulD3nQ1UO3S9N!s^&OO4S9P!#X3$9QO2S9RO2S9SO2S9TO2S9UO2S9V!#XB$!$1S%kO2S9WQ1`Q7iQ4^O2!#XU5h!#XU%9XO1S9!#XU,9!#XU$9!#><~!#><&!#Wn,!#NbDQ!#uk'S9[!#=_O!#X-&!#uH$3nO2S9\O2S9]!#=X8!#X9'hO3S9^!#7;XS9_Q9YQ!vf~!vf-!#WKJ!#zA$a!#GDV8f!#AB%1!#ua$4!#G>;D!v]0`!v]Y!#:e%!w}&Q6wQ95!#w2$9a!x1&bO2S9c!td%Q9a!te,O2eg02kYS9dQ95Q65O2eQ2Bp-0Q4R!}O'7O3g02l_S9e!}F0J!sG-S9fO4Q!sl%9fO2n010!s#$20101eQ98eQ7~Q9:Q9V!$F76fQ!$3\$7j!tf$S9g!$,A'!#CY$9g!y:S!#CY:XO3S9h!w2YS9i!ziZ!#C_R!#C$O!#IxH!$%w'!{<'S9j!#C`Z!#CV$!$$~&1a!yf&S9k!#Ca\Xp+03gO5S9l!wdYO4Q7uQ7v!&Jc$!{x260O2S9m!$$`$9!{}$o!{x'm!u8/pO2e!{0&66!{v79O3Q!{q;9O3S9q!{q,q!{q6:!{q%@Q9U!#:%+!'51-9<O2S9rO2S9s!tq&!sB,=!tw+t!#64~!#640!#9tP!#Q%0!uD%uO3S9v!z7+w!#:5]!sw%xO2S9y!#6V8!#U20T!#O&ZS9z!w%~!w%2l!~+R!v{&=O2S9{!~74|!v~Qn!#:P'!yv-}!#TdFTO3S9~!v~Y!#:X78AO2S:0!xT%:!$6?'Q:0!tj,O2S:!}[+9>!}[7?!}[>?O3S:3!}[+:3!}[6@!}[%EQ9T!#zr%!tv'p,1SQ9!tt$4!tl'!s:%B!tm+!sV&9A!s;$S:5Q!%|C%2mdS:6!te+1PQ:4O1S:7!$Ds$4GO3S:8O2!#;3S!#v[pQ8aO7S:9!zR+!$Nh]!zo2!vW$:O3S:!#c8&S:<!{ZQ!vq$=!{Z2!#C'DQ!#?O'8eO2S:>!xD/f1!ti&?O2S:@!{v,!xC,!{u/f0!#CA+2S:A!{gYQ7~Q:5Q:8!x]T!$eg_::Q6oQ:=!#ra&!$99::5f!%8e\ndS:B!{O+:4Q3m!#:N~!#:N::<!#9`R:@!#5N4Q!#LJZ!#LG~!#LGX!|Z$:;!$F|$:C!#LUdQ:?Q3n!#LV;Q!#LFZQ3jg0304S:D!$^B&!&,\$1`!#Vb'3nO2S:E!%Q]+:DQ2tQ1`g030NS:F!s`+!%UR-!&,`+!},~!},55!},$!&,AD:E!},[O4S:GQ1!&+t&:4!&+m-2sQ:4Q7BO2S:HO!%}n%7f1g0310S:I!s[-SQ1<f1O2S:JO2S:KQ3HQ:JQ:HO2S:L!#:}$!s<+!s~%!$HR&S:MQ6WQ:KQ:L!sJ3!$gf-nO1S:NO2S:OO2Q6YQ:KO1!$iO@:JQ:J!$iC%!tg%PQ:HQ:O!$hG82s!$hGD!sJ$Q!%@W72s!%@W9:QQ:4!ui$!tX%4O2Q7BQ:NQ7J!$hE$f0O4Q:M!#\:5!'f/%S:RO1S:S!#9t&tQ:R!s>%T!#>1P!#316!$Wv$U!$WT-S:U!$,%v:;Q!$T6MoQ4CQ:C!#zE4!tIW!$%P%!tI'S:V!tLG7!%4b&O7S:W!#RXH!w,&1!#Zs&0!#>f%Xf1!#{?&2sQ:X!{h+!sQ%f1f!{t$Y!#o[$!#_6$E!|2'Z!#R~4f0!}-&;O2S:[p,1Sf9O3S:\!~jYi2Q3Hx!#3O$Q!{%&!&89%O8!#oc2!#[^%!uP%]!#HB'9a!#FS2!#FH&Q!#FC1]O1g031WS:^Q2mQ9B!sr$!$^h$G!&'u$e!#H^19CO4!#I-4D!#I-=DO3S:_!#I-+_!#I-5E!#I-$HQ9S!#\V8!#\Y'!$WM/!%5B':`!#Ll$:!'_s%7!ug4jQ1Pf0O1Q!ua%!#ie'VO2O1S:b!ui-!w5$4!#J^%3LQ!s{=!vd$!$Xn,:c!$rV'!#J4&d!#J4X!#\gR!$o8D!$nce!#IG&5:O3S:e!#Qs0:f!$_rL!uX'eQ!$mp$7hQ!#]''!xB,g!xB&hO!$myT!#]+%4S:i!}?YQ7~Q75Q:d!x+&!%;_'!#GE,!zG+!#@=&!#bF~!#bF\:f!#af`:h!#aT@Q!#a0ZQ3jQ!#DU,!${y'!#DZ-!x~-j!#D_4Q!#DZ8!s95!#Dd~!#Dd<!$a$'!#Dd<j!#Dd^k!#Dd+!zJ+!#Dj0!za,t!v~+1S:lO2S:m!#D}&3f1Q!#Dx'!sX+!#C3$n!#Dt&mO2S:o!#9F%!s<+`!#;`$pQ6WQ:nQ:o!sB,!#7P/!#CN,!%ky':qO2S:r!#Dw%n!#DwH:PQ:mQ:r!#Dl_:!%2,,!s/+7IQ:lQ:q!%-AQ!z&7S:s!#E&-pQ:SQ!#DSU!~t2!#DQ+7lO4S:t!#DLY!#BTH:e!#Cz4!t6:!#\>@!#w:$!$ts-!-7Z%!$tx%:u!|3'!#:>A!#D\I!#:D&:uO3!#\T,S:v!#5[M!$s#,!#DG$0!#Dg-f0!#4F-wO2O2Q7!$}o$`f!$rb$3Hf3!#:p%bf4!$s7%!#\~+S:x!#6M9!$rd0:[!z_+f9p+03jO5S:y!#39X!s+$!#E+8!#q8-fQ!#pr/!u_,z!#E%,!#AC99nO1Q!#B+/!#Do3F!#Do6G!#Do=GO3S:{!#Do+{!#Do5H!#Do$KQ9R!#fw/:`O2Q9g!#fZ'!$-e,2S:|!#G=8`O1S:}!#CQ3~!#CQ~!#CQp!#f`E!~>+S;0Q9j!#CC\!w/&gO2Q9k!#C1<Q!#Bh^:|Q:~!#=X~!#=X:6q!#=XC|!$w=[!#e@-`!#Ds+!#eE~!#eE8;0!#x#]!#3#'!#a~8!$':Y!$'7~!$'7}:e!#M4$;1!#ey1!$'7cQ:g!w1,!#f40!#Hdq!#E,-:`!#bk2`Q:lO2S;2!#Dl7:`!#Df$;3!#D4%;2O2S;4!#7#$!s<+!so%!yP-O2S;5Q6WQ;3Q;4!sO3:qO2S;6!#DX$;3!#DXK;2Q;6!#DXb:!uL$!#am%`O2!#DT%!#Ci/;5!#Cig!#CY[!#a#@e!#a#S;1!#D'4!#Av_Q:w!#_`0w!xl1Q!#AF<Q!#@}u!#_'-:zO2Q9p!#LH%!#>Q9z!#\$+a!u0-!#^h?I!#@w6J!#@w=JO3S;7!#@w';7!#@w5K!#@w$MQ9Q!#@w%9sQ9t!$$K+<!$,4$;8!#B~8rO1S;9!$$F,;:!$$F~!$$FIk!#ItD9wQ9|!#~mOm!v3%9yQ9}!#~F2!$/412!yxYQ7~Q;8Q;:!#@%~!#@%49uQ6oQ9{!#@%B;8!#@%f9rQ3mQ!$5k~!$5k_9v!#{[$;;!#{[]!$5`%Q9x!#{[@!$5IYQ!#x--9r!#<A19r!#x-$;<O2O2fW!#<>-9r!#<>%=!#<>&<O2S;>!#<>%=!#;m+9r!#wt+;?Q6WQ;=Q;>!sJ3:NO2S;@!#<9%=!#<9L<Q;@!#<9b9r!tu$s!w~$r!#w$8;?!#<9Y!z#3!#v<x9v!#<;T!$q[5!#X1_8j!#W~,!#udY!y]$A!#=&/;A!#ud/!#u[0Q!#Wd-!#=;-f0Q:[!#6M'f9!$BUZ!s+$!#=D;:!{V%!#:s8:1!#=4'9=!uQ$!#=/@>!#=/6L!#=/=LO3S;B!#=/+B!#=/5M!#=/$P!$nN%1fQ!$\Q$!&jZ&U!$>e2!$]a$2S;C!uK87kO1S;D!%Zh$!#=@$E!#=@~!#=@-!$>AD9[!#s2I!%e;%!u_$F!$=SW!$=H$9]!zz&1!vi/!zM/Q!$<~^;CQ;E!#=\~!#=\44DQ6oQ;F!#=\CC!#=\f7kQ3gQ!$_Z~!$_ZZ!y@%r!#g3$;G!$:9e9\!%ou$!$:9t!#t]-3g!#tX1dO2S;H!#tSK!&L+$6c!#tI~!#tI<7[!z6DH!z6[O4!#@|+7k!#@|17kQ6NO2S;IO!$:++!#A#+7k!#A#%J!#A#&IO2S;!%G;%!s<+!so%!#jt&S;LQ6WQ;JQ;K!sJ4!#?v,dO1S;MO2S;N!#A7%J!#A7LIQ;N!#A7b7k!}?$s!{Y$kO2Q6NQ;MQ6d!#A7-L!#A7~!#A7c7r!#A7TG!#VL5!$7/[3nO2S;O!#@I0O!xz+Q!$6e6Q!$6NZ!s+$!#VB>!$k#-!#=z1!#=o99b!#VJ+U!#BP$!#@<?N!#@<6O!#@<=OO3S;P!#@<+P!#@<5Pe!%Y61O4O4g0327!sz/!$~e$!s}$O2S;QQ97Q2DQ;QQ99!s/'?!s/'D!s/'G!s/'J!s/'L!s/'OQ2JQ;Q!%^l4S;RO4S;SeQ;Sg033Ap,2fxQ1hg034NS;!&n|i!s%~!s%~Q5~O1S;UO1!s$~!s$lS;VQ2DQ2BQ2M!s/&4G!s/RJQ2B!y;3S;!&vL$?Q8EO1Q6zQ8EQ5nO2!s<6!&K:';X!sD6t!sZ760!s<1;XQ2J!s4'!tZ/S;YQ8GQ91Q;Rp+03lQ5LQ5M!%,/$Q1}!'@>%jQ20g035XQ5mQ23O1S;ZQ2D!tO$T!$4_%!s4%mQ2;!s4+8@!sK,3f!sK,TQ3g!s40h!s40i!s40l!s4,l!s~'A!s/3!&q3&!s4W!%`,4!'PA02!y4<!tt,5[!s40\!uy,A!s=-^!sK0_!s40!vb,8C!s=-b!sK0c!s40d!s40e!s40!w405!w405!w405!w405jO1Q2J!y>%3!s$aS;[Q2Dg036bS;\g037iS;]!%-w%!&wg%KQ11Q!,%'%;^!%e5$DQ;\Q;]Q8AQ9<Q3mQ5r!s=/!%0n,2!#E_%!x40!'UI1!s/+{!t3%_!x55S;`!tH15lQ9A!tH$v!tH3V!tC2;_O1S;a!sf;!u0$JQ;\!%gV1;bQ;U!w=$yQ!%9T'!%9C'!%92'!%8y'8~!s/&!%9&'2!'X>&8!,+h$;c!%i,%!sJ/!ty&!sB8d!s=83f!s=9g!s=9h!s=9i!s=9l!s=9m!s=85<!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9!y#95e!s=9!y>95!y>95!y>95!y>95j!s=%!%A:-!s$cQ2DQ96Q65!s/'6!s/&9>!s/'C!s/'F!s/'I!sJ4NQ2JQ96!#<10d!t1,!#E8$96O2S;eQ!%=F$!tE%66O!~i%!+L^$;d!sU&!s%%8EQ1WO2S;fQ3qO2S;gQ8EO2S;hQ4OQ!s4$!s/$fQ3qQ4O!sV%!'/2$O4!#_=$!%tO,DQ!s^EzO4!&=L%0!sYKv!t9+t!sYKt!tlZr!s^+n!vU&h!#6@/9S;iQ7|Q3sQ4Lg0390S;jQ48!&$L$2S;k!t#$!s9+Q!sU$O4S;lO2Q1HQ;kg03::Q1hQ;TQ;VQ4GQ;WQ;Yg03;<Q1}!#AM%!$d+$5LO2Q;RO5Q!&%W&8Q;lO3dQ4Hg03<IS;mQ16f0O1Q1!+;C$1!%{R$6f2O1f1f0!&AQ'4Sf3!'yJ$S!/C/$O3S;n!#OM$!sI,!%g1$!s/$0O2!sc&6f3O1!sA$!'Z^%S;oQ;n!sB&4O1!t$$!sB&g03<g!'vG%3f0n20!#MN&12!s-%0i2R2b!#Ou$Ri2S2b!%rV$S!s+$ES;pQ!uM4;opB112R!s+$S!s+$ES;qf0Q1<Q1~Q1PQ1}O1S;!#p%&1}!w7%!uM$!sK%!uO$Q1<Q;rO2O3dO4i2T1HpB212Tf4f3!u+&L!'_<,fg03=KS;s!%L,%m!%L,-;tg03>QQ;iO1S;u!w3%fQ2A!#Qj%!/Iw$3?Vg03@_Q8Gg03AhO2Q;uO2O2Q2MO3S;vQ!&+/&!wD%S;w!&+;%!,SJ5!t`%BlS;x!#Ps%kQ;tQ;iO4!'a,4!,U]%3!,U]%!s@&f!&'b&!u5$D1!u5&yO2O1g03E4S;zQ;t!s_$g03F<!sG&{O3!sn$!#Si$!#T}%2O!'fq-fQ!vG+n!vG0|Q!v=0!uj+!ua'40!ua8Q!u\+lQ;|!u\:n!u\&l!u\:|Q!uR%Q;zQ;|!ss&!uC9!'d}H40!t@&n!si$S;}!'e$Zo!'e$'m!'e$S4!yC&~O!'e'O!wl040!wl/<0!wl=!t53!wc0nQ<0!wc/;}!wL4<0!wL-<0!s\%!wL4!tj01!tj01Q;uf1!tj5!v,+3!yXBoQ<1!yX94!,Z9%3o!yX1!&4A&<1!u2/1!sP%!u22!yPJ4!t8%42!yP%<2!yPZ43!yP'41!yPU6!yP$<3!yPP!w^+3!%[:-;uf3!w[51If!t2$Q!t23!wX/42!sw&4!xW04!wk/<2!wT+4!wT'4!wT/4!so%!wT4!t^47!%{&$!uv$7!yAA43!tg&5!tg05!yT:5!xB&3!yT1!&9x&<5!t~/5!sP%!t~0!yRJ8!t6&6!yR&6!yR[7!yR+5!yRU:f!'q~R!wO29!wO-9!wOB6!wO&8!wO07!y806!w8+8!w8'7!w8/7!so%!w82!t3-7!t3&9!t308!x\:!,UM%47!x\1!&>w&<8!tJ/8!sP%!tJ-!xZJ<!t4&:!xZ&9!xZ[;!xZ+9!xZU>!xZT!vs+9!vs&;!#33/!w}-9!vY+<Q!&DY,4<!wL0:!vl/:!v0%!vl0!vW3!,WR%4!,WR$S<;!t5+=Q1P!#az$<<g03G@S<=Q!s%1!s_%:7g03HCS<>Q3!$_a-<?O3Q1PQ7uO1S<@Q<>!#X7+aO2S<AO3Q:7Q!s^&!s9$BO3Q:}!sQ0`O2S<CO3Q;9Q!sy$;D!sY$gQ;^O2S<D!uT+S<E!#u\+!vT%!uE2!vT+=!vT0FQ;Z!vT+!xu%Q;b!vT>>!vT&<!vT&G!t5+>Q<<Q!vG8<!ub$?O3S<HQ<@Q!uu+!uj'!uZ3!uO,!yg%ef0O1Q<E!'vQ%7uQ1W!ti5!+WT%4=!|~1?!tf<=!tf'!%#S&!tgP!'w\%!$nO+vO6!wC'!v4BHQ:c!t;OQ;pQ!#L0&24Q<<!&x|&3!#L$124!#L$'<<!#L$%!#K{$!#6T&J!sM$3!/}v&<!sj$dO3Q<<O3Q6GQ1=Q<<!sQ$!v~3!,^1%4?!v~1Af0!v}9?!v}+!udQi2U1b!v~$Uf1Q24f0!vw+!t\-@!t\&>!t\1@!v?$!t]7>!t]Z!y@%!#6KQ@!uw$!tE$O<g03I@S<I!'ps]!wF$!t#,!#h-':4f0!%:a44?O1!#47$JO!+H9,<JO1O2!$:+k!$Wl@;Q6LQ:!'yfB!xU$!'+i+Q:XQ:XO!'+k'p,1SO1!$#2RS<K!$#5$OC!w~SA!yC&@!yC'g03JUS<L!w=0O2!xC$L2S<M!xCbB!t?&A!#5z+NQ!t=%@!#9H-O!$}4,VQ;aQ;a!xh8@!xh'PO1S<Q!xk-P!s>%R!xn~!xn-!'2a%!%iM'n!$x+'!xyJf0!$w`%V!#??%12IQ!'2_[<QQ!upn!$|Gc@!$<,$<S!v2&S<T!$CIB!'O#H!sx+!$YqI!&oJ&0!&oJ&<UQ!'OG-7!+J;$!$1X,!${6-!#3q$!$Z+Z!%IE%MQ;aQ1KQ4dO1S<!&mW%H!sA,!'6K$3nO2S<WO2S<XQ<XO3eOG!~;SBQ<=Q<N!#8N&g03MBS<YQ<Og03NcS<ZQ1Wg03P6S<[Q<O!|z$g03QVS<\Q;aO1S<]O4O2O<Q!#7tcC!#:8+B!#:82S<^Q<Y!~e&A!~e/_Q!ts$Q<[Q<_!~j%!ta%S<!x9$!#8^9!+fE&<a!#8^/!-@6$!#6+\!u:%^!#<7'<LQ!tU$!v@%!#5qbD!#=U/C!#=U:S<b!tG$!vN'B!vN/c!vN-c!vN/!#HD%d!$o?,Q;`Q;`!v^8B!v^'eO1S<f!va-e!s>%g!#<D~!#<D,eQ6L!$~J+!#<DKwQ:w!#6CefQ!u_n!#6C9!#5`E4!$GXC!#5`T!#5N$75Q3!+3v+!#5SDA!#5Se`Q!#5K3`Q!#5@$hQ<h!#5@W!|I%b!#FX'<YQ<d!{q-d!$LJ,<\Q;`O1S<i!#51$g03Rg!}qSp,2H!tH$E!#HE2D!#HEBS<j!}s%!}y,C!}y/k!u--k!}y6l!sF-l!uN/!uF$S<!%Od+9r!~;8!+hf&<nO1S<o!~;-n!s>%p!~;~!~;-9vQ6LQ!%|n'!~;K;AQ;A!#GY+!+f2+1!zYZ<oQ!uiP!$R=B!}}`!$\l,!$RY;!}o4!$IK$!$Rn[B!|}S!{[%j!#PO&g03T9S<qQ<mg03USS<rQ1uQ<mO!%0M/!|y$Vo!|y\F!#RC5E!#RCJS<sQ<q!}/3D!}//t!|g-t!}/6u!sF-u!}/6vQ!un&v!un1S<wQ;^Q7k!}D8D!}D'x!#@9/xO!#Qq~!#Qq/7rQ6L!&B=+!}>LOQ;O!#Qqb!z@&A!z@S!xz%s!#Wa&g03XBS<yQ!w1$!z%&Y^S<z!#gyFJ!#YQ%H!#YQ$!#gvYI!#gv'G!#gvTL!#gvNfHQ<z!uF>!-7>%4G!#[q0IQ!0QO'!uWX!-7O'4!-7O'!0QM:I!+pK0fIQ!0Q<'!s>3:O2S<{Q2<!sA5?O2S<|!s\%!vT0P!vT&!-8LG!#3<1!#3?%F!#^\RS<}Q7~!w35!/<{%4F!w31HQ24Q<}!w4]G!sd$!w5$EO1O<S<~!w8?HO5S=0!v`0H!'5$$=1!'5$$=2!sD3:O2S=3!wA$S=4!sD3?O2S=5!sb&6!wG01IfJ!#tZ,!/>K5S=7O2S=!tN$9O2S=!t:$;O2f7Q7~Q<~Q=;g03Z8!v2U<y!#7o5E!#7o,=<!#7O+=<!#7o4==!sF-=!#7o4=>!#7o%=>!#7o0!#nE$=?!w],f0Q3sQ1C!tc3!tQ-!sP&!tS'S=@!tV&!sH&=@!tN2!tK%!s]+!tM4A!#Ga%CQ=?Q=AO3e!s5,!yF,3eO?Q7~Q=0Q=:g03[!+{0;4HfHQ!0Y=2FQ!0W>$S=Bp+04Cf@Q4HO:!sx$2Q=9!#jX%!xn%!z#%!s6$HQ1=f0!yK$!#iH$S=Cp+04BQ=1f@Q28Q3s!$7f$Q28Q=B!}a&6!t#$4Q=8g03\WS=DQ1=Q=3!#r$/H!#r$-=Eg03]5S=FQ;[!{1$O2O1Q1PQ2;O1S=GfDQ2:!'gN%=Q=G!t4$!z}%=3Q=G!#ll'=G!u0/2<!u0'!#nC-=GQ2!#nC';!#nC1=G!#nC'2!#nC1<{f0O6i2V1!#;H$V!u^$6Q=7Q!uY&!$%B&=EQ!uA&?!uA'RfDQ2?!u9+1RO2S=HO6Q=6!wE'RQ=CQ=HQ<|f0O!#=D$V!}`%fBf1g03^:f1Q=BQ2LQ4Hf0O5O2i2W2Hr!uZ$W!s+$0!$e?2i2X4HDI!#D}$Xi2Y4HDI!#=q$Y!s:%!s2;i2Z3Hms!s3$Z!uz%!s2%i2[4__rc!s4$[!tE$Zi2\4Hinv!s4$\!&$g$n211100001012!s/$0!#x6$Ti2]3Hf!u-%]!sSE^2H!0^1$^!sRC!#<B%!sL&0!sL-123000i2_1e!u-$_i2`4Hsok!s4$`i2a3Hfb!s3$ai2b3Hv!s3%bi2c5Hpin!v#%ci2d4Hsc!v`%di2e4Hsc!v|%ei2f3A1!x%%fi2g3A1!&lu$gi2h3C!s@&hi2i4C17!#T+$!%Vh$ii2j4C19!sH%j!s+%i2k4C20!t'%!tv%ki2l3C8!zQ%!%MK$li2m3P2!uw%mi2n2P9!s2$n!u}+0!vw;o2P!#<G$o!vQ7!sR1p2P!#De$p!sR?2!sR$q3FR!#EL$qi2r3Pz!,Aw$ri2s3Pza!s3$si2t3Pin!s3$ti2u5Pstrm!s5$ui2v2PS!s2$vi2w3MO!s?%wi2x1!zE%xi2y3MZ!s>%y!s9'z3_H!uu%zi2{3HG!yO%{i2|3_H!u7%|!ucE}3_H!-g5$}!sSE~3_H6!s3$~!sSD303_H5pB0130!sSC!x-D313_H4!ss$1!sSE23_H3!sS$2!sSE33_H!y1$33!sSE43_H1!sS$4!uwE53_H!s3$35!sSE62_H!sR$6!z3D373Hf!{y$37i383HIN!s`$8i394HOU!~z$39!uDE:5H!zG%013:!tqE;3HPB!sS$;!sSE<3HHD!sS$<!sSE=3HPV!sS$=!sSE>2HW!sR$>!sRE?2HS!sR$?!sRE@3Hsp!sS$@!sS=i3A2RF!wB$Ai3B2Ch!s2$Bi3C2Cp!s2$Ci3D2Cw!s2$Di3E3Hol!s}$Ei3F3Hao!s3$F!weEG4Eout!sT$G!sTEH3Ein!sS$H!ubEI2Lh!sR$I!sREJ2L!v5%J!sREK2Lw!sR$K!{+EL2HC!sR$L!s+$2i3M2MF!s2$M!t8C!sL$3!sLH!}_FN3HR!tY%N!sSC!wNC!sl$5!sLH6!xBEO2Zs!sR$O!sxHB!v/HC!sLHD!x/C!v{%i3P2MP!s2$P!w/EQ2M!}E%Q!tRH!#65ER3Hpb!sS$R!syH6!syES3Har!sS$S!sSET3Hsc!sS$!y1+1!{X<U4El!+V-$3Ui3V3Eh!s3%V!xxEW3Ew!sS%W!sS=i3X3HS!#;@$Xi3Y3HRZ!s3$Y!t/EZ2H!#8&$Z!u>+0!u>;[4Hpb!#5&$[i3\3Hs!ti%\i3]3Hlv!s3$]i3^4Hst!vi%^i3_3Hw!wq%_i3`3Hp!tJ$3`i3a3P1!#<q$ai3b3P1!s@%bi3c3HRG!s3$ci3d3HDI!s3$di3e1X!s1$e!u7$Di3f2m!#=0$fi3g4reg!tb%go").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition pend_pc (X : deflate_state) (pnz pz : word) : word :=
  if ds_pending X =? 0 then pz else pnz.

Lemma hdr2_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_3p.FXG.Walk.HREGS regs -> 0 <= ds_pending X < 2 ^ 63 -> ds_status X = 113 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x320)) : word) m s6p_rom) (mkst R (pend_pc X ((waddr! (AddrP.f_deflate + 0xd98)) : word) ((waddr! (AddrP.f_deflate + 0xcc4)) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_3p.FXG.Walk.HREGS R /\ (ds_pending X = 0 -> getr R 10 = zw strm /\ getr R 11 = zw flush)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hpd Hst. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_status C8. rewrite Hst in C8.
  unfold pend_pc. destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    run 20%nat [false; true; true; false; false] [RVal (ELit 0); RVal (ELit 113)] NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; split; reg1 HR Hfr | fr_weak Hfr].
  - run 8%nat [true] [RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
Qed.

End Walk.
End FXG.
