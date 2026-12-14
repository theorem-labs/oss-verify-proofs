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
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6_6p () := KReplay.lz_vm "#${=C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/V4D17b3D6P9DeflKit6p2DI!spe6Apip8DEFL_K6p!sv`8!sv$_1p4FR64!sqi5HREGS!wz25Logic2eq00C8!wrVPropExec4getrK!yID!z^>1Z!zW/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!skZ8DSLayout6p_strm!w-9or!|D/!uy6!{7X!|@@7ds_wr!#3c?Z03C56Stdlib6ZArith6BinInt1Z2le!s`@1!u#t:ds_pending!td<3add!sC=mul!tdt>ds_lit_bufsize!xM83and!x0v8cs_adler!y2xstrm!xl>t!w,=po!|;[7BitsLib2BR!#52[2DP5DPImg5psegs!#8WjFd!spkRZ!wvt9ds_window!xyxprev!t#xhead!v'y_size!t%t<ds_hash_!~I<2ex00I!#;xU6CatSim6msteps!#<dbmkst!zn`6Segs6p7s6p_romC<!sr^!#?P%6p3FXG4Walk5t1_pc!s{vst!#ER;4bool00!#4HY9!#>J$Tac6reg_inK!t6<list!#@A3!sF31K!tvA2!#6@a6BR_out!#@Cb;dsl_scalars!src:dsl_arrays!}Og9TreeM!s0$tree_len!tqd9dsl_pendA!spZ6MemRel9!s7$!wG^!sn&6mapped!uMc8dsl_SIZE!soc=p!#B`&_bufC!#@z7notK!#OfB2!v5a5cell!x[d8p!#;z%!t}<3na!~$?!sE$!#Ffg6ZIface7arr_len!sysget!#L+eprev!smfhea!{7\Z!#4E&z!#4Ed!sr'9zsl_inpu!#;w`<DeflBlkApi6p8zsl_outA!#Dbi6RZmisc!stj3CST!ubm5rod!#W|a!ti-GDo!#Jw<sub!|%n3ar!#MPt8cs!yc&!u<;6of_natC!#5z;length!tht:cs_out_!#IBv<cs_avai!{[$!#8e76eq_in!#MZj<region_fact!~_d6zp!#Aa^!sm'5zp_in!uWj9dsh_flush!swj8!#?0$_i!#K|7!#_1$0C4!zr&9micromega;ZifyClasses;rew_iff!yY$!sm2Peano2lt!siB5mkrelI!#<@?0!|I34Znat5Nat2Z6inj_lt!#aF72eq01I!tN5:ZM!tY,!sw$!ve$!#hu=!#Hq$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#N4A1!sxA=!sx0C!xo<4find!#8/;3fs!#5z,5Lists7ListDef3nth!x;=prod!#oAa!#=Q/3ZRFK!t<A1!u==snd!#kB@;bv_unsigne!#8Ge6Apip4dp_S!srj7d!#kX$!suj5d!#8Nh!ss+za!#FYdp_zalloc!teof!tec8zp_zfree!td`!#tn'9frame_img!|$eSlow6_1p6wf_lbsC;!swZ2DP2Zd4DS6p9ds6p_wrap!#RS`4cell!t_g<!t_$!#pX&!swf@!sw/_buf!#NQg!#o@$!#Gl:8eqb_spec!#6+;7reflec!#?65!#Jo+eqb!#56;4negb!sa=leb!#cFq6trl_s!#JW<8le!uiB8BoolSpec!#>07!#A>:2!#=FC5Psatz06!sOK4!#>c=3Pol!#>aE!sp&2!u>N1!#C6?2!#BpE8!#@kD2!#@kH3!t<F6!sqI1!#3=`<cell_read_a!#QK=modulo!#n3_3rdn!#a0C1!$4f:?!s<26BvBase=bytes_le_to_ZK!#Am96Forall02I!vJZ!#lL$8sidecond!#m=[!so+c_deno!#PcZ!#n++3mkE!#Ba<app!t0d6NoVa!#d|[!sn,2F!#pjd3F0'K!x1j1K!$;h?5Instr;branch_!sX&!tIY!$2F,4e!#3'$!soj1!v'k5!v'T4C!u:d2ed!}gC1!|va9scs!|wj=!t`%_of_rev!#V_73and!u$\!t8,7pins_okI!y;j!#VjF5!sJF3!#;DD!sIF7!sIE!yqgvv!wNd8vb_go!#5Qf8f!spk7rg!sp$!#:f`6!#dM$00K!smh!}[b7flat_ok!sla6sok!sk]!wr-!w$&!wre;symex!#\F$!#R$h3dfC!wya9sym!$L1%1!yZbsentry00I!t_k!#B2a3run!wze!uK$!t_%!$GV=N00!#]q@5bv_eq!{~bregs!{~f_reg!#4$echang!$,B[!so-sr_pi!$0Z[!uM&5sr_id!v9binv!v~d4s_pc!sia9mem!#@4_!v2+_log!#v]78!#v]$_r!#p$9x!$,~X!#_S5HREGS_via!tV89False_ind!#q{=9is_nonne!$NF<>pow_po!sND:pow!sJ&!#u/75!t^$!$=Le:!$=L$_!$#iY!#w86apart_ij!tjZ:FillWinMem5!sq$!#m-l:zr_!#>:$s!w@<7div_po!sG=3div!#K<S2!#L_j3!#NAj!$Wh<9mod_smal!#zn<:comparison00K!sLG!#]=F7!#^#?!#HrE5!xD=add_0_r!#`-J5!sOK7!#[>J>!y1$!sE+8store!#D#f>!#C5%!sv&!#352!$$O%e!$#eEe!$$sA7!$%^%!sMB9and_morph!#7y8!$&H$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!$'FDapp!sK69SatDivModCZ_div!#7;%!#7fB6to_nat!#Kna!#F%%!#Z^k:!#d6V7CatExec6wbytes!#cnRZ_to_le_!sc%!#9Yh=DI_st!#rI'!s{V!$7\?;se!t'`!#;[6!u$&b!t{t?!t{-_buf!t/g!$GJ-set!u&t>!$i$+!u%r5wrap8!w{j7DI_eqst!#Ep;tra!#J-b6sr_get".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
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

Lemma DI_st_wrap' : forall m1 m X v v' a, DI m1 m X -> a = S + 48 -> v' mod 2 ^ 32 = v mod 2 ^ 32 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v').
Proof using HF.
  intros m1 m X v v' a HDI Ha Ev.
  rewrite (Z_to_le_bytes_mod_eq 4 v v') by (change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32); symmetry; exact Ev).
  exact (DI_st_wrap _ _ _ _ _ _ _ _ _ HF m1 m X v' a HDI Ha).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition trl_st (X : deflate_state) : deflate_state :=
  let a := cs_adler (ds_strm X) in
  let p0 := ds_pending X in
  let b0 := ds_pending_buf X in
  let b1 := arr_set b0 p0 (wrap8 (a / 2 ^ 24)) in
  let b2 := arr_set b1 (p0 + 1) (wrap8 (a / 2 ^ 16)) in
  let b3 := arr_set b2 (p0 + 2) (wrap8 (a / 2 ^ 8)) in
  let b4 := arr_set b3 (p0 + 3) (wrap8 a) in
  set_pending_buf (set_pending (set_pending_buf (set_pending (set_pending_buf (set_pending (set_pending_buf (set_pending X
    (p0 + 1)) b1) (p0 + 2)) b2) (p0 + 3)) b3) (p0 + 4)) b4.

Definition t1_pc (X : deflate_state) : word :=
  if negb (flush =? 4) then ((waddr! (AddrP.f_deflate + 0xe54)) : word) else if ds_wrap X <=? 0 then ((waddr! (AddrP.f_deflate + 0xf50)) : word) else ((waddr! AddrP.f_flush_pending) : word).
Definition t1_st (X : deflate_state) : deflate_state :=
  if negb (flush =? 4) then X else if ds_wrap X <=? 0 then X else trl_st X.

Lemma t1_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_6p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  (ds_wrap X = 1 \/ ds_wrap X = -1) -> 0 <= ds_pending X -> ds_pending X + 4 <= PBL ->
  0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4c)) : word) m s6p_rom) (mkst R (t1_pc X) M s6p_rom)
    /\ DI m1 M (t1_st X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_6p.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (flush = 4 -> 0 < ds_wrap X -> getr R 1 = ((waddr! (AddrP.f_deflate + 0xfcc)) : word))
    /\ (forall r : reg, reg_in r [1; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  ltac2:(KReplay.run1z (kr_t_Defl6_6p ()) [] "#5~0p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005OS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006YS1Eg007iS1Ff2f1f0O<g0094S1G!s],5flush!s[$f4O5g00:@S1H!tn%:ZS1If5g00;\S1JQ!ux$<?S1K!uf$!v3$LO1S1Mg00<]S1Ng00=9S1OQ15Q1MO2dO3O2g00=\S1Pg00>aS1Qp,1p!uc%RO3Q!t;$Q1If6Q!t1$Q1KQ11!t+&SO1S1TQ1NQ!sz&T!sz&Q1P!u3'O1O3g00?hS1UQ1Hg00@BS1Vg00@`S1Wf4O1!sz$3O1!t=&VQ!s=%g00B9S1X!sB&!tx$BWS1Yg00C3S1Zg00CQS1[f5O1O2Q!s?$DmS1\Q1[f6!s~&!x^$]!sc$EJS1^g00EgS1_!wU$O1Q1]O2S1`!sG$GGS1aQ1YQ!t&$GbS1bg00I<S1cf7!v2%d!sO$JUS1eQ1dg00K1S1fQ!w:&!yz&g!s6$!yq$hO2S1iO2O2f7Q!y4HQ1EQ1Ff:f9f8O<Q1ag00KNS1jg00LPS1k!t;'!s%%1!s+1!s%2!sM/!tk&lO1S1mO1S1nO1!s$,S1o!s5/!s9%p!t:7!s/%oO1S1q!sW3r!tk:!sO4sg00MX!uy=O6S1t!vF1Q1`f:f9O;!v2%NbS1u!vnM;f:g00OlS1vf9!ys$QGS1w!s2&R`S1xf9O1Q1cf9O1O?Q1a!zL%g00T9S1y!sD%y!yN&O3!sG/UTS1z!sG%z!sG-!{3%_!s?%!z0'O3O2O2!y]$W2S1{Q1>!s%${Q1B!s%$ag00WLS1|Q1kg00XPS1}p,2fxf?!}:$<!w&41!wg7!x~2!xl&~O1S20O1S2!wO%22O1S23!w]&24!wn225Q1NO3S26f=g00YRS27O5Q!t_'1g00Z^S28f<O1f0Q27O5!v8&!{QN>f0g00\3S29f<O1!{[$Q!#5]:1O5S2:!wC'=Q1If1!#4I&M!t{&;O2Q1RO3S2<!wl+!sl'Q1]O3S2=Q1eQ1ZQ1Wf=!#3D$!st'3!#5?,3O1!sy&>O2!wCC!s8'22!vc1!vk,?!ss&@O3S2!#9<%!s+%Q16Q15O1S2B!#5{$]HS2Cg00]hS2D!v>$_0S2EQ2BQ2>Q!s/%!tv&T!s|&F!s=1KQ1m!u5+G!sB41Q!~h$2H!sJ&!sG42Q!yC%I!sG:20!s?&g00_PS2JQ2BO1S2KO3!s$,S2L!{P$`0S2MO3S2N!w/-f1O2S2OQ1IfAf1O2O3!v'%i201rpB1120!|9%O2O2i211MpB0121O2i221R!s3$2O2f0Q1jQ1kQ1pQ1rQ1sQ!#3@6<f;O;!x|$!#3;M>f=Q1vf<O1Q1w!s,%x!s,%c!zh$!#3++Q1y!s?%!#3#5Q1z!sB%!~z7<!~z7!tvS?f>Q1vf=!tv%!s,$x!s,%c!{E$!tv1=!tv>=!tv;=!tv5Q!#4k6Q1|!wR$!#3$%CQ26fAQ!#3<0Q28f@!#37]Bf0Q29f@!#32&!~n%!~K%!~8/A!~8$!|x22BQ!zD+!z;%E!z;/!z63!z1'!z+/!w`NAf@Q1vf?!w`%!s,$x!s,%cf?!w`4@!w`>@!w`;@!w`7!s{-A!s{>A!s{;A!s{3!x[GGQ26fE!x[6D!x[^F!x[%D!x[CE!x[II!x[S!ve'C!ve>D!ve;D!ve5!s]-E!s];E!s]1!wBGKQ26fI!wB6H!wB^J!wB%H!wBCI!wBIM!#8@$P!wEUzfG!vJ;H!vJ1g00`P!#8\CJfIf=!#H+&aVS2Q!sY/fJ!sR'fIO8!sK%bbS2RQ1k!sB%fIO4!s>%cmS2SfIO1!s5%eES2T!sM'p!sM,fOS2U!tY+fJ!wR$g00gWS2V!sz%g00h\S2W!wm%2VfJg00ieS2Xp,1pO1Q1`O3!#Oa$k3S2Y!uy$A!sw&0O1g00kLS2ZQ1@O1S2[O3O1S2\Q!sP'fLf1O1Q!s?%!#<X&31x!wL$3!wL,!#3G&!v22K!v2+J!v2$Q!v,%!s=$fJ!u^$Q2SfJ!v$$Q!u{%K!sV&!sC%!uv-K!u[+!sf$Q!ul-KQ!ug3Q!u;/M!u;4!u65!|>GPQ26fN!|>6M!|>^O!|>%M!|>CN!|>IR!#4ZQ!wx2M!wx+L!wx/N!wx$M!wx+M!wx/N!sV$M!wx5N!wg+N!wx3N!wxAP!wxH!tl'O!tl$N!tl+N!tl/O!tl$N!tl5O!t[+O!tl3O!tlAQ!tlD!ydGTQ26fR!yd6Q!yd^S!yd%Q!ydCR!ydIV!ydS!wV$Q!wV$P!wV+Q!wV/R!wV$Q!wV5R!wE+R!wV3R!wVAT!wVF!tW$R!tW/!{M%R!tW5S!tF+S!tW3S!tWAU!tWB!y,GXQ26fV!y,6U!y,^W!y,%U!y,CV!y,IZ!y,SSfT!wA/V!wA$U!wA5V!w0+V!wA3V!wAAX!wAD!tK'W!tK$V!tK5!t:,W!tK3W!tKAY!tK@!xdG\Q26fZ!xd6Y!xd^[!xd%Y!xdCZ!xdI^!xdS!w5$Y!w5$X!w55Z!v|+Z!w53Z!w5A\!w5B!t61[!s}+[!t63[!t6A]!t6>!xCG`Q26f^!xC6]!xC^_!xC%]!xCC^!xCIb!xCS!vx-]!vg+^!vx3^!vxA`!vx@!sh$_!sy3_!syAa!sy<!wqGdQ26fb!wq6a!wq^c!wq%a!wqCb!wqIf!wqSVfa!vc3b!vcAd!vc>!sf$c!sfAe!sf:!wIGhQ26ff!wI6e!wI^g!wI%e!wICf!wIIj!wIUe!vPAh!vP:fV!#[zOhfgQ1vffO1Q1w!s,%x!s,%c!uR$?!#PI$knS2]Q1kfhg00m2S2^!ti'!#i0$g00n;S2_g00nZS2`!s8$o9S2aQ1VQ1vfgO1O2g010LS2b!s:/O7!vq$!t''11_S2c!t''gQ2_!s%$`!#iK$dQ!sw&w!sc%Q!sr&w!sr92fS2e!sr-!se+x!se1x!se-g013mS2f!sj$Q!#zA&!v[&1SQ1c!sS$6!sQ%59S2g!sQ$!sH$!sD'!#T7$16CS2h!sA23!sA%7VS2i!wmMifh!sg'<g018dS2j!sK$!vf&!uy&!uA&!sQ'5!yz,!#4|HmQ26fk!|Y6j!|Y^l!|Y%j!|YCk!|YIo!|YS!x}$jQ!zq3!yn'!y&'vfi!y&/!s5&!yi/kQ!zX0!zK-j!zK1j!s`6!zF:!s`0x!s`0!zA$k!zA9j!zA&Q!z<%k!yy+j!z<&Q2h!s<2!#7p$!z2Nlfk!sb'<Q!z,-j!z,%!s,$!u$$!sL'!z,2!us'l!vU<k!vU1k!vU3l!vU<!s`0x!s`0!vU$l!vU9k!vU1l!v?+k!vU-!s<1!vUTmfl!sb'!vU0k!vU%!s,$!u$$!sL'5!}ZQqQ26fo!}Z6n!}Z^p!}Z%n!}ZCo!}ZIs!}ZXn!y?<m!y?1m!y?3o!y?<n!y?1n!y?3o!y?9n!y?1o!y%+n!y?-!s<1!y?Tpfo!sb'!y?0n!y?%!s,$!u$$!sL'5!|l7p!uq<o!uq1o!uq3p!uq9o!uq1p!u[+o!uq-!s<1!uqTqf!sb+!uq0o!uq%!s,$!u$$!sL'5!|0OuQ26fs!|06r!|0^t!|0%r!|0Cs!|0Iw!|0Xr!x[<q!x[1q!x[3s!x[9r!x[1s!xE+r!x[-!s<1!x[Ttfs!sb'!x[0r!x[%!s,$x!s,%!sL%5!{L0!u5$t!u59s!u51t!tw+s!u5-!s<1!u5Tuft!sb'!u50s!u5%!s,$x!s,%!sL%5!zhMyQ26fw!zh6v!zh^x!zh%v!zhCw!zhI{!zhS!ww$v!ww9u!ww1w!wa+v!ww-!s<1!wwTxfw!sb'!ww0v!ww%!s,$x!s,%!sL%5!z+-!te$x!tO+w!te-!s<1!teTyfx!sb'!te0w!te%!s,$x!s,%!sL%5!y\K}Q26f{!y\6z!y\^|!y\%z!y\C{!y\Hp+01@!y_S!wR$z!w<+y!wR-{!s<+z!wRW|f{!sb'!wR0z!wR%!s,$x!s,%!sL%5!y7+hf|!tJ+{!tJW}f|!sb'!tJ0{!tJ%!s,$x!s,%!sL%5!xtHp+01BQ26!w0$!xz6~!xz]p+01A!x}%~!x}B!tL$!y$LD!y$Shf~!wC+}!wCV!u@$!v@%1c!uC&!wI-~!wI%!s,$x!s,%!sL%5!xk&!t8QB!t=$Q1c!v4'!t;/!s:&Q1w!s0+x!s0+!sX+5!xhJF!xh&D!xh5p+01C!xkaE!xk$!so&!xnDD!xnLH!xnS!wFQD!u$$!vl&B!u0&g019oS2k!tx&Q1a!sz&!s6+Q2Ug01;?S2l!t1@!t#&CO1O!w'$E!si%!zR%V!s3$g01<JS2m!s\'O2S2nQ1EO!#`]2!x2$!#n\@!yQ1D!yQ+D!yQ+D!yQ+D!yQNJ!yQ&H!yQ9G!yQaI!yQ+G!yQFH!yQLL!yQO!sL%f0Q!xe%F!xe2G!xe'Q!x`IF!x`'H!sd%!x`-GQ!xN=I!#t+B!t`,H!t`RG!t`'!|e%!t`/H!t`>J!#p\>!z-1H!z-+H!z-+H!z-+H!z-NN!z-&L!z-9K!z-aM!z-+K!z-FL!z-LP!z-W!x?,J!x?RJ!x?'L!uA%!x?-K!x?>M!#uuB!tNKK!tN'!u4$L!tN/L!tN>N!#re<!ye1L!ye+L!ye+L!ye+L!yeNR!ye&P!ye9O!yeaQ!ye+O!yeFP!yeLT!#4mX!x,KM!x,'O!w\$!x,/O!x,>Q!#wlA!w-&!sf<R!#wl:!xk1P!xk+P!xk+P!xk+P!xkNV!xk&T!xk9S!xkaU!xk+S!xkFT!xkLX!xkY!wE$R!wE>U!wEIS!wE+S!wE+S!wE+SO1O5f0!sZ2T!sZ+T!sZ+T!sZ+T!wy%!$P<&!#p_&!tb$!v4$1^Q1g!$QH,2S2o!wY&!sX/w!sX-!$Qt6!#^+&!sM-z!sM2g01<gS2pg01>6S2q!tp&UO!v9$!s5$!sW&1S2r!t'/1\g01?PS2sg01@0S2tQ1Vg01@PS2u!sm/O2O1S2vg01AlS2w!sA/S2xO2Q1\Q2sQ!sf$Q!sa%!tA'O2S2yO1S2zQ!s_%!s?/{!t\&YQ1ZQ!so%YQ2zQ2v!y4,!#OqK[!|$&Y!|$9X!|$aZ!|$+X!|$FY!|$L]!#J/Q!z-5W!t:%!yt<X!ytIX!yt9Q2pQ!yj+X!yj%!y[2!xi3!sO'!yL%|Q!yG+!s<$S2}O2Q!xi2}!xi,|!xi1!uH7Y!uHIY!uHFY!uHKY!uH,~!uH,!s<$S30!uH4!s9$!uH&~!{1T_!{1&]!{19\!{1a^!{1+\!{1F]!{1La!{1_!xG$[!xGI\!xGF\!xGK\!xG+31!xG,!s<$S32!xG52!xG+31!zg>x!vZ,!twA]!twK]!tw,3!tw,!s<$S34!tw54!tw,3!z>Rc!z>&a!z>9`!z>ab!z>+`!z>Fa!z>Le!z>_!}-%!wvF`!wvK`!wv,5!wv,!$7=$36!wv56!wv,5!ym2!tN/a!tNKa!tN,7!tN,!s<$S38!tN58!tN,7!yDPg!yD&e!yD9d!yDaf!yD+d!yDFe!yDLi!yDU!wM/c!wMKd!wM,9!wM,!s<$S3:!wM5:!wM,9O!#3b1!t/8e!t/,;!t/,!s<$S3<!t/5<!t/,;!xTNk!xT&i!xT9h!xTaj!xT+h!xTFi!xTLm!~rX!w-8g!w-'!w',!s9&!#@\2!sE'h!sE&!#>F%!sx4!sF&!s&$2!sf6i!sfBi!sf,!x3Jo!x3&m!x39l!x3an!x3+l!x3Fm!x3K21!x3S!ve1k!veBl!ve,g01CJS3=!#8g,v!tz,1V!$,k$!vh&!$AT9f0!$AG'!v3$!t&$7i241z!tr$4frQ2ofEO6!st,n!$BJ=o!su0!$7o&!tr0w!t7+!tr/20!$8l1!th,!sW$!$55%!tc&o!#BV+fB!tj/o!$9Z2!sN+!st0n!tg7x!t6+!tg01!$1K1!tg,x!u-$!tg0l!#=#+f?!tg-20!$292!sN+!st/!u]'g01Cf!{5C!%:%'ra!{B/,2HH!{6%!}[&E!sD$!yj$!sN&fQ!%DF%1Q21O1S3>O1S3?O2S3@O2S3AO2S3B!si-Zp,1SO2S3C!s5$\p,1S!%9t0!%D,4SO1S3D!zm$!s$0S3EO2Q!t7%FO2S3G!t7'!|~$!yr'!{j%1\!z',2o!s^&O2S3H!tl/!xc+!s[,c!s[7I!s[1e!s[3!wh+!#X^$!#B9'2!sj-J!sj1!$Tr%O2S3K!sm'!$U-,!u_'LO2S3M!sa0!%LM'2S3N!sa&!s:'!vz02I!vY,OO2S3P!s{&QO2S3R!s{/g01E:S3S!y=$!uP-!s8+Q2{O2S3T!uE+U!sb/FAS3V!sb+S3W!wZ$\Q!s;+!|9&2r!v10XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_!#9&$3BQ3_!#8MH27!#8M$25!#8M724!#8M_26!#8M&24!#8MD2!%O<$!#8MF9!#8MQ!v0&aQ3GQ3^!v9J;!v9&9!v998!v9a:!v9+8!v9F9!v9L=!v9S!v0%aQ3HQ3]!v9J?!v9&=!v99<!v9a>!v9+<!v9F=!v9LA!v9S!v0%aQ3IQ3\!v9JC!v9&A!v99@!v9aB!v9+@!v9FA!v9L!%AHR!v0&aQ3JQ3[!v9JG!v9&E!v99D!v9aF!v9+D!v9FE!v9L!%>~R!v0&aQ3MQ3Z!v9JK!v9&I!v99H!v9aJ!v9+H!v9FI!v9LM!v9S!v0%aQ3RQ3Y!v9JO!v9&M!v99L!v9aN!v9+L!v9FM!v9LQ!v9S!v0%aQ3UQ3X!v9JS!v9&Q!v99P!v9aR!v9+P!v9FQ!v9LU!v9SUQ3Xg01GG!#Hzd!#H4$!%hw%2S3`Q1Y!%[o+K!%i]$3aO2S3bO2p+02B!$rhNp+02T!w`%1v!vb$!#y%&!s0%x!s0+c!s0&!%Ov$!#L/'T!$k$D!t,$!w3%b!s82!$`\,!ss&!$aA8!si4w!si>!$Xz8!si4x!si3f!si+!$Q{6!sT'!$Q~+!sR$!sI$!sE-!$Kq%!sB8!{:$!$@\P2U!t`&!sk+!$D|12!#~V'2!#~V'2!#~V'!sX$!$rnRp+02Y!}_&W!}_9V!}_aX!}_+V!}_FW!}_L[!}_R!yL+V!{+IU!{+4U!zA6W!{+?V!{+4V!si9!{+=V!{+4V!{+6W!{+<V!{+4W!zh/V!{+1!sB4!{+WX!t`&!sk+!{+3V!{++V!{++V!{++VO!$sm:!t'$!w6?W!w64W!w66X!w6?W!w64W!w66X!w6<W!w64X!vr/W!w61!sB4!w6WY!t`&!sk+!w63W!w6+W!w6+W!w6+WO!$tNRp+02]!#3:%[!#3:8Z!#3:`\!#3:'Z!#3:E[!#3:K_!#3:ZZ!z5?Y!z54Y!z56[!z5?Z!z54Z!z56[!z5<Z!z54[!yq/Z!z51!sB4!z5W\!t`&!sk+!z53Z!z5+Z!z5+Z!z5+ZO!$uD8!t%$!vI?[!vI4[!vI6\!vI<[!vI4\!v,/[!vI1!sB4!vIW]!t`&!sk+!vI3[!vI+[!vI+[!vI+[O!$utPp+02a!}V&_!}V9^!}Va`!}V+^!}VF_!}VLc!}V[^!yH?]!yH4]!yH6_!yH<^!yH4_!y+/^!yH1!sB4!yHW`!t`&!sk+!yH3^!yH+^!yH+^!yH+^O!$va6!t#$!u\<_!u\4`!u@/_!u\1!sB4!u\Wa!t`&!sk+!u\3_!u\+_!u\+_!u\+_O!$w0Np+02e!{|&c!{|9b!{|ad!{|+b!{|Fc!{|Lg!{|S!x['b!x[<a!x[4c!x?/b!x[1!sB4!x[Wd!w?%!sk,!x[3b!x[+b!x[+b!x[+bO!$wl4!s}%!tj-c!u-1!sB4!u-We!sp$!sk-!u-3c!u-+c!u-+c!u-+cO!$x5Lp+02i!za&g!za9f!zaah!za+f!zaFg!zaLk!zaS!x,'f!wi/e!x,1g!sB/f!x,Z!sp%!sk-!x,3f!x,+f!x,+f!x,+fO!$xh/!sx%!te-g!teZi!sp$!sk-!te3g!te+g!te+g!te+!%I1%!yjJm!yj&k!yj9j!yjal!yj+j!yjFk!yjL!%I<S!wd$j!wd/i!wdZl!vL%!sk%j!wd6j!wd+j!wd+j!wd+!%Fh%!tGVm!tL$!sm&k!tG6k!tG+k!tG+k!tG+k!$_?L31!y'&o!y'9n!y'`30!y'+n!y'Fo!y'K33!y'S!wFQo!u$$!vl&m!u0+k!ts&!$qx-!s6&!$f0K!v#$8!v:$!sd%!zW%V!wJ&!$a%:31!$y&M!tb%w!s0+x!s0+c!w,'!y5K5!y5%33!y5832!y5a4!y5'32!y5E33!y5L7!y5O!sL%f!$y&%31!xN132!xNQ31!xN'3!sd%!xN,32!xN>4!$y&K33!t`R2!t`'4!sd%!t`-3!t`>5!$y&K!t`%w!s0+x!s0+c!s0&!z-L9!z-&7!z-96!z-a8!z-+6!z-F7!z-L;!z-W!x?,5!x?R5!x?'7!uA%!x?-6!x?>8!$y&i!v[$!tN$!tS%!tN/7!tN>9!$y&I37!ye+7!ye+7!ye+7!yeN=!ye&;!ye9:!yea<!ye+:!yeF;!yeL?!#4mX!x,K8!x,':!w\$!x,/:!x,><!$y&D3;!sf>=!$tcG3;!xk+;!xk+;!xk+;!xkNA!xk&?!xk9>!xka@!xk+>!xkF?!xkLC!xkY!wE$=!wE>@!wEI>!wE+>!wE+>!wE+>O1O5g01HXS3c!vMC!$$x=!%qd&!s%%dO1S3!s'$eO1S3fO1S3gQ1Ng01IhS3hg01JDS3ig01JoS3jQ3!%rM&3gO1S3kO1S3lO2!w8$K!&[I$3m!s1$8O1S3nO2S3og01KGS3pg01KlS3qQ1VQ3jQ2sQ1eg01LKS3rQ3gQ3mg01LmS3s!sH$mO2S3tQ3lQ3nQ!s:&!sw$uO<Q2Jg01MGS3vO1g01N3S3wQ!s3'SS3xQ1V!s3$O1S3y!s3+OS3zg01P3S3{!s;'P^S3|g01Q=S3}Q3}g01Q]S3~g01R=S40!$zB$RhS41!tf+42g01SKS43Q!s<&nO2S44O4g01T2S45O7g01TRQ!t6&Q3~O2S46g01U4f0f2Q3sQ2Cg01UfS47O2S48Q1H!s9%VFf0f2O2Q47O3dg01W2Q1VQ1Zf1O3O4S49i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q3of0i287__arith!s<$8O4i297liafas!sO%9O>Q2V!yo%g01WQS4:!tH$Vg01WnS4;g01XJS4<!s<%O2S4=Q3gg01XjQ1E!zK%2sp!zP1O6S4>g01Z8S4?!s`%!}W$ZO4S4@O4S4AO3g01ZXS4B!sF&4AO3!|]%1!$0h$!#_0%g01[5S4CQ1<f0O2S4D!z=%4DQ3PO2O2S4Ef4f1!&u\%2S4FO2i2:2Hx!}r$:!s+$!t#$4E!}^0C!}^1!sQ$!}^$!}#a3kQ1NQ3hQ3iQ3jQ3kQ!|@/~O1S4G!yU&HQ3pQ!|-1Q3rQ3kQ4G!{h&4GO2!{y'!{n%!{\$Q!{d&Q!{_&Q!{Z&Q3z!z@,|Q!{F$Q3~Q!{<$!zy&!sy$43Q44O4Q45O7Q46Q49!yq%!ye%!y\&4Hf0!yQ'!yF4Q!yA'Q4;Q4=!u+$>Q!xM%IO3Q!xH,I!xH1!$R7+!x:/T!x:%Jf6f1Q4F!#6x%!x+/J!x+0E!x+:g01[_!wz3HPO4!#8t$p,1SO2g01\k!sK=!$U>,g01^:!sP83Wg01_G!sl9!$Xh%g01`TS4K!ug&!ud&!s5'!$Zs,;O1S4LO2S4MO2!tD$a^!t$CbkS4N!t$1!s5'Q!sm+d4!{2Sp,2HFO:Q1U!$Xj&!%MB&!$\&12Q2HO1O1S4OO1S4P!$X>%4QO2S4RQ4QO2!sZ6!s%3;!s[%S!$\a34TO1S4UO!$X^$!&xe7!&pM4!s>%m!ss3!s$1Q4RO2O2p+03G!&s/:p+03LO!%6@'=!#>r%M!&o#%3n!&p$$4VO!'$<$1S!%#5-!sU31g!sU&W!sU$!vq+!xa%XO1S4Y!sd>!&p~$7O1S4ZO1S4[!st&\O!&tW$!s\<2!$`a$4]O1S4^!s\&_O!'&?2O!#jMK3P!#Cq%N!#Cq8M!#Cq`O!#Cq'M!#CqEN!#CqK!&XXR!vn/OQ!xSBPQ!xE$!x07PQ!wj9PQ!wL<!sg1Q!t&=Q!t&:Q!t&9!xNJT!xN&R!xN9Q!xNaS!xN+Q!xNFR!xNLV!xN^S!w%=T!w%:T!w%;!se1U!se:U!se7!wfJX!wf&V!wf9U!wfaW!wf+U!wfFV!wfLZ!wf^W!vd:X!vd7g01eD!uP&3HWFO!${='!'&m&!&lY'2S4`!uE$!'72+!#<}'9O1S4aO2S4b!#<6%fU!tB$!v`++03!uz$:O5g01gcS4c!#v`$3X!$pz1nO1S4dO1S4eO2S4fQ3e!v^&W!#OJ%hfp+03Y!t&/Xp+03;O5Q!s}+!$qy5LO1S4g!#;s$hO2S4iQ3lQ1[!sg$!t&&j7!wF$!t&/Yp+03<!t&/Z!t&'!uj%jQ3l!$p4+5g01kL!sP&!$:p;3ZO1p+02TO7!s~,[!$p-54!%,p$4kO2S4l!u#$b!si,!t>&l!'0>/2g01m8S4mQ2=g01m[!sC0S4nO2Q4nQ2CQ!sI$!|XJd!|X&!&OP$S4o!|[/CQ1=g01n8S4pf!yN$!'134!#?U&!'4d34q!#<X%r!so,VS4s!xe&aO1Q1ZO2S4t!s}4!#@c1!s2$!'5u&!t43u!t4&v!'2x?!s+/2Q3>!sr7!sv%w!sv&xn010!s#$20000S4y!s70!#3g_cf0!v2$CQ!vv%!v-$!s8't!s4$g01o3S4z!vI&!t[3{!s71!#4SCb!~I%|!#4VG!&S];S4}!#4Y71!zQ$20I!t<&_!xJ&g020kS4~Q1Y!s@2!tk0!$<X$!y0+!sJ'O3!s:,`!s^'2CQ!sv/a!sv7!%?r$!{fIh!{f&!&Sm4CQ1=f3Q4vQ!xz3!xi_g!xi'f3p+03eQ!xQ%e!xQ3!x@Df!#9mK!&TQP1!v{,b!v{+NQ3hQ1VQ2EQ3vg021OS50g022;S51Q1Vg022d!s-%3MQ1VQ!'JO&2g023nS5!%,o$!&RN%2S53O3S54Q!s>&`O2S55O3g024WS56O2S57!t;%Q50Q!t1$!sR'dO2S58Q54O3Q56O2!sM'7!#Uk&O3S59O3O3!#Ut&g025CS5:Q1Vf!tK$;!#U~&g025aS5<!#V'7!#VB>g026ES5=!ua$3O2S5>g026hS5?!#V]%1ZO2S5@!#VZ%S5AQ2ZQ3}O1Q!t=9g027OS5B!tYTQ!tI$83S5C!tI'!'O/%2S5D!tN+E!skCQ!sf,!x&'S5F!sf+GO7S5H!u;,GO8O8!#Y%:i2;4__x1!yk$;!sz$Yf0!yb&U!z^$Vf!'Q$3f1Q!'Pv,S5I!s=&2!s=,!{S/!{0$;f0!zk&eO1f2!#31$3S5J!#ZO$i2<;!#`x%_de!#a\$<!s}%!s]&cO!tD-!%5l%!s@%dO!#[n$!#=]&fQ4fQ3ef0O5!uN$4S5Kf<!sc'f0O6!sR,e!sR%!t$+5g028ZS5L!sr1!sF'g029eS5M!s6'!#Bb&^Q3nQ2sQ3eO1O2O2S5NO2S5Of0!#^V%5OO2O8Q1{Q3w!'-0$5PQ5PQ!#HQ%?Q5PO1S5Qg02:ES5R!tM&gQ1PQ4fO1Q3eO4g02;FS5SQ5Pf0O2S5T!wX'g02;hS5Uf0!#@G%1!s%o!#<t<!s$AS5VO3O2i2=2bs!wQ$=O2g02<eS5Wg02=FS5Xg02>OS5Y!uh'g02?VS5Zp+03ig02@[S5[Q!#5%$1!&vY%E!x^$X!s9'!#B<%!s=%!#CF'2J!|R$!'H&'5\g02A8S5]O3S5^g02B@S5_g02CDS5`O4S5aO3S5bg02DIS5cQ47g02ERS5dg02FDS5e!#n]0!s%d3lO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5!sI$mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61g02GMS62Q1]O1S63O4S64Q2EQ!wf$HVS65Q5eQ!s^$66Q4eQ3eQ62Q5VO1S67O4S68!sU%Q!vV'I_S69Q62Q1ZO1!s-$!|q&1S6:O4S6;Q2JQ5XO1O3S6<O3S6=f7!{5+JQS6>Q5aQ61O2Q!s1&3O2O3eQ!yC,!s<$4O4eQ5W!tK$bQ68Q6<f0Q1{Q!|q/5QQ!|d+hQ1PQ1\!s|$!y~$jQ5^Q5_Q!xt$6?Q66O2Q4eO2!}/&Q!|x,Q!|s&6>Q6?Q67O2O3!#='%=O2!tj48!tj1!uj+!#=@%!#j=_5FQ5?Q!#:Y'!#j5;1Y!#4]+ZO2!#jB&!#j@$Q1Y!v|':!w/,!w|%O2!uH6;O4eg02KVS6@!uM%O2O6O6O6g02L7S6A!sU/!y&%64Q6=O!yl$BeQ6Bg02M?S6C!sf$!t,'hQ6?!'S>$5X!vH$!s/%8!sj,!yF-D!~1$6Ef0O4Q!tA+h!wZ$EO4S6FeQ6Fg02NNS6G!#T7/kQ4VO2S6H!#^b=kQ4WO2S6IQ4YO3S6J!sG6\O2S6K!'Y0$6L!sG6_O2S6M!#UH1S6N!sQ52;O2S6O!sr&P!sG6FO2S6Q!sr4RQ3hO2S6SO2S6TO2S6UO2S6VO2fKQ6GQ6JQ6VfG!s1$LQ6UfC!s1$NQ6TfB!s1$PQ6Sp+03e!s4$RQ3hp+03dQ1NO4!s$,!t`,!vU$!|H,k!|H0W!|H$!vo16I!sW&6WQ5eQ!#3|$X!sL4K!sL02_Q!#4H$YO1S6ZO2O1S6[!sW0M!sW,61!sG%\!sG0OQ!sX2QQ!sH$3h!#G{+O2S6]eQ6]eg02NiS6^Q6W!w9&EQ4<!#4:$P2S6!x;$`Q!#xn$6_Q3nQ66O4Q2EQ!s=/1gQ6X!s=54[Q6Z!s=6^Q61!sk6M!sT81T!sT&JQ6`!#:w+!{p%aO3S6beQ6bQ6GQ1aQ3CQ1ep!%Ls6!s%~!s%H4T!#>wC6c!sIC!s$?S6dO1S6eO1S6fO2S6gO2S6h!xy$!%LI&4XO2S6iQ1eQ4XQ!sM%jO2S6k!sM&3`!v^$!#?B%3mO2S6lO2S6m!sG'NQ1e!#?U+!si%nO2S6o!}L&pO2S6qO2S6rQ6GQ3CQ6g!#8G$p-0Q1V!#8M3!#L_+!#KC<Q;S6s!#KCU@Q5?Q5>!#JF&6tg02Q_S6u!s[7f3O6S6vO7S6w!#Ji'6t!#Jg<!#J_$i2>4__p!#Jm$>S6x!u^&!w<'f0O2S6yf1O2S6z!s:&!s3${!#JI-!s+$>S6|f0Q3Fp,1Sp+01dO3!#:W,<!vgaQ!vb:6v!#P]BRCS6}!vp$>!$0&&EO2S6~O3S70Q5?g02RfS7!#KZ$!#Nf$gO2S72Q10!#Gq$3S73!wN'74O7S75!w'+!#OcB!$1H'!z-$76!sn+7!wcC!w[&78!w[+!#VA%\f0Q!%X?+79O2S7:Q1ef!{;&7;!wc67<f0Q3C!wc:O4Q6GQ6kQ6q!s/$iQ6j!wwy!$+oFQO2!{c0Q6vO7!w8J@!x@%SI!xa04LO2O3S7=!sx&!wBK>!{w04Qf0O2f1O!#~r$ZQ2mf1!#|S$7?!$<r&!w<1@f0Q3A!#~1&1h!{z~!{zKQ5>Q5?Q!{9+!vyK7=Q43Q!{$+!vaKA!z}1f0!%[&%Q1eQ7?!zp$!vW7B!%i>$4Q!vZ$O2S7C!vd;!z{&mQ6pQ6GQ3`Q6l!#H~%6xQ!#4D$b!$&\'+01J!wL~!wLR!#4@%aO2S7D!wWR!#3d%2!wWRE!wW5a!wW&f1Q3m!wV9Ff0Q3`!vd>!wL&o!w=$GQ3NQ6n!wL3Q!#r=++01P!wM~!wML!#8j2OO2S7GO3S7H!|42S7I!w^+!#7dLJ!#7d7!t4$K!%ct&7LQ!#7Z8Mf0Q3N!vS?O4!#Ip,!#Ag-g02SlS7N!#In%l!#In-7OQ5}O2S7P!}=&P!}=$!#zk%!#BP&7NQ7OQ5~O2S7Q!sO&Q!sO=60O2S7R!sO&R!y_$!sO9YO2S7S!sO&S!sx'!#I]+S7TeQ7Teg02U1S7UQ7O!#IT%3qQ1VO2S7VQ4?!$@$%5}Q6fO4S7WQ2EQ!s@0~!s@&X!s@360Q3mO4S7Y!s@4Y!sZ&ZQ2JQ7VO1S7[!#I+'7\O2S7]eQ7]!zl%eQ3heS7^g02V;S7_!w4&m!w40`Q7[O2S7aeQ7aQ6Gg02WES7b!#Rc%l!s[&n!s[0cQ4?g02XNS7dQ2Cg02YUS7eQ!#Zl$1KQ4OO1S7fO3S7gQ2MO4S7hO4S7i!}7&!#G]%f!#:K%!#|o$7fO2S7jQ4MO2S7k!}%cw!#='M!|x34eO2S7lO3S7m!#4pO!t}&!#Ef&Q1\f1!st&n!#4j6!#Ek/f!#3zo!#D6J!uq2!wL%oO3S7pQ5?Q!#ER$72Q1<O3S7q!#7wQr!u6&7:!#3g%1!t0$!xS$!#3\6s!#D8/f!#3W4!%sU'\Q6>Q7cQ66O2S7t!#_I$!%r_&7t!t5,O2eg02Z\S7uQ7cQ7gO2eQ2Cp-0Q4BQ!{$$Q7hO3g02[bS7v!{a+7cQ4:!sG-S7wO4Q!sl&wO2!#wb,101eQ7ieQ1NO4g02\gS7x!so/!#3&$!sr$O2S7yQ7h!}{$yO1S7zO3S7{O4S7|eQ7|g02^1S7!#z3$Q1kg02_>S7~Q5iQ2EQ2CQ47!s/-JQ2CO1O3S80O3S81Q2EQ1?Q6_O1Q5SQ6_Q67O2Q2J!s<'O1S82O3S83Q6aQ7\Q7{p+03oQ5\Q5]!~E%Q2!$pc&mQ27g02`HS84Q62Q4uO1S85Q2EQ6_Q5e!%P\%!s4+!'Ke'86!s<&6X!sE,3dO1S87!s7-eO1S88!s7-fO1S89!s7-gO1S8:!s7-kO1S8;!t+'!t5+Z!s/4!tf'6!sd-5j!t}/5k!s40l!s40m!s40n!s40o!s40p!s40q!s40r!s4+6!s=/t!sK0u!s40v!s40w!s40x!s40y!s40z!s40{!s40|O1Q2J!xo%3!s$AS8<!s/'=!sL=Q2Jg02aRS8>O1Q2_Q6YO1S8?Q!#:U$!#;:'!#;%'!#:p'7ZQ!#:y12`!#\H%6!&:z$8@!#]I$!sJ0!%W_%!sB8d!s=83!s=:e!s=9f!s=9g!s=9k!s=9l!s=85!t&95!t&95h!s=9i!s=9j!s=9!to95!to:m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!#C1+!s$[S8A!s1,B!t6$dQ7gQ2JQ7dO1!}H$!#9\%7dO2S8CO1S8D!sF'Q!#9z$!s%%6_!#F+$8EQ3qO2S8FQ6_O2S8GQ4?Q!s4$!s/$EQ3qQ4?!sV%!#Cg$O4Q3eO4S8HQ67O4Q2JQ8GO1S8IO3O9S8JQ6EQ3sQ4<g02bYS8KQ3w!#p{$2S8L!s}$!s9+Q!sU$O4S8MO2Q1HQ8Lg02ccS8NQ1kQ!#;;$47Q81Q83g02deS8OQ25!#:X%!&>+$5\O2S8PQ7{O5Q!#r7&8Q8MO3dQ48g02f2S8QQ16!$$b$6f!%%v$Q1HQ16f2O1f1f0!#w<'4Cf3!$gy$C!+Fh$O3S8R!$6'%!sI+!#Yb$!s/$0O2!sc&6f3O1!sA$!$-4%S8SQ8R!sB&4O1!t$$!sB&g02fP!$eR%3f0n20!#?7&12!s-%0i2?2b!#x`$?i2@2b!#d=$@i2A1n!s1$AS8TQ!uR48SpB112?!s+$@!s+$AS8Uf0Q1<Q26Q1PQ25O1S8V!$,&%25!wE%!uR$!sK%!uT$Q1<Q8VO2O3dO4i2B1HpB212BS8Wf4f3!u4&L!$;~,ag02g4S8X!#JY$40!#JY-8Yg02h:S8ZQ8JO1S8[!w>%aQ2BQ1HQ2CQ!+MJ$2i?S8\g02jHQ6ag02kQO2S8]Q8[O2O2Q2MO3S8^!#u1'!wU%S8_!#u=$4!s5&`!$:`0!tl%lUS8a!#B{%nQ8YQ8JO4!$={340!#A7%n!$Fc$8b!$=~'0!#s5%!uD$mZS8c!uD&dO2O1g02n]S8eQ8Y!se$g02oeS8f!sJ&gO!%3m$!+JO&!x4$!$\30aQ!v\+1!v\0hQ!vO0!uv+!um+!+NW$8i!um4Q!uh+oQ8h!uh:!%;m%3!%;m$S8j!uh5hQ!u[%Q8eQ8h!sv&!uI9!$B&H43!tC%41!tC&k!$B,,4v!$Al%S8l!$AoV42f0!x9$!$AOB41!$AOJ45!w%%mO!$TAM!xB13!xB0n!xB=8mO3S8o!x9;41Q8n!x9/!vZ-!ww+n!ww/n!s\&!ww3!tm04!tm0pQ8[f1!tm5!v-+6!v-%qO3S8r!ty<2Q8p!z4:4!xo&2!xX&s!xo-!u;&p!u;/p!sv&!u;1!z+J!&A\%4!&A\$S8tQ!ypZ6!yp%4!ypD!&ABK49!vh%uO3S8v!ysL!w~+6!w~-Q8[f3!w{51If!wu&wQ8u!#3'<45!sz&7!xz0x!z'0t!wn+4!wn'x!wn/!w6$5!wn5!ta47!ta%y!u}&:!s5%z!tm>6!tm&8!tm0{!yw:8!xb&6!xb&|!u/+5!u/'{!u//{!sS%!u/0!yuJ!&E@%4!&E@$S8}!yu[:!yu%8!yuD!&D~K4=!vv%~!#4gM!wo2!z_%90!sw&<!s5%1!wo>9!wo&;!wo/92!y^0}!wU+8!wU&92!wU-92!so%!wU2!t3-:!t3&<!t303!x|:<!wi&:!wi%94!tM+9!tM'3!tM/3!sS%!tM-!xzJ!&H%%4!&H%$S95!xz[>!xz%<!xzD!&GgK4!&GgR!w2+<!w2&>!#3s/!w/,9!$X\+<!$7C-4?!wc06!w$/!vD&!w$0!vk3@!vk&>!vk&7!t5+=Q1P!#]'$98!sH,O3S99f0!u9$!su'!s[3!tj+@!tj0:Q85!tj+:!sy&JQ8>!#My$!to:!%<v%4!%<v1>Q!td%!s=%!w8'ef0O1Q99Q8TQ!#Hd&4vQ98!%-8&u!#H\14v!#H\'98!#H\%!#HW$!}T'J!sM$u!+}h&<!sj$dO3Q98O3g030iS9;Q1=Q98!sV$!u63!&L\%4!&L\$S9<!u9+@!z=%!s?%O3i2C1b!vv$C!#C$%O6!su5!'Yr%4!'Yr$S9=!su+?Q4v!s@,!tj$1GS9>!|aGE!s|&C!s|&?!|a[D!uJ%B!|aDC!|aLG!|aMf@Q9>!u]>D!u]&B!u]&@!v[+A!#G9+!unXC!x:&!un%!+wO:AO5S9AQ1!$D$+fAQ!+wA+9B!vG6B!$dm$!sV'CQ2>O2Q2@O3S9C!v\<1IfC!#9<$D!ve&F!veE!zL%6G!~5'!zi-!yr&A!v@]B!sf$p+04@O<S9E!vF?@O5S9F!vF0@!$Gf$9G!vI&H!vI6AO!uh$I!s\,B!vL/J!vL/S9K!vO3B!vO%L!vO&!&UG5S9MO2S9NO2S9OO2S9PO2f0Q6GQ9EQ9Pp+04?!s4$FQ9Og031aS9Q!uY8!yJ%@Q!+z]%GQ2KO3S9Rp+04>f8Q48O:!sp$HQ9NQ!#3g$!te%C!yG&=!u/%f0!v/$!#3>$S9Sp+04=Q9Gf8Q2;!%B~$Q2DQ2;Q9R!xZ%S9TO6!t&$KQ9MQ2=Q9Ig0331S9UQ9Jg033PS9V!&rO1!zF$!v>$WO1!$4x&sQ9!&:J$9VQ2yO1S9X!sA'zO2S9Yg0345S9ZQ1gQ3?O2S9[!wx'gO2S9\!sU&3?O!$mK&3@!#to,!wo$]!#tH&!sY$^Q3hg034]S9_!s}%!#[[$!#Zt$D2Ha!v&$DS9`Q!sS$!t1'!s~/!sF$aQ!tg%1hO2S9bQ!t\+1h!t\+1i!t\3c!s|&!tL%1h!tL,!tF'd!tF0!sh0!sF$e!tF&4aO2S9f!tF,4a!tF+4b!tF3g!tF04a!tF5h!tF0!sh0!sF$i!tF'LO2S9j!tF-L!tF,M!tF3k!tF1L!tF5l!tF1M!tF3m!#|Y[!$#GB43!$Fk,9n!$lCAQ!$le,6v!$jP>!uP$!$#`0!v=$f0O2S9oQ1Yf!$Y]%!$iz5!s+$>f0g035AS9p!#4K%MO1f;fZ!#?E%8i2E7__sat97!s7$Ei2F!s7&!#}'$Fi2G!s7&!tp%Gi2H8!s7$10!$Z|$Hi2I!s8'1!s8$Ii2J!s8'2!s8$Ji2K!s8'!#~2$Ki2L!s8'!t[%Li2M5cstr!s}%Mi2N4cstr!s4$NO2i2O2Hc!v,$Oi2P2_H!s2$P!#6?$f:f1g035^S9qf1Q9RQ2LQ48f0O5O2i2Q2Hr!sU$Q!s+$0S9r!$Vs-O4i2R3Hms!t;$R!#BZ$i2S4__rc!s4$S!s^$Ri2T4Hinv!s4$T!%M-$n211100001012!s/$!zT&Bi2U3Hf!tG%U!sSEV2H!,/b$V!sRC!s+$!%NU%n20!sL-123000i2W1e!u-$Wi2X4Hsok!s4$Xi2Y3Hfb!s3$Yi2Z3Hv!s3%Zi2[5Hpin!uy%[i2\4Hsc!x?%\i2]4Hsc!w`%]i2^4RD4!y8%^i2_3C!s3&_i2`2Ew!s2$`i2a3Hle!tz$af0O1Q4|!$y,,!}>T!|iF!$t;,E!|iEQ1VQ9oQ!$s[-K!$s[;Q!$sF&!s+$!$s75K!$s7:!$rq$K!$rq>K!$rq'36jS9s!%],b`O1Q3f!%S4/!s=,O!%S9'3O1!$CG$9t!%S68!s['!sS+sQ!$yC/9uQ3fQ3a!%\C&!sr$v!%SSb5DQ43Q!$E''!$h<;9t!%SK2!uh03fQ5!uc&3aQ4[O2S9w!%Un9!u;$9vQ5fQ4[!#Ne&!sX$x!uDc7D!$SP+!sy%y!uODw!%Ut3@g038:S9z!%Uj%!w`&g039B!%[u?9{!%V8$9|!%VL&fQ!s:+}O2Q!z+jg!z+9g!z+2mO2S9~!z+I9u!%cR$Q3t!yii!$K7'!w@=~!yiAg!yi,m!x<%:0!yi:!u0&!yi&!y^e42Q43Q!ySE:0!u93S:1O@Q9zQ!xr,g!xr+:2!xrd3f!xm3!s8$!}1+!xc$:3!}1B!xYk7!xYJ:3!xY4!vF+}Q:2O2g03:W!%A{+hO1O1S:4!%FL,nO1S:5O2S:6!$P?11e!s_,j!s_%7Q1iO2Q:7p+03bO!$CT5!{Jb@Q43!$Bp,0!tn$O3!v#C!#HB$:6O2S:8!$wY0O4!#Gv$g03;8S:9Q:4!sO$O2!$y`&!$vQ&j!$Nl+!%%yX!s5%!vQ'i!vQ%:!s>'[!s;&!s6&!'8c'!%&X'S:;!$/s-Q5]O3!#a'':<O3S:=Q!%#O&Q65Q!%#B-!#:o&1S:>O4S:?Q!%#G'2MQ!%#B,!sE%@!sl-ZQ4kQ3lQ5eQ8?O1S:AO4S:BQ!%$0/3;UQ:>!sl$gO1S:CO4S:D!tZ1h!sl&2_!so&EO1S:FO4S:G!sP1a!sP,!sK%HO1S:IO4S:J!sP%g03<GS:KQ!$N4%aQ7fO3S:LQ7eg03=PS:MQ:IQ:FO2S:NQ1Z!,SC$:OO2S:P!t=&!sf&!uX$1KQ4PO1S:QO3S:RQ!sP%S!sP,:RQ:LO2S:T!$0q'3S:UO3S:VO3S:WO3S:XO3S:YO3S:ZO3S:[O3S:\O3S:]f:!#B/%6>Q:<!%&h':<!%&h4j!s<$!%&h,:=Q:?Q:\Q!%5a'j!#B60!#B['4Q9!%90$!s>'V!#CM&!#B|'!#Wj$4!}FhDQ5CQ5!#@UC!tQ0!#Dv+!%%s15M!sI+5NO2g03>YS:^!s;-!u&J!$r1]!%>9':_!#CHG!#49-:!y$%`!$a`+!v-<!$O''!#E>':a!#?'-!,eM%!#4X03O6!%:T$!%0Y:kQ!%0Y1m!#4Y_:7!#4J/jO1Q!#41?b!$QA$:c!%1dD:bQ:>!%1d;!{f$:?!{f1@Q:[Q3sg03?<g03?b!#<k$!|Q&!%02&!s6&:>O2S:d!s|6@!s|1BQ:Z!|d0lQ3lQ::Q::f>!|Z&::!|U,:7!|P4!#OP@!$h5CC!$pY,!#O2?S:e!tV+f0!tU%1!s>$ff0!#9N+k!#84$gO1!yS-<Q5M!u>$!%AX1lO1S:hO2O2S:iO2Q:^!ur$i!#Q{^!$fj:t!$jOF!|L+S:j!$k1,!sz`!$ZR+7S:k!#S9F1aQ6yQ1ef0!}@$S:l!#}H$6{!$kN$!$YL$!#SB-f0Q:gp+03cO2!w>/!}kP:bQ6ZO2Q4k!|M%l!|M?A!|MBB!{O1DQ:Y!#6=Hg03@HS:m!#6BUDQ5CQ7!$oZ'6!#8_JgO3Q9p!vn%!#8c1!%}M%VQ:d!~:'C!up$1!uh4D!uh1GQ:X!~90!%ch,iO1!s0,f@!#;{&!sB,!#;}'!#5Q&!~U4:eQ!}/%[!}++!}#3!sv,!|k'!s8/!$ce'!#d$&!s%1!%Tv75gO2S:n!s:03fO2S:o!s:1dO2S:p!s:'8Q55O3S:qO3S:rO3S:s!%U^%S:t!t83!t,3kO2S:u!s:1eO2S:vQ!sw%w!#8Z$!st$x!st&!s/,t!s/3!uI3!|o$y!tK3!t@3!uo$z!t@&{!#9v&!%Wp,!u5+y!t,1hO2S:|Q:s!tt-}!tb'}!{s'!#:u-O!%XT/3@lS:~!t$$!s+$!|<&f2Q!s</!%Xv$4O2S;0f6!sK'O4f6!sG05O2S;1!sG/S;2O4O4f1!t,23!s62!sn16O2S;3!sn14O4S;5O!s,$6!#7KB!%Y%V!$jG%=Q1VQ4]O2S;7g03AJS;8!s?,1!,wV%2S;9!%1$&!sR$:O3S;;O3S;<Q5?!sT&3DO2S;!%+#&!tMG;=Q7GO3S;>Q5?Q;7!#8%+;?!#dkC!ukb12Q4Z!uR%@Q6~O3S;A!tT$!u7I!u%&@!u%-B!u%w!tc&7!tcI<!tc4C!tcC!#TRE!vO+!x{'!#H#';E!t,f!w8+S;F!sug!uu'!srC!#?n:!%=N88O6S;G!y'G!%$X-;H!tTZ!#LNE!y'P!%3K6!v6h9O6S;I!{'G!tQN!}|G>Q!#45$J!v&$;!yZ+K!uVDt!sH+:kO8!s$7!#E+@i2b4__x!#C5$bi2c4__x!#?7$ci2d4__x4!s4$di2e4__x!%d\$ei2f4__x6!s4$f!s+$>i2g4__p!sr%g!#?#;!&<2&f4Q1^f2Q1]O2O2f5O!$xr%f5!%-i$;L!#:V$MO2S;N!s]/3EO2S;Of6!sY+6!sY&Pf4O2O2S;Q!sV,5!sV$!#:9$R!sV+1^f4!#8P%S!tL%O2S;T!#}~%!tG$U!s3&9O2S;!#~@&8O2Q1af<!so&;!tG$!%0b&;W!#SI'f;O2S;X!sM+1^f9!ua&!%:&'af?!sm,E!s?-!s:$!sU%S;YQ1^f;!sb'!t'%:O2S;ZQ1aQ;XQ1ef;!#Iq2!s+_!$$R&b!s+$c!s+$d!s+$e!s+$f!$$p$!s+$gf0Q3C!%36-!#aX'p,1S!&,_-!%S9$!#F_'kO1f3f4f5f8fVfWp+01Pp+01Tp+01dp+03!s'$eOC!#K~X:cQ4h!#KvEF!#KvAG!#I40JQ:W!#I4/!&,//!s/+f?!#I2%!'vC+!#I1&!sI+!#I0:!&,|'!#I/3!ss+!#I-&!s7-!#I,P:v!#HR,!s/%3!#H[$;[O3S;\!#Ej&;]!sa&;]!#Ej-!#Nc'!#EC-;0f2!#D$-^!#Dl;;2f6Q;!$+/%S;_!#DE~!uw$1!#AX'`!#AX%a!#AXT!#_$+S;b!#7AB!#?6D!#<?[!#V]B!#9L+!#G#-7O2S;c!#9`%dO3S;e!#:i/S;fO7S;g!tcZ!#<#Ca!t<2hO7S;i!#<,e;9!uK&j!wl$d!t0+k!#Bab5?Q;9!su+l!#<Z;!$8VE!$NX$!$5[$d!#<2$!#<&-!#;zG;Of5O2Q!#;X$m!#:/%!#9@%8!#9+%7!#:/0n!#:/+3!#9P'3Q1^f6!#9H%S;o!%U&$;p!sp%;!sL&8!#<V%q!sE&r!sf+7!sa$Q1^f8!#:B%s!#:8'!#;f$!s3&!z1$tQ1ef7!#:?V!#:#`!#9v2!#9l&!#:$,!#71'4f8!#9w<?!#9w\a!#9wEI!#9wAJ!#9w0PQ:V!#[^&!+0r-!#Z`&O2S;u!yJ,7jf!+W|%1\!sW6!,TF$!x3%vQ4jO!$O3&!#gl,!#9@A!#[$&:p!#97%wO3S;x!#95%y!sV<58Q53O3S;z!#9b'{!#9b&!s/+y!s/4{!sw4!#Z0&:zQ;!#[:,;|!sY'|!#YDB!#:4&!#:O+;1f3Q!#W\$!#::|;D!#7H04O2S;}!#4{%~O3S<0!#:CTD!#K`K!u/W7!t`U!$H0+<1!tc~!up,!sSA!vr%!tc-2!#O&a!#TY%c!sw+3!su`!#:d%~!su+4!#?-C!#:7+!v\XpQ!%M?';DQ;9O3S<5!vjH!s[%<5!zq%<6Q!%N05aO2S<7O3S<8!zX+!#<&jQ!#;p:1\f1Q;SO2S<9!#Ph&;!,0Z$2!sI/3EO2S<:!#PX&;P!sI32!sI&;!#<,&;of2!sI%eQ1Zf6O2S<!#Os&!#<A$Q;sO2S<=Q;t!sn,6!%K}$1\f7f8O2S<>!#7;'<>!#6~$<?!sO%4aO2!#;qM!#;kCf0!&P},!#NM>!#Nx/!#NZ&!#;N,<!#KU/1\Q;u!&@g$<@g03AmS<AQ;uO1S<BO6!&jI+!#{P%!vH$C!%Q=$<D!s?,:NO2S<E!sp&F!v5,E!v5&G!s4$C!y`&HO2!#;j5P!#;j0SQ:U!#;j%!#;R-!&T#-:QO2S<I!#;c&;vQ4l!#;CUuQ;zO3S<J!#9j$<K!sH&!s/5!sZ,zQ;x!#m;:uQ;w!#:_&<L!sj'!s/8!#:qG!#m864Q;4O4!#Ni-!#;=0!#O$+<M!#;E[<2!#3|AH!#7Z/S<N!#8jx!#m3/gO2S<O!#Og$<P!#8V1Q!u#G<O!#<M~Q!tc%!#:hO!t`N!#:8D!#9c~!wU/!#8l&:QO2O3S<R!u@$!#9kH!#9]8k!so%S!#9Z~!#9Z0<9!#3C&7Kf1O2S<T!#90-6!#90%Uf!%wa&\f1Q3O!#bi$!sP/7!#c#$!#9W+7!sF$<<Q!#9;3:QO2Q!#92&!#9#'k!#9#r!#`ID!#Jf,!#6P%!#9#C<@Q!#8g7ZO2S<!xy%S<WQ!#8Q&!#8F%!xI%S<X!#8F7S!#8F0!$@P'!#7f2!$,12!#zR-2O2S<Yf1!s5&3O2O4S<Z!#Im~Q6~O3!#4,/Q!#5VF!#E]F!#WU'<[!}_`!}I%!u#+<7!$KT+!uYI7o!uY%!}I2!}AM!|~4:!|~$!|t%e!#Wx%S<\!#C3-!|-$1\f3!#A|%!s?&3!#B\'2!|<;!{|2!&VG'k!#VG&Q!#V%+O5!#A@0!tm%WQ<H!zy&DQ!zn:TO4eQ!&FQ$:=!&FQ&!s$1!&E?+!sY$!&En':]O3O4S<]eQ<]Q!&FU1kQ:b!&FU':T!s/'!$I\'!$J7'!$K,%Q!$K`'!$L;'!$Lh'!$M;':?Q!&G%$!s$1S<^!&G70kQ:bQ<^O4S<_eQ<_Q!&G21n!&G2$<`!&G2=n!&G2$<a!&G2$<b!sG6\O2S<c!$}V$<d!sG6_O2S<e!&F>2<f!sQ52;O2S<g!sr&h!sG6FO2S<i!sr4j!&<d$<kO2S<lO2S<mO2S<nO2fNQ6GQ<bQ<nfJ!s1$dQ<mfF!s1$fQ<lfE!s1$hQ<!vT$h!s4$j!&G2%g!&G2;!vU$!$Fy+n!$Fy`gQ!$Fy-k!$FyA<o!&H:5<a!t_&<oQ!&H24<c!sD-!&Gz$<p!sG0e!sG-!&Gz$<q!sG0gQ!sX2iQ!sH$!&Gz1<reQ<reQ6^Q<o!v9%6aO3S<seQ<sQ6GQ!&Bl$!&BK$!&B0$6o!s}$!$Km'!$E3&lO1O1S<tO2S<uQ1eQ<tQ1KQ6cO1S<vO2S<wO2S<x!sd1[!sa'2S<yQ1e!s8,!sc$dO1S<zO2S<{O2S<|!sc&3KQ1!-@C,6fO2S<}O2S<~!ys%=0O2S=1O2S=2O2S=3O2S=4O2Q!&Ce0!&-`+!%y_'g!$]1778Q!&<71!sN2!&<7'=!s/%!&<7+Q7>Q!&8]2k!t39AQ7Bf0Q!&5H,k!t48mQ=3Q!&5HGM!t79EQ!&265M!t:8oQ=!vT%!&26DS!t;9JQ!&/66S!t<7<xQ=1!s/$uQ<w!t<2!$b3-n!z'$=5!$b3$=5p+03!%~ap!&3]<!$KD/!#?6@!&D5,<vO!&7WP!&3F-!$K'$ef1!sm$!#<_3>f!+~:&=5!v,;!w#&|Q=0!s/$yQ<{!sM$!vF01!#TY>g03BN!s-%C7!sH$]O2Q58O3Q;[!#Sx&=6!s\&!s/]!#TDA!$@PD!$>,D!$<LD!$;1D!#z<D!#x5:!$8FB9!$\-39!$iA,!#FcD!$4c,!z^Mz!z^-!#w=o!yp8;NQ;QQ;TQ;UQ1af:Q1ef6Q!'5,$!#EH%5!#uy'7!$10'ef6!tx$!#Nfj!|M+4`!$0LIn!#O%'nO1f6f7f8f;fGp+03gO=!}$6~Q!&AO%KQ<}!#6?2L!t;,+01W!#4p9!$,hK!#q}'pQ;\O!#q}'=!&~9&!$,`/!|~%7!s/3!$NB2fO2S=8!#t$+!t#-!sX3!sM+!$NW%lO2S=9Q<J!sX3=7!~DE!$-Ow!$'6$!#q2+<1O7S=:!|_Db!#]@v!$'U$!#Qv+!u0G!$/f,=;!#4Pd!$/f[;IQ;fO7S=<!sgZ!$D-9:O6S==Q;hO7S=>!u5D!$,uC!#_R,7!#5//!#55kB012gi2h4__p!$9C$!}i@!#Sp'0Q1^f3!#kg$=?!$B\+;Lf0O2O2S=@Q1UQ!$Af$;P!$AU%=A!#S2&Uf!#6%+2Q1^!#6-%S=B!#^]&S=C!#6]+!sN$9!$C&$=D!$A6,!#q0&5Q;s!$AO/>!s?&:!$AO2!$AE$:!t=&EO2Q;ZQ1ef9!&U'0!s+S!$-%O!s+$h!$-/%K!$-2Cn!#7f/!$-2'!#7e%p+0!#IK$Wp+01gp+03!s'$hOB!#7w1!#Pp0!&N80Q!&N3'o!#Po_<tQ!#Po-l!#PoA=F!&O;$=G!#Zs$=G!&Nj9=F!&O;$=H!sO&H!sO=60O2S=I!sO&I!&O;9=F!&O;$=J!sO&J!sx=8?O2S=K!sO&K!#G6$!sO7:EO2S=!%L=%=L!#@#$!sO8HO2S=M!sO&M!&P^4!s$%S=NeQ=NeQ7UQ=FQ!&3H$!&</O8?Q<vO4S=O!s@3:EQ<zO4S=P!s@4!v{$4S=Q!&4K3S=RO2S=SeQ=SQ7^Q!&PL&40!%+lhmO1!s;,[!s8&!yY?!&Q]$=TeQ=TQ6GQ!&QX'o!&&G+!tg^=5!t[0n!{6CUQ4?!&J8%:L!&R@$=VO4S=WQ1a!tk/!sP0R!sP&XO4S=Y!sP?O!sP&ZO4S=[!sP>!%+n%hQ4eO3S=\Q47O4S=]O4S=^!s^A!%,,%!%$\&S=_!sc&!uX$a!scE!$oe,S=b!sc&cO4S=d!scE!,Gw&!%1M%=!u5$f!sk&gO4S=h!skD=eQ1]O3S=i!s^&jO4S=k!#YU%lO2S=mO2S=nO2S=oO2S=pO2S=q!#YZ$!}^%4jO2Q!&Vl~!&Vl5!$/I+!&VS]aO2!#Sm9!#[o+iO3S=r!#H~4Q7rQ!&Sq1!sQ$s!#9A2!&St0=U!$'f$=t!#k>/Q=!&St0Q7uQ=UQ:L!&So5=VO3Q!&Sj'!xC%:!sB-S=u!&Sj$=UQ=u!&Sj4=WeQ6GQ=YQ=q!x3-l!tZ%<I!tR$!x;~!x;6S!x;fk!x;=!#]V0U!#\/o!&g\,!#s+E!&[CQ!td&7L!#C&%!$0[$!&[@9!#_c4UO3!zLEZO2S=v!v^&!zL'v!t7,!zL-R!zL7X!zL>XO3S=w!zL,!&[85=Y!zL%[Q=p!$H;;nO1O2S=x!sD$!%&x$Y!$H48o!sP%y!#VS$!$Lx&0124!{Q,=xO2S=z!ub'x!sR,S={!#^f;!#Rc';\!#Su%!$Ft&=!$Ft/S=}!#|'1<Y!$Z<;!$Zl'5!$3%,5!$3%+!s=-!$Z`%=~!#^UC!#Q|C!#{7-!sj:!$pbg!%1@'>0!#PMZt!#PP:7O6O7S>1!tvc!$5q/>2!#4eN!$[C+DO3S>!$Yf'>4!#Q2i!#_;7!#Pg&3!$/2$!,ze%!$kt$O!$/C$O2S>5Q<\Q<<Q<<!~S+f4O2f9O2S>6!s7&6O2S>7!#6E+6f7O2S>8!#_`k>!#^<$!#Ns0Wp+040!}i'!s0$!#Ni'9f=f[f\p+01Yp+03jO<S>9!#4t-S>:!#^pTp!#i1,>;!sE&>;!}n0><!#]+M!|sh!#Z4C!#YmD!#Y3D!$,ZH;:!$,Z$!$`b+>=!{rI!si%>3!si+!#;&'S>>!#Y{v!s+$!xl@;mQ<\Q;n!#Xb$;pO2S>?!#XS$;rO2S>@Q<=!#8M%>8!#8M+!#Wh~!#WhD!{}Bp+01U!{~'1ip+03iO?S>A!#=y2!#:q$ZO2S>BQ<AQ=xO1S>C!+wg$!#><1:NO2S>D!sU&EO2S>F!v7'D!#;^,>G!#>E,O!#>E6Z!#>E=ZO3S>H!#>E'>H!#>E5[!#>E$^Q=oQ!'Fp$!#En%i!#57$4f!#=d%!sA&!#Nn$2S>IQ!+E^%3C`S>J!tP+1PQ4iO1S>K!$aL$47O3S>LO!'jt-!%Epm74!%ECD!#9JN!$BK%hO2S>MO3S>N!|d+O!soA7m!#E@07!%F-L79!v~+!#G~'!tP$PO2S>QQ1YQ7n!%F:7!#Lr+!%F;/Q6GQ>IQ>L!w;&!%DgA!uOA>M!uO$l!#jg&!%DI:>I!%D00g03D`S>!$g\&o!%CN&!#LPj>O!#K~R>Q!#I54Q!#Pt6!#K]\!'$IO>NQ44O3S>S!#Kk]!#hL%Q>PQ3n!#Kl;Q!#S$0!y-&3ig03F0S>T!%o|+!#QG%!#Xr&3nO2S>U!%j?+>TQ2sQ1Yg03FJS>V!%p%7!+KAi5DQ5?!+K9E>U!%p%4!+JW&4i!+JP-1\Q4iQ:!|l$W!|^$!+`_$g03FlS>X!s[-CQ1!&P6$>YO2S>ZQ1eQ>YQ>WO2S>[!}h%!s<+!s~%3n!#dD%>\g03GSS>]Q>ZQ>[!sO31V!&IX'3nO1S>^O2S>_O2g03H<S>`Q>ZO1Q3pQ!#<L%e!sY/!s4$!wR$`Q1e!&&I$O1i2i1y!sH$i!sN%S>a!u#$Y!%y'%!u>%bQ>WQ>_g03HZS>!$E[-!s%+\!t;0!s19\!sS&!t%$g03I@!s7%g03IcQ1\!td&4O2i2j1m!s]$j!s+$AS>d!w#$i!%zk&iO2Q:hQ>^g03JGS>e!z%&!s%%2s!z/$!tU83q!&lt&sf0O!&E}&3S>f!zB-OBO<O6f0O4Q>\Q!&<g4!'X>$2S>gO1S>!&6e&2sQ>g!s>%iQ9XQ9Yg03J!+4#+4!#a5$>j!%n]$>k!s^&>j!|O&!%nv%>l!s4'9!sb,5O1O1!%nm%!#@u-S>mQ9[Q9]Q9`Q9aQ9bQ9cQ9dQ9eQ9fQ9gQ9hQ9iQ9jQ9kQ9lQ9m!&9j%:5O2S>n!&9j+:5O2Q:8!t+1o!&9b/:5!&9b3>p!sH&>l!#3K,DS>!wW/!~12!$PYD!#=/V>NQ!$[pL;DQ43Q>!$NH+!#JEM!#>tW!$t90S>r!tnG70!#>[,!$P8Y!#>d$\f0!#>a%s!$Yt$ef1Q1\Q>s!#42'Q<\!sT%f!$Yp%ef3Q<;O!$P$K4?O1!#5\%@O2S>tp,1Sf>fL!$P+/E!s+$F!s+$G!s+$!&vf$I!s+$!&3^$K!s+$Li2k!&;]&!sh%ki2l!s8'!ur%li2m!s8'!&=M$m!s+$M!s+$Ni2n3Hx!#89$n!~K&!+[3%O8!#y$3!#f^$!vE%u!#fq-4e!#];'Q1aQ!#FJ&Q!#FE0>uO1g03K]S>vQ2mQ4e!%;v%!#FT%!#`2%!#HK/=\O4!#Hs4]!#Hs=]O3S>!#`:+>!#`:6^!#Hs$aQ=n!#`:%!#_z'!#_}-=y!%nU,>x!uX-:a!uX240Q1Pf0O1Q!uR%!#ox'!$L?$>y!uZ-!v~$!#`V$aQ!#`N/!t;,z!t;?!vm%=xO!,eY'!#J6'{O2!#VT-Q!#:'4!#VQ2o!#VQ-|!sE4nQ:r!sE+}!sE,:w!s:&~!#W+&|!s/4!sA+}!sJ=}!t@4yQ:{!$6>0!s]5!%]z4:|!tw$!s_2!tG/!$7$8!s$3S?0!#Y5M!$6Jf!$5/D!#cnf!#cAD!#ZeD!%=@D!%<LD!#Z,,!sH;2!#9@B>4!#ZiI5DO3S?1!#Zl0?2O!$5q5O!%<C~!%<C&=@Q=AQ=CQ!$bl$5O2S?3Q;V!s%$WQ1aQ;t!#:,%7Q=!$45+S?4!%Nz-<!$4Q-S?5!s=&!$4Q%?6Q1^f<!$Ds%S?7Q;X!#Rk/;f<O2S?8!#7h'?8!#4%,?9!%O@~!%O@P!#\IN8f9f:!#eL+!#\Q2!#e[$CS?:!xB$!#U-,:aQ>{!#U-I:_!#MI;:a!%qf1!#TW,=x!#O;'!#ftF!#f@~!#f@~!#f@A!~Y-?2!#e$~!#e$E>?Q!#dl2!{h,;!#dt~12hQ!#cs0!#V:'Q!#V5,!#=o&!#V:/!tr-<!#V?4Q!#V:8!s95!#VDh!&4[D?<!&E43?=!#VG+=y!#VG1=yQ2s!up+1S?>!#HH$p!,>q$Q!#VL'!#{v340!v4%?!#TB$?@!#Us+??Q?>O2S?AO2S?B!#B1$!sG2!vv-C!#63$DQ>]Q?@Q?B!sR4!#S>,!s]&1S?EO2S?FO2Q>`Q?@O!#Vh>!#VC'>bQ?AQ?FQ!#V3^>d!uX$?!#Te%??O2Q?>Q?EQ!#ULM>f!y<8S?G!#UA,?DQ>hQ!#Tj&Q>kQ!#SbU>nQ>oQ>pQ>q!}X9!t{&!#Cl0=8!#E{,?H!sE49Q:q!sE+I!sE&!s/,H!s/4!sJ~!#E?LJ!$&>1!%6><8!%#P%8O2O4f4!%#s/7O2f8!$&=-f2Q;3O4f1Q<MO4S?K!#VKv!#~r+}O3S?L!#VYS!sg%?L!#C&%M!#VgK!%2b_;;O3S?NQ!%|e'1nO2S?O!u/H!u%&O!%|e$?!%7t0!%7D~!tnJ!t`%!%8~d!%:6B!v^%!%8To!#so\!x5&l!$fM'Q==!%uyg!%Ru%!{?$!%uv&!s}`!$0s%}!sr3!#LS:!#^@G?N!#^@/!s$,S?Q!#B7`i2o4__x!sR%oi2p4__x8!s4$p!s+$>!#7g>!#_=+f4O2S?R!#_</?R!#<a-S!#X7$!%M:+=?O2f!#Ke'f8!$2/$!%M>-;qf9!sF%=Df8!sf19!%:{/1\f3Q=B!$2P$O!%1~&7!#>E$;Zf=!sM%?6!$[V$!#MA&f8!t/%ef9!tQ%=EO2!#M+PS?T!#DSQo!s+$p!#D_$!$xQ04?!#?N$U!$xQ$!#M7/?U!#A;%?!#M:'!s0$!#MN'>t!#M=+>fGfHfIfLp+047p+048p+049OAS?V!#El,!#beM!s+$!&s:$l!s+$!#bA/!s+$!#b:8>BQ!$'V'aQ!$'8/!y4,W!#^HD>EO1Q!#_I/!#a}3_!#a}6`!#a}=`O3S?X!#a}'?X!#a}5a!#a}$dQ=m!$'r/>z!z:'Q=x!'+3$?Y!$'}0!#IH'!sC$Z!uM9z!#`o4?[O!#`oB!#]W~!#]W~!#]W~!#]W~!#]WU!#8vE?1!#]F'\!#^+I72O3S?]Q!$/\2!s$7!#^%~!#^%0!#]w-?4Q?5Q!#]$1?9O!#\w-!{w$^!#\r~!#\r?Q!#[g4?ZQ?[!$1of!#S>$7!&n+C?Z!#\9<>z!#Ni+!$N`9!$N7,!$M<~!$M<N!}sE!$L0D!|e-?\!{2j!#@R6!$JQ->6Q!$J6'?;!$J,lQ!$IB0!#aI~!#aI~!#aIn!#N9F1Q5D!$H'1!#5'wB!#a~Z?;!#@I+!#a{~!#a{5!#_@->x!#_@1>xQ!#_3;?C!#^s%_!#]~,C!#^s%`O2S?a!#@E$!sG2!u_+!#^p$bQ>]Q?_Q?!sO4!#^[$c!#^[%_O!#^[K`Q?c!#^[cCQ?C!#^[&C!#^['!#]p0b!#]p~!#]p0!#[<,!#Z8x?M!#Z&ZM!|l$!#U+4!#PXb!s+$o!s+$!#PHK?S!#P?0S!z,1Q!#Mr`Q!#LY~!#LY7!$/m-?W!#A#'>D!#A#%d!#J=,!#J,9?W!$,4+g!v,-!$/e?b!#Lf6c!#Lf=cO3S?e!#Lf+e!#Lf5d!#Lf$hQ=l!#Lf/?Y!#Lf-=eO2S?!$Qe11g!s>&g!uZ9Y!#La5h!#La~!#La~!#La~!#La~!#La~!#La>]!#La'i!#LaI!$Ut$!yh%jO3S?k!#Ll~!#Llw^!#Ll-!u@%l!#Ll~!#LlSgQ?h!#Llf72!xS$j!#LlCg!#Ll<?Y!#Ll~!#Ll~!#Llni!{2j!#LlN!$%[%gO2S?m!#Lw~!#Lw~!#Lw~!#Lw~!#Lw3]!#Lw~!#Lwgm!#Lw~!#LwK!$HS%!zt$n!#M&1?nQ!$,7>??!s^&o!#M5%p!#LC,o!#M5%qO2S?r!#C=%!sG1!#M51sQ>]Q?pQ?r!sO3!#M5$t!#M5%pO!#M5KqQ?t!#M5coQ?o!#M5&o!#M59s!#M5~!#M5~!#M55!$#^'!#d\$u!#MCZu!#MC~!#MCQ!#vP%!zl$v!#MN0v!#MN~!#MN~!#MN6d!#MN-!#Aa$w!#MN-!#Jr9d!#MN'=e!vD$!#MI@f!#MI6g!#MI=gO3S?x!#MI+x!#MI5h!#MI$k!%cd%!uJ,fO2Q={!#M6'!%Dv$2S?y!uB9f!#M65z!#M6~!#M6~!#M6~!#M6~!#M6~!#M6>k!#M6'{Q>>!#LK~!#LKjl!#LK-!%?1/!#>LG!#>jm!#LH6yQ?z!#LHf?!&XO$:!#LHCy!#LH=f!#LH~!#LH~!#LHn{!{/j!#LHT!#9E$|!#LH~!#LH~!#LH~!#LH~!#LH3k!#LH~!#LHg|!#LH~!#LHQ!zt%}!#LH2}!#LHB!s^%~!#LH$@0!#KV,~!#LH$@1O2S@!#B7%!sG2!#LH0@3Q>]Q@0Q@2!sO3?EO2S@4!#LH$@0O!#LHJ@1Q@4!#LHc~Q?~!#LH&~!#LH8@3!#LH~!#LH~!#LH>?jO3S@5!#LHY@5!#LH~!#LHW!zl$@6!#LH/@6!#LH~!#LH~!#LH6wO2Q>G!#L5%!#Iq9w!#r]+]!v1$!#L5@i!#L56j!#L5=!yL$7!#L5'@7!#L55ke!%wz3O4Q!,8n'!sx$2EQ7yQ=V!s/'X!s/'Z!s/']!s/'`!s/'c!s/'g!s/'jQ7z!$XA3@8O4S@9eQ@9Q!,9K+Q7~Q2_!s%c:HO1S@:O1!s$KS@;Q!,:b12MQ80!tx%<Q2!,:Z2:>!$yO$!s<2A!s<8F!s<8IO2Q82!v-,=Q6aQ=RQ@8p!+nu$!%ub`oO!%ub2o!%t,3S@>!,<I440Q27Q!,<D%wO1S@?Q!,7V'!$h^$!,9,$2Q2?!s4,!,<<&!,<4'!,<+'!,;|'!,;t'!,;lF:A!s/'MQ:NQ62Q=eO1S@@!vk%!v`$!sH-FQ63O2S@!s\/FQ@@O2S@BQ!,90&!s$=S@CQ2EQ8>g03L=S@D!%rh%2!#I?%:A!,0R$8>Q@D!'|g+@!s=0!%t0$!sY&g03MDS@EQ:A!%2V$!sf8B!sf3!$J'%!tF'!sf%4a!sf:!u]%:C!sE1!%w&$!si1:5!siA>!sE%!+bp&!v<3FQ@!x+$!&#$I!%~o'!%~^'=QQ!,3/+!s$%!s@$dQ:L!s/'R!s/'!sd%dQ=\!s/'_!s/'b!s/'f!s/'iQ!,3q'!t~,G!t1,8C!%x0%!t1%:L!u}&!s=2O!s=6L!s=%8!&\w%Q@G!sI$!,4<CaO4!%Sh$:I!s|&!sYDh!sY+F!sYHZQ4k!sY+A!sY58HQ:>O4Q8I!v5+9S@HQ<^Q3sQ!,5G3!s@$O4S@IO!,5G%Q!,5B'@;Q47Q@<Q@=Q!,5='=R!%C1%@>O2Q@8!,5:/@I!,5:$Q!,1F<!,$G/!&+'e40!#5G240!&&NA@JQ8ZQ@HO1S@K!,2P7Q8\Q8]Q@KO2O!,2<%@LQ!,%r?@JQ@HO!,%r=@JQ8c!tD&M!+m$&@J!sd%8f!s@&N!,1FO4!vai1!va41!vaCOQ!vY0@L!&^u%8_Q8qO!+wi<2Q@O!vG0s!vG5OQ!v?-O!s\&N!,24^6!#;%%4!+iy$@P!tC+1Q4x!,24&@Q!+fbW5f0!-Lp$43!-_QD44O!+lqJ8f1O2S@RO!,29[6!y5`>j!y%03!y%CS!y%=!u;3!y%04Q@S!y%/!wd-!y%+S!y%/S!s\&N!,3>>7!|%i4!|%44!u~CTQ@K!,4R,@LQ!,0N0!us05Q@T!{v0!,/-+!,3v&@T!us/T!s\&N!,3vV:!{n&8!{W&UQ!{ZZ9!{Z+7!{ZF8!{ZF!,+#2!{N@!xT+9!xTi6!xT46!&>?A@K!,5$,!{Q,wQ!,-??8!u,&:!u,i7!u,47!z[CV!|x0U!z'+!,63&@V!z'/V!u'%!z'4!ul2yQ!,1~2Q!,1,9!ulg8!ul48!ulCW!|q0!,2A+!,6p&@W!ul/!zr$9!ul1!|oJ>!|o&<!|o&X!|o[=!|o+;!|oF<!#9KK!1`v;S@Y!|{:!xY/!,6l'?!#:;$Z!xe>!,1S,!xeg;!xe4;!xeC[!{S0X!xe+!,8$&@[!xe/!sz$<!xe3!uG-=!,3C+!uGg<!uG4<!uGC\!uG/!,53,!,8z&@\!uG/\!u'%!uG-!{+?9=!zj[A!zj+?!zjF!1b`K4!1b`R!wo+?!wo&A!woi>!wo4>!#8lB!wl-!,3r+!,9y0B!tk`?U!t_0?!yPC]!y//]!wN$!y/1!,-{2!,:g$wO1S@^g03NMS@_Q!s%7!w/%>Kg03OPS@`Q3lQ1\!tf&@!%EH-O2O3Q!'bE$!%B\4!y,$S@a!%^,%Q@`!#Yz+!%kk,@!#`E$b!%kn%O3Q>KQ!tC7g!t>0@a!$X|-!t'2@b!&pU%!st<=e!st4g!so9!+IJ$3nO2S@c!tpA]!sz3!#g7$!sz/@b!sH$!wj%S@d!#p-+!wu8!yr+C!yr`@b!yr0@!yrCeQ@?!yr+e!x~%@F!yr4!,9-+>Q@^Q!ye>B!vQ6A!y`3S@f!yc<!,5&$@g!&1C$@h!yf=A!yf%i!yf&S@j!ww8A!yi+S@k!wz,!$_j/S@l!x~3i!yo&S@m!s}<!yr%S@n!s}0!yu$S@o!sx5!ym%S@p!tw=!%ZT$@q!sx/!ys%S@r!yv0iO2S@s!wq+!#6i$!,D>$@d!+yP%@!'Ei$!x3%?!x3+?!x3BC!tl6B!~m6!t;%!wd9B!wd%t!~L?B!~L5!y#5B!y#%u!~d?t!~d?B!~d6u!~d:tQ!~Y>B!~Y6u!~Y7t!~Y-!~T$4f0Q@gQ<AQ@!2Kk%!|fN!|:$@gO1Q!{H+kO3Q@lQ!zY+nO3Q@oQ!yo+qO3Q@rQ!y5-!,J?/xQ@^!%~k&wO!,J?1x!,J?'@^O!,J?<wQ!,J?+w!,J?$@^O3!,=Q%@^!sQ$!#H22!0l]%4!0l]1Af0!zM?E!wR6D!#:<9!yS2D!yS%v!zf=D!zf%w!zf?D!#:45v!zN?w!zN?D!zN6v!zN:w!zN?D!zN6v!zN7w!zN3C!#^{%!,N/6!1{9%4!1{91@!yM$!wk=D!to6C!wkIC!wk%x!wk=C!wk%y!wk?C!wk6x!wk?y!wk?C!wk6x!wk:y!wk?C!wk6x!wk7y!wk/+04C!#IBR!s'$E!y/%<g03PMS@z!+}C]p+04G!t#,!uI,E!xE/S@{Q4if0!$Bh%1!+fC\>NQ5CQ!&Ch'!$-k@Q1!+:=&>sQ>sO!+fB%!&Ba$!+:#0S@|O!vkTG!{=&F!xA,@{O2O3g03QbS@}!v2%!s:$<g03S?S@~!w3bH!tB&G!y]6F!w:0A0O2O3SA1Q!tW%FQA0O2SA2!|l6F!sX%3!so-!|i/FO!&5Q&SA4QA4!x8/1!']_:<Yf1!'k},A5!xPJ3!xP$3!xPH!s+$!0PM$!+a{'\f0f!uD$6QA6!xb'!s+$b!+ax&4HO!%ru+O!&HU0!uO?!u:-!$7|9!$7&@!+Ly$8Q!&VG+SA!+P3&SA8!$BFB!+M/,!&Mt<!$Pt@>Q43Q!tB+!&5&L!w%'Y!&4v$1!'?-%!#Ec'A9Q6{Q!$5D&!'0W$ef2Q=?O!$Or4!wV0!',n04HO!,Yh$p+04B!,J6&!wa&!/2o%MQA4Q1KQ4SO1SA:O2!#@+'!sA%@cO2SA;QA;O3eOG!~4SHQ@_QA1Q1PQA3!#6~0A4!~<&TOSA<QA2g03V0SA=!&A{$WCSA>QA2!|e/g03XcSA?QA4O1O4O2O<Q!#6pcI!#<A+H!~f6G!~f1@!#<D<G!#;<7!~V+G!~V-A!#3T$BQA<!#3W%GQA@O2SACQ!uw$QA>QAC!t%/QA?QAA!um%SAD!to2gO2SAE!#8f$!#6|V!u{$A!#PZ,AE!u_$@}QAD!s3%<Q!#6ncJ!#@O/I!w46H!w41F!w4=H!sH%G!w7=!/k,$AH!w:&I!#>n9H!v^+J!w\%K!ul$!w_'HQAFO2SAL!w_-L!tT/!w_$I!w_%QAJO2SAMQ1\QAG!u@/NQAFQ:9QAHQ4bO2SAOQAO!#8IA!#84J?1Q5C!%k;+!%d~%D!$En$!#8J]QA!$Dc,!#4Z%\f!#E81!#8a7J!#8az!#7~f!$aqE!vj+5DO3SAP!$J4GAP!#8^`!#8E0Q!'Ao$!yX,!-cs%AQ!#8VTJ!#8V$Cp+04D!#8V:!z[&UO2Q!#8V3O!#8V%RQAR!#8VW!~X$AKQ1PQAN!#8V1O!}O$A<QAM!|r-MO1QAF!|k$O!#8;lK!#M\2J!~p6I!#430S!#43<I!sH%T!#43<I!#43$U!#43%V!#439I!#43'W!t<-AT!#Me=AU!#3P%X!#4e$Y!#4b$!#4h+IQASO2SAZ!vt-Z!u1/!v{$V!#4h&WO2SA[!sR-[O1QAS!sK$X!#9n&\!u%1=eO2SA]!#9n\!wV$AY!#9n,]!#9n'\!s3%!#9neL!#SE5K!wL6J!xg1^!xg=J!sH%_!xg=J!xg%`!xg&a!xg:J!xg+b!xg/_!xg?`!xg&c!sz>!w`%d!y1%e!y-+!y4,JQA^O2SAf!x`-f!uV/!xg$a!y4'!t?$g!sR-gO1QA^!sK$c!sK'dO2SAh!u7'!uL$iQAb!u'&!#3I$jQAj!#;>j]!#;>872!#;>eg!#;90g!#;4=L!#;4~!#;4~!#;427!yD$k!#;4Hk!#;4u!yI$!07^%Al!#;/TL!#;/$Ep+04F!#;/>`QA:!#;/6j!zd&mQAm!#;/WLQ@_QAeQ1PQAi!#;/1j!#;/'h!|W-hO1QAb!|W$j!#;/lMQ!#ak7L!#355K!#5L0n!#5L<K!sH%o!#5L<K!#5L$p!#5L%q!#4P9K!#5L'r!#5L-o!#5L>p!#5L%s!sz>!#5L$t!sz2g!su9!xX%u!#5y$v!#5v-!#5|+KQAnO2SAw!ww-w!v-/!w~$q!#5W&rO2SAx!sR-xO1QAn!sK$s!sK'tO2SAy!sK-yO1QAr!sK$u!#<W&z!vK2]O2SA{!#<W\!x~$Av!#<W,{!#<W'z!s3%!#<WeN!z45!z7&M!wx6L!z71|!z7=L!sH%}!z7=L!z7%~!z7%B0!y;:L!z7'B1!y;/}!z7?~!z7%B2!sz>!z7$B3!sz2!z78~!z7%B4!tq?]O2SB5!zY$B6!zV2!z\,LQA|O2SB7!yc,B7!vS/QA?QB0!z7&B1O2SB8!sR-8O1QA|!sK$2!sK'3O2SB9!sK-9O1QB!sp%!#Yl%QB5O2SB:!u]&!ur%;QB3QA~QA~!#=tjk!#=t8?j!#=td=e!#=t/!#n6&!#=t7N!#=t~!#=t~!#=t2?jO3SB<!#=tGB<!#=tt!y>%=!#=t$B=!#=tTN!#=t$Gp+04H!#cU;~!#=l4!}%'>QB>!#=lWNQ@_QB6Q1PQB;!#=l1~!#=l&B:!|D-:O1!{w$?QA~!#=l'!-FiH!2`W%4!2`W%!$>gYQ!$>g'!2`?E4!2`?K4!2`?MfJ!-Fk@Q!u_&O!#{?0K!$[m+!upXP!up+N!up'!-CM:K!0K20fK!-Fj+!vC6O!vC$!sS+MQ2>O2SB?Q2@!v/-!vX4P!vX&S!vXE!#<,7!#<0%N!#8z5M!#<0/B!#hk=M!sH%A!#<0<MO1O1SBB!#<0%C!#:=9M!#<0'D!t<-BA!#<0=BB!#<0%E!sz>!~|%F!sz2g!su9!~,%G!tq?]O2SBH!su1!#~C4BB!#<R$IQ!-Js'!z_-!0N5%4!0N51JQ4xQBI!z`]OQBI!za&MO1O<SBJ!zd?JO5SBK!zg0J!+Kg$BL!+Kg$BM!zm6N!xa%!-J^,L!zp&O!zp4SBP!-K32L!%+n$!zy$!0O05SBQO2SBRO2SBSO2SBTO2f9Q6GQBJQBTg03Z4!v3U!#@u3!#@{+MQB@O2SBU!#6d,U!{F/QA?QBCO1SBV!#@4$DO2SBW!sU-WO1QB@!sN$EO1SBX!sN%FO2SBY!sN-YO1QBD!sN$GO1SBZ!sN%HO2SB!#^`,B[O1QBF!sN$BO1SB\O4O2SB]!xJ,f!0&X$C!uO9!uB-!zv+!uD+BVO4SB^!u?&!sO&B^QB@QBXO4SB_!u2&!sA'_QBDQBZO4SB`!t}&!sA'`QBFQ!tm'a!#4s%CQB]QBaO3e!s5,!zS,3eO?!x<$KQBSQ!-P3=PfJQ2Lp+04KfB!-O}'BMQBR!-O}/P!#6Z$!-Og$JQBLfB!-Og22L!#5e%6!si$PQBQQ2=QBNg03[CQ1=QBOQ!$HJ-R!$Q'hO!$Q'3OO!$HV?g03[aQ@!-X9$O2O1Q1PQ2?O1SBbfHQ2>O!-;V$=QBb!uE$!|d%BOQBb!$<a'Bb!v;$H!-S&$!}H%012C!$>8-BbQ2@!'=9&?O!$>80Bb!$>8'2@O!$>8/B?f0O6i2q1!%@a$qi2r3_H!$LA$!-EK$!-GC&Df1Q9qf1Q2L!-G>-!sJ$!-G8%!%4-0i2s4HDI!%Mq$si2t4HDI!$1w$!0oF$s!s2L!-Gt%!s2-!-Gr%!s+$T!-FiGU!sLH!-G]c!tl$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]i2u3D2!wP%ui2v3A5!#GO$vi2w3A1!s3%wi2x3A1!#Go$x!s+$_!s+$`i2y3Hgt!t_$yf0O1n200212C!t`%2!ti$!s'$i2z2b!th%z!s+$C!$\c>!0N&4Q4pQ47O1Q4rQ!0K6z!t/$p+03aQ!0Jd5!0IW8ei2{2E!%@P${f0O1Q2YQ2=O1!-3`2`!+4A%b!-l5-BcO3SBd!-1X%5dQ61Q63O4SBe!%%u&f0!,pm+6>QBc!-,l'Bc!-,l%!,pu/`QBcQBe!+er+Bd!#4T$A!sG/!+dC$!t4,O3SBfO4SBgeQBg!+eh2a!u2&c!u20hO3QBf!+dm0aQBhQ!sp%ieQBiQ!+dm1d!+dm$Bj!+dm=d!+dm$Bk!+dm$Bl!sG6\O2SBm!#?8%n!sG6_O2SBo!+cy2Bp!sQ5!#@+$q!sr&r!sG6FO2SBs!sr4t!+'I$BuO2SBvO2SBwO2SBxO2fDQ6GQBlQBxf@!s1$nQBwf<!s1$pQBvf;!s1$rQBup+03^!s4$tQ!+dm$]!+dm;!vU$!#9I'3d!wU0y!+ce5Bk!sW&By!+ce5Bm!sD-!'>L$Bz!sG0o!sG-1!sG%{!sG0qQ!sX2sQ!sH$!+ce1B|eQB|eQ6^QBy!u1%6aO3SB}eQB}Q!+ce$!/~23!+aK5]O!+aKH!sN2!/v\<!+aK6aO!+aKIa!t48!/omLCO!+aKLC!t:8!/l[MIO!+aKMI!t<4!/i[8!+BI+e!zK0~!+AA$C0!#Y9$C0!+?v9B~!+AA$C!%O#$QC1!sO=60O2SC!$>a$QC2!+AA9B~!+AA$C!'Lw$QC3!/iV5C4eQC4eQ7UQB~Q7\O2SC5eQC5!+>E-3f!-~}-7[O2SC6eQC6Q1N!%LG+e!sS&g!sS0zO4SC7eQC7!%KT13lQ!%J/'!/]k+C8Q82!/]>&zp+03h!/]>8f!%Gs,qO1SC!/\1,2`!#DH$6_Q!/]+4!%Gnj!/\\+3Q!/Y-AQ8>O1Q8?Q8B!%B1&Q!/Ng,8IO9SC:QBf!%?$7!s@$O4SC;O!%?$33lQ47Q!vS%!/M?-8PQ7z!%>x/C;!%>xHaQ8ZQC:O1SC<!%=Q>C<O!%=Q'C!#G8%!/Eo'3!1dc5Q!$xx,!0C#$C:O!/1g43!1gL%3!1gL1!%4X&5aQ8c!to&>O2!$js$5a!sX%8f!s@&?O!%=|H6?Q!u]0!u@5l!u@Bh!sj$!u@8j!u@&h!u@96?Q!u8,6?!sP%!u0:!%&<H3l!t@&j!si$SC!$d$+1Q4r!%<u&CA!#DOWkf0!wf$!0bTCj!#bvJ3nf1O2SCBO!$zbL!x%+7O!x%=!sx3!wx0j!sa$!wx,!vD-!wa'7O!wa-7O!s\%!wa4!tW'`QC<!%:-,!tW+!u]+o!yZBk!sj$!yZ8!1iV%3!1iV3!tw&`!tw/`!sP%!tw2!yR?8bQ!x|Zo!x|%m!x|Dn!x|F!/Tg2!xp@!%::&3o!#9_-C<!%8~,!xz,wQ!/Uk5!w@,nQ8Y!w@/!/UL,!/Fd'Y!w%-!/U:%!w%5!tE2yQ!/TCD!tE/!/T%+!/Ez'h!tE/!/T%%!tE0!xF@s!xFZ43!/39$!#n<D2!xF=!/P#0!x;@!vT/90Q!/Sn2!vT/!/Pc$!vT/!%LI+!%3w&8p!vT/!/PI%!vT2!sx-3!#]%%5!#C9-CC!}B94!%`V&3!}B1!%2z&CC!tJ-CC!sP%!tJ-!wv@|!wv[7!wv%5!wvD6!}>Gz!}>O!%H1+8x!w^0!/N0+!%1H&8{!w^/!/N0%!v:0!w33!1dc%4!1dc$SCD!sz+!%0G$qO1SCE!sH,O3SCF!%+,1!s[3!#ba'9!x^0GQC9!w~+G!sy&!/D08!%CW,>Q!tM%!%Ia$!vV'!$~Y$CF!$xX/rQCE!$xX&q!#aF14r!#aF'CEO!$xX<qQ!$xX+q!$xX$CE!#bu'CEQ!$xX'!/LQ,!/CR%:!tq+!$tD&r!$tD,!%C5,?Q4rp!/R-'O3!#{C>@X!zq[=!td%;O<Q!%AJ6!/AeB!1d-%4!1d-1A!#@p+!tdX<!vJ&!|W%!/AF$!/A17!1cz$!/@t=9DQ!%C>2!|W3!w\%!/@b+!wy-!wI&:!u@];!sf$!x6$O<SCH!u@$F!s+$!/@-6:!uF%!/?n%SCI!s/'J!uL1!/?h&>!#s^5CKO2SCLO2SCMO2SCN!/?h&CHQCNp!|5$!/?h$CM!#nV><f@Q!/?U$7!/?U0CL!#nV/<!#nV-6Q9GQ!/>}&CJQCKQ2=Q9UQCI!+%/5!%tl$2SCOO!/>p,C!#~f$!&$r$!&$lQ!%}9%59!$qv1!'P$&!s6;!s<35;O4!$rP-O!,smE!$2j@=Q1VQ11!1PL$2Q5C!&</+SCP!$48B!-Xc9CPO6!$4Q+!/:PSHQ1Vf0Q1]O!0}i,]!-Xa-!#{'/!yw$!$2}$>f0Q9!yJ+f;fV!$2n/!&#wR!&#e%!}I&OQ!/8P2!sE$!#oS-!#oM~!#oM~!#oM,!#n%T2M!#n%~!t/&p!#n%Q!s/${f0O1n10212C12!#pt%12W1112!#v?$!-=z$0!#SCI`!#N%%!4mQ5p+03]!1If`!4mW$!so&!#MKC^!#SIK!4m`Oei2|3Z9!}T%|i2}3C!#u0%}i2~3C4!ya%~!s+$_i304WlbspB2130i313P2!zP$31i322P9!s2$!zV,0!z|9i332P!tQ$33!{&7!sR142P8!sR$4!sR?2!sR$53FR!~<$35i363Pzf!s3$6i373Pza!s3$7i383Pin!s3$8i395Pstrm!s5$9i3:2PS!s2$:i3;3MO!s?%;i3<1T!s1$<i3=3MZ!s>%=!s9'>3_H!uu%>i3?3HG!~t$3?i3@3_H!u7%@!ucEA3_H7!sS$A!sSEB3_H6!sS$B!sSEC3_H5!sS$C!sSC!x-ED3_H4!ss$D!sSEE3_H3!sS$E!sSEF3_H!y1%F!sSEG3_H1!sS$G!uJC!s+$r!sLHP!y~EH3Hfl!xi$Hi3I3HIN!tT$Ii3J4HOUT!s4$J!u7EK5H!z:%013K!x2EL3HP!tr$3L!sSEM3HHD!sS$M!sSEN3HPV!sS$N!sSEO2HW!sR$O!sREP2HS!sR$P!sREQ3Hsp!sS$Q!sS=i3R2RF!wB$Ri3S2Ch!s2$Si3T2Cp!s2$Ti3U2Cw!s2$Ui3V3Hol!s}$Vi3W3Hao!s3$W!weEX4Eout!sT$X!sTEY3Ein!sS$Y!ubEZ2Lh!sR$Z!sRE[2L!v5%[!sRE\2Lw!sR$\!{+E]2HC!sR$]!s+$Ei3^2MF!s2$^!|8G!}Y-!sL?!}RDi3_3HR!tY%_!sSC!wNC!s+$r!sLHP!xBE`2Zs!tf$`!sxG3S!v/HT!sLHU!x/C!v{%i3a2MP!s2$a!w/Eb2M!}E%b!tRG!#6/Di3c3Hpb!sy$c!syH!~fFd3Har!sy$d!sSEe3Hsc!sS$!+Tq%!#G\8!{X%f4El!1CD$3fi3g3Eh!s3%g!xxEh3Ew!sS%h!sS=i3i3HS!#;3$ii3j3HRZ!s3$j!t/Ek2H!xA%k!u>+0!u>;l3Had!sS$li3m3Hp!#<{$mi3n3Hp!sy$3ni3o2H!~k%oi3p3P1!#;r$pi3q3P1!sL%qi3r3HRG!s3$ri3s3HDI!s3$si3t1X!s1$!$9|$ji3u2m!sj%ui3v4reg!v0%vo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition t2_st (X : deflate_state) : deflate_state :=
  if 0 <? ds_wrap X then set_wrap X (- ds_wrap X) else X.

Lemma t2_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_6p.FXG.Walk.HREGS regs -> (ds_wrap X = 1 \/ ds_wrap X = -1) -> 0 <= ds_pending X < 2 ^ 63 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xfcc)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) M s6p_rom)
    /\ DI m1 M (t2_st X)
    /\ getr R 2 = zw SP /\ getr R 12 = zw (if ds_pending X =? 0 then 1 else 0)
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG Hw Hpd. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_wrap C48. sc_cell Hsc ds6p_pending C40.
  unfold t2_st.
  destruct Hw as [Ew|Ew]; rewrite Ew in C48 |- *; cbn [Z.ltb Z.compare Z.opp].
  - apartF 1%nat 6%nat A16.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + rewrite Hz in C40.
      run 16%nat [false] [RVal (ELit 1); RVal (ELit 0)] NoBounds (@nil Z).
      clear_aparts.
      lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
        pose proof (DI_st_wrap' m1 M1 X v (-1) a HDI ltac:(lia) ltac:(reflexivity)) as HDI2 end.
      ex2. split; [exact Hms|]. split; [first [exact HDI2 | rewrite Ew; exact HDI2]|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
    + run 16%nat [false] [RVal (ELit 1); RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
      clear_aparts.
      lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
        pose proof (DI_st_wrap' m1 M1 X v (-1) a HDI ltac:(lia) ltac:(reflexivity)) as HDI2 end.
      ex2. split; [exact Hms|]. split; [first [exact HDI2 | rewrite Ew; exact HDI2]|]. split; [reg1 HR Hfr|].
      split; [symex_reg HR (12%bv : reg) as A12; rewrite A12; f_equal; destruct (Z.ltb_spec (ds_pending X) 1); lia | fr_weak Hfr].
  - assert (RD48 : exists bs, rdn DPImg.psegs m (zw (S + 48)) 4 = Some bs /\ bytes_le_to_Z bs = 4294967295)
      by exact (cell_read_at DPImg.psegs m (S + 48) 4 _ _ C48 eq_refl).
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + rewrite Hz in C40.
      run 12%nat [true] [RVal (ELit 4294967295); RVal (ELit 0)] NoBounds (@nil Z).
      ex2. split; [exact Hms|]. split; [exact HDI|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
    + run 12%nat [true] [RVal (ELit 4294967295); RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
      ex2. split; [exact Hms|]. split; [exact HDI|]. split; [reg1 HR Hfr|].
      split; [symex_reg HR (12%bv : reg) as A12; rewrite A12; f_equal; destruct (Z.ltb_spec (ds_pending X) 1); lia | fr_weak Hfr].
Qed.

End Walk.
End FXG.
