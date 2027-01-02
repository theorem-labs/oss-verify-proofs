(*         (Part D, unit E, E14b P side,           ): deflate()'s gzip trailer (wrap 2) on the dsl plain image, the P
   twin of              
   - [t1_blk2p]: the FINISH test at +0xeac with flush = 4 and wrap = 2 goes past `bne wrap, 2` (+0xecc) to the eight
     inline put_byte of the crc32 (strm->adler) and total_in, little-endian (deflate.c's GZIP trailer), then to
     flush_pending(strm) with ra := +0x102c. Its state is the model's RefDeflateTrl1.tb_post.
   - [t2_blk2p]: +0x102c with wrap 2: wrap := -2 (Defl6_6p.t2_st), then the return value, to +0xda4, as Defl6_6p.t2_blk
     does for wrap 1 / -1.
   - [t1_blknp]: the FINISH test at wrap 2 / -2 when no trailer is written (flush <> 4, or wrap -2 after the trailer):
     to Defl6_6p.t1_pc, as Defl6_6p.t1_blk does at wrap 1 / -1.
   The walk kit (lines 35..275) is D6P/Defl6w_2p's, verbatim. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6w_4p Defl6_6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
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
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6w_5p () := KReplay.lz_vm "#$yAC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P9DeflKit6p2DI!suj6Apip8DEFL_K6p!s{o9!s{$FR!s|g8!s|$_1p5HREGS!xA25Logic2eq00C8!x9[PropExec4getrK!ymD!{&>1Z!z{/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strmI!ui?!{F]!|T@7ds_wrap!xa83and00C56Stdlib6ZArith6BinInt1Z2le!wl@1!u%y8cs_adler!v0}strm!um>t!sB<3pow!tey;cs_total_in!t0y:ds_pending!uV=add!sC=mul!tiy>ds_lit_bufsize!}'_7BitsLib2BR!#66`2DP5DPImg5psegs!#9uoFd!supRZ!w]y9ds_wind!{Z{7ds_prev!t+}head!v:~_!zl$!t-x<ds_hash!t1$!#=G9x00I!#=GZ6CatSim6msteps!#>8gmkst!{>e6Segs6p7s6p_rom!v|l>Ref!w#&Trl17tb_post!#F];4bool00!#4:^9!#?1$Tac6reg_inK!t;<list!#A,3!sF31K!t{A2!#67f6BR_out!#A/g;dsl_scalars!swh:dsl_arrays!y/l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#@2&_bufC!#F47notK!#QKB2!vDf5cell!xyi8p!#<7%!u/<3na!~_?!sE$!#H?l6ZIface7arr_len!s~xget!#MTjprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#<4e<DeflBlkApi6p8zsl_outA!#ELn6RZmisc!syo3CST!uqr5rod!#Z6k!ts%GDo!#M9<sub!|[s3ar!#Riy8cs!z-&!uF;6of_natC!#6m;length!tmy:cs_out_!#J@{<cs_avai!|'$!#9b76eq_in!#Nlo<region_fact!#3>h6zp!#C8c!sr'5zp!#W#^!uf69dsh_flush!s|o8!#@P$_iC4!zy&9micromega;ZifyClasses;rew_iff!y[$!xP2Peano2lt!siB5mkrelI!#=0?!#_'34Znat5Nat2Z6inj_lt!#cY72eq01I!tN5:ZM!tY,!sw$!vN$!#kT=!#J@$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#O[A1!sxA=!sx0C!xo<4find!#86;3fs!#5w,5Lists7ListDef3nth!x;=prod!#qsf!#=l/3ZRFK!tAA1!uB=snd!#mZ@;bv_unsigne!#8Ij6Apip4dp_S!swo7d!#mp$!szo5d!#8Pm!sx+za!#GIip_zalloc!totf!toh8zp_zfree!tne!#w['9frame_img!#a>8or!|olSlow6_1p6wf_lbsC;!s|_2DP2Zd4DS6p9ds6p_wrap!#TFe4cell!til<!ti$!#p#&!s|k@!s|/_buf!#P0l!#ur$!sug<zsl!#s{d!#B|6apart_ij!tu_:FillWinMem5!sv$!#9;q:zr_!#HZ$sK!#:y96Forall02I!zt_!#g+$8sidecond!#gz`!st+c_deno!#Il_!#hn+3mkE!#;w<app!t5i6NoVa!#_9`!ss,2F!#kci3F0'K!xOo1K!$7v?5Instr;branch_!sX&!|7_!$-0+4expr02!stp1!v:p5!v:T4!sXT2!u$p3!stf6!#3o$!xVr3C!sti2!#ly`!#=,%<cell_read_a!#YD88!#YD$_r!#N+H1!#],<modul!#_m<9mod_small!#U2A9and_morph!sOB6eq_if!#nO88!#V^$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#W\Dapp!v@<>pow_pos_nonne!#E/8!$;v$!$8-<:pow!sf&!#V9E5!xcI3!#T[D7!$$:d3rdn!#sJC1!$He:?!s<26BvBase=bytes_le_to_Z!#Rq;:comparison00K!sLG2!#\L=9is!wJ=!#Z{+2!vuE2!x3F8K!#Vk?!#]B/2!x_D5Psatz06!sOK2!tLN1!v,@3!ubF6!vQE!zkF5!t8F3!|q<7add_0_r!#EwB1!#E%e9scs!#E&n=!tj%_of_rev!#d,73and!u2a!t=,7pins_okI!#<Pn0!xOE4!z|K5!sOK7!#=mjvv!vyi8vb_go!#I/k8f!sup7rg!su$I!#C,l!#N`f7flat_ok!sqf6sok_ok!#:,J>Riscv!sE+8store!tXb!w5,>symex_!s{'!#>x2!#pc%e!#oyEe!#@QA7!#qr%!#D5<to_na!#4]i8!y]&!zTj;!vE&ou!#y5f!#aB'3dfC!#KVe9sym!$^W%!#KYp:!}<gsentry00K!srm1I!vSp!#3#f3run!z&j!uZ$!ti%!$[k=N00!#o^@5bv_eq!#5Rfregs!#5Rj_reg!#8yjchang!#RL`!st-sr_pi!$Cs`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#E,d!vF+_log!#Of[7CatExec6wbytes!#OFRZ_to_le_!sc%!$7j;di!#Fl82ex!$Ba]!#tf1w_4p;DI_put!t^$!$58x8!t,+!#=A49SatDivModCZ_div!#Q=%!s,&!t^l>!t^'etters@!#pb&!uod!#vg5HREGS_via!#]U;tra!~Oh6s!$F_c!#47+:!$Ut$_sub".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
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
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6p; lia)) as H2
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
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6p; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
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


Local Abbreviation DI_put_byte := (Defl6w_4p.DI_put_byte ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrap' := (Defl6_6p.DI_st_wrap' ROM mem S p zp ds flush ra sp HF).

(* ===== +0xeac, flush 4, wrap 2: the eight trailer bytes, then flush_pending (ra := +0x102c) ===== *)

Local Ltac tbsc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte; lia
        | vm_compute; reflexivity ].

Lemma t1_blk2p : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_5p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush -> flush = 4 -> ds_wrap X = 2 ->
  0 <= cs_adler (ds_strm X) < 2 ^ 32 -> 0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  0 <= ds_pending X -> ds_pending X + 8 <= PBL ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4c)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (tb_post X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_5p.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xfcc)) : word)
    /\ (forall r : reg, reg_in r [1; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  ltac2:(KReplay.run1z (kr_t_Defl6w_5p ()) [] "#7E/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Dg0088S1Ef2f1f0O<g009NS1F!s],5flush!s[$f4O5g00:_S1G!tk%;9S1Hf5g00<@S1IQ!uu$<cS1J!uc$!v0$KO1S1Lg00=AS1Mg00=]S1NQ15Q1LO2dO3O2g00>@S1Og00?JS1Pp,1p!u`%QO3Q!t;$Q1Hf6Q!t1$Q1JQ11!t+&RO1S1SQ1MQ!sz&S!sz&Q1O!u3'O1!sl$g00@VS1T!s='!sn$!wO$U!t4&Tg00A4S1Vf5O1Q!u;&!wx&WO3g00BRS1Xg00BmS1Yg00CIS1Zg00CgS1[g00EFS1\f6!sY%]!uP$FdS1^Q1]g00G@S1_Q1W!t%$!xb$`O2S1aO2O2Q1XQ1YQ!st$G]S1bQ1\f7!so%cO2Q1^Q1cQ!se,!yD$dO2S1e!se%!sb&I?S1ff8O1!s:$g00J`S1gQ1ff9!uJ&!z5$h!tj$K=S1ig00KZS1j!y4$O1Q1UO2S1kO2f9Q!ycHQ1DQ1Ef<f;f:O<Q!v?$M?S1lg00NFS1m!vi'!s%%1!s+1!s%2!sM/!wA&nO1S1oO1S!y+%!s$'S1q!s5/!s9%r!t:7!s/%qO1S1s!sW3t!tk:!sO4ug00OS!uy=O6S1v!vF1Q1kf<f;O;!v2%PbS1w!vnM=f<g00R1S1xf;O1g00SQS1y!s2&ToS1zf;O1Q1\f;O1O?!yX$!{+&VMS1{!sD%{!xF&O3!sG/WmS1|!sG%|!sG-GQ1TQ1j!s?%!y$'O3O2O2!yG$YPS1}Q1>!s%$}Q1B!s%$Xg00YjS1~Q1mg00[3S20p,2fxfA!}i$<!w&41!wg7!x~2!xl%2!wE%22!s,%3!w]1!we+24Q1MO3S25f?g00\:S26O5Q!tV'1!tV@1!tY322O1S27!t:9O1S28!t<&9f0Q26O5S2:!v~&!|?N@f0g00]KS2;f>O1!|I$Q!#6z:1O5S2<!x1'=Q1H!uK&5Q1L!t\&=O2Q1QO3S2>!sO9J!vt$!sT&?O2!wdC!v-+!w=<@!ss&AO3S2BQ16Q15O1S2C!#6o$^kS2Dg00_KS2E!ue$`XS2FQ2CQ2?Q!s/%!tj&S!sp&G!s=1JQ1o!u%&!s?41Q!~z$2H!sG;2Q2!tt$I!sG&g00a8S2JQ2C!{=$!s$&S2K!{D$aXS2LO3S2M!vZ,3f1O2S2NQ1HfC!s2%OO3!#<j$i201rpB1120!|0%O2O2i211MpB0121O2i221R!s3$2O2f0Q1lQ1mQ1rQ1tQ1uQ!#376>f=O;!x,$!#32M@f?Q1xf>O1Q1y!s,%z!s,%\!yq$!~{,Q1{!s?%!~v6Q1|!sB%!~q7>!~q7!tvSAf@Q1xf?!tv%!s,$z!s,%\f?!tv4?!tv>?!tv;?!tv5Q!#4b6Q1~Q1m!#3$'EQ25fC!~'$Q!~'WDf0Q2;fB!}~'!}b%!}?%2B!{W$!yl'!yc%Gf1O2!y`'!y[3!yV'!yQ/!w,NCfBQ1xfA!w,%!s,$z!s,%\fA!w,4B!w,>B!w,;B!w,7!s{-C!s{>C!s{;C!s{3!x$GIQ25fG!x$]H!x$%F!x$LK!x$S!v2'E!v2>F!v2;F!v25!s]-G!s];G!s]1!vgGMQ25fK!vg]L!vg%J!vgLO!vgY|fI!ul;J!ul1g00b8!#6pCLfKf=!#F7&cCS2P!sY/fL!sR'fKO8!sK%dTS2QQ1m!sB%fKO4!s>%edS2RfKO1!s5%gAS2S!sM'p!sM,hPS2T!tY+fL!w1$g00i]S2U!sz%g00jgS2V!wL%2UfLg00l5S2Wp,1pO1Q1kO3!#NC$mHS2!y$%A!sw&0O1g00maS2YQ1@O1S2ZO3O1S2[Q!sP'fNf1O1Q!s?%!#:l&31x!wL$3!wL,!~6'!v22M!v2+L!v2$Q!v,%!s=$fL!u^$Q2RfL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!{`GRQ25fP!{`]Q!{`%O!{`LT!{`R!wE2O!wE+N!wE/P!wE$O!wE+O!wE/P!sV$O!wE5P!w4+P!wE3P!wEAR!wEH!tl'Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!y1GVQ25fT!y1]U!y1%S!y1LX!y1S!v{$S!v{$R!v{+S!v{/T!v{$S!v{5T!vj+T!v{3T!v{AV!v{F!tW$T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!xRGZQ25fX!xR]Y!xR%W!xRL\!xRSRfV!vf/X!vf$W!vf5X!vU+X!vf3X!vfAZ!vfD!tK'Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!x1G^Q25f\!x1]]!x1%[!x1L`!x1S!vZ$[!vZ$Z!vZ5\!vI+\!vZ3\!vZA^!vZB!t61]!s}+]!t63]!t6A_!t6>!whGbQ25f`!wh]a!wh%_!whLd!whS!vE-_!v4+`!vE3`!vEAb!vE@!sh$a!sy3a!syAc!sy<!w>GfQ25fd!w>]e!w>%c!w>Lh!w>SUfc!v03d!v0Af!v0>!sf$e!sfAg!sf:!vnGjQ25fh!vn]i!vn%g!vnLl!vnUg!uuAj!uu:fV!#VdOjfiQ1xfhO1Q1y!s,%z!s,%\fh!#Vd%g00nCS2\Q1mfjg00oLS2]!ti'!#bm$g010ZS2^g0119S2_!s8$1XS2`Q1TQ1xfiO1O2g0130S2a!s:/O7!vS$!t''14HS2b!t''WQ2^!s%$_!#c0$cQ!sw&y!sc%Q!sr&y!sr95TS2d!sr-!se+z!se1z!se-g016`S2e!sj$Q!#tv&!v[&1SQ1\!sS$6!sQ%81S2f!sQ$!sH$!sD'!#P2$19@S2g!sA23!sA%:XS2h!wmMkfj!sg'<g01;kS2i!sK$!vf&!uy&!uA&!sQ'5!yz,!#3nHoQ25fm!{~]n!{~%l!{~Lq!{~S!xJ$lQ!z>3!y;'!xO'xfk!xO/!s5&!y6/mQ!y}0!yp-l!yp1l!s`6!yk:!s`0z!s`0!yf$m!yf9l!yf&Q!ya%m!yF+l!ya&Q2g!s<2!#6b$!yWNnfm!sb'<Q!yR-l!yR%!s,$!u$$!sL'!yR2!us'n!vU<m!vU1m!vU3n!vU<!s`0z!s`0!vU$n!vU9m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'5!}#QsQ25fq!}#]r!}#%p!}#Lu!}#Xp!xd<o!xd1o!xd3q!xd<p!xd1p!xd3q!xd9p!xd1q!xN+p!xd-!s<1!xdTrfq!sb'!xd0!u<$y!s,%!u$$!sL'5!|97r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!{UOwQ25fu!{U]v!{U%t!{ULy!{UXt!x$<s!x$1s!x$3u!x$9t!x$1u!wj+t!x$-!s<1!x$Tvfu!sb'!x$0t!x$%!s,$z!s,%!sL%5!zq0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$z!s,%!sL%5!z5M{Q25fy!z5]z!z5%x!z5L}!z5S!wD$x!wD9w!wD1y!w-+x!wD-!s<1!wDTzfy!sb'!wD0x!wD%!s,$z!s,%!sL%5!yQ-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$z!s,%!sL%5!y%Jp+01@Q25f}!y+]~!y+%|!y+Kp+01B!y/S!vz$|!vd+{!vz-}!s<+|!vzW~f}!sb'!vz0|!vz%!s,$z!s,%!sL%5!x_+gf~!tJ+}!tJV!wD$f~!se'!tM0}!tM%!s,$z!s,%!sL%5!xGLDQ25!w3$!xJ\p+01C!xM$p+01A!xPOF!xPSg!t1$!vn'!v9$!vqZC!uk%!sk%A!vw2!s:&Q1y!s0+z!s0+!sX+5!xP&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!xJJH!xJ&F!xJ`G!xJ+E!xJOJ!xJS!veQF!t_$!v3&D!tg&g01=;S2j!sG$O1Q1X!sz&!s6+Q2Tg01>PS2k!t1@!t#&EO1O8!u{$!si%!z$%U!s3$g01?`S2l!s\'O2S2mQ1DO!#\m2!wQ$!#i'@!xp1F!xp+F!xp+F!xp+F!xpNL!xp&J!xp`K!xp+I!xpON!xpO!sL%f0Q!x+%H!x+2I!x+'Q!x#IH!x#'J!sd%!x#-IQ!wm=K!#mrB!t`,J!t`RI!t`'K!sd%!t`-J!t`>L!#j}>!yM1J!yM+J!yM+J!yM+J!yMNP!yM&N!yM`O!yM+M!yMOR!yMW!w^,L!w^RL!w^'N!tx%!w^-M!w^>O!#o]B!tNKM!tN'O!tS$!tN/N!tN>P!#m$<!y+1N!y++N!y++N!y++N!y+NT!y+&R!y+`S!y++Q!y+OV!#3SX!wLKO!wL'Q!v{$!wL/Q!wL>S!#qNA!vM&!sf<T!#qN:!x21R!x2+R!x2+R!x2+R!x2NX!x2&V!x2`W!x2+U!x2OZ!x2Y!vd$T!vd>W!vdIU!vd+U!vd+U!vd+UO1O5f0!sZ2V!sZ+V!sZ+V!sZ+V!w@%!tY%T!#jn'!tb$O1O2Q1iQ1W!$FA,2S2n!w8&!sX/y!sX-!$Fm6!#YI&!sM-|!sM2g01@=S2og01AQS2!#GE&WO!v9$!s5$!sW&1S2q!t'/1gg01C0S2rg01CPS2sQ1Tg01D0S2t!sm/O2O1S2ug01EQS2v!sA/S2wO2Q1gQ2rQ!sf$Q!sa%!tA'O2S2xO1S2yQ!s_%!s?/z!t\&YQ1ZQ!so%YQ2yQ2u!y4,!#L>K]!{G&[!{G`\!{G+Z!{GO_!#FrQ!yM5Y!#^r$!y;<Z!y;IZ!y;9Q2oQ!y1+Z!y1%!xz2!x03!sO'!xk%{Q!xf+!s<$S2|O2Q!x02|!x0,{!x01!uH7[!uHI[!uHF[!uHK[!uH,}!uH,!s<$S2~!uH5~!uH,}!zPTa!zP&_!zP``!zP+^!zPOc!zP_!wf$]!wfI^!wfF^!wfK^!wf+30!wf,!s<$S31!wf4!s9$!wf%30!z->!tw$_!twF_!twK_!tw,2!tw,!$&_$33!tw53!tw,!y]Se!y]&c!y]`d!y]+b!y]Og!y]_!w=$a!w=Fb!w=Kb!w=,4!w=,!s<$S35!w=55!w=,4!y42!tN/c!tNKc!tN,6!tN,!s<$S37!tN57!tN,6!xcPi!xc&g!xc`h!xc+f!xcOk!xcU!vl/e!vlKf!vl,8!vl,!s<$S39!vl59!vl,8O!~H2!t/8g!t/,:!t/,!s<$S3;!t/5;!t/,:!wsNm!ws&k!ws`l!ws+j!wsOo!}XX!vM8i!vM'!vJ,!s9&!#;^2!sE'j!sE&!#;j%!sx4!sF&!s&$2!sf6k!sfBk!sf,!wRI21!wR&o!wR_20!wR+n!wRN23!wRS!v+1m!v+Bn!v+,g01G4S3<!#6l,!zI$!$,@$1T!#}:$!v/&!$7m9f0!$7`'!uj$!t&$7i241z!tr$4frQ2nfEO6!st,0!$8c=n!su/1!$-c&!tr0y!t7+!tr02!$/`1!th,!sW$!ul%7!tc&o!#?z+fB!tj/1!$0N2!sN+!st00!tg7z!t6+!tg03!$$r1!tg,!sW$2!tg0l!#;++f?!tg/2!$%`2!sN+!st0!u]&g01GP!zlC!%%#'ra!zy/,2HH!zm%!|z&D!sD$!yj$!sN&!%5-&27O1S3=O2S3>O2S3?O2S3@!sa-Zp,1SO2S3A!s5$gp,1S!%%702!%+E3R!z`$!s$2S3BO2Q!t4%CO2S3D!t4'^!{e$!yg&!{_%1g!yx,2n!s^&O2S3E!ti/!xX+!s[,b!s[7F!s[1d!s[3!w]+!#T]$!#@3'2!sj-G!sj1!$JM%O2S3H!sm'!$Ja,!u_'IO2S3J!sa0!%<]'2S3K!sa&!s:'!vw02I!vY,LO2S3M!s{&NO2S3O!s{/g01HiS3P!y2$!uP-!s8+Q2zO2S3Q!uE+R!sb/J5S3S!sb+S3T!wZ$gQ!s;+!|-&2q!v10UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\!#8>$3@Q3\!#7aI9!#7a$27!#7a_8!#7a&26!#7aN;!#7aQ!uO&XQ3DQ3[!uXJ=!uX&;!uX`<!uX+:!uXO?!uXS!uO%XQ3EQ3Z!uXJA!uX&?!uX`@!uX+>!uXOC!uXS!uO%XQ3FQ3Y!uXJE!uX&C!uX`D!uX+B!uXO!%/1R!uO&XQ3GQ3X!uXJI!uX&G!uX`H!uX+F!uXO!%+aR!uO&XQ3JQ3W!uXJM!uX&K!uX`L!uX+J!uXO!%'RR!uO&XQ3OQ3V!uXJQ!uX&O!uX`P!uX+N!uXOS!uXS!uO%XQ3RQ3U!uXJU!uX&S!uX`T!uX+R!uXOW!uXSRQ3Ug01K@!#C_d!#By$!%Sw%2S3]Q1Y!%Sp/4O1S3^O2S3_O2p+02B!$c3Np+02V!w#%!#J6$T!#op&!s0%z!s0+\!s0&!%;'$!#Fl'V!$[~D!t,$O1!$I[+!s8,!$R5,!ss&!$Rr8!si4y!si>!$K-8!si4z!si3e!si+!$Db6!sT'!$De+!sR$!sI$!sE-!$?0%!sB8!zq$!$4oP2W!t`&!sk+!$8V12!#uE'2!#uE'2!#uE'!sX$!$c9Rp+02[!|~&Y!|~`Z!|~+X!|~O]!|~R!xk+X!zKIW!zK4W!y`6Y!zK?X!zK4X!si9!zK=X!zK4X!zK6Y!zK<X!zK4Y!z//X!zK1!sB4!zKWZ!t`&!sk+!zK3X!zK+X!zK+X!zK+XO!$d2:!t'$!w6?Y!w64Y!w66Z!w6?Y!w64Y!w66Z!w6<Y!w64Z!vr/Y!w61!sB4!w6W[!t`&!sk+!w63Y!w6+Y!w6+Y!w6+YO!$dkRp+02_!~Y&]!~Y`^!~Y+\!~YOa!~Y[\!yT?[!yT4[!yT6]!yT?\!yT4\!yT6]!yT<\!yT4]!y8/\!yT1!sB4!yTW^!t`&!sk+!yT3\!yT+\!yT+\!yT+\O!$e[8!t%$!vI?]!vI4]!vI6^!vI<]!vI4^!v,/]!vI1!sB4!vIW_!t`&!sk+!vI3]!vI+]!vI+]!vI+]O!$f3Pp+02c!|u&a!|u`b!|u+`!|uOe!|u[`!xg?_!xg4_!xg6a!xg<`!xg4a!xK/`!xg1!sB4!xgWb!t`&!sk+!xg3`!xg+`!xg+`!xg+`O!$fr6!t#$!u\<a!u\4b!u@/a!u\1!sB4!u\Wc!t`&!sk+!u\3a!u\+a!u\+a!u\+aO!$gANp+02g!{C&e!{C`f!{C+d!{COi!{CS!wz'd!wz<c!wz4e!w^/d!wz1!sB4!wzWf!v^%!sk,!wz3d!wz+d!wz+d!wz+dO!$gw4!s}%!tj-e!u-1!sB4!u-W!sp%!sk-!u-3e!u-+e!u-+e!u-+eO!$h@O2k!z$&i!z$`j!z$+h!z$Om!z$S!wL'h!w0/g!wL1i!sB/h!wLZj!v2%!sk,!wL3h!wL+h!wL+h!wL+hO!$hj/!sx%!te-i!teZk!sp$!sk-!te3i!te+i!te+i!te+!%6?%!y1Jo!y1&m!y1`n!y1+l!y1N31!y1S!w'$l!w'/k!w'Zn!uk%!sk%l!w'6l!w'+l!w'+l!w'+!%3p%!tGVo!tL$!sm&m!tG6m!tG+m!tG+m!tG+m!$QWL33!xJ%31!xJ_32!xJ'30!xJO5!xJS!veP31!t_$!v3&o!tg+j!sB$O!$cw/!s6&!$WgK!u^$8!uq$!sd%!yv%U!vi&!$SA:33!$hfM!tb%y!s0+z!s0+\!s0&!xTL7!xT&5!xT`6!xT+4!xTO9!xTO!sL%f!$hf%33!wm24!wmR3!wm'!uu$4!wm/4!wm>6!$hfK35!t`R4!t`'6!sd%!t`-5!t`>7!$hfK!t`%y!s0+z!s0+\!s0&!yML;!yM&9!yM`:!yM+8!yMO=!yMW!w^,7!w^R7!w^'9!tx%!w^-8!w^>:!$hfi!v:$!tN$:!tS$!tN/9!tN>;!$hfI39!y++9!y++9!y++9!y+N?!y+&=!y+`>!y++<!y+OA!#3SX!wLK:!wL'<!v{$!wL/<!wL>>!$hfD3=!sf>?!$e$G3=!x2+=!x2+=!x2+=!x2NC!x2&A!x2`B!x2+@!x2OE!x2Y!vd$?!vd>B!vdI@!vd+@!vd+@!vd+@O1O5g01LVS3`!v+C!#ym=!%Z|&!s%%cO1S3aO1S3bO1S3!s5$dg01MkS3eg01NVS3fQ3d!sV&3dO1S3gO1S3hO!&M2$J!&>J$3iQ1hO2S3jg01NnS3kg01OSS3lQ1TQ3fQ2rQ1^g01P2S3mQ3dQ3ig01PTS3n!sH$iO2S3oQ3hQ1hQ!s:%!sw%pO<Q2Jg01PnS3qO1g01QZS3rQ!s3&R:S3sQ1T!s3%XS3t!s3'S6S3ug01SZS3v!s;'TES3wg01TdS3xQ3xg01UDS3yg01UdS3z!$ik$VOS3{!tf,|g01W2S3}Q!s<%!th%~O4g01WYS40O7g01X9Q!t6&Q3yO2S41g01X[f0f2Q3nQ2Dg01YMS42O2S43Q1G!s9&mf0f2O2Q42O!wC$ZY!t2$Zf1O3O4S44i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q3jf0i287__arith!s<$8O4O>Q2U!yK%g01[8S45!t7$Tg01[US46g01\1S47!s<%O2S48Q!t`$\QQ1D!z#%2sp!z+1O6S49g01]dS4:!s`%Q1ZQ1ZO4S4;O4S4<O3g01^DS4=!sF&4<O3!|9%1!$%9$!#Z5%g01^aS4>Q1<f0O2S4?!y|%4?Q3MO!vV$@f4f1!&Y,%2S4AO2i292Hx!}N$9!s+$!t#$4@!}:0E!}:1!sQ$!}:$!|[a3gQ3eQ3f!s/$!{y,21O1S4B!y>%4CQ3kQ!{o1Q3mQ3gQ4B!{Q&4BO2!{b'!{W%!{E$Q!{M&Q!{H&Q!{C&Q3u!z%,wQ!{/$Q3yQ!z}$!zb&4BO2S4DQ3}Q3~O4Q40O7Q41Q44!y]%!yQ%!yH&4Cf0!y=6Q!y8'Q46Q48!u%$9Q!xD%EO3Q!x?,E!x?1!$EG+!x1/Q!x1%Ff6f1Q4A!#6K%!w{/F!w{0G!w{:g01_K!wq3HPO4!$Jb$p,1SO2g01`\!sK=!$HN,g01b0!sP83Tg01cB!sl9!$Kx%g01dTS4G!ug&!ud&!s5'Q!&[m$g01ec!smCg5S4H!sm1H!sm4hC!znSp,2HFO:g01iXS4I!$Kl&!%9g&!$O%12Q2HO1S4JO1S4KO1S4L!$KC%4MO2S4NQ4MO2!s]6!s%3;!$Oc74OO!$K]&!&[E7!&Rd4!s>%oO1S4P!sy7!s$'Q4NO2O2p+03I!&T|:p+03N!$}A+=!#>7%O!&Qq&h!&Rj$4QO!&cN$1S!$oP-!sU4W!sU&R!sU$!vq,dO2S4SO1S4T!sd>!&SO$!&bI$4U!sq&VO!&VI$!sY<2Q1RO1S4WO1S4X!s\&YO!&eN2O!#e8K3R!#BR%P!#BR_Q!#BR'O!#BRN!&=#R!v5/QQ!woBRQ!wa$!wL7RQ!w19RQ!vk<!sg1S!t&=S!t&:S!t&9!wmJV!wm&T!wm`U!wm+S!wmOX!wm^U!vH=V!vH:V!vH;!se1W!se:W!se7!w,JZ!w,&X!w,`Y!w,+W!w,O\!w,^Y!v':Z!v'7g01j2!u/&3HWFO!$kU'!&c1&!&O3'2S4ZQ1^!s8,!&os,9O1S4[O2S4\!#:=%k!tB%!v?++03Yp+03:O5g01l[S4]!#p1$3Z!$a{1pO1S4^O1S4_O2S4`Q3bQ1V!sg$O1O5!$ew%!s8%ZO1Q1TQ!sr+\Q!sV$f0O5!v<$4f0Q1Wp+03TO6!sM,[!sM%Q1W!t\$mc!sb$!tz/[p+03<O5!t%/!$cr3KO1S4a!#7^$bO2S4cQ3hQ1f!sg$!#Ne%o9p+03]!t&/!#Rk%!t&-]!t&'!vb%dQ3h!$b0+5g020S!sP&!$/s;3]O1p+02UO7!s~,^!$b&54!%%m$4eO2S4f!u#$[!si,!t>&1b!sh&_!t><^!t>%V!t>/_!t>0!uC%g!t1$b!s\,!t1&34S4h!#Qvb_O1Q3c!#HI%!s7,O!#QI'3O1Q3^O2S4i!#HK8!s['!sS+!#Q$$!s4%O2S4j!t/$^!s?&!sr%k!#Hhh!t4-lQ!#Pb'!t1%m!#HxCi!#Hx+!#KB&cQ2^Q3hO1S4n!uz%3^Q4UO2S4o!#KB9!uR$4kQ4nQ4U!#KK&!sX$!#KEc4m!uK,!sy%q!uKDo!#KE,@g024IS4r!#K;%!wq&g025V!#Q=@s!#Ka%t!#Ku&cQ!s:+uO2Q!z7jd!z73d!z72iO2S4v!z7I4j!#X[$Q3o!w?d!yd%|!w4Dv!yY5dQ!yQ+i!w|&w!yQ:!t|&!yQ&!yFe3|Q3}Q!y;Fw!u,,S4xO@Q4rQ!xZ,d!xZ,y!xZd3c!xU,!s2$!|e+!xK%z!|eB!xAlm!xAJz!xA-!v:+uQ4yO2g0270S4{g027QS4|g028_S4}!#7c%cg029kS4~p+03eg02;5S50Q1TQ2FQ1!&WF%F!t[$!s/&!$\M'!s=%!#8G'!s5&!#9M&!%6F$5!s>'!$um'!sM&f!sJ&!s6'b!s]12Q2J!v4$!&x}+!s$%g02;RS5!s0%<_S54g02=hS55O4S56O3S57g02?2S58Q42g02@@g02A2S59!#d'0!s%a4nO1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5Sg02B@S5TQ1UO1S5UO4S5VQ2FQ!xT$CNS5WQ59Q!s^%XQ4_Q3bQ5TQ1WO1S5YO4S5Z!sU%Q58Q2Lg02D\!sG$ZO1Q!sG%[!sG'!sq$2^Q!tJ%\O1S5]Q4eQ3h!s?'!s:$^O1S5_O4S5`!t%2ENQ5Y!s|&a!s|-XQ4b!sl,2^Q!sj%bO1S5cO1S5dO4S5e!sX1[!sX&!sM%fO4S5g!up+F@S5hg02GNS5iQ5]Q4[Q1JQ4!vr$jO3S5kQ5ig02HZS5lQ5fQ5dO2S5mQ1ZQ1hO3S5nO2S5o!tB'hQ!sX$!tH&1JQ4!wj$pO3S5qO2S5r!sP-qQ!sd%s!u$-]!u$,2^Q!uM%tO1S5uO4S5vQ2JQ4|O1O3S5wO3S5xO3S5yO3S5zO3S5{O3S5|O3S5}O3S5~O3S60O3S61!#Dv%GQ1Tg02IhS62Q56Q5SO2Q!s1&UO2O3eQ!~P,!s<$VO4eQ4{!to$7Q5ZQ60g02K2S63!sN+!#GU&Q1Wf7g02LBS64!}d$W!s+$!%8K$Wf0O3!#HF$!#AUgWO2S65g02L`S66Q65!#5TB!tV'Q1WO3!#5_&g02MGS67!s>$!#Kx$iQ1hQ2rQ3bO1S68O2S69O2S6:O2g02MgS6;Q1WQ6:Q3e!#L~&Z!t^&<Q1^!sC%O2S6=!#MG$!s<+!t//1UO2S6>O2S6?O2S6@!t+$NJS6AQ6<Q6=!s+$@g02O3S6B!s4$<Q3np-0Q6<O2O3Q3k!uG$!%&^$Tf0!#dP&^!s=%g02OYS6CQ1^!#i~$O1i2:1y!sM$:!sS%S6D!v0%!#FY&!u<$EQ6:Q6?g02P7S6F!t4'!s%/_!t@0!s19_!sS&!t%$g02P]S6G!tj+Q@S6HQ1_!tj&4O2i2;1m!sc$;i2<1n!s1$<S6I!tq&6EQ69Q6>Q!ta9i!taFi!ta/Q!t\'Q6HQ1i!tW,!tR%!tM'J!wu$hQ3pQ68Q1Ug02QdS6K!#=p%!s%%2rQ2r!tD:3l!t>&2rf0O!#TJ&3S6L!|F$!#H#&1UO2O<OBOBO<O6g02RIS6M!uo$>!#Di%!y}'N!z3&!s?-6?!#yd&!s+%Q6<g02S1S6Og02SMS6P!sq%f1!}=$000i2=2Ha!t[$!z+%O!s}'!sr/12=!}fCg02T1S6Q!}k9!~&FZO2S6Rg02TUS6S!~&-!sc@65Q3}g02U<S6!x5%5Q10Q1:O1O3S6U!sk&!~q?!}S/aO2O2!~v'i2>6__sat!s6%>i2?!s6%1!s6$?O4O3O6O8Q1}Q3r!&}^$6VQ6V!#\l&?Q6VO1S6Wg02U_S6X!#6,%dQ1OQ1gQ62Q!#B'$fQ!#A~g!%Ov$6YQ!#A~=c!#A~4!s]&Z!#A~:Q5!s'$4Q55O4S6[Q5XO2S6\Q4_O2O1Q3bO4g02VeS6]Q6Vf0O2S6^O!'N0'2WGS6_f0O1Q62Q6[Q5YO2O3O2i2@2bs!z;$@O2!#9n3Z!#9n0[Q5~Q3ng02XDg02Xj!{^%!#:Y%!#?p$!#:i+YO2S6`!s|6[!s|1`Q5}Q!#:g-fQ3hQ51Q51f4Q!#:b$51!vN$G!yv$Y!#:b+g02YPS6a!%GV1!#Eo$O2S6bO1S6c!%=X&rQ6b!s>%dQ6aQ2xO1S6e!sD'yO2S6fQ!~L%3=O2S6gQ!~D+3=!~D+3>!~D1S6h!}p&!~=%3=!~=,!~7%S6i!~:0!sh0!sF$j!tF&1`O2S6k!tF,1`!#3}+a!tF3l!tF01`!tF5m!tF0!sh0!sF$n!tF&4[O2S6o!tF,4[!tF+4\!tF3p!tF04[!tF5q!tF04\O2S6r!tI1s!ui'dO2S6t!ui-d!ui,e!tI3u!ui1d!tI5v!ui1e!ui3w!yA$!#6K0g02Z5S6xQ1Tf!y7$y!#A=Gg02ZSS6z!z\$3O2S6{Q66Q6{!#A=Ai2A4__x1!u%$AS6|!{E+f0!{D%1!s>$}f0!#3c+m!#3+$~O1!#5t&B7__sat97!s7$Bi2C!s7&8!s7$Ci2D!s7&9!s7$Di2E8!#6?$0!#6Q$Ei2F!s8'!s}%Fi2G!s8'2!s8$Gi2H!s8'3!s8$Hi2I!s8'!uT%Ii2J5cstr!s}%Ji2K4cstr!s4$KQ67!}y$!#Ca1hO1S70O2S71O2S72O2Q6;Q51Q72!#C\/5!sE$3Q1^!sC%O2S74!#C\$!s<+!#C\/hO2S75O2S76O2S77O2Q6AQ73Q74!s+$7Q6B!s/$3!#CR%73!#CRA6D!#4@$!#>d%51O2Q72Q76Q!#Bx^!#B3-71Q75!#B3_!#AZ-70Q1hQ!#AUM6L!$-R,S78OBOBS79O<O6Q6cQ6dQ6eQ6fQ6gQ6hQ6iQ6jQ6kQ6lQ6mQ6nQ6oQ6pQ6qQ6sQ6tQ6uQ6vQ6w!~A&!wS%:!~A,75!~A+76!~A27;!~A075!~A47<!~A0!sh0!sF$=Q!~A5Q!~2,g02[6S7>!~78!#AxV6RQ6S!~U,S7?!sVB{Q3}Q!#AS'S7@O7Q2YQ3xO1!tO;!szJ!#Bb'<O3S7A!t0+BO7S7CO8!#4A:!#49$!y@$!}-&f!}Q$DQ1^f0Q1aO2S7E!#t'+Zf!}L$FQ1^f!$-r&S7G!wN-A!#4k-oO1O1S7Hp+03hO!#3_$!#4T$B!#4Z$!#4O$!#4C$!#47$!#4'$!#3w$!#3k&L!#3}&!u2%Li2M!s8'!u>%M!#4-$!#3~$!#DN-!#DF-6WQ!#D966[Q5]O2S7IQ4e!#B7$hO4Q!#B$+Q!#A{0_!#A{$!vX$!#Au6`!#@w0aQ5|Q6E!sq'`Q6`!#UB5a!s[1eQ5{!#AT/!#to,bO1!s0,f6!#Ab%!sB-!#UM'!#EO&!#UT,!~3`|Q!#:9$f!#:6'!x?Y!ws/Q67!u2-!#8\&!s8/!#UA0!s?'O2S7JQ1^!sc2S7K!#8q%!sC36O2S7L!#8b%JQ7K!s+$LQ6B!s/$J!#8b&J!#8bD!wN6!#PV&!tm,!#8w%!#6Ke7:Q7;Q7<Q7=p-0p-0Q!#8x12FQ3qg02[ZS7Mg02\FS7N!#@6$\oS7OQ1TQ5;O2S7PQ!s?$Q!s:%4nO2S7Q!s:03hO2S7R!s:1!~d$S!s:02cO2S7!s4+_O2S7UO3S7VO3S7W!#g0']XS7XO2S7Y!tu%Q7M!sn05:O2S7Z!s:'!t[+!tP2bO2S7[Q!t+%\!#M6%!t#%]!t#4!uH2gO2S7^Q!s]%!s[&_!s['Y!sdC!u^$`Q!uI%!sd&a!s['!sm+!tS+a!#9w&!#O43!#EJ+^DS7b!t1$!s+4!#U4%f5Q!#El$4O2S7cO4f5!sG&!s=%3O2S7df5!sV'O4!sI$!sC%!{m$eO4f1!t/F5O2S7fO4S7g!su/S7h!t+1S7i!#GB'!#<18g02^bS7j!#<6Sg02_FS7!}$$!#G{%pO2S7lg02_iS7m!s?-!zp$n!#Wb&UO2S7oO3S7pO3S7qQ6S!sO&4PO2S7r!#WrG!tH%7r!#}}&LO2S7sO3S7tQ6SQ7l!#Ws'S7u!#=F'!#?-9!uvVQ!uq/4!|z$v!tZ'BO2S7wO3S7x!tZ$!uHJ!u/%v!u/-y!u/xx!v?0!sSBq!tc4z!tcC!#B]B3}!v1,S7{!sug!tn'!srC!#C68g02`LS7|!sB7f7O6S7}!x%G!#_:-27O1O3S7~!vW,80!tlY!#FMF!x<Q!tc,!t`Z!vI:8O6S81!z<H!tQM!};G{Q3~O3S82!t&$p!yr'83!|ND?!sH,CO8!s$5!#HQ@i2N4__x!#E,$Ni2O4__x!#C<$Oi2P4__x4!s4$Pi2Q4__x!$;N$Qi2R4__p!#VR$Ri2S4__p!sl%S!#>l8!$P/&f3Q1if!+,l%84O2f4O!%sU%f4!#5\$85f3O2S86O2S87!s`/3BO2S88f5!sY+5!sY&9f3O2O2S8:!sV,4!sV$f5O2S8;!sV+1if3!tL&<!tL%O2S8=!#P/$f7O2S8>!s3&6O2Q1Xf:!sb&9!t:$!%tM&8?!#Kd+9O2S8@!sM+1if7!#lK$!sT'Q1Xf=!sm,B!s?-!s:$8Q1hO2Q1if9!s_'8@!t-,:O2S8AQ1^f:!#Ll%!#Q{-!s+V12A!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Sf0Q3AQ3K!#hR,!#h4%!$=P$!$CA+fp!#N6$f=f>f?fXfYp+01Rp+01Vp+0!sF%ep+03fOA!#I6]L!s+$!#N7\\Q4b!#N+Ed!#N+Ae!#MO0gQ5z!#MO/!$BQ/!s/+f5!#MM%!%}a+!#ML&!sI+!#MKp!$C|'!#MJi!u/+!#MI&!s7-!#MH%3HQ1^!sO1S8B!#M5$!sB3!~@$C!#M4$3HQ8B!s+$CQ6!s/$3H!#M4%3H!#M4D!w34!#w$&!ux'!#M1~!#M17!#IS,[!s/'T!#L<0!'L<%2S8DQ7UO3S8EO3S8F!#Ii&8G!sq&8G!#IW-!#\T'!#H18!#HT6g!#IA'7c!#H@/8H!#I]$dO4S8IO4S8J!#H@A!#ECc11Q1K!um%KQ7wO3S8L!#E=S8K!#@#,M!#;mB!#@I[!#^GB!#=V'!#JN-2!z+$oO3S8NO3S8O!#>p/S8PO7S8Q!t`Z!#@-B!vj&!t<,RO7S8S!#@4e7nQ3~O3!wD$N!t,+T!#F}b6SQ7n!su+U!#@^9!#@V@!#@N$!#@F$!#@>$!#@6$!#@-$!#?~D88f4O2Q!#?Y$VQ1Xf6!s=$9!#>+'W!#<|+!s6$!s3%gf2Q1if4!#=K%S8Y!&5Z$8Z!#>2$9!sL&6!#@I%[!sE&\!#@O,!#>8&6!#?|%]O2S8^!t:&!t_$_Q1XQ8_Q1^f6!#>>P!#=~Z!#=u:!#:F+>!#=v<=!#9b]!#=ve[!#=vEf!#=vAg!#=v0oQ5y!#cx&!&<7-!#aM,8`!yd,!$W\-5jO2S8af0!x`'!sh6c!$nz$hO2S8bQ4g!$_|'!#>C`!#:3A!#\W$dO2S8c!#:>+8DO3S8d!#9x'e!#9x&!s/=!sy,`!#;73S!#:v%fO3S8g!s|&!s^38cQ8f!t@+h!s}?8dO3S8i!so18h!#^=B!#;S/8Hf2!#;{4!sG%f!#\n0!#<7$dO4!#;Z~Q1TQ1!+VX%2S8j!#9B/18O2S8k!#9E%lO3S8mQ!#r^/8n!#:AJsO3S8oQ6SQ8j!sd+p!#QxD!#\LcWO2S8q!#>&%r!u52s!#:nA!u#%q!#SvK!t|W!tc%!v4+!sSBm!t`R!#APO!xt&t!#<Z+!#Xi&S8u!#<Ze8t!su+v!su,!xP]{!#ak%5jO2O3S8wQ6S!sB&8jQ8tO3S8x!#C_H!s[%x!up+!t024[O2S8yO3S8z!u:+{O7!#>cbQ!#>Q71gf1Q8<O2S8|!#7d+f0!#Vo%}f!wm$~O2!sV,5!#=|$90f!%#r&gf1!sV$f!%]k$!#?S%[f3!sF+3Q1if5!#>9$91O2S92f6!#UW$^Q8_!t'/5jO2Q1gf6f7O2S9!sj+Q93!#?'%gf5!#;F$2S94!#>cE!#>]=f0!#>B7m!#Mx-!#;'&f;f<f=p+03cp+03dO:!#>@]!#P|&1gQ8`!$Co$95g02a0S96Q8`O1S97O6!#<Y+!$=Y%]O2S98!#<^$99!s?-mO2S9:!sp&;!vS,:!#<`$9<!s4$8!yu%9=O2!#>N5o!#>N0rQ5x!#=1e!$+c2!#9z%ef1!#N_,9>!#9r|8jQ7w!|z%!$8U+!#8`0!#6KV!~a2yO3!~^Oj!#3W&pO2S9?!#5[%!~P'O7!~EI!~&5!}R%@!~&$!}n1!#C+%9A!#IG$!|P%!sB&2!tV$!sL%!y8%B!#HN/!|Q+!|?'!{z'<O3!{lf!tr%!{60XO2S9C!t[&D!{6,C!vP&EQ!{':r!{'1sQ5w!#FS%!#F;0!u>$!sr%F!#5P&8bQ4d!#En~7MQ8g!#D0$9G!s:-i!s:&H!s:&!s/,G!s/4!sJ8!#DGR!}0+!#Y9+hf3!#DC-!}Fw!#?:$!#XPPj!#AI~!#De,wO3S9I!tnT!#Ci+9J!tqy!tc%!#C<+8n!t6E!#AzD!#AMj9?O3S9K!tq$!#A7'!#@>|8|!#pX&8!%m>$!#57&9@!#p>&89!s?01gf2!#p1$3O2S9L!sS$2f2!#?d9pO2Q93O2Q!#?Ad!%+s,!#?F=p,1S!#?Aw95Q!#?%,9EQ!#>U&9<Q9D!#6:7s!#6:0!$jw'!#ld/gQ3hQ52Q52f3!$Uc&2!wk$!#W%$Z!$:qrb!$N+/9M!#lUj52!#lO'!s1$!$LP02O2S9NQ1^!sN'S9OO2Q1XQ!s<,6O2S9P!#lH$9NQ9O!s+$PQ6B!s/$N!#lH%9N!$L:E2Q52!$L:&2!#l6yQ!$HR?!#4c;C!#c4/!$F,G!$E{'eO2S9QO2Q!$E_4b!$E_/9Rp+03g!$E_Z!s+$!#_>a7I!#_>Hu!#_>AvO4eg02aQ!|W%O2O6!s$7g02b2S9S!sb/!$uJ%VQ6!%\m$9TeQ9Tg02c?Q4|!t7,dQ6[!+xI$4|!}_$!s/%!$v3'!$vP'!$w''!$x-%Q!$xY+!$y<'!$ya'!$zL'!$zv'V!$vZ+!s$7S9Uf0O4Q!u;+dQ6[Q9UO4S9VeQ9Vg02dSS9WQ!%AK-gQ4QO2S9X!%J\=gQ4RO2S9YQ4TO3S9Z!sG6VO2S9[!+~;$9\!sG6YO2S9]!%B\1S9^!sQ52=O2S9_!sr&`!sG6GO2S9a!sr4bQ6OO2S9cO2S9dO2S9!{X$fO2fEQ9WQ9ZQ9ffA!s1$\Q9ef=!s1$^Q9df<!s1$`Q9cp+03a!s4$bQ6Op+03`Q1M!#`&$!s$%!t`,!vU$!$jF+g!$jFhdO1O!%,C?d!$jC4!sZ&!$j@F9gQ5XO2!xX19Y!u@&9gQ59Q5QO1S9h!sL4[!sL-]O2O1S9i!sG0]!sG-S!sG%j!sG0_Q!sX2aQ!sH$6OO!%IW'O2S9keQ9keg02dnQ9g!xg&FQ47!$A@$f<S9lO2S9mQ!%eC$9lQ1hQ5XO4Q2FQ!s=0WQ9h!s=54UQ5]!s=6XQ5S!sk6L!sT81S!sT&JQ9m!w?1S9nO3S9oeQ9oQ9!&nh$AQ1^p!%Gj0!s%~!s%N4OO1!s$AS9p!sIC!s$?S9qO1S9rO1S9sO2S9t!#=W$!#={'4SO2S9uQ1^Q4SQ!sJ%vO2S9w!sM&3]!v[$!|P&3iO2S9xO2S9y!sG'KQ1!%J=+!si&zO2S9{!t80!|v+e!tg%|O2S9}Q1^Q9|Q1JQ9pO1S9~O2S:0O2S:1!t-'!$+z0!t-$:2O2S:3!t-1f!t''2S:!%e;$!s8'!t,$qO1S:5O2S:6O2S:7!sc1b!tk0:8O2S:9Q1^Q:8!yL&9r!sA%:O2S:;O2S:<!#5O$:=O2S:>O2S:?O2S:@O2S:AO2S:BO2Q9WQ3AQ9tQ!$ro4!t:$O2S:CO1S:D!tY&2rQ:C!s>%E!#@~X!#{D%!#@uT!$%R<!$A>93O6S:FO7S:G!#AW+?!#L^GRS:H!#}=&XQ7Df!uh$IQ7F!#Jy3RS:Jf0Q3Cp,1Sp+01g!#Yig:DQ!w$~!w$P:F!#R_F!$'r+:KO7S:L!w:+!#l}@{!%L~+!|L%M!sn+N!wrI!wo+f1!#P6%0!$@'+S:!{l$P!$eK$!t0%Q!x35f0Q3A!x0pO4Q9WQ9wQ:B!s/$uQ9v!xD~!xDT!w\@!#oQ%MO2!#el0:F!#X&,!#rEDg02gJQ!#pL-1dO2O3S:R!#[|&!xPQQ1YQ4Mf0O2!#oC'ZQ2lf1!${Y$:S!#dB5!xJ$?!%oH&1k!}U~!}U~!}U]6{Q!$OQ9!s]@:RQ3}Q!}D+!}AWf0!$J>'^Q:!#=W$!we8!xD$!wh$O2!woq!}<&yQ:AQ9WQ3]Q9x!x'_Q:HQ!#8>$_!%S&'!+$`$!tze!tf`!yhX!yND6Q7o!~Z'!#7uN|!yLJQ!#],&f0Q!,]G$^f!%[i$!#W30!w2-3k!#W%_!y-1{Q:@!y-$KQ9z!y-iN!$9u++01S!#3t~!#3t~!#3tZ!$/O$!$_W-:!$B:+!#=hY8}!$@O&:UQ!#=T:K!w>u!y;%:1Q:?!yD$}Q:0!y;h1^!#K7'40!#I/$VQ1aO2Q:Vp+03i!yL~!yL~!yL@!%'7/!#DAL~O2!#9x[!%&[$^f1!sm$!#9p:1ZQ:V!wAq!yO&3Q:>Q9WQ3HQ:2!#3dhI!#nV++01W!y>~!y>K!$V:G!$Bz+SQ8FO!$x\':W!sP&!$Uz/!s/$!sA+!sJB!#|HA!$U_x!$Rk%!#z#'9JO7S:X!#w{CM!#ywv!$S2$!#Hs+!u0F!$Vv-:Y!u,D!$VvZ81Q8PO7S:Z!sgZ!#U099O6Q8RO7S:[!u2D!$U0C!$T[,:NO!$n7O!s+$!$T_Ai2T4__p!#vp$T!|?<!#{&'0Q1if2!$T9%!#|;,0!#;G$\Q4IQ!$lw$89!$lf%:]!#y;&!&LY$1YQ8Y!$=C$S:^Q1Xf8!t'&7!$>6$:_!$l@,!$m/&4Q8]!$lY/<!s?&8!$lY57!$9m$:`Q1if8!$>7$:a!#NQ&f8O2S:bQ1^f8!#Il0!s+M!#}Q=!#7d$!s+$S!s+$T!$UQ%H!$UTB40!$UT/f?f@p+0!#UL$Wp+01gp+03fp+03gO@!#6Zd!#8W%7Q:=!s/$4Q:6p+03\!#=3e!#6m<g02gm!s-%hV!sH$UO2Q7TO3Q8E!#6y'c!#6C&!s/\!$4CB!%-tBQ!%+AE!%&ZDz!#3bZ!%#4Bn!%Cd00Q19!ud$!#SN3!#3_:3!#@~T:5!#@~,!#43g!yC587Q8:Q8=!~w&^f4Q!&9X$!~g+1hO2Q9!&M=$f5!tc$!}fef0Q4Z!$w&H40!}T'fG!}G$O;!}Bl<Q6O!s/$9Q:;!#IDkb!#ID0dQ1eO2Q:dp+03h!#ID~!#ID~!#ID>B!#IDV::!#ID]9Q!#ID&::!#ID@d!wAqO4!#~&1!#~-'!#qW%g02i?S:e!#~0%h!#~0_9|Q!#}|=e!s6+:8!#}pH:fQ5PO2S:g!#_n%gQ9s!#=y%!#si+:eQ:fQ5QO2S:!&_P%:h!sO>RO2S:i!sO&iQ3i!sO;\O2S:!%i,%:j!sx>^O2S:k!sO&k!#O_$!sO8bO2S:l!sO&l!sx>cO2S:m!sO&m!#6Y$!sO8tO2S:!&7G%:n!zd%2!$#c1O2O2S:oeQ:oeg02jIQ:fQ!$#b$3lQ1TO2S:pQ4:!%[E%5PQ9sO4S:qQ2FQ!s@0Q!s@&r!s@4RQ3iO4S:s!s@4\!sZ&t!s@4^Q9~O4S:u!s@4b!sZ&v!s@4cQ:!y0$w!s@4tQ::O4S:xQ2JQ:pO1S:y!yu3S:zO2S:{eQ:{Q1MQ6OeQ6Oeg02kX!{h&i!$-rhfO!$-rAf!$-r4!sZ&!|$FQ:yO2S:|eQ:|Q9Wg02lgS:!$7#&h!uA&j!uAig!uACg!uA5g!uALS:~Q4:g02n5S;0Q2DQ5qQ2LO4S;1O4S;!{\$!uQ-!sU$Q!sP&k!sP&3O4S;4!sP?n!sP&5O4S;6!sP?!&2&$bQ4_O3S;7Q42O4S;8O4S;9!s^B!&3+$!&I;%3S;:!sc&;O4S;<!scE!&Si&WO3S;=!sc&>O4S;?!scE!&T#$!-<U';@O3S;A!sk&BO4S;C!skD;@Q1UO3S;D!s^&EO4S;F!tKEUQ3^O3S;G!s^&HO4S;I!s^D!&Am$3S;J!s^&KO4S;L!s^EiQ4BO3S;M!s^&NO4S;O!s^D!&q0$3S;P!s^&QO4S;R!$,E$;SO2S;TO2S;UO2S;VO2S;WO2S;XO2S;YO2S;ZO2S;[O2S;\!$,Y$!#73$4dO!$L,$F!#As$!$,i4!+JA%S;]O1S;!%#C%Q2rQ;]!s>%_!#AV~!#AV5!$,/,!#{SD!$a4,!$,YH;`!tg&:!#Ur$ZQ9B!#A/6S;a!$,W/!x{$b!#A-dQ;^Q!vqE!#G7,!v}-!vq]!$+fI!$W9$!%k4'!#D}O:P!#LX%1!$dE%e!#~u:A!vr0c!vre!#Dg%!x<$!$d;$:~!$d;$;d!$f1/Q;d!tk,O2eg02oAS;e!sV$qO2eQ2Dp-0Q4=!}S&;1O3g030LS;f!}t05!sG-S;gO4Q!sl%;gO2n010!s#$20101eQ;2eQ9WQ;4Q;\!}P-g!td%8a!}P%!y-H!#MK9;`Q!zm%!#u~0U!#M:g!zo~!zo=T!zoI!$mf%!zoYUQ1YQ9A!zh>K!vmu!zj9]O2S;h!zj2h!$w}%!zj%!yw&5k!ze73O3Q!z`;3O3S;i!z`,i!z`64!z`%6Q;[!%4;;g!#8]$j!sD$!$WS$Y!%3{8h!sP%k!$yq%!%9L%0124!{e,;jO2S;l!ub'j!sR,S;m!{s_!#Z:2!#`T'8F!#`2$;n!s:&;n!#_T-S;o!$vl6!%Fi/!%27/4Q7cO4f4!sC'df4!%i4/!s40S;p!{ZC!#o-E!%aFf!#nd'S;q!#`sZ!$Cd;6O6O7S;r!tvc!%3N/;s!#>ON!$k''8jO3S;!%-Q';u!#a2a!#a+34IQ!$j8$!%\/$LO!$j?%S;vQ!%[+$4O2S;wQ;w!~R+f3O2f7O2S;x!s7&5O2S;y!~p+f5f6O2S;z!#aT_R!#zu$!#k|0fp+042!#kr-Af[f\p+01Yp+03iO:S;{!#59dS;|!#9'a!%RYHS!#k?,;}!~3'}!~31~!~378IO4S<0!}He!#wkD!#wLD!#vmD!#jp@!%%Q'!%MW3<1!|GI!si%;!%8f+!&0>+<2!#w]n!s+$!#wU<8VQ8W!#j_$8ZO2S<3!#vI$8\O2S<4Q!%L%%gQ;z!#8}+!#jbd!s+$!#uJR!|V1p+01U!|W'1i!#;K$=S<5!|\eO4!#;g&!v1$6Q96Q;jO1S<7!'wf$!#?22mO2S<8!sU&9O2S<!#z'%Q<8!#<T,<;!#?;,n!#?;65!#?;=5O3S<<!#?;'<<!#?;56!#?;$9Q;ZQ9!%RC+Q4c!#@r$4`!#>Z%!sA&!#X%$2S<=Q!'JG%31VS<>!tP+1OQ4cO1S<?!$n&$42O3S<@!#GcJ!#3u8Q1!$XFp:K!#l3,!%td]!%@/1bO2S<AO3S<B!}R+C!~5G!si,!vz$D!~@2!$D=IXQ7DQ:O!wr+!#:J$1!tf&EO2S<F!#;Q%1!t8$!%VK2!$D`%!#O_&!$D\eQ9WQ<=Q<@!x,4!&[X1!vDA<AQ6SQ<D!$1_&!v&:Q<=!&Z,&g032VS<G!#c[+cQ3h!#F2e!#Xz_<C!#LlPIQ<!$^v5Q!#X2~!#X2~!#X2K!{|%<B!%{]$<H!#X@dQ<E!#:,5!vq-!#X1eQ3eg033kS<I!%lJ&!'T+%!':_,hO2S<J!&}~+<IQ2rQ1Yg034ES<K!s`+!''P-!'T0i4lQ6S!'S}E<Jf!&~5+1!'SC&4c!'S<-1gQ4cQ70O2S<LO!'LP%6f1g034gS<M!s[->Q1<f1O2S<NO2S<OQ1^Q<NQ<LO2S<P!#4]$!s<+!s~%1h!#t#%<QQ6AQ<OQ<P!sJ4!%,@,hO1S<RO2S<SO2Q6CQ<OO1!%,n@<NQ<N!%,n%!tg%TQ<LQ<S!&R79g!&R7Eg!sS&!&mD5g!&mD9<U!vB$c!'5C&cO2S<VQ70Q<RQ78!&lJ$f0O4Q<Q!#g@5!,-:%S<WO1S<!#8E&2rQ<W!s>%Y!#]EY!#IE%!z,2!%KTD!#<<V<BQ!%YuMjQ3}Q<H!#;b'!#=_`{!#Q~0<Z!tLG9I!#=0K!s+$!%KU&!#=-%gf0!#='%[!$ed$^f1Q1gQ<[!{_+!sQ%f1!$?}$^f2Q9@O!%K?9!|p&=O2S<\!%;|$!#^Dfi2U3Hx!~g%U!zt&!'^S%O8!$+82Q!#f7$!uL%]O!#fJ,!#?O,!~G$!#Dg%Q!#Db0<]O1g035NS<^Q2lQ4_!&'0%!#Dq%!#_E%!#Fh/;7O4!#G848!#G8=8O3S<_!#G8+_!#G859!#G8$<Q;Y!#_M%!#_5'!#_8-;k!'Ag,<!#GL1!#wo,2S<a!uh3iQ1Of0O1Q!ub%!#8j'ZO2O1S<b!uj-!w6$!#_y$XQ!#_q/!t-,c!v}/a!v}8;jO!+b2'!#Hc'd!#Hc`!#UWHQQ7W!#UW&<!%mI4!&OB'RQ8EO3S<!%lw'<g!sS&!s/+7MQ7\!sC&!%m<&!s/,!sU4!t<+!tE6`!#W=,<i!u'7!s/%^!td&j!%n00!tM5!sb,!&O|,<fO3!s_2i!tb-!$D48!s$3S<k!#6}'!#X]D!$SQf!$R6D!#ckD!#c>D!#Z5D!&%ZD!&$fD!#YU,!tx;s!#97B;u!#Z9I4lO3S<l!#Z<1m!$Eh-!#ZHo!}78:\Q:]Q:^Q8>!s%$?Q!%~|%YQ1gf6Q:aO2S<n!$g?&<o!&?C-:!$Qh-S<p!s=&9!&$4':!&$y&<qQ8A!#Pw/:f;O2S<r!#8K'<r!#4T-s!#P|2!s+Y!#[pIf!&$aF!#[g0@fAfB!#eC&!#[o2!#eR$AS<t!#<GdQ9WQ<aQ<d!#ID`!#W&$4l!#IDCa!#ID&Q!#Rn,;j!#K0'!#g1y!#fU,!#fE~!#fEp!#36,<m!#e,~!#e,7<3Q!#dq2!|O,u!#dyuQ!#d+fQ3eQ!#RQ,!&?}'!#RV/!u>,v!#R[4Q!#RV8!s95!#R`h!|BF!'W2,S<w!#Rc+;k!#Rc1;kQ2r!uj+1S<x!#I7$p+032f1Q!#Rh'!#|q4i!v-%y!#Q5%z!#R<+<yQ<xO2S<{O2S<|!#Ca%!sG1!vp-}!#78$~Q6AQ<zQ<|!sR4!#QZ,!s]&1S=0O2S=1!#S6%zO!#S6G<TQ<{Q=1!#S'_<U!uX$y!#T+&yO2Q<xQ=0!&~DQ!y67S=2!#S:-~Q<XQ!#Rca!s%/!#Ct'<j!#Dl$=3!#D028cQ7V!#E3&=4!sE&!s/,3!s/4!sJ~!#E<K=5!#w'2!s+/cf6!%p$,2!$&J76!&kc%6O2O4f6!&5i+6!&5i7S=6!#VJv!$#A+kO3S=7!#VXS!sg%=7!#CT$=8!#Vf4!#G;:!%pt_m!tP$t!&7O$=9O3S=:Q!&m0+JO2S=;!u=H!u7&;!&7W$=<Q!$u:-!&5V~!tnJ!t`%!&78d!&8HB!v^%!&6fp8k!#|n'=9!ud'!s}_!$/n%k!sr3!{a:!#]5H=:!#]5,!s$'S==!#@VZi2V4__x6!s4$!$o~$!s%2!#]n'f3O2S=>!#]m/=>!#:K,=?O2!&4y+|!&dS$!#Ka%3L!%E5$!&5A-!,sc%:_!&5,%!$x='7!%tj'Q!%tg$7!#XR$YQ:`!$w7$:b!#_+%6!sl%^f7Q<n!#KJDS=@!#B+KV!%t|,!$18,5O!%u2-<!/6r+f;fCfDfEp+03kp+03lO<S=!&cY^!#Bc%!s+$!#`58<6Q!$#n'XQ!$#P/!w],B!#\3D<9O1Q!#]4/!#_x3:!#_x6;!#_x=;O3S=C!#_x'=C!#_x5<!#_x$?Q;X!$$2/<c!#Py';j!'WO$=D!#_o1!#EU&!sC$E!uM9c!#^Z4=F!#^Zv!#Zh~!#Zh~!#Zh~!#Zh~!#Zh3!#71E<!&GU'=G!#[=I65O3S=!#zC1!#[:~!#[:E<oQ<pQ!#ZC1<s!#Z:/!{z$I!#Z5~!#Z53Q!#Y6j=EQ=F!#Orf!'l5D=E!#Y66<c!#Y6+!$L7l!$Kf,!$Jk~!$Jk+!~<E!$I_D!}--=G!{Sb!$HO3;vQ!$H+$;xQ!$Gi'<u!$G``Q!$G%f!#^s~!#^s~!#^s~!#60F<lQ4l!$:@2!#5ynB!#_PT<u!#AB+!#_M~!#_M_!#\v-<`!#\v1<`Q!#\i;<}!#\Q$=J!#[\,}!#\Q$=KO2S=L!#Ah$!sG2!v1+O2O2S=MQ6AQ=JQ=L!sO3!#\9$N!#\9$=JO!#\9J=KQ=N!#\9c}Q<}!#\9&}!#\9'!#[N/=M!#[Nq!#X},!#Wnx=8!#W`Z8!|m$!#RT4!#Of\!s+$!#O^<=?!#OU0?!yO1Q!#MeNQ!#Lz~!$-11=B!#AE+8!#AE%O!#J^,!#JN9=B!$'@+W!ua-!$-%?=!#M/6>!#M/=>O3S=P!#M/+P!#M/5?!#M/$CQ;W!#M//=D!#M/-;@O2S=Q!#M/1W!s>&R!uZ9D!#M&5S!#M&~!#M&~!#M&~!#M&~!#M&~!#M&N=!$;s&S=T!#M&I!$QE$!yy%UO3S=V!#M5~!#M5h=I!#M5-!u2%W!#M5~!#M5}RQ=S!$#Ea5!xi$U!#M5CR!#M56=D!#M5~!#M5~!#M5~=TO!#M5~!#M5&!#~y%WO2S=X!#M@~!#M@~!#M@~!#M@~!#M@m=H!#M@~!#M@X=X!#M@~!#M@u!$H:%!{s$Y!#MK1=YQ!$'6><y!s^&Z!#MV%[!#Ld+=Z!#MV%\O2S=]!#D`%!sG1!#MV1^Q6AQ=[Q=]!sO3!#MV$_!#MV%[O!#MVK\Q=_!#MVb=ZQ=Z!#MV%=Z!#MV9^!#MV~!#MVv!#}]'!#et$`!#MdZ`!#Md~!#Md6!#v/%!z6$a!#Mo0a!#Mo~!#MonO!#Mo-!#B#$b!#Mo-!#K;9O!#Mo';@!ux$!#Mj@A!#Mj6B!#Mj=BO3S=c!#Mj+c!#Mj5C!#Mj$FQ;V!#Mj0Q!#Mj-1UO2S=d!#Mj0!%KF$2S=e!uU9Q!#Mj5f!#Mj~!#Mj~!#Mj~!#Mj~!#Mj~!#MjOV!#Mj'g!#MjI!$29$h!#M_~!#M_iW!#M_-!{z%i!#M_~!#M_}eQ=f!#M_`=U!wx$o!#M_Ce!#M_7Q!#M_~!#M_~!#M_~=gO!#M_~!#M_0!#:_$j!#M_~!#M_~!#M_~!#M_~!#M_nV!#M_~!#M_Yj!#M_~!#M_{!{s%!$Q|2=k!#M_B!s^%l!#M_%m!#Lm,l!#M_%nO2S=o!#DP%!sG1!#M_1pQ6AQ=mQ=o!sO3!#M_$q!#M_%mO!#M_KnQ=q!#M_clQ=!+jX&=l!#M_9p!#M_~!#M_~Q!#fF$r!#M_Zr!#M_~!#M_<!z6%s!#M_0s!#M_~!#M_nb!#M_-!#B#$t!#M_-!#K09b!#tP+U!ux$!#M_@D!#M_6E!#M_=EO3S=u!#M_+u!#M_5F!#M_$IQ;U!#M_0d!#M_-3^O2S=v!#tK1U!s>&w!uU9d!#M_5x!#M_~!#M_~!#M_~!#M_~!#M_~!#M_Oh!#M_'y!#M_I4mO3S=z!#M_~!#M_ii!#M_-!{z%{!#M_~!#M_}wQ=x!#M_`7oQ6SQ!,J&D=w!#M_7d!#M_~!#M_~!#M_~=yO!#M_~!#M_0!#:_$|!#M_~!#M_~!#M_~!#M_~!#M_nh!#M_~!#M_Y|!#t@~!#t@|!{s$}!#M_2}!#t@C!s^$~!#M_$>0!#Lm,~!#M_$>1O2S>!#B+%!sG2!#M_0>3Q6AQ>0Q>2!sO3=0O2S>4!#M_$>0O!#M_J>1Q>4!#M_c~Q=~!#M_&~!#M_8>3!#M_~!#M_~!#fF$>5!#M_Y>5!#t@~!#t@=UO2S>6!#M_/>6!#M_~!#M_nt!#M_-3^O2S>7!#M_-!#K09t!#M_'3^!%9p$!#M_?G!#M_6H!#M_=HO3S>8!#M_'>8!#M_5I!#M_$LQ;T!#M_0v!#M_/iO2S>9!#M_0!,Z7&>:!uU9v!#M_4>;!#M_~!#M_~!#M_~!#M_~!#M_~!#M_O!+-T'><!#M_I3|O3S>=!#M_~!#M_i{!#M_/!{z$>!#M_~!#M_|>:Q>;!$i0amQ6S!,dmE>:!#M_7v!#M_~!#M_~!#M_~><O!#M_~!#M_0!#:_$?!#M_~!#M_~!#M_~!#M_~!#M_nz!#M_~!#M_X>?!#M_~!#M_{!{s%@!#M_1>@!#M_B!s^%A!#M_%B!#Lm+>A!#M_%CO2S>D!#M_%!sG1!#M_1EQ6AQ>BQ>D!sO3!#M_$F!#M_%BO!#M_KCQ>F!#M_b>AQ>A!#M_%>A!#M_9E!#M_~!#M_~!#fF$>G!#M_ZG!#M_~!#M_<!z6%H!#M_0H!#M_~!#M_m>7!#M_/iO2S>I!#K;,!#K09>7!#M_+i!ux$!#M_@J!#M_6K!#M_=KO3S>J!#M_+J!#M_5L!#M_$OQ;S!#M_/>9!#M_-4BO2S>K!#M_1i!s>&L!uU99!#M_5M!#M_~!#M_~!#M_~!#M_~!#M_~!#M_N>=!#M_'N!#t@JDO3S>O!#M_~!#M_h>>!#M_-!{z%P!#M_~!#M_}LQ>M!#M_`3|Q6SQ4!&=nC>L!#M_6>9!#M_~!#M_~!#M_~>NO!#M_~!#M_1iO2S>Q!#M_~!#M_~!#M_~!#M_~!#M_m>=!#M_~!#M_YQ!#M_~!#M_|!{s$R!#M_2R!#M_C!s^$S!#M_%T!#Lm,S!#M_%UO2S>V!#DP%!sG1!#M_1WQ6AQ>TQ>V!sO3!#M_$X!#M_%!y%$!#M_HUQ>X!#M_cSQ>S!#M_&S!#M_9W!#M_~!#M_~!#fF%Y!#M_ZY!#M_~!#M_=!z6$Z!#M_0Z!#M_~!#M_n!%+[,8!#B#%[!#M_-!#K09I!#M_'4B!'B\$!#M_?M!#M_6N!#M_=NO3S>\!#M_+\!#M_5O!#M_$R!'Mg%!uJ,KO2Q;m!#ML'!-}A&>]!uB9K!#ML5^!#ML~!#ML~!#ML~!#ML~!#ML~!#MLOO!#ML'_Q<2!#Ll~!#Ll\P!#Ll-!'#`/!#=wA!#>=g!#Lil]Q>^!#sJaDQ!&Z&G>]!#Li7K!#Li~!#Li~!#Li~>_O!#Li~!#Li0!#9i$`!#Li~!#Li~!#Li~!#Li~!#LinO!#Li~!#LiY`!#Li~!#Li{!{s%a!#Li2a!#LiB!s^%b!#Li%c!#Kw,b!#Li%dO2S>e!#CZ%!sG1!#Li1fQ6AQ>cQ>e!sO3!#Li$g!#Li%cO!#LiKdQ>g!#LicbQ>b!#Li&b!#Li9f!#sJ~!#sJ~!#eP%h!#LiZh!#Li~!#Li<!z6%i!#Li0i!#Li~!#Lin[O2Q<;!{z&!#J:9[!$hQ+h!ue$!#LV@P!#LV6Q!#LV=QO3S>j!#LV+j!#LV5Re!'ln5!s$'g035n!t&/!'g:$!t,$O2S>kQ;1Q2FQ>kQ;3!s/'5!s/'8!s/';!s/'>!s/'B!s/'E!s/'H!s/'K!s/'N!s/'QQ2JQ>k!&AW<S>lO4S>meQ>mg037=p,2fxQ1mg038OS>nQ2^!s%~!s%~!s%^5tO1S>oO1!s$~!s$fS>pQ2FQ2DQ42!s/&2L!s/-JQ2D!xh'S>qQ2FQ1?Q9lO1Q6]Q9lQ5Y!&f8$!s<2_!s<8d!s<8f!s<8uO!-y?$!s<%!z</S>rQ9nQ:zQ>lp+03kQ!'j_ahO!'j_AhO!'j_3!sZ&!'j_8S>sQ5!'j`%Q24!/??%iQ26g039^Q5TQ28O1S>tQ2F!ud$9!#Kp$!s4&TQ2@!s4+9h!sK,3a!sK,9Q!-|s&!s4&c!s40d!s40g!s4,X!s/']!s/2g03:mS>uQ5!%xy$pO1S>vO2S>w!sP'lQ5mQ5TQ4BO1S>x!x#%!x2$!sH-dQ5TQ1!'R\$>y!tS,5?!ta/5@!s40A!s40B!s40C!s40D!s40E!s4,S!s=-G!sK0H!s40I!s40J!s40K!s40L!s40M!s40N!s40OO!x{$!zi$3!s$aS>zQ2Fg03<;S>{g03=GS>|!'j<%2!#R1%>w!+x&$>{Q>|!-|w+>y!s=0mQ3i!sY,!xG$4[O2!sa8!x$%>x!sE2mQ3^!si21h!si@5TQ!&ZV$!sn21U!sn+5u!sfB^!sf6;@!tV0_Q>v!tVAU!tQ5W!si2!v+B5TQ;@!uA7!#A;$!ss2!v6CY!sn5Z!v1,_!tVA!#BV&!t[&JQ>{!&WYE>}Q>oQ!'|x$!'~m'!'~\'!'~K'!'~:'!'~%'!'}p'!'}_':xQ!'}h12_Q::!u+%!s=0!uH&!sB8c!s=83a!s=9b!s=9!sk:d!s=9g!s=9h!s=84n!s=85:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=%!+,k4!s$cQ2FQ;0Q5q!s/'k!s/'n!s/&;7!s/':!s/'=!s/'A!s/'D!s/'G!s/'J!s/'M!s/'PQ2JQ;0!~x7S>~!t],!#Jd$;0O2S?0Q!'|s$!tq%5n!v9%!s=0kQ5q!s=9!sT$JQ?!tA+Q>!#Km&!s%%9lQ1TO2S?1Q3lO2S?2Q9!s-$3Q4:Q!s4$!s/$1Q3!s/$!sV$!/64$O4!'R>$!#8|&!sYBX!sY/f!sYKb!sY+d!sYH]Q4e!sY+_!t4K_O4Q3bO4Q5Y!vO&3!wj09S?4Q9UQ3nQ47g03>SS?5Q3r!,A5$2S?6!t#$!s9+Q!sU$O4S?7O2Q1GQ?6g03?bQ1mQ>nQ>pQ42Q>qQ>rg03@iQ24!#GX%!'@j$>sO2Q>lO5Q!,B@&8Q?7O3dQ43g03B;S?8Q16f0O1Q1!091$1!,:^$6f2O1f1f0!,Eu'4>f3!/zc$>!3<i$O3S?9!#Um$!sI,!+{Z$!s/$0O2!sc&6f3O1!sA$!/^7%S?:Q?9!sB&4O1!t$$!sB&g03BY!/xM%3f0n20!#SR&12!s-%0i2W2b!#Uq$Wi2X2b!-F|$X!s+$<S?;Q!uM4?:pB112W!s+$X!s+$<S?<f0Q1<Q25Q1OQ24O1S?=!-:L&4!w7%!uM$!sK%!uO$Q1<Q?=O2O3dO4i2Y1!#Wc$Yf4f3!u+&L!/bg,Xg03C=S?>!+7q%l!+7qhi!#L8Bi!s6,b!sZ1!+7qF??g03DHQ?!v1$@!xt%XQ2C!#YW%!3D`$3ERg03F`Q9ng03GnO2Q?@O2O2Q2LO3S?AQ!,F]&!y,%S?B!,Fi%n!yV%!#\B,0!vI%I7S?C!#XX%jQ??Q?4O4!/fA4l!#N$%j!/fA%!s@%f0Q!,C&$!u5$JA!u5&DO2O1g03KIS?EQ??!s_$g03LV!sG&FO3!sn$!#[V$!#\b%2O!/k}-XQ!x0+m!x0ij!x0Cj!x05j!x0NGQ!w~0!wS+!wJ+o!wJ8Q!wE+kQ?G!wE:!1Wf%3k!wE:GQ!w;%Q?EQ?G!ss&!w+9!/kzI!0Tw%3!0Tw$S?H!/k}Z!0Tz'3!0TzN41!z~%IO!/l$M!yM1o!yMil!yMCl!yM5l!yMNJ!yM=!ut3!yD0mQ?J!yD/?H!y,5J!y,/J!s\&!y,3!vS/40!vS`6~!vG?m!s6+9M!v;JKQ?@f1!v;5!y=+2!|bBnQ?K!|b940!{H&n!|b11!v['K!v[/K!ss&!v[1!|ZI4!0Y/%4!0Y/$S?L!|ZZ4!0Y2'4!0Y2N45!|Z%M!|ZN!y#+2!y#`7H!y#?o!y#,R!y#HQ?@f3!x|51Hf!%3a$!uY3!xy/41!uH&3!uH`:V!uH>!+n#$!sN%d!{IJN!}{0L!zF+4!zF'N!zF/N!u@%!zF4!v/47!#se$!xn$6!|3A4!,\c%44!#60g41!#60A41!#603!sZ'!vPHO!~/:!#g4%42!~/15!vg'O!vg/O!sP%!vg0!~,J!0^`%4!0^`$S?P!~,[!0^c'4!0^cN4!0^cOf0!y039!y0-8!y0B5!y0&7!y0i4!y0C4!y054!y0NQ!|Z0P!xq+8!xq'Q!xq/Q!uX%!xq2!ut-6!ut&8!uti5!utC5!ut55!utNR!{~:8!zn&6!{~19!v3'R!v3/R!sP%!v3-!{|J!0a7%4!0a7$S?S!{|[!0a:'4!0a:N4=!{|R!xT+8!xT&:!xTi7!xTC7!xT57!xTL!{G0S!x:+<Q!,mS,4;!u@i8!u@C8!u@58!znNT!z6/T!yR%!z60!yy3<!yy&:!yy&U!uv+=Q1O!#xG$?Vg03M_S?WQ!s%O!s}%<?g03NgS?XQ3hQ1g!u^&9!'Oj-!#YZ$OQ!+Jw649!#\B$Y!'j,%Q?X!#k{'!vu+9O1O1S?Z!so$<?Q!t;7W!t60?Y!tM-!s{/g03OdS?[Q?Z!/Mo&hO2S?\!se&!t+9;@!t+4W!t|3!sz%4!soA!'_4$!so/!%s5$!so5!tk%>vO2S?]!sz@3^!tk4U!vi4b!vi1^!sv?i!sv3!%#g$!tr3^Q!vTB4B!so4i!so9!vTCh!so3!$58$!t`6!vI'!{w%S?_!$=5+!~`%!{h2!~`+<!~``?Z!~T?9!sN,^!~HJ`Q>t!~H+`!|z%>}!~H>!1q=%4!1q=$S?a!u^+>Q?VQ!~;V;!wT6:!~63S?b!~9<:!~9%c!+@F$?d!~<::!zQ%eO2S?f!xr8:!~?+S?g!xu,c!~B/S?h!x}3e!z_&S?i!s}<!~8%S?j!s}0!~;$S?k!sx5!zh%S?l!tw=!'jO$?m!sx/!~D%S?n!tr6!zq$S?o!sx<!~?%S?p!tr0!~B$S?q!~E8!vr&rO2S?s!t#=!~H$S?t!t#/!~K%S?u!ty3r!vm+v!sx<!~Q%S?w!sx0!~T$S?x!sx5!vm'y!vm=!~Z$S?z!sx/!~]%S?{!tr6!vm&|!|:+!#@n$ef0O1Q?_!0HP%?d!}U$!|T3>!|T&<!#D#0?!|QZ<!uK6;!#;a5!tj%!|&6;!x6%}!#5s9;!#;@4!}=5;!}=%~!#;X9!vV$}!#7r>;!#;H5~!#;H9}!#7r>;!#;H5~!#;H9}Q!#;==;!#;=5~!#;=>!vf%@0!sv?!#;=1~!#;=8@0!vIC!#;=2~!#;=8@0!vID!#;=1~!#;=8@0!#;=2pB!0PL%?cQ96Q?!1IN%!#;G$!#8g_bQ1O!sv$Q!#7Q'gO3Q?hQ!#6b'jO3Q?kQ!#5x'mO3Q?nQ!#56'pO3Q?qQ!#4E'tO3Q?uQ!#3['wO3Q?xQ!~q+zO3Q?{Q!~/-Q?;Q!#um'9Q?V!#ue&8!#ue29!#ue+VO!#ue$!#u`$!#U2&I!sM$8!4I8&<!sj$dO3Q?VO!-Hc$=Q?V!sQ$!#312@!#31%>!#<_$@1!vv+Af0!vuRW!so%!xu5=!#33-S@!x}/!~D2=!sH%3!#3O9=!{g%4O2O3S@5!t9;WO2S@6!t4-@3!tN/7!z;54!{u$S@8!t$%9!t$:;@O2S@:!t$2!t=$;!s{74!s{$<!s{%=!t};UO2S@>!s{1!t8%?!tx8]O2S@@!s{%A!s{:3^O2S@B!tx2!t8$C!#3d9!v{&D!t#%E!t#;iO2S@F!t#1!t<%G!t|5D!vv&H!s{%I!s{:4BO2S@J!s{2!t8$K!s{7!vv%L!s{%M!vv;hO2S@N!s{1!t8%O!tx8!vv$P!s{%Q!}\&i2Z1bpB012Zf1Q29f0!#42'!|T-!14]%4=!#<_0@!~7$!|RU!y@7<O!#QB8!|O2<!{I%R!|O:<!xR%SO!#7V8<!#<x4@R!#<`=@S!#9=><!#<`4@R!#<`8@S!#9=><!#<`4@R!#<`8@S!#<`><!#<`4@R!#<`>!vN&T!sv?i!sv3!#<`8T!vIC!#<`1@R!#<`9T!vIDh!so3!#<`8T!#<`2g03PAS@U!#a,FB!{Y&@!{Y&!#a&XA!#a&'?!#a&ND!#a&LfAQ@U!u>>!2@e%4?!}q1BQ!4QN'!uOX!2@v'4!4QLCB!0{K0fBQ!4Q;'!s>3?O2S@VQ2AO3!v701HfD!#lL,!2AdEQ@QQ9W!v,&!#>4-Q29Q!#5T'!uoV?!sd$!up$=O1O<S@W!us?AO5S@X!u^0A!-T,$@Y!-T,$@Z!sD3!u|$[!u|$S@\!y81O!uy&!3JG5S@]O2S@^O2S@_O2S@`O2f0Q9WQ@WQ@`g03P[S@a!1'YW!up&Mg03R3S@bQ!s%4!v/$Q@4O2S@cQ@8O2S@dQ@<O2S@eQ@@O2S@fQ@DO2S@gQ@HO2S@hQ@LO2S@iQ@NQ4cQ@OQ@P!s%$!tt`IQ@hQ@J!sx$KQ@L!s%$!sx`EQ@gQ@F!sx$GQ@H!s%$!sx`AQ@fQ@B!sx$CQ@D!s%$!sx`=Q@eQ@>!sx$?Q@@!s%$!sx`9Q@dQ@:!sx$;Q@<!s%$!sx`5Q@cQ@6!sx$7Q@8!s%$!sx^p+04>!z8&2!s|$3Q@4Q@4p!#U,$!#K:&@2O!-h<&@3!,Gs6!#DK$O2S@jO1S@k!$r3%2rQ@j!s>%l!$xU$g03SRS@m!#<1+?!#<1$n!#D8%o!sa&@nO!%5l$Z!s?&p!s4'[!sb,AO1O1!#;~%!~%+000S@qQ@m!#@e+@!t2%!#Y-$S@s!t2'r!t2,!s?$t!t2-!sb'B!t2%]!t25u!t20!tZ$S@v!#ES%w!t2'vO2Q6r!t#6C!t#$4!u36x!${s0M!#l/'@y!0A[,!1?i&!v?%!sh1z!0A[0h!06@3@{!sH&@p!#5Z,=S@|!$}3/!uW/H!uW%!#Y;$S@~!uW'}O2Q!wd0!sW'J!wd;A0!$~4;!uc%>vO2SA1!uc,>v!uc,]!st32!uc0>v!uc4A3!uc't!uc0A4Q!zH/O!uW$A5!x{%A6!tJ&A5O2Q!y10!sW'Q!y1;A7!t#0P!t#%8!y1%A9!t#'8!y13!sW'R!y1;A!1HD&!+hRT!%$M@!/p3$!+6n$j!&D;$A!+4h&SA<!%:tC?!%C3B!0:\H!tB+!%3{$!%%cF!v/&1Y!+gi$!|6$A=Q84O2SA>Q7FQ1XQ8X!+gV$8<O!%B74!%%>'f0!+Rk3RO1!{b$p+04IO4SA?!tP$!%%HX!-sw%i2[!0:R&!0I/$[i2\!s8'!t$%\i2]!s8'!0I1$]i2^!s8&1!%A2$^i2_!s8'!-{&$_i2`!s8'!,$6$`i2a!s8'!+it$ai2b!s8'!vx%!+{~$!%4u&!+q\%7!#XB&O2OHQ<V!+ft%@!-}Q,!#Jr'>!#O|%!wG&!#Y?'A@!#`3&Q@kQ!#8P&Q@oQ@qQ@sQ@uQ@wQ!#5D1@yQ@zQ@{Q!#482~Q!#3==A1QA2QA3QA4QA6QA7QA9Q!|;%!+}#=!%2'E6{Q65O3Q66!s7&!s=+4lO3SAA!s-&B!%F1A!zp%!v[/f0!vS'QA@!vT/CO3!zS%f0!zC,O1SA!yy%!z9`!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!y111fQ@cO1SAEg03TCSAFp!#F3+AGO6!y;:!#W'3>!u_%!&$,,!sK/f0O2SAI!yR~!yRL!#6g@!yU@<l!yJ,6{!s/&8j!yE&J!/CE+!#59M!vp,f0f!va$K!va0f0!,45$!yc-L!#LT%!#5:/!yk'!w9+O2SA!y2%!yt~!ytBAEQ!yZ5!/+I,k!#QS'4SAN!y+~!y+b!#;h9!#<2f!%X?EAA!%?UGAA!#<\`!#<G'!#Eb%gf2!z4/O!#C4$AO!#<_AQ!#<=f!s+$!z4c!#;=+8!#;=51gQAE!uW/PQ!#;M8;@O2SAQQ!#;A,!#5j4AQQ!#83$!#;a~!#;a~!#;a'=U!#;a-AB!#54%R!#;SV;@!#;S%C!w//S!#4l&Q!#;E~!#;EG!yA'1fQ@dO1SATQAFQ!#ZK&AU!#4j'!y42AH!#ra$AVQ!#:t,!y,6V!#;q/A!ya$W!#;M~!#;M~!#;M%=H!#;M5AJ!y?&X!#;M_AK!#EM-gQAL!yP/Y!#;@2Q!#;%~!#;%OATQ!yE1AN!#;=2!#P0%@!#6G%@!#;F1Z!#;F~!#;F~!#;F~Q6SQ!#HW+!#;F@B!#;FqQAO!z;/!0v:%A[!#;G~!#;Go!zR'!#;O+<!#;O9!1R3-A\Q!#;O81UO2SA]!#;O4!#5s-A]!#;O-!#5h5]Q!#8O$!#;o~!#;o~!#;o'7o!#;o/R!#5V%^!#PDWU!#;o%!&-f,SA_!#;o~!#;oX!yi'1fQ@eO1SA`QAFQ!#o<&Aa!#5X+!y\1AH!#A~%b!#;w4!yU0bQ!#;f,!yU6b!#<?0CO2SAc!#<?~!#<?~!#<?&V!#<?6X!yg&d!#<?b!#Bd%!#<?%!$Uv,SAe!#<?~!#<?hA`Q!ym1!#<G'APQAZ!#<S9C!#7S%C!#<S1f!#<S~!#<S~!#<S~Q6SQ!#IW+!#<S@R!#<Ss[!zO/!-PQ%Ag!#<S~!#<Sw!zf'!#<[+@!#<[9!%uP,SAh!}d0!#<[+3^O2SAi!#<[5!#6W,Ai!#<[4!#6L/i!#<[-!#6L5iQ!#9[$!#<{~!#<{~!#<{'4m!#<{/^!#6:%j!#<{V3^!#<{%_!wo/k!#<{~!#<{`!z9'1fQ@fO1SAlQAFQ!$,9&Am!#6<+!z+1AH!#CZ%n!#='5!y}/n!#='4!y}0nQ!#<r,!y}6n!#=K0SO2SAo!#=K~!#=K~!#=K&h!#=K6d!z7&p!#RdcU!#=K-e!zH/q!#=K~!#=KpAlQ!z=1!#=S+\!#=S+APQAf!#=_9S!#8_%S!#=_1r!#=_~!#=_~!#=_~Q6SQ!#KG+!#=_@^!#=_sg!zc/s!w~&s!#=_~!#=_~!zz+!#=g+D!#=g9!'rV,SAt!~$0!#=g,iO2SAu!#=g5!#7;,Au!#=g5\!sF1S!#70>u!#=g-!#705uQ!#:g$!#>/~!#>/~!#>/'3|!#>//!#w'&v!#>/Wi!#>/%!,hy-Aw!#>/~!#>/h!za'1fQ@gO1SAxQAFQ!$DB&Ay!#6x+!zT1AH!#E6%z!#>75!zM/z!#>75\!sF1c!zM?zQ!#=~,!zM6z!#>W0_O2SA{!#>W~!#>W~!#>W&z!#>W6p!z_&|!#>Wb!#Et%!#>W%q!zp/}!#>W~!#>WxAxQ!ze1!#>_+h!#>_,\!#>_+APQAr!#>k9_!#9k%_!#>k1~!#>k~!#>k~!#>k~Q6SQA!&?pHAj!#>ks!+$h,SB0!w~%B0!#>k~!#>k~!#>k'!{6'!#>s+H!#>s9x!uw/!1NV-!#>s-4BO2SB2!#>s5!#7w,B2!#>s5h!sF1S!#7l=B2!#>s4!#7l-B2!#>s-!#7l4B2Q!#;s$!#?;~!#?;~!#?;'4D!#?;/v!#7Z$B3!#?;V4B!#?;%w!xW/4!#?;~!#?;p!{1'1fQ@hO1SB5QAFQ!$\W&B6!#7\'!z|2AH!#Fj$B7!#?C5!zu/7!#?C5h!sF1c!zu?7!#?C4!zu07Q!#?2,!zu67!#?c0kO2SB8!#?c~!#?c~!#?c%>=!#?c6|!{/&9!#?cci!#?c-!,5O,SB:!#?c~!#?c~6QB5Q!{51!#?k+t!#?k,h!#?k,\!#?k+APQA~!yv1!#?w'!/8|%Ak!#?w0B;!#?w~!#?w~!#?w~Q6SQ!#O#+!#?w@v!#?wrB!$Q\-B<!#?w%<!#?w~!#?w~!#?w3!{J'!#@#+L!#@#8B5!v#/!2x/$!#@#41hO2SB>!#@#4!#8[-B>!#@#5t!sF1S!#8P>>!#@#5\!sF1k!#8P>>!#@#-!#8P5>Q!#=#$!#@G~!#@G~82!#8<+B3!&aX-!#@9JA=!xb$4!xb,!#@/~!#@/x!{A'1fQ@iO1SB?QAFQ!$u`&B@!#8$+!{41AH!#H-%A!#@74!{,0A!#@75t!sF1c!{,?A!#@75\!sF1{!{,?AQ!#?~,!{,6A!#@W0w!x3%!#@T~!#@T~!&sw$!#@T4B9!{G%!#@Qa!#Hf%!#@Q$B:!{_-!#@N~!#@N~!#@N'B?Q!{T1!#@V'B1!#@V,t!#@V,h!#@V,\!#@V+APQB;!z%1!#@b'w!#@b%w!#@b/!#@_~!#@_~!#@_~Q6SQ!#PK+!sS@B3!#@_s<!#=^-B!#@_%B!#@_~!#@_~!#@_;!{['!#@g+P!#@g+!%3OV@bQ@iQ@PO2O<eQ@WeQ9WQ@XQ@_g03Ul!%3Z7p+04@fAQ2Kp+04;f9Q43O:!s_$ZQ@^!|X$!0`X%4@!%6j%=Q1GQ1=f0Q1Q!#7V%Zp+04:Q@Yf9Q2=Q3n!&B,$Q2=Q2K!uI$2O6!s|$\Q@]g03WAQ1=Q@!0]6&!%eg$@!%eg_@4!%eg>=!sN,DQ!%egFg03W_Q>zQ2?!u5$1Q1OQ2@O1SBCf=Q2?O!1[H$=QBC!uT$!v3$Q@[QBC!%PW'BC!vM/2A!vM'!%R--BCQ2!'sI&2@O!%R-0BC!%R-'2AO!%R-/@Vf0O6i2c1!&z7$c!%8'$f;f1g03Xif1Q2KQ2KQ43f0O5O2i2d2Hr!tO$d!s+$0!&wV0i2e3Hms!ss$e!t3%!s2%i2f4__r!-og$f!sa$ei2g4Hinv!s4$!-i1%n211100001012!s/$0!%$D$Yi2h3Hf!tJ%h!sSEi2H!'00$i!sRC!s+$!3G;%n20!sL-123000i2j1!uB%ji2k4Hsok!s4$ki2l3Hf!}x%li2m3Hv!s3%mi2n5Hpin!v#%ni2o4Hsc!$z3$oi2p4Hsc!$zS$pi2q3A5!#53$qi2r3A1!s3%ri2s3A1!#5S$si2t3Z!s@&ti2u3Z9!s3%ui2v3C!s@&vi2w3C4!t%%wi2x3C4!#4|$x!s+%i2y4Wlb!tf%yi2z3P2!u}%zi2{2P!'#6${!v'+0!v};|2P!#;C$|!vW7!sR1}2P8!s2$}!sR?2!sR$~3FR!#6N$~i303PzfpB2130i313Pza!s3$1i323Pin!s3$2i335Pstrm!s5$3i342PS!s2$4i353MO!s?%5i361T!s1$6i373MZ!s>%7!s9'83_H!uu$38i393HG!yU$39i3:3_H!u7$3:!ucD3;3_H7!sS$;!sSE<3_H6!sS$<!sSE=3_H5!sS$=!sSC!x-D3>3_H4!ss$>!sSE?3_H3!sS$?!sSE@3_H!y1$3@!sSEA3_H1!sS$A!uwEB3_H!s3$3B!sSEC2_H!sR$C!z3D3D3Hfl!xv$Di3E3HIN!s`$Ei3F4HOUT!s4$F!uDEG5H!zG%013G!tqEH3HPB!sS$H!sSEI3HHD!sS$I!sSEJ3HPV!sS$J!sSEK2HW!sR$K!sREL2HS!sR$L!sREM3Hsp!sS$M!sS=i3N2RF!wB$Ni3O2Ch!s2$Oi3P2Cp!s2$Pi3Q2Cw!s2$Qi3R3Hol!s}$Ri3S3Hao!s3$S!weET4Eout!sT$T!sTEU3Ein!sS$U!ubEV2Lh!sR$V!sREW2L!v5%W!sREX2Lw!sR$X!{+EY2HC!sR$Y!s+$?i3Z2MF!s2$Z!t8C!sL$@!sLH!}_F[3HR!tY%[!sSC!wNC!sl$B!sLHC!xBE\2Zs!sR$\!sxHO!v/HP!sLHQ!x/C!v{%i3]2MP!s2$]!w/E^2M!}E%^!tRH!#65E_3Hpb!sS$_!syHC!syE`3Har!sS$`!sSEa3Hsc!sS$a!sS'1!{X<b4El!2k4$3bi3c3Eh!s3%c!xxEd3Ew!sS%d!sS=i3e3HS!#;@$ei3f3HRZ!s3$f!t/Eg2H!#8&$!#FW+0!u>;h3Hp!#?G$hi3i3Hp!sl$3ii3j3Hti!s3$ji3k3Had!s3$ki3l2H!~x%li3m3Hf!#=c$mi3n3P1!#<A$ni3o3P1!ss%oi3p3HRG!s3$pi3q3HDI!s3$qi3r1X!s1$!#H+$;i3s2m!sj%si3t4reg!vJ%to").
Qed.

(* ===== +0x102c with wrap 2: wrap := -2, then the return value ===== *)

Lemma t2_blk2p : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_5p.FXG.Walk.HREGS regs -> ds_wrap X = 2 -> 0 <= ds_pending X < 2 ^ 63 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xfcc)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) M s6p_rom)
    /\ DI m1 M (Defl6_6p.t2_st X)
    /\ getr R 2 = zw SP /\ getr R 12 = zw (if ds_pending X =? 0 then 1 else 0)
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG Hw Hpd. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_wrap C48. sc_cell Hsc ds6p_pending C40.
  unfold Defl6_6p.t2_st. rewrite Hw in C48 |- *. cbn [Z.ltb Z.compare Z.opp].
  apartF 1%nat 6%nat A16.
  destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    run 16%nat [false] [RVal (ELit 2); RVal (ELit 0)] NoBounds (@nil Z).
    clear_aparts.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
      pose proof (DI_st_wrap' m1 M1 X v (-2) a HDI ltac:(lia) ltac:(reflexivity)) as HDI2 end.
    ex2. split; [exact Hms|]. split; [exact HDI2|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run 16%nat [false] [RVal (ELit 2); RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
    clear_aparts.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
      pose proof (DI_st_wrap' m1 M1 X v (-2) a HDI ltac:(lia) ltac:(reflexivity)) as HDI2 end.
    ex2. split; [exact Hms|]. split; [exact HDI2|]. split; [reg1 HR Hfr|].
    split; [symex_reg HR (12%bv : reg) as A12; rewrite A12; f_equal; destruct (Z.ltb_spec (ds_pending X) 1); lia | fr_weak Hfr].
Qed.

(* ===== the FINISH test at wrap 2 / -2 without the gzip trailer: +0xeac -> +0xeb4 (flush <> 4) or +0xfb0 (wrap -2,
   flush 4) ===== *)

Lemma t1_blknp : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_5p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  (ds_wrap X = 2 \/ ds_wrap X = -2) -> (flush = 4 -> ds_wrap X = -2) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4c)) : word) m s6p_rom) (mkst R (Defl6_6p.t1_pc flush X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_5p.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [1; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P10 P11 Hw Hf4. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_wrap C48.
  unfold Defl6_6p.t1_pc.
  destruct (Z.eqb_spec flush 4) as [Ef|Ef]; cbn [negb].
  - rewrite (Hf4 Ef) in C48 |- *. cbn [Z.leb Z.compare].
    assert (RD48 : exists bs, rdn DPImg.psegs m (zw (S + 48)) 4 = Some bs /\ bytes_le_to_Z bs = 4294967294)
      by exact (cell_read_at DPImg.psegs m (S + 48) 4 _ _ C48 eq_refl).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 12%nat
      [true; true] [RVal (ELit 4294967294)] NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 8%nat
      [false] NoReads NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
