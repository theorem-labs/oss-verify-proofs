(*                     ,      ENGINE fix (                    ), SPEED ONLY, supersedes my split text                                   hw1G6
   now run ONE header walk each with w_bits symbolic (deflate+0x1cc .. +0x27c, Defl6w_2pt.dfC27), split on w_bits after it,
   and finish through the shared tail Defl6w_2pt.hw1_tail (+0x27c .. flush_pending, walked once, NEW file). Each run's five
   side conditions are proved in separate sentences (symex_open, copied from          's Ifw1         ,    ). Statements
   unchanged. *)
(*                     ,     FILE SPLIT of G01's D17b/D6P/Defl6w_2p.v (r2a         ;                     ): this file,
   Defl6w_2p, holds hw1G6, hdr_blk_w1, the four pure lemmas and hdr_blk_wg, and Require-Exports Defl6w_2pa / 2pb / 2pc. Statements unchanged apart from the HREGS abbreviation's own module path; the
   definitions zfl / zhv / hdr_st_w / pbput / hdr_st_wd live in Defl6w_2pa (moved,    ). Below: the r2a text's head. *)
(*                      (E9d-P part 1,          ): the zlib header at status 42 on the dsl plain image for every
   window size 9..15, every level / strategy, with or without a preset dictionary (the twin of        's             
   header run). Generalizes Defl6p_calls.hdr_blk_g (15 window bits, no dictionary). The walk kit is        's
   D6P/Defl6_6p (lines 9..282, verbatim) via                  NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Export Defl6w_2pa Defl6w_2pb Defl6w_2pc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Defl6w_2pt.   (*                 the shared tail *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6w_2p () := KReplay.lz_vm "#%JcC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P9DeflKit6p2DI!suj6Apip8DEFL_K6p!s{o9!s{$FR!s|g8!s|$_1p5HREGS!xA25Logic2eq00C8!x9[PropExec4getrK!ymD!{&>1Z!z{/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strm!ui@1I!sD?!{d]!|r@:ds_pending!y&83and00C56Stdlib6ZArith6BinInt1Z2le!tfy9ds_w_bits!t-y;ds_strategy!t0y8ds_level!v[>t!uS~trstart!tL<3pow!sC=mul!tjy>ds_lit_bufsiz!yTz8cs_adler!t,y7!v~%mC!|@8no!w;=>pow_pos_nonne!}%9!#5;$!}&=:pow!sf&K!#7m:1!#=J;:comparison!t2>7!sL%eK!sm;4list01I4!sg&9micromega:ZM!s1';!s|%!w>$!#?,=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!uvG3K!#EKB2!wk<8B!sl&C!z\@CZ!sT$Checker_sou!xH?bool00K!sFA1!t@A=!t@0C!{8<4find!#Czd:Defl6w_2pa8zhdr_zhv!#5gk>Ref!#5j%Hdr34zhdr!u%p3!t|_!sw9f!#<z<3eqb!#7u76eq_ind!xgB2!sb85proj2!#6c<eqb_neq!{uF7!}SI1!#9G75False00!#FH^7BitsLib2BR!w[a2DP5DPImg5psegs!#MFi!#O:$Fd!supRZ!#FZ}indow!#@,|prev!t+}head!v:~_!#DH|<ds_hash!t1$!#Rd9x00I!#RdZ6CatSim6msteps!#SUgmkst!{>e6Segs6p7s6p_rom!#6Xo9hdr_st_wd!#3i^9!#S}$Tac6reg_in!#ESA2!#4~f6BR_out!#U;g;dsl_scalars!swh:dsl_array!#Rdl9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#Ys&_buf!uaf5cell!x>i8p!#:C%!}=<3nat!#Ic=!sE$1!zwl6ZIface7arr_len!s~xget!#`}jprev!srkhea!z|aZ!#4P&z!#4Pi!sw'9zsl_inpu!#:@e<DeflBlkApi6p8zsl_outA!#CXn6RZmisc!syo3CST!uqr5rod!#m_k!ts%GDo!#Lh<sub!|[s3ar!#_ay8cs!z-&!uF<add!sC<6of_natC!#V[;length!u2y:cs_out_!#Hi{<cs_avai!|H$!yWo<region_fact!#3?h6zp!#BVc!sr'5zp_in!ufo9dsh_flush!s|o8!#?n$_i!#[@5;ZifyClasses;rew_iff!y?$!#Ki1Peano2lt!siB5mkrelI!#=1?!#f|34Znat5Nat2Z6inj_lt!sH>9i!#i;&!#f6?1!|y<3fs!}>-5Lists7ListDef3nth!#_q<prod!#~Lf!#6t/3ZRFK!tAA!uB>snd!#z3@;bv_unsigne!#WKj6Apip4dp_S!swo7d!#zI$!szo5d!}Wn!sx+za!#@Qip_zalloc!totf!toh8zp_zfree!tne!$+4'9frame_im!#t182or00C;!t=_2DP2Zd4DS6p;ds6p!#}d&!#LRd4cell!tkl=!tk$!#~I'!s}k:!s}$!#~>$!tyt!#}o$!s}k@!s}$!#Q>i!#J80!#|r`!#<16apart_ij!tr_:FillWinMem5!sv$!#9Aq:zr_!#Ag$s!#k}H3!#lpE6!#FR;8leb_spec!#;x;8BoolSpec!#~0=3leb!#:~<orb!s`>t!sC=8lt!tk%!#>d?3!sf=eq!uSB7reflect!#wC-!#?406Forall02I!#4'^!#b|$8sidecond!#p]`!st+c_deno!#G-_!#df+3mkE!x2=app!t5i6NoVa!#\T`!ss,2F0!usjF0'K!xOo5!st_!$>B,4e!$%K$!tjo1K!$JN?5Instr;branch_!sX$3!uDp!tNU4!sXT6!sXT1!w&p3!stf6!#8V$01!#A-e<cell_read_!#Wh3!#C=$8!$$:$_r!#XN<modul!#[S<9mod_small!#PoA9and_morph!sOB6eq_iff!t~9!#RC$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#SADapp!$4TD7!#x%d3rdnC!}Mi2ed!$5HC1!$Vc:?!s<26BvBase=bytes_le_to_Z!v06!$=A:3!#A,C5Psatz02!s{N2!s{K6!sOK5!sOK7!tuN!$;pE3!sIE5!$2S<add_0_r!#@{B1!#@,e9scs!#@-n=!tj%_of_rev!$ES73and!u2a!t=,7pins_okI!#;@n0!x'E4!~2kvv!v#i8vb_go!#C9k8f!sup7rg!su$I!#<]l!#Hjf7flat_ok!sqf6sok_ok!#6}J>Riscv!sE+8store!tXb!w5,>symex_!s{'!#[F2!#h/%e!#gEEe!#<8A7!#i>%!#?t<to_na!#3ci8!y]&!zTj;!vE&ound!#D7e3cfg01!{If5aview00!tbf9sym!$j:%1!#J<o!#K2p8!stp7!stp<!stp4!stp9!$gT?!wjq=!stp:!stp;!stp5!#:Efsentry!}{h!sr'!#3bf!~o-!#<0f3run!#73i!uZ$!ti%!$oL=N00!#w+@5bv_eq!#>[fregs!#>[j_reg!#B&jchange!$Gni7sr_pi!$Cf`!#:U&sr_id!vMginv!w?i4s_pc!snf9mem!#M<d!vF+_log!#VY[7CatExec6wbytes!#UGRZ_to_le_!sc%!#l_;div!sC<4lxo!#\n<3lorC!#75h6szwrap!#E3<ltb_l!$4uo=DI_st!#v%&!$7&x;se!t0e!#v86!u2&b!u,y?!u,-_buf!t4l!$H,-se!${7y>!%$T+!u3w5wrap8!x<o7DI_eq!$Zvf!$Y},5pbpu!#h$9f_equal2C<!u;h!t?$3FXG4Walk9hw1_tailL!$-anHREGS_via!vCot5tl_st!$|#9x01C!$a0a<!$a0$_trans!u0p<!$_L'_tl!#>_h:!$_O$_!$Iyn!$Fq0set_statu!%1>y8!t/%!$:N]!$I%Bet!$/,%!#ke:4neg!v]z8put_byt!$j'l9!t,&Lz<!uL$32_ini!#7=y:BUSY_STATE!t/l4Prog3blk!%Dbx5cstrm00K!t+x!%Eh1!#jF\3D6U!#6$$g_M7!~w%g".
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


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)


(* zhdr's level flags and the header word with them (RefDeflateHdr3.zhdr: FCHECK added) *)
Local Ltac zfl_case :=
  unfold zfl;
  repeat match goal with
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         end;
  cbn [orb]; first [reflexivity | lia].

(* =====                ENGINE fix (                  ): ONE header run per lemma (w_bits symbolic), stopped at
   deflate+0x27c (Defl6w_2pt.dfC27), then the shared tail Defl6w_2pt.hw1_tail (through the wrapper hw1_tailL) ===== *)
(*      (         , ENGINE rows): symex_open and ob_sc .. ob_sok are copied word for word (   , same names) from          's
   D17b/J6B/Ifw1.v (        ): SymEx2Tac.symex with its five side-condition assertions left OPEN as goals 1-5 (scs, pins, vb,
   fb, sok); the main branch is finished in the same sentence. A caller proves them in separate sentences, last goal first.
   The engine (SymEx2Tac) is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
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
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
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
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(* run_gen / run_genC with symex_open: the five side goals stay open (goals 1-5, the walk's goal 6); side_left is run_gen's
   closer for a goal left after them (any goal without the run's regs_ok fact) *)
Local Ltac run_genO cfgx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let cv := eval vm_compute in cfgx in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_open DPImg.psegs cv fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end.
Local Ltac side_left :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_genC cfgx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let cv := eval vm_compute in cfgx in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs cv fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* a stored byte whose value is a CLOSED term (the header byte once w_bits and strstart's test are literals) is replaced by its
   value, so di_fwd's byte check compares literals *)
Local Ltac closed_bytes H :=
  repeat match type of H with context [Z_to_le_bytes 1 ?e] =>
    lazymatch isZcst e with true => fail | _ => idtac end;
    let v := eval vm_compute in e in
    lazymatch isZcst v with true => change e with v in H end
  end.

(* Defl6w_2pt.hw1_tail restated in this Section (its own Section arguments found by eapply / eassumption) *)
Lemma hw1_tailL : forall regs m1 m Y,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm ->
  ds_pending Y = 2 -> 0 < ds_strstart Y < 2 ^ 31 -> 6 <= PBL -> 0 <= cs_adler (ds_strm Y) < 2 ^ 32 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x27c)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (tl_st Y)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2p.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof. intros. eapply hw1_tail; eassumption. Qed.

Lemma hw1G6 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> 0 < ds_strstart X < 2 ^ 31 ->
  6 <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  ds_strategy X < 2 -> 2 <= ds_level X -> 6 <= ds_level X -> ds_level X <> 6 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_wd X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2p.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6w_2p ()) [] "#:v<p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Eg0088S1Ff2f1f0O<g009NS1G!s],5flush!s[$f4O5S1Hg00:_S1I!tq%;9S1Jf5g00<@S1KQ!u{$<cS1L!ui$!v6$MO1S1Ng00=AS1Og00=]S1PQ15Q1NO2dO3S1QO2g00>@S1Rg00?JS!tN%!ui%TO3Q!t>$Q1Jf6Q!t4$Q!t/&2Q11!vx+UO1S1VO1S1WQ1OQ!t2&W!t2&XO2Q!t,$@VS1YO1!s|$g00A4S1Zg00ARS1[f4O1Q1YO3g00C3S1\g00CNS1]!t?$1Q!x+%^O1S1_g00CjS1`f5O1O2Q1]Q!s2%!sQ'1!tj/aO1S1bO1S1cO2O2Q1\!sW$Yg00EJS1df6!sk+!s2$!sk$!t;$e!sV3FlS1ff7!sV+!s2$Q1_!sN&g00HKS1g!sS%HgS1hf8!sS%gQ!s2%g00JIS1i!vd'!tr&j!u0'!tv$kO1S1lO2S1m!t$%!uz%!w'$ng00JfS1og00KCS!yw$dsO1Q1eO2S1q!u#1LhS1rg00NGS1sf:!t;%t!t_&tQ1iQ!tI&!{r$uO2S1v!tA%gQ1df;O1Q1j!tP&jQ1ff<!ur+nQ1ff=O1!yV$OeS1w!yA$ZQ1ff>O1Q1nO3!uf$P>S1x!se$!t-$y!t&$Y!s~$S1z!ty%!sB$!s?'vO2!|t'{!s/'|!sN'!s\$}g00PfS1~g00QBS20!t,%f1O3pB0000i202HapB0120S21Q1}Q1~!si'!t-+pB1!sF$2Q!to&lO2S23Q!td,l!td,m!td+24!s/'5!t#&!tO&l!tO,!tI'6!tI1m!tI37f1g00QfS28g00R@g00Rf!u_'O2S29Q1zeS2:O1S2;Q24f4Q!s3%<Q1{p-0Q!|P$SGS2=g00SgS2>!w<$TSS2?Q!s3&U3S2@Q1Zf1O2S2Ag00UQS2BQ1Z!sE%oS2Cg00VSS2D!s;'W>S2Eg00W]S2FQ2Fg00X=S2Gg00X]S2HQ!sQ&Q2EQ!sG$Q!sB$YAS2I!sB;eS2J!u#%ZPS2K!yD$YO2S2Lg00[3S2Mg00[ZS2N!sA$3O2S2OO4g00\=S2PO7S2Qg00\]S2R!t27f3O6S2SO7S2Tg00]AS2UQ2FO1Q2QO8g00]c!s],GO2S2Vg00^ES2Wf0f2Q!wK$_7S2Xg00_WS2!tk$ZQ1IQ!s9$`7f0f2O2Q2YO3dg00`c!u:%f1O3S2[O4S2\i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yH$4i254__p!s4%5!xN%!~/$gQ1Yf0O2S2]!x4%^!s:&!s3$_!yl-4!s+$5f0!#3|%FO1!z7$!s2&f=O3i267__arith!tS$6i277__sat16!s7$7i28!s7&4!s7$8i29!s7&3!s7$9!s=':!s=&5!s7$:!se%!|C'hf?!#3$%aBf@f:O2!#3'$g00bXS2`f@!z&$d5S2aQ1!s5'eFS2bf@O1Q2X!sS%fWS2cQ1h!s;$1YO2!t+$LQ13O1n010!s#$20000O3O3g00g4S2dQ2XQ!s]%A!s]&S2e!sz$IQ1ZQ2`fBO1Q!tH%!s0$b!s,%XQ1Zf0!t1@i2;1b!wk$;f0g00gPS2fg00h0S2g!yF%Q2eQ2fO3Q!#5p+h!t-$1YO3O1!wx%!sC0A!sC+!sh'c!sZ-2!st$!s]%g00hK!uO/Q1yQ1|Q21Q22Q23Q25Q26Q27f1Q29O1!#3?%9O1!#3<'Q2=!~}$Q!#3,%Q2AQ!~q&Q2C!|l7Q2TQ!|^&g00hlS2h!sM9!~^8Q!~Y$Q2Og00iPS2iQ2LO4Q2PO7O6O8Q2VQ!}<'ZQ2[O!z6%1!|B%!|9%!|1%!|%02^!v]%f!#>z'j7S2j!{u+!{{;H!{{-HO1f?O!{=%!{e&!{C%!{O/!{D/O4O6!yZ,A!yZ+!s0$b!wZ%!yO%O3O3fAQ!#DIGQ1EQ1FfDfCfBO<!#?5$jTS2kg00k[S2l!#BX,!#B[$!s+/!s%22Q1VO1S2mO1S2nO1O1O1S2o!s,%p!s6%!s$,S2q!t'7!s/$2pO1S2r!sW3s!t\9!sO5tg00lh!uj=O6S2u!v71Q1qfDfCO;!u{%n7S2v!v_MEfDg00oFS2wfCO1g010fS2x!s2&2DS2yfCO1Q1sfCO1O?Q1\!#4C&13bS2z!sD$2z!#B7%O3!sG/5BS2{!sG%{!sG-!}x%p!s~%!#Bq&O3O2O2O2g016eS2|Q1>Q1>Q2|Q1B!s%$\g017?S2}Q2lg018HS2~p,2fxfIQ1KQ1<!w&41!s5-!wB2bO1S30!w<&3!s'$2!wR1!s@%3Q1OO3S34fGg019OS35O5Q!tG'1!tG@!s+/!s/%kO1S36!t&'7!s,%8!tB39!tB&:f0Q35O5S3;!vu&!|#NHf0g01:`S3<fFO1!|1$Q!#MH:1O5S3=!x$'=Q1J!uQ&5Q1N!t\&>O2Q1TO3S3?!sO9!}z%!sT&@O2!v:4!v7/!s/'3!w:4!uz%A!sn&BO3S3C!t?<2Q1^O1S3DO1S3E!sZ&F!tx+GQ16Q15O1S3H!#?}&1<7S3I!v<$=DS3JQ3HQ3@Q!s/&>!s/&!t1,1!#P+$3KO1S3L!t1&M!sM1W!s=&N!sd7UO1S3OO1S3P!sM&Q!sM42Q1aO1S3RO1S3S!sM&T!sM1c!s=&U!tz'FQ2=Q3HO1S3VO3!s$1S3W!#;I%S3X!vZ,3f1O2S3YQ1JfK!s2%Z!#;l&i2<1rpB112<!}@%!s$%i2=1MpB012=O2i2>1R!s3$>O2f0Q2kQ2lQ2qQ2sQ2tQ!#4I6FfEO;Q1\Q!#4DNHfGQ2wfFO1Q2x!s,%y!#By$s!{4$!#45+Q2z!sF%!#405Q2{!sB%!#4'6F!#4'6!tvSIfHQ2wfG!tv%!s,$y!s,$1sfG!tv4G!tv>G!tv;G!tv5Q!#5t6Q2}!wR$!#4I%MQ34fKQ35O5Q!#3FVLf0Q3<fJ!#3A&!~}%!~Z%!}G%3G!zD$!yt'!yk%O!yk%[!yk'!yf5!ya'!y\/!w8NKfJQ2wfI!w8%!s,$y!s,$1sfI!w84J!w8>J!w8;J!w86!s{/K!s{>K!s{;K!s{3!x3GQQ34fO!x3]P!x3%N!x3RSf1O2!x09S3\!x3:!v=+M!v=>N!v=;N!v=4!s]/O!s];O!s]1!vrGUQ34fS!vr]T!vr%R!vrRW!|#%]!vu;^!vuA{fQ!uz;R!uz1g01=d!#7<CTfSf=!#G^%1>oS3_!sY/fT!sR'fSO8!sK%@@S3`Q2l!sB%fSO4!s>%APS3afSO1!s5%BmS3b!sM'p!sM,D<S3c!tY+fT!w?$g01EIS3d!sz%g01FSS3e!wZ%3dfTg01GaS3fp,1pO1Q1qO3Q1=!#Ol&A!sr&0O1Q2UQ1@O1S3gO3O1S3h!sK+fVf1O1Q!s?%!#;0&?1x!wG$?!#4H-!z3%!v$2U!v$+T!v$$Q!u{%!s=$fT!uT$Q3afT!uv$Q!uq%U!sV&!sC%!ul-U!uQ+!sf$Q!ub-UQ!u]4!u;/W!u;4!u65!{dGZQ34fX!{d]Y!{d%W!{dR\!{d%i!#8eO!wP2W!wP+V!wP/X!wP$W!wP+W!wP/X!sV$W!wP5X!w?+X!wP3X!wPAZ!wPG!tl+Y!tl$X!tl+X!tl/Y!tl$X!tl5Y!t[+Y!tl3Y!tlA[!tlD!y<G^Q34f\!y<]]!y<%[!y<R`!y<%j!y<Q!w-$[!w-$Z!w-+[!w-/\!w-$[!w-5\!vu+\!w-3\!w-A^!w-E!tW%\!tW/]!tW$\!tW5]!tF+]!tW3]!tWA_!tWB!x]GbQ34f`!x]]a!x]%_!x]Rd!x]%k!x]Qaf^!vq/`!vq$_!vq5`!v`+`!vq3`!vqAb!vqC!tK+a!tK$`!tK5a!t:+a!tK3a!tKAc!tK@!x<GfQ34fd!x<]e!x<%c!x<Rh!x<%l!x<Q!ve$c!ve$b!ve5d!vT+d!ve3d!veAf!veA!t62!s},e!t63e!t6Ag!t6>!wsGjQ34fh!ws]i!ws%g!wsRl!ws%m!wsQ!vP-g!v?+h!vP3h!vPAj!vP?!sh%i!sy3i!syAk!sy<!wIGnQ34fl!wI]m!wI%k!wIRp!wI%n!wIQdfk!v;3l!v;An!v;=!sf%m!sfAo!sf:!vyGrQ34fp!vy]q!vy%o!vyRt!vy%o!vySo!v$Ar!v$:fV!#WhOrfqQ2wfp!#Wh$!s,$y!s,$1sfp!#Wh%g01I4S3pQ2lfrg01J=S3q!ti'!#e?$g01KKS3rg01KjS3s!s8$LIS3tQ1ZQ2wfq!#yB$1MaS3u!s:/O7!vX$!t'+O9S3v!t''jQ3r!s%$s!#e_$wQ!sw&x!sc%Q!sr&x!sr9PES3x!sr-!se+y!se1y!se-g01QQS3y!sj$Q!vY%O1!v[&1SQ1s!sS$6!sQ%RbS3z!sQ$!sH$!sD'!#Pu%T1S3{!sA23!sA%UIS3|!wmMsfr!sg'<g01V\S3}!sK$!vf&!uy&!uA&!sQ'5!y|/!|1GwQ34fu!|1]v!|1%t!|1Ry!|1%~!|1Q!xU$tQ!zI3!yF'!xZ'wfs!xZ/!s5&!yA/uQ!z00!y{-t!y{1t!s`6!yv:!s`0y!s`0!yq$u!yq9t!yq&Q!yl%u!yQ+t!yl&Q3{!s<2!#6x$!ybNvfu!sb'<Q!y]-t!y]%!s,$!u$$!sL'!y]1!us+v!vU<u!vU1u!vU3v!vU<!s`0y!s`0!vU$v!vU9u!vU1v!v?+u!vU-!s<1!vUTwfv!sb'!vU0u!vU%!s,$!u$$!sL'5!}2Q{Q34fy!}2]z!}2%x!}2R}!#e5<!}/@x!xl<w!xl1w!xl3y!xl<x!xl1x!xl3y!xl9x!xl1y!xV+x!xl-!s<1!xlTzfy!sb'!xl0x!xl%!s,$!u$$!sL'5!|A7z!uq<y!uq1y!uq3z!uq9y!uq1z!u[+y!uq-!s<1!uqT{fz!sb'!uq0y!uq%!s,$!u$$!sL'5!{]Np+01@Q34f}!{`]~!{`%|!{`Qp+01B!{cZ|!x6<{!x61{!x63}!x69|!x61}!wx+|!x6-!s<1!x6T~f}!sb'!x60|!x6%!s,$y!s,$!sL&5!{#0!u5$~!u59}!u51~!tw+}!u5-!s<1!u5S!y?$f~!se'!u80}!u8%!s,$y!s,$!sL&5!zFPDQ34!y+$!zI\p+01C!zL$p+01A!zOUF!zOUyQ2l!t<$!wa8!vU$!wd0!uX$!wQ'!tu'!wj&!sB8!wpWC!vf%!sk,!wv/!s:&Q2x!s0+y!s0'!sX,5!z:-!u-'C!tj/B!u-1!sB4!u-WD!sp$!sk-!u-3B!u-+B!u-+B!u-+B!u-'!z0JH!z0&F!z0`G!z0+E!z0UJ!z0U!wT'E!w8/D!wT1F!sB/E!wTZG!v:%!sk,!wT3E!wT+E!wT+E!wT+E!wT+!te+G!te/F!teZH!sp$!sk-!te3F!te+F!te+F!te+F!te%!y9JL!y9&J!y9`K!y9+I!y9UN!y9U!w3$I!w3/H!w3ZK!us%!sk%I!w36I!w3+I!w3+I!w3+I!w3&!tGUL!tL$!sm&J!tG6J!tG+J!tG+J!tG+JO1O5!xRJP!xR&N!xR`O!xR+M!xRUR!xRU!vmQN!tg$!v;&L!to&g01WlS40!sG$O1Q1\!sz&!s6+Q3cg01YAS41!t1@!t#&MO1O8!v'$!si%!z0%d!s3$g01ZQS42!s\'O2S43Q1EO!#_B2!wY$!#ky@!xx1N!xx+N!xx+N!xx+N!xxNT!xx&R!xx`S!xx+Q!xxUV!xxQ!sN%f0Q!x4%P!x42Q!x4'Q!x/IP!x/'R!sd%!x/-QQ!wu=S!#ppB!t`,R!t`RQ!t`'S!sd%!t`-R!t`>T!#mp>!yU1R!yU+R!yU+R!yU+R!yUNX!yU&V!yU`W!yU+U!yUUZ!yUY!wf,T!wfRT!wf'V!u$%!wf-U!wf>W!#rXB!tNKU!tN'W!tS$!tN/V!tN>X!#op<!y41V!y4+V!y4+V!y4+V!y4N\!y4&Z!y4`[!y4+Y!y4U^!#3cY!wTLW!wT'Y!w'$!wT/Y!wT>[!#tFA!vU%!sf=\!#tF:!x:1Z!x:+Z!x:+Z!x:+Z!x:N`!x:&^!x:`_!x:+]!x:Ub!x:[!vl$\!vl>_!vlI]!vl+]!vl+]!vl+]O1O5f0!sZ2^!sZ+^!sZ+^!sZ+^!wH$1!$H{&!#mX&!tb$O1O2Q1oQ1j!$J/,2S44!w@&!sX/x!sX,!$J[7!#[u&!sM-{!sM2g01ZnS45g01\BS46!tp&_O1O1Q!s5%!sW&1S47!t'-g01]aS48g01^>S49g01^^S4:!sA%_>S4;!sr/O2O1S4<g01`_S4=!sA/S4>O2Q48Q49Q!sf$Q!sa%!tF'O2S4?O1S4@Q!s_%!s?/A!ta&]Q1YQ!so$1]Q4@Q4!y;0!{TJe!{T&c!{T`d!{T+b!{TUg!#GGS!yZ5a!xY$!yH=b!yHIb!yH9Q45Q!y>+b!y>%!y//!x86!sO'!xs%BQ!xn+!s<$S4CO2Q!x82C!x8,B!x80!uH8c!uHIc!uHFc!uHKc!uH,D!uH,!s<$S4E!uH5E!uH,D!zXTi!zX&g!zX`h!zX+f!zXUk!zXa!|o%!wnIf!wnFf!wnKf!wn,F!wn,!s<$S4G!wn5G!wn,F!z6>!tw$g!twFg!twKg!tw,H!tw,!s<$S4I!tw5I!tw,H!yeRm!ye&k!ye`l!ye+j!yeUo!yea!wE$i!wEFj!wEKj!wE,J!wE,!s<$S4K!wE5K!wE,J!y<2!tN/k!tNKk!tN,L!tN,!s<$S4M!tN5M!tN,L!xkO21!xk&o!xk_20!xk+n!xkT23!xkW!vt/m!vtKn!vt,N!vt,!s<$S4O!vt5O!vt,NO!~X2!t/8o!t/,P!t/,!%%=$4Q!t/5Q!t/,P!w{N5!w{%23!w{`4!w{'22!w{U7!}hZ!vU721!vU'!vR+!s9'!vO3!sE'!%#Q$!v[+!sx4!sF&!s&$2!sf63!sfB3!sf,!wZJ9!wZ&7!wZ`8!wZ+6!wZU;!wZU!v415!v4B6!v4/dQ!#E@02!%K-%Z!$$>$!v2&!$;/9f0!$:z'!um$!s}$7i2@1z!tm$@frQ44fEO6!st,8!$;}<44!su0!tX$O7!tr1x!t7+!tr0:!$2r1!th,!xE%!sq%!tc&o!#@=+fB!tj/9!$3`2!sN+!st08!tg7y!t6+!tg0;!$'v1!tg,!sW$:!tg0l!#;?+f?!tg/:!$+d2!sN+!st0!u]&g01bB!zoC!%-v'ra!z|/,2HH!zp%!|}&E!sD$!ye$!sN&!%N}&36O1S4RO2S4SO2S4TO2S4U!sa-Yp,1!s@$V!zJ$8p,1S!%2B0!%9H33K!z[$!s$2S4WO2Q!t4%XO2S4Y!t4'gQ1Y!yg+!{Z&!yx-44!s^&O2S4Z!ti/!xX+!s[,v!s[7[!s[1x!s[3!w]+!#U5$!#@F'2!sj-\!sj1!$Mr%O2S4]!sm'!$N-,!u_'^O2S4_!sa0!x4%!sa%`!sa&!s:'!vw03RO1S4aO1S4!#NN%cO2S4d!t%&eO2S4f!t%/g01c[S4g!y8$!uV-!s8+Q4AO2S4h!uK+i!sb/dgS4j!sb+S4kQ1g!se$!s;'!|4&47!v70lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4s!#8G$4UQ4s!#7jIA!#7j%?!#7j_@!#7j'>!#7jTC!#7jS!uW%1\Q4YQ4r!u`JE!u`&C!u``D!u`+B!u`UG!u`U!uW$1\Q4ZQ4q!u`JI!u`&G!u``H!u`+F!u`UK!u`U!uW$1\Q4[Q4p!u`JM!u`&K!u``L!u`+J!u`UO!u`U!uW$1\Q4\Q4o!u`JQ!u`&O!u``P!u`+N!u`US!u`U!uW$1\Q4_Q4n!u`JU!u`&S!u``T!u`+R!u`UW!u`U!uW$1\Q4fQ4m!u`JY!u`&W!u``X!u`+V!u`U[!u`U!uW$1\Q4iQ4l!u`J]!u`&[!u``\!u`+Z!u`U_!u`UiQ4lg01f2!#DMd!#Cg$!sN%O2S4tQ1]!s6'Q1L!%Ie$4uO2S4vO2p+02B!$gFNp+02^!w/%!#J,$\!#q6&!s0%y!s0'!#LC$\!%@B&!#GZ'^!$`-D!t,$O1!$`1,!s8+!$V5,!ss&!$Vr8!si4x!si>!$Nx8!si4y!si3y!si+!#Ct&!vQ&!$H7&!sT$!$H7/2^!sI$!sE-!$AY+!sB5!zy$!$6UP2_!t`&!sk+!$:D12!#vc'2!#vc'2!#vc'!sX$!$gLRp+02c!}-&a!}-`b!}-+`!}-Ue!}-T!xs+`!zSI_!zS4_!yh6a!zS?`!zS4`!si9!zS=`!zS4`!zS6a!zS<`!zS4a!z7/`!zS1!sB4!zSWb!t`&!sk+!zS3`!zS+`!zS+`!zS+`O!$hB:!t'$!w6?a!w64a!w66b!w6?a!w64a!w66b!w6<a!w64b!vr/a!w61!sB4!w6Wc!t`&!sk+!w63a!w6+a!w6+a!w6+aO!$h{Rp+02g!~a&e!~a`f!~a+d!~aUi!~a]d!y\?c!y\4c!y\6e!y\?d!y\4d!y\6e!y\<d!y\4e!y@/d!y\1!sB4!y\Wf!t`&!sk+!y\3d!y\+d!y\+d!y\+dO!$ik8!t%$!vI?e!vI4e!vI6f!vI<e!vI4f!v,/e!vI1!sB4!vIWg!t`&!sk+!vI3e!vI+e!vI+e!vI+eO!$jCS2k!|}&i!|}`j!|}+h!|}Um!|}]h!xo?g!xo4g!xo6i!xo<h!xo4i!xS/h!xo1!sB4!xoWj!t`&!sk+!xo3h!xo+h!xo+h!xo+hO!$j|6!t#$!u\<i!u\4j!u@/i!u\1!sB4!u\Wk!t`&!sk+!u\3i!u\+i!u\+i!u\+iO!$kHQ2o!{K&m!{K`n!{K+l!{KT31!{KU!x&'l!x&<k!x&4m!wf/l!x&1!sB4!x&Wn!vf%!sk,!x&3l!x&+l!x&+l!x&+lO!$kH72n!tj/m!u-1!sB4!u-Wo!sp$!sk-!u-3m!u-+m!u-+m!u-+mO!$kHO33!z0%31!z0_32!z0'30!z0U5!z0U!wT&30!w8/o!wT031!sB-!te$!wTV32!v:%!sk,!wT230!wT'!s0%y!s0'!sX,!$kH032!te/1!teZ3!sp$!sk-!te31!te+1!te+1!te+1O!$kHM37!y9&5!y9`6!y9+4!y9U9!y9U!w3$4!w3/3!w3Z6!us%!sk%4!w364!w3+4!w3+4!w3+4O!$kHY37!tL$!sm&5!tG65!tG+5!tG+5!tG+5!$SUL3;!xR&9!xR`:!xR+8!xRU=!xRU!vmQ9!tg$!v;&7!to'40!sB$O!$f5/!s6&!$YmK!uf$8!uy$!sd%!y~%d!vq%!$U?;3;!$k+M!tb$!x\%9!x\+9!x\+9!x\N?!x\&=!x\`>!x\+<!x\UA!x\Q!sN%!$k+&3;!wu2<!wuR;!wu'=!sd%!wu-<!wu>>!$k+K3=!t`R<!t`'>!sd%!t`-=!t`>?!$k+K!t`$!yU%=!yU+=!yU+=!yUNC!yU&A!yU`B!yU+@!yUUE!yUY!wf,?!wfR?!wf'!w=$@!wf/@!wf>B!$k+i!vB$!tN$B!tS$!tN/A!tN>C!$k+I3!%3V'3!%3V'3!%3V'3A!y4NG!y4&E!y4`F!y4+D!y4UI!#3cY!wTLB!wT'D!w'$!wT/D!wT>F!$k+D3E!sf>G!$g>G3!%24'3!%24'3!%24'3E!x:NK!x:&I!x:`J!x:+H!x:UM!x:[!vl$G!vl>J!vlIH!vl+H!vl+H!vl+HO1O5g01gHS4w!v4C!#zm=!%`7&!s%%wO1S4xO1S4yO1S4zO1S4{g01h]S4|g01iHS4}Q4{!sV&4{O1S4~O1S50O!&eL$nQ1LQ18O1S51O2S52g01i`S53g01jES54Q1ZQ4}Q49Q1gg01jdS55Q4{Q1nQ28Q1ZQ1nO2S56Q50Q51!s:&!sr%7O<g01kFS58!$Hd13I!$Hd$S59O1!$>,%49Q5!$E$$58Q4?O1S5:!sA'@O2S5;!&gi%4RO2S5<!&gi+4R!uC&YQ4S!xI'S5=!s/'>!&gi/4R!&gi35?!&gi/!sk,!xW$0S5@!&[B:Q2;Q24Q2<Q1{f7!&g]$5AQ5=!&[A2g01kkS5!&[C&!s-'!&Ze?K!v},CQ2M!s7&!vz%D!&Zv%Q2VQ2\!&Zf4Q52f0!&Ye$i2A!&av%!&YX$A!&YvFi2B!s[&!sO%B!sa%i2C5cstr!t%%Ci2D4cstr!s4$DO4O>Q3d!{>%g01lIS5E!u:$Zg01lfS5Fg01mBS5G!s<%O2S5HQ!zp$mbQ1E!{r%2sp!{w1O6S5Ig01o5S5!v8$1ZQ1YQ1YO4S5KO4S5LO3g01oUS5M!sF&5LO3!~+%!$++%!|s$O1g0202S5NQ1<f0O2S5O!yR%5OQ4dO2O2S5Pf4f1!&y'%2S5QO2i2E2Hx!yC$E!s+$?Q1=Q5P!#3,/M!#3,0!sQ$112?Q!~Na4~Q4|!}8$~Q!}l+L!&O`$5R!x|&SQ53Q!}b1Q55!sY$R!}I'RO2!}Z&57O<Q!}J5K!}J'T!}J0T!}J%:Q5;Q5<Q5>Q5?Q!{xIQ!{q8Q!{lV!u4$2MQ!{^FS!{^'!{SM!{H/!{?%!{76Q!{2'Q5FQ5!w_$5IQ!z>%UO3Q!z9,U!z91!$Jt+!z'/h!z'%Vf6f1Q5Q!#:8%!yu/V!yu0O!yu:g020\!yk3HPO4!#5h$p,1SO2g021m!sK=!$N%,g023A!sP84kg024S!sl9!$QS%g025eS5W!ug&!ud&!s5'!&{R,;O1S5XO2S5YO2!tD$74!t$C8FS5Z!t$1!s5'Q!sm+9T!|{Sp,2HFO:g02:iS5[!$Oq&!%@M&!$To12Q3O!$TU%5\!s/']O2S5^Q5]O2!sW6!s%3;!s[%_!$UN35!$-A$1]!sk1!&hN1!st21!&hT$5a!sk'b!s~3!s$%Q5!&JK$+03Q!&`a:p+03V!%'_+=!#B9%W!&\;%5!&`6%5cO2Q1R!yq$!$uY,!sU31j!sU&d!sU$!vq+!xf%eO1S5f!sd>_!sd&gO!&`#$!sL9!vG$3KO1S5hO1S5i!s\&j!tq&!$=H%!&XRLp+03Z!#FM%X!#FM_Y!#FM'W!#FMT\!#]|S!v=/YQ!wjBZQ!w\$!wG7ZQ!w99ZQ!vs;!sg2[!t&=[!t&:[!t&9!wuJ^!wu&\!wu`]!wu+[!wuU`!wu`]!vP=^!vP:^!vP:!se2_!se:_!se7!w5Jb!w5&`!w5`a!w5+_!w5Ud!w5`a!v3:b!v37g02;C!s\$!uI++03`p+039O5g02<XS5k!#sn%a!$fv41Q1MO1S5l!#7F&mO2S5nQ4yQ1!sl$`!#P$$2=!s4$b!t4/ap+03:O5Q!t/+b!t/-5bO1S5oO2S5p!su$d!sZ$!su&?7p+03c!su/bp+03;!su/c!t~4!&zg'5qO2S5r!t#$f!sd$!t#&@Kp+03d!t#/cp+03<!t#/d!v#7!uz'O1S5sO2S5t!t+$h!si$!t+&A!ts$e!t+/!#cc$!t+/e!t+/9O1S5uO2S5vQ50!$h?+5g02C<!sX&!$5+;3eO1p+02UO7!t-,f!$h982mO1S5wO1S5xO1S5y!#Gx$1r!sq,!tF&DKS5z!#U<bsO1Q4z!#It%!s7,O!#Iy'3O1Q4!up${!#Iv8!s['!sS'!#T_%!'%n%2S5|!t/$u!s?&!sr%}!#J;7!%3K%S5~O1S60!#J>,~!s>$61!#JAA!#Tj$5XO2S62!#Tj+5X!uF&YQ5Y!#Tj'6!~9&S64!#Tj/5X!#Tj365!#Tj/!sk,!#Tj%66!#Kd863Q5AQ1{f:!#Td$67!#Kqi!v},68!#Td+!vz$69!#L+C{!#Td+F!#T/$!#Kq%Fi2G!s7&!#LH$Gi2H!s7&!'1>$Hi2I!s7&!su%Ii2J!s7&!t4%J!s='K!s=&!'0_$K!se'L!s=&!'8v$L!t5'M!s=&!#M>$M!t]%!s+$!#M>'!#QZ&zQ3rQ50O1S6:!xG%4uQ1_O2S6;!#QZ9!z?$5}Q6:Q1_!za'!sX$<O<Q60Q!yqD62Q64Q65Q!xZCQ!xSf69!xC,!tu%=!xCC6;!#QI/!vY%G!w;%!wX%!s+$J!s2-K!sD-L!sV-!wC8O@g02E`S6>!#QQ%!~V&g02Fm!#YM?6?!#Qw$6@!#R3&zQ!s:+AO2Q!#4ti{!#4t2{!#4t01nO2S6B!#4tH5|!#b^%56!#4Y7!%?,%S6CO1S6D!#4Y+6C!s>%E!yf~!yfU8Q2MQ5C!y[DB!y[~!}x-{Q6:O2S6FQ!#gE%!{J$G!}s:!wN&!}s&6<O<S6HQ6DQ!w'~!w'V!#dn$!}`FG!w'yS6!sS%!}c$Q6>Q!}#,{!}#,J!}#d4z!|z,!s2$!#7&+!|p$K!#7&A!|f@h!|f'LO1S6M!|f-L!s>%N!#7N~!#7NX!|fFK!|f~!|f&6FQ6GQ6HQ6MQ6NQ!x{4AQ!xj%!w94i!w9'O!#ei-6O!#eiE!w3S1!'K4WH!'J|T6=g02HGS6PQ2O!wd&S6Q!'KYBQ6P!#<d&cO2S6R!sa+SO7S6!'Le,2HnS6U!'LeVQ2i!#3',!sj]!tv&NO2!srk3L!srm1W!tfnP!srnS!sr,!woG!xp'!s$08!~G;pB0124!uv$!#ro$_f0O2S6VQ1]f0!yk&WO2S6XQ5[Q1I!'Qh%_O3!s60N!s613L!sF2W!sF2P!s62S!#Vs%!sS$c!'>A&!#W^&!#L#'4f0!#Uv$48O1p+04!sE$!#4Uz!tp+!#W:%iO!up2!s>/N!s>9!v$0!sV/W!sV:P!s>:!v@+!sk/!vH2g02IRQ1j!#XC%j!#ny%J4S6Y!xL$!s@0Q1g!s5,Q1j!sR%XS6Z!sO2O3Q!s:/k!sc$2XQ!s{2l!s{1l!s{&!u+&!'^O%2K5S6[f1g02KRS6\!#Y=%n!sS&S6]O2Q1Y!sU%Q!sF1nO2!#Tc+!sF$2c!sF4!'nO'!'n_$6^!'^A0!s4?Q6^O3f1!uK0m!vb&KoS6_!t{4`!uz$g!s>2!sg'!s;'O2Q6]O3S6a!uG,o!sj+b!vi'!sm&40!sA+c!sp/40!#;;$d!vo/Q6[Q2Yf1!vS742!#Jb'e!vV:!sI+Q1jQ!vIAS6f!vL:!u-'1!u-+gQ!vJ'!tR-h!u[0!tG,!'qH%!s;&O2Q6eO3S6i!u>,!#Lz+j!vJ34!sA+k!sp04!vJ%l!vJ5Q2YO2S6m!vN+f1!v;;6!t'+n!v>Go!v>B5!su+p!#@c44!%SX%S6qO1S6r!#@f,q!s>%s!#@i~!$0\%2LQS6tQ1Z!#E+&f1Q2AO4!#A$C!#[GE!y0$uQ6PQ!'p3%1!#[X'v!#;#'!'o[&!t5V6vQ2MQ6u!sr4!tj@L!#<X+6^O2S6w!#Ax'xO8!#<#BS6y!uA$]Q1jf!$,]$f!#5L/1Y!xu$S6z!#:d'!#:j'S6{f0!#3m$4EO1fGp+049O!'fM-!#:oqS6|!{w1!{l$!{d&!z|6ei2N2H!'r1$Nf0O1!|r05!x'%}g02Lo!|A4~g02MQS7!%`}&!sF03Q6nO2S71!|{,7!s`'72Q2XQ!s^28!s^&S73!u86!}~+!}[5S74!}M:!t+-9!t++5!}P6:!}P&76O1S77!}P,76!s>%8!}Pr6yQ!y1-IO1fKp+04=!y1~DS79!y17j!y+9O1e!y'$O!y'%wQ75O1S7:Q!sl8!wZ3!sl'P1n!sl$Pf0O1n10212;12<00021112O1112P!tm$;!s+$<!zG,n20!sU$!s|&11000!s'$i2Q2b!#Qq$Q!sa%i2R2H!#j6$R!{&+j!#:R+O2S7;Q6hQ6iQ!#9W'6kQ!#938fO2S7<!uL$!#8>96pQ!|u2!sV%!|u>!|o-6}Q6~Q71Q!{m+!{X2!ss%!{<;75!wI3!tK&j!tF<!x2%!x&5!u\&^!s_<!w}o!ww/!wq,!sUHi2S1H!sZ$S!xM%g!#CA+!#71$6`Q6aQ!#BG'6cQ!#A{5f!#A{&!#@v:6g!y;If!#?H$7=!y;CrQ!#=j~!#=j%Q!#=e$!s+%2Af!#[v'O4!s2/S7>!#=z`!#=i$7O2S7?!#<v9!#=jVuQ6PQ7?!sr3!#=2G7@!tb$gf0!#?c$7A!#=?%1O2Q!#=#77Bf0!~w&EO1fC!#9p$!#6t}!}#1=!#3,n=!#3,B7Q!#:Ws7@Q!va-I!#@b&<!#:W~S7C!vd7!#5FF!s_7!#5F~!#5FCQ!#:#Jf!#:#%D!#3j~!#3jL!#3Ca!#38$!#hc,!#38]5C!#38/S7E!#J#H68Q2iQ!#It'!#3eD!#3b+!#Q|'!#98$!#E-$!#P`%6^!$6N,!#]\/!#3l'?!#F|$!#3l~!#3l/D!#3lnD!#3l}!z#yi!z#,S7F!z&D!+8787FO6!saC!z8Lu!z84!z:HI!+=B%n!#di-nO3Q!+8S&!zS&2!zS,j!zN7!zT9;p+046!zY%!$/o$6i2T8!$-q$0!tb%Ti2U!s8'!tn%Ui2V!s8'!{7%Vi2W!s8'!sn%Wi2X!s8'!$/y$Xi2Y!s8'!{g%Yi2Z!s8'!$0-$Zi2[!s8'!$1q$[!{IC!#8QE!$/~$6^!#c+0!sg&!#8YV0!#Fy~!#Fy3!#Ft+!sU/1!sU;!uZ'b!#fr&6^O3S7GeQ7Gg02N4S7Hg02NUS7Ig02OcS7J!$=R%lg02PoS7Kp+03ng02R9S7LQ1ZQ3JQ1Zp,1S!s0%Q5e!s9'!%fE%!s=%!$>6'!s5%!&$;'!sD&!#h#&!s6'f!s62h!s62!$>[&!&A=$!s;&`!sK'2=!|{$!+0W2O3O3g02RVS7M!s0$ScS7Ng02TlS7OO4S7PO3S7Qg02V6S7Rg02WDS7S!$m40!s%[6:O1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kQ5mQ4yQ!u?A!sR%lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO4S7vQ3JQ7IQ7RQ7kQ5o!t8&!s\%wO4S7x!sH%g02XRS7yQ2fg02Y`g02ZRS7z!$=q'1S7{Q!sY%|!s{1q!s{'!tT$}O4S7~!sH'yQ2Yg02[`Q7}Q7zQ1jO1S80O4S81!sJ2\R!sJ'nO1S82O4S83!sJ-fg02]DQ7}Q!sB%4!tT1uQ50!tT$oO1S85O4S86!sH1s!tv'rO1S87O4S88!us+^6g02_DS89!st&1!$I;-a!$I;'8:O3S8;Q89Q85!#4w$O3S8<O2S8=Q2=Q7IO1O3S8>O3S8?O3S8@O3S8AO3S8BO3S8CO3S8DO3S8EO3S8Fg02`PS8G!~&'Q!$M?-kO1!s0,f:g02a`S8H!|_1!#9f&!s9&lO1f0O!#:'$@!$'#5!&K:%S8IO1S8J!#^p+8I!s>%K!$',~!$',4!#|ZE!$&R&!#PbA8L!v&+f0!uz%1!s>$M!#z8':O1O!sa%!#CSwg02b>S8N!wd/!$g#$oQ51Q49Q4yO1S8OO2S8PO2S8QO2g02b^S8R!s[-8QQ4|!#~4&Y!s?,O2S8SQ1g!sQ0O2S8TO2Q1\Q!sC3!tK/1eO2S8UO2S8VO2S8W!tH$cAS8XQ8SQ8T!s+$Wg02cjS8Y!s4$SQ28p-0Q8SO2O3Q53!w#$Z!t3$Zf!#`F$?!s4%!#y7$dPS8ZQ1g!$sP$O1i2\1y!sM$\!sS%S8[!{B7!$G'&!u_,Q8QQ8Vg02dnS8\!tF'!s%/i!tR0!s19i!sS&!t,$g02eTS8]!t|+f7S8^Q1i!t|&4O2i2]1m!sc$]!#?2$S8_!va$j!tp'jO2S8`Q8PQ8UQ!tg9o!tgFo!tg/Q!tb'Q8^Q1o!t],!tX1aQ51!$t{$Q8OQ1eg02f[S8b!$:}%!s%%49Q49!tD:54!$RU&9f0O1!t-&?S8cQ4yQ1e!uZ'eO2O<OBOBS8dO<O6Q8JQ!~uD!$RL$!yw%e!$RL+8UO!$RL&8V!$RL'8f!s/'g!$RL/8U!$RL38h!$RL/!sk,!$RL%8i!#4@J8fQ67Q1{f=!$R^$8j!$8T[!$6{+!$8_W2LQ!$8Z/8k!#5^DMg02g@S8lQ!#K^$10Q1:O1O3!sk+mO7S8n!#KfF6X!#3c'f1O2S8o!#us%vO2O2S8p!$1M7=!$1M$7!$1M&i2^!$S,$3!#FH$^!#5g,!#6Q_i2_!$T-%!$zX$_!t,-!$Oi+3!+`/$|Q2?!+:2$8qQ8q!$g5&?Q8qO1S8rg02gcS8s!#<O%mQ1RQ48g02hiS8tQ!#G\$oQ!#GWsl!#GW1l!#GW1l!#GW4l!#GW3l!#GW@Q7MO3Q7NQ7OO4S8uQ7kO2S8vQ5m!&Y^$yO4g02j3S8wQ8qf0O2S8x!#QJ&g02jUS8yf0O1Q8tQ8uQ7uO2O3O2i2`2bs!yG$`O2eQ!#K2+Q7PQ7vO4eQ7HQ7IQ7QQ7xQ8EQ!#@Q-!$es,kO1!s0,f9Q!#@L%!sB,!#@L'!vT'!#@L,!#3~F!#?uR8LQ!#>O$d!#>O~!#>O%Q8N!ub-8QO2Q8R!s80!#>#0!$7&+S8z!#p<+!#>#+{!#>#%!sC3VO2S8|O2Q8XQ8zQ8{!s+$|Q8Y!s/$z!#=_&z!#=_A8[!w~7!#8g&!tm,!#=5$Q!#8nM8eQ8gQ8hQ!#7WTQ!#7P]!#7E9!#6pE!$HL+eO2S8}!#6f'~!#d5,!#6nH!#6k'0O2S90!$B^%eO2S9!vj$!#6n3d!#6n,6!$A=/!#6ck!s+$!#6XA!#6P-8rQ!#6C2Q8vQ5o!#3p'Q!#3a+Q!#3\0w!#3\$!#3V;x!#3V0|Q8D!~Zx!yXY!#=0C!$4GS!ys$68!#b4'!yXE7AQ1]!$:l+!$G_4!#4|&p+03n!$G_~Q1]Q8t!w}$wO2!s1'{O2!xF6|!xF1~Q8C!#8v/!$vj,kO1!s0,f8!#8v&!sB,!#8v'!#<<&!#8v~!#8v-f!#8v~!#8v-fp!#8v2!s8-!#8v0!s?'O2S92!$E{+!#8v'9!%%O%!sC4VO2S94!#8v$92Q93!s+$4Q8Y!s/$2!#8v%92!#8vE!w~5!#8v&!tm,!#8v~!#8v~!#8vP!$Y8'S95!#8kV!#8a'_O2S96!#8a7f!#8a,5!#8a~!#8adq!#8aE}!#8aA~!#3A/81Q8Bp+03^!#4,+80!#4,+}O2S97!sm581!sm13Q8Ap+03]!sm-2O2S98Q!se83!se14Q8@p+03\!%E>&ZQ97Q98O3O1!sb44!sb16Q8?!#5S/!%'B/!s/+f6!#5Q%!&la+!#5P&!sI+!#5O~!#5O+!%,,'1S9!#NF$!#5Q{!ub,!#^l050O1S9:O2S9;O2S9<!#5n$!sU+9<!#5m%4]Q1g!s>/O2S9=!#5Z$!sB2!t1/51O2S9>O2S9?O2S9@!#5o$4]Q9=!s+$@Q8YQ4]Q4]!#5o%4]!#5oD!xB4!#5m%!&r7,9AQ9<Q9?Q!#]q^!#]1'8`Q9;Q9>!#\~_!#\M-9:Q51Q!#\HM8c!%S/,S9BOBOB!#8@K!$#J;xQ1jQ9>O!%/c,!s4%g!s1$?!#\='9C!#|D&!#\:,9>!#\:2!#\7/!se,!#\7$Q2;Q9CQ2<Q24Q5AQ63!#9K2!#Uv$2>g02kRS9Dg02l>S9E!s?$!+CP%2S9Fg02lgS9Gg02mSS9H!#Sq$n<!s-&e!sr$eO2Q!sa&sO2O3S9IQ!sQ$!s<&4xO2Q9F!#um%oNS9JO2O2!#:x&O3S9K!$>F1!$U,+!s612Q!,GM$2O2S9LO4O4S9M!#;Vxg030:S9NQ1!,;Z$30]S9O!s4$!$?'$aO2Q8}O3S9PO3Q6PQ!#]f-36!uO%Q!#<<'RO7S9S!$3;e9P!sz+!#`IC!#_tG!u/-<O3S9U!#IC&!$3eEi2a4__x!#;C$a!yq&!#>E&Q48f0Q1of!#ky%9V!&~0&9WO2S9X!$+i$Q1of2!#f%$2S9Y!#Pq+!s6$ZQ1gf2!%U:%!$+|4!s+$af0!+t~+!#4K'p+01\p+043!$,1&!s+$!#?J~!#?JWuO2O1Q50!#?J=85!#?J@86!#=808Q8>!#=8/!%BK,kO1!s0,f7!#Ke&!sB,!#Ke'!#`k&!#Ke~!#Ke-h!#Ke~!#Ke-!ub+!#Ke'!s8-!#Ke0!s?'O2S9[Q1g!sc2S9\!#Ke%!sC3VO2S9]!#Ke%[Q9!sI$9]Q8Y!s/$[!#Ke&[!#KeE!w~5!#Ke&!tm,!#Ke~!#Ke~!#Ke&2Q!#4YP0Q1k!#mJ-9^O7S9_!#KxT2]!$AW%mO2S9`O2S9a!#K{5h!#K{,4!#K{~!#K{ds!#K{D87!#3WA8!#3W0!$+@'!#II5!%de&p,1SQ8:O2S9b!$h4$!'7W1jO2S9cQ5v!%TU'!#3W`1!#DL03JQ2>Q9D!#?s&wO2Q9G!#?q&!#?z1{!#?z'Q!#?u$S9d!sh'!s/7!#@;'!#nm%!$W^6!$Wd%@Q1Zf4O2f5!#@L15!sB&5O2O4O4!#@\'3O2S9e!$X80!#w]C!%'6U!#@[%!#@M$!,iR%2S9fQ!#@f/8!#@f'gO3S9h!$oq+4aO2S9i!#aW'!t:E9!$ns&4cO2S9jO3S9kQ6PQ9f!#?K'!#AIB!u`^O!tL'W!#En$l!tI$!u7Jk!#zw/!tvzl!v'0!sSBh!t`R!,[EW!xs%UO2S9m!$KM/!$JiD!#F;Fm!#h,3!sr]g!sr3!yAf8:!yA%n!w_O!{R%fQ6u!#J$$!sz25uO2S9oO3S9p!#H&/!s$'!#:F@!#H&$i2b4__x!s:%bi2c4__x!sB%ci2d4__x5!s4$dQ!#5n1!#7F&f1Q1of3!#HZ%qO2f4!#7K&f4!}X$f1O2O2!sW/4WO2S9rf5!sP+5!sP82!sP$f3!sM+3Q1of5!#IL%f2O!$OE'f5!$Oe76O!%&B'of8!s^&!t-,6!w_$f7!t-+7!$jR$!sA$5uO2!#J<5!s+;!#JT'!s+$b!s+$c!s+$df0!%a0,!#Jo'!#c7$6!#Jy-,1Sf=f>f?p+03gp+03!#GS%!$Mg$!#>W$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!$P30!#;{/YO2S9sg031@!#]^/tO6!v=+!#ar&kO2S9u!vI$!s<,85O2S9v!sp$!#=''9v!v^'Q9u!v_+!#>D3=O4eg031a!#>F$O2O6!s$5g032BS9w!s`/!$EF%vQ8FO3O4S9xeQ9xg033O!s?$!t5'mQ8uO!$F[&8=!s/'!$Ee%Q!$F8'!$Fc'!$G0'!$G]+!$H2'!$H]'x!tN,!$E_'!s$5S9yf0O4Q!u0+mQ8uQ9yO4S9zeQ9zg034cS9{!zw$!%m>%40Q5cO2S9|!%v_<40Q5dO2S9}Q5fO3S9~!sG6gO2S:0!,[|$:1!sG6jO2S:!%nO2S:!t;63>O2S:4!sr&5!sG6NO2S:6Q1RQ!-'e$S:7Q1~O2S:8O2S:9O2S::O2S:;O2fFQ9{Q9~Q:;fBQ9{Q:1Q::f>!s1$3Q:9f=!s1$5Q:8p+03j!s4$7Q1~p+03iQ1OO4!s$,!t[,!vP$Q!$3n&40!$3ntm!$3n1m!$3n1m!$3n4m!$3n3mO!$3nM:<!}'$!xr19}!u_&:<Q7SQ7lO1S:=!sL3:0!sL1nO1S:>O2O1S:?!sO02!sO1mO1S:@!su44Q!s]26!s]-z!xf%!sZ&~O!%B',S:AeQ:Aeg035>Q:<!yH&JQ5G!#^D$6LS:BO2S:CQ!&</$:BQ51Q7kO!}J$!s=/1jQ:=!s=6_Q:>!s=55iQ:@!sT6N!sT81W!u=+4Q2=Q:C!wg1S:DO3S:EeQ:EQ9{Q1\Q4VQ1g!%t71!s%~!s%N5`!$SN&!s$9S:FO1S:G!sLA!s$CS:HO1S:IO2S:J!#WM$!#X#'5eO2S:KQ1gQ5eQ!sJ%LO2S:M!sM&4t!v[$!};&1nO2S:NO2S:O!sG'`Q1g!}N,!si%PO2S:Q!sH'!#nm0!sH%RO2S:S!tZ0!}t%nO1O2S:TQ!$7u'nO1Q1LQ!v&%UO2S:VO2S:W!sc1f!sc-X!#~b+nO1Q!s[%YO2S:!'cX0!~n%!s[&!#ZX,!s[,\O2S:]!s[1!#3;&!'v>$:^O2S:_Q1gQ:^!tv$GO1S:`O2S:aO2S:b!sd1`!tA-c!tA$!s8'!#DO$:dO2S:e!#7>%fO2S:gO2S:hO2S:iO2S:jO2S:kO2S:lO2S:mO2Q9{Q4VQ:J!$X+5!'xJ%S:nO1S:o!tU&49Q:!tS&p!#`Vp!-$D\!#i2<SO7S:q!#Zr+k!#GRG5S:r!-0h+90f!ue$sQ8o!#D235S:tf0Q4Xp,!+PI$l!$u8~Q:oQ!w=~!w=h2S!#QiG!#o?':uO7S:v!$8=K!%v>'!~m%!%E^':x!xJI!xG+!%Qx$48f0Q!'oZ+:yO2S:z!$O&$!t0%{!xc5f0Q4V!x`~!x`,O4Q9{Q:MQ:m!s/$KQ:L!xt~!xtm!x4@!#R4$]O2!#W7/!}e$!xvJLQ6Pg037ZQ!#S//XO2O3S:|!#S+&!y$QQ1]Q5]f0!#QU$!#5G&2f1!&,P$:}!$>j0!xz,T!&F?&20!~]~!~]~!~]~!~]2!$84$!~]+!x_K:|Q2MQ!~L+!~IWf0!'uc%Q1gQ:}!~<$!x=8!xt$!x@$O2!xG~!xG-!~D&OQ:lQ9{Q4tQ:N!x[wQ:rQ!#:N$v!%xY'!+cu$!uR}!zs~!zs~!zs7!&6?'!$KcM!%7W-!zs[u!zs&!%-w$!#419t!x?~!x?1!zk&QQ:k!zk$`Q:P!zk~0Q4!'SG,!+`}$!uS}!#B@~!#B@~!#B@/!#gd&9j!#gu%!#6l5!#Ae_c!+,/'Q!#AU:`!wz~!wz2!zO&SQ:j!zO$]Q:R!zO~0Q4^!$2B0!zO~!zO~!yA$!$;?+!$:f[!-Y`94O6Q9RO7S:~!#qbB!$9>,:x!#o6J!z]1!z`$2Q9WO2S;0Q9Y!$7\$!#=z/!#l+6!zj$]!$7c@!%<l$!zy~:WQ:i!s/$TQ:V!zy~!#p;$!$d@&!$Ap$!$dO1!#6Z~!#6Z~!#6Zl!$hc/!#QDLU!&,V'S;1!#6ZT91!#=z&:UO2S;!#Eq;!#^-&4=O1!x,~!x,5!zj&ZQ:h!s/$XQ:Y!zj~!zj%!$ZI&Q1_O2!$ZX2!zj~!zj~!zjo!$^b/!z5X6O2Q!z'Af!z'-!wF~!wF1!z'&]Q:g!s/$[Q:\!wZ~!wZVT!#b4S!t:'^!#b#7f0!#gm'!{W%!-b[$!w7-4!{W~!{W~!{Wq^!{Wc`!{W>g!#lJ'!{W'!wF~!wF1!{W&bQ:f!s/$_Q:a!#6\~!uc$!#nO%!uc$1S;3Q1vO2Q;3p+042!#>I~!#>I~!#>Inm!#>IW`!#>I'!#MzUgf0!wM$S;4!#>P'`O!#7H>;3!w{~!w{-!za&eQ1~!s/$cQ:d!x7~!x7l6Q!#h$0!#7VQ1\Q6Vf1O2!#7];]!%=++Q1cO2!%=;2!|W~!|W~!|Wo6S!|WQ9o!|O\6W!|E'5u!|E>_!wk,!ww~!ww5O4!$4O1!$4W/!#~'%g038=S;5!$4Y%1!$4Ytn!$4Y1n!$4Y1!s6,:^!$4M/nO!$4MM;6Q7jO2S;7!#k<$;7Q:IO2!$+y1;5Q;6Q7lO2S;8!sO&8!sO>mO2S;9!sO&9Q1n!sO;nO2S;!&rh%;:!sx>oO2S;;!sO&;!sO>pO2S;<!sO&<!#O[$!sO8qO2S;=!sO&=!sO>rO2S;!$q@%;>!sO>sO2S;?!sO&?!#9[$!sO8tO2S;@!sO&@!$B:%!$6s1!s$'S;AeQ;Aeg039GQ;6!$6v%54Q1ZO2S;BQ5J!$th%7jQ:IO4S;CQ3JQ!s@0l!s@&D!s@4mQ1nO4S;E!s@4n!sZ&F!s@4o!s@&G!s@4pQ:UO4S;H!s@4q!s@&I!s@4r!s@&J!s@4sQ:`O4S;K!s@4tQ5uO4S;LQ2=Q;BO1S;M!{S7S;NO2S;OeQ;OQ1OQ1~eQ1~eg03:V!}q&2!}quo!}q2o!}q2o!$?L4oO!$?L2o!}}NQ;MO2S;PeQ;PQ9{g03;eS;Q!$F3$41!u`&3!u`t40!u`1!s6/h!s62!#FH&0!u`3!sK$!#4_LRQ5Jg03=3S;SQ2XQ8;Q2fO4S;TO4S;UQ1\Q!up-!sU$Q!sP&<!sP&VO4S;W!sP?9Q7k!$>Q,M!#HL$XO1S;YQ1LQ5wO1S;ZO3S;[Q2YO4S;\O4S;]!s{A!%i}%!%?}%3S;^!sc&_O4S;`!scE!&{V&jO3S;a!sc&bO4S;c!$8d$;dO2S;eO2S;f!$8K$!#4$$5vO2Q1]Q9bQ5Y!&mb6!w^%O2S;gO1S;h!s^&49Q;g!s>%i!#@R~!#@RM!$8<,!$,XDQ!$YF+!#@6N:s!uv'8!#@5%!#w|:!$8e'nO3S;j!sx$!#Dvx;hQ!wJ~!wJR!$7tI!$^c%U!wJXzQ!$\R&8:O2!'6y2!$7O6!wJ$k!sx$!#DI{!#=b&!$Y4$;R!$YJ$;l!#=]']Q48Q;l!u',O2eg03>?S;mQ;RQ8;O2eQ2Xp-0Q5M!~>&;TO3g03?JS;n!~_0E!sG-S;oO4Q!sl%;oO2!&'\,101eQ;UeQ9{Q;WQ;f!%;_6!%&S&9c!tf$S;p!$ps'!#w<$;p!y|w!#w<:^O3S;q!wt}S;r!|C~!#wBR!#vcO!#~|H!$gs'!|n'S;s!#wCZ!#w9%!$f%%1j!zz&S;t!#wD\^p+045O5S;u!tO$!#XB{sQ9t!+Hg$!}R285O2S;!$c`$S;wO2S;x!}X'v!u\/yO2e!|h&8<!}V7VO3Q!}Q;VO3S;z!}Q,z!}Q6W!}Q%]Q;!s/$!ty-p,1SQ;!tT${!#3F&!s:%Z!#3G'!sV&;Y!s;$S;|Q!/>7%3@TS;}!te+1RQ;{O1S;~!%2L$2YO3S<0O2!~6x1!$O2p:u!#W%-!$ELVL!$pi5!vx$<1O3S<!#xM'<3!|pJ!si&ZO2S<4!|{2!'#4K90Q:y!x2+!#?;&!tf%5O2S<6!#;/'!xa-!}#/f0!#;$+!t0%!#?Ix9{Q;|Q<0!yDx!yA3!'6mO<1Q6PQ<4!$Jg'!w>9Q;|f!'6m}g03ATS<7!~e,{Q50!#Bx~!#BxT!#GD+<3!#FrR<6!#B?4Q!#FS~!#FS~!#FS|!~|$<2Q5DO3S<8!#FadQ<5Q51!#Fb;Q!#FR~Q4|g03BiS<9!%NW&!'~G%]!#P~'51O2S<:!'Cd+<!%R=$]g03CCS<;!s`+!sX+|!'~K-!#3U~!#3UW6!w{$!'~+D<:f!'CD~4Q1!'}\&;{!'}U/8Q;{Q9:O2S<<O!'vV%7f1g03CeS<!s[/NQ1<f!wf$>O2S<?Q1gQ<>Q<<O2S<@!#9m$!s<+!s~%51!#b:%<AQ8XQ<?Q<@!sJ3!&4x-1O1S<BO2S<CO2Q8ZQ<?O1!%E#@<>Q<>!%Dq%!tg%DQ<<Q<C!%Ym848!%YmD!sJ$!~8$!&7m348!&7m9<EQ;{Q;{!sZ&;{O2Q9:Q<BQ9!%Yk%f0O4Q<A!#X_5!,]F%S<FO1S<G!#=R&9Q<F!s>%H!#B,t!#4f5!%=w$9L!%=QN!#AsV<2!%4>NfQ2MQ<8!$K<4!#C>WO!tI0S<I!tLG9l!#BgK!#La$!w#&!|I%48f0!#Bb%Jf!$=0'48Q<J!|-+!sQ%f1!&\$$gf2Q9r!#[P7af0!}?&AO2S<Kp,1S!/mf1!#3Aqi2e3Hx!#4J$e!{[&!+1S%O8!#t[2!#W7%!ud%L!#WJ-!#K%1!#Jv&Q!#Jq0<LO1g03DLS<MQ42Q;!#G|$!zH%Y!'Ap$e!#M41;[O4!#M\4\!#M\=\O3S<N!#M\'<N!#M\5]!#M\$`Q;d!#X/8!%[_,!sA-!%~F&S<O!#OV$<P!#H^-!sF-Q!uw32Q1!&nP$!uq%!#eX'!uv$S<R!uy-!wE$@!#OD%4]Q!t3'!s{5!vt$!%6i,<S!%dB'!#Nr&T!#Nr|!#W`R!%b2D!%a]d!#Wz+8O3S<U!#W}0<V!%a`F!~D09XQ!%`w$9ZQ!#W|'!xV,W!xv&XO!%a$T!#W}%4S<!%<O$!#NJ{<QQ<T!#As~!#AsX!#Sm$!&0`'S<Z!#Av<Q!#Av~Q!#NH,!#tM+!#E`%!#a3~!#a3~1Q<V!#`S`<X!#`A@Q!#_u~Q4|Q!#Jh,!%rI'!#Jm-!}>-[!#Jr4Q!#Jm8!s95!#Jw~!#Jw`!|&+!|#=[!#Jw~O4S<\!#Jz+!|&+!#K$0!s=+4!wv+O1S<]O2S<!+Bk'3f1Q<!so4!#II$_!#K2&^O2S<`!#;4%!s<+O!#K&$aQ8XQ<_Q<`!sB,!#=4/!#Id,!&iw'<bO2S<c!#K5%_!#K5H<DQ<^Q<c!#K&_<E!#3R,!s/'9AQ<]Q<b!%}}Q!zr7S<d!#K@-aQ<GQ!#Jiy!#4T0!#Jg,9eO4S<e!#JeY!#HmH<U!#J;5C!#J;T!%Z$%OQ1ZQ6v!%an$<!#Kl+!#?]@!#JhI!#?c&<f!%l\'O7O8S<g!#7-Mb!z+-\Q1]f0!#Jv-f0!#5M-h!#xy&1nQ9!0N/'f!%X,%gf3!#@?%of4!%WO%!#K>+S<i!#8$9b!#@A/<K!z~+!'0%$8O5S<!#`[}!s+$!#KS8!#qX-\Q!#q:/!v3,k!#KP,!#GZ9;wO1Q!#HC/!#K>3^!#K>6_!#K>=_O3S<l!#K>+l!#K>5`!#K>$c!$M/%!#JX'<OO2Q;p!#Jk+!$0o+2S<m!#Md8OO1S<n!#Ih3o!#Ih~!#Ih~!#Ih8!#DqE!#3%'S<pQ;s!#IZ\!wS&WO2Q;t!#IH<Q!#I#~Q9{Q<mQ<o!#?{~!#?{_u!#?{Cm!#H|~!#H|-<O!#Hv+!#pK~!#pK]p!$8?]!#5''!#l<8!$-r}!$-o~!$-o~!$-oE<U!#Us%q!#q#1!$-ocQ<W!wy,!#q:0!#MW~!#MW9!#I0-<O!#I&1<OQ!#Ho$r!#Ho7<O!#Hi%s!#HS&rO2S<t!#<C%s!#HM+<O!zd/O2S<uQ8XQ<sQ<t!sO3!#H[$v!#H[%s!#H[LrQ<v!#H[b<OQ<O!#m`&OO2!#HW%!#Gl0u!#Gl~!#Gl/!#G\[!#kC@U!#kCTq!#H-4!#F-_Q<h!#j#0h!y81Q!#EN<Q!#E,~!#E,=!#iZ-<kO2Q;!$06%!#BY:k!#fG+j!uT-!#i??a!#E#6b!#E#=bO3S<w!#E#+w!#E#5ce!$a[/g03Dl!st/!$ZD$!sw$O2S<xQ;TQ3JQ<xQ;V!s/'\!s/'_!s/'bQ2=Q<x!$Rf-S<yO4S<zeQ<zg03F;p,2fxQ2lg03GMQ;MQ2=Q5GQ:BQ:BO2!$Sa$:B!'@r&!#Uj%{!s<&85Q2=Q:B!t0%!$T4&!+rl4!+ro&!0V>7<|!s_4!0\f1!0Rp030O1S<}!sb%~!sw5!$Ue+!-KT4!t]-<~O1S=0O1S=!tX'=2!sj>!sd$!sH@!tx1=!teE!u]4!t]%3!s_J!t8+!sW;3!wY'3A!v1=!v=8kO1S=4!ss%S=5!s,%6!s,%7!tg>!u<%!sHB!sN+6O!u+7!tr<1Q=5O1S=!0[S1!v>9!uJ-!sW%S=9!t;H!sME!y^1!s_,4O1S=:O1S=;!sc%S=<O1!tCF!se%!sRC1!tH41Q!t8'!t5E!sa/!tA+:!sd7!yU,9!zp?!0_z2!uR?!s+%37O1S==!t<:!|V<!sWK1!s24!s//^!sl3!szT!s/'5x!sk[!uO/!s+%!z&$S=>!sx<!$cO=!s$CQ2=g03HVO1O5S=?Q3r!s%~!s%~!s%~!s%u7tO1S=@!x>;!s$~!s$~!s$AS=AQ3JQ2XQ2f!s/'Y!s/4fQ2=Q2X!{1,S=B!|>$?Q:BO1Q8wQ:BQ7uO2!s<6w!s<8}!s<785!s<87!&f=$!s<&!#AH/=CQ:DQ;NQ<yp+044!}|%!$o7h!~s-f!s62h!s62!$o7&!vr$!s;'`!sK'!~f>S=DQ7M!$o8$Q!,th&42Q35g03IaQ7zQ<|O1S=EQ!#CR+s!t2%:BQ!#CS':=!sF,4x!sF+7SQ4y!s40z!s40{!s40~!s4,k!s~'>!s/2g03K0S=FQ85Q7{!wu%:BQ7{!sE+L>g03MLS=Gg03NZQ1ug03OhS=HQ=FQ=GQ=GQ!']w%2!#76%S=IO1Q=Fg03Q6S=JQ7uQ1WO2Q7zg03RD!#7&,!s%4<}O1S=!-hl5S=!+ab$=MO2Q=Jg03Rb!&23&!yj%!%eB$S=Ng03T0S=O!to$Og03U>S=PQ1uQ=HQ=N!s:%VLQ=PQ5XQ=JQ=NQ1!$fa$!u@+!s%~!#9q1!s;2!s5F!#:B<!s$wS=Q!#Ys$yO2S=R!#lu$!#Z1'=RO!&kE$S=S!w_$Q=S!+zQ$=T!wU%UQ=N!vx&l!x0%V!y|&=U!s/'T!zu,7Z!{'/7[!s40\!s40]!s40^!s40_!s4+:@!s=-a!sK0b!s40c!s40d!s40e!s40f!s40g!s40h!s40i!#36$!#NU&!s$_Q3Jg03WZS=Wg03XfS=X!$y/-3!#f3%=V!&;E$=WQ=XQ7kQ;YQ50Q80!s=/!$zL$!sY+O!{q'MO2!$AY$!si77{O4Q2=Q=W!#90-YQ=!w#$;BQ!%,t'!%,c'!%,R'!%,A'!%,0'!%+w'!%+f'!%+U'!%+D';LQ!%+M13!1,p&:H!zZ%Z!ty%!sJ0!uM'!sB7w!s=84x!s=9y!s=9z!s=9{!s=9~!s=850!s=86:!s=87T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=%!%4]8!s$c!t<$SQ8;!s/'<!s/&;[!s/'^!s/'aQ2=Q;S!~D'S=[!sh'!#^7$;SO2S=\Q!%-A$!s|%8<!~{&\O1O3Q=[!sU&!s%%:BQ1ZO2S=]Q54O2S=^Q:BO2S=_Q5JQ!s4$!s/$]Q54Q5J!sV%!'su$O4!&nK%7!vQ%!sYEuO4!&{W%5!sYKq!t4'7}!sYKo!sY+w!sYKm!sY+u!vK&_!#8e/9S=`Q9yQ28Q5Gg03Z2S=aQ2?!&W'$2S=b!t#$!s9+Q!sU$O4S=cO2Q1IQ=bg03[AQ2lQ=?Q=AQ2YQ=BQ=Cg03\HQ33!#H+%!$X]$=DO2Q<yO5Q!&X6&8Q=cO3dQ2Zg03]ZS=dQ16f0O1Q16f1O!&Vg'6f2O1f1f0!&r~'5Nf3f2O2!s/%1O2O3S=e!#hc$!sI,!&6Y$!s/$0O2!sc&6f3O1!sA$!,<i&=fQ=e!sB&4O1!t$$!sB&g03^8!,dP%3f0n20!#f=&12!s-%0i2f2b!#ha$fi2g2b!+Z:$g!s+$PS=gQ!uM4=fpB112!s+%g!s+$PS=hf0Q1<Q34Q1RQ33O1S=i!'9y&3O!+/t&5N!sK%!uO$Q1<Q=iO2O3d!'+e%Sf4f3!u#&L!,LU+1\g03^\S=j!%<p%5!%<pt2!s6,f!s62h!s62!#L_&2O!#L_22O!%<pM=kg03_gQ=`O1S=l!y6%\Q!1:'&Q!19~$3a1g03b?Q:Dg03cMO2Q=lO2O!17f%=m!&W'%1J!yG%S=n!&\{%!/A=5!vh%dVS=o!#kk%3Q=kQ=`O4!,PN34!/CP%4!/CP%!s@&f!&YC&!u5$e`!u5&pO2O1g03fhS=qQ=k!s_$g03h5!sG&rO!sn%!+sf&!yw$>!,V:-1\Q!xO+6!xOu3!xO23!xO23!xO53!xO43!xOPsQ!xE0!wr+!wi+8!wi8Q!wd+4Q=s!wd:6!wd&4!wd:sQ!wZ%Q=qQ=s!ss&!wK9!,VNH48!t@&6!si$S=t!,VQY47!,VQ&45!,VQS4:!{K%uO!,VTO!yt18!ytu5!yt25!yt25!yt55!yt45!ytPv!yt=!v=3!yk06Q=v!yk/=t!yT5v!yT/v!s\&!yT3!vr09!vru6!vr26!vr26!vr56!vr46!vrPwQ=lf1!vr5!z=+;!}hB7Q=w!}h:!/ND%47!}h11!w:'w!w:/w!ss&!w:1!}`J<!t8&:!}`&x!}`[;!}`+9!}`U>!}`%y!}`P!yf+;!yfu8!yf28!yf28!yf58!yf48!yfNQ=lf3!yc51Jf6!v:%zQ!v=3!yc0:!v&&<!v&u9!v&29!v&29!v&59!v&49!|jP{!#3{/x!{g+4!{g'{!{g/{!uw%!{g3!vi57!vi%|!z4&?!}WB;!vr&=!vru:!vr2:!vr2:!vr5:!vr4:!vrP}!#3r9=!~`&;!#3r05!w1'}!w1/}!sP%!w10!#3pI@!t6&>!#3p%~!#3pZ?!#3p'=!#3pT!0\eU!yZ19!$8?$!ss$A!yWB>!yW&@!yWu=!yW2=!yW2!s6,;3!yK0=!yKO>0!}?0~!y4+8!y4&>0!y4->0!uk%!y41!v//?!v/&A!v/u>!v/2>!v/2>!|`5>!|`4>!v;P1!|`:!/T-%4?!|`19!vR'1!vR/1!sP%!vR-!|^J!0^q%4!0^q$S>2!|^[!0^t'4!0^tT4!0^tT!x{+A!x{&C!x{u@!x{2@!x{2@!x{5@!x{4@!#=UO!xx,>2!xa+<Q!'0'-D!u_uA!u_2A!u_2A!u_5A!u_4A!{\P3!z|/3p!z@$!z|0!zg3!/ZC%4!/ZC$S>4!v=+=Q1R!#}N$>5g03i>S>6Q!s%'!sY%;~g03jFS>7Q5!$g5->8O3Q1RQ9sO1S>9Q>7!#n]&g03kCS>:Q8NQ48Q1o!u\&BO!'pj'WO2S>;O2Q=LO2S><!%kf$!sC%5!t+$=!z}$3Q;~Q!tH&jO2S>>O3Q<n!t;2`S>?g03l>S>@g03l[S>AQ1uQ42Q48Q>@Q>@Q=IQ><O2Q1oQ!+vG%\Q!&;\'B!$x;$!$d6&Y!+fx1!tf%4uO2S>BO2O2S>CQ>:!t'$!u\%2Q!s8%1oQ8NQ1oQ>C!&9k$!uN$=Q!uS,yO2S>DO2S>EO2!sJ%!-<p+!vx&FO2Q!sE%!s@%eO2S>GO2S>H!u8%>HQ!tW%O2Q>CO2Q1l!vM&!xq%S>I!$QG'!{y&!xb2!{y+E!{yuB!{y2B!{y2B!{y5B!{y4B!{yPJQ=E!{y+J!zw%=Y!{y>F!{y&D!{y&K!v=+>Q>5Q!{l2D!zE$8O3S>LQ!{R0Q!{M5CO1Q!{B-M!xr%!{7%S>N!{:&!{/4Q>?!zi$!zx8M!zx;C!zxA!zm'O!zm4O!zm1O!zm3!zb%P!zb'!zR%PO2Q!zG%Q!zG&Q!zG-O!zG+S>R!wB+!#:7$ef0O1Q>I!/t`%9sQ1Z!w\5!-b]%4E!#=N0?!wY6E!wY'!%:I&!wZ@D!wZ1S!wZ/!wWXS!wW;D!wWIT!wW4T!wW1T!wW9U!wW1U!wW+V!wW&V!wW-T!~x5!~s$@!+'B,!$u9$!#3'%!{l<LQ<SQ!zz4!xS,Q=gQ!#ml&!1~k$<|!-C{$>WQ>5!$^H&|O!#mr0>W!#mr'>5!#mr/!#Ie&!sr,Q1P!s2%!2M3$>XQ>5O3Q8HQ1=Q>5Q1=!yf5!/kz%4!/kz$S>Y!uV+Af0!yh3G!yh+<S!ydAF!yd1Z!yd9S>[!ygNZO2S>\!yj9!%N9$>]!ymE^!ym4^!ym1^!ym9_!ym1_!ym+`!ym&`!ym-^!ym:;f1Q>Wf0!yf+!wP-!0x;%4F!~81@Q>W!wN3F!wNLE!wN1a!~4da!~4;E!~4Ib!wE4b!wE1b!wE9c!wE1c!wE+d!wE&d!wE-b!wE5Q!2C:$>]Q2X!wB5J!wB&H!wB1B!wB6H!wBLG!wB1e!wBde!wB-!%,N+!w2=f!w24f!w21f!w29g!w21g!w2+h!w2&h!w2-f!{Q<0Q2YQ!2F1'>]Q2YO3Q!&Ya-GO!+M['!s>0!~+$!s^&!yz/!sV$!sm$!#~O'mi!s]2p+046O4!#7X+!#5$,!x='!#3|H\!x9$!w'&>BO2S>iO2S>j!vu4j!vu1j!vu9k!vu1k!vu+l!vu&l!vu-j!{%6!,nt0!yv$!,p<5!s>%N!s>9!,p<5!sV%W!sV:P!s>:!,p<1!sk%!,p</!#UyI!/|9%4!/|9$S>m!#UyZ!/|<'4!/|<T4!/|<RM!us0H!wP'!'iy%!s;$IO1!#CH+>m!zD+E!#3[5K!#3[Df0!#3S-n!#GY0o!#3VWnO2Q!{9%p!{94p!{91p!{99q!{91q!{9+r!{9&r!{9-p!{9+S>s!#BM22!,{`$!#;^5!1-`%4J!#7B0D!ve6J!#7BF_!vf/t!#7;ct!vc+u!vc4u!vc1u!vc9v!vc1v!vc+w!vc&w!vc-u!~v6!%^0$2a!z7&JO1!,9y$!s0$!#S;&!$}p$I!#91+!$O},!2N|$!$Np%>x!w['!+6_&_!sa+Q2af0!t'&K!t'0!s\46^!s\/!xL$!sU9!#Fw$>xO2!sT/!sf$!sU0d!uK,fOO6!uc,f1O6Q2!s4'p+048O!2SK+!u~'!t@$!y:$!#3^QM!zC$!uh%<g03nIS>y!-;4]p+04N!t#,!#9X';{f0!%n,5L!w]$2S>zO!-6J,>z!$S]$!&1-~!&1-2!%m<A2iQ!&/p'!&-~E!we$<JQ<JO3pB!&-L+!+<1xS>{!s/$DOC!xnSN!#3c%M!#X0+|g03ocS>}!x00O2O<g041ES>~!y6bO!tB&N!tB+?0Q!t=%M!#^E,?!%QA,!%h~$2mO1S?2Q?2!yc8M!yc&?3O1S?4!yf,?!sw&5!yi~!yiR!,9-$!&61+L!%NB'!ytJf0!%Mv%Y!#=q%124Q!+Y<xS?!sw%DQ?4Q!vc~!vc8!%SCa2O!%SC$?7!v}&S?8!%I;e!2eY'!sSD2MQ!tJ+!%wZDS?9!xP$!+'8&0!+N>&?:Q!%2S'!2i-$!+WH$VO!%BM1S?;!%Ro-p+04RO!t2%!%=Px!&$#%NQ?2Q1LQ5_O1S?<O2!#;8'!sA%>=O2S?=Q?=O3eOG!#4VROQ>6Q?0!#A11?!v9$>O3g042ZS??Q?1g044@S?@Q1Zg045XS?AQ?1O1Q1Yg047=S?BQ?2O1S?CO4O2O<Q!#;7cP!#C'+O!#5&+DQ<SQ?>O3S?EQ??!#58%N!#58-FQ!tv$Q?AQ?F!#5=$!td%S?GQ1j!#;|:N!#5?&H!#;|-?HO1O2Q!#8Z&S?I!#8]T!u@$?E!#DX'>}Q!tX$!vF%!#8GbQ!#FN/P!vI,J!vI'!#^z'?K!tJ$!vT'!%C>,S?L!vT-LO1S?M!vW,!#s,$?N!%Cq,Q>xQ>x!vg8O!vg'OO1S?P!vj-O!s>%Q!#?k~!#?kQUQ2i!%V<+!#?kKhQ<h!#8o~12CS?R!s/$DQ?PQ!vR~!vR8!#8o8!#84D<Z!%V>C!#7bRS!zT$:Q!%`Y%!-dy+!#7M6T!#7M2TO2S?!+:4$!#7P~8NQ>xQ!#7H2>x!#7H%VQ?V!#7HW!~;$?K!#Pk2xO2S?WO3Q??Q?N!}p-N!#Mx+Q?BQ>xO1S?X!#79$g048SS?Y!tOPR!#S72Q!#3g+Z!#3g2Q<nQ?WO3S?[!#3l$!#3r+P!#3r-\!u$-\O1S?]!#3r3^!sI-^!uK/!uC$S?_g049gS?`Q?`!t-&YQ>:!#N|%PO1!#TO$3!s_+!s?+O3S?af0!#Q&%>x!~4'C!u%3Q!u%/b!t^-bO1S?c!u%4d!sI-d!u%4!t+548Q!&2P/?eO2S?f!sl+!sL$!#:^%BQ>:f0!uJ%1S?g!u{%h!sj$!t5&!so-iO2!tZ-h!y&0f0O1!x~$!#SS%g04;:S?jQ1CQ45!u}0!wn-!vs'!uj&S?kO2S?l!&]N$!xV1!u=%m!sa8BQ>:!{|'O1O4S?nO2S?oQ?iO2S?p!s['k!v[0!s<'n!s<0S?qQ!u,%1ZQ1C!tT$lQ?oQ1jQ?iQ!uH2?\Q?mQ?kQ?n!s\2!tn$!za0Q?!,Rq$C!u1%2!~B&!uO%rO:Q28Q45Q?nO2O!,nn&!u7%s!sC,q!sC$!yo&_!tQ$p!w[-o!y74O3e!zc,f5!#W6%!sc%aO3eO?!#3CRRQ?[Q?a!~X$;XS?tfLp+04S!~13R!~1,u!~1;Q!|x+Q!|x0Q!|x&S?v!|{4Q!|{%wf0g04=7S?x!u%,!#@c'spp+04TfLQ!2vu%!2xJ&!2x<'!2wv'!2wX'3UQ!2w9-S?yp+04OfDQ2ZO:!#z\%!#e|$TQ!2|H$=!#f=$f!+E[$!#n,$S?zp!#Dk$JfL!sN$fDQ3>Q28!$gc$Q3>Q?y!#JH${O2O6!#@{5Q!#@{&|O1S?}!#@{,|!s>%~!%l,~!%l,R!#Ry$68Q68O3Q2i!%l8E!#:k$?iQ1jO3!%lCxS@!s}%!,y$&1!#94,!#5f;?v!#4v$S@1Q!#5G0@1!#;K0!zK,!sW&2O!'$F$e!t>-w!s:+?}Q!w{D!wo/!x/0;Q63Q!,#r'!#BL`!+lN,9_!#A^C@3!xO$aQ1\Q2_!'wh%m!#AX3@!+lN+`!#AX$W!#R#~Q1!0|{&1hQ@2O1S@5!#Sn$@5!tm&e!sJ0?wO1S@6!sJ&6!sJ'p+04G!waH!#G/~!#G/'8n!wa+!+q1DS@!+l+$\Q90Q;4!,=|3S@8f!/;b+4`O1!w_%U!w_~!w_%!#XG$rQ1s!wb$O1S@!'@y%@9Q1v!wd,!sO-?w!sO%!'@y%@:!sO'O;!#weEfNQ>XQ1=eS@;!#9}2T!#9}'@<!#9};3!$fw1KQ1<Q39!$49+39O2dO3Q1=ef!37F%@=!#xlWUf0g04>LS@>!#;D+S!#;D/S!#;D&@?!#;D3SO1O3S@!/|y11!$Y#&1Q1QO!35_%@A!sA3!37Y1!3\r&!#Ci&dO3S@BO!37j&3A!uv-A!uv+O3S@C!t$83E!s{,3E!sv&D!t]+EQ!$|1/!#<d%@B!s/&1!35w03L!ss-L!tL%!sF&X!sO1P!sO-P!sO0!sF%S!sF-S!sF51c!v%-c!sF/@DQ!36b4!$}w&@F!uw&3YQ1JfPf1O2S@G!#}QL!{>GO!#yR5U!{7,H!{7A!$$NYVf0Q!z[/T!z[0T!#Ls:T!zX%!2&VQfQ!$%#N!$'QI!1r}%4!1r}_4!1r}'4!1r}T4Z!$ZIS!xw@Q!xw6W!xw,J!xwxX!xw2V!xw0V!xw;V!xw%K!vS$3\O2S@L!uh,!u[>R!u[6X!u[,M!#7eH2Q!3Gj+@N!uoXY!uo2W!uo0W!#7E'O!ur4W!ur%PO1O<S@!+Zd$!3HM92O5S@RQ!#6G-2Q!3H?+@S!sA3@O2Q3BO3S@T!sA3!3F{'@U!zM01Jf4!#4G$VQ1JfT!s2%W!zVC!|uJ!1vf%4!1vf_4!1vf'4!1vfT4!1vfQS@Xf0!z:8T!z:6Z!z:,Y!z:I4!z:/Z!v,\!z:/Y!z:0Y!z:+[!z:4!+nU$@\!z:%!+__$H!y@04!yv/^!sA3!yv,_!sA3!yv,`!wN0=zQ1JfV!ym%a!wN=!w65U!w66[!w6,b!w6I5Q3:f!0Wy$S@c!w6X\f1!w60Z!w60Z!#5;:Z!w3%dO1S@e!zt%!~G;!tk$f!vq05!wO/g!sA3!wO,h!sA3!wO,i!wO1|Q!3?L:!$@OK!1|Y%4!1|Y_4!1|Y'4!1|YT4!1|YQS@jf0!yo2W!yo6]!yo,k!yoI7Q3:f!s:%S@l!v#Z4!yo0]!yo0]!yo;]O1O3O1S@m!ylA8O5S@n!y608!yl/o!sA3!yl,p!sA3!yl,q!#952!%=,$@rQ1Jf!3ur$@s!y~<!vCU`f5!vC0^!vC0^!vC;^!vC't!vCA9O5S@u!ue09!vC/v!sA3!vC,w!sA3!vC,x!vC3;!v7%yQ1Jf[!s2%z!vC9!}AJd!}A&b!}A`c!}A+a!}AUf!}AS{f0!toSbf7!xl0`!xl0`!xl;`!xl'|!xlA<O5S@}!x60<!xl/~!sA3!xl+A0!sA3!xl+A1!xl3!%;V$A2Q1Jf^!s2%3!xl:!t{>=O5SA4!tE0=!t{-A5!sA3!t{,6!sA3!t{,7!t{3?!to%8Q1Jf_!s2%9!t{7!zgJh!zg&f!zg`g!zg+e!zgUj!zgRA:f0!wL<?O5SA;!vn0@!wL/<!sA3!wL,=!sA3!wL,>!wL3B!w@%?Q1Jfb!s2%@!wL8!sy/A!tW/A!sA3!tW,B!sA3!tW,C!tW3C!tK%DQ1Jfc!s2%E!tW5!x{Jl!x{&j!x{`k!x{+i!x{Un!x{SFf!0$&+fC!w$/G!ve0D!w$/H!sA3!w$,I!w$3F!vt%JQ1Jff!s2%K!w$6!sw/E!t:/L!sA3!t:,M!t:3G!t-%NQ1Jfg!s2%O!t:3!x:I50!x:&n!x:`o!x:+m!x:T52!x:SP!x:/G!vc/Q!vc0H!vc/R!vc3J!vW%SQ1Jfj!s2%T!vc4!su/I!su/!#T-03ZQ1Jfk!sl%V!sl1!wOJ4!wO%52!wO_53!wO'51!wOU6!wOSW!wO/K!v=/X!w43N!v:%YQ1Jf!}s$SAZ!t91g04?_SA[!vKG!0za%5!0za$SA\!vN[!0zd'5!0zdT59!u>%]!vQKfMQA[!uL>!%aI%5!%aI$SA^!#Km'N!#Vn,A_!u`X5!u`+3O1O<SA`!sk$!#;f9NO5SAa!{e0N!,F{$Ab!xQ&c!sD3!}=,d!sA3!y/,e!vi0@G!vi&8!vi%f!viCfIQ9{!vX5!%ia%5!#O0%Ag!vX+MQ3:f!0cu$SAh!vXX4fI!vX&2!vX%i!vX?MO5SAj!uw0M!#9e-k!sA3!vU,l!sA3!vU,m!z@1[!vU&!%m95SAnO2SAoO2SApO2SAqO2SArO2g04@9SAsQ2lQ!v?-m!#SN453!#SN&!#SK@AhfXfEO6Q9{QAiQArQ8HQ1C!#Ia-52!#Ia-52!#Ia9!vx$3O1Q1C!{>UJf0O<i2h1d!y:$hfA!wu,g04AFSAt!t2'!tz%jQAq!,Mq$AkQApf9!s1$lQAof5!s1$mQAnf!#Iw&!$2/&fo!zc%u!s5$I!$2-%!z}&2O!$:r&;fgf1g04B`f1Q?yQ3WQ2Zf0O5SAvO2Q3[Q5QO6i2i2Hr!sW$i!s+$<!+A\2i2j4Hfr!{_%ji2k3B18!s3$k!'U;$n2!-}g$01012!s/$0!%=w$Si2l2B!%xW$l!sR'1!sR<m3B1!s3%m!t#En3HR!ta%n!sSEo3HD!sS%o!sSEp4Hms!sT%p!u'Eq2M!sR%q!t$712?!sR-r2!u%&r!sR?212Oi2s2H!$$~$si2t4HDI!s@%ti2u4HDI!$'#$!&pD$t!s2/i2v2Ez!s2$vi2w3Hms!s3$wi2x1W!tL$xf0O1!$z:2HO!${B8H!${B9!sV$W!sV:P!s>:!${B2!sk$!${B0!s]2I!te:I!te:I!te:I!te:I!te7I!te2!#KUIO!#FA%M!#84%w!#FDZN!#FD'L!#KXT!#z~O!0LY'Z!$uY,!w6$!$}#-KO!$}#,Aw!#7Y'G!#7Y0|Q<SQ!$|@3!$zO34Q1N!$zO8N!v_&L!#dJ0F!#e85L!#8h-!$zO:N!$zO,Ax!$zObAx!$zO&AyQ!$zO1!s8%!$zO'Ay!$zO7AzO!$zO-!s5$>GO2SA{O2!s^${!$zO+AyO!$zOCLO!$zO&LO!$zOC!&`c11Q;XO!&JS1O1SA|O!$zc1N!su+!$zc-M!t?0!s\4!$zc2Nf0!sU9!$JV$A!%B\+!sT$!$zc0A|!$zc+LO1fQ!$zc'L!$zc/L!$9$$:!$zc1LO1!t@%!$sz$!}BQOp!$yl'!$fMg!sz,!#?`';{f0Q!$e$X?DQ?F!$dmh?JQ?L!$ul/;YQ;Yf0!$__%!$q_+!$_nu?9Q?;Q!$]8~!$]8+;Y!$]83;Y!#{'$A}QA}!$]8]J!#4<1;YO2SA~!$]8%!$h&'!$gz$BQ;YO1SB0!$mAjR!tR$ZQ<SQA~O3SB1!$We0]Q1YQ!t=%SB2!$lr=P!$O4%B3O!$lr,B3!$lr0B4!zpU!tq$B1!#6{'>}Q!tX$!$lrh!$U%&!$Tn$!w>$!t7&SB5!$M`&!$]Y'c!v,,!$]Q$B6!$lH-A|QA|f0!$H<%!$hT+!$HKu?SQ!$f14VO2SB!/J@$!{w~Q8NQA|!{w4A|!{w%B8QB8!{wX!wR$B5!#<M1A|O2SB9!{w%B6!$Qd+B6O!$Qd/A|O1SB:!|%&!$f+QT!#>l2S!#|~'B;!y13Q<nQB9O3SB<!$b{2R!#9z'2SB=!t{-=O1SB>!yV4?!sI-?!uF-!u>%SB@!#t$+R!#t$/R!#t$:RO1O3SBA!$f#'A|Q1!$f#9S!t|/B!tY-BO1SBC!t|4D!sI-D!t|4!t+5?eO2SBE!$W//S!#8x$!$e`%BF!$W&1BFO!$eK>Q!$eF7!w0-!v:'!u1&SBGO2SBH!$eF4R!tl&I!sa7!$eF$!{9&O1O4SBJO2SBK!$c5$B!#7>&BG!uz0!s<'J!s<0SBM!$eF2BHQBK!$eF8B=QBIQBGQBJ!$eF5R!y{0!$eF/RO2Q!$e;,BJO2O:Q!$e0,BM!$e0,B@!t;$!$z[,BK!x@4!$e0+R!$e0/B@QBA!$e0WTQB<QBAO<Q?tfNp+04U!}0,!$Qt$!|x7Q@@f0Q!$d5=VfNQ!$cS$QfF!$cS4V!#]]$!$c=$PQAbfFQ3>Q!$b{;S!#:m&NO1SBO!#:p,N!s>%PQ!$_a=!{X:BQ@?!$_0%BQ!{]3QO!$_a5S!$_a'B!zW$!$_a0@@!s:+BOQBP!$_aq@3Q!$^2,b!#9Y$YO!$^2~!$^2-BRO1SBSO2Q1gQBS!$^27@@O1SBT!sJ&T!$^2-I!v2H!#<eR@7Q!$\b0b!$\b&!$aC~!$aC$!$\9,BRO1O1SB!/Cq%BU!$\b:@@!sO%V!sO&V!$\bPPQ!$\[4V!#;_+W!}e<35O5Q!$\+YW!$DL1U!#;>/U!$DL&BX!#;A3U!#;A$!$H21!$[j$!$Zn$!$Z?$!$W~1!3RNQ!vWG!$R&0!$Qr$!vG=3;O3Q!$PO-!t9%!#\2I!12h%4!12h_4!12h'4!12hT4!12hU!v\?S!#Z\5Y!z5,Z!vlF!uwUZ!z52X!z50X!#BM:X!z2%!4OxRU!vP?SB\!vS,!vF>!$O70!$O#$!}E>!$V#%!$MM$!$TE$!$T0$!$Ss$!$S^1@VQ!$L]>!tm%!zaJ!15T%4!15T_4!15T'4!15TT4!15TQSB]!$SL9V!z[6\!z[,^!wKBZ!uq\!z[/[!z[0[!#5j'_!z^4[!z^%`O1O<SB!#{]$H!x]$^!s+$_!s+$!$RQ6Xf1O2SBb!vS=!v;5!$K`0!$KP$!v'>!$R,X^!$R,1\!v'0\!}`;\!$B1%Bc!yR%!$Qf$!$QQ$!$Q<$!$Q#41Jf!/T_$Bd!u};!{iJ!1:0%4!1:0_4!1:0'4!1:0T4!1:0QSBe!$Q03Y!{c6_!{c,f!x^B!$PtXa!$Pt1_!x^0_!x^;_!x^'g!x^&n!s+$o!s+$p!s+$!$Oq0@rQ!4fG<!u-Vbf5Q!$I6&!$N`$!$NK$!$N6$!$My1!$Mp$!5Bs$Bh!tT9!z%Jf!z%&d!z%`e!z%+c!z%Uh!z%Si!$MpTd!$Mp1b!y,0b!y,;b!y,'j!w`&}!s+$~Q1\Q!$M&$!$Lm1A2Q!4f8:!sT$4!s+$5!s+$6!s+$!$KX0!$KO$a!xH%!4aJ7!xFJj!xF&h!xF`i!xF+g!xFUl!xFSlf0Q!$K3$!$Jv$!$Ja$!$JL1A?Q!4d[8!sR$A!s+$!v1$!$IS1!$IJ$e!vx%!4[95!vvJn!vv&l!vv`m!vv+k!$<=T0!vvSnf0Q!$I5$!$Hx$!$Hc1AJQ!4c76!sP$L!s+$!$H#0!$Gv$i!vh%!4V]3!vfI52!$:$%0!vf_51!vf+o!vfU4!vfSpf0Q!$Ga$!$GL1ASQ!4a|4!sN$!$F}6m!vX%q!sW1!vV?A^!v?+!$?u$!u[G!$>cD!uR/rf0Q!$Ed1AYQ!4`#2Q!$EMH!&r`%5!&r`$SBs!xN[!3B%'5!3B%T5!$bd$Bt!u}K!$EMB!&~V%5!&~V%BuQ!$E9Y!&~V'55!#H8$v!xH$a!s+$c!s+$d!s+$!$D39!$hR$Bw!uOC!$D3-A\Q!$C]Y6!$C]'4!t|%x!tj$j!s+$k!s+$l!s+$!$BZ3!$Ih2SByO2SBzO2SB{O2SB|O2SB}O2Q!$BL%\!#Dj'o!$BL55!#Dj&!#Dg@!$BL-BxQB}!$BL54!#>=-54!$BL:4!$BL[7!$BL$!wN$!$BG+4O1Q!$BB$4!$BB,B|!$BB'B{!$BB'Bz!$BB'By!$BB4q!xr%~Q!$BB3:!$BB/if1Q!$B--!s=$!$B$9!s<$j!s+$!$AqC!s+$!$AkC!s+$m!srHn!sLHo!sLHp!tfH!$AHC!s+$!$ABC!s+$!$@S$!$@x/!s24v!s+$w!s|$!$@r7J!$>s9JO!$>s8J!$>s9J!$>s6!sk$!$>s-!s[2K!tK:K!tK:K!tK:K!tK7K!tK0!#BII!38p%4!38p$SC0!#BLZ!38s'4!38sT4!38sT!uo/L!vt'!$@>-MO!$@>,C0!#5K'I!#5K/!%vC$!$@>D6Q3L!$@>8!4=u%4!4=u%!t5'H!t510!$@1=3L!$@1,C1!$@1bC1!$@1&C2!$@12!s8%!$@1'C2!$@17C3O!$@1-!s5$>GO2SC4O2!s^$4!$@1+C2O!$@1CN!$@1'!%k[,O!&;Z<!$@104!1z;5SC!wb+!t;&3L!su+!$@1-O!t?0!s\4!$@113L!$@1/!sU-!$07$C5O!$@1,3L!$@10C5!$@1+NO1fS!$@1'N!$@1/N!#tO$<!$@11NO1!t@%!$>W$!}5QQp!$??'!$9=g!sz,!#=E';{f0Q!$8?X?ZQ?\!$8+h?uQ?b!&6w24bO1SC6QC6!$7S+!$@9'!$7Sv9Q?;Q!$7@~!$7@+C6!$7@3C6!#h+$C7QC7!$7@\!$;i$!#3\,C6O2SC8!$@9%!$;k0?BQC6O1SC9!$@9jTQ>6Q!$72$C8O3SC:!$2X/!$6Z$!t=%SC;!$@9=R!$+J%C<O!$@9,C<!$@90C=!zxU!tq$C:!#7''>}Q!tX$!$@9h!$07&!$04$!w>$!t7&SC>!$-8&!$7k&!$7c$!v,%!$7c$C?!$@9-C5QC5f0!$&C%!$@9'!$&Rv!$@97XO2SC@!tD$!{w~!{w$5!{w55!{w&AQCA!{wX!wR$C>!#<U1C5O2SCB!{w%C!$=q,C?!$2<0C5O1SCC!$@9XV!#>g+!%Xl$!xy/Q<nQCBO3SCD!$<}2T!#9r'2SC!$4P+QCEO1SCF!yF4G!sI-G!u6-!u-%SCHQ@I!$?K'C5Q1!$?K9U!tF/!$<\+QCIO1SCJ!tF4K!sI-K!tF4!t+5?eO2SCL!$6q/UO!$?K-CM!$6l1CMO!$?KTC!$7|0T!t1%C9O4SCNO2SCO!$?K4T!tl&P!sa7!$?K$!zK&O1O4SCQO2SCR!$?K$CS!s[&CN!uz0!s<'Q!s<0SCT!$?K2COQCR!$?K8CEQCPQCNQCQ!$?K5T!yE0!$?K/T!$?K0CQ!$?K2CT!$?K,CH!t;$S!w@-R!x@4!$?K+T!$?K/!yw$!$?KWVQCDQ@I!$?K$Pp+04!#H',!$4d$!|B7QBY!$?K@XfP!$?K%SfH!$?K4X!$?K-RQ1JfP!%{b$H!$?R?U!#:-&UO1SCV!#:1,U!s>%W!$?R>!{_:BQBX!$>y%CX!{d3XO!$?R5U!$?R'CYO!$?R3B!s:,CVQCW!$?R~4d!#8r$[O!$?R~!$?R-CYO1SCZ!$;k$CZ!$?R7B!sJ$[!sJ&[!$?R-K!v2H!$?Rcd!$?R&!$Bc~!$Bc$!$?%,CY!#MX$\!up&\!$?R:B!sO&]!sO&]!$?RPR!$?R/!%d8$!}\83!$?B-!%b^$!$>#F!%aID!#V0+!t~G!$:C0!$:3$!t~=3;O3Q!$7}-!t9%Q!%`;$!t6?!%\40!%[|$!t6B!#Z,T\f0Q@eO<Q3^O2SC^!tv,!th>!$5`0!$5P$!wx>!$9u%!$42$!$9uF!$4%>!tm%Q@j!$7L9X!$-g5^!$-g'C_!tzB!$7LX_f0Q@mO<SC!%3g$!$6fE!%Vh<O!$6]5!$150!$0}$!u<>!$6]X`f1Q!%Vs&!$5zF!%U^:O2Q@{!$3H3[!w_6a!w_,a!uIB!$3HXc!$3H1aQ!$,A-a!$,A:a!$,A%Cb!$3HL!%Rv:O!$3HVdf5Q!$-f'!$3HE!%RF8O2Q!%Ow$!tKQf!$0n1d!vS0d!vS;d!vS'c!$0nL!%P$8O!$0nK!%O76O2QAF!$-<I!%Ku6O!$-<E!%KA4O2QAP!$'bC!%H<4O!$'b?!%G~2O2QAW!$%0=!%E62O!$%09A!'vj2!#;>=Bu!#9S'!#{c$!#kvF!#{WD!$%#,Cd!$%#71Jfrf1O2SCe!t|2!$%0H!3=f%5!3=f$SCf!$%0Z!3=i'5!3=iT5=!u9%g!v-K!$%0B:!uL&8!uL&h!$%0Z9!uL+7O1O<SCi!yB$!$%0K!,n7$C!5zzC!$%0-Bs!$%0Z8!$%0'6!t|%!$$|$!$%0E!$,K2SClO2SCmO2SCnO2SCoO2SCp!$%0'Bs!#:R'q!$%057!#:R&!#:O@!$%0-CkQCp!$%056!#6W-56!$%0:6!$%0[9!$%076!$%0'6!$%0,Co!$%0'Cn!$%0'Cm!$%0'Cl!$%04s!xr%qQ!$%03<!$%0/k!$%0~!$%0~!$%0~!$%0~!$%0]LO!$#K8L!$#K9L!$#K6!sk$!$#K+!sY2M!t1:M!t1:M!t17M!t1-!$$TIS!#|s%Q!#6:%r!#MMZR!$$T'P!$$TTU!$$T_N!vZ'!$$T-OO!$$T-r!#4o'K!$#E0Z!$$TH8Q1!'Qu9R!v_&P!$$T0J!t51J!$$T=1W!$$T-s!$$Tcs!$$T't!$$T3t!$$T0t!$$T8uO!$$T/u!$$T'vO!$$T$v!$$T,tO!$$TCP!$$T'PO!%A_F2!%Ak32Q3D!#YI$w!$$a6!'=Q3W!t&+!$$a-Q!tL0C!'=QBW!$$a0!'=Q2C!'=Q0W!$$a1!'=Q,PO1fU!$$a'P!$$a/P!#]^$>!$$a1PO1!t@%!$#/$!#zBQp!$#o'!#yeg!sz,!#<v';{f0Q!#xgXB;QB=!#xTh@<QBB!$$a2CwO1SCyQCy!#w{+!$$a&!#w{w9Q?;Q!#wh~!#wh,y!#wh4y!#wh%zQCz!#wh\!#|9$!#wh-yO2SC{!%8{%!#|;0?BQCyO1SC|!$$ajVQ!#wj+{O3SC!#sn0!#w:%!t=$SC~!$$a=T!#mY%D0O!$$a,D0!$$a0D1!zxU!tq$C}!#78'>}Q!tX$!$$ah!#8|&!#qJ%{!$$a,D!#vG&!#y%'!#xy%|!#xy+D3!$$a/xQCxf0!#kR%!$$a'!#kav!$$a7ZO2SD!0`Q-!{w}!'%#4C!'%#%D5QD5!{wX!wR$D2!$$a2xO2SD6!{w%D3!#sK+D3!#sK0CxO1SD7!$$aXX!#>t+!%%b$!xy/Q<nQD6O3SD8!#~;2V!#9r'2SD9!tk-9O1SD:!yF4;!sI-;!u6-!u-%SD<Q@K!$$a+!'$/<!,V%,SD!%C+,D=O1SD>!tF4!$+9,D?!tF4!t+5?eO2SD@!#x$/WO!$$a-DA!#w{1DAO!$$aT!vR-p!&WU%!u1&SDBO2SDC!$$a4V!tl&D!sa7!$$a%!'#N,DEO2SD!%C+$SD!$,&&DB!uz0!s<'E!s<0SDH!$$a2DCQDF!$$a8D9QDDQDBQDE!$$a5V!yE0!$$a/V!$$a0DE!$$a2DH!$$a,D<!t;$!$/C,DF!x@4!$$a+V!$$a/!yw$!$$aWXQD8Q@K!$$a$Rp+04Y!|B-M!|B;Q@P!$$a@ZfR!$$a%UfJ!$$a4Z!$$a-TQ1JfR!$$a$J!$$a?W!#:-&IO1SD!1c9,D!+n^$DK!$$a>!{_:BQ@O!$$0%DL!{d3LO!$$a5W!$$a'DMO!%A54P!s:+DJQDK!$$a~4f!#8r$]!$$a~!$$a/DMO1SDN!#|z$DN!%A58PO1SD!,b:%DO!$$a-M!v2H!$$acf!$$a&[!$$a~!$$a2D!/&j$DP!up&P!%A5;P!sO%Q!sO&Q!$$aPT!$$a0Y!}\<!$$a0]Q!$$aJa!#V=L!t~G!$#Q7!t~<3;O3Q!#~i-!t9%Q!%5P$!t6?!%2D6!t6B!#Z:T^f0Q!%1a&!#niG!%1X;SDR!$%FG!$#Z0!$#J%!x]=!$%F%!#~j$!%<=Gs!x]CQBe!$%F9Z!#|e5`!#|e'DS!tzB!$%FXaf0QBgO<SD!&kT$!$%FE!6op>!uL5!$#30!#~{%!u<=!$%FXbf1!%1=+!$%FE!%14:O2QBi!$%F3]!w_6c!w_,U!uIB!$%FXe!$%F1cQ!#}q-c!#}q:c!#}q%DV!$%FL!6ns<!u-Vff5Q!$#>'!$%FE!%0=8O2QBl!$%FTh!$%F1f!vS0f!vS;f!vS'W!%36M!u-;1!$%FH!%/36O2Q!%+d$!%0\F!6h{7!sR$!$%F?!%+i4O2Q!%&B$!%-&@!%1361!$%F<!%&G2O2Q!%$|$!%'P:!6b'3!sN$!$%F3B!6UM1!#;{>Ch!#:8'!#{y$!#9[FC!6wiMSDX!%'G8!w'2!$%=I!+j5%5!+j5$SDY!$%=Z<!#~o':!$%=T!&_B$DZ!u}K!$%=B!+x=%5!+x=%D[!$%=Z!+x='59O1O<SD\!y9$!$%=K!&ch$D!&L?C!$%=-Cf!$%=Z:!$%='8!t|%^!tj$!$%=E!$,X2SD_O2SD`O2SDaO2SDbO2SDc!$%='Cf!#:I's!$%=59!#:I&!#:F@!$%=-D^QDc!$%=58!#6N-58!$%=:8!$%=[;!$%=78!$%='8!$%=,Db!$%='Da!$%='D`!$%='D_!$%=4u!xr%dQ!$%=3>!$%=/m!$%=~!$%=~!$%=~!$%=~!$%=]N!$#r9N!$#r6NO!$#r,!sW2O!so:O!so7O!so+!$$aI!59G%4!59G$SDe!#MMZ!59J'4!59JT4W!$$a_P!v@'!$$a-QO!$$a,De!#4;'M!$L90;!$$aH:Q3P!$$a8!6;4%4R!$$a0L!$$a0u!$$a=3P!$$a,Df!$$abDf!$$a&Dg!$$a2!s8%!$$a'Dg!$$a7DhO!$$a-!s5$>GO2SDiO2!s^$i!$$a+DgO!$$aCR!$$a'!$e\,O!+>k>!$$a45h!#YI$j!$$a5DkO!%&D1PQ!$$a6S!tL0!s\4!%&D2P!$$a/!sU-!#p_$DkO!%&D-P!$$a0Dk!$$a+RO1fW!$$a'R!$$a/R!#]^$@!$$a1RO1!t@%!$#/$!#zBQp!$#o'!#yeg!sz,!#<B';{f0Q!#xgX@HQCE!#xThBWQCI!$$a2DjO1SDlQDl!#w{+!$$a&!#w{w9Q?;Q!#wh~!#wh+Dl!#wh3Dl!#wh%mQDm!#wh\!#|9$!#3i,DlO2SDn!$yK%!#|;0?BQDlO1SDo!$$ajXQ!#wj'DnO3SDp!#sn/!#w:$!t=%SDq!$$a=V!#mY&rO!$$a-r!$$a1s!zxU!tq$Dp!#78'>}Q!tX$!$$ah!#qM&!#qJ$!w>$!t7&SDt!#oG&!#y%&!#xy$!v,%!#xy%u!$$a-DkQDkf0!#kR%!$$a'!#kav!$$a7\O2SD!#AY$!{w~!{w$k!{w5k!{w&wQDw!{wX!wR$Dt!#<b1DkO2SDx!$$a%u!#sK,u!#sK0DkO1SDy!$$aXZ!#@',Z!xy3Q<nQDxO3SDz!#~;2X!#9r'2SD{!tk-{O1SD|!yF4}!sI-}!#z#-!u-$SD~QB[!$$a'DkQ!$$a:!+$^-E0!s{,E0O1SE1!tF3E!#v{,E2!tF4!t+5?eO2SE3!#x$/YO!$$a-E4!#w{1E4O!$$aU{!t10XO!u1+SE5O2SE6!$$a4X!tl&7!sa7!$$a$!zK&O1O4SE8O2SE9!$$a$E:!s[&E5!uz0!s<'8!s<0SE;!$$a2E6QE9!$$a9{QE7QE5QE8!$$a5X!yE0!$$a/X!$$a0E8!$$a2E;!$$a-~Q??Q!u?+?AQE9!x@4!$$a+X!$$a0~QB[!$$aWZQDzQB[!$$a$Tp+04[!|B,!#v'$!|B7Q@\!$$a@\fT!$$a%WfL!$$a4\!$$a-!'ZQ$!$$a$L!$$a?Y!#:-%E<O1SE=!#:1+E<!s>%>!$$a>!{_:BQ@[!$$0%E?!{d3!%7Z1!wC%Y!$$a'E!&B\+!t>+@\!s:+E=QE>!$$a~4h!#8r$_!$$a~!$$a/E@O1SEA!#|z$EA!$$a8\O1SEB!sJ&B!$$a-O!v2H!$$ach!$$a&]!$$a~!$$a2E!&BG$EC!up&C!$$a;\!sO%D!sO&D!$$aPV!$$a/!$}J$!}\8!$$a/!$}J$!$$aF!$}JD!$$aP!$#Q6!t~=3;O3Q!#~+-!t9%!$~e%!t6?!$|H6!t6B!#Z:T`f0!$|H'!#Z3F!$|H<SEE!$$aG!#~u0!#~e$!x]>!$$a%!#~,$!$$aF!7nwD!$~B$!tj7\!#|$5b!#|$'EF!tzB!$$aXcf0QCbO<SE!'F:$!$$aE!$}h<O!$$a5!#~N0!#~>$!u<>!$$aXdf1!$~V+!$$aE!$~V:!$~X&!u91_!w_6e!w_,H!uIB!$$aXg!$$a1eQ!#}4-e!#}4:e!#md$!%&~M@!v%<!u'Uhf5Q!#~V'!%&~F!%$67!%$8&!tKRj!$$^1h!vP0h!vP;!4SL$1SEI!%&~MK!u-:1!%&~I!%%^5!%%`'!%&~FT!sf81!%&~C!%%n3!%%p'!%&~@!#z~5!sP$!%&~:!,}%3Q!%$[$!$$^9!%$X2O!$$^9C!&,#MD[!#:5'!#{B$!#9XFD!'HOKO2!%&{:v!#mK4!$$aI!5<&%5!5<&$SEJ!$$aZ!5<,'5!5<,T5Af1O2SEK!v$K!$$aB>!uL&<!uL&L!$$aZ=!uL+;O1O<SEM!y<$!$$aK@!uO%N!uOC!$$a-DY!$$aZ<!$$a':!t|%O!tj$!$$aE!$+|2SEPO2SEQO2SERO2SESO2SET!$$a'D!,=<+u!$$a5;!#:I&!#:F@!$$a-EOQET!$$a5:!#6Q-5:!$$a::!$$a[=!$$a7:!$$a':!$$a,ES!$$a'ER!$$a'EQ!$$a'EP!$$a4wf1O!+SK0!y1&2!$$^,o!$$^~!$$^~!$$^~!$$^~!$$^]P!$#U6PO!$#U'!sU2Q!sU7Q!sU&!$$&IW!#|I%U!#5#%U!#LnZV!$$&'T!$$&TY!$$&_R!u~'!$$&-SO!$$&,EU!#3\'!+DA0!$qW$!$$&CSEVf<Q3S!$$,8V!vb&T!vb&W!t;+N!t;1<!$$0>S!$$0,EX!$$0bEX!$$0&EY!$$02!s8%!$$0'EY!$$07EZO!$$0-!s5$>GO2SE[O2!s^$[!$$0+EYO!$$0CT!$$0'T!#^|+O3SE!/>>$!$$3,!&';0!s%+!5$?&!$#~/E]O!$#~1SQ!$#~6U!tB1^Q!s_4!$$%2S!$$%/!sU-!#p#$E]O!$$%-S!$$%0E]!$$%+TO1fY!$$%'T!$$%/T!#\~$B!$$%1TO1!t@%!#~O$!#ybQp!$#7'O<SE_!#y0e!s},!#;e'!$$+$sOCSE`!#x5T@JQD9O<SEa!#w}f@MQD=!$$225\O1SEbQEb!#wL+!$$2%SEc!#wOx!$$5$!#w<}SEd!#w?+Eb!#w?3Eb!#w?$EeQEe!#w?\!#{h$!#3q,EbO2SEf!#w?%!#{j0?BQEbO1SEg!$$8jZQ!#wA'EfO3SEh!#sE/!#vi$!t=%SEi!$$8=X!#m0&jO!$$8,Ej!$$80Ek!$$8T!tq$Eh!#7@'>}Q!tX$!$$8h!#p|&!#py$!w>$!t7&SEl!#nv&!#xX&!#xP$!v,%!#xP%m!$$8-E]QE]f0!#k%%!$$8&SEn!#k;w!$$;7^!#k6~SEo!{z-]!{z5]!{z&pQEp!{zX!wU$El!#<m1E]O2SEq!{z%E!+|J+QEm!#r}0E]O1SEr!$$;X\!#?#,b!x|3Q<nQEqO3SEs!#}m2Z!#:+'2SEt!tk-tO1SEu!yI4v!sI-v!u6-!u-%SEwQ@d!$$;'E!0AS$!$$;6[!tF/x!s{-xO1SEy!tF4z!sI-z!tF4!t+5!#~M$!$#00[O!$$;/|!#wU2|O!$$;6SE}O!$$>?!vU-p!+L;%!u4&SE~O2SF0!$$>4!,#x%F1!sa7!$$>$!zN&O1O4SF2O2SF3!$$>$F!$$$'~!u}0!s<&F2!s<0SF5!$$>2F0QF3!$$>8EtQF1QE~QF2!$$>5Z!yH0!$$>/Z!$$>%SF6!$$/%F2!$$A2F5!$$A,EwQ??Q!uB+?AQF3!xF4!$$A+Z!$$A/!y}$!$$AW\QEsQ@d!$$A$Vp+04]!|H,!#uc$!|H7QB`!$$A@^fV!$$A%YfNQ2ZO:SF7!$$D/^!$$D-XQ1Jf!'DA$fN!$$D+SF8!#:=5[!#:=%F9O1SF!5[5'9QF9!s>%;!$$G?!{k9BQB_!{G&F<!{p2F<O!$$G5[!$$G'F=O!&'e4`!s:'SF>QF:QF;!$$J~4j!#9%$a!$$J~!$$J/F=O1SF!15o%F?!&'h8`O1SF!15j%F@!sJ'SF!wA$Q!v5H!$$Mcj!$$M&_!$$M~!$$M2F!1OB$F!$'?%FB!&'k;`!sO%!$$v%F!$$v'SFD!$$PHX!$$P/!$|T$!}k8!$$P/C!&p2,!%&3A!$|T;SFE!$$SX!$#C6!u%=3;O3QE!t94!$}r%!t6?!${U6!t6B!#ZcTbf0!${U'!%&6G!${U;SFF!$$SG!#~g0!#~W$!x`>!$$S%!#}w$!$$SF!#}w<SFG!$$V'!',9$!tm6^!#{u5d!#{u'FH!t}B!$$VXef0Q!$|u&!%&6G!$t#;SFIO!$$V5!#~C0E!u<C!$$VXff1!$}f+!%&9F!8iI;SFJ!$}k$!u<1a!wb6g!wb,K!uLB!$$YXi!$$Y1gQ!#}/-g!#}/:g!$$YR!8lO<SFL!u-Vjf5QEIO<SFM!t?$!%&?F!8co9SFN!%#T$!tQRl!$$b1j!vY0j!vY;j!vY'SFO!tw$!%&BF!8jo9SFP!sW$!%&EF!8^G7SFQ!%%&%!%&HF!v_8SFR!sU$!%&K@!%%;3O2SFS!%%@%!%&N@!8dK5SFT!sS$!%&Q:!8Wx3SFUQ!%$1$!%&T:!v=4SFV!sQ$!$$w3D!%<'1SFW!#<G>EL!#:\'!#{[$!#:#F!#{OD!#=l+SFX!$$}:x!#nF4SFY!$%$I!-d8%5!79@_5!79@'5!79@T5!79@OSFZ!$$}B!-o,%5!-o,$!$$zZ!-o&'5!-o&'!$$wL!-o&GSF[!$$w-EJQAhO3SF\!t|V>!$$z'<!#3|$]!tm$!$$zE!$,=2SF^O2SF_O2SF`O2SFaO2SFbO2SFc!$$}%EJ!#:m'w!$$}5=!#:m+d!#:m@!$%$-F]QFb!$%$5<!#6o-5<!$%$:<!$%$[?!$%$7<!$%$'<!$%$,Fa!$%$'F`!$%$'F_!$%$'F^!$%$13!'-{5B!$$z/q!$$zGSFe!$$}~!$$}~!$$}~!$$}~!$$}%1!#}K1!$$6$!#}K1EVf<Q1c!#|Y,!#|?X1c!#|?,F!$}IcF!$}I'F!$}I3F!$}I0F!$}I8F!$}I0F!$}I'F!$}I%F!$}I,F!$}I<!#{v:!#{y3!/i77FjO!#{=01c!su+QE^Q!sF4!%~C2c!#{]/!sU-!#kI$F!58W,aQ1c!#{]0Fj!#{]c!t@$+04TQE_QE`Q!#y8}=KO1SFkQFkf0QEcQ!#vz-F!$o;4F!$o;%FlQFl!#vzmFkO2SFm!#vz:FkO1SFn!#vzuFmO3SFoQ!#vz4!t=%SFp!#vz'!#vB[Fo!#vB-!sx$!#vBv!v^$!#vB&Fq!#vB8!uM%!#nW$Fr!#vB-FjQFjf0QEnQ!#st-Fj!xt5j!xt&sQFs!#st\Fq!#4J1F!tc$t!xt%Fr!#fR,r!#fR0FjO1SFu!#sti!vV/Q<nQFtO3SFv!#p35!#sZ$!va0w!tt-w!tt-!tl%SFx!#sZ-FjQ!#sZ4!#sH'!#s@$!t+0y!t+-y!t+4Q!#r<XFnO4SFzO2SF{!#r<-!#r/>!xa&!#r/$|O2SF}!#r/%~!#qq&z!tl0!s<'|!s<0SG0!#r/3{QF}!#r/>FzQF|Q!#qQ+|!#qQ2G0!#qQ,Fx!uA$~!vW-}!vW4!#qQ:!wt$!#qQYFv!#qQA!y}7!#qQ$F7QF8QF>Q!#k1'!#gs]!t58!#gs+!#g'n!t9=!#g'p!t6B!#e^]!vK>NO3Q!#dnT!#d^$!s}>ZO3Q!#c9L!so>cO3Q!#alF!#a\$!so>lO3Q!#_W$FMQ!#^7&FOQ!#\7'!#[W,!#Zw'!#ZG,!#Yo'!#YG,!#Xw'FWQ!#W2&!#Vd'!#TC,!#R3&F\Q!#P?D!#P/$!u@=!#P/'!#Ll~!#Ll~!#Ll~!#Ll~!#Ll&!/m<'!4rT10!4rw,!sFb1!sFw!u<%!s++S!s2%i2y4__rc!s4$!4`c$wi2z4Hinv!s4$z!w\Ci2{3Hf!+wQ${!sSE|2H!9{J$|!x]H>!x7Ci2}4Hso!1W_$}i2~3Hfb!s3$~i303Hv!s3$30i315Hpin!xb$31i324Hsc1!s4$2i334Hsc!sy$33i341F!s1$!%DV$xi353A56!s9$5i363A!:?b$36i373A!:?6$37i383Z9!s@%8i393C!sM&9i3:4C172!s4$:i3;4C1!sO&;i3<4C2!uE%3<i3=3C8!tF$3=i3>3P2!v,$3>i3?2P9!s2$?!v3+0!w,:3@2P2!sR$@!}2Ci3A2P8!sR$A!sR?2!sR$B3FRI!tl$Bi3C3Pzf!s3$Ci3D3Pza!s3$Di3E3Pin!s3$Ei3F5Pstrm!s5$Fi3G2P!z;$3Gi3H3MO!s?%Hi3I1T!s1$Ii3J3MZ!s>%J!s9'K3_H!uu%Ki3L3HG!y]$3Li3M3_H!u7%M!ucEN3_H7!sS$N!sSEO3_H6!sS$O!sSEP3_H5!sS$P!sSC!x-EQ3_H4!ss$Q!sSER3_H3!sS$R!sSES3_H!y1%!tUFT3_!5VL$3T!uwEU3_!5Nu$3U!sSEV2_H!sR$V!z3EW3Hfl!xv$Wi3X3HIN!s`$Xi3Y4HOUT!s4$Y!uDEZ5H!zG%013Z!tqE[3HPB!sS$[!sSE\3HHD!sS$\!sSE]3HPV!sS$]!sSE^2HW!sR$^!sRE_2HS!sR$_!sRE`4Hsp!wv%`!sT=i3a2R!#5d$ai3b2Ch!s2$bi3c2Cp!s2$ci3d2Cw!s2$di3e3Hol!s}$ei3f3Hao!s3$f!wfEg4Eout!sT$g!sTEh3Ein!sS$h!ucEi2Lh!sR$i!sREj2Lp!sR$j!sREk2Lw!sR$k!{,El2HC!sR$!v<%Ri3m2MF!s2$!#BLG!}g-!sL?!}`Fn3HR!tY%!#CGC!wNC!sl$U!sLHV!xBEo2Zs!sR$o!sxHb!v/Hc!sLHd!x/C!v{%i3p2MP!s2$p!w/Eq2M!s^%q!tRH!#66Er3Hpb!sS$r!syHV!syEs3Har!sS$s!sSEt3Hsc!sS$t!sS'1!{X<u4El!4n0$3ui3v3Eh!s3%v!xxEw3Ew!sS%w!sS=i3x3HS!#;A$xi3y3HRZ!s3$y!t/Ez2H!#8'$!#F`+0!u>;{2EZpB213{!s+%i3|3Hs!#5T$|i3}2E!#>d$}i3~2L!s2%~i402L2pB0140i412S!s2%1i423Had!s3$2i434Hpb!~p$43i443Hs!um$44i453Hlv!s3$5i464Hst!wm$46i473Hw!xu$47i483H!#7o$48i493P1!t8%9i4:3P!,?b$4:i4;3HRG!s3$;i4<3HDI!s3$<i4=1X!s1$=pB012]i4>2m1!s8$>i4?4reg!tb%?o").
Qed.

(* ===== the zlib header at status 42, any window size, a preset dictionary (strstart <> 0): the header, then the adler's four bytes: +0x1dc -> flush_pending ===== *)
Lemma hdr_blk_w1 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> 0 < ds_strstart X < 2 ^ 31 ->
  6 <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_wd X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2p.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl Had.
  destruct (Z.leb_spec 2 (ds_strategy X)) as [S2|S2]; [(eapply hw1S2; eassumption)|].
  destruct (Z.ltb_spec (ds_level X) 2) as [L2|L2]; [(eapply hw1L2; eassumption)|].
  destruct (Z.ltb_spec (ds_level X) 6) as [L6|L6]; [(eapply hw1L6; eassumption)|].
  destruct (Z.eqb_spec (ds_level X) 6) as [E6|E6]; [(eapply hw1E6; eassumption) | exact (hw1G6 regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl Had S2 L2 L6 E6)].
Qed.

(* tr_flush_bits only adds pending bytes, so fp_pre6's pending bound covers the state before it (       's
   D6U/Defl6w_2.pending_le_tfb, restated here so D6P does not import a D6U walk file) *)
Lemma pending_le_tfb_p : forall s, ds_pending s <= ds_pending (tr_flush_bits s).
Proof.
  intros s. unfold tr_flush_bits, bi_flush, put_short.
  destruct (ds_bi_valid s =? 16); [| destruct (8 <=? ds_bi_valid s)]; cbv zeta;
    rewrite ?DeflateSetters.pending_set_bi_valid, ?DeflateSetters.pending_set_bi_buf, ?DeflateSetters.pending_put_byte; lia.
Qed.

(* The block's states are the model's header stage (Defl6g_M.hdr_stg = zl_s3 X (zhdr X)). *)
Lemma hdr_st_w_eq : forall X, ds_pending X = 0 -> ds_strstart X = 0 -> hdr_st_w X = hdr_stg X.
Proof.
  intros X Hp Hs. unfold hdr_st_w, hdr_stg, zl_s3, zl_s2, zl_s1. rewrite Hs. cbn [Z.eqb negb].
  unfold put_byte, adler32_init, BUSY_STATE. cbv zeta. dsred. rewrite Hp.
  remember (zhdr X) as h eqn:Eh. clear Eh. destruct X. reflexivity.
Qed.

Lemma hdr_st_wd_eq : forall X, ds_pending X = 0 -> ds_strstart X <> 0 -> hdr_st_wd X = hdr_stg X.
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6w_2p ()) [] "##pBp%1p%2p'2g003nS10g00:_S11g00A4S12g00ARS13f0O1g00@VS14O3S15g00OeS16Q11Q!sM$HgS17f1O1Q14O3O1S18g02a`S19g00_7S1:g00gPS1;Q1:!s]$0g04D1S1<g04ERS1=g042ZS1>g03ocS1?Q1>Q!s+=f3g01]aS1@Q14g00<cS1Ag002DS1BO1O2S1CO2g044@S1D!tt$45XS1Ef3!tt$g047=S1Fg03kCS1Gg00bXS1Hf3!ub$JIS1IQ!sx$1_S1JQ!s{$1S1KQ1AQ1J!s%'!s<&LO1S1M!tE%NO2S1OO1S1PO4S1QO2S1RQ1@!s_$BO1!s-'O2S1SO2S1TQ!to$Q1EQ1R!sF,Q1FQ!t^%O1S1UO4O2S1V!so$K!sj/WO2!sg-VO1!sF$FQ!uJ$LhS1Xg00NGS1Y!sr'ZQ1IQ!u@1g001:S1[!uH&!s$&2S1\O2O1S1]!tM%^!u>'!sO'S1_!tZ/`!tZ0^O1Q1_!tZ%Q!tD3M!t0'a!t0%b!t0%c!t0'!vq$d!t'/e!t'0cO1Q1d!t'-N!sn%f!sn%g!tx-!wn'O1S1h!sx/i!sx0gO1Q1h!sx$ZO1S1jO4!yX$G1S1kQ!v]%!sd/lO2!t0-!s%%[Q!vb3!tD$mO2Q1<Q1=!{d$0g04HRS1n!|g%4I0S1oQ!s%1f3Q1OO2!xp'2S1p!u_$XQ1YQ1p!s}%qQ!wf$2!s@$qQ!vi$!s3+N!s3%qO2Q1pn010!s#$20100S1rQ!uI$Q1r!tP$JOS1sO2!ue$KoS1tO2O3i201bpB0120Q19!vD$4!s+$1Q10!uE'!}Z>!{>+Q!{9,UO4S1uO2Q!zu/u!y,$]O4S1vO2Q!y\/v!yW$bO4S1wO2Q!xr/w!xm$fO4S1xO2Q!x;/x!x6$!x-$Q!wm%!wG-!#3_AQ1>f3!y++f3O1f0Q!~%%yO2Q1@f0!xs/z!tD,yQ1z!uX&{!sP$!s6$!sQ,|!sQ,{Q1|!uh&}!sQ&|!sQ/~!sQ,}Q1~!ux%20!sQ&~!sQ-21!sQ+20Q21!v0%2!xi$@!s6$!sQ,3!sQ,2Q23!v@+@!s3$!sN'!vR/O3i211z!xs$1Q1Hf2O!#8@%QfS24Q12f0O2S25!#8X$f0!zn'3!zh%f4O1!sX$Q!sI/!s@$5!|&$3!ya$5Q18!ymL!#8O&2Q1CO2S26!ws,!tl$4!~r%f6!~q&O4S27O2Q1S!uu,7!zP,Ff6!sJ%8O!zT028!#6F'f4!|v%1S29O4S2:O!zc02:!#5<'f4!};%1S2;O4S2<O!zr02<!#4a'f4!#4`&2=O4S2>O!{%02>!#49$!v_$!wk$kQ1Y!uW%!x?,?O!{AT2Q!v'%C!v'0C!u~-@O!y|%C!t8/A!sU,@Q2AQ!v#%B!sQ%2A!sQ/!t$-BQ2CQ!v$%D!sQ&!s|0E!sQ,DQ2EQ!v%%F!sQ&E!sQ/G!sQ,FQ2G!v90@!s7$!sR,HO2Q!v:+O3i222HspB1122i232Hp!s2$3f6!{1$1ZnS2I!yX$!s%@!sJ%2IQ!sSG!s%;!se%!s%/!sA2!s2+!sn@g04MPS2Jg003LS2KQ2JO1Q!s-:g04Nb!s^$!}@$13g04P@S2Lfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0Os!#De%Q!#E#&Q17Q2Lfs!tn~!tnL!tl+O1Q24!#4P,!|zEQ2Lft!u<~!u<LOsS2M!#5|'Q2M!#5},p+02<!#6$,N!~{2N!~{%!sM$!sH%OO2Q!~n/O!~^$!sr':!#6%%O4S2PO2Q!~m/P!~]$!sP-a!sP'QO2Q!~l/Q!~\$!sP-!tn+RO2Q!~k/R!~k%!sM$!~n&!~^$!#@m$!ua%!#:x-mO2O2pB012!s+%3i247ds_slid!s7$4i25!s7$trm!s7$5i26Bds_pending_buf_blk!sB$6i27;ds_head!s;+7i28;ds_prev!s;+8i29=ds_window!s=+9i2:;ds_sel!s|,:i2;=ds_high_water!s=$;i2<;ds_bi_va!t}'<i2=9!s;%buf!s9$=i2>9ds_insert!s9$>i2?:ds_matches!s:$?i2@=!u_$atic_len!s=$@i2A:ds_opt!s:+Ai2B:ds_sym_en!tG%Bi2C;!s:&nex!t6%Ci2D>ds_lit_bufsize!s>$Di2E8ds_depth!s8$Ei2F!vX&p_max!s;$Fi2G!s;+!tK'Gi2H7!s;&!s7$Hi2I!u~$l_coun!tH%Ii2J>!s;%max_cod!tH%Ji2K=ds_d!s=1Ki2L=ds_!sT2Li2M=!sl%tree_dl!s=$Mi2N!s=/fc!s=$Ni2O?ds_dyn_d!sV/Oi2P!s?1!sX&Pi2Q!s?'l!sX/Qi2R!s?1!sX&Ri2S=ds_nice!x,%!s=$Si2T=ds_good!s=-Ti2U!w[$trategy!s;$Ui2V8ds_leve!t<%Vi2WA!x}$x_lazy!sh-Wi2XC!sA&chain_leng!w{&Xi2Y>!{@'!s>-Yi2Z<ds_lookahea!y8%Zi2[>!z3'_sta!zK&[i2\!ts&!s;,\i2]B!sS+availabl!w\%]i2^=!tE'!ty,^i2_?!sY+!t]-_i2`!xz%ock!tG-`i2a!|f$ash_shif!s=%ai2b<!s='mas!};%bi2c!s<+bit!|C%ci2d!s<+!{E+di2e8!}$%_!tQ%ei2f!zs&!v'%fi2g7!u:&!s7$gi2h>!~o,!sr+hi2i9!s>+!s9$ii2j!s9$!tl,ji2k!s9%!ti+ki2l!s9%!sr+li2m!{L$ast_flus!tk%mi2n9ds_metho!tm%ni2o:ds_gzinde!}D%oi2p9!s:$!u<+pi2q7ds_wr!}B&qi2r:!#5s+!s:$ri2s>!#6/,ou!w-%si2tC!#6G1!ty+ti2u>!sC1!s>$ui2v9!#4T%u!u_%v!#@F~!#@FNi2w1dn0112w0101s112v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124f5f4O2i2x2EapB212xi2y1!s1%yi2z2Eh!s2$zi2{1!s1%{Q13f2O1f1O6!#O2P!#O$:!#P~'NO2S2SO1S2TO4O2S2U!#O3-1EQ2UO!#^u22O1O1S2V!sW%W!#Vn/EQ2WO!#^e+!#QG%!sX&X!#@O'O2S2Y!#W4/EQ2YO!#]j,2X!#@R'O2S2Z!#WF/EQ2ZO!#]:,2X!#@U'O2S2[!#WX/EQ2[O!#\m&2X!#@X&!#L3&S2\!#OJO!vn1!w^$Q!v[']Q1@Q13Q2]!#AR0S2^!t\-^!s_$!s-%!vd'_!s`'_!s`3`!s`-`!s`&`!wR&!#]K&2`!w#%a!w#0b!sz'b!sz3c!sz-c!sz&c!sz+2a!wA0d!sm'd!sm3e!sm-e!sm&e!sm0!w[-f!sm'f!sm3g!sm-g!sm&!s-$FQ2a!se'h!se'h!se3i!#Eg&iO!#Eg53S2jeQ2je!|G&!x\,!#aM32Q2!{a$!{H%2S2k!w$-k!w$%l!#aM,2l!#aM,2l!#aM&2lO2S2m!td'mO1Q!#a7$Q!#a2$!tX5:!~0$nQ1;O1Q2mQ2k!#b212n!st'n!st4g00fWS2oQ17!~A&O2S2pg00h0!t8$:Q2pQ1;!#Ok0!#kq%O3O1pB1000!sC02!sC+!sh'o!sZ-2!st$!s]%g00hK!tI/f0O4!#4T&g01:`f2O1g04Qf!vt$3!#:1$!#J?'|1X!s1$|o").
Qed.

Lemma hdr_stg_pending_p : forall X, ds_pending X = 0 ->
  ds_pending (hdr_stg X) = if ds_strstart X =? 0 then 2 else 6.
Proof.
  intros X Hp. destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
  - rewrite <- (hdr_st_w_eq X Hp S0). unfold hdr_st_w. dsred. reflexivity.
  - rewrite <- (hdr_st_wd_eq X Hp S0). unfold hdr_st_wd, pbput. cbv zeta. dsred. reflexivity.
Qed.

(* ===== the zlib header at status 42 for every window size, level, strategy and dictionary: the model's hdr_stg ===== *)
Lemma hdr_blk_wg : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> 0 <= ds_strstart X < 2 ^ 31 ->
  ds_pending (hdr_stg X) <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_stg X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2p.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl Had.
  rewrite (hdr_stg_pending_p X Hp0) in Hpbl.
  destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
  - assert (W0 : exists R M,
        msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
        /\ DI m1 M (hdr_st_w X)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2p.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
        /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r)) by (eapply hdr_blk_w0; eassumption).
    destruct W0 as (R & M & Hms & HD & HR & A10 & A1 & A18 & Hfr).
    rewrite (hdr_st_w_eq X Hp0 S0) in HD. exists R, M. split; [exact Hms|]. split; [exact HD|]. split; [exact HR|]. split; [exact A10|]. split; [exact A1|]. split; [exact A18 | exact Hfr].
  - destruct (hdr_blk_w1 regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv ltac:(lia) Hpbl Had) as (R & M & Hms & HD & HR & A10 & A1 & A18 & Hfr).
    rewrite (hdr_st_wd_eq X Hp0 S0) in HD. exists R, M. split; [exact Hms|]. split; [exact HD|]. split; [exact HR|]. split; [exact A10|]. split; [exact A1|]. split; [exact A18 | exact Hfr].
Qed.

End Walk.
End FXG.
