(*                      (E9d-P part 2,          ): CLEAR_HASH at FULL_FLUSH on the dsl plain image for any
   hash_size (memLevel 1..9), the twin of        's              (bd_bg / call_msg). Generalizes        's
   D6P/Defl6_5bp bd_b / call_ms (hash_size = 32768). The walk kit is Defl6_5bp's (lines 5..303, verbatim) via
                    NEW. *)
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_4p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_4p Defl6_5p TrStored6p Memset6_runp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6_5bp.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6w_3p () := KReplay.lz_vm "#$T,C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P9DeflKit6p2DI!suj6Apip8DEFL_K6p!s{o9!s{$FR6p!wH25Logic2eq00C8!w@[PropExec4getrK!xtD!z1>1Z!z&/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_head!ui@1C56Stdlib6ZArith6BinInt1Z3mul!sC=subC!|=x<ds_hash_size!zFe!t&$Slow6_1p6wf_hsz!zF83and00!ug<2le!wZ_7BitsLib2BR!uJa2DP5DPImg5psegs!#3SoFd!xAy>ds_lit_buf!xCi!u&-RZ!u&y9ds_window!t-y7ds_prev!t+}head!t+}strmI!#3_>0!w^~!~z$!#9D9x00I!#9DZ6CatSim6msteps!#:5gmkst!{We6Segs6p7s6p_rom!vyy8set!yLq6ZIface8arr_fill!#Ba;3nat00!#6_^6MemRel4ce!t54!y0&or!#8,=3add!sC<6of_nat!sc=pow!uQ<4bool!uRa9!#>Y$Tac6reg_in!yge8Callee6p;memset_clobK!u:A2!#;Gf6BR_out!#@ng;dsl_scalars!swh:dsl_arrays!{jl9TreeM!s0$tree_len!t{i9dsl_pendA!|Ff9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#D67notK!#P9B2!vDf5cell!xyi8p!#@:%K!#6_?2!sEA1!#8Fr7arr_len!s~xget!#M;jprev!sr`Z!#4?&z!#4?q6p_strm!tkh9zsl_inpu!#?ve<DeflBlkApi6p8zsl_outA!#IOn6RZmisc!syo3CST!uqr5rod!#X|k!ts%GDo!|>s3arr!#Daycs!yi&!#60;length!tMy:cs_out_!#M^{<cs_avai!{F$!xUo<region_facts!#Vs=t!~Yh6zp!#BSc!sr'5zp!#EXg!v&,8!#>m$_iC4!u~&9micromega;ZifyClasses;rew_iff!x]$!#=Q1Peano2lt!siB5mkre!#]l34Znat5Nat2Z6inj_lt!#a>72eq!#^m4!sb-9is_nonneg!x?<>pow_po!sN'I!#bM<!#Kq<:pow!sf9!}+,:comparison!sp>7!sL%e!#In<list01I!vs5:ZM!v~,!s|$!xs$!#k+=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#PEA1!sxA=!sx0C!xo<4find!#9];3fs!#9z,5Lists7ListDef3nth!x;=prod!#qKf!#>V/3ZRFK!tAA1!uB=snd!#n'@;bv_unsigned!|_@2!|AF8!sJF5!z=I3!{/E!t`G3!#4?A!sj7!#4?:3!u0D5Psatz!s{P2!s{K6!s{N!~dF5!sIE4!x~@!wgF!sIF7!#dF[5Hoare;ret_ok_even!$#X@3Sem7reg!#OTb7MemFill6fill!#W@`!sq'5ms_bb!spg<same_outside!#jr=N00!~uA5bv_eq!#W|78eq_ind_r!#@h9x!#{`-!s@-3and01!u\_:FillWinMemF!u_/!sH%_out!~pF6!#A`75False!#g^g:in_frange!#vQo8apart_ij!v`j5!sv$!#:Kq:zr_!#KU$s!#M\x>ds!#_]/!#XhfA!#fz,!sE%!xtf<disj!xvm!$#b,4p@!#g~$!{]P7!uJf?cell!tE-!syg!ss+_tra!#iE`!sy&@!sy,weake!#Poo5in_Fd!#@QH1!#=qJ5!sOK7!#7776!#77$!#sZ<ltb!uzj6_5bp>!xu$2_!#;G$0!t%o@!#x,&_head_eq!v8K4!#?Q=3Pol!$6lA3!#^fr<!#h~%!uC$!{;gfield!}2j!#Yw':zsl_l!s1$!svh8zsl_va!#nIa!st0!#qfc!st'A!ub,_within!#};<to_nat!#:`x9!#bG$!#jZg:TreesRod6pAtrees_rod_clear!#gqf!#=q/;got6p!t'%!wW`!u&'E!u$2!sI%!v3p3R6p!#6175proj1!#=,q9got!u;&!tB<2!tBsrom!vWk!#EB,dsh_roml!s{e!$+L'8IMG6P_LO!szuHI!uso6GD_img!#>trGD!tsp!sx$o!#J&iAcell_!#Mi-".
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
(* [comment removed for export] *)
Hypothesis MEMSET : memset_run6p.
Hypothesis TSB : tr_stored_block_run6p.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.FRM sp).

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
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6p; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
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
Definition dfC5b : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0x70)); (addr! (AddrP.f_deflate + 0xe4)); (addr! (AddrP.f_deflate + 0xf0)); (addr! (AddrP.f_deflate + 0x11c)); (addr! (AddrP.f_deflate + 0x170)); (addr! (AddrP.f_deflate + 0x1a0)); (addr! (AddrP.f_deflate + 0x1cc)); (addr! (AddrP.f_deflate + 0x320));
       (addr! (AddrP.f_deflate + 0xcc4)); (addr! (AddrP.f_deflate + 0xccc)); (addr! (AddrP.f_deflate + 0xcd4)); (addr! (AddrP.f_deflate + 0xd44)); (addr! (AddrP.f_deflate + 0xd98)); (addr! (AddrP.f_deflate + 0xd9c)); (addr! (AddrP.f_deflate + 0xda4)); (addr! (AddrP.f_deflate + 0xe4c)); (addr! (AddrP.f_deflate + 0xe54)); (addr! (AddrP.f_deflate + 0xf50)); (addr! (AddrP.f_deflate + 0xfcc));
       AddrP.f_flush_pending; (addr! (AddrP.f_flush_pending + 0x24)); (addr! (AddrP.f_flush_pending + 0x4c)); (addr! (AddrP.f_flush_pending + 0x9c));
       AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_deflate_slow; AddrP.f__tr_stored_block; AddrP.f_memset] [].
Local Ltac run5b pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC5b fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)


(* the CLEAR_HASH run computes head + ((hash_size - 1) << 32 >> 31) (       's D6U/Defl6w_3.addr_hs) *)
Lemma addr_hsp : forall h, 1 <= h <= 65536 -> (h * 2 ^ 32 + -4294967296) mod 2 ^ 64 / 2 ^ 31 = 2 * (h - 1).
Proof.
  intros h Hh. rewrite Z.mod_small by lia.
  replace (h * 2 ^ 32 + -4294967296) with (2 * (h - 1) * 2 ^ 31) by lia.
  apply Z.div_mul. lia.
Qed.

(* the side goals of the CLEAR_HASH run see the address as head + 2 * (hash_size - 1) *)
Local Ltac side_hs :=
  try rewrite (addr_hsp hs) by lia;
  side_closer.

Local Ltac run5h pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC5b fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_hs
  end.

(* ===== +0xe4c (FULL_FLUSH): head[hash_size - 1] = 0, then memset(head, 0, 2 * (hash_size - 1)), any hash_size ===== *)
Lemma bd_bgp : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_3p.FXG.Walk.HREGS regs -> flush = 3 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xde4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memset) : word) M s6p_rom)
    /\ DI m1 M (set_head X (arr_set (ds_head X) (hs - 1) 0))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_3p.FXG.Walk.HREGS R /\ getr R 10 = zw HD /\ getr R 11 = zw 0 /\ getr R 12 = zw (2 * (hs - 1)) /\ getr R 2 = zw SP
    /\ getr R 18 = zw (S + 5932)
    /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xe1c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 18]%bv = false -> getr R r = getr regs r).
Proof.
  (* zlib 1.4 (       , plain listing deflate+0x7f4 ..): head is read before hash_size, and s2 := S + 5932 (insert's cell)
     before the memset call, for the slid / insert stores after it (as Defl6_5bp.bd_b / bd_c) *)
  intros regs m1 m X HDI HRG Hf3. open_di HDI. open_hregs HRG.
  pose proof (wf_hsz _ HWF) as Whs.
  sc_cell Hsc ds6p_hash_size C132. rewrite Ehs in C132. sc_cell Hsc ds6p_head C120.
  rewrite Hf3 in P20.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4%nat ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T.
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T.
  run5h [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 3)] 14%nat
    [false] [RVal (EVar 36%nat); RVal (EVar 37%nat)] [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31)] [HD; hs].
  lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) (Z_to_le_bytes 2 ?v)) _) =>
    pose proof (DI_st_head _ _ _ _ _ _ _ _ _ _ _ HH m1 M0 X a (hs - 1) v 0 HDI
                  ltac:(rewrite (addr_hsp hs) by lia; reflexivity) ltac:(lia) ltac:(reflexivity)) as HDI2 end.
  ex2. split; [exact Hms|]. split; [exact HDI2|]. split; [hregs_via HRG Hfr|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A, (addr_hsp hs) by lia; reflexivity|].
  repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ===== the memset call for any hash_size (       's call_ms without hash_size = 32768) ===== *)
Lemma call_msgp : forall regs m1 m X,
  DI m1 m X ->
  getr regs 10 = zw HD -> getr regs 11 = zw 0 -> getr regs 12 = zw (2 * (hs - 1)) -> getr regs 1 = ((waddr! (AddrP.f_deflate + 0xe1c)) : word) ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memset) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xe1c)) : word) m' s6p_rom)
    /\ DI m1 m' (set_head X (arr_fill (ds_head X) 0 (hs - 1) 0))
    /\ (forall a w v, cell DPImg.psegs m a w v -> (a + Z.of_nat w <= HD \/ HD + 2 * hs <= a) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell DPImg.psegs m' a w v)
    /\ (forall r : reg, reg_in r memset_clob = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6w_3p ()) [] "#/x3p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LQ!sp&8!sM%>O1S1?pB1000S1@Q1@g003ng005TS1Ap,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Bg0088S1Cf2f1f0O<g009NS1D!tG%9hS1Ef4g00:oS1FQ!uN$;RS1G!u<$!ua$HO1S1Ig00<0S1Jg00<LS1KQ15Q1IO2dO3S1LO2g00<oS1Mg00>9S1Np,1p!uB%OO3Q!t>$Q1Ef5Q!t4$Q1GQ11!t/&PO1S1QQ1JQ!s}&Q!s}$O2Q!su$?ES1RO1!sl/6!sl-!w6%1!w9+SO1S1TO1S1U!sy-U!sy1cS1V!sd'!s^&Wg00@@S1Xg00@]S1Y!vj$O1!sM$3O1O2S1ZO2S1[!tZ17!tZ-3O1!tB-!s^'!tG&FQ1;!u$-!u'%!s+%1!s;:1!uO/\O1S1]O1S1^O1!s$;S1_!tP';Q1_!tK$Q1<eS1`O3g00B@!y9&3HWF!w|$CVS1ag00D1S1b!u<,!uu'O2Q1bQ!v+12!s%@:!tj:2S1cO2f5Q!z~HQ1BQ1Cf8f7f6O<Q!tq%MS1dg00ETS1e!vi:!vZ2!v{+!y$$f!vI1g!tr3S1h!s}7!s/%gO1S1i!sW3j!tV:!sO4kg00Fa!ud=O6S1l!v11Q1Vg00H0S1m!wE/7O1S1nO2S1of8f7O;!v<%IUS1p!vxM9f8g00JdS1qf7O1g00LDS1r!s2&MbS1s!s2&O@S1tf7O1O?Q1aQ1Dg00P^S1ug00Q<S1vf7O1Q1v!yH'3!sL%Q1uQ1Y!sB%Y!sB-!s?%m!s?%!uO'O3O2O2!zO$R\S1wQ1=!s%$wQ1@!s%$ag00S6S1xQ1eg00T?S1yp,2fxf=!|i4!xf/!x3/!s2+!xv0!s$3S1zQ1JO3S1{f;g00UFS1|O5Q!t>'1!t>'_!sM&}f0Q1|O5S1~!ur&!{GN<f0g00VWS20f:g00X6S21!v@$sf:O1Q1RQ1ZQ1RO5O2!{n$Q!w>$YOS22!s1&nS23Q1ef>!#82%5g00[6S24Q1bg00[PS25f3g00[mS26f2!~3%!#7H&!~>$25!s7+Q1VQ1W!~_/O2S27f!wg$S28!~m$Rf4O2S29!sb%f5Q26f4O1!x-$\MS2:!si$G!~k$S2;O2S2<O2S2=Q!ty%7f6f5f4O5!#;%$!s+/S2>!s/%i201vpB1120i211w!s1$1i221a!s1$2Q16Q15O1S2?!zS%\jS2@g00]J!vs$^W!t^$_nO3S2A!#7X+3f1O2S2BQ1Ef?!s2%CO3!tC'31r!t,$!zO&i242m'pB0124O2i251R!s3$5O2f0Q1dQ1eQ1hQ1jQ1kQ!}w5of:f9!}X$Q!}SO<f;Q1q!xo%r!s,%!x}&tf:!}?,!y>$v!s?%!}5::!}5;:!}57!tvS=f<Q1qf;!tv%!s,$s!s,%tf;!tv4;!tv>;!tv;;!tv5Q!~~7Q!~y$!}\+AQ1{f?!}N$Q!}NW@f0Q20f>Q!}D+>!}D:Q!}?$!{?&B!}:'Q!{,'!{$%!z{%!zv&2?Q!zN+!zE%Cf1O2!zB'!z=/!z7'!z2/!wfN?f>Q1qf=!wf%!s,$s!s,%tf=!wf4>!wf>>!wf;>!wf7!s{-?!s{>?!s{;?!s{3!xaGEQ1{fC!xa]D!xa%B!xa,B!xaGF!xaYG!xaO!vk'A!vk>B!vk;B!vk5!s]-C!s];C!s]1!wHGIQ1{fG!wH]H!wH%F!wH,F!wHGJ!wHYK!wHUYfE!vM;F!vM1g00`N!#8kCHfGf=!#F]&aYS2D!sY/fH!sR'fGO8!sK%bjS2EQ1e!sB%fGO4!s>%d:S2FfGO1!s5%eWS2G!sM'p!sM,ffS2H!tY+fH!wj$g00h3S2I!sz%g00i=S2J!x,%2IfHg00jKS2K!#>_&oO3!#PM$k^S2L!uy$?!sw&0O1g00l7S2MQ1>O1S2NO3O1S2OQ!sP'fJf1O1Q!s?%!#<d&61x!wH$6!wH%!s$'!tP$!v21I!v2+H!v2$Q!v,%!s=$fH!u^$Q2FfH!v$$Q!u{%I!sV&!sC%!uv-I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!|AGNQ1{fL!|A]M!|A%K!|A,K!|AGO!|AYP!|AN!w~2K!w~+J!w~/L!w~$K!w~+K!w~/L!sV$K!w~5L!wm+L!w~3L!w~AN!w~H!tl'M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!yjGRQ1{fP!yj]Q!yj%O!yj,O!yjGS!yjYT!yjO!w\$O!w\$N!w\+O!w\/P!w\$O!w\5P!wK+P!w\3P!w\AR!w\F!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tW:S2P!y6OVQ1{fT!y6]U!y6%S!y6,S!y6GW!y6YX!y6OFfR!wJ/T!wJ$S!wJ5T!w9+T!wJ3T!wJAV!x{B!tK,U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!xjGZQ1{fX!xj]Y!xj%W!xj,W!xjG[!xjY\!xjO!w;$W!w;$V!w;5X!w&+X!w;3X!w;AZ!w;B!t61Y!s}+Y!t63Y!t6A[!t6>!xIG^Q1{f\!xI]]!xI%[!xI,[!xIG_!xIY`!xIO!v~-[!vm+\!v~3\!v~A^!v~@!sh$]!sy3]!syA_!sy<!wwGbQ1{f`!ww]a!ww%_!ww,_!wwGc!wwYd!wwOIf_!vi3`!viAb!vi>!sf$a!sfAc!sf:!wOGfQ1{fd!wO]e!wO%c!wO,c!wOGg!wOYh!wOQc!vVAf!vV:fV!#\XOffeQ1qfdO1Q1r!s,%s!s,%tfd!#\X%g00lYS2QQ1effg00mbS2R!ti'!#t#$g00o0S2Sg00oOS2T!s8%nS2U!vw$qfe!#h4$11FS2V!s:/O7!y>$!t''12^S2W!t''WQ2S!s%$TO1O1S2XQ!sw&r!sc%Q!sr&r!sr6!#j8,WQ!s`,s!s`1s!s`-g013jS2Y!tY'5;S2Z!sj%!v[&1SQ1t!sX$6!sV%6GS2[!sV$!sH$!sD'!#Td$17VS2\!sA23!sA%8nS2]!wmMgff!sg'<g01:AS2^!sK$!vf&!uy&!uF&!sQ'5O!#Fh'!#50HkQ1{fi!|_]j!|_%h!|_,h!|_Gl!|_Ym!|_O!y'$hQ!zw3!yt'!y5'qfg!y5/!s5&!yo/iQ!z^0!zQ-h!zQ1h!s`5!zQ;!s`0s!s`0Y!tB&!zG7h!zG&Q!zB%i!z#+h!zB&Q2\!s<2!#7|$!z8Njfi!sb'<Q!z3-!xG$!u[$!xU+!sL%!z32!us'j!vU<i!vU1i!vU3j!vU<!s`0s!s`0Y!tB&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!}`QoQ1{fm!}`]n!}`%l!}`,l!}`Gp!}`Yq!}`Tl!yE<k!yE1k!yE3m!yE<l!yE1l!yE3m!yE9l!yE1m!y/+l!yE-!s<1!yETnfm!sb'!yE0!w[$r!s,%!wi&!sL%5!|r7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!|6OsQ1{fq!|6]r!|6%p!|6,p!|6Gt!|6Yu!|6Tp!xa<o!xa1o!xa3q!xa9p!xa1q!xK+p!xa-!s<1!xaTrfq!sb'!xa0!u<$r!s,%!w/&!sL%5!{R0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$s!s,%!sL%5!znMwQ1{fu!zn]v!zn%t!zn,t!znGx!znYy!znO!w}$t!w}9s!w}1u!wg+t!w}-!s<1!w}Tvfu!sb'!w}0!v?$r!s,%!vM&!sL%5!z2-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$s!s,%!sL%5!ybK{Q1{fy!yb]z!yb%x!yb,x!ybG|!ybY}!ybO!wU$x!w?+w!wU-y!s<+x!wUWzfy!sb'!wU0!uq$r!s,%!v#&!sL%5!y:+\fz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$s!s,%!sL%5!xwHp+01@Q1{f}!xz]~!xz%|!xz,|!xzFp+01A!x}Xp+01B!y$O\f|!wC+{!wCW~f}Q1tf|!wC3!u^$r!s,%!ul&!sL%5!xe&!t2M!wO$f~Q1tf}!t53}!t5%!s,$s!s,%!sL%5!xPJDQ1{!vT$!xS\p+01C!xV$!w~$!xY+!s4$!x\JE!x\\F!x\O!w:QB!uF%1t!wG$!w@$1ag01;QS2_!sG$O1Q1a!sz&!s6+Q2Hg01<fS2`!t1@!t#&AO1O8!vb$!si%!z@%I!wZ&X!sW'O2S2aQ!sF%!#`a/!x3$!#nr@!yF,!tt+r!s0+s!s0+t!s0&!yRLH!yR&F!yR`G!yR+E!yR0E!yRJI!yR\J!yRK!sH%f0Q!xf%D!xf2E!xf'Q!xaID!xa'F!sd%!xa-EQ!xT=G!#tHB!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#pr>!z41F!z4+F!z4+F!z4+F!z4NL!z4&J!z4`K!z4+I!z40I!z4JM!z4\N!z4S!xE,H!xERH!xE'J!uQ%!xE-I!xE>K!#v9B!tNKI!tN'K!tS$!tN/J!tN>L!#r{<!yk1J!yk+J!yk+J!yk+J!ykNP!yk&N!yk`O!yk+M!yk0M!ykJQ!yk\R!#4yT!x3KK!x3'!zA$L!x3/M!x3>O!#x0A!w4%!sf=P!#x0:!xq1N!xq+N!xq+N!xq+N!xqNT!xq&R!xq`S!xq+Q!xq0Q!xqJU!xq\V!xqU!wK$P!wK>S!wKIQ!wK+Q!wK+Q!wK+QO1O5f0!sZ2R!sZ+R!sZ+R!sZ+R!x#%!$Q0&!#pu&!tb$O1O2!$bV&!$R<'2S2b!ww&!sX/r!sX-!$Rh6!#^6&!sM-Y!sM2g01>6S2cg01?JS2d!tp&SO!v9$!s5$!sW&1S2e!t'05Q26g01@iS2fQ1ug01AIS2g!sh/O2O1S2hg01BjS2i!sA/S2jO2!sk%Q!sf$Q!sa%!t<'O2S2kO1S2lQ!s_%!tU,mO2S2n!tZ&bQ1RQ!sr$1bQ2lQ2h!y-%O!#\MJp+01Y!|+&W!|+`X!|++V!|+0V!|+JZ!|+\[!#JFM!z25U!#dD$!yx<V!yxIV!yx9Q2cQ!yn+V!yn%!y_5!xr0!sO'!yU%oQ!yP+!s<$S2pO2Q!xo2p!xo,o!xo1!uH7W!uHIW!uHFW!uHKW!uH,q!uH,!s<$S2r!uH5r!uH,q!{7T]!{7&[!{7`\!{7+Z!{70Z!{7J^!{7\_!{7[!xM$Y!xMIZ!xMFZ!xMKZ!xM,s!xM,!s<$S2t!xM5t!xM,s!zm>!tw$[!twF[!twK[!tw,u!tw,!s<$S2v!tw5v!tw,u!zDRa!zD&_!zD``!zD+^!zD0^!zDJb!zD\c!zD[!tn$]!w|F^!w|K^!w|,w!w|,!s<$S2x!w|5x!w|,w!ys2!tN/_!tNK_!tN,y!tN,!s<$S2z!tN5z!tN,y!yJPe!yJ&c!yJ`d!yJ+b!yJ0b!yJJf!yJ\g!yJQ!wS/a!wSKb!wS,{!wS,!s<$S2|!wS5|!wS,{!#3n3!t/7c!t/,}!t/,!s<$S2~!t/5~!t/,}!xZNi!xZ&g!xZ`h!xZ+f!xZ0f!xZJj!xZ\k!~~U!w47e!w4'!w1,!s9&!w-3!sE'!%1'$!w:+!sx4!sF&!s&$2!sf6g!sfBg!sf,!x9Jm!x9&k!x9`l!x9+j!x90j!x9Jn!x9\o!x9O!vk1i!vkBj!vk,g01DM!v0C5flushp,2ra!v=/,2HH!un&!x>%B!sD$!tG$!sN%!%31+1Q1^O1S30O1S31O2S3!uB$S33!sf-Rp,1SO2S34!u1$5p,1S!%?z3!%>K1PO1S35!uG$!s$0S36O2S37Q3!t5$8O2S39!t:%g01EfS3:!vR$!$DX%O2S3;!tD%!$Dl+2bO2S3<!si&=O2S3>!t}/!$:\'O2S3?!sd'W!sd0@!sd&AO2S3B!sd0!%7L+S3C!sd$!t|'DO2S3E!t91K!sS,F!t9'!$PI,2S3G!sd&HO2S3I!sd1Z!sd,J!sd'!s:&!w$4\O1S3K!vg,LO2S3M!t'&NO2S3O!t'/g01FBS3P!yH$!t1%Q!t1&!s;+Q2nO2S3R!sk&!xS$T!sh/GNS3U!sh-VQ3:!sh$!s;'!#@W%2eO2S3WO2!sp&XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`!#3|$33Q3`!#3GH22!#3G$20!#3G^21!#3G'o!#3G/o!#3GH23!#3GZ24!#3GM!v6&aQ39Q3_!v?J6!v?&4!v?`5!v?'23!v?/23!v?J7!v?\8!v?O!v6%aQ3>Q3^!v?J:!v?&8!v?`9!v?+7!v?07!v?J;!v?\<!v?O!v6%aQ3BQ3]!v?J>!v?&<!v?`=!v?+;!v?0;!v?J?!v?\@!v?O!v6%aQ3EQ3\!v?JB!v?&@!v?`A!v?+?!v?0?!v?JC!v?\D!v?O!v6%aQ3IQ3[!v?JF!v?&D!v?`E!v?+C!v?0C!v?JG!v?\H!v?O!v6%aQ3OQ3Z!v?JJ!v?&H!v?`I!v?+G!v?0G!v?JK!v?\L!v?O!v6%aQ3TQ3Y!v?JN!v?&L!v?`M!v?+K!v?0K!v?JO!v?\!%7\N!v6$g01HY!#Ii]!$kt&XO1S3aO1S3bg01InS3cg01JYS3dQ3b!sL'!s%$3bO1S3eO1S3fO1S3gO1S3hO2S3iQ3:Q1nQ1GQ18O1S3jO2S3kg01K1S3l!vE&3dQ26Q3:g01KVS3mQ3bQ1ng01L8S3n!w4$nO2S3oQ3hQ3jQ!s:%!sr%pO<S3qg01LRS3r!#Ly12L!#Ly$S3sO1!#GR&6Q3sO1O2Q3rQ2kO1S3t!sA'lO2S3ug01M7S3vQ1WQ!#L;$w!u=$RQ1WO2S3x!sU&3!sk$!s?$3!wW$1000S3y!s/'z!#J#&!s\${g01M_S3|g01N;S3}!t,%f1O3pB0000i272Ha!x=$7S3~Q3{Q3|!t9'!t-+!xq$7S40f1Q3ng01N_g01OE!t7'O2Q3xeS41O1S42Q3yg01OfS43g01PFS44O1g01Q2S45Q!s3'RS46Q1u!s3$R0S47!s3+NS48g01S2S49!s;'S]S4:g01T<S4;Q4;g01T\S4<g01U<S4=!#wA$UgS4>!x%+4?g01VJS4@Q!s<%!x'$4AO4g01W1S4BO7g01WQQ!t6&Q4<O2S4Cg01X3f0f2Q3nQ2@g01XeS4DO2Q1D!s6%YEf0f2O2Q4DO3dg01Z!}V%Rf1O3O4S4Ei284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q3kf0i2;7__arith!s<$;i2<7__sat14!s7$<i2=!s7&3!s7$=!s='>5cstr0!s5$>S4Fi2?4cstr!s7$?O4O>Q2I!}Q%g01ZP!t|$ug01ZmS4Gg01[I!s9%O2S4HQ!}5$[iQ1B!~#%2sp!~+1O6g01]<S4!s]&!xx$RO4S4JO4S4KO3g01]\!sC&4KO3O3Q1!#4W$b!#Q\'g01^9S4LQ1;f0O2S4MO2S4NQ3:Q4MQ27O2O2S4Ofnf1!#4z%2S4PO2i2@2Hx!zt$@!s+$6Q1<Q4!$%//2!$,T1!sQ$1126p,6MEMSETp+02Op+02Q!$^I,RQ1[Q1`Q!~55N!~5&4QO1S4R!~8,4Q!s>%SQ3tQ3uQ3wQ3zQ3~Q40Q!{t$p-0!u|$3!{c$Q!{k,^cS4TQ1uf!sf$UQ!{k,_AS4V!zV,:Q!{\$Q!{W$_eS4W!sB7Q48!s=9=!tM$!|$%RO2S4Xg01`IS4Yg01a0S4Z!sA$3O2S4[O4Q4BO7S4\g01aSS4]!s{7f3O6S4^O7Q2MQ4;O1Q4\O8Q4CQ4E!{Z%!{N%!{E%i2A4__x1!ws$Ai2B4__p!s4%BS4_!v?&!y3&R!xV%`f!#\^%!$50$S4a!#4;,A!s+$BS4bf0Q3D!x/+fEO!|$%;!|$%!|4/!|'%!{x%Q4RQ!wwCg01b7S4cQ44g01bWg01cCS4d!y+$TO2S4eg01clS4fg01dXS4g!w-$eQ!sJ&XO2S4h!{q$eAS4iO2O2!xt'O3!xv'Q!xg,Q!xb9Q!x]^!%z&'4jQ4YQ!xM+Q4^O7S4k!x,,!ss@XQ!yB$emS4l!t+-WO2S4mg01fPS4n!s?$[Q4jO3S4oO3S4p!t<&!y0=!y$%!xx%!xu1!u0%f0O2!xm%q!#:x&!$2U$Xf!%|X-4rO!#:L0!y7&f0Q1c!#tM+!}~%!y8a!#=:$2;O2S4sQ!#=/'2;!#=/'2<O2S4t!#=%%4u!s/'v!#<M%!#<u$2;!#<u+!#<o%4w!#<o/2<!#<o2xQ42Q4uf4Q!#<Z$y!#3d+!#3g7g3S4z!sA$TQ1uf2O2S4{f1Q!#<i%O4S4|!z;[!~u94O6S4}!yd@g01gQS4~!yE'!yg%mQ!#44%!&&@%2S50O3O3S51!z:%h4S52!sQ&10Q30O1O3S53!yy'7S54!{4J!tI5!zz$50!zz$O3O3Q4@Q!t<,;O3S55!{2Ji2C4__x!#GJ$C!{@1uQ1af!%v?%f0!{1%f!#n~$!#i3%56!#c+$f!%vV'Xf2!{O,O2S57O2S58!y43!{W%C!{]+3C!{],!#5u+HO!#?0$;i2D!#?0%6!s7$D!{t5i2E!sI&5!s7$E!sO-!#6ECsQ4vQ4wQ!zq'Q!zj$!za3!zG'!zB,!#5@VXQ4YQ4X!#50'!sSC@Q!x;,7!x;;!#:+'Q1RO2Q4tO2f!#B>$;!vO;!vD<!#A/$!#@g+!%|'-[O2S59O2O2f2f1!#?^5P!#?^%5:!#Jm-5:!#Jm$!#:_8!z''!~r4Q!~m&!~c$!~r$3O2S5;O4S5<!#9}w[Q4YQ50!#?<&5=!sVA50Q4@!}X<!#3%%1!#3%'>!}h&S5?O!~h/@!~h,!u'9!tV[5>O3S5A!t;-!#:zGCi2F4__x3!s4$FS5B!wi,!z#$f0f!#O@$f1!~z%57!#Sy$S5C!sH&1f!s5$DQ3:f2!#3%,!x1%E!#TP&!~p8FS5Ff0!~p-!#HC$7O!&'_+f6!~z'!{@:!{4&!#UT%!#HG&2Ip+02O!{803eg01hWQ1}!#S=%1RO2S5GO2p+0!sW%Lp+02Kp+02JO@!#YMISQ1MQ1zO1S5H!#I-%|O!&06/`!&0$%!$,3+<g01ibS5If1Q1LO2Q!&>]$a!#XG8U!#XG4!#x'$jLS5Jf0!u\,59g01kWS5KQ1RO1O4S5L!sQ%laS5M!tm$!sV1O4!t9$!#Kh,Rf0!#Kh'!%H-+2!#K~,S5N!tZ-!%av,i2G4me!&,>%GO2i2H5regs!s7%H!$$`J2TQ!vi%!$RP2!v5$!vS%!&?S$I!&4&$5O!va&S5P!vd<V!vd8Q!v?$Q!v:%R!v:CS!v:/!u|;!ut'!uk%!uiJU!#`'%S!#`'_T!#`''R!#`'/R!#`'IV!#`'[W!#`'M!v&CV!xm&!%fZ1!xJ>X!xJET!xJCU!xJO!u7AW!u7&U!~i12Q!&;k'!{722Q!{%+!uZ31Ef4!#Q&$!u`$Y!u`EU!u`CV!u`M!z|J!$T3%2!$T3_2!$T3'2!$T3/2!$T3I2!$T3[2[f1O2S5Q!{#K!u|;!xe%W!xe14!xe<4!xe@6!xe$!tc3!x\3W!x\CX!x\G!uF8Z!uF&X!uF15Q1}f1!uF75!uF@7!{,-\!{,:Jf1!uD/Q!#:g'!ug,X!sI1!ug5Y!#:_73!$tS?!#:9K!$TL%2!$TL_2!$TL'2!$TL/2!$TLI2!$TL[2_!{P%R!{PK!uv3\!y&&Z!y&17Q1}f3!y&78!y&@:!{J%R!xy84!xyC[!sI1!xy5\!xy86!xyD!u6-9!u6@;!{:-`!{:<5!u?C\!sI1!u?5]!u?87!$|gA!{8H!$U@%2!$U@_2!$U@'2!$U@/2!$U@I2!$U@[2c!{8%S!{8K!xG';!xG@>!zW%S!x>88!x>C_!sI1!x>5`!x>8:!%&#B!ux1C!ux&d!z7<9!twC`!sI1!tw5a!tw8;!$|w?!z5H!$V'%2!$V'_2!$V''2!$V'/2!$V'I2!$V'[2!$V'N!yr2A!#3;,f!x&<<!x&Cc!sI1!x&5d!x&8>!%%{A5Jf=!tICd!sI1!tI5e!tI8?!$|i=!yKH!$Vt%2!$Vt_2!$Vt'2!$Vt/2!$VtI2!$Vt[2!$VtN5Jf?!wNCgf@!wNAh!wN8B!%%9?!t%%hfA!t%Ai!t%8C!$}/:!xOI!$W2%2!$W2_2!$W2'2!$W2/2!$W2I2!$W2[2!$W2N!w-%jfC!w-Al!w-8F!w-:g01n2S5TQ16!s^$1!#@{$!#@`%6f2O1!uQ$!&Nq&4Lf3!$+b$L!&aH$O3S5U!sx%!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!uf&S5VQ5U!sB&4O1!t$$!sB&g01nP!vu&3f0n20010!s#$12!s-%0i2I2b!v?%Ii2J2b!#|y$Ji2K1n!s1$KQ!uO45V!un$I!s+$J!s+$Kf0Q1;Q1{Q5H!#`x&zO2!uD+!sC%!uF$Q1;Q5HO2O3dO4i2L1HpB21!w'&<!&iX&z!&sR,z!&sR$5HO3g01o4S5WQ1<Q5H!sV$!{5230f!zD$n!#GS0KQ1}!&Uv%S5XO3i2M1b!uW$MfBQ1{f0O6!|%5o!|%&m!ss1JQ1}f!%F#$!ta%RS5Y!|yF3!$Td%3!$Td_3!$Td'2!$Td/2!$TdI3!$Td[3!$TdIfKQ5Y!u}>1!vu&o!vu1L!#Tc3!v6Q0!v6+n!v60n!v6J2!v6S1EfN!#?>+33!v<AfGg01olS5Z!zs6!v0&!zt&5X!#7&WofG!uw&m!uw0m!uwJ1!uw,8Q29Q!&pC'N!&pC<!vGKM!vG-2!vG9f0g020G!#8\$G!#<v/4cQ4HQ!$8r+!sA'1[O4Q43Q4HO1S5[O3S5\f3Q!#pZ&!sO+f0!#pa$0Q!#v`$!#v\5o!#v\&]O1S5^!#v_,]!s>%_!$7<A1!#ve7!#vKD!#tQ+g021eS5`!sM;!$&H95O6S5a!#t-J!s+$F!s+$!$#t-uQ5CQ2!#@v$!#s_3Q1Xf3!$#b-!s$%f!~P$!x3+!#sm/!s+$B!xA$2IS5!''O,f7!w],6O5!#spFg022fS5cQ5\!#Q0$de!u7$!#t%%O7Q2HQ5\!yP&O3Q1<Q!sT$Q4MO2S5e!uP&!y$-!#uN%!st$f!$1#$5f!y4'5cQ5[Q!s>$!#>U,32f2!#>?'f0!sw92O2S5g!sw&g!sw&fTf3!z1532!z1'hO1S5i!z1-h!s>%j!#}m;5BQ!#wn79O!#wn\f0O1!uq'gO2Q5b!ut04f4!ut-n!#?2&!$3y$Lf0O1n21!s<'211000!s'$!sF%!wp%!w_$e!s}01!#B4;244S5k!$OsbTO1Q3bQ3cQ3d!s7-!$6b%!'3;&nO2S5lQ!$O;3Q3m!s[+!sS'!#@n%!{t'!$OV$Q3oO<Q5^Q!#3-<!$-rD!$%v?jQ4@Q4?!$-['!$-+95l!$,t/!xd=4!v2&!$Rm$3!zB$mO2S5n!$RU,1!'1k$5oO1S5pO2S5q!vC9!u{'Q5mQ5p!vB&!sX%rO<S5s!v:~Q4?Q!$NZ'!tB%t!vEDq!vECS5u!vH'O@g025IS5vQ4GQ4!yo+g026V!$LJ>S5wQ4JO4!s]&3bQ!s7&S5xO2Q!{Da3bQ3e!x3,3e!{:&!x$%4O1S5yO2S5z!wxB3eQ5y!wx'!sX${O<!#4]50!#4]&|O1S5}!#4],|!s>%~!xL~!xL'yO2S60!xLDz!{kSeQ5m!#7\%y!yZ%61!vV:!vM$5{!{P&5rO<Q5}Q!ut{60Q4@Q!{7E61!uiKO@Q5vQ5x!zS'e!zS'!zPd2X!#6i,X!#6d+W!#6_$62!#6_9XQ1W!#6U&W!#6P0!zE5!$~9$2S63O1S64!zE,6!$7q$65!zEzm!#7#H62!z:O5nQ5qQ5sQ64Q65Q!#3z-Q!#3u+X!wi'Q!#3>fa!wl,!s2$!#;R+!'I&'66!wy&7!{k:aQ66!wy&66!#;K1iQ!#@H=!wJa>!t?+!wRI7!wRX!u8%!wR93a!wRo2T!|@-T!wR,R!wE&8!|@:TQ1RQ5G!|8A3!|8'9O1S6:!|8-9!s>%;!wlzX!wdJ8!|8Y:Q6;!|8;T!|8pbQ3f!#<P,f!#<P/SO1S6<O2S6=!#<PBfQ6<!|<'!sX$>!ww84!ww'?O1S6@!ww-?!s>%A!#<P~!#<P$!tn%B!x&D=!#<PRf!#<P'6<!#<P%C!vV:!vM$6>!#<P-6@Q!ut{6B!#<PIC!#<PZf!#<Pk3bQ3g!zP-g!zP0\O1S6DO2S6E!zPCgQ6D!zP'!sX$F!zP85!zP'GO1S6H!zP-G!s>%I!zP~!zP'!tn$J!weDE!zPSg!zP,D!zP&K!vV:!vM$6F!zP0HQ!ut{6J!zPJK!zP[g!zPph!vp$iQ3kQ3q!y\66!y\'LO1S6M!y\-L!s>%NQ4F!wd3h!wd+3j!wd&O!wd:!$|F$p!wd0MQ6N!zZzA!wdJO!wd[h!wd/Z!#i~R9fQ!#g,$3!%<B/3!%<B0S6PO2S6Q!#g3:!%<H'S6R!#g62X!#g6TS6S!#g92W!#g9,!%<|5S6T!uu&!'WQDQQ6Q!'WRS!vJ'1qQ6!%yl$!s-&s!s-&t!s-$O?S6U!#wt&uQ1v!sD&!'L;8!sC&!'H65!s@&!'Q#0S6V!$Wr$m!u]Fp+038!x8%!ub$!'@60!uE$!ug++038!'@<,!sC,!s?$!&K0$F!s3%!&1~$Q!sL'!%N8,!&mw11o!&Z'$g0280S6W!se&!&Z3&1!%ej,!sC-!&xJ%!'-&/!t7$!s<&I!tj+!&}J,!tX3!&y54!zb%!$>T@!s$%!yWGS!|@&9!|@09!#pG2;f0!w<6;!w</:!w<2<!w<';!w</;!w<2<!w<E!vr&;!w7?;!w7?<!v{/<!w76<!w7D>!w7J!uv-=!uv'<!uv/<!uv2=!uvL<!uv?<!uv?=!ub/=!uv6=!uvD?!uvF!z,GW!z,&=!z,0=!z,8!vg'?!vg'>!vg/?!vg2@!vgL?!vg??!vg?@!vS/@!vg6@!vgDB!vgH!u['@!u[2A!u[L@!u[?@!u[?A!uG/A!u[6A!u[DC!u[D!yBG[!yB&!&R+/3A!yB8!vL$B!vL2D!vLLC!vL?C!vL?D!v8/D!vL6D!vLDF!vLF!uL-E!uLLD!uL?D!uL?!&L}-3E!uL6E!uLD!&M?@!xpI_!xp&!&QJ/3E!xp8!v='G!v=LF!v=?G!v=?H!v%/H!v=6H!v=DJ!v=D!td7H!td?!&Jy-3I!td6I!tdD!'^a@!wyGc!wy&!&O7/3I!wy7!uU5J!uU?!&Fs-3L!uU6L!uUD!'\8@!tB6M!t-/M!tB6M!tBD!'[f>!voGg!vo&!&L;/3M!{j8!u31O!tw/P!u36P!u3D!'Y=>!sn,Q!t&6Q!t&D!&FU:!v5Ik!v5&!&IW/3Q!v58!t_$S!ts6T!tsD!'V9<!sl,U!slD!'UZ:!u_Go!u_&U!u_0U!u_=W!t]D!'R|:Q5Z!'g%2r!tY+!tT%X!tT0X!tT2S6XO8S6Y!v:$E!&}[%1SQ6XO4S6Z!s=$FQ6XO1S6[!s4$Q!&~N%!#7YIXO1O2S6\O7S6]Q!#5y7X!#3J'S6^!~12frO3S6_!x%%!tj&2JO3S6`!s:'!v[1S6a!v^2ft!v[:S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2g029U!x_05\p+03Y!w,-6XfMf!%0r$aQ1bp,1S!$<r+37!}/$5d!$7=4f2!sK%2!$68%S6i!$4A$f!s3$jQ5b!$6x3f3O2S6kQ3:f3!s]+l!#]]5]!#]]&mO1S6n!#]],m!s>%o!#\_4!$;i/1uQ4cQ44Q4fQ!%Hr%dQ1uQ3!vR$p!s:0!xi&O2S6qQ4eO3S6rO3Q4iO2S6s!sn:aO2S6t!s:'h!s^&u!s^+v!#^8&!%?A$!%710!s+%!#^H$f4!s<05;f4!%C2,6w!s5/O4f!sj2!sp3TQ1uf4O2S6xO4S6y!sd/!t8,!sV,{O4O4O4!%8Uw!%Cb&5o!v{%zQ4Y!%7u,!w9&{!#`k'!#e~?{!%7B+6zQ4pO3S6|O!%8L'6}!%8L+!u9t]O2S6~Q4YQ!t|W~!%\y&6O2S70O3S71!u/+!u+C!$E99!tL@71!ty$z!tyH!vq,!%<e'[O3O3S72!sl$~!ty6!$F[86O6S73O8O8!$F]Ni2N4__x4!s4$N!$Fk5!#4G&f2f3!#3x$3Q25f!&[R'Xf0!$=x+O2S74O2S75!#FQ'bf2!{w$76Q3:f4!sb%3!#B`&2!&2B%f3!s:$f4O!%Hy&4!%<X%!sz$7O2S78!+@-$f7!#7+'!s+/!$G|6N!s+$Bf0Q5b!$mb,p,1S!$H4,5f8fbO!vF%;i2O!%HP$4!vQ%Oi2P!s7%5!#iY$P!#iG-i2Q3Hi!$[F$Q!$DD+!vH$5bQ5b!$D,8S79!$\R,!$D0%!sI,Q2LQ5dO1S7:!$I4/g02:lS7;Q5!'e,$36O3eQ!s6,2JO3e!#7t5X!#7t%7<O1S7=!#7t+7<!s>%>!#mU<_Q!%[6$8p!#Z2$1\O!%TzGS7?Q7=Q!t%9!%Kp8!%`B8!%ZJ]^!}1G4[Q!~s%@Q4YQ!%R:,!%R7H!s]&!%Q`J!|o1af1!{T&0!{e$!%QH%!s:&1!#4a%A!%Q-8Bf0Q34!w]'_!w]0!%M@MS7BQ!&<U+2JO2S7C!t@$eO?Q5ZQ6ZQ6hg02<<!#@L0Q6XfI!#@H$!$P~$0O2S7D!#@851!#3>$1!#?Y&7E!|5&!z;$FQ2L!sX&!&>&3!&=v'SO1S7GO1S7HO!&:0&7IO2S7J!#A?+!se-!+P#-!+U|1PO1S7!&:v'!s$,S7LO2S7MO2O2O1f0Q6i!|Z6\!|Z'NO1S7O!|Z-N!s>%P!{W6!#AM=6pQ!#@D'!sB4!#@n,6q!#@W$i!%cV-!#@h4{!#@/+!#?K%3!#@9/6x!#?x2!#@j+!#?m~11!#?m&7Q!%QT/!scA!%Oy-7QQ!%Q$/!#=Qw!~+$7Q!#=QM7QQ5AO3!%fh/!tk,g02=\!vjm!%Rz'>!tI$IO2!tH%!vmV!sl,LO2!%Sb-6!#?#P!#>w$Q!#>n43!~V,25f3!%Sd'!#>2%7A!#>'/5EO2S7!&|?$!&P$&25f2!u[$!#?`1!u$$2O2Q5b!#>IL!%?0-!#>:+8p,1Sf5faO6!#6=,O!s+$!#>$/!#=y,6j!$[7&!tt$7J!u?$3:f4Q!#3D+!$[<80!$[<B7?Q7BO:Q5ZQ6[Q6gfE!s1$]Q6fg02>@S7SQ1e!#7/+!#SO?6\!#Pg,!sP+!#Pl+!&JZ/V!sh+1oO2S7T!w&'dQ24Q6iQ!#Pa&6lQ6nQ!#OhF!#5D'6v!s/'s!#4k-S7U!#NX?5!#NX25!#NX,7Vf2!#NXK5!#NX%5O2S7WO4S7X!ss1Y!t;26x!sF1Z!s5/!#6%F!#M#x!#6;$!#LtU7Q!#K#&j!s/'!y1%SO2Q4?O3S7[O3!#6\~1uQ!#LA$!#6\R7[!#5:$!#Mg'!#LyD7O6S7\!#LyR!#4x$i2R4__x5!s4$R!#C60!#5:0!#L@&!#L[/4!yz%]Q3:f5!#L6+!|i'Vf2Q1n!#A<$^!#5f08f5!#5f'5Q1Vf3!sP&f4!s+$8!#LeQR!#Lk0!~H,!#5\'!+n0+!#Lz/aO9!#5bK!#L7A!#L/1!#Kr$!tY,7TO3e!#JE<!$g1hYQ4j!z0+!$9w91!+ul,!#R&&!$c|C7_!v,%!wz$6!#]]'!%{j-7`!uUD!#Mw&!#sH+p!'7W$!tLA!tI&!#MyX1!#M|5!%z3[}!#@BJlQ!#?i%?O3S7a!#@H%!#N/R!%m62jQ7a!#G0$!#NER!%xwBf!$oT$!#NU47^O2!%xZCF!|n-!xH/O!$sq/!#NgMfA!#NN%^Q6ef=!s1$_Q6dg02?SS7b!#ri/Yfrf9g02@fS7cQ5\Q1l!s='ZQ1uQ!#Nf$7EQ7FQ5cQ1lf2O2f0Q6ig02B:!#hl&!$>L4f3Q7OQ!#LT7!{7$p-0!s%/!#6/+!z/4!#=C35;f3!#<b-d!&%l-!#L6+!#LF+{!#Kz~uQ1\O2S7e!#H-/S7f!#KxMe!%vK98O2S7g!&%0'!{h5!%$h:a!s@;73!s@<\!#=B;!#<'88O6S7h!s[<!vm9!v5[7gO3S7i!uz/!te:9O6O7!s$+!%'GSi2S4__p!$}W$Si2T4__p!%xi$Ti2U4__p!#d2$Ui2V4__p!#>?$VS7j!{9<!#>0$!%/Y-8!#=g%f4Q24f5Q24f6Q24f7!#Xd'!%?T%!#M,&2!#Lg%k!#=y$!#>P$O2!%+\B!s+$S!s+$T!s+$U!s+$VS7lf0!#Yx+!#Ii'9!tA%9Q3G!#?b$m!sK-Z!sK4M!sK%n!sH&!&l-'f9O2S7o!sL&R!tz'S7p!sr'W!sr4@!sH%q!sH'R!sH4<!sH%r!sH%p,1S!sC-!&E#$7s!#\B&!'_A&!&nk0!#[\+O1O2!tu%t!sh$!sU$!#7d$!&0i49f6!#@z/!#<V<!vL,af3O2S7uQ3:f3!t+,!sG'!u5$!#Qe'!u5'v!sg-!uw'!sK,!uw&w!sK-W!sK4!vf&x!sK&!#wl&!&H@%7y!xd6!sc,!xd&z!xd6!sK,!xd&{!xd4!ug$|!sL&!xd+!s$'S7}O2eO8!#DD,!#S$$!#9N$4O2!#RlJ0!#Rl1O6O6Q5ZQ6`Q6cQ!&KQ&p,1SQ4M!u,$Q4MQ7CO2O2f_f1f7!}C%!%0u&!sl%Q6`e!sl$aQ6b!sl+!#E[+!sq-!vF%!sq$3!sq9ae!#~]$f_f1Q4P!sE1!#P$$!s$,!wn$Y!s+$Z!s+$!$%9S!$%q$7~!$9m67~!$5Q&6e!wT,e!$,9FrQ6XO;ei2W3BG!#LR$Wi2X3BMP!s3$X!us%n2!#WH$010121!x-/i2Y3BMS!s3$Y!sSEZ4Bag!#7/$Z!sTE[4Ble!#pb$[!sTE\5Bpend!s5$\!sUE]3Btl!s3$]!sSE^3Bar!s3$^!sSE_3Bsc!s3$_!sS'1!sS6212L!zM$UQ6VQ5Z!x~&Q!+EDDp!$]0$O2S80!+1b&!s;/1!+:x-Q!+;Z:!sW-!+;`+!s;-3O7S84!so/!#P?+!so-6PO2S85!zh'PO2O7S8!+']$Y!tO&!++'5!t7'6S8!t{%[!sR$!sI$!sE-4S8!$Ur$\!sB53S89!sB$]!$]VT!sk+<S8:!'X%0!$a'$!v$'Q6P!sT-5S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2Q!#_{-8!x9?80Q81f9!#>{'!#8\+!#_{/!se+!#V8+!xs/8!wp%A!~R'!#`27!#ny4<!#ny%8BO1S8CQ!#ny'8B!s>%D!#`aG1!#o&6!#no'!#nf,S8E!$139eO2S8F!#oC,rO3S8G!#oFE!s+46xf6!#`k%6O2S8HO4f6!#JU,6!sT07W!sC3!#K5'8I!#az-!#K'%2Q5;!#K'z!$0^/fO2S8J!#^WG8JQ4@Q!$0K-8K!$0K}9O2S8LQ4YQ!tnP!#Ia$8L!#TU,e!#b?~!#Ur,8L!#qH'!$0SI!#bw$8L!tkL!stAeg02CLS8MQ5A!tN'!sw'7h!#bu$!#bwT!s+$Ri2`4__x6!s4$`!s+$!#b}7!#c$$!#be-74!#C6%8N!#4'$f4!|A%OQ3:f6!#c22f3O2S8!+yj%Q!$0v'5Q5EO2f6!#X]'6Q77O2f5!t%%Q!#@1$f5!$14%4O2O3f:!#cA7!#LN<!#cG-`!#YI'!$1:/!'<M,!#5p,AO1O!'Xo,!#c_1?!$->$;!#Ih,!#cdv!#7d580O2!$0j87!#7;&RO1S8S!#7;,!s7$TO2S8UQ!#bI'7`eS8VQ8SQ8U!#Yy=!{s$!$/nk!}%@!%40$!&c&/!|L,\!&a|R3:!&gs%!%kZ$a!$-t8=!#;~+v!#dWI!vP<!#dWB!#;5-8G!#:?1!$&]67dO4S8W!w3Z5a!#d,P!&_j'4O2S8XO3S8Y!#e03S8Z!#5$_50Q8MQ8Y!#4{2!#f#Q!&aT$!#f#/S8[!#5bU!#5H1af3!#4;%0Q77!#f-'S8\!#4<%2Q5EO!sJ'2Q8P!#f>2!#49<!z-$;!#3Y,!#3u-!$j5$!zJ+yp+01[!$#0/!#f^Mp+02?!#fa$84Q8@!#E+4!#IG082Q83!#Dz/W!#Dz6W!#4<,W!#I|/!#Du%]!#Du?8CQ!#DFR!#C}4!#Cr-!#DX%qg02D3S8^!${l$D!&yn$WO2S8_Q4!#>i$3!#D?V!#gF+!#D:5!#Ck0!#Du3!#DG6!$#L0!~4C!#Bi~11!,rZ$2S8`!#BnZ`Q!#eC0!#Bc|`!#BcY`!#BcigQ8MQ5>!#B^r!s+$!#BV?!#B=$!#B4&7R!|i$!#AO+f4!#AGzW!#AG0r!#AGD>p+01X!#AG~Q5\!#41282!#AB$!#@R?!#~5amQ4YQ4m!z6+!#~5=WQ1WO!%VGIQ1!#~$$XO1!s\$!u;D!#}s&A!#7C+r!#@?~!#@?2!#6t18^!s+$_Q6qO3!#6d%!#@`:!#@PD!#?;hX!#?;O51!#>}1a!#>}c!#>d+f3O3S8bQ1bQ7k!#>_O?!#>_4r!#>_,!xj'up+01W!#>_^;!#>_%6Q8?Q5WQ1!'wA/!#`R&c!s>$QQ1efR!#`M1f!#aq&!$k]-8O!$k]18dO7i2a1z!vN$aS8e!t;&!#pS+8eg02EES8f!vc$!tA,p+039!tD;!t>+O2O7!t'%p+027!''v/1JO6!sr,8!#b_2!tR,!sz/!uq$O7!s7$aQ4`!#A8$!%>]+2O2!vO'@!#?Z$Eaf1Q1ZO2Q1R!sq0:O1f1O3!#ns'2000!yG$!%Br$U!&x\/77O2!uX$O!#y$$ag02F>p+03;fT!$Da5!t83O2Q1Zf2fDf@!#P,5:!#P,&gO1S8h!#P,,g!s>%i!#Olt!'3#,!#OwYYQ4o!}X+j!sVBoQ!$Li0!#PAO4!#yN&1RQ4rO2S8kQ1bQ4r!$J#$!#PM7!'2|13:O3S8l!}J-!#7;=hQ!w8=!#8=+!':;,q!#8=J!t$;!$7/t!'0B,8a!$5@X56!#Mc%!{f'!'-WVt!$4x[1f0O>!#4v5!-%C0f1O3g02GY!sD/Zf1!x4A!|Fg8j!{'S8k!zi5Q!zSh!#>SBg02I6!s-&_!s-%J@!$?f%!#>fF!',Z\\!~wB[Q4@!#I8+!#J-a!#?T$!#J-4!tka0!#4d,!#?mN!w\,!#:J+f!#T3$8b!#5$'!$bx'!$nw$!#?s@!&3i/!#>R-@O1O2f7f6p+01S!&7mHO5O6i2b2Hi!t~$bi2c1!s1%c!#?>9!#>X-dO7ei2d2C!'R2$dQ8c!#=l&85g02J^Q!#=M-!}i-S8m!$'y$87Q8>g02L;!#XR1!#yJ%g02MOg02N_!#yT63g02OmS8np+023g02Q;!#Xw/Z!#Xw2!$-z$!#XO^!$W1:!#V\$yf4Q6w!$}Y-!#af&!$d|;!$@K-!#Vt~!#VtC2Q1H!#?R$o!#VtZo!$|1&LO2S8pO3S8q!#W&~!#VJ&o!tyIqQ!$Uu9!${UT!s+$!${M?1!$bk/1Q74O2S8rO!$UY+3!$aF+!$zw$L!#q;23!#q&$!s`$s!s:&4!sN$!${%b!+'T+!$cr45f8f<!${-&!s+$!#V'v!tO'3L!$z;'!s;,8n!#V8E!#Bd&N!~G,f!#S{~!$yh~!$yh9!|R%tQ!$R_V!s]&!$yheLO!$yh4L!#D<:Bf0Q3J!wY,i!$ygZ!t:%!y&0!tA%eO>Q87eQ5ZQ88Q8=Q5WQ2cQ2eQ!#:T,!+2$+!$5}7f0O2S8u!#E2$!s3%v!#Q_%2Q8f!+Em-!#wa$S8w!t,+!#RX$!t0=8uQ!st,!+1B%ep+01F!#RN0!sh=3W!#Ft&eO2S8xO7!#m</9!uW@3WQ8xf:!#49'!sQ,!#mH/!sg-!#z_+3WO2S8yO!$36N=!#Qr&zO!'L4,8zO1O2!#mhG!#<B9!$k334{!$j|-f5Q7V!$l@0!#m%%5!s647Z!$kTH!#<O~7KO2S8{!#<JZ{!$k_,!sv$35O2S8|!$kT~!$kT,8!$mbH!t{+8|O!$kT;!$k9Z!s+$!$k1?1bf1!#<D+!#<\15!s>%5!#<H$!$/$,4O2O2S8}!#<k&!#<Z+f5!#<Y'!$jua3W!}#/!#<c8;!$jo~Q5\!tP-8y!$,}88!~&'~O1S90!~,-!s7$1O2S92!$,}/Q90Q92!#=<DX!#45,b!#==I!t%<!$i+~!$i+X50O3S9!'b;$!}F68[!$h9]!'al$0f!wD$4!#<y2!{/-2O2S95!#ZFEV!zN0fe!#Z@[0O?i2e2Zi!s6$eQ8w!#;-&88!#=8$9Q8<!$$q3!+Hx+!#<&3T!vo$G!#WH$RRf0O1g02S2!z_/Q1RO!$_l$c!#OV-!$W0+!#;-/P!#;-59!&dc'!$%Dd!z1&!$F@7fO2!$Fr+8GO3S96O!%7+8!$%s'6pQ4h!$%K`8!$Fi%8O2O4f8Q6x!s,$!sQ/8H!$%$-f8!#QJ2!s|9!s6%!t&$7O2!%${0!sF+5;!su1O!$&,~!$&,G!#R7$97!#<kY97!#<k21HO2S98!#<k~!#<k,97!#<kM97!#4D&!tx%TO2S99!#?k&GO2S9:O3S9;!#=7<!#__V!#l~%!tB%PO2S9<!u''!s}`!uJ%8Q9<O3Q8MQ9;!s}4!$lw8:!%9X$!$+3di2f4__x!#IF$fi2g4__x!$cM$g!#7V3!s%5aQ1bf5f7!#4A$7!$GC$!$H3&!sE&7f8!sE%8Q25f7Q95!#Ua27!#Ua$8!#8G'!sP$5f6O2S9=O2f7!#8c&1R!%+O$D!vW$=!sc$!~g$3f=!#@R7!#@^N!$,k$f!s+$g!#@p1P!#@m32mQ!,-='!$,{%1Q!+aW3!s>%O2O1S9>!#AI2p+01H!%$x$>!#:B,!#ASv!#8v68T!$-C%V!#W4JS!#9},b!$+2~!$+2%!#9t196!$EQA!#7~55Q5;O4f2Q7X!#8J;5!#9:$5!$;'N!$xR:\!#B2I!~Z&:!#L_&KO2O3S9?O!%+@<!#4g[99!#4\l50Q99!#4\%?!s}3!$FG$!#Lkuf5!#ZP'25!#b;$S9@!#ZY/1Rf3!~y,@Q9=!$Fl$8}!$/+6!#LPL3Q!~I3@!~I:@!~I'!|4-ep!,Pi&K!#Lo/!$/YP1kO?Q89!#EK$:Q8;Q5ZQ2_fQO!,T=+!s3&!,F\K37O1O8S9A!#Yk$QO3S9B!sg$IfQ!,AO&S9CQ2PO2S9DO2S9EO2Q5Zg02TRS9FfQO1g02V1S9G!s2&WLg02Xg!#G4+g02Z8Q9!&D&'9G!s0&p+01dO3f9f8O7g02ZS!s[0[l!s[C6O4Q5Z!ur-9Eg02\G!s8%!ss0]`!&Q%]O<p+01`!#HZ$!%2Q-1aQ1bg02_5S9H!#u='g02`IS9I!#HM$!%Mr%!%2s&a]!tW^f3g02c0!xI@!'+#7;!#RV%9JO1S9K!#RV+!s7%LO2S9M!#8K;7jQ7lf0Q7pQ7qQ7rQ!%#n$!%#A%!%#s'2;!#=l$S9N!%#Lf!%#B%!%$z+C!t,'OQ!$|Z$9O>!#;\,!$|\$!#MA$9H!#Xu+!wO4!$|tY8Q5ZQ9BQ9DQ7bQ!|C&!yx&p+01\Q!%8q$!s@%8fQ!yF55c!}OJ:O1O8!%9B-dB!s]G;O1f3Q9KQ!x;F24Q!%-}$!%-^$!%-M&!#P`/9>!#PU&O2!xi,!xMf9O!tH$v!s+$w!s+$x!s+$y!s+$z!s+${!tf$!%&O%!tf1L!tf,!s$,eO:!x}4!w8L<!w8$!%'+e9CQ2P!%&>,a!%&8-25!#6U%!u#$f>f1p+01Z!%&C79C!%&C&!sM&Y!sM7!%&C'8:!$@'&!$?k$1!%%]&8A!,I218]!&VJ7!$>e/!s='!#m?-!#WB$!,4-39!,-V+!sI%S9PO!,-Y2!s9$1bQ2l!#WB,!s$%!u>$ap+01VQ85Q8mO6Q8;eO!%+r1!&Y]Vp!$zn@?eQ6UeQ5Z!uC&1v!sW+!&Yb8!sE+!vF,S9!$R1%Q1m!sE+!&Yi+S9R!&Ye$!t5$9QQ9Rp+0!$Ct$`!uO$6V!ua$Q5ZQ6SQ6T!vt$2Q1uQ!&^E,g02eU!&NU&fX!#KI+59!&^X$f3fD!#8F5>!#8F&SO1S9T!#8F,S!s>%!#He'r!/>c$!sF&f!$Gh$9V!#H~;!#Hl/!%Ej=6x!#Y~/1Q5;!#H$D!#VIV9!#G\$!$50&S9W!#FJG>!$gh37O2S9X!$ey&!%h[5!tm;!t@Vn!u0$X!+HK,!$D2T!%gg<!#Sd$94f!#GF%7k!#3F$!#S}+!#e&%Y!#G^$b!#mQ+WQ1Xf4!#P6&!#4]%!$Dz8!%gE3!#8j3Q26f=O1f>f:!$6v/!#RD%i2h!%~Y%1!s7$hi2i!s7&2!s7$ii2j5cstr!sF%j!#9D/9TQ!{+3!zu>!+H`-1!$%%W\!#MX+!$r5C!t1$`!$qv1f0f@f;O2!v#-!#J%F!uln1!#mXW!}3F!$W6'9!$Xb+9Z!{+I!zu'bQ94Q2<!zN%9Y!#lZ9f0Q26f?O1f@f:!$&aS!vj0O=i2k3Haw!tV$k!s+$7i2l2H!%;T$li2m2H!%:1$m!s+$!#>6$!'bX$2fEO4O4i2n3A4!uS%ni2o3A47!s3$oi2p3A4!$X:$pi2q3A0!#nL$qi2r3A3!s3%ri2s3A2!s3%si2t3A4!|9%ti2u3A!+i}%ui2v3HFM!s3$vi2w3Hag!s3$w!#;n$i2x3Hms!s9$x!s+$Li2y3Hg!%<n$yi2z3Hso!s3$z!%<{D{5Hfil!%>#${!sUE|3Hf!t7%|!sSE}3A1!s3%}!sSC!s+$x!%>M>!sL+4!sr7126!sL15!sL=i2~1e!vX$~i303MHmpB2130i311T!s1$1i323HINpB0132i334HOUT!s4$3!s~+0!um:345Hstr!y_$34!vDD353HPB!sS$5!sSE63HHD!sS$6!sSE73HPV!sS$7!sSE82HW!sR$8!sRE92HS!sR$9!sRE:3Hsp!sS$:!sS?!{-$3;3Ho!zJ$3;i3<3Ha!{-$3<!w;E=4Eout!sT$=!sTE>3E!&9C$3>!u8E?2Lh!sR$?!sRE@2L!uc%@!sREA2Lw!sR$A!v7EB2HC!sR$Bi3C3H!%KR$3Ci3D2MF!s2$D!t?EE3HAG!sS$E!sSEF3HR!z$%F!sSEG3HR!tn%G!sSC!wcEH2Z!xe%H!sRC!s+$e!sxEI2Zs!sx$I!sxHd!ugEJ2C!xV%J!sREK2C!xV%K!xVEL4HGR!s`$3Li3M2!%Pv$3M!t4EN2!%Pu$3N!sREO4H!%Pu%3O!sTEP5H!%PG&3P!sUEQ5Hlen!w6%Q!sUER3H!%PI$3R!sSES3H!%PI$3S!sS'!%PI:i3T4Elb!tV%Ti3U3Eh!s3%U!yGEV3Ew!sS%V!sSEW2H!}E%W!sREX2H!#8:$!%V8'10!u6;Y3WhspB213Yi3Z2P1!s_$Zi3[3P12!s3$[i3\3P1!s@%\i3]3P!#<`$3]i3^3HDI!s3$^i3_1X!s1$_i3`1!#::$`i3a2m!sb%ai3b4reg!uk%bo").
Qed.

End Walk.
End FXG.
