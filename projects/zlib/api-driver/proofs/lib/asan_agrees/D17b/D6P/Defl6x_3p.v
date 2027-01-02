(* mmap-port (Part D, unit E, E15 W4,           ): the P twin of        's              (EXTRA_STATE, W2) on the dsl
   PLAIN image (D6P), on W1's P record facts (D6P/Defl6x_1p) and W2's P string-state facts (D6P/Defl6x_2np: SI, fp_pre6,
   call_crc_pbop):
   - from EXTRA_STATE's body at +0x70c: no extra field -> status := NAME_STATE, +0x9b8 ([ex_nonep]); else beg := pending,
     left := (extra_len & 0xffff) - gzindex ([ex_somep]); the first trip (memcpy of the extra field into pending_buf,
     HCRC_UPDATE(beg), gzindex += copy, the inlined flush_pending: [t1_gop]), the loop's trips at pending 0 ([lp_gop],
     [ex_loopp]), the final copy ([fin_gop]), then gzindex := 0, status := NAME_STATE, +0x9b8; or +0xdf8 (the return
     with pending output);
   - [extra_blkp] all of it, against        's gzx_extra (the model's DeflateGz.deflate_extra_state, [gzx_extra_eq]),
     with a0 = strm at both ends (              ).
   The plain build inlines flush_pending twice here: the first trip's (+0x7a8, length in s6) and the loop's (+0x8b0,
   length in s8), walked by [fc1_blk] / [fd1_blk] / [fl1p] and [fc2_blk] / [fd2_blk] / [fl2p] as Defl6x_2np.nm_flushp.
   The model (ex_trip, extra_loopm, gzx_extra and their lemmas) is        's text, verbatim. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr4 ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Crc6p Defl6w_4p Defl6x_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Defl6x_2np.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Defl6x_3p () := KReplay.lz_vm "#%>oC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z!tLh8GzHeader9gz_h!s0$00C!s~U4D17b3D6P9DeflKit6p2DI!sod6Apip8DEFL_K6p!sui9!su$FR!sva8!sv$_1p5HREGS!yA25Logic2eq00C8!wkUPropExec4getrK!zgD!{|>1Z!{u/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC!|6r9ds_gzhead!y&ex_1p9gzx_cells!svnapart!y/83and00C56Stdlib6ZArith6BinInt1Z2le!x@@1!vmsCds_pending_buf_size!tl>t!sB<3po!xZt:!xZ$index!t%s8cs_adler!t#s7ds_strm!vG=add!sC<6modulo!}/Y6MemRel4cell!{3[2DP5DPImg5psegsK!#;N:3nat!#3f3!sE2!zkg!#:D'8gzh_tex!z@>opp!t@uime!s{o6gzh_os!syo=gzh_extra_len!uxthcrc!#5qh7gzx_buf!tqo9!us+!y-<4land!u8nstr!w'tna!y}q;gzh_commen!#9~82ex00I!#@/T6CatSim6msteps!#@ramkst!w__6Segs6p7s6p_romC<!xRe3p3FXG4Walk6t1a_pc!#J%;4bool00C!sF<andb!sD=negb!#4z<eq!sC>ltbK!tdA!#>fs;set!#>g&!#:<X8DSLayout=p!#?X-!u\=su!u\C2!u\x!#?X&!u\X9!#F{$Tac6reg_in!u9=lis!#<1>!sF%1C4!v>&5Lists4List2In!zT=prod00K!sFA1!#5fh:gzx_r!#Gd$!#@A^<disj_frange!#HVi;!ti$egionsC!#HX7notI!wCA!vd=!#U]&1!#CP<of_nat!#9ninul!#=sY!w|;cell_m!w2n!sw$!#[0-!#9d-or02I!s@;0!s@85False!wJ4!s],1!s@9eq01!sw8!#RV$0I!|_'9micromega:ZM!s1';!x5%!v%$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!{0=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!xu4!uq31!vX<8B!uJ&C!y%@CZ!sT$Checker_sound!sXA=!sX0C!y=<4find!y>F8!v$I5!#4]C2!soI!x-F7!#5O;=mod_pos_bou!uT8!|2,!#9|_<DeflSlow6_1p6wf_lbs!#>Nr>ds_lit_bufsize!#6+h>!#[h'_hullC;!s{Y2DP2Zd4DS6p9ds6p_SIZE!#Bya6p!#Wb$!slYZ!sl&8zsl!t\%!#Cb;mul!t3Y7BitsLib2BR!wTd!#hz$Fd!sojRZ!z=s9ds_wind!#_@t7ds_prev!s~w!#erY!v$E_!}:Z!t$@<ds_hash!t'%!zR`6BR_out!}:b;dsl_scalars!sqb:dsl_array!#5pf9TreeM!s0$tree_len!toc9dsl_pendA!#J]_9!s7$!wB]!sm&6mapped!uJb8d!#5T&!tZ_5!#Mk]!tY,p!#3El6ZIface7arr!#bEi!sx/get!#:Ydprev!slehead!#;Ga;z!}yd!sq'9zsl_input!#AbcBlkApi6p8zsl_outA!#;>h6RZmisc!ssi3CST!u_l5rod!#~ye!tg%GDo!{Zm3ar!#t#s8cs!y?&!#I|;length!tGs:cs_out_!#?5u<cs_avai!zn$!#Zd76eq_in!#CIi<!#[v$_fact!}oc6zp!#>K]!sl'5zp_in!uTi9dsh_flush!svi8!#;u$_i!#R?5;ZifyClasses;rew_iff!y7$!x22Peano2lt!siB5mkrel!#X2;3nat!$&344Znat5Nat2Z6inj_l!|$=3fs!sC-!#e@$7ListDef3nth!#4Ak3ZRF!tT=snd!$0d@;bv_unsigne!#u$eApip4dp_S!sqi7d!#PL%!sth5d!{`h!sr+za!#<xcp_zalloc!tcnf!tcb8zp_zfre!#WA_!$:/'9frame_img!#F:_:fields_nth!#L/fl!s1$!#Hdfvals!#p^69nth_error!#Z'e@ds6!#u80!#D0e!$3q$!sofstate!#8Ni!#]Z$ij!tfY:FillWinMem5!sp$!#6ck:zr!#rX'!#\p:8eqb_spe!#}u<7reflect!#}x3!#?_$8!#?_$_rK!#9-96Forall02I!|ZY!#y?$8sidecond00C!snac_deno!|VZ!#zu+3mkE!#:`<app!t/c6NoVa!#RYZ!sm,2F0!uadF0'K!x'i5!snY!$G1,4e!#pE$!sni1!uNj1K!$Ts?5Instr;branch_!sX&!tHi3!sn`6!~~%01!#;/_<cell_read_a!$?><9mod_small!#rIE5!$5g^3rdnC!y7c2ed!$Z8:?!s<26BvBase=bytes_le_to_ZK!#uq?!#|N/!#t=D5Psatz06!sOK2!tLN1!#tJ?3!wsF6!#8JB1!#7Z_9scs!#7[h=!t^%_of_rev!$%n73and!t~[!t7,7pins_okI!#4Uh!$%{F!#zKE4!{{evv!v9c8vb_go!#:xe8f!soj7rg!so$I!#6Hf!#@,`7flat_ok!sk`6sok_ok!#4lJ>Riscv!sE+8store!tR\!vu,>symex_!su'I!#XA8e!#WWEe!#XeA7!#YP%!sMB9and_morph!#FH8!#Z:$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#[8Dapp!v@>9is_nonneg!#<g;>pow_po!sND:pow!sJ'!td59SatDivModCZ_mod!sP&!s{C6to_na!#7`c8!}Z&!~Kd;!zT&ound!$LWrdfCx3p!#Bo_9sym!$ny%1!#4>`sentry00K!slg1!#H>i3I!v;j!#6e`3run!y_d!v8$!t]%!$sk=N00!#cR@5bv_eq!#9+`regs!#9+d_reg!#<;dchang!#~|Z!sn-sr_pi!$&8Z!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#G%^!v-+_log!#MqU7CatExec6wbytes!#M/RZ_to_le_!sc$!$K59x!$@U`!#f;+HREGS_via!#=|79False!#v&g6x_1p=DI_st!$pm]!#b05!sz&!$[m&!#_]:tra!|-b6s!$,I]!}b,:!$ZA$_su!$_S<7div_mo!$qi<3div!$G3@neg!$G3$!sM+5!#B2$PreOmega1Z;div_0_r_!$oG-!sL5mod!sL'!#S/M3!#T+J4!#NI=3Pol!%#UA!#SyF7!#OTD5!sIE6C!#=mb6szwrap!#h-<lt!#h-A8BoolSpec!#@9Z!#?K3;!snj<!#`cS!#Z>K5!sOK7!uBj4!$,ir:!%%#+!#Gmq7finb_pc!u$tset_statu!$R>s:NAME_STATE!#v8e<!#v8-!#;Zg<!#9G$!us%".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.

(* ===== the walk kit (Defl6x_1p's) ===== *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  pose proof HRG as (P8 & P2 & P9 & P20).

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

(* the stops of the EXTRA runs: the returns from its calls, the trips' joins, the final copy, NAME's body, the early
   return and the callees *)
Definition dfCx3p : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0x73c)); (addr! (AddrP.f_deflate + 0x76c)); (addr! (AddrP.f_deflate + 0x78c));
       (addr! (AddrP.f_deflate + 0x7b4)); (addr! (AddrP.f_deflate + 0x7fc)); (addr! (AddrP.f_deflate + 0x810));
       (addr! (AddrP.f_deflate + 0x82c)); (addr! (AddrP.f_deflate + 0x854)); (addr! (AddrP.f_deflate + 0x874));
       (addr! (AddrP.f_deflate + 0x89c)); (addr! (AddrP.f_deflate + 0x8e4)); (addr! (AddrP.f_deflate + 0x8f8));
       (addr! (AddrP.f_deflate + 0x908)); (addr! (AddrP.f_deflate + 0x91c)); (addr! (AddrP.f_deflate + 0x950));
       (addr! (AddrP.f_deflate + 0x968)); (addr! (AddrP.f_deflate + 0xd98));
       AddrP.f_crc32_z; AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_flush_pending] [].

Local Ltac runx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfCx3p fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Abbreviation DI_st_status := (Defl6_1p.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6_1p.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_gzindex := (Defl6x_1p.DI_st_gzindex ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_pending := (DeflKit6p.DI_st_pending ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p HH).
Local Abbreviation gzx_cell_m := (Defl6x_1p.gzx_cell_m ROM mem S p zp ds sp).
Local Abbreviation gzx_apart := (Defl6x_1p.gzx_apart S p zp ds sp).
Local Abbreviation gzx_apart3 := (Defl6x_1p.gzx_apart3 S p zp ds sp).
Local Abbreviation gzx_cell_ap := (Defl6x_1p.gzx_cell_ap S p zp ds sp).
Local Abbreviation gzx_apart_hull := (Defl6x_1p.gzx_apart_hull ROM mem S p zp ds flush ra sp HF).
Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).
Local Abbreviation SI := (Defl6x_2np.SI ds).
Local Abbreviation SI_adler := (Defl6x_2np.SI_adler ds).
Local Abbreviation SI_flush0 := (Defl6x_2np.SI_flush0 ds).
Local Abbreviation SI_s := (Defl6x_2np.SI_s ds).
Local Abbreviation fp_pre6 := (Defl6x_2np.fp_pre6 ds).
Local Abbreviation fp_pre_HI := (Defl6x_2np.fp_pre_HI ds).
Local Abbreviation call_crc_pbop := (Defl6x_2np.call_crc_pbop ROM mem S p zp ds flush ra sp HF).

(* ===== the model's EXTRA_STATE, with the stop state before last_flush := -1 (       's D6U/Defl6x_3 text) ===== *)

(** one trip of the copy loop, up to its flush_pending *)
Definition ex_trip (gzh : gz_header) (s : deflate_state) (beg : Z) : deflate_state :=
  let copy := wrap32 (ds_pending_buf_size s - ds_pending s) in
  let s := copy_extra gzh s copy in
  let s := set_pending s (ds_pending_buf_size s) in
  let s := hcrc_update gzh s beg in
  set_gzindex s (ds_gzindex s + copy).

Fixpoint extra_loopm (fuel : nat) (gzh : gz_header) (s : deflate_state) (beg lft : Z)
  : (deflate_state * Z * Z) + deflate_state :=
  match fuel with
  | O => inl (s, beg, lft)
  | Datatypes.S f =>
      if ds_pending_buf_size s <? ds_pending s + lft then
        let x := flush_pending (ex_trip gzh s beg) in
        if negb (ds_pending x =? 0) then inr x
        else extra_loopm f gzh x 0 (wrap32 (lft - wrap32 (ds_pending_buf_size s - ds_pending s)))
      else inl (s, beg, lft)
  end.

Lemma extra_loopm_eq : forall n gzh s beg lft,
  extra_loop n gzh s beg lft
  = match extra_loopm n gzh s beg lft with inl t => inl t | inr x => inr (set_last_flush x (-1)) end.
Proof using .
  induction n as [|n IH]; intros gzh s beg lft; [reflexivity|].
  cbn [extra_loop extra_loopm]. unfold ex_trip.
  destruct (ds_pending_buf_size s <? ds_pending s + lft); [|reflexivity]. cbv zeta.
  match goal with |- context [if negb ?c then _ else _] => destruct (negb c) end; [reflexivity | apply IH].
Qed.

Definition gzx_extra (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  match gzh_extra h with
  | None => (set_status X NAME_STATE, false)
  | Some _ =>
      let lft := wrap32 (Z.land (gzh_extra_len h) 65535 - ds_gzindex X) in
      match extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat lft))) h X (ds_pending X) lft with
      | inl (s1, beg1, lft1) =>
          let s1 := copy_extra h s1 lft1 in
          let s1 := set_pending s1 (ds_pending s1 + lft1) in
          (set_status (set_gzindex (hcrc_update h s1 beg1) 0) NAME_STATE, false)
      | inr x => (x, true)
      end
  end.

Lemma gzx_extra_eq : forall h X, ds_status X = EXTRA_STATE ->
  deflate_extra_state h X = let '(st, b) := gzx_extra h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof using .
  intros h X Hs. unfold deflate_extra_state, gzx_extra. rewrite Hs, Z.eqb_refl. cbv [negb].
  destruct (gzh_extra h) as [l|]; [|reflexivity]. cbv zeta. rewrite extra_loopm_eq.
  destruct (extra_loopm _ h X _ _) as [[[s1 beg1] lft1]|x]; reflexivity.
Qed.

(* ===== arithmetic and memory helpers ===== *)

Lemma wrap32_small : forall x, 0 <= x < 2 ^ 32 -> wrap32 x = x.
Proof using . intros x Hx. rewrite wrap32_mod. apply Z.mod_small. exact Hx. Qed.

Lemma land65535 : forall x, Z.land x 65535 = x mod 2 ^ 16.
Proof using . intros x. change 65535 with (Z.ones 16). apply Z.land_ones. lia. Qed.

Lemma cell_low2of4 : forall segs m a v, cell segs m a 4 v -> 0 <= a -> a + 4 <= 2 ^ 64 -> cell segs m a 2 v.
Proof using .
  intros segs m a v H Ha Ha4. unfold cell in *.
  pose proof (rdn_firstn segs m 4 (zw a) _ 2 H ltac:(lia)) as H2. exact H2.
Qed.

(** the extra field's bytes, read through DI's current memory *)
Lemma gz_extra_cells : forall m1 m X G E N C h l,
  DI m1 m X -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  cells DPImg.psegs m E 1 1 (Z.land (gzh_extra_len h) 65535) (buf_get l)
  /\ (forall i, 0 <= i < Z.land (gzh_extra_len h) 65535 -> 0 <= buf_get l i < 256)
  /\ 0 < E /\ E + Z.land (gzh_extra_len h) 65535 < 2 ^ 64.
Proof using .
  intros m1 m X G E N C h l HDI GC GA EX.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (E0 & E1 & Cs & Bs).
  pose proof GA as (_ & AE & _). specialize (AE ltac:(lia)).
  split; [| split; [exact Bs | lia]].
  intros i Hi. pose proof (Cs i Hi) as Ci.
  apply (gzx_cell_m m1 m X) in Ci; [exact Ci | exact HDI | eapply Defl6x_1p.disj_sub; [exact AE | lia | cbn; lia] | lia | cbn; lia].
Qed.

(** a block of bytes stored into pending_buf at [i] *)
Lemma DI_pb_upd : forall m1 m X i (vs : list Z) (bs : list byte),
  DI m1 m X -> length bs = length vs -> (forall j, (j < length vs)%nat -> ZChkAdl.bnth bs j = nth j vs 0) ->
  0 <= i -> i + Z.of_nat (length vs) <= PBL ->
  DI m1 (wbytes m (zw (PB + i)) bs) (set_pending_buf X (arr_upd (ds_pending_buf X) i vs)).
Proof using HH.
  intros m1 m X i vs bs (HB & HR & HS3) Hlen Hnth Hi0 Hin.
  pose proof (DeflKit6p.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HSr & HPBr & Hdisj & HF40 & HF5936 & HF5940 & HFPB).
  split.
  2: { split; [dsred; eapply (DeflKit6p.RZ_st_PB _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite Hlen; lia]
             | dsred; exact HS3]. }
  pose proof HB as (A & B & Cc & D & Ee & Gg & H1 & I1 & J1). unfold BitsLib.BR. unfold dsl_SIZE in *.
  split.
  { apply (proj2 (scalars_set_pending_buf _ _ _ _ _ _ _ _ _)).
    apply dsl_scalars_frame; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact A. }
  split.
  { unfold ds6p_arrays in *.
    change (dsl_arrays DPImg.psegs ?M S (set_pending_buf X ?x)) with (dsl_arrays DPImg.psegs M S X).
    apply arrays_write_other; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact B. }
  split; [unfold tree_lens in *; cbn; exact Cc|].
  split.
  { change (ds_pending_buf (set_pending_buf X ?x)) with x.
    pose proof (cells_wbytes_bytes DPImg.psegs m PB PBL (arr_get (ds_pending_buf X)) i bs D
                  ltac:(lia) ltac:(rewrite Hlen; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros j Hj. cbn beta.
    rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Ee, Hlen. unfold zlength.
    destruct (Z.leb_spec i j), (Z.ltb_spec j (i + Z.of_nat (length vs))), (Z.leb_spec 0 j), (Z.ltb_spec j PBL);
      cbn [andb]; try reflexivity; try lia.
    apply Hnth. lia. }
  split; [change (ds_pending_buf (set_pending_buf X ?x)) with x; rewrite arr_len_upd; exact Ee|].
  split; [apply agree_out_wbytes; rewrite ?Hlen; try lia; [exact Gg|]; intros x Hx; apply HFPB; lia|].
  split; [apply mapped_wbytes; exact H1|]. split; [apply mapped_wbytes; exact I1|].
  intros x Hx. apply wbytes_grows. exact (J1 x Hx).
Qed.

Lemma nth_map_seq0 : forall (f : nat -> Z) k j d, (j < k)%nat -> nth j (map f (seq 0 k)) d = f j.
Proof using .
  intros f k j d Hj. rewrite (nth_indep _ d (f O)) by (rewrite length_map, length_seq; exact Hj).
  rewrite map_nth, seq_nth by exact Hj. reflexivity.
Qed.

(** memcpy(pending_buf + pending, extra + gzindex, off): the model's copy_extra *)
Lemma call_mcxp : forall regs m1 m X G E N C h l off (ra' : word),
  DI m1 m X -> getr regs 1 = ra' -> ret_ok ra' ->
  getr regs 10 = zw (PB + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) -> getr regs 12 = zw off ->
  Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  0 <= ds_gzindex X -> ds_gzindex X + off <= Z.land (gzh_extra_len h) 65535 ->
  0 <= ds_pending X -> ds_pending X + off <= PBL -> 0 <= off ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m s6p_rom) (mkst R ra' M s6p_rom)
    /\ DI m1 M (copy_extra h X off)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HWF MEMCPY.
  intros regs m1 m X G E N C h l off ra' HDI P1 Hret P10 P11 P12 GC GA EX Hg0 Hg1 Hp0 Hp1 Ho.
  destruct (gz_extra_cells m1 m X G E N C h l HDI GC GA EX) as (Ce & Be & E0 & E1).
  pose proof GA as (_ & AE & _). specialize (AE ltac:(lia)).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  assert (Hdj : PB + ds_pending X + off <= E + ds_gzindex X \/ E + ds_gzindex X + off <= PB + ds_pending X).
  { destruct (Z.eq_dec off 0) as [->|Ne]; [lia|].
    pose proof (gzx_apart3 E _ AE ltac:(lia) ltac:(lia)) as (_ & AEP & _). lia. }
  set (bs := fbytes (buf_get l) (ds_gzindex X) (Z.to_nat off)).
  assert (Hrd : rdn DPImg.psegs m (zw (E + ds_gzindex X)) (Z.to_nat off) = Some bs).
  { subst bs. apply (cells_rdn DPImg.psegs m E (Z.land (gzh_extra_len h) 65535)); [exact Ce | lia | rewrite Z2Nat.id by lia; lia | lia | lia]. }
  pose proof HDI as (HB & _ & _).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & _ & MP & _).
  destruct (MEMCPY m regs (PB + ds_pending X) (E + ds_gzindex X) (Z.to_nat off) bs ra' Hrd
              ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)
              ltac:(rewrite Z2Nat.id by lia; lia)
              ltac:(eapply mapped_sub; [exact MP | lia | rewrite Z2Nat.id by lia; lia])
              Hret P1 P10 P11 ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R & Hms & B10 & Hfr).
  exists R, (wbytes m (zw (PB + ds_pending X)) bs). symex_pc_lit_in Hms. split; [exact Hms|].
  split; [| exact Hfr].
  unfold copy_extra. rewrite EX. cbv beta iota zeta.
  assert (Lt : length (buf_take l (ds_gzindex X) off) = Z.to_nat off) by (unfold buf_take; rewrite length_map, length_seq; reflexivity).
  apply DI_pb_upd; [exact HDI | subst bs; rewrite fbytes_length, Lt; reflexivity | | lia | rewrite Lt, Z2Nat.id by lia; lia].
  intros j Hj. rewrite Lt in Hj. subst bs.
  rewrite fbytes_nth by (try lia; intros i Hi; apply Be; rewrite Z2Nat.id in Hi by lia; lia).
  unfold buf_take. rewrite nth_map_seq0 by exact Hj. reflexivity.
Qed.

(* ===== EXTRA_STATE's blocks ===== *)

(** the record's extra pointer (gzhead + 24) and extra_len's low 16 bits (gzhead + 32, lhu) in DI's current memory *)
Local Ltac gz_ext_cells GC GA HDI m1 m X G h CE RE CL :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let AG := fresh "AG" in
  let CL4 := fresh "CL4" in let RL := fresh "RL" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & CE & RE & CL4 & RL & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in CE; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 24 8); [exact GA | rcin | lia] | lia | cbn; lia];
  apply (gzx_cell_m m1 m X) in CL4; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 32 4); [exact GA | rcin | lia] | lia | cbn; lia];
  apply cell_low2of4 in CL4; [| lia | lia];
  assert (CL : cell DPImg.psegs m (G + 32) 2 (Z.land (gzh_extra_len h) 65535))
    by (eapply (SymAux.cell_mod DPImg.psegs); [exact CL4|]; rewrite land65535; change (8 * Z.of_nat 2) with 16; apply Z.mod_mod; lia);
  clear CL4.

(** the record's hcrc cell in DI's current memory, with its unsigned value named *)
Local Ltac hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32 :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let Rhc := fresh "Rhc" in
  let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia];
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32;
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.

(** +0x70c with no extra field: status := NAME_STATE, NAME's body +0x9b8 *)
Lemma ex_nonep : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = None ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x6fc)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x968)) : word) M s6p_rom)
    /\ DI m1 M (set_status X NAME_STATE) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h HDI HRG EG GC GA EX.
  gz_ext_cells GC GA HDI m1 m X G h CE RE CL.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. cbn in Bx. subst E.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
    [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [exact HDI | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.

(** +0x70c with an extra field: beg := pending (s6), left := (extra_len & 0xffff) - gzindex (s5; s2 its 32-bit word);
    room for it -> the final copy at +0x958 (a1 = extra, a2 = gzindex); else the first trip's memcpy(pending_buf +
    pending, extra + gzindex, pending_buf_size - pending) (s3 = s7 := the copy, ra := +0x75c) *)
Definition ex_some_pc (X : deflate_state) (lft : Z) : word :=
  if ds_pending_buf_size X <? ds_pending X + lft then ((waddr! AddrP.f_memcpy) : word)
  else ((waddr! (AddrP.f_deflate + 0x908)) : word).

Lemma ex_somep : forall regs m1 m X G E N C h l lft,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l ->
  0 <= ds_pending X <= ds_pending_buf_size X -> ds_pending_buf_size X < 2 ^ 31 ->
  0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535 -> lft = Z.land (gzh_extra_len h) 65535 - ds_gzindex X ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x6fc)) : word) m s6p_rom) (mkst R (ex_some_pc X lft) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 19 = zw (ds_pending X) /\ getr R 18 = zw lft
    /\ (ds_pending_buf_size X < ds_pending X + lft ->
        getr R 1 = ((waddr! (AddrP.f_deflate + 0x73c)) : word) /\ getr R 10 = zw (PB + ds_pending X)
        /\ getr R 11 = zw (E + ds_gzindex X) /\ getr R 12 = zw (ds_pending_buf_size X - ds_pending X)
        /\ getr R 20 = zw (ds_pending_buf_size X - ds_pending X))
    /\ (ds_pending X + lft <= ds_pending_buf_size X -> getr R 11 = zw E /\ getr R 12 = zw (ds_gzindex X))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18; 19; 20]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h l lft HDI HRG EG GC GA EX Hp Hpb Hgz Hlft.
  gz_ext_cells GC GA HDI m1 m X G h CE RE CL.
  destruct (gz_extra_cells m1 m X G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth DPImg.psegs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6p_pending C40. pose proof (fields_nth DPImg.psegs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6p_pending_buf C16.
  unfold ex_some_pc. destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + lft)) as [Lt|Ge].
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 200%nat
      [false; false]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 16); (39%nat, 2 ^ 16); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31);
       (42%nat, 2 ^ 63)]
      [G; E; Z.land (gzh_extra_len h) 65535; ds_gzindex X; ds_pending X; ds_pending_buf_size X; PB].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
    split; [intros _; repeat split; (reg1 HR Hfr)|]. split; [intros Hc; lia|]. (fr_weak Hfr).
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 200%nat
      [false; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 16); (39%nat, 2 ^ 16); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31)]
      [G; E; Z.land (gzh_extra_len h) 65535; ds_gzindex X; ds_pending X; ds_pending_buf_size X].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
    split; [intros Hc; lia|]. split; [intros _; split; (reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(** +0x73c (back from the first trip's memcpy; zlib 1.4 registers,                     s4 = the copy, s3 = beg):
    pending := pending_buf_size; HCRC_UPDATE(beg)'s crc32_z call (ra := +0x76c); else gzindex += copy, s3 := state,
    _tr_flush_bits (ra := +0x78c). 1.3.1 kept the copy in s3 / s7, beg in s6 and the state in s2 *)
Definition t1a_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) then ((waddr! AddrP.f_crc32_z) : word)
  else ((waddr! AddrP.f__tr_flush_bits) : word).

Lemma t1_ap : forall regs m1 m Y beg c G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 20 = zw c -> getr regs 19 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending_buf_size Y -> ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x73c)) : word) m s6p_rom) (mkst R (t1a_pc h Y beg) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) = true ->
        DI m1 M (set_pending Y (ds_pending_buf_size Y))
        /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x76c)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending_buf_size Y - beg))
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) = false ->
        DI m1 M (set_gzindex (set_pending Y (ds_pending_buf_size Y)) (ds_gzindex Y + c))
        /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x78c)) : word) /\ getr R 10 = zw S /\ getr R 19 = zw S)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 19]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  ltac2:(KReplay.run1z (kr_t_Defl6x_3p ()) [] "#;ryp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1CQ!s%1g005lg007DS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg008MS1Eg009\S1Ff9f8f7O<g00:lS1G!s],5flush!s[$f;O5g00<7S1H!u/%<QS1If<g00=RS1JQ!v9$>5S1K!v&'!vO$LO1S1MO1S1Ng00>SS1Og00>oS1PQ15Q1NO2dO3O2g00?RS1Qf7O1O3Q!t4$Q1If=Q!t&$Q1KQ11!s%$!vz$RO1S1SO1S1TQ1OQ!ss&T!ss&Q1Qf9!sn+Cg00@VS1Uf;O1f8O3g00B0S1Vf>!ur%f6f5O6g00C@S1W!vU:f:!sS'O:g00DPS1Xg00DkS1Yg00EGS1Zf=O2Q1Yf=g00EeS1[f>O1O2!uT$GIS1\Q1[f?O1g00GeS1]Q!vK&!yL&^!u\-!s%%!s?&_O1S1`O1S1aO1S1bO2S1cO2Q1XQ1YQ1Zf>O2S1dQ1\f>Q1cO2!sB-g00HBS1efAO1O2Q1\Q!s2%Q1]Q!t@&!zb$fO2S1g!sa3I]S1hg00K6S1ifB!t]%j!sn&j!sj-!{D$kO2S1lO2O2f6Q1VfEf@f?f>f=f<O6!s}$\Q1ZfA!t2'g00LNS1mfAQ!yM,!yC$n!t8%oO2Q1l!sU&!x9&LkS1p!sX&!|q$qO2Q1ZO3Q!wW$MKS1rg00NMS1sfFfAg00OTS1tQ!s%'g00P3S1u!t1%vO1S1wO1S1xQ1pg00PRS1yf=!v@0!}w$zO2S1{O2O5!t]$!u7&QgQ1cO1S1|Q!s]%!v;&!si&!wS,rQ1sfFQ!ud%!u&$!ta,Q1xO1S1}O1S1~O1S20O1S21g00RDS22!s}$!tD,Q1ZQ!s;&!t:$!s2%!vG$!t:7NO2Q!uS'SYS23!sT%!u@,!sT0K!#4|,!z@+24O1S25O1S26O1S27O2Q21f@!tc1f@!t^$f@!tY<z!tY$g00TlS28!uM78!uM-8!tw,2!tw8nO1S29!tZ%?!tZ2?!tZ%?!tZ<!u_/_O1S2:O1S2;O1S2<O1S2=!s~%>!s~,!|o'!swC1!#7p%!vY%>!wE-VFS2?!wE3!u$%|Q!s@%!ur&?!yU1g00W[S2@g00XiS2Af=O1f@g00Z?S2B!vI+!#3E1!s%8aO1S2C!tn'!s$/S2DO1S2EO2fFO4!tD%Z]S2Fg00[kS2G!tD$?fFO3Q!s;$]@S2H!s;$>fFO3O2!s$Gg00^XS2IQ1>Q1>Q2IQ1B!s%$Xg00_2S2JQ1sg00`5S2Kp,2fxfJQ1JQ1<!z[4!s2/1!s/1`!uO1LO1S2M!ue3NQ1OO3S2OfHg00a6S2PO5Q!tD'1g00bAS2Qf@fGfFO3f0Q2PO5O3!wz$!#;o91O5S2R!sH$Hg00cWS2Sg00d7S2Tg00dUS2Ug00e3S2VQ2?f@O1Q1ZO2O1g00ePS2WfFQ1[fG!#90$S2Xg00emS2Y!tF&!#=zFQ1EQ1FfJ!u:$fMS2ZfHQ1[fHO1O2S2[O<!to%!#<S%2!#<S,3O1!v4&\O2S2]!wA:!s%$!vp5^!sb&_O3S2`!t3<L!t3+aO2S2bQ1QQ1hQ1i!tp$1!#=Q$!sb:1!#?@$2c!sj+dO2S2e!sj$mg00giS2fp,1pO1fGO2!#?60!sp-25!sh+gO2S2hQ1Qg00i6S2i!vK&!sf'!zz'!#Br$!ti&2SQ!wc$iSS2j!wc[j3S2kQ2[Q1mQ1e!tB$F!t:$!wh-!wK?!s/$2L!wN1O1S2l!uQ&m!vi/!w0$p,1S!v3:T!s[&nO2!sO-!zF%o!uu,6Q15O1S2p!u}%g00kOS2qf0g00lVS2rQ2pQ2\Q!s/&a!s/'d!s/'g!s/&!xD/!#9Z$s!wZ+t!sS'ng00m6S2uQ2pO1S2vO3S2wO3!s$'S2xO2Q2jO3S2y!uK,3f!{R$zQ1IfLf1O2O3!u6%i201rpB1120!xF'i211MpB0121O2i221R!s3$2O2f0!#@C%CO!#AO'mfDQ!#@%4Q1pfDQ!#?t-!#8n%IfD!#8O$Q1y!~M%!#8J4!s@%O!#>y&@!#>y5I!tG&qO2Q21Q22!sX$!#>T3@!#>T,@!#>T5!sm'!#>T'Q23!td3!sO/!#>&&C!#<N1!v-$\fC!t/&S2{!t25!#>,$Q28!ty78!ty-8!tP,!ty5!#=x&B!tP2B!tP%B!tP+|!sa5!#=[%A!sa2A!sa%A!v<;!#=K+!#7I'!#=F7!u8,?!wz22@Q2Af@O1fCQ!#=7$@O1Q2EO2fIO4!sH$FQ2G!sH$BfIO3!s6$H!s6$AfI!#<;J!t\'mfE!zQ:E!zQ7JfE!zQ,A!zQ<!#JQ+!sL&!zQ2J!tG&!zQ,A!zQ7A!zQ-A!zQ6!sm'!zQ0A!zQ6!sO&!zQ'D!xD2D!xD%D!t/<!zN,!tv68!tv-8!tM,!sm5!zN'!{x&!{_/!sH'=!zp0!zW/!sH'!yw0A!yw<!ta,?!wH2!yw%AO1fD!yw&A!yw'J!yw/AO1fCfJ!yw+A!z/$J!ywIQ!#C,6Q2JQ1s!#A]'NQ2OfLQ!#Aq0Q2QfDfKfJ!#Al1!#AP&Q2SQ2TQ2UQ!#A<$DO!#A<&Q2WfJQ1[fK!#A7&}Q!#A2VNf1Q2ZfLQ1[fL!#A,$~!#<C$!#?~-!#?a-L!#?a4!#?<&Q!#?7'K!#?7/2hQ1QQ!#>m$L!sD,!v]'!#>m3}Q!#>hV!uA$kQ2~!#>c%LO1fJ!t0$<Q!#=,,2pQ!#;F'!#;=$P!#;=-!#;80!#;3&!#;--YQ1mfG!#3N9H!#3N6MfH!#3N+D!#3N;D!#3N,D!#3N5MQ1m!t/'!#3N$D!#3N6D!#3N,D!#3N5!sm'!#3N/D!#3N5!sO&!#3N&G!#3N1G!#3N$G!#9O&30!t25!#3Q+!ty68!ty-8!tP,!ty5!#3Q&F!tP2F!tP%F!tP+1!sa5!#3j%E!sa2E!sa%E!v<;!#4$0D!#4$;!u8,?!wz2!#4$$DO1fG!#4$%D!#4$&M!#4$-DO1fFfM!#4$'DO1fEfM!#4$I1!z:-I!z:7NfI!z:,E!z:<E!z:-E!z:6NQ1m!t/'!z:%E!z:7E!z:-E!z:6!sm'!z:0E!z:6!sO&!z:'H!x,2H!x,%H!t/<!z7,!tv68!tv-8!tM,!sm5!z7'!{a&!{H/!sH'=!zY0!z@/!sH'!y`0E!y`<!ta,?!wH2!y`%EO1fH!y`&E!y`'N!y`/EO1fGfN!y`+E!yp$N!y`G!#:`FRQ2OfP!#:`5HfOfN!#:`IH!#:`/NQ1[fO!#:`%32!#:`WR!#:`$PQ1[fPO1O2S33!#:`@P!#:`FO!#:`;P!sD,!v]'!#:`232!#:`W!uA$kQ33!#:`%PO1fN!t0$!#:`AT!#:`P!#37&K!#376QfL!#37+H!#37;H!#37,H!#375QQ1mfL!#37-H!#376H!#37,H!#375!sm'!#37/H!#375!sO&!#37&K!#371K!#37$K!#8y'4!t25!#3:+!ty68!ty-8!tP,!ty5!#3:&J!tP2J!tP%J!tP+!u36!#3S%I!sa2I!sa%I!v<;!#3i0H!#3i;!u8,?!wz2!#3i$HO1fK!#3i%H!#3i&Q!#3i-HO1fJfQ!#3i'HO1fIfQ!#3iG!u++RfM!yx,I!yx<I!yx-I!yx6RQ1mfM!yx/I!yx7I!yx-I!yx6!sm'!yx0I!yx6!sO&!yx'L!wk2L!wk%L!t/<!yu,!tv68!tv-8!tM,!sm5!yu'!{G&!{-/!sH'=!z?03!u96!yF0I!yF<!ta,?!wH2!yF%IO1fL!yF&I!yF'R!yF/IO1fKfR!yF+I!yV$R!yFE!#:/FVQ2OfT!#:/5LfSfR!#:/IL!#://RQ1[fS!#:/&6!#:/WV!#:/$TQ1[fT!#:/$7!#:/@T!#:/FS!#:/;T!sD,!v]'!#:/36!#:/WV!#:/%7!#:/%TO1fR!t0$!#:/AX!#:/P!z[$TfO!~u,K!~u<L!~u-L!~u6UQ1mfP!~u/L!~u7L!~u-L!~u6!sm'!~u0L!~u6!sO&!~u'O!~u2O!~u%O!#8E'8!t25!~x,!ty68!ty-8!tP,!ty5!~x'N!tP2!u8$\fN!tP+9!sa5!#39%M!sa2M!sa%M!v<;!#3O0L!#3O;!u8,?!wz2!#3O$LO1fO!#3O%L!#3O&U!#3O-LO1fNfU!#3O'LO1fMfU!#3OE1!yU1M!yU-M!yU6VQ1mfQ!yU/M!yU7M!yU-M!yU6!sm'!yU0M!yU6!sO&!yU'P!wH2P!wH%P!t/<!yR,!tv68!tv-8!tM,!sm5!yR'!z|&!zc/!sH'=!yt0!y[/!sH'!x{0M!x{<!ta,?!wH2!x{%MO1fP!x{&M!x{'V!x{/MO1fOfV!x{+M!y3$V!x{C!#9JFZQ2OfX!#9J5PfWfV!#9JIP!#9J/VQ1[fW!#9J&:!#9JWZ!#9J$XQ1[fX!#9J$;!#9J@X!#9JFW!#9J;X!sD,!v]'!#9J3:!#9JWZ!#9J%;!#9J%XO1fV!t0$!#9JA\!#9JP!~R-O!~R-O!~R6YQ1mfT!~R/P!~R7P!~R-P!~R6!sm'!~R0P!~R6!sO&!~R'S!~R2S!~R%S!#7W'<!t25!~U,!ty68!ty-8!tP,!ty5!~U'R!tP2R!tP%R!tP+=!sa5!~n&Q!sa2Q!sa%Q!v<;!#3+0P!#3+;!u8,!sL&!#3+1PO1fS!#3+%P!#3+&Y!#3+-PO1fRfY!#3+'PO1fQfY!#3+C!u$+ZQ1mfU!y,/Q!y,7Q!y,-Q!y,6!sm'!y,0Q!y,6!sO&!y,'T!vx2T!vx%T!t/<!y&,!tv68!tv-8!tM,!sm5!y&'!zT&!z;/!sH'=!yL0!y3/!sH'!xS0Q!xS<!ta,!sL&!xS2QO1fT!xS&Q!xS'Z!xS/QO1fSfZ!xS+Q!xc$Z!xSA!#8WF^Q2Of\!#8W5Tf[fZ!#8WIT!#8W/ZQ1[f[!#8W&>!#8WW^!#8W$\Q1[f\!#8W$?!#8W@\!#8WF[!#8W;\!sD,!v]'!#8W3>!#8WW^!#8W%?!#8W%\O1fZ!t0$!#8WA`!#J{U\Q1mfW!~&/S!~&7T!~&-T!~&6]Q1mfX!~&2T!~&6!sO&!~&'W!~&2W!~&%W!#6_'@!t25!~,,T!~,7!ty,8!tP,!ty5!~,'V!tP2V!tP%V!tP+A!sa5!~F&U!sa2U!sa%U!v<;!~\1T!~\<!u8,!sL&!~\2TO1fW!~\&T!~\']!~\/TO1fVf]!~\+TO1fUf]!~\B!vg02fU!xb-U!xb6^Q1mfY!xb2U!xb6!sO&!xb'X!vU2X!vU%X!t/<!x_,U!x_7!tv,8!tM,!sm5!x_'!z1&!yp/!sH'=!y%0!xh/!sH'!x00U!x0<!ta,!sL&!x02UO1fX!x0&U!x0'^!x0/UO1fWf^!x0+U!x@$^!x0?!#7dFbQ2Of`!#7d5Xf_f^!#7dIX!#7d/^Q1[f_!#7d&B!#7dWb!#7d$`Q1[f`!#7d$C!#7d@`!#7dF_!#7d;`!sD,!v]'!#7d3B!#7dWb!#7d%C!#7d%`O1f^!t0$!#7dAd!#I=V!}_$W!}_-W!}_6aQ1mf\!}_2X!}_6!sO&!}_'[!}_2[!}_%[!#5q'D!t25!}b,X!}b7X!}b-X!}b6!tP'!}b&Z!tP2Z!tP%Z!tP+E!sa5!}{&Y!sa2Y!sa%Y!v<;!~91X!~9<!u8,!sL&!~92XO1f[!~9&X!~9'a!~9/XO1fZfa!~9+XO1fYfa!~9@!t|+bQ1mf]!x:2Y!x:6!sO&!x:'\!v,2\!v,%\!v,4!t/'!x7,Y!x77Y!x7-Y!x76!tM'9!ya0!yH/!sH'=!xY0!x@/!sH'!w`0Y!w`<!ta,!sL&!w`2YO1f\!w`&Y!w`'b!w`/YO1f[fb!w`+Y!wp$b!w`=!#6qFfQ2Ofd!#6q5\fcfb!#6qI\!#6q/bQ1[fc!#6q&F!#6qWf!#6q$dQ1[fd!#6q$G!#6q@d!#6qFc!#6q;d!sD,!v]'!#6q3F!#6qWf!#6q%G!#6q%dO1fb!t0$!#6qAh!#GWUdQ1mf_!}72[!}76eQ1mf`!}7+_!}72_!}7%_!#4y'H!sa4!}:-\!}:7\!}:-\!}:6!tP'!}:&^!tP2^!tP%^!tP+I!sa5!}S&]!sa2]!sa%]!#3D3!s^'!}i0\!}i<!u8,!sL&!}i2\O1f_!}i&\!}i'e!}i/\O1f^fe!}i+\O1f]fe!}i>!tz+fQ1mfa!wg+`!uZ2`!uZ%`!uZ4!s^&!wd-]!wd7]!wd-]!wd6!tM'9!y60!xu/!sH'=!x-0!wm/!sH'!w50]!w5<!ta,!sL&!w52]O1f`!w5&]!w5'f!w5/]O1f_ff!w5+]!wE$f!w5;!#5vFjQ2Ofh!#5v5`fgff!#5vI`!#5v/fQ1[fg!#5v&J!#5vWj!#5v$hQ1[fh!#5v$K!#5v@h!#5vFg!#5v;h!sD,!v]'!#5v3J!#5vWj!#5v%K!#5v%hO1ff!t0$!#5vAl!#5vUhQ1mfc!|d+b!|d2c!|d%c!#3{'L!{4,iQ1mfd!|g/`!|g7`!|g-`!|g6!sm&!|g'!tP3b!tP%b!tP+M!sa5!}$&a!sa2a!sa%a!~q4!s^'!}>0`!}><!u8,!sL&!}>2`O1fc!}>&`!}>'i!}>/`O1fbfi!}>+`O1fafi!}><!u</d!u<%d!u<4jQ1mfe!wF/a!wF7a!wF-a!wF6!sm&!wF'c!#4e%L!sH5=!wh0!wO/!sH'!vo0a!vo<!ta,!sL&!vo2aO1fd!vo&a!vo'j!vo/aO1fcfj!vo+a!w#$j!vo9!#5,FnQ2Ofl!#5,5dfkfj!#5,Id!#5,/jQ1[fk!#5,&N!#5,Wn!#5,$lQ1[fl!#5,$O!#5,@l!#5,Fk!#5,;l!sD,!v]'!#5,3N!#5,Wn!#5,%O!#5,%lO1fj!t0$!#5,Ap!#SpWff!|F%f!#3?'P!zn,mQ1mfh!|I/d!|I7d!|I-d!|I6!sm&!|I'f!|#&!t75!|I'e!#4P1e!tr%e!~:4!s^'!|_0d!|_<!tw,!sL&!|_2dO1fg!|_&d!|_'m!|_/dO1fffm!|_+dO1fefm!|_:!tv+nQ1mfi!vg/e!vg7e!vg-e!vg6!sm&!vg'g!vE2g!vE%g!vE4!s^'=!wG<!sH'!vg0e!vg<!tw,!sL&!vg2eO1fh!vg&e!vg'n!vg/eO1fgfn!vg+e!vw$n!vg7!#4FFrQ2Ofp!#4F5hfofn!#4FIh!#4F/nQ1[fo!#4F&Q!#4FWr!#4F$pQ1[fp!#4F$R!#4F@p!#4FFo!#4F;!sD-!v]'!#4F3Q!#4FWr!#4F%R!#4F%pO1fn!t0$!#4FAt!#BMUpQ1mfk!|>/g!|>7h!|>-h!|>6qQ1mfl!|>+j!|>2!%;y$fj!#5Q'S!sa5!|A&i!sa2i!sa%i!|y4!s^'!|W0h!|W<!u8,!sL&!|W2hO1fk!|W&h!|W'q!|W/hO1fjfq!|W+hO1fifq!|W8!v]2i!v]-i!v]6rQ1mfm!v]+k!uz2k!uz%k!uz4!s^'=!w=0!v|/!sH'!vD0i!vD<!tw,!sL&!vD2iO1fl!vD&i!vD'r!vD/iO1fkfr!vD+i!vT$r!vD5!#3sFvQ2Oft!#3s5lfsfr!#3sIl!#3s/rQ1[fs!#3s&T!#3sWv!#3s$tQ1[ft!#3s$U!#3s@t!#3sFs!#3s;t!sD,!v]'!#3s3T!#3sWv!#3s%U!#3s%tO1fr!t0$!#3sAx!#n,Y8!#EX$!{s&k!{s6uQ1mfp!{s+n!{s2n!{s%n!#3R'V!sa5!{v&m!sa2m!sa%m!|V4!s^'!|40l!|4<l!|4-l!|46lO1fo!|4&l!|4'u!|4/lO1fnfu!|4+lO1fmfu!|46!tr+vQ1mfq!v5+o!uR2o!uR%o!uR4!s^'=!vm0!vT/!sH'!ut0m!ut<m!ut-m!ut6mO1fp!ut&m!ut'v!ut/mO1fofv!ut+m!v+$v!ut3!#3$FzQ2Ofx!#3$5pfwfv!#3$Ip!#3$/vQ1[fw!#3$&W!#3$Wz!#3$$xQ1[fx!#3$$X!#3$@x!#3$Fw!#3$;x!sD,O!#3$:W!#3$Wz!#3$%X!#3$%xO1fvO!#3$E|!#?uUxQ1mfs!{K+q!{K2r!{K%r!~Z+Y!{+,yQ1mft!{N+!sa3q!sa%q!|-4!s^'!{d0p!{d<p!{d-p!{d6pO1fs!{d&p!{d'y!{d/pO1frfy!{d+pO1fqfy!{d4!u4/s!u4%s!u44zQ1mfu!ul+r!~<&Y!sH5!uV0q!uV<q!uV-q!uV6qO1ft!uV&q!uV'z!uV/qO1fsfz!uV+q!uf$z!uV1!~:G~Q2Of|!~:6tf{fz!~:Jt!~:0zQ1[f{!~:'Z!~:X~!~:%|Q1[f|!~:%[!~:A|!~:G{!~:<|!sD,O!~:;Z!~:X~!~:&!%HN&|O1fzO!~:Ep+01A!#XTXu!{0%u!}y+\!zi,}Q1mfx!{3+u!{3&!sH6!{30t!{3<t!{3-t!{36tO1fw!{3&t!{3'}!{3/tO1fvf}!{3+tO1fuf}!{32!tn+~Q1mfy!u8+v!#431v!us%v!}}4!s^'!uN0u!uN<u!uN-u!uN6uO1fx!uN&u!uN'~!uN/uO1fwf~!uN+u!u^$~!uN/!}YFp+01CQ2O!x~$!}_6!sG$@f~!}bJx!}b0~Q1[!sf$!}e']!}eW!tq$!}h$!ts%!sz%A!}n%^!}n@!sO'!}qC!ts%!}t:!sk&!sJ-O!}z;]!}zW!uV+kQ3^!}}%!tA&f~O!~$IE!#=?T!vj&mf{!{R+x!{R2y!{R%y!{R3p+01BQ1mf|!{U2x!{U<x!{U-x!{U6xO1f{!{U&x!{U&!t5$!{X/xO1fz!s<%!{['xO1fy!s9&O!~+1!u<'z!u<%z!u<7CQ1mf}!u<2y!u<<y!u<-y!u<6yO1f|!u<&y!u<-C!u</yO1f{!s<%!u<'y!uO'C!u<,!}rJG!}r&E!}r6|p+01D!s~&!}uH|!}u/!v?&!{f$D!}x'_!}x[G!}x+E!sz&E!}x%`!}xDE!}xJD!}x?E!sJ0O!}x;_!}x[G!}x&`!}x,!tA&CO!}{II!#<}X|!{F%|!{F7FQ1mp!#8$$!{I0|!{I<|!{I-|!{I6|!#5_%!{L&|!{L-F!{L/|O1f~!s<%!{L'|O1f}!s9&O!}`/!t|'G!t|&B!t|2}!t|<}!t|-}!t|6}!t|%A!t|&}!t|-G!t|/!sN&@!s?%!u#'}!u:'G!u#'!}KJK!}K&I!}K5!t]$p+01H!t#&!}NG!s[$!}Q3G!{?&H!}Q'a!}Q[K!}Q+I!sz&I!}Q%b!}QDI!}QJH!}Q?I!sJ0!}Q<a!}Q[K!}Q&b!}Q,!tA&G!}QJM!#<NXI!{7&!%_v1p!#AI$!{:9p!#@j&!{=%!s5&!{@3p!#?z+!%Y4%!sO'!{F'!%Y:-!sT-C!sB%!{I&!s?-B!s?&O!#<02!tc'B!tc1B!tc9B!st%E!tc,B!tc-K!tc2!sT&D!sB%!tc-B!t|-K!tc%!}2JO!}2&M!}29Ep+01L!s}&!}2KE!}23K!zx&L!}2'c!}2[O!}2+M!sz&M!}2%d!}2DM!}2JL!}2?M!sJ0!}2<c!}2[O!}2&d!}2,!tA&K!}2JQ!$z;X!x$%D!zs1D!zs9!#=?%H!zs,E!zs-N!zs2!sT&!s2$N!zs/!s?&F!s?&O2O2f~Q!&6O;p+01Jp+0!u]%H!sz+FO:!u=$!&:z%mVS3eg00mmS3f!s<%O2S3gg00nMS3h!s9%f1f0O4g00nmS3iO3S3jg010>S3kg011H!tR:O5S3l!#4T%Nf2O2f1!w1'i231w!w6$3i241o!s1$4Q1Xg012ZS3m!wo$!#3V$Q1ZO3O1Q3kQ3lp!#;H$!vi'!%F,&!s~'!sh%33S3nQ1CO1!sm$?Q!s4&O1S3o!w/&HO1g013SS3p!sE'f0O2S3qO3!t9/1mg0145S3rg014Uf!{}$!%~J&O2S3s!uJ,51l!u?$5Q!tM-3o!x0&HO1Q!t+1JQ!sd,!s_%!#4:MT!#4:%R!#4:8!xk$!s0$P!#4:LJ!#4:2P!~$&Q!#4:&t!#4:ZT!#4:'R!sz&R!v^%u!#4:CR!#4:IQ!#4:>R!sJ0!#4:;t!#4:ZT!#4:%u!#4:+!tA&P!#4:IV!#4:PCQ1CQ3j!yd%!|t&P!|t1!|o%!|j+Q!|e/M!|e4N!|e,K!|e5!{93G!sN'!{91N!{94!{r8!s_5M!{r8g015c!wNF!wH$p+01S!w?$!v,&OQ2>O2S3v!#AT/!%E:&S3wp+01Jg0174!s~>!|t$N!tr$p!#=v'Q2>!~c$7O1S3xQ3vp+01Dg018FS3!xI$3gQ!#6>&Q1ZQ3xO4!s7,2>!s7$S3zO3g018`S3{!s[4qQ1qO4Q3zO3S3|Q!sH6N!s}&!sH$}!sH627!sj/~!sj7z!sj-40!sj79!sj-41!sH7=!sH/2!sH-z!s:&3g019:S44O2S45O2S46O2S47O2S48O2S49O2S4:O2Q3yQ3|Q4:!s/$}Q49!s/$~Q48Q3yQ40Q47!s/$1Q46!s/$2Q45g019WQ43Q44g01:1S4;!tM%O2!&/0+!s$%Q3e!th'iO3eQ1Og01:KS4<!u@$ug01:gS4=O1Q3nQ4=O1g01;SS4>Q1Cf1O2S4?g01<1S4@!{>$g01<OS4Ag01=3S4B!s;'=^S4Cg01>=S4DQ4Dg01>]S4Eg01?=S4FQ1Cg01?hS4G!s1%@KS4!%`1$3O2S4Ig01@nS4J!yF%O2O3S4Kg01AQS4LQ4KO4g01B8S4MO7g01BXQ!tK&Q4EO2S4Ng01C:f0f2Q4;Q2SQ2YO2S4O!#5A$g01Clf0f2O!%eV$dg01D!#>W$Zf1O3O4S4Pi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129!sr$!uG%mf0!}A%4QQ4Q!~E$129f0p!#9Q$i2:7__arith!so$:i2;;liafast_de!t;%;O@Q1OQ!wn'Q!wi/Q4?Q!wU,E7S4R!v',CQ!wF$Q4EQ4A!s=9FQ1CQ!w0%1ZO2S4Sg01E[S4TQ4IO4Q4MO7S4Ug01FBS4VQ4DO1!ssBSg01FdS4W!wp$!sh$O8Q4NQ4P!vl%!v`%!vW%!vO%S4!wF%\Q1Zf0O2S4Y!#Y}$Q1mf1!v_&Z!#9;&!vb%S4[!ve&f|O2!v\%!vM%!vKGQ!vFXG!s+$I!vO'oO2O3Q4Wg01GKS4\!vj-^O2S4]Q1<O3S4^!vg+_Q!vbI!t7%K!st&3xO2S4`!t:$Q!st+!vsC!tV$Y!zA%!%}R'S4a!s;%Q4Z!s~$!s<$!vv/!vs'x!vs3!s\$3vQ3r!&Pe$4b!sd&ef:OB!#TM+SQ!#9m$3wO5g01GnS4c!#9w%!%S7$!wf&!wc2g01HUS4d!v2&!wm'!z%AQ4TQ!w>&]Q10Q1:O1O3S4e!w8+f!vC;!z+%!#;V$4gf0!}6'<7!}6&!s7$<!#AI%!zK%p!u>0O2S4h!#Lv$4h!$6l'!sJ'!%Ov&!tk$;Q1Cf0O2!~u%f0!sM,N!#WX&3g01I3!#<o%3HWF!#V,%Y!#HA&g01JCS4i!sI$!#N?&!s5+Q1gO2S4jO2g01Kb!#>xB!&Jy'ra!#>,$,2H!#CT$p!#?2'p!#Gn'p+01IO@Q1XQ3{!xx%!sR$!&Dh0!#F+&1S4kO2S4lp,1SO2!sV&,1Sg01M7O2S4!sd%!#P?&!sy%4lg01NDS4n!#FV$!s_'Q!s7'g01OJO2S4o!sd-!v<%RO1S4pg01PRS4q!v3-!|H%rO2S4s!u10UQ!tr%t!#Gn'!t>+!s7'Q!s^%u!sU$!#GY+!u+2t!u[,!uM%U!sG3Q!uH1!u5%!sL%!tc2V!tc$!t`2!tO%V!tO/!#M>I^!#M>%\!#M>8!xX$[p+01Z!#M>LT!#M>2Z!#K+%!%Cm&4v!#M>Z^!#M>'\!sz&!%Cv$4w!#M>C\!#M>I[!#M>>\!sJ0O!#M>94v!#M>Z!%D,%4w!#M>+!tA&!%D3Fp+01!%D6P!yp/W!yp$!zi3W!zi1!sQ%X!zC%!zs7X!zs7Y!|X&x!zv8Y!zv0!{|,x!t/8Y!t/7Z!{|=Z!wh-!{zIb!{z&`!{z9Xp+01_p+01^!{zMX!{z3^!yh&!%<'&4y!{z[b!{z+`!sz&!%<4$4z!{zD`!{zJ_!{z?`!sJ0!{z<y!{z[!%<C%4z!{z,!tA&^!{zJd!{z\[!{O=[!zF7]!zF=]!v4,p!|Q$!u}Sp+01a!ut%<!#`X$PoS4{Q1s!&b{6!&br-!s%-26!#<o&!#<s$|!s5/!s9%}!&cr91Q4|O1S4~!sW250!tN9!sO51g01R0!u`=O6S52!v,1Q4r!us,O;!un%S9S53!v[Pc!sk$g01TBS54!ss%1g01U\S55!s5,W4S56!s5&!|1&aO1O?!|,'Cg01XLS57!sJ'57!#BH&3!sJ/YfS58!sJ+8!sJ-HQ1CQ4!t$'!#?l+!#{,Qg!#4Q%e!#4Q8]p+01d!uo$!#4QL]!#4Q2c!~?&d!#4Q%59!#4QZg!#4Q'e!sz&eO1O2S5:!#4QCe!yU&!#4QBd!#4Q>e!sJ0!#4Q:59!#4QZ!uV$kQ5:!#4Q+!tA&c!#4QIi!#4QO!~T%4}Q50Q51Q!|C:!xo&;Q1XQ!|>Rf!wr%!|9%dO1Q!|4%!s0$6!s0'!wg%d!|/0Q!|&%d!|&:Q!{}%d!{}>d!{}8!u9Ug!u>$!u9&e!u9+e!u9+e!u9+e!u97e!u9Ae!u9>e!u95!~6Jk!~6&i!~69ap+01h!uT$!~6Ma!~63g!{|&h!~6';!~6[k!~6+!|x'i!~6%<!~6Di!~6Jh!~6?i!sJ0!~6<;!~6[k!~6&<!~6,!tA&g!~6Jm!~6P!{IR!vg$h!{I&g!{I+g!{I+g!{I+g!{I7h!{IAh!{I>h!{I6!t+2i!t+Ai!t+>i!t+3!|MJo!|M&m!|M9!x/$lp+01k!|MMe!|M3k!z;&l!|M'=!|M[o!|M+m!sz&m!|M%>!|MDm!|MJl!|M?m!sJ0!|M<=!|M[o!|M&>!|M,!tA&k!|MI21!#xDP!z<-k!z<Al!z<>l!z<4!sc2m!sc>m!sc1!zwI23!zw%21!zw9ip+020!vq$!zwMi!zw3o!xe%20!zw'?!zwZ23!zw'21!sz&1!zw%@!zwC21!zwI!xV$!zw;21!sJ0!zw<?!zwZ!uV%kQ5@!zw+!tA&1o!zwJ5!zwW!ys$o!ys=20!ys1g01[C!#D8E22!u8$f=!#PG&\HS5A!s_/!sK%!v5'!ue$8!sQ%]SS5B!#k|$!sH&!sD$!$3T%^]S5C!v=&!s8%`4S5D!sV-p!sV0a=S5E!tt,+022!wg$g01bDS5F!t4+g01cHS5G!x,%!s?&!#eM/3Q1=!$':&A!sv%f!v>$VQ1@O1S5HO3O1S5I!sK,+024f1O1Q!sB%!wc%i2=1x!wh$=!wh'!s$%!tG$!vD43!vD/2!vD$Q!v?+3!v?'2!$9o$!v:%2!v:$Q!v5+3!se,!sL%!v013!uj/!sx$Q!u~13!u~5!u\25!u\4!uW5!#4HI8!#4H%6!#4H8n!t=$!vx$!#4HLn!#4H124!~6&5!#4H&J!#4HZ8!#4H'6!sz&6!#4H$K!#4HC6!#4HI5!#4H>6!sJ0O!#4H:J!#4HZ8!#4H%K!#4H+!tA&4O!#4HH:!#EhP!{g45!{g/4!{g26!{g'5!{g/5!{g26!se'5!{g86!{S/6!{g66!{gD8!{gG!u//7!u/'6!u//6!u/27!u/'6!u/87!ts/7!u/67!u/D9!u/D!}nJ<!}n&:!}n8!#8`$9!vI$!}nL!#4w$!}n/8!{\&9!}n'L!}n[<!}n+:!sz&:!}n%M!}nD:!}nJ9!}n?:!sJ0O!}n;L!}n[<!}n&M!}n,!tA&8O!}nI>!}nQ!{?'9!{?'8!{?/9!{?2:!{?'9!{?8:!{'/:!{?6:!{?D<!{?E!tl+:!tl2;!tl':!tl8;!tX/;!tl6;!tlD=!tlB!}'J@!}'&>!}'96!t9$!v+$!}'M6!}'3<!zq&=!}''N!}'[@!}'+>!sz&>!}'%O!}'D>!}'J=!}'?>!sJ0!}'<N!}'[@!}'&O!}',!tA&<!}'JB!}'Q!z|$<!z|2>!z|'=!z|8>!zh/>!z|6>!z|D@!z|C!t]/?!t]'>!t]8?!tI/?!t]6?!t]DA!t]@!|YJD!|Y&B!|Y9:!t7$!us$!|YM:!|Y3@!zG&A!|Y'P!|Y[D!|Y+B!sz&B!|Y%Q!|YDB!|YJA!|Y?B!sJ0!|Y<P!|Y[D!|Y&Q!|Y,!tA&@!|YJF!|YQ!zm'A!zm'@!zm8B!zY/B!zm6B!zmDD!zmA!tB5C!t-/C!tB6C!tBDE!tB>!|/JH!|/&F!|/9>!t5$!uV$!|/M>!|/3D!yu&E!|/'R!|/[H!|/+F!sz&F!|/%S!|/DF!|/JE!|/?F!sJ0!|/<R!|/[H!|/&S!|/,!tA&D!|/JJ!|/Q!zR1E!z>/F!zR6F!zRDH!zR?!sn+G!t&6G!t&DI!t&<!{TJL!{T&J!{T9B!t3$!u<$!{TMB!{T3H!yB&I!{T'T!{T[L!{T+J!sz&J!{T%U!{TDJ!{TJI!{T?J!sJ0!{T<T!{T[L!{T&U!{T,!tA&H!{TJN!{TQ!tD$I!z:6J!z:DL!z:=!sl+K!slDM!sl:!z~JP!z~&N!z~9!tS$M!t|$!z~MF!z~3L!xl&M!z~'V!z~[P!z~+N!sz&N!z~%W!z~DN!z~JM!z~?N!sJ0!z~<V!z~[P!z~&W!z~,!tA&L!z~JR!z~VM!y|DP!y|:fV!#~ZQ2Pp+02O!#~Z$2NO!#~Z%!s0%6!s0'!wx,?!#kK$dPS5X!#BX%Pg01eSS5Y!u%&!'v`'tQ1uO1g01f[S5ZQ1C!t4&OO1O2g01gmS5[!s=2O7!|{$!t&/i?S5\!t&'^Q1vQ!ss&5!s\+Q!sn&5!sn?jES5]!sn76!sn46!sn1g01kKS5^!ss'!$C-'!vt&1S!v@&OO1O6!sW%lVS5_!sW'!sN$!sJ-!#oL%m_S5`!sG83!sG%o1S5a!x=PQ!to%!sp,<g020>S5b!sT$!w1,!vK,!ue,!s]-5!zc'O!#E@LU!#4j%S!#4j8Kp+02R!ts$!#4jLK!#4j2Q!~X&R!#4j&!%0fZ2U!#4j'S!sz&S!#4j$!%0fC!sO$!#4jFR!#4j>S!sJ0!#4j;!%0fZ!uV%kQ5!%0f+!tA'Q!#4jIW!#4jP!|{'RQ!~j;Q!~e/Q!}$/!s8,!}p2SQ!~[>R!~[4R!si9!~V=R!~V4!si/!~Q'S!~Q<R!~Q&Q!~L+S!~'/R!~L&Q!~G%!sB4!#@0$!~BQT!t`%!sk,<Q!~=1R!~=+R!~=+R!~=+R!~=4!vK/T!w6?S!w64S!w66T!w6?S!w64S!w66T!w6<S!w64T!vr/S!w61!sB4!w6WU!t`%!sk,!w63S!w6+S!w6+S!w6+S!w61!#6KIY!#6K%W!#6K8!sB$V!tl$!#6KLO!#6K2U!#49%V!#6K&e!#6KZY!#6K'W!sz&W!#6K$f!#6KCW!#6KIV!#6K>W!sJ0O!#6K:e!#6KZY!#6K%f!#6K+!tA&UO!#6KH[!#6KXV!}F?U!}F4U!}F6W!}F?V!}F4V!}F6W!}F<V!}F4W!}&/V!}F1!sB4!}FWX!t`%!sk,!}F3V!}F+V!}F+V!}F+V!}F2!vI/X!vI?W!vI4W!vI6X!vI<W!vI4X!v,/W!vI1!sB4!vIWY!t`%!sk,!vI3W!vI+W!vI+W!vI+W!vI/!#4gI]!#4g%[!#4g8Sp+0!#3/$Y!#4gLS!#4g2Y!~U&Z!#4g&g!#4gZ]!#4g'[!sz&[!#4g$h!#4gC[!#4gIZ!#4g>[!sJ0!#4g;g!#4gZ]!#4g%h!#4g+!tA&Y!#4gI_!#4gXZ!|Y?Y!|Y4Y!|Y6[!|Y<Z!|Y4[!|=/Z!|Y1!sB4!|YW\!t`%!sk,!|Y3Z!|Y+Z!|Y+Z!|Y+Z!|Y0!u\/\!u\<[!u\4\!u@/[!u\1!sB4!u\W]!t`%!sk,!u\3[!u\+[!u\+[!u\+[!u\,!#35Ia!#35%_!#358!~L$^!th$!#35LW!#352]!|{&^!#35&i!#35Za!#35'_!sz&_!#35$j!#35C_!#35I^!#35>_!sJ0!#35;i!#35Za!#35%j!#35+!tA&]!#35Ic!#35P!{l'^!{l<]!{l4_!{P/^!{l1!sB4!{lW!sp%!sk-!{l3^!{l+^!{l+^!{l+^!{l-!u-/`!tj/_!u-1!sB4!u-Wa!sp$!sk-!u-3_!u-+_!u-+_!u-+_!u-'!}rJe!}r&c!}r9!zo$b!tf$!}rM[!}r3a!{`&b!}r'k!}r[e!}r+!$sx%2c!}r%l!}rDc!}rJb!}r?c!sJ0!}r<k!}r[e!}r&l!}r,!tA&a!}rJg!}rQ!{>'b!zz/a!{>1c!sB/b!{>Zd!w{&!sk+!{>3b!{>+b!{>+b!{>+b!{>+!te+d!te/c!teZ!w%$d!sk-!te3c!te+c!te+c!te+c!te%!|{Ji!|{&g!|{9_p+02f!td$!|{M_!|{3!${}%2f!|{'m!|{[i!|{+!$re%2g!|{%n!|{Dg!|{Jf!|{?g!sJ0!|{<m!|{[i!|{&n!|{,!tA&e!|{Jk!|{Q!zu$f!zu/e!zuZh!w\&i!xX'!zu3f!zu+f!zu+f!zu+f!zu&!tGU!se$!xT/!tG3!$sb'2!$sb'2!$sb'!sX$5!|<Jm!|<&k!|<9cp+02j!tb$!|<Mc!|<3!z&'j!|<'o!|<[m!|<+!$rT%2k!|<%p!|<Dk!|<Jj!|<?k!sJ0!|<<o!|<[m!|<&p!|<,!tA&i!|<Jo!|<Q!zWQk!us$!vo&i!zW$1Xg021HS5q!t{&Q1X!sz&!s6+Q5Eg022WS5r!t1@!t#&jO1O8p+02l!si%!}r%!tO%Q2i!sW'O2S5sQ1EO!#~76m!$?'@!|]1k!|]+k!|]+k!|]+k!|]M31!|]&o!|]9gp+02n!tn$!|]Mg!|]3!$z;%2n!|]'!%tUZ31!|]+!$t:&o!|]%!%tUC!sO$!|]Gn!|]?o!sJ0!|]<!%tUZ!uV%kQ5!%tU+!tA'm!|]I33!|]M!sJ%f0Q!{q%m!{q2n!{q'Q!{lIm!{l'o!sd%!{l-nQ!{_<30!$GdB!t`,o!t`Rn!t`&30!sd%!t`-o!t`>1!$@V>!}?1o!}?+o!}?+o!}?+o!}?N5!}?%33!}?9kp+032!tl$!}?Mk!}?23!$|[%32!}?'!%XVZ35!}?'33!sz&!&&N$5!%XVC!sO$!}?F32!}?>33!sJ0!}?<!%XVZ!uV%kQ5!%XV+!tA'1!}?J7!}?U!{P+31!{PQ31!{P'3!v4%!{P,32!{P>4!$I$B!tNK2!tN'4!vH%!tN-3!tN>!$y]<!|v133!|v'!s0%6!s0'!yh,!|vK9!|v&7!|v9op+03!t,$5!|vMo!|v35!zd&6!|v'x!|v[9!|v+7!sz&7!|v%y!|vD7!|vJ6!|v?7!sJ0!|v<x!|v[9!|v&y!|v,!tA&5!|vJ;!#;7V!{>K4!{>'!y%'!{>,6!{>>8!$JPD37!sf>!$wk:!{|27!{|+7!{|+7!{|+7!{|N=!{|&;!{|8!#3\$:!th$!{|L!}V%!{|/9!yj&:!{|'z!{|[=!{|+;!sz&;!{|%{!{|D;!{|J:!{|?;!sJ0!{|<z!{|[=!{|&{!{|,!tA&9!{|J?!{|W!}H%!zV><!zVI:!zV+:!zV+:!zV+:O1O5f0!sZ2;!sZ+;!sZ+;!sZ+;O!'?=&!%:G$!$>l+3<O1O2Q4qQ1^!%BN,2S5|!xR,C!$0'-!sX&!%Bz8!#zi+!sM'8!sM2g023aS5}g024oS5~!tp&<O!v9$!s5$!sW&1S60!t'/1mQ3rg026HS61Q1Cg026hS62!sh/O2O1S63g028CS64!sA/S65O2!sk%Q!sf$Q!sa%!t<'O2S66O1S67Q!s_%!s?/8!tW&YQ1ZQ!so%YQ67Q6!z|+O!#m5K3B!#34%@!#3488p+03!~a$>!#34L8!#342!$yH%3?!#34%6!%a3Z3B!#34'!$qe%3@!v3%!%a3C!sO$!#34F?!#34>@!sJ0!#34:6!%a3Z!uV%kQ6!%a3+!tA'>!#34ID!#YzO!}:5>!|9%!}$<?!}$I?!}$9Q5}Q!|v+?!|v$!|g6!{z0!sO'!|]%;Q!|X+!s<$S6<O2Q!{z2<!{z,;!{z0!uH8@!uHI@!uHF@!uHK@!uH,=!uH,!s<$S6>!uH5>!uH,!%7eS3F!~B&D!~B9<p+03Cp+03B!~BM<!~B3!${1%3C!~B'!%OwZ3F!~B+!$sx%3D!~B%!%OwC!sO$!~BGC!~B?D!sJ0O!~B;!%OwZ!uV%kQ6!%Ow+!tA'BO!~BIH!~B]!{X$B!{XIC!{XFC!{XKC!{X,A!{X,!&[1$6B!{X5B!{X,A!}x>6!y6+!twBD!twKD!tw,C!tw,!s<$S6D!tw5D!tw,C!}ORJ!}O&H!}O9@p+03Gp+03F!}OM@!}O3!$|Q%3!,_/&6E!}O[J!}O+!$us%3!,_-$6F!}ODH!}OJG!}O?H!sJ0!}O<E!}O[J!}O&F!}O,!tA&F!}OJL!}O]!{/$F!{/FG!{/KG!{/,G!{/,!s<$S6H!{/5H!{/,G!|~2!tN/H!tNKH!tN,I!tN,!s<$S6J!tN5J!tN,I!|UPN!|U&L!|U9Dp+03K!xO$!|UMD!|U3!$}R%3!,NM&6K!|U[N!|U+!$wJ%3!,NV$6L!|UDL!|UJK!|U?L!sJ0!|U<K!|U[!,Ne%6L!|U,!tA&J!|UJ!,NnQ!z^1J!z^KK!z^,M!z^,!s<$S6N!z^5N!z^,MO!#:+1!t/8L!t/,O!t/,!s<$S6P!t/5P!t/,O!{eNR!{e&P!{e9Hp+03!sG$N!{eMH!{e3!$~9%3!,CR&6Q!{e[R!{e+!&nq%3!,C[$6R!{eDP!{eJO!{e?P!sJ0!{e<Q!{e[!,Cj%6R!{e,!tA&N!{eJ!,CsW!z?7N!z?'!z<,!s9&!z93!sE'O!sE&!zE%!sx5!sF&!xs%!sf6P!sfBP!sf,!{DJV!{D&T!{D9Lp+03S!w>$!{DML!{D3!&u?%3!,8g&6S!{D[V!{D+T!sz&!,8p$6T!{DDT!{DJS!{D?T!sJ0!{D<S!{D[!,9#%6T!{D,!tA&R!{DJ!,90Q!yv1R!yvBS!yv,g029`S6U!#BB,4!wV+!s5$!$]\%3V!$zj;f0!$zZ-3!$k?%i2>1z!tr$>frQ5|fEO6!st,U!${`=|!su0!tX$O7Q!tr05!t7+!tr0W!$m91!th,!sW$!$l>%!tc&o!#OB+fB!tj/!$n#4!sN'!st0U!tg76!t6+!tg0!$jl2!tg,!sW$W!tg0l!#FZ+f?!tg/!$n}48!tg2!tM,O7g02:<!zuC!&ah2!{&&,2HH!}A%!#4l%E!sD$!yj$!sN&!-:M&2CO1S6VO2S6WO2S6XO2S6Y!sa-Zp,1SO2S6Z!s5$!tU$!&KF0!&Lq3!$Pt'!s$0S6[O2Q!t4%\O2S6]!t4'\Q1Z!yg+!{_%1m!yx,5|!s^&O2S6^!ti/!xX+!s[,\!s[7_!s[1]!s[3!w]'!#k\%!#Ka'2!sj-`!sj0!#4Z&O2S6aQ1YQ4u!uQ&bO2S6c!sS0!&R++S6d!tB&!s:'!vi&2!#jQ%eO2S6f!sq&gO2S6h!sq/g02;OS6i!xr$!u8-!s8+Q68O2S6j!u,+k!sb/<US6l!sb+S6m!wB$mQ!s;+!{n&60!uq0nO2S6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6u!#;p$6YQ6u!#;;I!&d8%3!&d883Tp+03[p+03!&d8L3!&d823!&d8%3!&d8&6!$2`[!&d8'3!&d8%3!&d8$6!$2`D!&d8I3!&d8>3\!sJ0!#;;;!$2`[!&d8%6!$2`,!tA&Z!#;;I!&d8P!yA%1XQ6]Q6t!yJJ!&a`%3!&a`83Xp+03_!uD$!yJM!&a`23!&a`%3!&a`&6!$/4[!&a`'3!&a`%3!&a`$6!$/4D!&a`I3!&a`>3`!sJ0!yJ<!$/4[!&a`%6!$/4,!tA&!&a`I3!&a`P!yA%1XQ6^Q6s!yJJf!yJ&d!yJ9\p+03c!uD$!yJM\!yJ3b!w8&!+m>&6!$+Z[f!yJ+d!sz&!+mG$6!$+ZDd!yJJc!yJ?d!sJ0!yJ<!$+Z[!+mV%6!$+Z,!tA&b!yJJ!+m_P!yA%1XQ6_Q6r!yJJj!yJ&h!yJ9`p+03g!uD$!yJM`!yJ3f!w8&!+dj&6|!yJ[j!yJ+h!sz&!+ds$6}!yJDh!yJJg!yJ?h!sJ0!yJ<|!yJ[!+e&%6}!yJ,!tA&f!yJJ!+e3P!yA%1XQ6`Q6q!yJJn!yJ&l!yJ9dp+03k!uD$!yJMd!yJ3j!w8&!+]/&6~!yJ[n!yJ+l!sz&!+]8$70!yJDl!yJJk!yJ?l!sJ0!yJ<~!yJ[!+]G%70!yJ,!tA&j!yJI40!yJQ!yA$1XQ6cQ6p!yJI42!yJ%40!yJ9hp+03o!uD$!yJMh!yJ3n!w8&!+V3&71!yJZ42!yJ'40!sz%40!yJ%2!yJC!sO$!yJGo!yJ>40!sJ0!yJ;71!yJZ!uV%kQ72!yJ+!tA'n!yJJ4!yJQ!yA$1XQ6hQ6o!yJJ6!yJ&4!yJ9lp+043!uD$!yJMl!yJ242!w8&3!yJ'3!yJ[6!yJ+!&K;%44!yJ%4!yJD4!yJI43!yJ?4!sJ0!yJ<3!yJ[6!yJ&4!yJ,!tA&2!yJJ8!yJQ!yA$1XQ6kQ6n!yJJ:!yJ&8!yJ840p+047!uD$!yJL40!yJ3!&Og%47!yJ'5!yJ[:!yJ+!&Fo%48!yJ%6!yJD8!yJJ7!yJ?8!sJ0!yJ<5!yJ[:!yJ&6!yJ,!tA&6!yJJ<!yJQkQ6ng02=Z!tuC!#b/D!#aI$!sN%O2S77Q1Y!s6'Q1K!-eG$78O2S79O2p+02B!%qAQ4;!vB$!#gg$49!$M?&!s0%6!s0'!x]%9!&pu&!#e<&4;!%eKG4:O1O!%eK/!s8%!%V004;!%Vs=!si15!si>!%Iu;!si16!si3^!si+!%>Q9!sT$!%>Q/4;!sI$!sE-!%41+!sB5!zz$!$yYP4<!t`%!sk,!%%214!$Rl'4!$Rl'4!$Rl'!sX$!%pbU4!&I`%4!&I`84!t4$=!tn$!#4pL!&I`24!&I`%4!&I`&7:!#4pZ!&I`'4!$O>%4!&I`$7;!#4pC!&I`I4!&I`>4>!sJ0!#4p;:!#4pZ!&I`%7;!#4p+!tA&!&I`I4!&I`Q!|]'=!~=I<!~=4<!}R6>!~=?=!~=4=!si9!~===!~=4=!~=6>!~=<=!~=4>!}y/=!~=1!sB4!~=W!|#$>!sk-!~=3=!~=+=!~=+=!~=+=O!%pb=4?!w6?>!w64>!w66?!w6?>!w64>!w66?!w6<>!w64?!vr/>!w61!sB4!w6W@!t`%!sk,!w63>!w6+>!w6+>!w6+>O!%pbU4!&OR%4!&OR84:p+04A!tl$!#6KL!&OR24!$\k%4!&OR&7<!#6KZ!&OR'4!$SG%4!&OR$7=!#6KC!&ORI4!&OR>4B!sJ0O!#6K:<!#6KZ!&OR%7=!#6K+!tA&!&ORI4F!#6KXA!}F?@!}F4@!}F6B!}F?A!}F4A!}F6B!}F<A!}F4B!}&/A!}F1!sB4!}FWC!t`%!sk,!}F3A!}F+A!}F+A!}F+AO!%pb;4C!vI?B!vI4B!vI6C!vI<B!vI4C!v,/B!vI1!sB4!vIWD!t`%!sk,!vI3B!vI+B!vI+B!vI+BO!%pbS4!&T2%4!&T284>p+04E!tj$!#4gL!&T224!$_8%4!&T2&7>!#4gZ!&T2'4!$V_%4!&T2$7?!#4gC!&T2I4!&T2>4F!sJ0!#4g;>!#4gZ!&T2%7?!#4g+!tA&!&T2I4J!#4gXE!|Y?D!|Y4D!|Y6F!|Y<E!|Y4F!|=/E!|Y1!sB4!|YWG!t`%!sk,!|Y3E!|Y+E!|Y+E!|Y+EO!%pb94G!u\<F!u\4G!u@/F!u\1!sB4!u\WH!t`%!sk,!u\3F!u\+F!u\+F!u\+FO!%pbQ4!&Wk%4!&Wk84Bp+04!zE$!&WkL4!&Wk24!$`v%4!&Wk&7@!#35Z!&Wk'4!$Y?%4!&Wk$7A!#35C!&WkI4!&Wk>4J!sJ0!#35;@!#35Z!&Wk%7A!#35+!tA&!&WkI4!&WkQ!{l'I!{l<H!{l4J!{P/I!{l1!sB4!{lWK!sp$!sk-!{l3I!{l+I!{l+I!{l+IO!%pb74K!tj/J!u-1!sB4!u-WL!sp$!sk-!u-3J!u-+J!u-+J!u-+JO!%pbO4!&Z_%4!&Z_84!ta$M!tf$!}rM!&Z_24!$b;%4!&Z_&7B!}r[!&Z_'4!$[L%4!&Z_$7C!}rD!&Z_I4!&Z_>4N!sJ0!}r<B!}r[!&Z_%7C!}r,!tA&!&Z_I4!&Z_Q!{>'M!zz/L!{>1N!sB/M!{>Z!y|&!sk,!{>3M!{>+M!{>+M!{>+MO!%pb24O!te/N!teZP!sp$!sk-!te3!&\R'4!&\R'4!&\R'!sX$!%pbK4!+SD%4!+SD84Jp+04!s0$!+SDL4!+SD24!$cQ%4!+SD&7D!|{[!+SD'4!$]'%4!+SD$7E!|{D!+SDI4!+SD>4R!sJ0!|{<D!|{[!+SD%7E!|{,!tA&!+SDI4!+SDP!zu%Q!zu/P!zuZS!w\&i!xX'!zu3Q!zu+Q!zu+Q!zu+QO!%pbY4T!tL$!xT-!tG3!&T{'4!&T{'4!&T{'!sX$!%ItI4X!|<&V!|<9Np+04U!tb$!|<MN!|<3!$dI%4U!|<'F!|<[X!|<+V!sz&V!|<%G!|<DV!|<JU!|<?V!sJ0!|<<F!|<[X!|<&G!|<,!tA&T!|<JZ!|<Q!zWQV!us$!vo&T!%pb%!%gj$4VO!%gj/!s6&!%SvK!y3$8p+04!yI$V!}h&!tE%!%K^<4X!%pKM4!&Ok'4!&Ok'4!&Ok'!y8$!|FK\!|F&Z!|F9Rp+04Y!tn$!|FMR!|F3X!z4&Y!|F'H!|F[\!|F+!$[L%4Z!|F%I!|FDZ!|FJY!|F?Z!sJ0!|F<H!|F[\!|F&I!|F,!tA&X!|FJ^!|FM!sJ%!%pK&4X!{_2Y!{_RX!{_'!wf$Y!{_/Y!{_>[!%pKK4Z!t`RY!t`'!x&&!t`-Z!t`>\!%pKK4!&M-'4!&M-'4!&M-'!z1$!}?K`!}?&^!}?9Vp+04]!tl$!}?MV!}?3!$cm%4]!}?'!'aZZ4`!}?+!$_A%4^!}?%!'aZC!sO$!}?G]!}??^!sJ0!}?<!'aZZ!uV%kQ7!'aZ+!tA'\!}?Jb!}?U!{P,\!{PR\!{P'^!v4%!{P-]!{P>_!%pKi!yg$!tN$_!vH%!tN-^!tN>`!%pKI4!&KZ'4!&KZ'4!&KZ'!yh$!|vKd!|v&b!|v9!{9$a!tj$!|vMZ!|v3!$gA%4a!|v'!'`bZ4d!|v+!$bm%4b!|v%!'`bC!sO$!|vGa!|v?b!sJ0!|v<!'`bZ!uV%kQ7!'`b+!tA'`!|vJf!#;7V!{>K_!{>'!y%'!{>,a!{>>c!%pKD4b!sf>d!%hsG4!&J8'4!&J8'4!&J8'!xn$!{|Kh!{|&f!{|9^p+04!wc$d!{|M^!{|3!$is%4e!{|'!'_[Z4h!{|+!$eG%4f!{|%!'_[C!sO$!{|Ge!{|?f!sJ0!{|<!'_[Z!uV%kQ7!'_[+!tA'd!{|Jj!{|W!}H%!zV>g!zVI!+Cp'4!+Cp'4!+Cp'!xm$5g02>jS7P!v5C!$L'=Q1~!+n`$g02@9S7Qg02@dS7RQ1~Q21O2Q1\Q1K!0,/$7SQ1qO2S7Tg02A<S7Ug02AaS7VQ1CQ7RQ3rQ1\g02B@S7WQ1~Q7S!+l}$Q7SO2S7XQ21Q1q!s:&!sr%YO!+p+3Q!+p#PJ!t/,ZQ4T!+tD&!t+$[!+p&%!+p#;7T!+ot&O4!+ok%>Q5F!vk%g02BbS7\!sv$Cg02C?S7]Q3gQ1~g02C[Q1E!w7%2sp!w<1O6S7^!,+I/1ZO4S7_O4S7`O3g02DhS7a!sF&7`O3!yD%1XQ1Y!#r6'g02EES7bQ1<f0O2S7!-Q1$Q7cQ6f!~_%df4f1f2f!,:7$7eO2i2?2Hx!zY$?!s+$=Q1=Q7d!zE0j!zE1!sQ$!zE$!yfa20!+uH%7QQ7RQ20!y\/1_O1S7f!wb&gQ7UQ!yR1Q7WQ20Q7f!yM'fO2!yJ&!y?lfO2Q4TQ!y1Fg!y1>Q!y+'Q!y#%20Q7^Q!xM%hO3Q!xH,h!xH1!%3Y+!x:/j!x:%if6f1Q7e!#3_%!x+/i!x+0l!x+:g02Eo!wz3HPO4!%8\$p,1SO2g02G:!sK=!%6V,g02HH!sP86mg02IT!sl9!%9r%g02J`S7j!ug&!ud&!s5'!,[s%g02Ki!smCM5S7k!sm1k!sm4N=!zwSp,2HFO:!+d$'!&M{+!%<v12Q2!%|1$1S7!$rD%S7mO2S7nQ7mO2!sW6!s%3!&,G&!s$0S7oO1S7!%?$$!+b\8!0?J+!s%/1Q25!sw7!s$,Q7nO2O2p+04g!0GO:p+053!&&/+=!#;>$54!0>R&q!0>E$7qO!0?q-!sU<!0EO%7r!sU$!vk,kO2S7sO1S7t!sd=4p!sd&u!sd%!zC+1S7v!#?&'!t@2!%=z$c!sL%w!sg&x!t|&!$_r%!#?C%!#CKH57!#CK$55!#CK8m!tM$!vV%!#CKKm!#CK15!&Fj%54!#CK&!+pBZ57!#CK&5!&>j%55!#CK$!+pBC5!yV'!#CKA54!#CK=55!sJ0!#CK;!+pBZ!uV%kQ7!+pB+!tA'3!#CKH59!#izO!y|/6Q!{_B7Q!{Q$!{<77Q!{-$!zx47Q!z];!sg28!t&=8!t&:8!t&9!{_J;!{_&9!{_85!w:$8!u9$!{_L51!{_3!&ES%58!{_'{!{_[;!{_+!&>M%59!{_%|!{_D9!{_J8!{_?9!sJ0!{_<{!{_[;!{_&|!{_,!tA&7!{_J=!{_\:!z:=;!z::;!z::!se2<!se:<!se7!zwJ?!zw&=!zw95!t-$!tr$!zwM5!zw3!&DN%5<!zw'}!zw[?!zw+=!sz&=!zw%~!zwD=!zwJ<!zw?=!sJ0!zw<}!zw[?!zw&~!zw,!tA&;!zwJA!zw\>!yu:?!yu7g02OLS80!$6N$5>p,1Sg02PTS81g02Q^S82!+JO-5=!un%1SO6S83Q20Q2=Q21Q1U!u[,39Q4;Q1?Q!,dV$7VO2S84O1S85g02RfS86Q84Q81Q20!|/$!sT%1CO1Q86Q1CQ!t$$!w_$<!,DU'5>!%[g&2=O2S87!tE0O5!%_S%!s8%>O1!s3$!sb'@Q!sV$f0O5!vU$>f0!wT$p+052O6!sO,?!sO%!wq%5Q!v8+@!tH$81Q!v-2?!v-/8!ta$k!s+$!xc$?!v-%;Q4;Q85Q!un,1!un:8!sA&!un/@!%^W'kO2S89!t,0!tr/A!tr:@!tr/:Q1wQ2!v[%!{r$!&@m%<!tr31w!tr::!sA&!tr/A!wb+7O2S8;!t,0O5g02SDp+05B!|I+!t~$+03=O5!sm,B!ua+fO2S8<Q21!~3+!sl$T!$U;%5!$^';5!+4x%UO7!s~,CQ!%^T412Q26O1S8=O1O1S8>O2S8?!u/$h!sq,!tF&Ua!sp&D!tF<C!tF%V!tF/D!tF0!zv%@Q21!wS$5g02Vj!#]N_!$u3%!#]V&!#Vn%!s=,O!#Vs'3O1!#[e$8A!#Vp8!s[+!sS&!#]5%!,l''8B!#]b%7X!#W&h!t%-CQ4TQ7Z!#W2B8A!#W22!um1~Q1tQ2!x;$!0Yx$Q7SQ4pO2S8E!uk:!uH&Q8DQ4p!uj&4p!#7H$!uY_!#_k-!sv$!uQCE!#Y]3@g02X9!#YP%!'x5'2Y@!#_V?8FQ7_O4!s]'~Q!s7&O2g02ZT!#=q%!$c]&g02[6S8GQ1HQ1C!sC13!#>H+!$d4'2!s:,?!s:&Q2SQ!sg2@!sg+!#@JG!&3D%5!&3D$S8H!#@M-SQ1=!#@#$f3!#?o'!$XP%5K!yU%IO2S8!0wA4!,;53!#VP-2!#W17!s$%S8K!#SL$8L!0oV?2!s~1!s/%SO1S8M!t'?!0x;%8On010!s#$20!#jV$!#Bu88!$&:Z5!&5?'5!$R&%5!&5?$8P!#BEC!&5?I5!&5?>5L!sJ0!#@N&S8Q!#BH28!$&=Z!uY%kQ8P!#BH+!tD&!&5B-S8R!#BK>!&5E5S8S!#BN;1!{T0!-7w%3S8Tg02[YS8!#?n$!,ZN%5BO!,[A%8V!s>$H!,Zn%!sY$Wi2@4hc3!t'%@Q!sb&Z!sP+Q1pf0!,[]%ZO3!#@K$!#7C&ZO2S8X!t6,f0O6p+03ep+03dO6!si%!s8$!t>&Y!#A\$p!%[h$!#AW,L!,F2$5!0Z6$S8ZQ1x!#Ad'@p!%[D$Zf0!#Ab-K!sZ&G!-5m+ZO5g02\7S8[g02\XS8\g02]`S8]!t7'g02^fS8^!x+$g02_jS8_!vm$rQ1!+HO$!s0$Q7s!s9'!%>?%!s=%!#<=+!sC$+05I!s1,J!sK&!~~+!sA,H!sA'e!sA+uQ1C!zX$!s$2g02`GS8!#n`$aNS8ag02bQS8bO4S8cO3S8dg02cUS8eg02d]S8f!15\0!s%[8DO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wO1S8xO1S8yO1S8zO1S8{O1S8|O1S8}O1S8~!#I>%!u?;!sL$90O1S91O1S92O1S93O1S94O1S95O1S96O1S97O4S98Q2rQ8\Q8eQ8~!#ED%8fQ!sM%9O4S9:!sH,97Q2>Q1xg02eeS9;Q1ZO1O4S9<!sJ%g02fmS9=Q2Yg02h5S9>Q!sL&Q!sT-?!tB0!#HT$!uD%!tg%@O1S9AO4S9B!s~+hgS9Cg02ioS9D!tp$!uN$EQ2=Q1kO3S9FQ9D!u:&4!s7$GO2S9H!u4-E!vX'~O4S9IQ2uQ8\O1O3S9JO3S9KO3S9LO3S9MO3S9NO3S9Og02k5S9P!}4+!#K<'H!s'$f<!~i%!zw%!~k'!{S$f0!~e+!,nuG!#Bh?IQ4L!,qn+!,q&A9Q!#4o,!tU%1!s>$R!#Md$JO1!#@R$!s+$;Q!#I\$H!&+>%4qQ1qQ3r!#C$$9SO2O2S9TO2g02l?S9U!sS%9T!,qD_!,p>,!sH:U!sH'g02lbS9V!,r5USQ4W!,uE,9W!w,ET!,q>+S9XO7S9YO8!,u=C9Z!sf$a!#rc$f1O!&>2+f2O2Q1\f!,pa$!#VL&!#:b,9S9!,uG$5Jp+052p+056O3!wi/O3O6O8Q2IQ3n!,&G$9\Q9\!#>2&?Q9\O1S9]g02mFS9!$pA%5M!#>G$g02nFS9_Q!#7s$OQ!#7naJ!s1,K!#7n/L!#8<5!#>'+!#7n<Q8`O3Q8aQ8bO4S9`Q8~O2S9!/Y?$O1Q21O4Q3pQ9\f0O2S9b!#@W%Cg02oJS9cf0O1Q9_Q9`Q97O2S9dO3O2i2A2bs!wh$AO2eQ!#:z+Q8cQ98O4eQ8[!~~$dQ9:Q9NQ!~H/!#R{,KO!s0-f:!#>=&!sB,!#>D'!u~'!~\49QQ9Rf!%da%5MO1!};4!sv-9TO2Q9U!s80!|},!s%/2rQ4=g030GS9eg0313S9f!v8$31\S9g!sM$vO2S9hQ!s?$Q!s:&!#Ko$O2S9i!s9'uO2S9jO3S9kO3g032ES9lO2S9m!t5%Q!s/]!#3#$!xf3S9n!,xs+331S9o!tp$!s+$!-,t$3O2S9pf5!s;'!#OC$f5!sE&5O2S9qO4O4f1Q!sd0!sO24O2S9rO4f2!sA'O4O4S9s!#4XAg033OS9t!-#:[!#EX$sO2S9u!#Pw%6[O2S9vO3S9wQ4W!sJ':O2S9x!#81'!t&E9x!sw'eO2S9yO3S9zQ4WQ9u!-#0&7S9{!#6hB!uSc1!1Nt%2S9|!#SQ&kO2S9}O3S9~!t_$!uM'S:0!t#A!u7&|!u7,:1!u7w!tf&u!w5H!wm%!tc02!#:^C!#9_E!-$n-aO1O3S:3!vG+4!umD!#;X\!w~%7O2S:5!t?+6!saA:5!#<;/O7S:7!tq+!#;k$S:8O8!#;tDi2B4__x!#Mb$Bi2C4__x!#6+$Ci2D4__x4!s4$Di2E4__x!#LL$EQ!#5R1!$/0&f3!|a%:9f4O!&@\%f4!{|$f3O2O2S:!$/]+f2!z\%:;f5!sS+5!sS%!#RU$:<!t$/!sS%=!sS1!t<$>!t''?Q1\f3Q1!1^`/6O2S:@Q1Yf6f4O2!sA/5O2S:AQ1\f5!#>R8!s+5129!s+$B!s+$C!s+$D!s+$Ef0!#cq,1Sp+05Lp!#Ys,MO1f8p!&:r&cp+05=p+05>O:!#?I8!#?A-9]Q!#?42Q9!/q8$!#=-&!#<|+Q!#<w09O2O3!#T=%!#<n6:!#<n0<Q9M!#<n/Z!#Q`$Q1Zf0!#Sw6Z!#<R3!#ct`SQ4LQ4S!#a9B!tL'Q!-&<$!vb-<Q1p!s?$!#Gn,4b!y:%B!#=g%ZQ:B!t|J!~>^!u;,f!u@?!&Jz&1ZO2Q4gO2!uE1!y%N!/jh$O1Q1x!y%?!#Ol%!y-A<!y-1?Q9LQ8X!sv'_!sJ$!so'S:CQ:CO3!sk4?!sk1BQ9K!ys0!#qT,KO!s0-f;!z%'!sB,!z0+!#FH&!#Cc<ep!#Cc;!sv+!#Cc'!s8-!#Mb^!y>:!#L[I!#9z-9O1O!#9w+DO!#8-0!#LqA:!#7F$!#5;&0O2S:FQ1\f0!-9x$:G!#5Z-!x&$HQ1\f!$@c&S:I!#M'/:J!vo/p!#}&$!vt/!#4`O1k!#4`EA!zXBB!yk1HQ9J!#Hd/!x&3!#FG-!uX$Kf!~E+O4S:L!xID!#Byb!1rJ%2S:MQ9v!-DV%I!#E:M4IQ9yO3S:NQ4WQ:M!#><,O!y4,!tu]!-GY'kO2S:PO3S:Q!ts$!sE$:M!sE&27O2S:R!z\+!t&G:MQ9}!ui&!t;12=O2O3S:!#5}&!-GYD!#@9$S:TQ!#?a11!#>K%U!-CK$!s:$0!#H_$:!%16$2S:W!sV/!u`%X!#?q$27!#>Y$YQ:;!-LA%=O2S:Y!#>T/!#><'S:Zf0p,1!+_$+f8!#V$0!$IU+!#6$%EO2S:[!tD$!s<,8~O2S:\!tM-1mQ:\!-/-$1mQ:[Q!$vN&!{k4H!{k1!#_/'!#6]/!#|'&p,1Sf7!#^b%,1SQ!#6K&!s?$!#6E'S:]!#6H0p,1S!#6B0S:^Q!$%T$Q9TO2S:_Q9U!s5&!#6<~!#6<:!|++vO3S:`!y|$!#6J,2C!#IF$a!#6M'bO7S:c!#6POd!vM$XQ:F!yp,!&d-':!yz$fQ!#652g!v\%p!-7D$!#6/Y!#5f$EO2!#Yy/!#675a!#6/?IO4eg0343S:h!yG%O2O6!s$/g034TS:i!s]/!#f2$98Q9OO3O4S:jeQ:jg035[S:k!sn$!t5'MQ9`O3!sX'I!s/'!#fv&!#gi&Q!#hD'!#h{&Q!#iP'98!#g1+O3S:l!#WF,:mf0O4Q!tm+MQ9`Q:mO4S:neQ:ng036iS:o!v3$!$7#&PQ7qO2S:p!$Gt=PQ7rO2S:qQ7tO3S:r!sG6uO2S:sQ7!yw$t!sG6xO2S:u!$881S:v!sQ5!$PP%!#zp%:wO2S:xQ1Qp!#?g$O3S:y!s\52nO2S:z!sN&L!sN%{Q4<O2S:|O2S:}O2S:~O2S;0O2fIQ:oQ:rQ;0fE!s1$tQ:~fA!s1$vQ:}f@!s1$yQ:|p+05C!s4${Q4<p!$2q$OO4!s$,!t],!vg$Q!#cE'P!#cEbK!s1,LQ!#cE-M!#ck5!#?h+!#cEJ;1Q8~!#|\&!u:+q!u:&;!#po$0O1S;2!sL4s!sL,9E!sD4u!sj11O1S;3!sL4x!sL13O1S;4!sL4z!sL14O1S;5!sL&!&'E%!#~E&;6eQ;6eg037DS;7Q;1!y5&r!$>7$g038LS;8O2S;9!$g+%;8Q1qQ8~O4Q2rQ!s=0^Q;2!s=54pQ9E!s=57wQ;3!sk6NQ;4!s=6TQ;5O4Q2uQ;9!wp1S;:O3S;;eQ;;Q:!&A2$ZQ1\!#:3$!$]gC!s%~!s%67o!$,n<O!xe$<O1S;=!sLA!s$CS;>O1S;?O2S;@O2S;!0d+$!#O{&7sO2S;BQ1\Q7sQ!sM%CO2S;!0U$$XQ77!v^$!||&7SO2S;EO2S;F!sG&6dQ1!+Z-+!si&GO2S;H!t8/!#3c$2S;IQ1\!}L%1KQ!uY%JO2S;KO2S;L!sY3MO2S;M!sY&MQ!sQ%NO2S;O!u>0!~:%!%Z#$;PQ!-VB&5NO1!s[&QO2S;R!t-3!tD$S!t-&K!y:$!$by-!$2p1!s%~!s%<2D!xSE!s$cS;TO2S;UO2S;V!vv1e!vv-W!vv$!s8'Q7pO2S;XO2S;Y!#8~$;ZO2S;[O2S;\O2S;]O2S;^O2S;_O2S;`O2Q:oQ6ZQ;!-o9%p-0Q!#CWpg039TS;a!sE7f3O6S;bO7S;!#C%,W!#cPDF4__p!-r<$FS;d!u+&1XQ:Ff!v8$eQ:H!#I?3FS;ff0Q6\!#C0&b!#I<1!uyx;bQ:!uY$g!-n'II!$@k+!}s%h!#FL&;i!#MHGFS;j!v1+f1Q:eO2S;k!#UM$!sy%l!v;7mf0Q6Z!v;:O4Q:oQ;DQ;`!s/$BQ;C!vOy!v<A!$v`$mO2!#S[0;b!#Y-,!#`;Dg03:8S;n!w7&:PO3S;o!#QO&!w'Jp!z6,1YQ7mf0O2!$#k$!}a$2i!#Q-&;q!#Pe5FS;rf0Q6X!$p6&1f!zM~!zM/!z=DWQ!#MX'!vtK;oQ4TQ!zi+!vaKs!zf/1Yf0!'-8%Q1\Q;q!zk$!vW7t!'<%$7m!vZ$O2S;u!vd;!zv&FQ;_Q:oQ77Q;E!#Qp%;dQ!~o$79!$Oo'+01H!wL~!wLR!{S&8!$LP'!{JLI!$OZ/!wTKv!wT4!tJ$2!#3@$7S!wS9wf0Q77!va>!wI&HQ;^Q:oQ6dQ;G!wI26g!#p]+!/DF$!wJ~!wJJ!#_c%!{p,S;x!wE+!#71Ly!vs1Q:V!'6\&;zQ!#7/8{f0Q6d!v0?!vq&LQ;]!s/$IQ;K!vq2!#Ay$NQ1cO2!s0$p+05?!#;8~!#;8-4!ziQ!#;5%J!{P+S;|!w#K}!w#0\f0!/L''\f!#EC$!w&7~!'HL&!#At$!vA<!w0&OQ;\!s/$MQ;N!w03Yp+05O!#F`%PO1!st%Op+05A!w7>!s%/!$0b+Q!$/DCQ!$,4D!$'ED!$&&a:5Q4TQ!$%o+<0!$%oY!#DH97O6!#:FG!$&#'<1!z0-;|!$%H$!$%LD!s+$B!s+$C!s+$D!s+$E!ys%!wo6::Q:<Q!$#d$5!z$$S<2Q1Xf9Q1Yf4f6!z9'5!z91!$#JU!zi%!zf/OO2S<3!$#`/!z4,p+05M!sL$f;p+03bp+03fp+05@!zH%;!{>6RQ;[!s/$PQ;Q!#pe/!zY~!zYd!$/&-WO8S<4!xZ_!xQ=XQ:AQ1Yf5!$,K$!wO%f4O2S<5!xBY!$+f5O!x#$!x6,!x+3AO9!x#/p+05>!x+&VQ;Z!s/$SQ;U!#kV^!$I-+!#N>ES<6Q1CQ4Y!#M{1S<7!$G8$!zD$9O!/=\l_!#9BUT!#Al+!uFD8!sd$a!#9$%T!#9$0S<9!uM-5!#lL1!wO%YQ4<!s/$WQ;X!#<w3!#TR%PO!/7}$!s5,!x:%!#=%~!#=%,D!#=%V7p!veL!#<~%<:!#Q2/G!#Dm'p!#<w7<;!#57&!v5,!vABO4!#i+1!#i2,!#Xv%g03:[S<<!#i4%Q!#i4bL!s1,M!#i4/N!#iZ5!#Z1,!#i4I<=Q8}O2S<>!#Li$<>Q;?O!$9u&!#[B&<<Q<=Q90O2S<!2i-$Q<?!sO>1O2S<!2k3$Q<@Q7S!sO;2O2S<!2RK$Q<A!sx>3O2S<!2SW$Q<B!#C6$!sO84O2S<!2UR$Q<C!sO>5O2S<!$sV%<D!sO>6O2S<!2@D$Q<E!~=%!sO8@O2S<!2AP$Q<F!{#%2!#j|1!s$%S<GeQ<Geg03;_S<HQ<=!#j}%7VQ1CO2S<IQ3h!$u0%8}Q;?O4S<JQ2rQ!s@/90!s@&K!s@41Q7SO4S<L!s@42!sZ&M!s@43Q;JO4S<N!s@44!s@&O!s@45!s@&P!s@46Q;TO4S<Q!s@4@Q7pO4S<RQ2uQ<IO1S<S!zg5S<TO2S<UeQ<!#9X%eQ4<eS<Vg03<hS<W!|r&R!|rcM!s1,NQ!|r/O!}@6!|r&O!|r/S<X!|u@Q<SO2S<YeQ<YQ:og03>1S<Z!#y\%Q!u>&S!u>cN!s1,O!u>0P!ud6!#8i,!u>-[!u>@S<\Q3hg03?9S<]Q2SQ9GQ2jO4S<^O4S<_Q1XQ!uN-!sU$Q!sP&D!$g8%4kO3S<`!s^&aO4S<b!s^?F!sP&cO4S<d!t0A8~Q29Q1KQ8=O1S<eO3S<fQ2YO4S<gO4S<h!sfD1k!tp&i!s^&!tK$k!#iM$<lO2S<mO2S<n!#i9$!~`%8;O2S<!s4%!%-h$!$0%$!sU$p!#<Ha!#hq,!#b>D!$-$+!$5U,!#</Jq!tr&;e!#;_&mf1!$2T%!#<06r!#iK/dO3S<s!#?9m!#i/K!$0k'}!/X%1S<t!urKu!ur'k!x4%f1!x2/v!uu7w!#i,/!uu$x!#>m2!#pM'mQ9_Q<\!$6J$<y!$6J0<y!t;/zO2eg03@?S<{Q<\Q9GO2eQ2Sp-0Q7a!zl&<^O3S<|g03ADS<}!{8/7\!sJ0~O4Q!so%<~O2!%$+,101eQ<_eQ:oQ<bQ<n!{7,!$xP$!2:O$!tt'!s8%!tv+!#EC%4XQ!/_#%!#Jn$;!#HLw!x6ES=!x,$4aQ!ws1S=1!tl-7!#Gk3!wh597O2S=2!ur0Q=2!up,O2e!vo'`!w`7aO3S=3Q!w[;!sE$4!w[+=4!w[6b!w[%dQ<m!#3l,@O2S=5!t`&!%:V+!yP+=6!#3q~!#3q3!$AG+!|rI=7!#3f2:Y!#3_7=8!#ep4P!#Kto!#e#,!#\\@Q!#3V0=9!ubK!#KS&;zQ1YQ:!1i3$S=;!ue7<!#eM4P!#K@4!zg5EO2S==!$BZ%!zg'=!y#,!zg,9F!zg7cO3S=>!zg<!sE$?!zg,?!zg6d!zg%hQ<l!zg$!ts,!#@P$9O2S=@!#3I',1SQ<e!tm+S=!$,[$YQ29!s>$S=BQ1HQ2Sg03BHS=C!th+1QQ=@O1S=D!$?C$2YO3S=E!#46'!xuX!$B?-!$Y5\!$JL1!ui$FO3S=G!yM+H!#:`I!si%!v$%I!/kn2!#VND=!se$:f!wN/f1!ta&KO2S=LQ!#:|&!wM-!#6-0M!$D@+dO2S=N!}-0:oQ=BQ=!#ty&!w:4!$_&N=FQ4WQ=!%$6BQ=B!$\X0S=Og03CHS=!$Jb&QQ=@Q21!#5Ul=H!~GKQ!#5'+=L!~<7RQ!#AL~!#ALA=GQ7[O3S=S!yb1!uSJT!#AL1Q=!2]Q&l!#7`8UQ!#A:0!y=&7Qg03DWS=V!$yA&!%{B%!/nT'!%{?$=W!%H`+=VQ3rQ1Yg03E!'BP+!sU'8BQ!%{Cj8CQ4W!%{;E=W!%H\2S=XQ1!%z\&=@!%zU-1mQ=@Q9SO2S=Y!#5B$Zp+03:f1g03ESS=[!s^-bQ1<f1O2S=\O2S=]Q1\Q=\Q=YO2S=^O2Q1XQ!s<+!t%%1q!#VK%=_g03F:S=`Q=]Q=^!sO4Cf0!x>$=Q1qO1S=aO2S=bO2g03FcS=cQ=]O1Q7!$cN$!/|+$!sY-!%}b&=cQ1\!&&$$O1i2G1y!sH$G!sN%S=d!u#$\!%?k%!u>%eQ=YQ=bg03GAS=!0@m%!s%1m!t;0!s19m!sS&!t%$g03G!%#g$Cg03HJQ1m!td&4O2i2H1m!s]$Hi2I1n!s1$IS=gQ=@Q=@!tk'@O2S=hQ9SQ=ag03Hn!z1&!s%%3r!z7$!tZ87V!sj&3rf0O!%D,&=!zJ-S=iOBO<O6f0O4S=jQ!wf$ISS=k!+AL15!+AL%S=lO1S=m!#7Y%3rQ=!'o~$=nQ=kQ66O1S=!#D3&67O2S=pg03J8S=qQ1^Q6VO2S=r!wq$Z!/~q$=s!sU'!2-,$!s1$W!#rt0S=t!#8s&!sY$uQ4<g03J`S=v!s}%!0:f$0000i2J2Ha!ub$JS=wQ!sS$!t1'!s~/!sF$xQ!tg%1zO2S=yQ!t\+1zO2Q4g!tT1z!st&!tD%1z!tD,!t>'{!t>01{O2S=|!tA1}!tA'kO2S=~!tA-k!uw+1lO2S>0!tL0>1!tL1k!tL4>2!tL1!sk$!%J3-JS>4!tL'fO2S>5!tL-f!tL,g!wE2>6!tI1f!tI57!tI1g!w/2>8!tF'bO2S>9!tF-b!tF,c!tF3:!tF1b!tF5;!tF1c!tF3<g03KDS>=p+05\!#7a$>>!sU%!s9$!#8%%Z!sA&?!s4'pp+05^!#4j%!td1@Q>=!%Kz%!1wi&S>A!s_&!s>+O2Q=|!st+!s>&!1pl'!sy2B!~/&!#8l2!$jhE!#D<U=GQ!$ij-!#JwAMQ4TQ=!$gy+S>C!#Eb`I!tLT:`!tL-D!#zcH!#5|&!#E6$mf0!#E3$>E!$>~$\f1Q1mQ>E!#:=+>!$OF$Yf1!%@%+:U!sA%G!ym-!#zX%f0!#;T%A!/y^$f?O3S>H!#<f$i2K7__sat9!ti%Ki2L!s7&8!s7$Li2M!s7&!#zZ$Mi2N8!s7$10!#=S$Ni2O!s8'!$gY$Oi2P!s8'!#Uu$Pi2Q!s8'!#NF$Qi2R!s8'!#>;$Ri2S!s8'5!s8$Si2T!s8'!v_%Ti2U!s8'!u$%Ui2V!s8'!u%%Vi2W5cstr!tm%Wi2X4cstr!s4$Xi2Y3Hx!sA%YO!&:Y/O8!#t'2!#\9%!wX%IO!#\L,!#Ic,Q1XQ!#M|&Q!#Mw0>IO1g03L5S>JQ2iQ<!1e{$O1S>K!#N1%!#Pc%!#P@/<fO4!#Pk4gO3S>L!#Pk;!sE$M!#Pk'>M!#Pk5h!#Pk$k!#{&%!u]+89O2Q<pO2S>N!s<'k!%0I$>O!uP889O1S>P!#PI,>Q!#PI~!#PII:Q!#P0&>RQ<t!#OHE>SQ!#OH1:XO2S>TQ<v!#O/1>UQ!#Nz4>OQ>Q!#Nzf:PQ4WQ9}!#G[B>O!#Nz1>VQ!#Nu,!%&8%!#Nuj>R!#LHI>W!#Nu+>T!#453FS>X!#Nu~!#NuB:Q!#Nu$>Y!#NuV>Z!#Nu2:X!#Nu?>[!#Nu2!#LG-89!#LG189!#LG$>\!#7m$]!#LG%Q!#LB'89!#Ix$>^!#KQ%>!s4$_!#4,$!s<+!sr%!#8y+`Q=`Q>^Q>_!sJ3=aO2S>aO2Q=cQ>^!#Kv?!#KQ'=eQ>\Q>aQ!#KA^=gQ89Q8!&$K$CQ89O2S>b!#JZ$Q!#Ib/>cQ>`Q=mQ=nQ=oQ=pQ=rQ=tQ=wQ=xQ=yQ=zQ={Q=}Q=~Q>1Q>2Q>4Q>5Q>6Q>7Q>8Q>9Q>:Q>;Q><Q>>Q>@Q>AQ!#@U~!#@U5!#cy$!#?/O>Y!#?/,d!}C,!#?:[1kO2S>e!#?:0e!y?-fQ!#>z6Q!#>f&!s+$K!s+$L!s+$M!s+$!#5d$O!s+$!tb%Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!#<qJ!u7%gO2Q<z!{Z&!#:78>gO1Q!#<\$4k!%3=%S>h!#<\>i!#<\6jO3S>i!#<\;!sE$j!#<\+j!#<\5ke!$4L/g03LUS>k!sw/!$,{$!sz$O2S>lQ<^Q2rQ>lQ<a!s/'c!s/'g!s/'jQ2uQ>lO1S>m!$#@+S>nO4S>oeQ>og03M^S>pp,2fxQ1sg03NjS>qQ1t!s%~!s%z9@O1S>rO1S>sO1S>t!$jSB!s$uS>uQ2rQ2SQ2YQ2uQ!-dm$S>vQ2rQ1?Q;8O1Q3pQ;8!#uD$>w!s?69O2S>x!s?6!%AD&!sA6AO2S>y!s?58~O2Q2u!s<'O1S>zO3S>{!x|,|Q;:Q<TQ>np+05TQ!$/,[O!s1,PQ!$/,-Q!$/S5!$/,%Q!$/,/>}!$/,2S>~Q8`!$/-$Q2!&$%&RQ2Pg03P@S?0Q9;Q8NO1S?!t3$;8Q8f!#co%r!vT&2l!s4+;2!sK-wO1S?!s7/xO1S?3!s7-}O1S?4!s7-~O1S?5!s7,20O1S?6!s7'~!tC'E!s8<99!sd,8jO!u'-8kO1S?7!s7-lO1S?8!s7-mO1S?!sg/nO1S?:!s7-oO1S?;!tL3;!u:-8r!v+,!ub-8t!tZ0u!s40v!s40w!s40x!s40y!s40z!s40{!s40|!xi%!zU$3!s$9S?<!sA;!s$3S?=Q2rg03QIS?>g03ROS??!%t%'g03SUS?@Q9AQ;4O!%$h%?>Q!sJ%29Q21Q99!%#{$?>!zL$?AO3S?BQ>rQ!$;P$!$=_'!$=N'!$=='!$=+'!$<s'!$<b'!$<Q'!$<@'<RQ!$<I11u!%$k%;>!}[$?C!to%!sJ0!#kO%!sB8v!s=9w!s=9x!s=9}!s=9~!s=820!s=9!to98D!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9!y#98!y#98!y#98y!s=9z!s=9{!s=9|!s=%!$DY6!s$QS?D!s;5!t=$]Q9G!s/&<`!s8'F!s8'f!s/'iQ2uQ<]!#3v$S?E!s}'!sP$!#B>$<]O2S?GQ!$?C$!sm%9GO!~u%GO1S?HO3S?IQ?E!s[&!s%%;8Q1CO2S?J!&M6$?KQ;8O2S?LQ3hQ!s4$!s/$JQ7VQ3h!sV%!&$;$O4!#Xl$8~O4S?MQ2rQ!s\A8~Q1k!s\&S?NQ9A!w<%!t:B7Q!/\D$xO4S?O!&'1+!t?H27!tu'!#5{$!sYG!uP+97!v_&L!wA'P!x,&9S?QQ:mQ4;Q3fg03T]S?RQ3n!%C-$2S?S!t&$!s9+Q!sU$O4S?TO2Q1HQ?Sg03UfS?UQ1sQ>qQ>uQ2YQ>vQ>|g03VgS?VQ2N!#@q%!#re$>~O2Q>nO5Q!%D?&8Q?TO3dQ4Og03X3S?WQ16f0O1Q16f1O1Q1!%<?$6f2O1f1f0!%GF'7bf3f2O2!s/%1O2O3S?X!#M8$!sI,!$}{$!s/$0O2!sc&6f3O1f!1-2,S?YQ?!t7'4O1!t$$!sB&g03XQ!&{W%3f0n20!#Jd&12!s-%0i2Z2b!#M<$Zi2[2b!%-m$[!s+$IS?ZQ!uM4?YpB112Z!s+$[!s+$IS?[f0Q1<Q2OQ1QQ2NO1S?!#yT&2N!w=%!uM$!sK%!uO$Q1<Q?\O2O3dO4i2\1!#Ov$\S?]f4f3!u/&L!&Dp+1Xg03Y5S?^!$M[%U!$M[bP!s1,QQ!#ET-RO!#Ez4!#ET%R!#ET/?_!#3c3!$M[/?`g03Z:S?aQ?QO1S?b!xw%XQ!43w&Q!43r$3[>S?cg03\FQ;:g03]NO2S?dQ?bO2O!42q%?e!%C&%1I!y6%S?f!%Ha%!/8Q5!vO%^QS?g!#O~%SQ?`Q?QO4!&HP4!/>R%5!/>R10!%D:%!u>$_US?h!u>&iO2O1g03`WS?jQ?`!sb$g03a^S?k!sJ&lO!-<+$!&C~&!yl$2!&kP-1XQ!x<+V!x<cQ!s1,R!x<0S!xb6!x<&S!x<1m!x<BnQ!x/0!wV+!wM+X!wM8Q!wH+TQ?n!wH:!,H3%5T!wH:nQ!w;%Q?jQ?!#N6%!w%:!&N4I!'c-%5!'c-$S?o!&N4,8O!&KS%S?pO!&gM4j!#k_$?q!s:$!&H~P!'bN'5!'bN%5!'bN$?r!&KYCV!#Fh$!,jN/!&K\9!'bQ>5V!sJ0!vY%!#eC&!u\1!},$t!u\[kQ?rQ!&K\'!tD&!'bTI5!%j$$?uO!&g%K!|_1X!|_cS!s1,T!|_0U!sL/R!|_0U!|_1v!|_Bw!|_=!uo3!|V0VQ?w!|V/!zz-!|?+w!|?/w!s\&!|?3!vP0Y!vPcT!s1,U!vP0V!vv6!y+,!vP/x!vPByQ?bf1!vP5!yM+[!yM%z!v\>WQ?y!#449!/@]%5!/@]$S?{!~r-!vv&y!vv/y!sv&!vv1!#4/I!'fo%5!'fo$S?|Q!#3s0!#3eW!'em'5!%OG&!%x]$?!,-'C!sO$1S?~!#3eE!'ep>5Z!sJ0!}h'S@0!#3h+!#3ZW!'eh%?!,,~+!t9'!'eh-S@1!#3]>^!y6$@!&X;2@3!#3`:S@4f0!|3,[!|3cV!s1,W!|30X!sL/U!|30XO!$u=JQ?bf3!|,51If6!uo%5Q@!#=8>Z!u]&\!u]cW!s1,X!u]0Y!v'6!u]&Y!~j0@6!~jA@7!#5Y/|!}a+4!}a&@7!}a-@7!uU%!}a3!vG57!vG%8!yG&_!s5%9!vS>[!vS&]!vScX!s1,Y!vS0Z!vy6!{i,!vS/:!vSB;!#5P9!/AF%5!/AF$S@<!vm+5!vm';!vm/;!sS%!vm0!#5NI!'j~%5!'j~$S@=!#5Nf!'i|'5!'i|%5!'i|$@!0asC!sO$1S@?!#5NE!'j#>5^!sJ0!#5N+@!#5Na!'iw%@!0an+!t9'!'iw-S@A!#5N>b!{,%B!#5N2C!#5N<Df0!|&39!sl%E!s{&a!#IfA!#63&`!|#c[!s1,\!|#0]!sL/Z!|#0]!|#1F!|#BG!|#/@=!{e+8!{e'G!{e/G!uU%!{e1!uq/!%qK&a!uqc\!s1,]!uq0^!v?6!y5,!uq/H!uqBI!~r:!/A'%5!/A'$S@J!v3+9!v3'I!v3/!#6-$!v3/!~pJ!'lx%5!'lx$S@K!~pg!'kv'5!'kv%5!'kv$@!-$sC!sO$1S@M!~pF!'ky>5b!sJ0!~p,N!~pb!'kq%@!-$n+!t9'`O2S@O!~s-P!~s?!'kw5S@Q!~p=Rf0!{H,a!{H&c!{Hc^!s1,_!{H0`!sL/]!{H0`!#AHM!~5-K!{$+<Q!%|%-d!u:c_!s1,`!u:0a!u`6!u:&a!}\1S!}\BT!|y/T!xb$!|y1!|d3!/A-%5!/A-$S@U!us+=Q1Q!#~A$@Vg03baS@WQ@W!sS%=Dg03ccS@X!&`5+!/@d$3Q>PQ!s=%!yz$!tI'S@Y!$9='!w/&!t:2!w/+e!w/c`!s1,a!w/0b!wU6!|&,!w//Z!w/B[Q?1!w/+!t&$cQ?B!w/>!,]Z%5!,]Z1>Q@VQ!vw+dQ=DQ!vr/c!vr3!~&+c!#3=+!w',!}[%ef0O1Q@YQ?ZQ!#hE&8OQ@!$`:&8!#h=28!#h=+@V!#h=%!#h8%@\!#=o&J!sP$NQ!56>%<!sm$dO3Q@VO3S@]Q8UQ1=Q@VQ1=!uu5!'t`%5!'t`$S@^!ux+@f0!uw,f!uw3e!uw<!18<$5!18<$3S@!#9w$O3i2]1b!z#$]!#`3%O6!t^5!1=d%5!1=d1?!vG$!t\'e!t\3d!t\<!,^?$5b!wU0g03d`S@`!#:}F!,]F%5!,]F$S@a!#:}f!,\D'5!,\D%5!,\D$@!2:JC5!,\DI5!,\D>5h!sJ0!#9&+!#:w_!,\9%@!2:?+!t6'fO2S@c!#apG!,\<Kf@Q@`!w~>!/FJ%5!/FJ$S@d!yb+A!#gH,@e!vg&!5+u9AO5S@f!xV\!/Ex'5!/Ex%5!/Ex$@g!xV%!#Hj'BQ2\O2S@hQ2_O3S@i!sD3aO2S@j!xx0!/FB5!sR%dO2S@k!y&6!/FL0!sS%gO2S@l!y40g!sT0!#A-&m!y7d!/FN%@g!y7,!t9&eO2S@n!'G{$!uB'@hQ!5%l0!uu$p!5%l3B!&=$$@o!5%a2@p!z%81If!1wE$@q!z2&!/GLCQ@_Q:o!#;e&!#5y,Q8OQ!#57'!y^?@O5S@r!y^\h!#5R+g!#5R2!/M^$3S@s!#5U5!+$}$5!y$$t!sM%u!zP&f!sf/S@v!zP2A!zP&w!zP&x!sD3!zP$y!zP0f!#HI$zO1S@{!zV2A!zV&|!zV6eO2O1S@}!xE/A!zY&~!zY0f!sW/A0!#4j2SA1!z\\hQ@u!z]$vQ@tO2SA2O<SA!z>/w!zO$SA!&Bd,!uw$!z4'SA5!u60nO2SA6!sG07O2SA8O2SA9!u&,:!z^3B!z^$A;!z^&j!s5%<!#Ic1A=O2SA>O2SA?O2f0Q:oQ@rQA?g03e:SA@!zI8!ua$f@Q!52<G!51U'SAAp+05\f8Q4OO:Q:oQA1QA>Q?qQ6U!#sx&S!$OV$f0Q44Q4<n0112]!'Ch&i2^1e!|^$^Q1OQ2Yf0O6SABQ44g03fISAC!#3ZV!|$,h!|$3!,r\$3SAD!#Fz,n!s9%EQ@gO<Q@mO2f0O!$jm$\i2_3Hc'!ts$!~P$A:QA=Q?t!s2$3QA9g03fhSAF!trC!w7+!1s615hQ@s!yy%Q89g03h<SAG!stS!uu&,2HH!sz$!uc$!~22Q=@p+05^Q=hOCQ>bOA!u;$4QA8g03iPSA!{;'!#IY-i!#IYbd!s1,e!#IY/f!sL/c!#IY/f!#IY/AI!#IY@AJg03inSAKQ?=!#4S$ALO2O1Q1QQ2lO1SAMf!s?$1SANQ4;Q1=QAMO2SAO!'DC%!um$AMO3SAP!#GE%AM!}2$HQ1=f0!~F$!#F%$!#Hz-AMQ2m!$29&l!#Hz1AM!#Hz'2m!#Hz/Q@h!{Q%Qi2`1A!s;$`!wS$5QA7QA!#3O+Q9_QAJQ!uP&aO2SAR!uP&!#3I$f!s=$1SA!+5k$=!#3b+2SATO6QA5!uF&!s?'!uL/!#47+!uR%SAUQATQ@j!tm%!$\5$`!t_&A6!t_4nO2SAW!t_4nO1SAXQ!tN%7!tN3!t2&o!t2%Y!t2%!$ZY$i2a2_H!tZ$a!#5Y$f!%3=$k2SAZf1QAAQ2xQ4Of0O5O2i2b2Hr!sU$!#Jf$0SA[!%ho-i2c3Hm!$j+$c!~0'd4__r!s4%d!s\$ci2e4Hinv!s4$e!%0c$n211100001012!s/$0!#Rs$\i2f3Hf!tE%f!sSEg2H!5?[$g!sRC!#FE%!sL&0!sL-12=!sL$212^i2h4Hsok!s4$hi2i3Hfb!s3$ii2j3Hv!s3%ji2k5Hpin!ut%ki2l4Hsc!$y/$li2m4Hsc!sy%mi2n3Ch!v1%ni2o2E!s?%!,p4?!'W>:Q2YO1Q8IO2SA\Q8LQ!'U/KA\!'U/$!'Rn4A\!'Rn$!'Qm'!'QD<ei2p2H!vp%pf0O1Q3mQ8TO1!&t^%!'Q+$3mQ8WO!$=w$@!}l&8V!'O{$A]!z1$l=SA^!%'-%C!%'-%!+6,&CQ1{!sS&_O1SA`!s<&!sT%DO1Q1mQ4qQ1{g03l^SAa!sA/!2-f0!s:-!#=e&Q!21f&!sB+Q4g!v+$!%+m0!4}q&SA!%/\%Ab!%+}/g03m;SAc!sU2Q1\!u6&2SAd!s~$!s7%!s~'F!s~+eO2Q1YQAe!sT$!s~/bSAf!sU2QA_!u~&!uf+G!tA+Z!uS'g03nHSAg!sH3!sc+!tU+!4s]&!s5,!v?+!t/+!sJ+!s_/I!s;-A^p!&6S$q!x,0q!x,&hO!'Wd%p!&2o$!w}%qQAa!s7&q!ws&!s5/!wn-!s=,!%3|&!s1$X!%2V/!4gB$SA!3OX$QAi!%2f/QAc!sK,!sl$!tk$2!w_'q!sl&!4aY$SAj!wZ&j!wZ0QAf!sK,QAh!wP+p+05R!t&&!wK+QAg!s>-!sT+!t7%!+H`$!s0$!w7-!s@,!sP,T!s6,!%#w&!s%2!'An&nnSAkQ!'Ai&oZSAl!s1$40C!s-&d!&w%&Am!'A_%2!s4$nO3SAo!'B3%!s\$Q!sH,0O2SApO3SAqQ9iO3O3Q!t5'!sI&8DO2SAr!sf'n!sM'9eQ9kQ9lO2SAsO2O2SAt!t|%Q!s/59e!'C[0}O2SAu!s:1xO2SAv!s4'wO2SAw!t8%!t2$x!t'<!sA6!u9'!un,qQ9j!uU1!uJ/!t8&!u?'y!sn'!s/\!$wW$!#BU2!s$3!$ww'!'D@66!s6:!&~'-6O2SAzf6!&~'+f5!'Df-!'EE;6Q9rO4SA{f2!sF'p!sm/O4O4!%e<C!s=8g041BSA|!%/@Ue!'5//O6SA}!&+,LL!%%w$g041fSA~!sw'!#:8$MO2O3!'F>&cO2SB0!%oJ/!t3'R!u+UB0!u+0SB!&8;C!v:XI!t422O6SB3!t9C!&::~!&::+!%#SUg042IQ1CQ:3!&W~2!&Go/B2!&@e+!&;5\i2q4__x6!s4$qQ!#6d4A_Q44!#V;%B4!#7s$f!#?k+f6!'C$%!#7t&!sG%3!#;J$B!#WJ$Cf!56V%!sp,6!'&n+6Q6[O2f7O!''C&7!''C$B7!&Av$SB8!sS,5Q4kO2f8O2SB9!s:&8!sV&:f!,=W$!t$-!sS'!sP,[O2SB;!&Bx&!#<;$|f6O2Q1\f6!&CJ$B<O!2ID&7!#:x,!s+J!%&Y'!s+$!&CK4qf0f:!%hg+,1Sf9p!$6l$?!#;`$1f?f@fAfEp!-7o&0p+04?O=!xA$!%3V%i2r2!%@o%ri2s2q!s2%si2t2H!%C0$ti2u2H!%AJ$ui2v2H!y'%vi2w2H!y=%wi2x2H!%BL$!%4^$0i2y1q!s1$yi2z2H!#Pj$zi2{2H!%CA${i2|2H!#Wp$|i2}2H!#It$}!s+$\!#F}%_Q3mQA]O1e!'p9/3mQ8YO1QA^Q2iQ1p!%u^$3f!'HM%{O2!s0&l!#B6/l!yj&=!#B6&!sd0g!sd2SB>!zc'lQAaQB!5w'+p!s3,!#G=-!s;&Q>0!#G60!t3-h!t34!5xz$SB!&6X%B@!%f}/QAcQ!sI&Q1\!u9&!#B\'l!t,3i!t,4!5bL$SB!/=x%BB!#Bw2Q!sI&QB=!#GG,!sz-j!sz4!5eU$!#C80Q!s<'!sm+!ti2k!sm4!5^q$QBD!#G`-!s<'!sg5l!xL81CQA^!sH&m!sH-!#Le'!sA%n!tB&E!#3~'!t;$E!sS$O!xA%!s3'!xA0!s;%!#LQ2!s{%o!s{&F!sJ$SB!&@'$QBG!so&!x1-!sI%Q!#L@1!sm$4!&V`$SBH!sm&!%JB%BI!wq5!sI%!#L:/!sj%!2|Q$SBJ!v>&!wa1J!s]2!tI+!wQ'K!sG%BK!wQ0!s<&!sW/3!wK/!#Gw8!#D4,!#G7&AuO3!s:4v!s:+9i!#Gb,j!#CG'!#GS11~O2!sk'!#F]&Av!#GY%!#E7'!#DM+!#D/79r!'a3-!#CG+qf3!#C#-!#B}XQ!#B2K!'@&&:3O3!#B='Q!#B8114O2O3Q9|!#B,N!#AMm^!#Da1!uRI!&ol$9|!uR9^Q:5O3Q4I!uJN!u3W:M!u3<!%Bsl!%P=%!%BsN!2bZ'!#Bf-3!#B``Q!}<2!#BC&!'E4$!}f%!#BK&5!#BK1B=!#B1'!#;Y'f4!s[0l!s[$!#5n-B5!#Bf,LQ1XQ<5Q1\f4!#6L'HQ1Cf4!#C92M!#@p'!#A&Of0f2f9f1p+045f8f7f>f?p+046!&Wq/!%Z:$!#b0$u!s+$v!s+$w!s+$!#@#$z!s+$!#@u$y!s+${!s+$|!s+$!#?b$!2pe$\!#>v,pg042lSBNQ1zp!-ab$!#;H+O1SBOeQBOg0444p!+:P2g044VSBP!&j_%!sB0Q1Y!s5,!sD$O2Q8IO3!+;A%!3:P%!+7o$Q2SQ!sm+!+81&M!sm1!'S&%L!$R>KT!%;z,O5SBQ!#de2f3!#dTNf!-U3Z5!,Zg'5!,Zg%5!,Zg$B!/@6C!sO$1SBS!$3+E!,Zj>5R!sJ0O!#fA%SB!%W-%!u[0j!u[]kQB!/@;+!tC'!,Zl-SBU!t@&!$397!,Zo5SBVO!#h@9f1!'5s'!u\%N!yH$!'Ny%!'Gh&P!&N3~!&N3;!#DD$!sL%!wl'!s['!xK'O!xK%W!$Gh<O!#vq3BXO3SBYQ!+4H'!+4/6Q9AO4SBZ!sI'=Q2jQ9>g045:Q1kg046BQ1z!'[V$2SB[!+4,,B\!s\/g047JSB]Q;5Q99O4SB^Q!+4L/fQ!+4L$>rO1SB_O4SB`!sg'CQ9DQ9EQ8>Q1KQ7lO1SBaO3SBb!&L$&f!+4K$BcO2SBd!u?-!s[$!t$&sO1SBeO4SBfQ!+4B+BgO3SBhO3SBiO3SBjO3SB!ss$lO3SBm!'T\+P!+4B+L!s'$f@!+4B+L!wX$H!xQ'!'d#:!yt&!#78,!+2t&L!'cu&!s3'!s_'ZQ!+-t&Np+056p+05:O!&;j03O6O8SBn!'Qi>Q!~J&!#~W'!&S|~!&S|4!#Kd$!{/AP!{/%o!{/Pp!&Jw$Bq!'T0B_QBp!%PC$BrO!'T;8PQBX!+-n/BYQ9:QBl!xt0!+-n,OO!s0-f>!+-n/!sB$!+-n0P!'j1-SBs!y31!sK&QO!'j41SBtQ!+-t'OO!'j7$SBu!+-w+!s;%!%ff'!%dr%1!#K?6!#j$'AnQ9k!#iT&Bv!sE&!s/]!#h@8!#K#8p!#h'5AzO4SBw!#gX39rf6Q9q!+,h3Bx!#KGC!#EA?5Q!30p/By!#dew!xk%RO2SBz!#h+2B{!#dm~!#dm~!#IM&Bz!#IM&!'#:98O6SB|O7SB}!tvD!+'NZ:6!tL;9O6SB~O7SC!'%a+!+&_$!#fQd!s+$q!s+$Fi2~4__p!#3X$~!}7<1\!%@M$SC1QBMQ!#eG-4!%xR$C!#du'B:!+%C$SC3Q3{Q!#e\$B;!#eR$SC!&M'+f8O2SC5f;O2SC6QB<!s@,9O2f>O2Q1XQC5Q1\f8!#^u/!s+P!#eEC!s+$F!s+$~!'0o'P!#5%,2!#BC$3m!#Z`$C7!#es/!s@$!sY$p!#~+$!s^'f2f7f<p!/8E&gp+03np!+jK%5BO@!#;O4!#;LFBq!+&zDBp!+&z>!#8z$:!#8z/BZQBk!#8z-!&\&$!5v,'p!/,l&!s'$m!#>}'3kQ1!#>}+3l!#>}=3m!#>}63kQ!+%p%!s3'!%~`^!|w:!'{oI!38H'C8O7SC9!}1+C!&VAC!u|$!'l5$\f!+[+$SC:!{%%!'{K'!&5E0!3;v&!yT$3nO!'l75SC;!y%Hr!+&zDBp!'{C>!y%$BZ!y%1\QBjf4!#S0+9_!sL$[O2!s1&!+'s-1!st4\!st1^QBi!'$o$!sc%;5!sn,9O2!t]6^!sg1`QBh!#@\/!+sZ/!s/+f=!#@Z%!s@+!#@Y'!sI+!+'c:!+tO'!+'b3!ss+!+'a&!s7-!#@L8!#@C2w!s/%g048<!s-&eQ!3C#%Q9hO3Q9jO3SC<!#@h%!#cqA!#?e&3!s6&:K!#cj0f!sU<pO4!#d=P!#>}]LO2SC=!#>}2C>!#;wY!'wYK!#bn$9uQ4!,PW$!'H&-SC?!'-[-!#?@l!&QJ$!+D_'SC@!#=u:5O6SCA!tTy!#@n$C=!tT+B!tT;6O6O7!#?E5!#?=QF!#>{9H!#~H%!#a\-!#5e&!&]f%4qf3!{g$!/[L'!#>B&!&V0$f4O2!+B5$XQ<5!#~A$!#bm,!#>QB!#>96!#>#+C7Q4j!2_]+!#:v$!#3%'7p!3FJ%!#;8$n!';^0!#=EO1f!#=EDB_!#7BA`!#5c0dQBg!$:X/!&-#T!+1TpBaO2O3SC!{j$!+1Q11fO2SCD!+1QR:P!+1Q78!3Zt$CE!#k2'!&-qO!+0y0BaO2SCF!#jk%f!zA%Y!s5&!+/Q$f1!tA$SCG!#=U2!ys%!+0}2<O3SC!&/;-!+1$0BX!&ls$CI!tK$!s<,8~O2SCJ!tT0QCJ!+1N'CI!uq%!#;q6d!y41!#[m'!#;v/?Q21QBWQBW!+hb&QBW!}a+QBo!+@C<!#X6&QO1O1SCK!#;g4BW!#;a'!s1$!#CL_Y!#4D/!#BXPlO2SCLO2!+/\1f0QCKp+05>O2!~$Y!#A{%EO2!wN%!~0Ce!~0BfO4eQ!+/[$BY!+/[2O6!+,i+!sU$!+-H'BmO3O4SCMeQCMQ!+/S1QQBpO!+/S&Bf!s/'!#b7&!#bx'!#cK'!#cs'BZQ!+/>$SCN!#XQ&SCO!+/C0QQBpQCOO4SCPeQCPQ!+/>1T!+/>$CQ!+/>=T!+/>$CR!+/>$CS!sG6uO2SCT!+/>$CU!sG6xO2SCV!+/>2CW!sQ5:wO2SCX!+-`%O!sN%Y!sN52nO2SCZ!sN&P!sN%[!'2a$C\O2SC]O2SC^O2SC_O2fMQ:oQCSQC_!+/;$CUQC^!+/;$CWQC]fD!s1$YQC\p+05G!s4$[Q!+/0$F!'E&1SC!#og,!v\$!#cs+T!#csb!&0jO!#;L%!#cs6CK!#cdNCa!+/J5CR!uQ&CaQ!+/B4CT!sD,!+/B4!x]$!sb'3!sD4X!sD-!+/23!xF$!sD'!+/&9CbeQCbeQ;7QCa!w?%;:O3SCceQCcQ:oQ!+%t$!+%S$!+%8$!+$t4PO2SCd!#qL%P!+#d$CeO2SCf!sQ3QO2SCg!sQ&Q!sQ&hO2SCi!sQ/!#v//CjQ1\!s8,!s[&kO2SCl!s[&<3!sy&OQ;TO2SCmO2SCn!tL23!{U$o!#X$%nQ1KQ;=O1SCpO2SC!}{$!+9g$XQ6aQ1\!x{,;?O2SCsO2SCt!tv0BSO2SCuQ1\QBSQ?CO2SCvO2SCw!|T&!}k$yO2SCzO2SC{O2SC|O2SC}O2SC~O2SD0O2SD1!'~h3!'l%+!'9p'!'tn7Q;jQ!'yP1!'qX3SD!t+$;DQD1Q!'yS0Q;pQ!'u~2j!t69sQ;tf0Q!'ri,j!t753!t-$FQD0Q!'rlGL!t:9vQ!'o]5L!t=5!'o`&C~Q!'o`HR!t>9yQ!'m'6R!t?55Q:oQCfQC}!s/$dQCe!t?2!zH%RQ1!'m-%Rp+05C!tE9}Q!'jF0R!sY=O4SD6!tB$iQC|!s/$gQCh!tK3Yp!$[?$!|=$!08J$D7!s:$p+05E!sz1SD8!#Tw'Q1!#nBCp!#nB,D9!sE&!s/]!#nB8SD:!#Am'!#mLa!#]y$!'i9'!#Q0B!#lP~!#lPN!#kDD!'l{,!'kP-!#j>h!#j,;!3~A$!#j&$C3QC4QC6!#hw%!&Ym$f7!#7C$D;!#h|v!|i'4!#bI%D<!#hb2!/di&5!0>Q$5Q!{^$f5f:f?p!'fl%3jp+04!sE$DO>!|o1!|c$lQC{!s/$jQCk!#]}8!s%+!ziP!#tbD!z?~!z?r!#qY-W!z?tB!#qO?!#qF'!zB,XQC5!7Tc%Q1Zf7O2SD=!zBw!s+$~f0QD7Q!z>7!#6g'Q!zH,!z><EO?!z>/p+05B!zC&nQCzQ:oQ<3QCm!#81%<6Q!'ln&!{?$=O!'KH6<8Q!'jm&!sL$!'m<1O4SD>!t1$rQCy!s/$oQCq!#9<1D<!$Xo'1O!'Efn!'j\<C8!'j\VC!'j\R!yi'Xf1Q!#nj$\f1!sm$!xy4!'xg-40!-%}$!v17O4SD?!vh$tQCxQ:oQ6aQCs!#?m2b!$<f-1V!vu:!$+>KuQ!#jT'SD@!#<D&!s/\!$+>M!$m83p!$'y%!#kG,A{f2QBw!#k0F!#j7E!#`8[9x!+bg$DAQ4!,'f'`O2SDB!#_}MDB!+l[$D!#ib$x!$Kv4!{TQB|Q!#kUG!,16[!uTJ!uF&|!uFM!t`9!,4'B!wD%!t6O!vV9C@QB~!sd]!#m&;:!#m&/;i!#:nxi304__p3pB0130!~I?!$l7':>!$jc$!$lA&e!#m0$O2SDDQ1Xf8!#f5'4qf5!#mk1!#;d$1!#mq/8O2f<!$,:&!$,D$\f7!+CL0!#;tspB1130f0QD<Q4jQ6a!#;}/!#nK/!#</$Q!#nP+!#<#$1V!#<+/3n!#7+$!$+{0!#<#$wQ!'&b$CuQCv!#NW3!#fS+TO1O1SD!76]$QDEp!+8YA!#;1n9X!#;1V?C!#;1^!6y3%1!sm$!#;1<QDE!v,;!'~S9O!&s_2!'~R'!&Ki~!&Ki4!#Zq$!#`S7BS!#`SNDF!'~i$D!$i2%DG!'}F9DF!'~i$D!78:$QDH!sO>1O2SD!7&E$QDI!'~i9DF!'~i$D!7'Q$QDJ!sx>3O2SD!7,L$QDK!'}o9DF!'~i$D!xn%QDL!sO>5O2SD!6qH$QDM!sO>6O2SD!6rT$QDN!'~i9DF!'~i$D!6tO$QDO!#C4$!sO7>rO2SD!6nI$QDP!ul=>sO2SD!6a9$QDQ!{{%!+#c8O!vh$ReQDReQ<HQD!&]w$!&hel!&`A'9@QCpO4SDS!s@3>r!+#k$DT!s@4!&c<$SDU!&`x;SDVO2SDWeQDWQ<VQ!'~G'!&P<~!&P<4p+03oQ!|g8!#6L'SO1O1!|sN!'~g$DXeQDXQ:o!'zH+U!uY&W!uYcR!s1,S!uY0T!v#940!uY9DE!#3BOYQ!'|U'Bc!'}g$DZO4SD[Q!'}#-UQDYQ<aO4SD\!s?5!si,b!si&]O4SD^!si6gO4SD_!#h:$D`O2SDa!'}F/!1Dx%89!$et%O!'}7~!'}79!$%;,!#:WO!'}40!#~`$!#:X7!#j?+hO3SDb!#=[m!':l,!'oyJ!u4'kQ!'ok6!#kn/!t}$c!#<S2!#oj'mQ9_QDY!$%[$Dd!$%[0Dd!'of3DYQBc!'of5DZO!'wL,!yO$!'0@'DZO3SDe!'0@$DYQDe!'0@4D[eQ:oQD\QDaQ!'|%1Q!'|%3Q!'|%>Sp+05?!#W_7=0Q!'za&!sL$;!#W_4f!v;697O2SDg!'zd0Dg!'zd3DY!'zd/=!v03!'zH&!s1%!uz5\!uz%^QD`!|n-?!tA+!#41'!$-_$!||~!||8!$28+!|qXCG!|j;!#pL0TO3SDh!|oo!'z?I!$5z%^!u\XzQ1YQC!7Y|$!u\9d!u\5i!}ND9EO2SDj!$3h%!z9'j!xp,!}N-b!}N7]!}N>]O3SDk!}N,k!zR6^!zR%_!#Lb%!'y[$!'RR4UQ!'yC/D!}P,=JQ!'u]-hO2SDm!xL0!'u]$DlQ=O!'L=+U!'t4-Q=QQ=RQ!#6u6Q=TQ=UQ!#590!'HA%!'m<$>f1Q=jQ=_Q!'g\4!2q&$2SDnO1SD!}%'3rQDn!s>%p!'ETf=p+05`!%Sr$Dq!t3%!s9$O2Q!'`^1b!%Tv/!s+%SDrQ>=Q!${O&4@O2SD!5cd$SD!'hF&DsO2Q>3!ss+!sU,BO2!$Bq5SDu!'a[+^!%Z<&Dv!sg&!s>+!'a[7!6CP+!sy1w!#Vk/!}`3!$M#'1!$MB99p!$Lo0O4SD!#oYC!'`z,!sH:!$M>9B1!%,v~B0!#^^&!$Jo/>DO8O8SDy!$IEU!vz/>FQ!%+2&!$HW&1Yf3!,dt$\f4Q:9!we5z!#YS?!#uS+C!xK$!s0%!'aw$B!'aw%@fMp+04DO7SD{!}$-!'J>ei31!'`[&9pB213!$@Y$!'JPCSD|!#O'/!#@F$29O2SD}!#@Y-!'`FCUQ1QQD}O1Q!'`1:!#G7$!'`1,!'_{-!sC$!'_m&!s1%!#6M4_!'J7-Q!'J0'!sb$!'IY$DZQ!'I}1D]!s8'gQ!'Il+SD~O4SE0eQE0Q!'Ie+!'&O&r!%{v&!s/+!'F9&O3SE!#KA$!'E,%!'F00!'E}0!'EW6B_O2SE!'F15BeO2Q>z!#L$+SE3Q;:QDVQD~p!&\m,!#N'US!s1,!&p;Dp+04!#Mt&!#P^:U!#P^DSE4!'F$5VQ2PQ!'E{%KO1SE!'Dj,!'E{1^!s4+!'E{'!'Es'!'Ek'!'Ec'!'E['!'ES=Be!sJ'@QB_!$`;$!s7$g049NQ99!s9-QB_!sS'!'EX&!'EP'!'EH'!'E@'!'E8';5Q!'C&ME6Q?AQ>tQ!#XGp!#X6'!#W}'DUQ!'8{6O3O!'9#&Bc!s/&!'9#'Bb!s8'fQ!'8v'SE7!s],!'8f-BbQBcO4Q?HO3QE!vQ$!'8:C8>!'5h&Be!'6CI1f!sY+_!sY5?O!'8K$?PO3SE8!tx$9SE9QCOQ4;Q!'6<3!s@$O4SE:O!'6<%Q!'671E1QE3Q!'62'DV!#A;%E4O2QD~!'62/E:!'62$Q!'2C<!&wu~!&wu>p!0p>$!~27?s!#Y7NE;Q?aQE9O1SE<!'2M7Q?cQ?dQE<O2!'29&E!&$p%Q?fQ?zO3SE>!#<;,!&xM2E;QE9!&mP+!&x3+!&|'&E;Q?h!tR&?O!&Oq%E;!sd%?k!s@&@O!'1WNZ!wUcU!s1,V!wU0W!w{943!wU9!#6a'W!#`AQSEAQ!wY0!w</!$Ow$!7Ln%SEB!wE<XQEA!wE/!%Ao,Z!#7i%!7R:$SEC!w_5AQ!wW-A!sv&!wO9!%C4>!&s4,1Q8L!&IA&EDO!&$232Y!#MJ$EEQ!&z`-!sC,!z>$FQ!&ym'!&yA<f!',{3!&ve~!&ve4p+045!y'BY!y'TG!y'=@!xz$H!xz<ZQEG!}A0|!x`5G!x`/G!s\&!x`3!vs0!&w,~!&w,4p!0xC$!vs7?~!vgPIQE<!'-Z,!vg+2zQ@9O3SEJ!vg<[QEI!vg/!&we,!'-7&EI!vg/I!s\&!vg1!|A?@=Q!|,1EEQ!&u1-EFQ!&t0'!&s\<!'&%-_!wncZ!s1,[!wn0\!sL/Y!wn,8!wn9!{c+\!#o'RE<!'&L,!ww+@5Q@BO3SEK!ww<!&up~!&up<p+049!uzB]!~_TL!z80!&v8+!'&f&EL!z8/L!uu%!z83!va3!'&]&!30v%SEM!vj<!&vi~!&vi<p+04:!vj9@?!v^PN!v^0!&vc+!'&W&EN!v^/N!ui%!v^0!}n@K!}n6N!}n1!&s'&!&rZ<!&~I$!we,!&~@&e!we'O!we<b!&pr~!&pr;p+04=!we9!{Q+a!{QTP!wq0!&sT+!&~c&EP!wq/P!uu%!wq1!v9/c!&o|~!&o|;p+04>!v99@M!v,PQ!v,0!&rR+!&~]&EQ!v,/Q!ui%!v,-!zv@^!zv51!&Z0Tf1Q!&]-&!%^,1!&\M02eQ!&\',2hQ!&[`-SER!|?0!tVYA!%\{'ES!su&!%\{1!&Z>3ET!#<7>!y]'e!y]&g!y]cb!s1,c!y]0d!sL/a!y],@!y]9!|p+d!#<?S!yf-!&dS+!&}C0h!u]cc!s1,d!u]0e!v'94A!u]Be!#3OSU!|#/Up+05f!|#1!uy%!&n0+!&}I$KO1SEVQ@s!sN&SEW!&|h2!sY2!&Z5~!&Z5=p+04B!vT9@z!vHPXQE5!vH+Xp!{M$?A!vH4a!um+>QEVQA!2I`$!|]'!&{}$EW!&{}/LQE!&{}'KO!&{}1L!&Z%'E!&{}0!}d&!&{z%KQ!&{z+K!&{z$EVO3!&Wh%E!&{w8l!#RF%j!#Q+%Y!u2+!&{w$!sB%!&bh1i!&bh%EZ!uP+!&{N&L!&{N8!5-|%5!5-|$SE[!t5+?Q8L!t6&i!t63h!t6'\!w$'!&{'H!1S#%5!1S#$SE]!#7ef!1Q}'5!1Q}%5!+`}$E!6KtC5!/^_&E_!#851!%o$4!+9A$E`O!%o'9l!sM0!7Ut,SEb!#8fa!1Q~%E!6Ku+!t<'!1Q~-SEc!#9#81Ip+06!1R%5SEd!#908!&{:B!39H%5!39H$SEe!yK+A!#Xw+!vp%!&zs$!xFX!38W'5!38W%5!38W$E!3pV%!&z[-!&zQ1!38W%SEg!xF/!&zJ7j!ww%h!xF+!&zC1k!sM0!7=H'SEjO2SEk!xIb!38[%E!3pZ+!t?'iO2SElO2SEmO<Q@pO2SEn!xO6!&yT'!38d5SEo!xO1QEZQ!&yW'!#3Y-Q8LQ!#3;'!v{$r!w~\l!#3<%k!#3<2j!#3<&p!xF&j!s?/SEqO<SE!tF$!&xT-!&xJ1j!xG%sO1SEtO3SEu!sQ-!&xC6i!x$%vO3SEw!sO'!&x<0j!sP0xO3SEyO2SEzO2SE{O2SE|!#|v&SE}!x[\lQEp!x\$q!x\,!tI&hO2SE~O2SF0O<Q!&w[,F1!x\0!&wR'n!x\6F2O2SF3O2SF4!&wO,F4Q!&wJ=l!&wJJ!s/%tQ2!'h?,SF5p+05`!&wU,E}QF3QEE!s2$rQE|Q!&s~cl!yd$!yG2!&s~%bQ=hOCSF6!uc$xQE{Q!&sw7m!#@hbh!s1,i!#@h/j!sL/g!#@h+F!#@h8E!#oOOF7QAKQE6Q2!'T5$!&t'$^O1SF8Q!&s|'F8O2!&sy-F8!#?D'F8Q!&sv-_O!&sv5F8Q2_!&sv&^!#@s1F8!&sv+_O!&sv5!s3$`!x]$uQEz!&sn2!u8,!'?Q$1QEtQ!&s^'Et!u0$Eu!#AC&g!t}/E!t},!sU&gO2!&sN%!tE-wQEy!tE'|!tE4d!tE'vf=Q2dO1!sr'v!tI%w!tI'h!tI0`!tI3hO2Q@k!tI-A!#3Q,!t@0g!t@'xf=Q2g!t@,x!t@%y!t@'i!t@0a!t@3iO2Q@l!t@,!$,J&!sL$aQ:oQF1QF2QEF!'%R&YQ!'%R-<Q44!'%R0!s`$!'%M$!vc$Q44Q!'%EWm!#82%l!#822!1nT$3SF9Q!#:W'!'%/+!tN$_Q!&w&'QAZf1QF5!&v}-!sJ$!&vw%!$a4-!sh$!&vm%!s+$!&ve%!s+$e!&u\Gf!sLH!&vPi!s+$!$FB$!$Cj$j!s+$!&v`$l!s+$m!#X&>BQ!#GC4!&5%-EFQ!&3v'!&3M<ei322L!vm$32!+3'$!&9j&!0r[$5M!&3\~!&3\T!,ZZ4!#5j3:O3SF;!&3+5!&2s'!&2F/YQ!&2A,F!-V@&!/?g-B_O4SF=Q9KO3SF>O3SF?O3SF@O3SFAO3SFBQ!&/-~!&/-i!,[u4!vY4C!$U<$FD!&-VDFC!$RS$FE!%S1;F:!&-V/F;Q9:QFA!&-VZBsQBtQ!&,Y=!sU$!s%1!,z3,!%51E!%4g~!%4gX:!%;Z~!%;Z%BLQDD!$x:&=!&eD&B7!/%8%FF!sB&C!&e`1[O2!%~n%FGQ1XQD=f:O2SFHQ<!$x&%Q1Yf8!&e#+D=!$x7$!%~OU!$x9I!%gB%!|<&p,!%}z>!%}x?!%<A0!%\WKFD!%}xDFC!%}x@F:!%}x/F;QBZQF@Q!%yGHFE!%yGDFC!%yG@F:!%yG/F;QB\QF?!%yG1F:!%yG'F:!%yG=F:!%yG/F;QF<QF>!$x:$!sc&9!sn+;5O2!t]5F<!sg1=!-~0/P!-~0/OO!s0-f?!#3M&!sB,!-~00P!-~0C!&:z3Q!-~0'OO!-~02!#4A-Q:EQ!-{/,Q!#<?$!$bV1!ysP!-{/CFC!%nN@F:QF=!#790!-{/,:TQ:ZQ!%ix=F:!$\]$FI!-sz-F:!#9,%J!,dV0FJ!-sz'FI!-sz6!{S%H!t^1!-sz5P!-sz1!/'M%p,1SQ:]Q:^Q!-s75:dQ!-p=-cO!%gc\FC!-p=FFD!~2@I!%g[+F;!%g[@F!-n},FBO3O4SFKeQFK!%g[4FCO!-p0<F=!s/'<Q!%gB,FL!%gB2FCQFLO4SFMeQFMQ!%cZ~!%cZU!+m74!#@G3N!%c9>FN!%c9>FN!%c9>FN!%c9>FN!%c9>FN!%c9;FOeQFOeQ;7QFNp!%c9+FPeQFPQ!%c9=!%bl$!%bG$!%ap$!%aX$!%a''!$X2%!&W+&O2SFQQ1\!s8,!-`O$FRO2SFS!$w[$FTO2SFUO2SFVO2SFWO2SFXO2SFYO2SFZO2SF[O2Q!%_g'F[Q!%^b'FZQ!%]W'FYQ!%\J'FXQ!%[1'FWQ!%[1'!%ZL,!#C;~!#C;~!#C;@!sH:!-F:[B~Q!-EM;O!%Qb~!%Qb&!#DP$FFQFGQFH!#CK%cO2Q1Xf=!/FD$!-To$!%Y%x!s+$!%b?/SO2Q!%Y/K!%Y,9p!%Qr4!%Y2'FVQ!%Y23!zg~!zg~!zg@!-FN&!#J|~!#J|$!yR,!#I}$Yf7!'0a%:@!#Iys!%WyK!%Ww:!'/s/p!%Ww/FUQ!%Vx'FTQ!%S9$FS!$uR%FQQFR!#?f%!-Bv3TO!-Bv/!zc&B!%C56Q<:Q!-@@3!2vq%!sc>!%@k;!#8i/!%@i~!%@iC!+eE4!#=b3\!%@H$F!8E+$QF]!%<79F\!%@H$F!8F8$QF^!sO>1O2SF!8H3$QF_!%@H9F\!%@H$F!8Cs$QF`!sx>3O2SF!88Q$QFa!%?N9F\!%@H$F!'RJ%Fb!sO>5O2SF!,CA%Fc!sO>6O2SF!87^$QFd!%@H9F\!%@H$F!8+s$QFe!%@H9F\!%@H$F!,^<%Ff!-@\>O2SFgeQFgeQ<HQF\Q!$fTy!%?d-7pO4SFh!%?J9SFiO2SFjeQFj!%?H~!%?HG!+hO4!{F2!%>s$FkeQFkQ!%>s~!%>sT!#4U+!#t1=!}c2lQ<^O4SFmQ!%=m0Fl!%>X$Fn!s?6cO4SFo!s?6gO4SFp!s?6jO4SFq!#F'%!zk$sO2SFt!%>e$<oQ!-<f&Q<qQ<r!%+68<uQ<wQ!%:IBFl!#R+%u!#R+1u!-7\,Fv!%/|%Fl!-7W/<|!$x<-FlQ!-76&!s1%!$x<3FmeQ:oQFnQFtQ!%8h4Fl!#e;%w!%8h0Fw!%8h3Fl!%8h=Fl!%8h'!s1%!tW5n!tW%oQFsQ:oQ=5Q!-3f&Q=7Q=8Q!%6/6Q=:Q=<Q!%3lBFl!#V5%x!--|0Fx!%><3Fl!--|/!--n-!u=%?!u=,!--`5Fo!u=%pQFrQ!$~54Fu!$~5$Fy!xE/!$~5HFy!$~5?Fl!$~5=Fl!$~5'!s1%!u/5p!u/%q!#?0%!,^i$!,KM4UQ!,^V/FzO!%5\&>SQ>UQ!%5O4>OQFzQ!,Zf-U!,Zf-Q>WQ>X!|?9>ZQ>[!%5O8!,VD$>f1Q!,SN$DoQ!%4xgDqQDrQDtQDuQDvQ!%2NA!%1rE!,R?+!%/xdfQ!%/GBQ!%-rrp!%-fM!{T61kO2SF{O2QFv!{D%!yi71QQF{O1Q!,R$:!{D%!,R$,!,Qr-!{D%j!{D,!,Qd5Fq!,Qd0!%-U-FlQ>nO4SF|eQF|!%,~=>vO3SF}Q2!%,nVE2Q!,L,,F~Q;:QFi!,L,%!%,K~!%,K4!+vQ4O3SG0!%+v=?1Q?=Q!,EQ-!#z7$!%'h%!,Ep$?AO3SG1Q>!u1$!#BqvFh!%&>9Q?FQ!,:|'?LQ!,:-4?N!%$Y$!%$='G2QFL!%$=7!s@$O4SG3O!%$=9F}QF~!%$=+Fi!%$=%G0!,7I4G3!%$=~!%$=e!+x}4!#BB2G4Q?aQG2O1SG5!%#t>G!1|+%jO3SG6Q!%#f?G4QG2!%#f>G4Q?h!tD&!#u%$?jQG4p!%#f&!s@%8!%#f~!%#fm!#FY$W!#FYNG9Q!w50G6Q!%#9?G9!vp/!$~w5G9Q!vh-9!s\&!v`9Q@4!$}@~!$}@L!+tp4!vF4:!vF5!$|]>G:!z80!$|]4G:!vF/:!s\&8!$|]~!$|]V!+tU4!v84;QG5!$|<,G6Q!$|-?G;!v8/!$|-5G;!v8/!+tm%!v82Q@D!${#~!${#L!}%%\!}%NQG5!$zi,G6Q!$z[~!$z[]!+q>4!xh4<!x80!$z-4G<!x8/<!uH%!x83!u~,!$yo~!$yo\!+qK4!u~4=!u~0!$yN4G=!u~/=!uH%!u~0Q@R!$xG$G6Q!$x0~!$x0]!+im4!u~4>!u~0!$w[4G>!u~/>!uH%!u~1!$w[~!$w[N!+hJ4!ud4?!ud0!$w:4G?!ud/?!uH%!ud-!$w:A!+bX3!$uq-?tQ!$u1'!$ti~!$tin!#6%$d!#6%O2!$tS~!$tSb!uG%e!uGNSG@!y&/@p+05f!y&1!uc%!$sb-@VQ@u!sF&SGA!$t5~!$t5b!+O54!uw4B!+qj,GBp!zP$G1!$sl?@VQA!82K$!$sl0GAQ@\Q!+o[7!$rH3QEZ!+^p5!6u'$5!$Vj$3SGC!t4+!+nx6!$r60O!s|$\!+Vl,cO!+n4+!$r&>E]!~;6b!~;1!$nE&!$mtOEeQ!+iZ&!+i>'!$j|-?tQ!$iu'!$iL3GCQ!$iL9OQ!v7+Q!$iL'!+caWl!vR$p!vR,E~!w?%DQEqO<Q!$gI,GE!u$&!t4WGDQF0O<SGF!$g,-GGQF2O2SGHO2SGI!$f\,GI!$f\B!+^Q$!$ez-GEQGHQ?qQAB!$[H_QF9!v--l!yZ$EfO<QEj!$[<5:oQ!u=$!+]>%!uW$Q!+]9]lQEpQEqQE~Q89QF6!+\'0!$g,~!$g,V!}l%j!#6pOJQ!+[x%AMQANQAOO6QAPQA!#bq$!+Z:<GJQ!+Z/1QAS!+XG%5Q!+Y7:GJQ!+Y+1Q!+X},!+Xa0!xA$aQ!+W~0!sG$!$`0~!$`0~!$`0X!#5c3!$`0-?t!$`0Gp!$`&'n2002!$f,$0102!u,$!s'$i332b!u+$3!$+~$]i343Hsz!s9$!w?%!+XeYj!+Xe&GK!+XeOGK!+Xe:GK!+XeL!s/$p!ur$1!uq$12!uq&12^1112I!ue%!s+$!7O3I5!4If%5!4If8!/Wl$Gp+05!4IfL5!4If25!2r,%5!4If&G!2':Z5!4If'5!2gn%5!4If$G!2':C5!4IfI5!4If>5H!sJ0!wq,!xD2!2':Z!uV%kQG!2':+!tA'!4IfI5!4IfMei353A16!|#$5i363Z5!s3%6i373Z9!s3%7i383C!sM&8i393C2!|U$39i3:3C6!s3%:i3;3C!sg&;!s+%i3<2P0!}k$<i3=2P9!s2$=!#3t'0!#4B8i3>2P!tv$3>!#4H6!sR1?2P8!sR$?!sR?2!sR$@3FR!|6$3@i3A3Pzf!s3$Ai3B3Pza!s3$Bi3C3Pin!s3$Ci3D5Pstrm!s5$Di3E2PS!s2$Ei3F3MO!s?%Fi3G1T!s1$Gi3H3MZ!s>%H!s9'I3_H!uu%Ii3J3HGR!s3$Ji3K3_H!u7%K!ucEL3_H7!sS$L!sSEM3_H6!sS$M!sSEN3_H5!sS$N!sSC!x-EO3_H4!ss$O!sSEP3_H!&_'$P!sSEQ3_H!y1%Q!sSER3_H1!sS$R!uwES3_!+hE$3S!sSC!s+$a!z,ET3Hfl!xp$Ti3U3HIN!t-$Ui3V4HOUT!s4$V!u>EW5H!zA%013W!u@EX3HPB!sS$X!sSEY3HHD!sS$Y!sSEZ3HPV!sS$Z!sSE[2HW!sR$[!sRE\2HS!sR$\!sRE]3Hsp!sS$]!sS=i3^2RF!wB$^i3_2Ch!s2$_i3`2Cp!s2$`i3a2Cw!s2$ai3b3Hol!s}$bi3c3Hao!s3$c!weEd4Eout!sT$d!sTEe3Ein!sS$e!ubEf2Lh!sR$f!sREg2L!v5%g!sREh2Lw!sR$h!{+Ei2HC!sR$i!s+$Pi3j2MF!s2$j!|8G!}`-!sL?!}YFk3HR!tY%k!sSC!wNC!sl$S!sLG!~G-!xB<l2Zs!sx$l!tFH_!v/H`!sLH!#45C!v{%i3m2MP!s2$m!w/En2M!}E%n!tRH!#6/Ci3o4Hpb!s4$3o!szG!#6]@!sz%p3Har!sy$p!sSEq3Hsc!sS$q!sS'1!{Y<r4El!15$$3ri3s3Eh!s3%s!xyEt3Ew!sS%t!sS=i3u3HS!#;;$ui3v3HRZ!s3$v!t/Ew2H!#8'$w!u>+0!u>;x4AG!#BT%xi3y3AG!t5%y!vNEz3AG!xr%z!yxCi3{5Wlbs!#N5${i3|5E!1O&$213!+De$@i3}5R!s;+!+Dt$!/4S$ai3~2AG!t9$~!t9D404_H12pB0140i413Rh!xD$41!vXC!s+$!{6Di424_H11!sz$2!sTE34_H1!s4$43!|:HI!sLHK!sLHL!sLHM!sLHN!sLHO!sLHP!sLH!#8ei!sL$!#C9e!x>%42G8pB0144!sRE52G!y>%5!sRE62G!y<%6!sR?!{I%73Had!sS$7i483Hgz!s3$8i492H!{T%9i4:3Hpb!s3$:i4;2H!s2%;i4<2GA!s2$<i4=2GC!s2$=i4>2E!|t$4>i4?3P1!~v$4?i4@3P2!tk%@i4A3HR!sM%Ai4B3HDI!s3$Bi4C1h!s1$Ci4D1!s|%Di4E1N!s1$Ei4F1E!s1$Fi4G1!sj%Gi4H1!u%%Hi4I3beg!s3$Ii4J1Y!s1$JpB012Hi4K2m!vm%Ki4L4regs!s4$Lo").
Qed.

(** +0x76c (back from the first trip's crc32_z call with a0 = the crc): adler := a0, gzindex += copy (s4), s3 :=
    state, _tr_flush_bits (ra := +0x78c) *)
Lemma t1_crcretp : forall regs m1 m Y v c,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> getr regs 20 = zw c -> 0 <= v < 2 ^ 64 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x76c)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) M s6p_rom)
    /\ DI m1 M (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) (ds_gzindex Y + c)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ getr R 10 = zw S /\ getr R 19 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x78c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 19]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v c HDI HRG P10 P20 Hv Hc Hgz.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  zs_cell Zs (@zsl_adler) Z96. zs_cell Zs (@zsl_state) Z56. apartF 1%nat 6%nat A16.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat); (20, EVar 37%nat)]
    100%nat (@nil bool) [RVal (EVar 38); RVal (EVar 32)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 16)] [v; c; ds_gzindex Y].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
  (fr_weak Hfr).
Qed.

(* ===== the two inlined flush_pending copies: the first trip's (+0x78c, state in s3) and the loop's (+0x874, state in
   s4); zlib 1.4 (                  , plain listing                     , deflate+0x194 / deflate+0x27c): `ld s5,40(sX)` (pending),
   `lwu a1,32(s1)` (avail_out), `bltu s5,a1` (pending < avail_out keeps s5), else s5 := avail_out; the length lives in
   s5 and a2 only, as Defl6x_2np.nfc_blk (1.3.1: the state in s2, the length in s6 / s8 and s3) ===== *)

Local Ltac fc_fin R Hms HRG HR Hfr :=
  exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
  split; [reg1 HR Hfr|];
  split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr]|];
  split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].

(** +0x78c (s3 = state): a0 := strm, len := MIN(pending, avail_out) in s5; len = 0 -> +0x7fc; else
    memcpy(next_out, pending_out, len) (ra := +0x7b4) *)
Lemma fc1_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 19 = zw S ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x78c)) : word) m s6p_rom)
                       (mkst R (fpa_pc X ((waddr! (AddrP.f_deflate + 0x7fc)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 19 = zw S
    /\ (fp_len X = 0 -> getr R 10 = zw strm)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 21 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x7b4)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 21]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X HDI HRG P19 Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpa_pc.
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat)] 30%nat
        [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fc_fin R Hms HRG HR Hfr.
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat)] 30%nat
        [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat)] 30%nat
        [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fc_fin R Hms HRG HR Hfr.
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat)] 30%nat
        [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fc_fin R Hms HRG HR Hfr.
Qed.

(** +0x874 (s4 = state): the same, len = 0 -> +0x8e4; else memcpy (ra := +0x89c) *)
Lemma fc2_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 20 = zw S ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x874)) : word) m s6p_rom)
                       (mkst R (fpa_pc X ((waddr! (AddrP.f_deflate + 0x8e4)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 20 = zw S
    /\ (fp_len X = 0 -> getr R 10 = zw strm)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 21 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x89c)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 21]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X HDI HRG P20 Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpa_pc.
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat)] 30%nat
        [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fc_fin R Hms HRG HR Hfr.
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat)] 30%nat
        [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat)] 30%nat
        [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fc_fin R Hms HRG HR Hfr.
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat)] 30%nat
        [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fc_fin R Hms HRG HR Hfr.
Qed.

Local Ltac fd_fin R Hms HRG HR Hfr :=
  rewrite ?le_bytes_sx32 in Hms;
  exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr | fr_weak Hfr].

(** +0x7b4 (back from memcpy; s3 = state, s5 = len): next_out / avail_out / total_out / pending_out / pending,
    pending_out := pending_buf when pending is left 0, +0x7fc (1.4: the reads are pending_out, next_out, avail_out,
    total_out, pending, and pending_buf last) *)
Lemma fd1_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 19 = zw S -> getr regs 21 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x7b4)) : word) M0 s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x7fc)) : word) (fp_tower S p zp M0 X len) s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 M0 X len HDI HRG Q19 Q21 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  apartF 1%nat 6%nat A16.
  unfold fp_tower.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat); (21, EVar 36%nat)] 30%nat [false]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fd_fin R Hms HRG HR Hfr.
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat); (21, EVar 36%nat)] 30%nat [true]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fd_fin R Hms HRG HR Hfr.
Qed.

(** +0x89c (back from the loop flush's memcpy; s4 = state, s5 = len): the same, +0x8e4 *)
Lemma fd2_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 20 = zw S -> getr regs 21 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x89c)) : word) M0 s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x8e4)) : word) (fp_tower S p zp M0 X len) s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 M0 X len HDI HRG Q20 Q21 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  apartF 1%nat 6%nat A16.
  unfold fp_tower.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat); (21, EVar 36%nat)] 30%nat [false]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fd_fin R Hms HRG HR Hfr.
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat); (21, EVar 36%nat)] 30%nat [true]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fd_fin R Hms HRG HR Hfr.
Qed.

(** the registers each inlined flush may change: _tr_flush_bits' and memcpy's clobbers, ra and its length register s5
    (zlib 1.4: the same set for both copies) *)
Definition FL1_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 21; 28; 29; 30; 31]%bv.
Definition FL2_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 21; 28; 29; 30; 31]%bv.

(** the first trip's inlined flush_pending from _tr_flush_bits' entry (ra = +0x78c, a0 = s3 = state) to +0x7fc, against
    the model's flush_pending (Defl6x_2np.nm_flushp's proof) *)
Lemma fl1p : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw S -> getr regs 19 = zw S ->
  getr regs 1 = ((waddr! (AddrP.f_deflate + 0x78c)) : word) -> fp_pre6 X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_flush_bits) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x7fc)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r FL1_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X HDI HRG A10 A19 A1 (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH regs m1 m X ((waddr! (AddrP.f_deflate + 0x78c)) : word) HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) A10 A1) as (R2 & M2 & Hms2 & HDI2 & Hfr2 & Hag2).
  set (X1 := tr_flush_bits X) in *.
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R2) by (hregs_via HRG Hfr2).
  assert (B19 : getr R2 19 = zw S) by (rewrite (Hfr2 19%bv eq_refl); exact A19).
  pose proof (fp_len_eq X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  destruct (fc1_blk R2 m1 M2 X1 HDI2 HRG2 B19 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & HRG3 & C19 & Hz3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - exists R3, M2. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|].
    intros r Hr. frx Hfr3. frx Hfr2. reflexivity.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B21 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R3 m1 M2 X1 n ((waddr! (AddrP.f_deflate + 0x7b4)) : word) HDI2
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) B1 B10 B11 B12) as (R4 & Hms4 & D10 & Hfr4).
    set (M3 := wbytes M2 _ _) in Hms4.
    assert (HDI3 : DI M3 M3 X1).
    { subst M3. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 _ HDI2). rewrite fbytes_length. lia. }
    assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R4) by (hregs_via HRG3 Hfr4).
    destruct (fd1_blk R4 M3 M3 X1 (Z.of_nat n) HDI3 HRG4 ltac:(rewrite (Hfr4 19%bv eq_refl); exact C19)
                ltac:(rewrite (Hfr4 21%bv eq_refl); exact B21)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & Hfr5).
    assert (HDI5 : DI m1 (fp_tower S p zp M3 X1 (Z.of_nat n)) (fp_tail X1 (Z.of_nat n))).
    { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
      cbv zeta in HD6. subst M3. unfold fp_tower. cbv zeta. exact HD6. }
    exists R5, (fp_tower S p zp M3 X1 (Z.of_nat n)).
    split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. reflexivity.
Qed.

(** the loop's inlined flush_pending from _tr_flush_bits' entry (ra = +0x874, a0 = s4 = state) to +0x8e4 *)
Lemma fl2p : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw S -> getr regs 20 = zw S ->
  getr regs 1 = ((waddr! (AddrP.f_deflate + 0x874)) : word) -> fp_pre6 X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_flush_bits) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x8e4)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r FL2_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X HDI HRG A10 A20 A1 (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH regs m1 m X ((waddr! (AddrP.f_deflate + 0x874)) : word) HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) A10 A1) as (R2 & M2 & Hms2 & HDI2 & Hfr2 & Hag2).
  set (X1 := tr_flush_bits X) in *.
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R2) by (hregs_via HRG Hfr2).
  assert (B20 : getr R2 20 = zw S) by (rewrite (Hfr2 20%bv eq_refl); exact A20).
  pose proof (fp_len_eq X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  destruct (fc2_blk R2 m1 M2 X1 HDI2 HRG2 B20 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & HRG3 & C20 & Hz3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - exists R3, M2. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|].
    intros r Hr. frx Hfr3. frx Hfr2. reflexivity.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B21 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R3 m1 M2 X1 n ((waddr! (AddrP.f_deflate + 0x89c)) : word) HDI2
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) B1 B10 B11 B12) as (R4 & Hms4 & D10 & Hfr4).
    set (M3 := wbytes M2 _ _) in Hms4.
    assert (HDI3 : DI M3 M3 X1).
    { subst M3. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 _ HDI2). rewrite fbytes_length. lia. }
    assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R4) by (hregs_via HRG3 Hfr4).
    destruct (fd2_blk R4 M3 M3 X1 (Z.of_nat n) HDI3 HRG4 ltac:(rewrite (Hfr4 20%bv eq_refl); exact C20)
                ltac:(rewrite (Hfr4 21%bv eq_refl); exact B21)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & Hfr5).
    assert (HDI5 : DI m1 (fp_tower S p zp M3 X1 (Z.of_nat n)) (fp_tail X1 (Z.of_nat n))).
    { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
      cbv zeta in HD6. subst M3. unfold fp_tower. cbv zeta. exact HD6. }
    exists R5, (fp_tower S p zp M3 X1 (Z.of_nat n)).
    split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. reflexivity.
Qed.

(** +0x824 (after the first trip's flush; s5 = left, s7 = the copy) and +0x92c (after a loop trip's flush; s5 = left,
    s6 = the copy): pending output left -> +0xdf8; else left -= copy (s5, s2), s6 := pending_buf_size; more than a buffer
    left -> the loop body at +0x848 (the first time s7 := 0xffffffff); else the final copy's prologue at +0x948 *)
Definition fret_pc (Y : deflate_state) (lft : Z) : word :=
  if negb (ds_pending Y =? 0) then ((waddr! (AddrP.f_deflate + 0xd98)) : word)
  else if ds_pending_buf_size Y <? lft then ((waddr! (AddrP.f_deflate + 0x810)) : word)
  else ((waddr! (AddrP.f_deflate + 0x8f8)) : word).

Lemma t1_fretp : forall regs m1 m Y c lft,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 20 = zw c -> getr regs 18 = zw lft ->
  0 <= c < lft -> lft < 2 ^ 16 -> 0 <= ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x7fc)) : word) m s6p_rom) (mkst R (fret_pc Y (lft - c)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (ds_pending Y = 0 -> getr R 18 = zw (lft - c) /\ getr R 19 = zw (ds_pending_buf_size Y))
    /\ (forall r : reg, reg_in r [10; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y c lft HDI HRG P20 P18 Hc Hl Hp Hpb.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40. pose proof (fields_nth DPImg.psegs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  unfold fret_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz]; cbn [negb].
  - rewrite Hz in C40.
    destruct (Z.ltb_spec (ds_pending_buf_size Y) (lft - c)) as [Lt|Ge].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (18, EVar 37%nat)]
        100%nat [false; false] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; (reg1 HR Hfr)|].
      (fr_weak Hfr).
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (18, EVar 37%nat)]
        100%nat [false; true] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; (reg1 HR Hfr)|].
      (fr_weak Hfr).
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (18, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)] [c; lft; ds_pending Y].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.

Lemma lp_fretp : forall regs m1 m Y c lft,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 19 = zw c -> getr regs 18 = zw lft ->
  0 <= c < lft -> lft < 2 ^ 16 -> 0 <= ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x8e4)) : word) m s6p_rom) (mkst R (fret_pc Y (lft - c)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (ds_pending Y = 0 -> getr R 18 = zw (lft - c) /\ getr R 19 = zw (ds_pending_buf_size Y))
    /\ (forall r : reg, reg_in r [10; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y c lft HDI HRG P19 P18 Hc Hl Hp Hpb.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40. pose proof (fields_nth DPImg.psegs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  unfold fret_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz]; cbn [negb].
  - rewrite Hz in C40.
    destruct (Z.ltb_spec (ds_pending_buf_size Y) (lft - c)) as [Lt|Ge].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat); (18, EVar 37%nat)]
        100%nat [false; true] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; repeat split; (reg1 HR Hfr)|].
      (fr_weak Hfr).
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat); (18, EVar 37%nat)]
        100%nat [false; false] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; repeat split; (reg1 HR Hfr)|].
      (fr_weak Hfr).
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat); (18, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)] [c; lft; ds_pending Y].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.

(** +0x810, the loop body (pending = 0; zlib 1.4: s3 = pending_buf_size = the copy): memcpy(pending_buf, extra +
    gzindex, s3) (ra := +0x82c). 1.3.1 masked s6 with s7 = 0xffffffff into s3 *)
Lemma lp_copyp : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 19 = zw (ds_pending_buf_size Y) ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  ds_pending Y = 0 -> 0 <= ds_gzindex Y < 2 ^ 16 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x810)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x82c)) : word) /\ getr R 10 = zw (PB + ds_pending Y)
    /\ getr R 11 = zw (E + ds_gzindex Y) /\ getr R 12 = zw (ds_pending_buf_size Y)
    /\ getr R 19 = zw (ds_pending_buf_size Y)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y G E N C h l HDI HRG P19 EG GC GA EX Hp0 Hgz Hpb.
  gz_ext_cells GC GA HDI m1 m Y G h CE RE CL.
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  assert (Hland : Z.land (ds_pending_buf_size Y) (2 ^ 32 - 1) = ds_pending_buf_size Y)
    by (change (2 ^ 32 - 1) with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth DPImg.psegs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6p_pending_buf C16.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)]
    100%nat (@nil bool) [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 16); (39%nat, 2 ^ 64); (40%nat, 2 ^ 63)]
    [ds_pending_buf_size Y; G; ds_gzindex Y; E; PB].
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  repeat (split; [(reg1 HR Hfr)|]). (fr_weak Hfr).
Qed.

(** +0x82c (back from the loop's memcpy; s3 = the copy): pending := pending_buf_size; HCRC_UPDATE(0)'s crc32_z call
    (ra := +0x854); else gzindex += copy, s4 := state, _tr_flush_bits (ra := +0x874) *)
Definition lpa_pc (h : gz_header) : word :=
  if negb (gzh_hcrc h =? 0) then ((waddr! AddrP.f_crc32_z) : word) else ((waddr! AddrP.f__tr_flush_bits) : word).

Lemma lp_ap : forall regs m1 m Y c G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 19 = zw c ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 < ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 -> 0 <= ds_gzindex Y < 2 ^ 16 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x82c)) : word) m s6p_rom) (mkst R (lpa_pc h) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (gzh_hcrc h <> 0 ->
        DI m1 M (set_pending Y (ds_pending_buf_size Y))
        /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x854)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + 0) /\ getr R 12 = zw (ds_pending_buf_size Y - 0))
    /\ (gzh_hcrc h = 0 ->
        DI m1 M (set_gzindex (set_pending Y (ds_pending_buf_size Y)) (ds_gzindex Y + c))
        /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x874)) : word) /\ getr R 10 = zw S /\ getr R 20 = zw S)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 20]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y c G E N C h HDI HRG P19 EG GC GA Hpb Hc Hgz Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth DPImg.psegs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  pose proof (fields_nth DPImg.psegs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96. zs_cell Zs (@zsl_state) Z56.
  apartF 1%nat 6%nat A16.
  unfold lpa_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)] 100%nat
      [true] [RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 39); RVal (EVar 32)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 31); (39%nat, 2 ^ 16)]
      [c; G; ds_pending_buf_size Y; ds_gzindex Y].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; exfalso; exact (Hc' H0)|].
    split; [intros _; split; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]|];
            repeat split; (reg1 HR Hfr)|].
    (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc'; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)] 100%nat
      [false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63)]
      [c; G; ds_pending_buf_size Y; hc32; cs_adler (ds_strm Y); PB].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; split; [eapply DI_st_pending; [exact HDI | reflexivity]|]; repeat split; (reg1 HR Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.

(** +0x854 (back from the loop's crc32_z call with a0 = the crc): adler := a0, gzindex += copy (s3), s4 := state,
    _tr_flush_bits (ra := +0x874) *)
Lemma lp_crcretp : forall regs m1 m Y v c,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> getr regs 19 = zw c -> 0 <= v < 2 ^ 64 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x854)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) M s6p_rom)
    /\ DI m1 M (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) (ds_gzindex Y + c)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ getr R 10 = zw S /\ getr R 20 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x874)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 20]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v c HDI HRG P10 P19 Hv Hc Hgz.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  zs_cell Zs (@zsl_adler) Z96. zs_cell Zs (@zsl_state) Z56. apartF 1%nat 6%nat A16.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat); (19, EVar 37%nat)]
    100%nat (@nil bool) [RVal (EVar 38); RVal (EVar 32)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 16)] [v; c; ds_gzindex Y].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
  (fr_weak Hfr).
Qed.

(** +0x8f8 (after a trip, pending = 0): a2 := gzindex, a1 := extra, beg := 0 (zlib 1.4: s3), on to the final copy at
    +0x908 *)
Lemma fin_a0p : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> 0 <= ds_gzindex Y < 2 ^ 16 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x8f8)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x908)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 11 = zw E /\ getr R 12 = zw (ds_gzindex Y) /\ getr R 19 = zw 0
    /\ (forall r : reg, reg_in r [10; 11; 12; 19]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y G E N C h l HDI HRG EG GC GA EX Hgz.
  gz_ext_cells GC GA HDI m1 m Y G h CE RE CL.
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth DPImg.psegs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
    (@nil bool) [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
    [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 16); (38%nat, 2 ^ 64)] [G; ds_gzindex Y; E].
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  repeat (split; [(reg1 HR Hfr)|]). (fr_weak Hfr).
Qed.

(** +0x908, the final copy (a1 = extra, a2 = gzindex, s2 = left, s3 = beg = pending): memcpy(pending_buf + beg,
    extra + gzindex, left) (ra := +0x91c) *)
Lemma fin_ap : forall regs m1 m Y beg lft E,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 11 = zw E -> getr regs 12 = zw (ds_gzindex Y) -> getr regs 19 = zw beg ->
  getr regs 18 = zw lft ->
  0 <= beg < 2 ^ 31 -> 0 <= lft < 2 ^ 16 -> 0 <= ds_gzindex Y < 2 ^ 16 -> 0 <= E < 2 ^ 64 -> E + ds_gzindex Y < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x908)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x91c)) : word) /\ getr R 10 = zw (PB + beg)
    /\ getr R 11 = zw (E + ds_gzindex Y) /\ getr R 12 = zw lft
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg lft E HDI HRG P11 P12 P19 P18 Hb Hl Hgz HE HEg.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending_buf C16.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
        (19, EVar 38%nat); (18, EVar 39%nat)] 100%nat
    (@nil bool) [RVal (EVar 40)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31); (39%nat, 2 ^ 16); (40%nat, 2 ^ 63)]
    [E; ds_gzindex Y; beg; lft; PB].
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  repeat (split; [(reg1 HR Hfr)|]). (fr_weak Hfr).
Qed.

(** +0x91c (back from the final memcpy; s2 = left, s3 = beg): pending += left (s2 := it), a0 := strm;
    HCRC_UPDATE(beg)'s crc32_z call (ra := +0x950); else gzindex := 0, status := NAME_STATE, +0x968 *)
Definition finb_pc (h : gz_header) (Y : deflate_state) (beg lft : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) then ((waddr! AddrP.f_crc32_z) : word)
  else ((waddr! (AddrP.f_deflate + 0x968)) : word).

Lemma fin_bp : forall regs m1 m Y beg lft G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 18 = zw lft -> getr regs 19 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y + lft < 2 ^ 31 -> 0 <= lft -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x91c)) : word) m s6p_rom) (mkst R (finb_pc h Y beg lft) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) = true ->
        DI m1 M (set_pending Y (ds_pending Y + lft))
        /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x950)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y + lft - beg))
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) = false ->
        DI m1 M (set_status (set_gzindex (set_pending Y (ds_pending Y + lft)) 0) NAME_STATE) /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 18]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  ltac2:(KReplay.run1z (kr_t_Defl6x_3p ()) [] "#;uKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1CQ!s%1g005lg007DS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg008MS1Eg009\S1Ff9f8f7O<g00:lS1G!s],5flush!s[$f;O5g00<7S1H!u/%<QS1If<g00=RS1JQ!v9$>5S1K!v#$1Q!u{%LO1S1MO1S1Ng00>SS1Og00>oS1PQ15Q1NO2dO3O2g00?RS1Qf7O1O3Q!t4$Q1If=Q!t&$Q1K!sz$L!v@%RQ1OQ!sh&R!sh&Q1Qf9!sc+Cg00@VS1Sf;O1f8O3g00B0S1Tf>!ug%f6f5O6g00C@S1U!vJ:f:!sS'O:g00DPS1Vg00DkS1Wg00EGS1Xf!x=$YQ1Wf=g04:VS1Zf>O1O2!uL$GIS1[g00LNS1\Q1Zf?O1f=!sA%eS1]Q!vO&!yP&^!u`'!s%+!s?&_O1S1`O1S1aO1S1bO2S1cO2Q1WQ1Xf>O2S1dQ1V!s6%g00I]S1eg00K6S1ffA!sk%gO2Q1[Q1gQ1]Q!t:&!zV$hO2S1iO2O2f5Q1TfDf?f>f=f<f;O6!s}$[Q1Xf@O2!t2'\f@!u1'!s%+!|1$jO1S1kO1S1l!tC%mO2Q1i!s`&!wa&LkS1n!sh&!|6$oO2Q1XO3Q!w#$MKS1pg00NMS1qfEf@g00OTS1rQ!s%'g00P3S1s!t1%tO1S1uO1S1vQ1ng00PRS1wf<O1!u_-!}<$xO2S1yO2O5!t]$VQ!x7$QgQ1cO1S1zQ!s]%!vF&!si&cO2!u5&pQ1qfE!ut&!u&$!ta,Q1vO1S1{O1S1|O1S1}O1S1~g00RDS20!s}$!tD,Q1XQ!s;&!t:$!s2%!vG$!t:7KQ!vr$2!sT$!u[&SYS22!s\%!uH,!s\3!wc+!ya+23O1S24O1S25O1S26O2Q1~f?!tk1f?!tf$f?!ta<x!tY$g00TlS27!uU77!uU-7!tw,!uU9lO1S28!tZ%>!sp,dQ1[f>!v6?!uX+_O1S29O1S2:O1S2;O1S2<!sw%=!sw,YQ1[f=!swE1!#76%!vR%=!w>-VFS2>!w>3!uk%zQ!s@%!uk&>!yV1g00W[S2?g00XiS2@f<O1f?g00Z?S2A!vB+!~_2!s%8aO1S2B!tn'!s$/S2CO1S2DO2fEO4!tD%Z]S2Eg00[kS2F!tD$>fEO3Q!s;$]@S2G!s;$=fEO3O2!s$Gg00^XS2HQ1>Q1>Q2HQ1B!s%$Vg00_2S2IQ1qg00`5S2Jp,2fxfIQ1JQ1<!zT42!uJ'2!uY12Q1`!uM/K!ub7LQ1OO3S2MfGg00a6S2NO5Q!tA'1g04<1S2Of?fFfEfDO4f0Q2NO5O3!wy$!#;491O5S2P!sH$Hg00cWS2Qg00d7S2Rg00dUS2Sg00e3S2TQ2>f?O1Q1XO2O1g00ePS2U!yf$Q1ZfFO1fD!vR%S2Vg00emS2W!tM&!#=FFQ1EQ1FfIf1g00fMS2XfG!t&&GO1fEO2S2YO2S2ZO<!u$%!#<%%2!#<%,3O1!vG&[O2!wN4!w9/!s5$!w2%S2\!w53]!sl&^O3S2_!t=<j!t=+`O2S2aQ1QQ1eQ1ffG!sr&3!sb<1!#9>$2b!sj+cO2S2d!sj$\g00giS2ep,1pO1fFO2!#>n0!sp-!#59$f!sk&gO2S2hQ1Qg00i6S2iQ2Y!se'!{;'!#BQ$!th&2QQ!wv$iSS2j!wvZ4=HS2kg00j3S2lQ2Z!y<$g04>cS2mO2O<!u0&!vA$g01NDS2n!uR%O1S2oO3S2p!tg,6Q15O1S2q!to%g00kOS2rf0g00lVS2sQ2qQ2[Q!s/&`!s/'c!s/'g!s/&!vC&N!v;&tg00m6S2uQ2q!v/$!s$$S2vO3S2wO2Q2jO3S2x!w-,3f1O2S2yQ1IfKf1O2O3!ts%i201rpB1120!vu'i211MpB0121O2i221R!s3$2O2f0!#??%BO!#??,CQ!#>r4Q1nfCQ!#>e-!#7^%HfC!#7?$Q1w!}>%!#7:4!s@%O!#=j&?!#=j5H!tG&!t/$~Q20!sX$!#=E3?!#=E,?!#=E5!sm&!#==+Q22!td3!sO0!#<k%B!#<k1!v-$[fB!t/&S2z!ty5!#<n$Q27!ty77!ty-7!tP,!ty6!#<a%A!tP2A!tP%A!tP+{!sa5!#<K%@!sa2@!sa%@!v<<!#<;'!#6:'!#<67!u8,>!wz22?Q2@f?O1fBQ!#<#$?O1Q2DO2fHO4!sH$EQ2F!sH$AfHO3!s6$G!s6$@fH!#;'J!t\'\fD!zQ:D!zQ7IfD!zQ,@!zQ<@!zQ-@!zQ6I!tG&!zQ,@!zQ7@!zQ-@!zQ6!sm&!zQ1@!zQ6!sO'!zQ&C!xD2C!xD%C!t/;!zN-!tv67!tv-7!tM,!tv6!zN&!{x&!{_/!sH'!z5&!zp&!zW/!sH'!yw0@!yw<!ta,>!wH2!yw%@O1fC!yw&@!yw'I!yw/@O1fBfI!yw+@!z/$I!ywIQ!#Au6Q2IQ1q!#@P'MQ2MfKQ!#@d0Q2OfCfJfIfH!#@_1!#@C&Q2QQ2RQ2SQ!#@/$CO!#@/&Q2U!vE$Q1ZfJO1fH!tZ%S2|Q!#?}VMf1Q2XfK!sx&KO1fIO2S2}O2S2~!#?x$!#>g-!#>J-K!#>J4!#=}&Q!#=x'J!#=x/2hQ1QQ2iQ2}!s@'!vl'!#=S3|Q!#=NV!uG$kQ2lQ2~!vQ$Q!#=?%!#<v,2qQ!#;R'!#;I$O!#;I-!#;D0!#;?&!#;:-WQ1\fF!#3Z9G!#3Z6LfG!#3Z+C!#3Z;C!#3Z,C!#3Z5LQ1\!t/+~Q20!sX$!#3Z3C!#3Z,C!#3Z5!sm&!#3Z0C!#3Z5!sO'!#3Z%F!#3Z1F!t4$fF!#9[&30!ty5!#3]+!ty67!ty-7!tP,!ty6!#3]%E!tP2E!tP%E!tP+1!sa5!#3v%D!sa2D!sa%D!v<<!#44/C!#44;!u8,>!wz2!#44$CO1fF!#44%C!#44&L!#44-CO1fEfL!#44'CO1fDfL!#44I1!z:-H!z:7MfH!z:,D!z:<D!z:-D!z:6MQ1\!t/+!z:$D!z:7D!z:-D!z:6!sm&!z:1D!z:6!sO'!z:&G!x,2G!x,%G!t/;!z7-!tv67!tv-7!tM,!tv6!z7&!{a&!{H/!sH'!yv&!zY&!z@/!sH'!y`0D!y`<!ta,>!wH2!y`%DO1fG!y`&D!y`'M!y`/DO1fFfM!y`+D!yp$M!y`G!#:lFQQ2MfO!#:l5GfNfMfL!#:lIG!#:l/M!#9r%NO1fL!tZ%S32!#:lWQ!#:l$O!sx&OO1fMO2S33O2S34!#:l@O!#:lFN!#:l833!s@'!vl'!#:l232!#:lWQ!#:l'34!#:lLS!#:lP!#3C&J!#3C6PfK!#3C+G!#3C;G!#3C,G!#3C5PQ1\fK!#3C-G!#3C6G!#3C,G!#3C5!sm&!#3C0G!#3C5!sO'!#3C%J!#3C1J!t4$fJ!#9,'!sa5!#3F,!ty67!ty-7!tP,!ty6!#3F%I!tP2I!tP%I!tP+6!sa5!#3_%H!sa2H!sa%H!v<<!#3u/G!#3u;!u8,>!wz2!#3u$GO1fJ!#3u%G!#3u&P!#3u-GO1fIfP!#3u'GO1fHfP!#3uG!u++QfL!yx,H!yx<H!yx-H!yx6QQ1\fL!yx/H!yx7H!yx-H!yx6!sm&!yx1H!yx6!sO'!yx&K!wk2K!wk%K!t/;!yu-!tv67!tv-7!tM,!tv6!yu&!{G&3!to6!y\&!z?&!y~/!sH'!yF0H!yF<!ta,>!wH2!yF%HO1fK!yF&H!yF'Q!yF/HO1fJfQ!yF+H!yV$Q!yFE!#:;FUQ2MfS!#:;5KfRfQfP!#:;IK!#:;/Q!#9A%RO1fP!tZ%S37!#:;WU!#:;$S!sx&SO1fQO2S38O2S39!#:;@S!#:;FR!#:;98!s@'!vl'!#:;37!#:;WU!#:;+9!#:;LW!#:;P!zg$SfN!#3%+J!#3%;K!#3%,K!#3%5TQ1\fO!#3%-K!#3%6K!#3%,K!#3%5!sm&!#3%0K!#3%5!sO'!#3%%N!#3%1N!t4$fN!#8Q':!ty5!#3++!ty67!ty-7!tP,!ty6!#3+%M!tP2M!tP%M!tP+;!sa5!#3E%L!sa2L!sa%L!v<<!#3[/K!#3[;!u8,>!wz2!#3[$KO1fN!#3[%K!#3[&T!#3[-KO1fMfT!#3['KO1fLfT!#3[E1!yU1L!yU-L!yU6UQ1\fP!yU/L!yU7L!yU-L!yU6!sm&!yU1L!yU6!sO'!yU&O!wH2O!wH%O!t/;!yR-!tv67!tv-7!tM,!tv6!yR&!z|&!zc/!sH'!y9&!yt&!y[/!sH'!x{0L!x{<!ta,>!wH2!x{%LO1fO!x{&L!x{'U!x{/LO1fNfU!x{+L!y3$U!x{C!#9VFYQ2MfW!#9V5OfVfUfT!#9VIO!#9V/U!#8\%VO1fT!tZ%S3<!#9VWY!#9V$W!sx&WO1fUO2S3=O2S3>!#9V@W!#9VFV!#9V9=!s@'!vl'!#9V3<!#9VWY!#9V+>!#9VL[!#9VP!~^-N!~^-N!~^6XQ1\fS!~^/O!~^7O!~^-O!~^6!sm&!~^1O!~^6!sO'!~^&R!~^2R!t4$fR!#7c'?!ty5!~a,!ty67!ty-7!tP,!ty6!~a&Q!tP2Q!tP%Q!tP+@!sa5!~z&P!sa2P!sa%P!v<<!#38/O!#38;!u8,!sL&!#381OO1fR!#38%O!#38&X!#38-OO1fQfX!#38'OO1fPfX!#38C!u$+YQ1\fT!y,/P!y,7P!y,-P!y,6!sm&!y,1P!y,6!sO'!y,&S!vx2S!vx%S!t/;!y&-!tv67!tv-7!tM,!tv6!y&&!zT&!z;/!sH'!xi&!yL&!y3/!sH'!xS0P!xS<!ta,!sL&!xS2PO1fS!xS&P!xS'Y!xS/PO1fRfY!xS+P!xc$Y!xSA!#8cF]Q2Mf[!#8c5SfZfYfX!#8cIS!#8c/Y!#7i%ZO1fX!tZ%S3A!#8cW]!#8c$[!sx&[O1fYO2S3BO2S3C!#8c@[!#8cFZ!#8c9B!s@'!vl'!#8c3A!#8cW]!#8c+C!#8cL_!#K;U[Q1\fV!~6/R!~67S!~6-S!~66\Q1\fW!~62S!~66!sO'!~6&V!~62V!~6%V!#6k'D!sa4!~9-S!~97!ty,7!tP,!ty6!~9&U!tP2U!tP%U!tP+E!sa5!~R&T!sa2T!sa%T!v<<!~h0S!~h<!u8,!sL&!~h2SO1fV!~h&S!~h'\!~h/SO1fUf\!~h+SO1fTf\!~hB!vg00fT!xb-T!xb6]Q1\fX!xb2T!xb6!sO'!xb&W!vU2W!vU%W!t/;!x_-T!x_7!tv,7!tM,!tv6!x_&!z1&!yp/!sH'!xF&!y%&!xh/!sH'!x00T!x0<!ta,!sL&!x02TO1fW!x0&T!x0']!x0/TO1fVf]!x0+T!x@$]!x0?!#7pFaQ2Mf_!#7p5Wf^f]f\!#7pIW!#7p/]!#6v%^O1f\!tZ%S3F!#7pWa!#7p$_!sx&_O1f]O2S3GO2S3H!#7p@_!#7pF^!#7p9G!s@'!vl'!#7p3F!#7pWa!#7p+H!#7pLc!#IUV!}k$V!}k-V!}k6`Q1\f[!}k2W!}k6!sO'!}k&Z!}k2Z!}k%Z!#5}'I!sa4!}n-W!}n7W!}n-W!}n6!tP'!}n&Y!tP2Y!tP%Y!tP+J!sa5!~/&X!sa2X!sa%X!v<<!~E0W!~E<!u8,!sL&!~E2WO1fZ!~E&W!~E'`!~E/WO1fYf`!~E+WO1fXf`!~E@!t|+aQ1\f\!x:2X!x:6!sO'!x:&[!v,2[!v,%[!v,4!s^&!x7-X!x77X!x7-X!x76!tM'!x7&!ya&!yH/!sH'!wv&!xY&!x@/!sH'!w`0X!w`<!ta,!sL&!w`2XO1f[!w`&X!w`'a!w`/XO1fZfa!w`+X!wp$a!w`=!#6}FeQ2Mfc!#6}5[fbfaf`!#6}I[!#6}/a!#6'%bO1f`!tZ%S3K!#6}We!#6}$c!sx&cO1faO2S3LO2S3M!#6}@c!#6}Fb!#6}9L!s@'!vl'!#6}3K!#6}We!#6}+M!#6}Lg!#GoUcQ1\f^!}C2Z!}C6dQ1\f_!}C+^!}C2^!}C%^!#5,'N!sa4!}F-[!}F7[!}F-[!}F6!tP'!}F&]!tP2]!tP%]!tP+O!sa5!}_&\!sa2\!sa%\!#3P3!s^'!}u0[!}u<!u8,!sL&!}u2[O1f^!}u&[!}u'd!}u/[O1f]fd!}u+[O1f\fd!}u>!tz+eQ1\f`!wg+_!uZ2_!uZ%_!uZ4!s^&!wd-\!wd7\!wd-\!wd6!tM'!wd&!y6&!xu/!sH'<!x-0!wm/!sH'!w50\!w5<!ta,!sL&!w52\O1f_!w5&\!w5'e!w5/\O1f^fe!w5+\!wE$e!w5;!#6&FiQ2Mfg!#6&5_fffefd!#6&I_!#6&/e!#50%fO1fd!tZ%S3P!#6&Wi!#6&$g!sx&gO1feO2S3QO2S3R!#6&@g!#6&Ff!#6&9Q!s@'!vl'!#6&3P!#6&Wi!#6&+R!#6&Lk!#6&UgQ1\fb!|p+a!|p2b!|p%b!#4/'S!{@,hQ1\fc!|s/_!|s7_!|s-_!|s6!sm&!|s'!tP3a!tP%a!tP+T!sa5!}4&`!sa2`!sa%`!~}4!s^'!}J0_!}J<!u8,!sL&!}J2_O1fb!}J&_!}J'h!}J/_O1fafh!}J+_O1f`fh!}J<!u</c!u<%c!u<4iQ1\fd!wF/`!wF7`!wF-`!wF6!sm&!wF'b!#4q%S!sH5<!wh0!wO/!sH'!vo0`!vo<!ta,!sL&!vo2`O1fc!vo&`!vo'i!vo/`O1fbfi!vo+`!w#$i!vo9!#59FmQ2Mfk!#595cfjfifh!#59Ic!#59/i!#4?%jO1fh!tZ%S3U!#59Wm!#59$k!sx&kO1fiO2S3VO2S3W!#59@k!#59Fj!#599V!s@'!vl'!#593U!#59Wm!#59+W!#59Lo!#T<Wfe!|R%e!#3K'X!zz,lQ1\fg!|U/c!|U7c!|U-c!|U6!sm&!|U'e!|3&!t75!|U'd!#4\1d!tr%d!~F4!s^'!|k0c!|k<!tw,!sL&!|k2cO1ff!|k&c!|k'l!|k/cO1fefl!|k+cO1fdfl!|k:!tv+mQ1\fh!vg/d!vg7d!vg-d!vg6!sm&!vg'f!vE2f!vE%f!vE4!s^'<!wG<!sH'!vg0d!vg<!tw,!sL&!vg2dO1fg!vg&d!vg'm!vg/dO1fffm!vg+d!vw$m!vg7!#4RFqQ2Mfo!#4R5gfnfmfl!#4RIg!#4R/m!#3X%nO1fl!tZ%S3Y!#4RWq!#4R$o!sx&oO1fmO2S3ZO2S3[!#4R@o!#4RFn!#4R9Z!s@'!vl'!#4R3Y!#4RWq!#4R+[!#4RLs!#BeUoQ1\fj!|J/f!|J7g!|J-g!|J6pQ1\fk!|J+i!|J2i!|J%i!#5]'\!sa5!|M&h!sa2h!sa%h!},4!s^'!|c0g!|c<!u8,!sL&!|c2gO1fj!|c&g!|c'p!|c/gO1fifp!|c+gO1fhfp!|c8!v]2h!v]-h!v]6qQ1\fl!v]+j!uz2j!uz%j!uz4!s^'<!w=0!v|/!sH'!vD0h!vD<!tw,!sL&!vD2hO1fk!vD&h!vD'q!vD/hO1fjfq!vD+h!vT$q!vD5!#4#FuQ2Mfs!#4#5kfrfqfp!#4#Ik!#4#/q!#3,%rO1fp!tZ%S3]!#4#Wu!#4#$s!sx&sO1fqO2S3^O2S3_!#4#@s!#4#Fr!#4#9^!s@'!vl'!#4#3]!#4#Wu!#4#+_!#4#Lw!#niY7fj!|#-j!|#6tQ1\fo!|#+m!|#2m!|#%m!#3^'`!sa5!|&&l!sa2l!sa%l!|b4!s^'!|@0k!|@<k!|@-k!|@6kO1fn!|@&k!|@'t!|@/kO1fmft!|@+kO1flft!|@6!tr+uQ1\fp!v5+n!uR2n!uR%n!uR4!s^'<!vm0!vT/!sH'!ut0l!ut<l!ut-l!ut6lO1fo!ut&l!ut'u!ut/lO1fnfu!ut+l!v+$u!ut3!#34FyQ2Mfw!#345ofvfuft!#34Io!#34/u!~:&vO1ft!tZ%S3a!#34Wy!#34$w!sx&wO1fuO2S3bO2S3c!#34@w!#34Fv!#349b!s@'O!#34:a!#34Wy!#34+c!#34L{!#@5UwQ1\fr!{W+p!{W2q!{W%q!~f+d!{8,xQ1\fs!{Z+!sa3p!sa%p!|:4!s^'!{p0o!{p<o!{p-o!{p6oO1fr!{p&o!{p'x!{p/oO1fqfx!{p+oO1fpfx!{p4!u4/r!u4%r!u44yQ1\ft!ul+q!~H&d!sH5!uV0p!uV<p!uV-p!uV6pO1fs!uV&p!uV'y!uV/pO1frfy!uV+p!uf$y!uV1!~FG}Q2Mf{!~F6sfzfyfx!~FJs!~F0y!}L&zO1fx!tZ%S3e!~FX}!~F%{!sx&{O1fyO2S3fO2S3g!~FA{!~FGz!~F:f!s@'O!~F;e!~FX}!~F,g!~FLp+01@!#Y+Xt!{<%t!~,+h!zu,|Q1\fw!{?+t!{?&!sH6!{?0s!{?<s!{?-s!{?6sO1fv!{?&s!{?'|!{?/sO1fuf|!{?+sO1ftf|!{?2!tn+}Q1\fx!u8+u!#4?1u!us%u!~14!s^'!uN0t!uN<t!uN-t!uN6tO1fw!uN&t!uN'}!uN/tO1fvf}!uN+t!u^$}!uN/!}eFp+01BQ2M!x~$!}k6wf~f}f|!}kJw!}k0}!|q&~O1f|!t`%S3i!}kW!tt$!}n$!tv%!s~$!s1$O1f}O2S3jO2S3k!}t@!sV&!}wE~!}w:j!s@'O!}w;i!}wW!uS+!}z%k!}zPD!#=ET!va'fz!{L+w!{L2x!{L%x!{L3p+01AQ1\f{!{O2w!{O<w!{O-w!{O6wO1fz!{O&w!{O&!t5$!{R/wO1fy!s<%!{U'wO1!z|%A!{X0!u</y!u<%y!u<7BQ1\f|!u<2x!u<<x!u<-x!u<6xO1f{!u<&x!u<-B!u</xO1fz!s<%!u<'x!uO'B!u<,!}lJF!}l&D!}l6{p+01C!s~$!vj&!}uH{!}u/!vD'!|x&CO1!sq%!}~&l!}~[F!}~+D!t+,D!t+%BO2S3mO2S3n!~%DD!~%F!u/%!~+9m!sC-O!~/;l!~/[F!~/,n!~/PH!#='X{!{R%{!{R7EQ1\p!#8-$!{U0{!{U<{!{U-{!{U6{O1f~!{U&{!{U-E!{U/{O1f}!s<%!{U'{O1f|!s9&O!}i/!ty'F!ty&A!ty2|!ty<|!ty-|!ty6|!xt%@!t|&|!t|-F!t|/|O1f~!s<%!t|'|!u7'F!t|'!}QJJ!}Q&H!}Q5!tZ$p+01G!t#$!vS&!}TG!s`$!}W3F!|Q,G!u_%E!}W'o!}W[J!}W+H!t+,H!t+%FO2S3pO2S3q!}WDH!}WJG!}W:p!sC-!}W<o!}W[J!}W,q!}WPL!#<`XH!{@&!%an2~!{@;!x^&!{C'!xm+!{F1!s=&!t$&AQ27!sO'!{L'!%[/-!sT-B!sB%!{R&!s?-A!s?&O!#<?2!tc'A!tc1A!tc9A!st%D!tc,A!tc-J!tc2!sT&C!sB%!tc-A!t|-J!tc%!};JN!};&L!};9Dp+01K!s}$p!vD%!};KD!};3J!|5,K!t}%I!};'r!};[N!};+L!t+,L!t+%JO2S3sO2S3t!};DL!};JK!};:s!sC-!};<r!};[N!};,t!};PP!${dX!x/%C!{#1C!{#9!#?y%G!{#,D!{#-M!{#2!sT&!s2$M!{#/!s?&E!s?&O2O2f}Q!&6i;p+0!#>F%p!#8s1!%-/$!&;1%mVS3ug00mmS3v!s<%O2S3wg00nMS3x!s9%f1f0O4g00nmS3yO3S3zg010>S3{g011H!tR:O5S3|!#4]%Mf2O2f1!w1'i231w!w6$3i241o!s1$4Q1Vg012ZS3}!wo$!}}$IQ1XO3O1Q3{Q3|p!#;]$!vi'!%Gn&!s~'!sh%33S3~Q!wW%HQ1?Q!s4&O1S40!w/&GO1g013SS41!sE'f0O2S42O3!t9/1\g0145S43g014Uf!{m$!&#'&O2S44!uJ,51l!u?$5Q!tM-40!x0&GO1Q!t+1IQ!sd,!s_%!#4FMS!#4F%Q!#4F8!{E%p+01!s5$N!#4FLI!#4F2O!#3@+P!zD%N!#4F%45!#4FZS!#4F'Q!t+,Q!t+%OO2S46O2S47!#4FCQ!#4FIP!#4F846!sC-!#4F:45!#4FZS!#4F'47!#4FOU!#4FPCQ1CQ3z!yp%!}$&O!}$1!|{%!|v+Q!|q/L!|q4M!|q,J!|q5!{E3F!sN'!{E1M!{E4!{~8!s_5L!{~8g015c!wEF!w?$p+01Rp!yu&p!#=]$=O2S48!#Ai'!tJ'1yO2S49p+01Ig0174!s~>N!uN$!tr$p!#>6'Q2=!~o$7O1S4:Q48p+01Cg018FS4;Q1HQ3wQ!#6J&Q1XQ4:O4!s7,2=!s7$S4<O3g018`S4=!s[4oQ1oO4Q4<O3S4>Q!sH521!s}%!sH%?!sH76!sj/@!sH61x!sj/A!sj78!sj/B!sH7<!sH/C!sH,4<!s:&Dg019:S4EO2S4FO2S4GO2S4HO2S4IO2S4JO2S4KO2Q4;Q4>Q4K!s/$?Q4J!s/$@Q4I!s/$AQ4H!s/$BQ4G!s/$CQ4Fg019WQ4DQ4Eg01:1S4L!tM%O2!&1@&!s$'Q3u!th&3yO3eQ1Og01:KS4M!u@$ug01:gS4NO1Q3~Q4NO1g01;SS4OQ1Cf1O2S4Pg01<1S4Q!{>$g01<OS4Rg01=3S4S!s;'=^S4Tg01>=S4UQ4Ug01>]S4Vg01?=S4WQ!yE$?hS4X!s1%@KS4Y!vp$3O2S4Zg01@nS4[!yF%O2O3S4\g01AQS4]Q4\O4g01B8S4^O7g01BXQ!tK&Q4VO2S4_g01C:f0f2Q4LQ2QQ2WO2S4`!#58$g01Clf0f2O!%gN$dg01DX!tM$Xf1O3O4S4ai264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129!sr$!%dG$\f0!}A&bQ4b!~E$129f0p!#9U$i2:7__arith!so$:i2;;liafast_de!t;%;O@Q1OQ!wn'Q!wi/Q4PQ!wU,E7S4c!v',TQ!wF$Q4VQ4R!s=9WQ1CQ!w0%1XO2S4dg01E[S4eQ4ZO4Q4^O7S4fg01FBS4gQ4UO1!ssBdg01FdS4h!wp$!sh$O8Q4_Q4a!vl%!v`%!vW%!vO%S4i!tP$[Q1X!#?~$j!#Z@$Q1\f1!v_&k!#9;&!vb%S4l!ve&f|O2!v\%!vM%!vKGQ!vFX!y<$4Z!vO'mO2O3Q4hg01GKS4m!vj-^O2S4nQ1!~b$o!vg+pQ!vbI!t7%\!st&4:O2S4q!t:$Q!st+!vsC!tV$W!zA%!&#S'S4r!s;%Q4k!s~$!s<$!vv/!vs'x!vs3!s\%8Q43!&Qc$4s!sd&ef:OB!#Tb+RQ!#9m$49O5g01GnS4t!#9w%!%Tx$!wf&!wc2g01HUS4u!v2&!wm'!z%AQ4eQ!w>&nQ10Q1:O1O3S4v!w8+w!vC;!z+%!#;V%xf0!}6'<7!}6&!s7$<!#A@%!zK%n!u>0O2S4!#jL$Q4y!$7M'!sJ'!%Q_&!tk$LQ1Cf0O2!~u%f0!sM,M!#Wp&3g01I3!#<o%3HWF!#VE%W!#HM&g01JCS4z!sI$!#NK&!s5+!&WR,9O1S4{O2S4|O2S4}O2g01Kb!#?3B!&L2'ra!#>@$,2H!#C^$p!#?E'p!#H5/HO@Q1VQ4=!y3%!sR$!&J8,MO1S4~O1O1S50O2S51p,1SO!&\e$\p,1Sg01M7O2S52!sb$!#P\&!sw%51Q!&FM'!sZ&!s7+g01OJO2S53!s_-!vH%LO1S54g01PRS55!v?-!|T$56O2S57!u&0TQ!tm%8!#Gj'!t>,!s7&Q!s^%9!sU$!#G\+!u#28!uV,!uH%T!sG3!uH2!u5%!sL%!tc2U!tc$!t`2!tO%U!tO/!#MVI]!#MV%[!#MV8!xQ$Zp+01Yp+01X!#MVLS!#MV2Y!#LP+Z!#KT$!%E\&5:!#MVZ]!#MV'[!t+,[!t+%YO2S5;O2S5<!#MVC[!#MVI!%En95;!sC-O!#MV95:!#MVZ!%Et+5<!#MVO!%EwP!y|/V!y|$!zu3V!zu1!sQ%W!zO&!{#6W!{#7X!|d&=!{&8X!{&0!|0,=!t/8X!t/7Y!|0=Y!w_-!|-Ia!|-&_!|-9Wp+01^!wk$p+01\!|-MW!|-3]!{$,^!z+%!%=r&5>!|-[a!|-+_!t+,_!t+%]O2S5?O2S5@!|-D_!|-J!%>+95?!sC-!|-<>!|-[!%>2+5@!|-Pc!|-\Z!{[=Z!zR7\!zR=\!v',p!|]$!utSp+01`!wl%<!#a0$PoS5AQ1q!&dD9!&dA1!s%$25!xQ&!s$$S5!&g+3S5C!su7!s/$5BO1S5D!sW3E!tN9!sO5Fg01R0!u`=O6S5G!v,1Q56!us,O;!un%S9S5H!v[Pb!sk$g01TBS5!y&$`O1g01U\S5J!s5,W4S5K!s5&!{y&`O1O?!{u'Cg01XLS5L!sJ'5L!#Bl&3!sJ/YfS5M!sJ+M!sJ-HQ1CQ4z!sB'!#CT+!#{rPf!#4]%d!#4]8!zJ$c!uo,!#4]L\!#4]2b!#3W+c!~[%a!#4]&N!#4]Zf!#4]'d!t+,d!t+%bO2S5OO2S5P!#4]Cd!yq&!#4]Bc!#4]9O!sC-!#4];N!#4]Zf!#4]+P!#4]Oh!#4]O!~`%5CQ5EQ5FQ!|O:!x{%!|O$Q!|JRe!wo%!|E%cO1Q!|@%!s0$K!s0'!wW%c!|;0Q!|6%c!|6:Q!|1%c!|1>c!|18!u9U!tk$e!u9&d!u9+d!u9+d!u9+d!u97d!u9Ad!u9>d!u95!~BJj!~B&h!~B9`p+01g!uT,!~BM`!~B3f!}<,g!|@%e!~B'Q!~B[j!~B+h!t+,h!t+%fO2S5RO2S5S!~BDh!~BJg!~B:R!sC-!~B<Q!~B[j!~B,S!~BPl!~BQ!{UQh!uj$!{U&f!{U+f!{U+f!{U+f!{U7g!{UAg!{U>g!{U6!t+2h!t+Ah!t+>h!t+3!|YJn!|Y&l!|Y9dp+01kp+01jp+01i!|YMd!|Y3j!{S,k!zW%i!|Y'T!|Y[n!|Y+l!t+,l!t+%jO2S5UO2S5V!|YDl!|YJk!|Y:U!sC-!|Y<T!|Y[n!|Y,V!|YO20!#y4P!zH-j!zHAk!zH>k!zH4!sc2l!sc>l!sc1!{'I22!{'%20!{'9!~S$o!vh$p+01m!{'Mh!{'3n!y},o!y%%m!{''W!{'Z22!{''20!t++20!t+%nO2S5XO2S5Y!{'C20!{'Jo!{':X!sC-!{'<W!{'Z!u\%!{'%Y!{'P4!{'W!z#$n!z#>o!z#1g01[C!#D\E21!|f%=!#Pw&\HS5Z!s_/!sK%!v+'!w]$8!sQ%]SS5[!#lx$!sH&!sD$!$4\%^]S5\!x5&!s8%`4S5]!sV-p!sV0a=S5^!tt,+02!xh%g01bDS5_!t4+g01cHS5`!w|%!s?&!#f=/3Q1=!$+6&A!sv%f0O1Q4gQ1@O1S5aO3O1S5b!sK,+023f1O1Q!sB%!wc%i2=1x!wh$=!wh'!s$%!tG$!vD42!vD/1!vD$Q!v?+2!v?'1!$:w$!v:%1!v:$Q!v5+2!se,!sL%!v012!uj/!sx$Q!u~12!u~5!u\24!u\4!uW5!#4TI7!#4T%5!#4T8!u$$4!vx$!u2%!#4TKm!#4T123!#3N+4!~R$2!tx&S5c!#4TZ7!#4T'5!t+,5!t+%3O2S5dO2S5e!#4TC5!#4TH24!#4T9d!sC-O!#4T:c!#4TZ7!#4T+e!#4TO9!#F4P!{s44!{s/3!{s25!{s'4!{s/4!{s25!se'4!{s85!{_/5!{s65!{sD7!{sG!u//6!u/'5!u//5!u/26!u/'5!u/86!ts/6!u/66!u/D8!u/D!}zJ;!}z&9!}z8!#8l$8!vI$!u0%!}zK!#50$!}z/7!|t,8!{x%6!tx%S5f!}z[;!}z+9!t+,9!t+%7O2S5gO2S5h!}zD9!}zJ8!}z:g!sC-O!}z;f!}z[;!}z,h!}zP=!}zQ!{K'8!{K'7!{K/8!{K29!{K'8!{K89!{7/9!{K69!{KD;!{KE!tl+9!tl2:!tl'9!tl8:!tX/:!tl6:!tlD<!tlB!}7J?!}7&=!}795!t9$!v+$!u-%!}7L5!}73;!|1,<!{5%:!}7'!$y&Z2?!}7+=!t+,=!t+%;O2S5jO2S5!$y,C2=!}7J<!}7:j!sC-!}7<!$y3Z!u\%!}7%!$y3O2A!}7Q!{0$;!{02=!{0'<!{08=!zt/=!{06=!{0D?!{0C!t]/>!t]'=!t]8>!tI/>!t]6>!t]D@!t]@!|eJC!|e&A!|e99!t7$!us$!u+%!|eL9!|e3?!{_,!$f_$2>!|e'!$wiZ2C!|e+A!t+,!$f$$2?O2S5mO2S5!$wiC2A!|eJ@!|e:m!sC-!|e<!$wiZ!u\%!|e%!$wiO2E!|eQ!zy'@!zy'?!zy8A!ze/A!zy6A!zyDC!zyA!tB5B!t-/B!tB6B!tBDD!tB>!|;JG!|;&E!|;9=!t5$!uV$!u&%!|;L=!|;3C!{5,!$f6$2B!|;'!$vMZ2G!|;+E!t+,E!t+%CO2S5pO2S5!$vMC2E!|;JD!|;:p!sC-!|;<!$vMZ!u\%!|;%!$vMO2I!|;Q!z^1D!zJ/E!z^6E!z^DG!z^?!sn+F!t&6F!t&DH!t&<!{`JK!{`&I!{`9!t3%!u<$!t_$!{`MA!{`3G!zZ,!$~%$2F!{`'!$trZ2K!{`+I!t+,I!t+%GO2S5sO2S5!$trC2I!{`JH!{`:s!sC-!{`<!$trZ!u\%!{`%!$trO2M!{`Q!z2$H!zF6I!zFDK!zF=!sl+J!slDL!sl:!{2JO!{2&M!{29E!t1$!t|$!t]$!{2ME!{23K!z+,!${x$2J!{2'u!{2[O!{2+M!t+,M!t+%KO2S5vO2S5w!{2DM!{2JL!{2:v!sC-!{2<u!{2[O!{2,w!{2PQ!{2VL!z0DO!z0:f!$0ER!yy%N!$#n$2MO!$#n%!s0%K!s0'!wh,?!#lG$dPS5x!#B|%Og01eSS5y!u%&!'yE'rQ1sO1g01f[S5zQ1C!t4&NO1O2g01gmS5{!s=2O7!}/$!t&/i?S5|!t&'^Q1tQ!ss&J!s\+Q!sn&J!sn?jES5}!sn7K!sn4K!sn1g01kKS5~!ss'!$DZ'!vt&1S!v@&NO1O6!sW%lVS60!sW'!sN$!sJ-!#pH%m_S61!sG83!sG%o1S62!x=PP!to%!sp,<g020>S6!$\d$!w1,!vK,!ue,!s]-5!zc'O!#EdLT!#4v%R!#4v8!t>$Q!ts,!#4vLJ!#4v2P!#3p+!$|P$2O!#4v%64!#4vZT!#4v'R!t+,R!t+%PO2S65O2S66!#4vCR!#4vIQ!#4v865!sC-!#4v:64!#4vZT!#4v'66!#4vOV!#4vP!}/'QQ!~v;Q!~q/P!}4/!s8,!}|2RQ!~g>Q!~g4Q!si9!~b=Q!~b4!si/!~]'R!~]<Q!~]&Q!~X+R!~7/Q!~X&Q!~S%!sB4!x>$!~NRS!t`%!sk,<Q!~I1Q!~I+Q!~I+Q!~I+Q!~I4!vK/S!w6?R!w64R!w66S!w6?R!w64R!w66S!w6<R!w64S!vr/R!w61!sB4!w6WT!t`%!sk,!w63R!w6+R!w6+R!w6+R!w61!#6WIX!#6W%V!#6W8Np+0!#5n$!tl%!#6WLN!#6W2T!#5Q+U!#4U$S!tx%S67!#6WZX!#6W'V!t+,V!t+%TO2S68O2S69!#6WCV!#6WIU!#6W98!sC-O!#6W:7!#6WZX!#6W+9!#6WOZ!#6WXU!}R?T!}R4T!}R6V!}R?U!}R4U!}R6V!}R<U!}R4V!}6/U!}R1!sB4!}RWW!t`%!sk,!}R3U!}R+U!}R+U!}R+U!}R2!vI/W!vI?V!vI4V!vI6W!vI<V!vI4W!v,/V!vI1!sB4!vIW!}E$W!sk-!vI3V!vI+V!vI+V!vI+V!vI/!#4sI\!#4s%Z!#4s8Rp+02Y!tj,!#4sLR!#4s2X!#3m+Y!~q%W!#4s&!$tLZ2\!#4s'Z!t+,!$uR$2XO2S6;O2S6!$tLC2Z!#4sIY!#4s9;!sC-!#4s;!$tLZ!u\%!#4s$!$tLO2^!#4sXY!|e?X!|e4X!|e6Z!|e<Y!|e4Z!|I/Y!|e1!sB4!|eW[!t`%!sk,!|e3Y!|e+Y!|e+Y!|e+Y!|e0!u\/[!u\<Z!u\4[!u@/Z!u\1!sB4!u\W\!t`%!sk,!u\3Z!u\+Z!u\+Z!u\+Z!u\,!#3AI`!#3A%^!#3A8Vp+02]!th,!#3ALV!#3A2\!~;,]!}?%[!#3A&=!#3AZ`!#3A'^!t+,!$xe$2\O2S6>O2S6?!#3AC^!#3AI]!#3A9>!sC-!#3A;=!#3AZ`!#3A+?!#3AOb!#3AP!{x']!{x<\!{x4^!{\/]!{x1!sB4!{xW_!xL&!sk+!{x3]!{x+]!{x+]!{x+]!{x-!u-/_!tj/^!u-1!sB4!u-W`!sp$!sk-!u-3^!u-+^!u-+^!u-+^!u-'!}~Jd!}~&b!}~9!|#$a!tf,!}~MZ!}~3`!|x,a!{|%_!}~'@!}~[d!}~+!$v-+2b!t+%`O2S6AO2S6B!}~Db!}~Ja!}~:A!sC-!}~<@!}~[d!}~,B!}~Pf!}~P!{J+a!{-/`!{J1b!sB/a!{JZc!wx&!sk+!{J3a!{J+a!{J+a!{J+a!{J+!te+c!te/b!teZd!sp$!sk-!te3b!te+b!te+b!te+b!te%!}/Jh!}/&f!}/9^p+02e!td,!}/M^!}/3!$~'+2e!{,%c!}/'C!}/[h!}/+!$ts+2f!t+%dO2S6DO2S6E!}/Df!}/Je!}/:D!sC-!}/<C!}/[h!}/,E!}/Pj!}/Q!uY%!{%/d!{%Zg!wY&f!x\&!{%4e!{%+e!{%+e!{%+e!{%&!tGUh!tL$!xD-!tG3!$uf'2!$uf'2!$uf'!sX$5!|HJl!|H&j!|H9bp+02i!tb,!|HMb!|H3!$|1+2i!zF%g!|H'F!|H[l!|H+!$tb+2j!t+%hO2S6GO2S6H!|HDj!|HJi!|H:G!sC-!|H<F!|H[l!|H,H!|HPn!|HQ!zcQj!uj$!v_&h!zc$1Vg021HS6!}n%O1Q1V!sz&!s6+Q5^g022WS6J!t1@!t#&iO1O8p+02k!si%!v^$!$#+$jQ2i!sW'O2S6KQ1EO!$#36l!$@K@!|i1j!|i+j!|i+j!|i+j!|iM30!|i&n!|i9!sv$m!tn$!uV$!|iMf!|i3!$|A+2m!zg%k!|i'L!|iZ30!|i+!$vH+2n!t+%lO2S6MO2S6N!|iDn!|iJm!|i:M!sC-!|i<L!|iZ!u\%!|i%N!|iO32!|iM!sJ%f0Q!{}%l!{}2m!{}'Q!{xIl!{x'n!sd%!{x-mQ!{k=o!$I8B!t`,n!t`Rm!t`'o!sd%!t`-n!t`=30!$Av>!}K1n!}K+n!}K+n!}K+n!}KN4!}K%32!}K9jp+031!tl$!uG$!}KMj!}K23!$~a+31!{I%o!}K'O!}K[4!}K'32!t+,2!t+$30O2S6PO2S6Q!}KC32!}KI31!}K:P!sC-!}K<O!}K[4!}K,Q!}KP6!}KU!{\+30!{\Q30!{\&32!v'%!{\,31!{\>3!$JTB!tNK1!tN'3!x@%!tN-2!tN>!${m<!}&132!}&'!s0%K!s0'!yX,!}&K8!}&&6!}&9np+035!tj$!uE$!}&Mn!}&34!{|,!${7$3!z]&S6R!}&[8!}&+6!t+,6!t+%4O2S6SO2S6T!}&D6!}&J5!}&:S!sC-!}&<R!}&[8!}&,T!}&P:!#;OU!{JL3!{J'!y5%!{J/5!{J>7!$K|D36!sf>!$y{:!|026!|0+6!|0+6!|0+6!|0N<!|0&:!|08!#3h$9!th$!uU$!|0L!}g%!|0/8!{&,!$yE$37!|0'U!|0[<!|0+:!t+,:!t+%8O2S6VO2S6W!|0D:!|0J9!|0:V!sC-!|0<U!|0[<!|0,W!|0P>!|0W!zb$8!zb>;!zbI9!zb+9!zb+9!zb+9O1O5f0!sZ2:!sZ+:!sZ+:!sZ+:O!'CN&!%<o$!$@4+3;!#zp$5Q1^!%E&,2S6X!xB,C!$1?-!sX'!%EV7!#{q+!sM'M!sM2g023aS6Yg024oS6!#z7%!sT$1Q!s5%!sW&1S6[!t'/1\Q43g026HS6\Q1Cg026hS6]!sh/O2O1S6^g028CS6_!sA/S6`O2!sk%Q!sf$Q!sa%!t<'O2S6aO1S6bQ!s_%!s?/c!tW&WQ1XQ!so%WQ6bQ6^!y,'O!#n1K3A!#3@%?!#3@87p+03!~h$=p+03<!#3@L7!#3@2!${N+3>!}>%<!#3@&d!#3@ZA!#3@'!$ss+3?!t+%=O2S6eO2S6f!#3@C?!#3@I>!#3@9e!sC-!#3@;d!#3@ZA!#3@+f!#3@OC!#Z^O!}F5=!|E$!}4=>!}4I>!}49Q6YQ!}&+>!}&%!|s5!|-0!sO'!|i%gQ!|d+!s<$S6hO2Q!|-2h!|-,g!|-0!uH8?!uHI?!uHF?!uHK?!uH,i!uH,!s<$S6j!uH5j!uH,iO!~NSE!~N&C!~N9;p+03Bp+03Ap+03@!~NM;!~N3!$}7+3B!|L%@!tx%S6k!~N[E!~N+!$v-+3!&x-$3AO2S6lO2S6m!~NDC!~NJB!~N:l!sC-O!~N;k!~N[E!~N,m!~NPG!~N]!{d$A!{dIB!{dFB!{dKB!{d,n!{d,!s<$S6o!{d5o!{d,n!~+>K!xU'!twCC!twKC!tw,p!tw,!&`r$6q!tw5q!tw,p!}[RI!}[&G!}[9?p+03!y@%p+03D!}[M?!}[3!$~W+3F!{Y%!,cq&6!$v{Z3I!}[+!$x%+3!&x2$3EO2S6sO2S6!$v{C3G!}[JF!}[:s!sC-!}[<!$v{Z!u\%!}[%!$v{O3K!}[]!{;$E!{;FF!{;KF!{;,u!{;,!s<$S6v!{;5v!{;,u!}22!tN/G!tNKG!tN,w!tN,!s<$S6x!tN5x!tN,w!|aPM!|a&K!|a9Cp+03J!xF$p+03H!|aMC!|a3!%#X+3J!z_%!,TP&6y!|a[M!|a+!$yX+3!&wX$3IO2S6zO2S6{!|aDK!|aJ!,Tb96z!sC-!|a<y!|a[!,Th+6{!|aP!,TkQ!zj1I!zjKJ!zj,|!zj,!s<$S6}!zj5}!zj,|O!#:D1!t/8K!t/,~!t/,!,r$$70!t/4!s9$!t/&~!{qNQ!{q&O!{q9Gp+03N!wV$p+03L!{qMG!{q3!%$?+3N!yo%!,IU&71!{q[Q!{q+!&s'+3O!t+%MO2S7!t,$3!{qDO!{qJ!,Ig972!sC-!{q;71!{q[!,Im+73!{qP!,IpW!zK7M!zK'!zH,!s9&!{N3!sE'N!sE&!zQ%!sx5!sF&!s&$2!sf6O!sfBO!sf,!{PJU!{P&S!{P9Kp+03R!w5$p+03P!{PMK!{P3Q!zJ,!$zq$3!,>j&7!${wZ3U!{P+S!t+,S!t+%QO2S75O2S7!${wC3S!{PJ!,>|975!sC-!{P<!${wZ3!,?&+7!${wO3!,?,Q!z&1Q!z&BR!z&,g029`S77!#Bf,I!vu'2!s5$!$_T%3U!$|z;f0!$|j-3!$mC%i2>1z!tr$>frQ6XfEO6!st,T!$}p<6X!su0!tX$O7Q!tr0J!t7+!tr0V!$o=1!th,!sW$!$nB%!tc&o!#Or+fB!tj/!$p'4!sN'!st0T!tg7K!t6+!tg0!$lp2!tg,!sW$V!tg0l!#F~+f?!tg/!$q%4M!tg2!tM,O7g02:<!zlC!&ei2!zy&,2H!$=n%!#4x%E!sD$!yj$!sN&!&g3&2BO1S78O2S79O2S7:O2S7;!sa-Xp,1SO2S7<!s5$\p,!&fB/!&Pa6!$RD'!s$0S7=O2Q!t4%>O2S7?!t4'[Q1X!yg+!{_%1\!yx,6X!s^&O2S7@!ti/!xX+!s[,|!s[7A!s[1}!s[3!w]'!#lL%!#L,'2!sj-B!sj0!#4J&O2S7CQ1WQ59!uQ&DO2S7E!sS1!&Ut'S7F!tB&!s:'!vi&2!#kA$7GO2S7H!sq&IO2S7J!sq/g02;OS7K!xr$!u8-!s8+Q6cO2S7L!u,+M!sb/<US7N!sb+S7O!wB$\Q!s;+!{n&6[!uq0PO2S7QO2S7RO2S7!x|$TO2S7UO2S7VO2S7W!#;|$7;Q7W!#;GI!&h@%3!&h@83Sp+03Zp+03Yp+03!&h@L3!&h@23!&h@+3!$ql$3X!#;G&X!#;GZ!&h@'3!&h@+3!&h@$3YO2S7!s'$Z!#;GC!&h@I3!&h@97Y!sC-!#;G;X!#;GZ!&h@+7Z!#;GO!&h@P!yM%1VQ7?Q7V!yVJ!&eh%3!&eh83Wp+03^!u;$p+03!&ehL3!&eh23!&eh+3!$l%$3!&eh&7[!yV[!&eh'3!&eh+3!&eh$3]O2S7\O2S7]!yVD!&ehI3!&eh97\!sC-!yV<[!yV[!&eh+7]!yVP!&ehP!yM%1VQ7@Q7U!yVJe!yV&c!yV9[p+03b!u;$p+03`!yVM[!yV3a!xP,!$gY$3!+s5&7^!yV[e!yV+c!t+,!&_g$3aO2S7_O2S7`!yVDc!yVJ!+sG97_!sC-!yV<^!yV[!+sM+7`!yVP!+sPP!yM%1VQ7AQ7T!yVJi!yV&g!yV9!v7$!w%$ep+03d!yVM_!yV3e!xP,!$d$$3!+ja&7a!yV[i!yV+g!t+,!&Z{$3eO2S7bO2S7c!yVDg!yVJ!+js97b!sC-!yV<a!yV[!+jy+7c!yVP!+j|P!yM%1VQ7BQ7S!yVJm!yV&k!yV9cp+03j!u;$p+03h!yVMc!yV3i!xP,!$a6$3!+b~&7!$-\[m!yV+k!t+,!&Wx$3iO2S7!y[$!$-\Dk!yVJ!+c897e!sC-!yV<!$-\[!+c>+7!$-\P!+cAP!yM%1VQ7EQ7R!yVI41!yV&o!yV9gp+03n!u;$p+03l!yVMg!yV3m!xP,!$]{$3!+\&&7g!yVZ41!yV+o!t+,!&VK$3mO2S7hO2S7i!yVDo!yVJ!+\<97h!sC-!yV<g!yVZ!u\%!yV%i!yVO43!yVQ!yM$1VQ7JQ7Q!yVJ5!yV%43!yV9kp+042!u;$p+040!yVMk!yV241!xP+4!$Z-$4!uC&S7j!yV[5!yV'4!&OM+43!t+%1O2S7kO2S7l!yVC43!yVI42!yV:k!sC-!yV<j!yV[5!yV,l!yVP7!yVQ!yM$1VQ7MQ7P!yVJ9!yV&7!yV9op+046!u;$p+044!yVMo!yV3!&Sq+4!$VZ$44!yV'm!yV[9!yV+!&K%+47!t+%5O2S7nO2S7o!yVD7!yVJ6!yV:n!sC-!yV<m!yV[9!yV,o!yVP;!yVQMQ7Pg02=Z!tlC!#c7D!#bQ$!sN%O2S7pQ1W!s6'Q1K!-kF$7qO2S7rO2p+02B!%teQ4:!v9$!#ho$48!$O7&!s0%K!s0'!xM%8!&uU&!#fD&4:!%hcG49O1O!%hc/!s8%!%Y<04:!%Z#=!si1J!si>!%Lu;!si1K!si3~!si+!%AE9!sT$!%AE/4:!sI$!sE-!%6q+!sB5!zq$!$|%P4;!t`%!sk,!%'f14!$Td'4!$Td'4!$Td'!sX$!%t-U4!&Mh%4!&Mh8!#4r$<!tn,!#4|K4!&Mh24!&Mh+4!&Mh$4!&Mh&7s!#4|Z!&Mh'4!$Q@+4!&Mh$4;O2S7tO2S7u!#4|C!&MhI4!&Mh97t!sC-!#4|;s!#4|Z!&Mh+7u!#4|O!&MhQ!|i'<!~II;!~I4;!}^6=!~I?<!~I4<!si9!~I=<!~I4<!~I6=!~I<<!~I4=!~,/<!~I1!sB4!~IW!|-$=!sk-!~I3<!~I+<!~I+<!~I+<O!%t-=4>!w6?=!w64=!w66>!w6?=!w64=!w66>!w6<=!w64>!vr/=!w61!sB4!w6W?!t`%!sk,!w63=!w6+=!w6+=!w6+=O!%t-U4!&SZ%4!&SZ849p+04@!tl,!#6WL!&SZ24!$^e+4!&SZ$4!&SZ&7v!#6WZ!&SZ'4!$UI+4!&SZ$4?O2S7wO2S7x!#6WC!&SZI4!&SZ97w!sC-O!#6W:v!#6WZ!&SZ+7x!#6WOE!#6WX@!}R??!}R4?!}R6A!}R?@!}R4@!}R6A!}R<@!}R4A!}6/@!}R1!sB4!}RWB!t`%!sk,!}R3@!}R+@!}R+@!}R+@O!%t-;4B!vI?A!vI4A!vI6B!vI<A!vI4B!v,/A!vI1!sB4!vIWC!t`%!sk,!vI3A!vI+A!vI+A!vI+AO!%t-S4!&X:%4!&X:84=p+04D!tj,!#4sL!&X:24!$a2+4!&X:$4!&X:&7!$MxZ4!&X:'4!$Xa+4!&X:$4CO2S7zO2S7!$MxC4!&X:I4!&X:97z!sC-!#4s;!$MxZ4!&X:+7!$MxO4I!#4sXD!|e?C!|e4C!|e6E!|e<D!|e4E!|I/D!|e1!sB4!|eW!s'$E!sk-!|e3D!|e+D!|e+D!|e+DO!%t-94F!u\<E!u\4F!u@/E!u\1!sB4!u\WG!t`%!sk,!u\3E!u\+E!u\+E!u\+EO!%t-Q4!&[s%4!&[s84Ap+04H!th,!#3AL!&[s24!$bp+4!&[s$4!&[s&7|!#3AZ!&[s'4!$[A+4!&[s$4GO2S7}O2S7~!#3AC!&[sI4!&[s97}!sC-!#3A;|!#3AZ!&[s+7~!#3AO!&[sQ!{x'H!{x<G!{x4I!{\/H!{x1!sB4!{xWJ!xL&!sk+!{x3H!{x+H!{x+H!{x+HO!%t-74J!tj/I!u-1!sB4!u-W!tV$J!sk-!u-3I!u-+I!u-+I!u-+IO!%t-O4!&^g%4!&^g84Ep+04L!tf,!}~M!&^g24!$d5+4!&^g$4!&^g&80!}~[!&^g'4!$]N+4!&^g$4KO2S81O2S82!}~D!&^gI4!&^g98!sC/!}~;80!}~[!&^g+82!}~P!&^gP!{J+L!{-/K!{J1M!sB/L!{JZN!wx&!sk+!{J3L!{J+L!{J+L!{J+LO!%t-24N!te/M!teZ!{X$N!sk-!te3!&`Z'4!&`Z'4!&`Z'!sX$!%t-K4!+YP%4!+YP84!t>$P!td,!}/M!+YP24!$eK+4!+YP$4!+YP&83!}/[!+YP'4!$_,+4!&[~$4OO2S84O2S85!}/D!+YPI4!+YP984!sC-!}/<3!}/[!+YP+85!}/P!+YPP!{%%P!{%/O!{%ZR!wY&f!x\&!{%4P!{%+P!{%+P!{%+PO!%t-Y4S!tL$!xD-!tG3!&Y''4!&Y''4!&Y''!sX$!%LhI4W!|H&U!|H9!sB$T!tb,!|HMM!|H3!$fC+4T!zF%R!|H'6!|H[W!|H+U!t+,!&Uo$4SO2S87O2S88!|HDU!|HJT!|H:7!sC-!|H<6!|H[W!|H,8!|HPY!|HQ!zcQ!xC$T!v_&S!%t-%!%k&$4UO!%k&/!s6&!%VvK4T!%Vv%4V!sd%!vT$5_!xW%!%NR;4W!%soM4!&Ss'4!&Ss'4!&Ss'!y$$!|RK[!|R&Y!|R9Qp+04!zc$W!uI$!|RMQ!|R3W!{L,X!zP%V!|R'9!|R[[!|R+!$]Z+4!&QN$4WO2S8:O2S8;!|RDY!|RJX!|R::!sC-!|R<9!|R[[!|R,;!|RP]!|RM!sJ%!%so&4W!{k2X!{kRW!{k'Y!sd%!{k-X!{k>Z!%soK4Y!t`RX!t`'!y:&!t`-Y!t`>[!%soK4!&Q6'4!&Q6'4!&Q6'!yy$!}KK_!}K&]!}K9!|]$\!tl$!uG$!}KMU!}K3!$es+4\!{I%Z!}K'<!}K[_!}K+!$aO+4!&OX$4[O2S8=O2S8>!}KD]!}KJ\!}K:=!sC-!}K<<!}K[_!}K,>!}KPa!}KU!{\,[!{\R[!{\']!v'%!{\-\!{\>^!%soi4\!tN'^!x@%!tN-]!tN>_!%soI4!&Ob'4!&Ob'4!&Ob'!yX$!}&Kc!}&&a!}&9Yp+04`!tj$!uE$!}&MY!}&3!$iG+4`!{$%!%`K%S8?!}&[c!}&+!$d{+4!&N\$4_O2S8@O2S8A!}&Da!}&J`!}&:@!sC-!}&<?!}&[c!}&,A!}&Pe!#;OU!{JL^!{J'!y5%!{J/`!{J>b!%soD4a!sf>c!%l3G4!&N@'4!&N@'4!&N@'!x^$!|0Kg!|0&e!|09]p+04d!th$!uU$!|0M]!|03!$ky+4!+K\$4b!|0'B!|0[g!|0+!$gU+4!&M]$4cO2S8CO2S8D!|0De!|0Jd!|0:C!sC-!|0<B!|0[g!|0,D!|0Pi!|0W!zb$c!zb>f!zbI!+J0'4!+J0'4!+J0'4dO1O5g02>jS8E!v+C!$MW=Q1|!+uP$g02@9S8Fg02@dS8G!s?$~O2Q1[Q1KQ23O1S8!/oR$S8Ig02A<S8Jg02AaS8KQ1CQ8GQ43Q1[g02B@S8LQ1|Q8H!+sm$Q8HO2S8MQ1~Q1o!s:&!sr%NO<!+{Y4!+voO[!t/,OQ4e!+{4&!t+$P!+vr%!+vo;8I!+vd&O4!+v[%>Q5_!vk%g02BbS8Q!sv$Cg02C?S8RQ3wQ1|g02C[Q1E!w7%2sp!w<1O6S8S!,39/1XO4S8TO4S8UO3g02DhS8!,CN%Q8UO3!yD%1VQ1!&}Q+g02EES8WQ1<f0O2S8X!wY%8XQ7H!~\%Yf4f1f2f!,A3$8ZO2i2?2Hx!zY$?!s+$=Q1=Q8Y!zE0i!zE1!sQ$!zE$!yfb}!+|8%8FQ8G!s5$!y\,1_O1S8[!wb&\Q8JQ!yR1Q8LQ1}Q8[!yM'[O2!yJ&!y?l[O2Q4eQ!y1F\!y1>Q!y+'Q!y#&}Q8SQ!xM%]O3Q!xH,]!xH1!%65+!x:/L!x:%^f6f1Q8Z!#3_%!x+/^!x+0k!x+:g02Eo!wz3HPO4!%;8$p,1SO2g02G:!sK=!%92,g02HH!sP87Og02IT!sl9!%<N%g02J`S8!&mP$O1!ud&!s5'!,b~%g02Ki!smCM5S8`!sm1`!sm4N=!zwSp,2HFO:!+jL'!&Qw+!%?R1!%?I$3O1S8!#D<%S8!%?W%S8cO2S8dQ8cO2!s_7!s%2!&%A$!s$2S8eO!%<H&!0Os:1!sq41Q24!st7!s$,Q8dO2O2p+04f!0OB:p+052!&,X+=!#;C$53!0G9&o!0G9$8fO2Q1Q!yX$!#>$/!sU2^!sU&g!sU$!vp,hO2S8hO1S8i!sd=54!sd&jO2Q2o!#>i'!t22!%@M$!wG$S8k!sY&l!tn&!$a=%!#?1%!#CNH56!#CN$54!#CN8l!tM$!vH$p+051!#CNLl!#CN15!&JG+5!$n9$51!#CN&!$hgZ56!#CN&5!&BO+5!+?f$5!t$$nO2S8!$hgC5!yd'!#CNA53!#CN9n!sC-!#CN;!$hgZ!u\%!#CN$!$hgO58!#jUO!z0/5Q!{]B6Q!{O$!{:76Q!{+96Q!zi;!sg27!t&=7!t&:7!t&9!{kJ:!{k&8!{k850!t0$!u9$!v:$!{kL50!{k3!&I0+5!$pN$5!$2m%S8p!{k[:!{k+!&B2+5!+=W$56O2S8qO2S8r!{kD8!{kJ7!{k:q!sC-!{k<p!{k[:!{k,r!{kP<!{k\9!zF=:!zF::!zF:!se2;!se:;!se7!{'J>!{'&<!{'94!t-$!tr$!uR$!{'M4!{'3!&H'+5;!y%%9!{''!$k[Z5>!{'+<!t+,!$la$5:O2S8tO2S8!$k[C5<!{'J;!{':t!sC-!{'<!$k[Z!u\%!{'%!$k[O5@!{'\=!z%:>!z%7g02OL!$7V$5=p,1Sg02PTS8vg02Q^!+PL-5<!u_%1SO6S8wQ1}Q2<Q1~Q1S!x$,39Q4LQ1?Q!,kg$8KO2S8xO1g02RfS8yQ8xQ8vQ1}!|2$!sQ%1CO1Q8y!sV$w!sA&O<!,KW'5=!%^U&2<O2S8z!tB0O5!%bA%!s8%=O1!s3$!sb'?Q!sV$f0O5!vL$>f0p!{w'1O6!sO,>!sO%!sC$O5g04@!{p$?!xO++05>p+03;O5!t,/!ti'8O2S8{!ti$!{/$>!#W\%SDp+05@!sm/?p+03<!sm/@!sm'4{O2S8|Q1~!zy+!sl$TX!sP&!$_{;5!+;-%TO7!s~,A!{j$!%^I012Q25O1S8}!#E&$~O2S90!u/$e!sq,!tF&Vj!#S#_!$rl%!#Yo&!#S/&!s=+O!#S4'3O1!#W~$91!#S19!s['!sS&!#YN%!,o@'92!#Y{%8M!#SCh!t%-3Q4eQ8O!#SKB91!#SK2!um1|!u;$~O1S94!#O@%HQ54O2S95!uk:!uH&Q94Q54!uj&54!#3F$!uY_!#\+-!sv$!uQC5!#Uv3@g02X9!#Ui&!'yF&2Y@!#[o?96Q8TO4!s]'|Q!s7&O2g02Z!#9v&!&D?&g02[6S97Q1HQ1C!sC13!#:M+!&Dn'2!s:,<!s:&Q2QQ!sg2=!sg+!#<TG!$WH%5!$WH$S98!#<W-QQ1=!#<+$f3!#;t'!$Vh+5!$Vh$5FO2S99O2S9:O2S9;!0w+<!#R_-!%l_':O1!s$;S9<!#O{$9=!s{7!t%'!0wt39>!s]&?n010!s#$20!#fV$!#>a89;!#>#Z!$Xs'5!$Xs+5!$Xs$5GO2S9@O2S9!#tKC5!$XsI5!$Xs99@!sC-!#<9&S9B!#>&29;!#>&Z!$Xv+9!#tN4S9C!#>,>!$Xy5S9D!#>0;1!{80>!{8&S9Eg02[YS9FQ1C!,];'5!0pu&S9G!s>$H!,][%!sY$Hi2@4hc3!t'%@Q!sb&X!sP+Q1nf0!,^J%XO3!#<6$!#7#&XO2S9I!t6,f0O6p!%Sf&bO6!si%!s8$!t>&J!#=G$p+03dQ!#=B-I!,HS$5E!,gW$9KQ1v!#=O'@p+03f!,h-$!#=M,!-8o%5!0lf,XO5g02\7S9Lg02\XS9Mg02]`S9N!t7'g02^fS9O!w{$g02_jS9P!vm$sQ1C!#=g$sQ1CQ8h!s9'!%;h%!s=%!#<A'!sC%+05F!s1,G!s1,E!sV&!~j+Q2!#7L$!,r:2g02`GS9Q!s0$aNS9Rg02bQS9SO4S9TO3S9Ug02cUS9Vg02d]S9W!1950!s%[94O1S9XO1S9YO1S9ZO1S9[O1S9\O1S9]O1S9^O1S9_O1S9`O1S9aO1S9bO1S9cO1S9dO1S9eO1S9fO1S9gO1S9hO1S9iO1S9jO1S9kO1S9lO1S9mO1S9nO1S9o!#Dl%!u?8!sI%pO1S9qO1S9rO1S9sO1S9tO1S9uO1S9vO4S9wQ2sQ9MQ9VQ9oQ28!sx,!sK%xO1S9yO4S9z!sP-vQ2=Q1vg02eeS9{Q1XO1O4S9|!sJ%g02fmS9}Q2Wg02h5S9~Q!sL&Q!sT,:0Q2uQ9MO1O3S:!s'$2O3S:3g02k5S:4!{=+!#E0'E!s'$f:!|r%!y8%!|t'!y\$f0!|n+!,okG!#@U?ZQ4]!,rd+!,qxA:5!~x-!tU%1!s>$6!#GX$GO1!#>?$!s+$;Q1n!u5&]Q1^Q55Q1oQ43!#@m$:7O2O2S:8O2g02l?S:9!sS%:8!,r:_!,q4,!sH:f!sH'g02lbS::!,s'UdQ4h!,v;,:;!w,Ee!,r4+S:<O7S:=O8!,v3C:>!sf$r!#li$f1O!&:x+f2O2Q1[f!,qW$!#P7&!#8k,9S:?!w_&p!#]F&4O3!wi/O3O6O8Q2HQ3~!,&A$:@Q:@!#<'&?Q:!s:$Ag02mFS:B!zm&J!#<@$g02nFS:CQ!#5|$LQ!#5wa!#5l,H!#653!#>R+!#5w:Q9QO3Q9RQ9SO4S:DQ9oO2S:EQ!+h/$Q1~O4Q41Q:@f0O2S:F!#>>%Cg02oJS:Gf0O1Q:CQ:DQ9vO2S:HO3O2i2A2bs!wV$AO2eQ!#8q+Q9TQ9wO4eQ9LQ9MQ9UQ9zQ:2Q!~6/!#OV,HO1!s0,f9!#<4&!sB,!#<;'!ua'!~J4:5Q:6f0!sH&JO1!}%4!sv-:8O2Q:9!s80!|k,!s%22sQ4Ng030GS:Ig0313S:J!v;$31\S:K!sM$!v4$LQ!s?$Q!s:&uO2S:M!s4'sO2S:N!#:N$32ES:OO2S:P!t,%Q:I!sb1tO2S:Q!s:1!#JE$O2S:RQ:NO3S:SO3S:TQ!sq%U!sq'!s/+P!s/4!sJ~!#4B&!z;3!zK4!,{9'331S:V!uW$!s+-!#NI%f3Q!-0J$5O2S:WO4S:Xf6!sD'O4f1!s\84!s\&6O2S:YO4f2!sY,O4S:Z!#5~Ag033OS:[!-%V[Y!yI$4O2S:!-$P&7=O2S:]O3S:^Q4h!sJ&8aO2S:_!#9W'!t&E:_!sw'GO2S:`O3S:aQ4hQ:!-,A'7S:b!#86B!uSc1!1R-%2S:c!#Rd&0O2S:dO3S:e!t_$!uM'S:f!t#A!u7&c!u7-g!u7w!tf&\!w5H!wm%!tc0h!#<+C!#;]E!v]%!y2$i!v?+j!t$a!-0d&:iO3!-+?3a!#B=$k!t;+l!vzD:!uTb7O2S:m!t?+n!w0Bm!#>n/O7S:o!tq+!#>F$O8S:p!s/%!#>Q@i2B4__x!#NH$Bi2C4__x!#8s$Ci2D4__x4!s4$Di2E4__x!#M2$Ei2F4__x6!s4$!#9o$!s%1!$'|&f4!~%$f5O!&@%%f5!}A&qf4!#C;$r!sS,2!{|&sf6!sV+6!sV&tf!#SF$:u!sV,3!sV&v!sV1=O2S:wf3!sV%x!#@p%6O2S:yQ1[!te$f7O2Q1c!#A9-!wM$zQ1Wf7f5!sb%{Q1VQ!s[$f6!#AP8!s+;129!s+$B!s+$C!s+$D!s+$E!s+$Ff0!#e0,!#gr$Hp+05I!#@K$!#=&'f8p!&:R&ap+059p!#gu&;O<!#B]8!#BU-:AQ!#BH2Q:EQ!,3n$!#@T$!#@J+Q!#@E0yO2O3!#UZ%!#@<6z!#@<0|Q:1!#@<-9!0|z$XQ1Xf0!#U<6X!#?x3!#du`dQ4]Q4d!#b:B!tL'Q1XO3!#bE&!s+$<Q1n!s?$!#K&-s!xy%|!#A5%XQ:|!t|J!~w^!u;,w!u@?!&Jp&1XO2Q4xO2!uE1!y%N!11n$O1Q1v!y%?!#QC%!y-A|!y-0!#Qm+Q9I!s{'C!sO$!st'S:}Q:}O3!sp3:0O4eg0343S:~!su%O2O6!s$%g034TS;0!sW/!#Sx%wQ:3O3O4S;1eQ;1g035[S;2!sB$!t/'JQ:DO3!sX&:0!sa'!#T@%Q!#Tm+w!#S|+O3S;3!s,%4f0O4Q!tL+JQ:DQ;4O4S;5eQ;5g036iS;!#\|$!#uf&MQ8fO2S;7!$-s=MQ8gO2S;8Q8iO3S;9!sG6jO2S;:Q2oO3S;;!sG6lO2S;<!#vw1S;=!sQ52tO2S;>Q1Qp!#IL$O3S;?!sN5!$8'%R!#fB$;@O2S;A!s\&I!s\%BQ4MO2S;CO2S;DO2S;EO2S;FO2fGQ;6Q;9Q;FfC!s1$;Q;Ef?!s1$=Q;Df>!s1$?Q;Cp+05@!s4$BQ4Mp!#uI$OO4!s$,!tk,!vg$Q!#PA'M!#PAb!#P6,IQ!#PW2!#78+!#PAH;GQ9!,\B'!u$+8!u$&;GQ9WQ9pO1S;H!sL4:!sL1rO1S;I!sL4<!sL1qO1S;J!sL4>!sL1sO1S;K!sL4A!sL1tO1S;!%8B&4M!#g<&O2O2S;MeQ;Meg037DS;NQ;G!ya&s!#|r$g038LS;OO2S;P!$M|%;OQ1oQ9oO4Q2sQ!s=0^Q;H!s=554Q;I!s=58kQ;J!sk6NQ;K!s=6RQ;LO4Q2uQ;P!wv1S;QO3S;ReQ;RQ;6Q1VQ7<Q1[p!&]d6!s%~!s%H8eO1!s$?S;SO1S;T!sLA!s$CS;UO1S;VO2S;WO2S;!/pK$!#9Y&8hO2S;YQ1[Q8hQ!sM%ZO2S;[!sM&7p!v^$!|r&8HO2S;\O2S;]!sG'FQ1!+ER+!si&^O2S;_!t8/!#3Y$2S;`Q1[!}B%1KQ!uY%aO2S;bO2S;c!sY3JO2S;d!sY&JQ!sQ%eO2S;f!sQ3!ti$g!sQ&H!x]$!$I7-!#ue-!s%~!s%?2C!wvE!s$cS;!x@$iO2S;j!xY0!#5@$KO1O2S;kQ1[!s8,!vv&lO2S;m!#8?%nO2S;oO2S;pO2S;qO2S;rO2S;sO2Q;6Q7<Q;W!#Ai$p-0Q!#eaW!#B%9:;g039TS;t!sE7f3O6S;uO7S;v!#M8+;!#M'DG4__p!-_B$GS;w!u+&!v>'f0O2S;xf!v=$y!s:&!s3$z!#Iu3GS;{f0Q7>!#IZ%1`!#db0!v5y;u!#R`J]O3S;|Q4h!#Rc/2B!#=i$}!#QJ&;~O7S<0!-\;IZ!$'r+!~C$<1!sn'<2!wCC!w;&<3!w;+f1!#O@%0Q!&mH+<4O2S<5Q1[f!#3P%<6!wC6<7f0Q7<!wC:O4Q;6Q;[Q;s!s/$YQ;Z!wWy!vNA!$^:$cO2!#U//Q;uO7!w8JdQ4hg03:8S<8!wI'!$2s$hO2S<9O3S<:!#V/&!wHJ;!{]08cf0O2f!$XW&XQ2if1!t,&<!#Rt,!wB-=f0Q7:!$Wn&1d!{`~!{`MZQ4hQ!{?+!w#K<:Q4eQ!{-+!vaK>!{'1f0!&pQ%Q1[Q<<!zv$!vW7?!&~B$8c!vZ$O2S<@!vd;!{%&]Q;rQ;6Q7pQ;\!#QT%;wQ!#4&$r!$;;'!/@s$!wL~!wLP!#eo%q!$7t'!{ULZ!$:~/!wTKA!wT5q!wT&f!$=c$!wS7Bf0Q7p!va>!wI&_Q;q!wI$FQ;^!wI3I!#[2++01L!#8R~!#8RT`O3S<C!{~2S<D!wS+!#7\LE!#7\7GO2S<F!&y5&<GQ!#7R8Hf0Q7F!vH?!w1&cQ;p!s/$`Q;bp!$OT$!#t7>!#s0,MQ:TO3!#r\$<I!sE&!s/]!#qu8S<J!x-+!#pLCQ!#n<E!#lMDh!#j0e:iQ4ZO3S<KQ4eQ!#ix'!#iuY!#i=H!#lC+<L!~]Q!#?F%a!#3D'S<MO8O8S<N!#ipF!s+$B!s+$C!s+$D!s+$E!s+$!#iH6:rQ:uQ:x!#gg%6f3!#gg,:yQ1Wf6f7!#3V&5!#GO$<O!#gOs!#HZ%!%fj$5Lp+05Jp+05Kf;p+03`p+03dp+05=p+05>O;!|O6fQ;o!s/$dQ;e!#4Z11W!s~$!t5,O2!t7+>!#4g=!s%2!{i~!{i[!#s=g:mQ:iO3S<P!|30S<Q!|6Z!#L%98O6S<R!#<5F!#s@+<S!|Q-!{t%!s$'!{s_!#8'$!xU9!{|+!#ph'6!#ph-f;Q1Wf5!{~,6!{~$!{{D!|%J!#90$!'A$&!ze$O2S<T!#ph3K!|D1!|?$L!|?3<!|D-=!|D6jQ;n!s/$gQ;i!$8f_!$8D'!#QDES<U!xZ$jQ!#Pm0S<V!$6N$!uC$7O!/,hlp!#7,Uh!#CK+!uFD!sd%r!#Nz%h!#BU0S<X!uM-3!uM1!wO&mQ4M!s/$kQ;l!#>98!$0B;!s/S!#=x&S<Y!#={2Z!#58+!$0`C4O2S<[O4f5!$0]C5Q:W!$0S2!#6?~!#6?Mo!zv0S<\!#3c^!wy3!#}l,7=O2S<]f4!#}l'4Q7GO2!#}i%<^!sS&:s!$#?&:q!#~]%<_!sB'v!$#[0!sy$`!sh'a!#Zl+5O2S<b!#4V$!$x:%!s>$!wy$c!#4MX!#}s5!#=@$!#46+!#4+2>O9!}x9!s%/!z2H5Q!z$=X!yn~!yn]!#=/C!$0S,!#Cl&d!z:o<^Q<_Q<aQ<b!$+O'6!#:e&!#CK`!xy6K!xyB!#:#$O:!#5Q1!#u]0!#ua'!'H]'3:[S<e!#uc%N!#ucb!#uX,JQ!#uy2!#g7,!#ucG<fQ9nO2S<!2kZ%<gQ;!/'{'!#hF'<eQ<fQ9pO2S<!0V1$Q<h!sO>qO2S<!0W=$Q<iQ8H!sO;rO2S<!0T/$Q<j!sx>sO2S<k!sO&k!#J|$!sO8tO2S<!0KE$Q<l!sO>uO2S<!0LQ$Q<m!#;o$!sO8xO2S<!0Ik$Q<n!sx'!#vz0!#4j$oeQ<oeg03;_S<pQ<fQ!#vy$8KQ1CO2S<qQ3x!$kc%9nQ;VO4S<rQ2sQ!s@0p!s@&s!s@4qQ8HO4S<t!s@4r!sZ&u!s@4sQ;aO4S<v!s@4t!s@&w!s@4uQ;hO4S<x!s@4x!sZ&yQ2uQ<qO1S<z!yx3S<{O2S<|eQ<!$0_%eQ4MeS<}g03<hS<~!{q&O!{qc!{f-KQ!|/3!{q&L!{qJQ<zO2S=0eQ=0Q;6g03>1S=1!$+u%N!u%&P!u%c!tv-L!u?4!#4$+!}tI=2Q3xg03?9S=3Q2Qg02ioS=4Q9oQ1oQ50O3S=5Q2jO4S=6O4S=7Q1VQ!uL-!sh$Q!sc$Q=4!$]f%!s^%8!s^&9O4S=:!s^B!$^p$KQ8}O1S=;O3S=<Q2WO4S==O4S=>!sfD1h!tF&?!s^&@O4S=A!s^EoQ2fO3S=B!s^&CO4S=D!#uY$=EO2S=FO2S=G!#uJ$!~9%!']t&oO2S=HO2S=I!#?w$!s=$50O!/LR%=J!#a:a!#u6,!$8lF!#a1&8PO3S=K!#PN&=L!#`vI=!tx'!#uU&Q1\f1!u^&NO2S=O!#;a3GS=P!#u`/bO3S=Q!#;&-S=R!u~b!#tQK!#d''d!/Q[1S=S!u{KT!tu&<5!#E<%1!xA/U!ux7V!#t=/!ux$W!#=|2!#|t'\Q:CQ=2!$\$$=X!v}&YO2S=Z!t@%Q=X!tA/[O2eg03@?S=\Q=2Q=5O2eQ2Qp-0Q8V!{5'6O3S=]g03ADS=^!{Y/8Q!sJ0_O4Q!so&_O2!$vt,101eQ=7eQ;6Q=:Q=G!{X0!#3n$=!#Gp'!s8&!tv+!#FX%4iQ!/X_%!#GA$9!#Qxw!x<ES=`!xz$rQ!wy1S=a!tl-5!#Q?3!wn6vO2S=b!ur0Q=b!up,O2e!vo'8!w`79O3S=cQ!w[;!sE$d!w[,d!w[6:!w[%>Q=F!w[$!ts'8{!wT+,1SQ=;!ta+S=e!sM&28!s>$S=fQ1HQ2Qg03BHS=g!t\+1QQ8{O1S=h!$Io$2WO3S=!xA,!#n}n:;Q;~O7S=!#J:+!$G5]!/^F028O2S=kO3S=l!~U+m!#38I!si%!vG%n!/]x2!#XLD=oQ1CQ1VQ;xQ<4O2S=p!ya/f1!tl&qO2S=r!#3_'!ww-!zc1sf0!#3U+2S=t!|S0;6Q=fQ=!#]D&!$M5_=kQ4hQ=n!#m,'!u^9Q=f!$Jc0S=ug03CHS=v!y`+!$hW%!#;:j=m!#7ZJw!#:W+=r!#7H6xQ!#:20!#:/~!#:/3=l!#=%%yQ!/dgN!uS'z!#:/1Q=q!1r/%i!#zz7={Q!#9u0!y=&8Fg03DWS=|!$iw&!%fg%!/`i'!#:&%}!%7l+=|Q43Q1Wg03E1S=~!s`,!sX&9!%fkl9!}+$!%fcD=}!%7k2S>0Q1!%f+&8{!%e}-1\Q8{Q:7O2S>1O2O2S>2p!+n^$g03ESS>3!s^-WQ1<f1O2S>4O2S>5Q1[Q>4Q>!s9$6O2Q1VQ!s<+!t%%1!,#y&>7g03F:S>8Q>5Q>6!sO4Cf0!xA$=Q1oO1S>9O2S>:O2g03FcS>;Q>5O1Q8JQ!#Wf%[!sY0!$1n$CQ>;Q1[!%mP$O1i2H1y!sH$H!sN%S><!u#$!%<S&!u>%=Q>1Q>:g03GAS>>Q!#Xu11!&t<$!t;-!s19\!sS&!t%$g03Gg!s7%g03HJQ1\!td&4O2i2I1m!s]$Ii2J1n!s1$JS>?!w+${!%mA&{O2S>@Q:7Q>9g03HnS>A!z7&!t8&3!z=$!t]88K!sm&43f0O!%3[&=S>B!zP-S>COBO<O6f0O4S>DQ!wl$ISS>E!+/V15PO1O!xV$FO1S>G!#7b%43Q>F!s>%HQ>EQ6aO1S>!#If$XQ6bO2S>Jg03J8S>KQ1^Q78O2S>L!ww$X!/q7$>M!sU&78!zV%1XQ79!#p>0S>N!#8|&!sY$OQ4Mg03J`S>P!s}%!0,+$0000i2K2Ha!ue$KS>QQ!sS$!t1'!s~/!sF$RQ!tg%1xO2S>SQ!t\+1xO2Q4x!tT1T!st&!tD%1x!tD,!t>'U!t>01yO2S>V!tA1W!tA'hO2S>X!tA-h!uw+1iO2S>Y!tL1Z!tL1h!tL5[!tL1!sk$\!tL1]!tL&4!yu$^!tL,4{!tL+4|!wE3_!tI04{!tI5`!tI0!sh0!sF$a!ul'!y'$b!ul-b!ul,c!tF3c!ui1b!tF5d!ui1c!tF3eg03KDS>!{+$Y!#7j$>g!sU%!s9$!#82%!#K1%>h!s4'np+05!%x%$!td3iQ>f!%;S%V!%<c&>!/{S&!s>+O2Q>!#@s'!%=;&!1m9+!sy1k!~2&!#8r2!#i\%OQ1Cf2O2S>lf!#9/'O4S>m!#EAY!#A+@lQ!$pw+!3Q0%2S>!#A<+!sc?>nQ4eQ=y!#DM'S>o!#FM`ZQ4hQ!tLP;|!tL-p!#jOH!#6V&!wy%\f0!#Ek$>q!$CF$[f1Q1\Q>q!#:r,r!sT%f1!%2$,\f1!#q-$>!$iz$>t!zN-!#jO%f0!#<;%A!/lE$f?O3S>u!#=M$i2L7__sat9!ts%Li2M!s7&8!s7$Mi2N!s7&!#pL$Ni2O8!s7$10!#>:$Oi2P!s8'!%,u$Pi2Q!s8'!#O<$Qi2R!s8'!$-`$Ri2S!s8'!#>z$Si2T!s8'5!s8$Ti2U!s8'!vi%Ui2V!s8'!u$%Vi2W!s8'!u%%Wi2X5cstr!tm%Xi2Y4cstr!s4$Yi2Z3Hx!sA%!%~h1O8!#la2!#UX%!wb%!+\\%!s9%!#JM,Q1VQ!#O8&Q!#O30>vO1g03L5S>wQ2iQ=;!$r6%S>x!#OE%!#Qk%!#QH/=<O4!#Qs4=O3S>y!#Qs;!sE$z!#Qs'>z!#Qs5>!#Qs$AQ=E!#Qs/!#_,&hO2S>{O2Q=JO2S>|!sH'h!$wm$>}!u\9{O1S>~!#Qi,?0!#Qi`!#QJp<9O3S?!$RA'?2Q=S!#PWE?3Q1CQ!#PL3!vC$?4O2S?5Q=U!#P=1?6Q!#P04>}Q?0!#P0f<9Q4hQ:!$v?C>}!#P01?7Q!#P',>!#P'p?!$ETJ?8!#P'+?5!#4Y3GS?9!#P'~!#P'B?1!#P'$?:!#P'V?;!#P'2?4!#P'??<!#P'2!#MR->!#MR2>!#MR%?=O2O2S?>!#MR%Q!#MM'>{!#K'$??!#L\%?=O2S?!3dT%!s<+!sr%!#9O'?AQ>8Q??Q?@!sJ3>9O2S?BO2Q>;Q??!#M%?!#L\'>=Q?=Q?BQ!#LL^>?!tN$!#Ke&>{O2S?C!#Ke$Q!#Jg/?DQ?AQ>GQ>HQ>IQ>JQ>LQ>NQ>QQ>RQ>SQ>TQ>UQ>WQ>XQ>ZQ>[Q>]Q>^Q>_Q>`Q>aQ>bQ>cQ>dQ>eQ>gQ>iQ>jQ!#AZ;!#A;x?1!#?]S?!$[u'7S?E!{N+!#?h\!#5/$F!#?h/?F!y?-GQ!#?F6Q!#?2&!s+$L!s+$M!s+$N!s+$O!s+$P!s+$!~:%R!s+$S!s+$T!s+$U!s+$V!s+$!{y%X!s+$Y!s+$!#==J!u7%HO2Q=[!#Uw%!#:O8?HO1Q!#=$$5!un%O1S?I!#=$>?!#=$6@O3S?J!#=$;!sE$K!#=$'?K!#=$5A!#=$$DQ!$;w$1VQ!#tp/2f!#?M'S?L!ug'o!s>$S?M!uT8=HO1S?N!%+V$!#<}$O!#<}~!sH$L!#f[O!u5%P!#f[T?QQ!#=&'=O!zy&1!vE/!#<|0R!#<|5?MQ?O!#<|f8PQ4hQ?!#^dC?M!#<|2S!#<|-=HQ1vQ!#w@~!#w@5=KQ4qO3S?T!#;2WU!#d73N!0Ir8!#;2&V!#d7:Q!#d2-!#H1&!%w8&:O2S?W!#d24Q!#d,9vQ4:!#\y&!sb$X!#d8h4q!xRDW!#d83?Y!#=d+=H!#=d1=HQ4sO2S?Z!~:%[!#=d3=H!#=d%\!#=d&ZO2S?]!#=d%\!#=@+=HQ!'t@'?^Q>8Q?\Q?]!sJ3!#<P,4:O1S?_O2S?`!#=t%\!#=tLZQ?`!#=tb=H!u,$!wq$=HO2S?aQ4sQ?_Q!#bVM>B!xa&?XO<!#>R-bQ?^!#>R~!#>R~!#>R'=K!#>RTT!#>R,c!#>RfoO2S?d!#>R0d!z,-e!#>R~!#>RY!$'C-!#8h,!|E$!#;y9Y!#>O'2f!#A$$1S?f!#>O>B!#>O6CO3S?g!#>O;!sE$h!#>O+h!#>O5De!$Du/g03LUS?i!sw/!$?3$!sz$O2S?jQ=6Q2sQ?jQ=9!s/'=!s/'@!s/'!zu$?jO1S?k!$9>+S?lO4S?meQ?mg03M^S?np,2fxQ1qg03NjS?oQ1r!s%~!s%}9xO1S?pO1S?qO1S?rO1S?s!%0DB!s$uS?tQ2sQ2QQ2WQ2uQ!-qu$S?uQ2sQ1?Q;OO1Q41Q;O!$-`$?v!s?6yO2S?w!s?6!%H1&Q2u!sA'O1S?x!xN'yQ;QQ<{Q?lp+05QQ!$@@[!$@5,MQ!$@V2!$@@%N!$@@<S?zQ9Q!$@A$Q2L!&/%%OQ2Ng03P@S?{Q9{Q9>O1S?|Q2s!uS$W!#=z$!s4,!%fm%1S?}!s<&;H!sE-uO1S?~!s7-vO1S@0!s7-{O1S@!sx/|O1S@2!s7-}O1S@3!s7'o!t5'I!s/39{!%9O%!0]$%@4O1S@5!sD-X!u1/9[!s40\!s40]!s40^!s40_!s4'g03SUS@6Q9yQ;KO2S@7!tb'L!sV-b!sd0c!s4+;J!s=-e!sK0f!s40g!s40h!s40i!s40j!s40k!s40l!s40mO!y/$!z\$3!s$GS@8!sC?9Q2sg03QIS@:g03ROS@;!$D4%1vQ@5!%DZ$@:Q!s=&hQ1!%|`'!sB2!%}y$@7!%Dv$@!0fn$@<!t6%=Q?pQ!$Lk$!$N`'!$NO'!$N>'!$N,'!$Mt'!$Mc'!$MR'<yQ!$M[11s!%E_%;U!yW%>!th%!sJ0!#Fd%!sB8t!s=9u!s=9v!s=9{!s=9|!s=9}!s=9~!s=894!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=%!$Uk4!s$SS@?!s93Q2sQ=3Q=5!s/'8!s/'<!s/'?!s/'BQ2uQ=3!#3|&S@@!s,%AQ2u!#A|%=3O2S@BO1S@CQ@@Q!#B=$!s%%;OQ1CO2S@D!&PG$@EQ;OO2S@FQ3xQ!s4$!s/$DQ8KQ3x!sV%!$SD$O4Q1vO4S@G!#3~1!saAoQ!/p8$~O4Q9y!sYK<!sY+vO!#4u$F!ui%S@HO3O9S@IQ;4Q4LQ3vg03T]S@JQ3~!%^4$2S@!su$!s9,Q!sU$O4S@LO2Q1HQ@Kg03UfS@MQ1qQ?oQ?tQ2WQ?uQ?yg03VgS@NQ2L!#?Q%!$1E$?zO2Q?lO5Q!%_E&8Q@LO3dQ4`g03X3S@OQ16f0O1Q16f1O1Q1!%WU$6f2O1f1f0!%c&'8Wf3f2O2!s/%1O2O3S@P!#K?$!sI,!%@L$!s/$0O2!sc&6f3O1f!170,S@QQ@P!sB&4O1!t$$!sB&g03XQ!&}e%3f0n20!#Hn&12!s-%0i2[2b!#KC$[i2\2b!%Je$\!s+$JS@RQ!uM4@QpB112[!s+$\!s+$JS@Sf0Q1<Q2MQ1QQ2LO1S@T!#Rp%2!w=&!uM$!sK%!uO$Q1<Q@TO2O3dO4i2]1HpB212]S@Uf4f3!u/&L!&Je+1Vg03Y5S@V!$]N%R!$]Nb!#D%,NQ!#DJ2!#D4%OO!$]NI@Wg03Z:S@XQ@IO1S@Y!xb%VQ!4>R&Q!4>M$3[>S@Zg03\FQ;Qg03]NO2S@[Q@YO2O!4=g%@\!%^'%1I!xy%S@]!%cf%T!&FJ4!v:%^QS@!#Nl&PQ@WQ@IO4!&N04R!#F,%P!&c^00!%_;%!u>$_US@_!u>&`O2O1g03`WS@aQ@W!sb$g03a^S@b!sJ&cO!+e_$!&Iq&!yW$2!&mF-1VQ!x#+S!x#c!wt-O!x=4!x#&P!x#LdQ!wr0!wA+!w8+U!w88Q!w3+QQ@d!w3:!'mV%5Q!w3:dQ!v~%Q@aQ@d!ss&!vl9!&SWI!,Mq%5!,Mq$S@e!&SW,9?!&Q7%S@fO!&Q:32!+iF$S@g!s:$!&N\P!,M&'5!'ee+5!,M&$5QO2S@hO2S@!+oyC5S!#Dm$jO!&Q@D!,M,9@h!sC-!v_%!#fF&!ub1!|v$k!ub[kQ2lQ@!+p#O5W!~$%lO!&hGK!|G1U!|GcP!s1,Q!|R4!w{&R!|GLm!|G=!uZ3!|>0SQ@m!|>/!zb-!|#+m!|#/m!s\&!|#3!v;0V!v;c!v0-R!vQ4!{8,!v;JnQ@Yf1!v;5!x{+!%_m$@o!vG>TQ@n!#3_9V!~E&T!~-&p!~E-!va&n!va/n!sv&!va1!#3ZIY!t;&!3_I$S@qQ!#3F0!#38WY!#38'W!#38+W!~9%UO2S@rO2S@s!#38CW!#38$t!#38E!3^e9@r!sC-!}D'S@u!#3;+!#3,W!3^c+@s!#3,3S@v!#30>[!y3%w!y31S@x!#33:S@yf0!{s,X!{scS!s1,T!{~4!ws&U!{sJQ@Yf3!{p51If6!u]%zQ!u`3!{m0W!uK&Y!uKc!u@-U!ua4!uK&V!~@L{!#4r/!|?+f4!}7'{!}7/{!u@%!}73!v257!v2%|!xx&\!s5%}!v>>X!v>&Z!v>c!v3-V!vT4!}X,!v>J~!#4i9Z!#3T%X!#3T$A0!vX+5!vX'~!vX/~!sS%!vX0!#4gI!,Sm%5!,Sm$SA1!#4gf!,R\'5!'kg+5!,R\$5YO2SA2O2SA!,oOC5[O1O1SA4!#4gE!,R_9A2!sC-!#4g'A5!#4ga!,RW+A!,oJ4SA6!#4g>_!zm$A7!#4g1A8!#4g;A9f0!{j39!sl%:!s{&^!#HOA[!{g&]!{gcX!s1,Y!s1,W!{g0Z!{gKA;!{g/A1!{M+!&/~&A;!{M-A;!u@%!{M1!u\/\!u\&^!u\c!uQ-Z!ur4!{6,!u\J<!~E:^!}2&\!}2&=!uv+9!uv'<!uv/<!sS%!uv-!~CJ!,XZ%5!,XZ$SA>!~Cg!,WI'5!'m$+5!,WI$5]O2SA?O2SA!1>3C5_!~C%A!~CF!,WL9A?!sC-!~C,B!~Cb!,WD+A!1>-4SA!&vM?!,WG5SA!&vM;SAEf0!{,,^!{,&`!{,c[!s1,\!{84!wx&]!#@1K!}`->!zh+!&9l&!u$%a!u$c!tu-]!u>4!u$&^!}/LF!|L/!xB$_!|L1!|73b!|7&`!|7&G!u^+=Q1Q!#zN$AHg03baSAIQ!s%$!sV%=hg03ccSAJQ1~QA?O2O3Q>~Q!s6%1XO2SAKO3Q?N!s9$vQ@4O2SAL!t[+SAM!$4Y'!w+&!tL2!w++b!w+c!vy-^!wB4!~$,!w+JNQ?|!w++N!v,%@=!w+>!'zJ%5!'zJ1>QAHQ!vt/aQ=h!v_'!#3g&`!~h,!w$'!vu'!vj,!},%ef0O1QAMQ@RQ!#eV&9?QA!$9@&9>!#eN19?!#eN'AH!#eN%!#eI%AO!#<i&J!sP$>Q!5<s%<!sm$dO3QAHO3SAPQ9FQ1=QA!~n%!uq3!,b4%5!,b4$SAQ!ut+@f0!us0c!us6!,aU$5`!us9SA!0%T$O3i2^1b!yb$^!#]j%O6!tZ5!/MI%5!/MI1?!vC$!tX-b!tX6!'}2$5_!wM@g03d`SAS!#:AF!'wD%5!'wD$SAT!#:Af!'v3'5!'v3+5!'v3$5cO2SAUO2SA!1-xC5!'v3I5!'v39AU!sC-!#8R+!#:;_!'v$+A!1-mO5!'v$Kf@QAS!wx>!1Iz%5!1Iz$SAW!yX+A!#du,A!-_$&!53t9AO5SAY!xP\!1IA'5!/J<+5!'|c$5bO2SAZO2SA!336%!#Gc'BQ2[O2SA\Q2^O3SA]!sD3`O2SA^!xr0!1Ic5!sR%!y_$_!x|6!1Im0!sS%gO2SA`!y-'Z!sM-!#@D&a!y1d!1Io+A!33p0!tW%A^!&V%$Ab!y?81If!1|\$Ac!yH&!1J-CQARQ;!#3g&!#5%-Q9?Q!#4C'!xt?@O5SAd!xt\e!#4^/d!#4^5!,oa$5aO2SAeO2O3SAf!#4d&SAg!#6A+h!ye&cQAeO2SAi!yQ2A!yQ&j!yQ&k!sD3!yQ$l!yQ0c!#F`$mO1SAn!yW2A!yW&o!yW6bO2O1SAp!yZ/A!yZ&q!yZ'e!sP-r!#3e2SAs!y]\eQAh!y^'!#l3$SAt!ya$SAuO<SAv!yg'l!yg&w!tE,x!yj3B!yj%!#44&g!s5%z!#GI2{O2SA|O2SA}O2f0Q;6QAdQA}g03e:SA~!yU8!t|$f@Q2vp+05Yf8Q4`O:!sb$sQA|Q@gQ77!#o:&Q!$HV$f0Q4EQ4Mn0112^!'Dl&i2_1e!{;$_Q1OQ2Wf0O6SB0Q4Eg03fISB1!}GW!z]0e!z],AZ!zI$B2!#=a3B3QA[O<QAaO2f0O!${^$]i2`3Hc'!to$`!uV$xQA{Q@k!s2$vQAwg04ANSB4!tnC!v\+!1vk15eQAgQ!xV$Q=Hg03fhSB5!st_f!yT%Q>{g03h<SB6!stS!vg&,2HH!sz$!~B$!}Z'Q8{p+05[Q>@OCQ?COAQ?aOAg03iPSB7!z^&!#Gd-f!#Gdba!s1,b!s1,`!#Gd/c!#GdIg03inSB8Q@9Q2!#C^$1Q2of=Q2`O1SB!'\}$=Q2oO2SB:O6QAw!#E8%2o!|i$HQ1=f0!}8$!#Cx$QB:QA^!zw%;i2a1A!yS$aO4i2b2_!%>o$b!}V%f:f1g03k2SB<f1Q2vQ2wQ4`f0O5O2i2c2Hr!sU$c!s+$0SB=!%nn-i2d3Hms!t,$d!z`'e4__rc!s4$!|X%di2f4Hinv!s4$f!%>k$n211100001012!s/$0!#Lk$]i2g3Hf!tE%g!sSEh2H!5B0$h!sRC!#@d%!sL&0!sL-12=!sL$212_i2i4Hsok!s4$ii2j3Hfb!s3$ji2k3Hv!s3%ki2l5Hpin!ut%li2m4Hsc!%-P$mi2n4Hsc!sy%ni2o3Ch!v1%oi2p2E!s?%p!#Z\>!'TU:Q2WO1Q9:O2SB>Q9=Q!'R_KB!1r=%!'P@4B!1oy%!'OH'!'Nw<ei2q2H!vp%qf0O1Q3}Q9EO1!&ww%!'N_$3}Q9HO!$5A$@!za$!s@%XO3SB?!z1$l=SB@!%90%!5:C&!+/]&CQ1y!sS&AO1SBB!s<&!sT%AO1Q1\Q55Q1yg03l^SB!sA0!2/-0!s:-!#9b&Q!22-&!sB+Q4x!v+$!%:o0B!%;G&B!5/T$QBD!%;#/g03m;SBE!sU2Q1[!u6&2SBF!s~$!s7%!s~'C!s~+G!$i8$B!v9$!s~0bSBH!sU2QBA!u~&!uf+!5&+&!vK$!sc+nHSBI!sH3!sc+!tU+E!sA'!s5+!v?+!t/+!sJ+!s_/F!s;-B@p!&6N$o!x,0o!x,&JO!'U?%p!&?'$!w}%oQB!s7'o!ws&!s5/!wn-!s=,!%A~&!s1$!wq,p!&t=$oO2SB!4s|$QBK!%@h/QBE!sK,!sl$!+#x%!w_&o!sl&N!sl&L!wZ&L!wZ0QBH!sK,QBJ!wP+p+05!4jt&!wK+QBI!s>-!sT+!t7%!4ds$!s0$!w7-!s@,!sP,Q!s6,!$w5&!s%22s!'AO$nnSBMQ!'AJ&oZSBN!s1$40C!s-&d!%@z&BO!'@[&~O2SBPO3SB!'@t&!s\$Q!sH,}O2SBRO3SBSQ:RO3O3Q!t5'!sI&94O2SBT!sf'P!sM':IQ:S!&Mn$BUO2O2SBV!t|%Q!s/5!'BX2{O2SBW!s:'LQ:M!sz%!st$X!sm<!sA6!t{'!uX,SQ!'D0$!sB-!u4/!t8%!u%'Y!sn'!s/\!$lj$!#>A2!s$3!%G:1!&1|66Q<[O4SBZf6!%G`/3O2SB[!'Bu-!&9@;6!t,1Y!'CR/5!sg0!&2tO!s=9g041BSB\!$o1T4v!'1//O6SB]!$zLI!'V1$X!{Z%1fSB^!sw'!'An'M!'--$!s8'jO2SB_O3!$zq,!t8'c!u1UB_!u10SB`!suC!v?XZ!t42aO6SB!&7BD!&7d~!&7d+!$tkTg042I!zR$k!&ik2!u~D!&N3,!&L\,Ba!&L\-!&8eZ!s+$!&US6BAQ4E!#RI%Bc!#8+$f!#?|+f6!&@&%!#8,&!sG%3!#;[%d!s6&!58|%!sp,e!&@:&w!&MK$WQ1\f7!&^o$Bff6!#4C$g!&AQ+5!%GP$Bhf8O2SBi!s=&8!sY&j!'?^$!sV,6!sV$f8!t'+8!%O7$Bk!t'%!#<H&z!&;4$[f6!2p2'!u$$7!#;&,!s+J!$x4'!s+$!&Wv7f!,yW-1Sf9p!$/y$>!#;j$1f?f@fAfEp!-@@&np+04=!&NS0i2r2!%NB%ri2s2q!s2%si2t2H!%P[$ti2u2H!%Nu$ui2v2H!xt%vi2w2H!y-%wi2x2H!%Ow$x!s+$0i2y1q!s1$yi2z2H!#m%$zi2{2H!%Pl${i2|2H!#TR$|i2}2H!#I~$}!s+$]!#G/%`Q3}QB?O1ep!'mv-3}Q9JO1QB@Q2iQ1n!%|P$3d!&S:%yO!&SD&i!#B@/i!yc&l!#B@&!sd0e!sd2SBm!z\'iQBCQB!3_E&Q1n!s3,!#GG-!s;&Q>Y!#G@0!t3-f!t34!3]4$SB!#BH%Bo!%5}/QBEQ!sI&Q1[!u9&!#Bf'i!t,3g!t,4!3U#$SB!/8m%Bq!#C%2Q!sI&QBl!#GQ,!sz-h!sz4!3Sm$!#CB0Q!s<'!sm+!ti2i!sm4s!sW&s!#Gj-!s<'!sg5j!xL81CQB@!sH&k!sH-!#Lo'!sA%l!tB&t!#3w'!t;$t!sS$O!xA%!s3'!xA0!s;%!#L[2!s{%m!s{&u!sJ$SBvO!x1%v!so&!x1-!sI%Q!#LJ1!sm%n!sm&w!sm&!/3{%Bx!wq5!sI%!#LD/!sj%o!sj&!2W:$!wa3y!s]2!tI'40!s]&z!sG&z!wQ0!s<&!sW/1!wK/!#H%8!#DT,!#GA&BWO3!#GU3L!s:+:R!s=-N!#Cg'!#G]11|O2!sk'!#Fg-R!sU'U!x8$!#Dm'!#DO7<[!#C--SB{!#C~+Wf3!#CHdQ!#BUKXQ!%2s$:kO3!#B`'Q!#B[':iO3Q:c!#BCN!#Acmo!#D|1!uJI!'%o$:c!uJ9oQ:mO3Q4Z!uJN!u3W>n!u3<!%8Il!%]W$!%8IO!2c#'!#BR-b!#BL`Q!#BC2c!#5L'f!#5|&!#B?&5!#B?1Bl!#A}'!#;T'f4!s[0i!s[$!#5i-Bd!#BZ,|Q1VQ<cQ1[f4!#6G'HQ1Cf4!#C,2}!#@k'!#@}Of0f2f9f1p+043f8f7f>f?p+044!&[1/!%g`$!#b5$!%:v$v!s+$w!s+$!#?z$z!s+$!#@p$y!s+${!s+$|!s+$!#?]$!#@A$]!#>q,ng042lSB~Q1xp!-`t$!#;C+O1SC0eQC0g0444p+05GQ99O2g044VSC1!'@m%!s;%Q1WQ99!s6$O2Q9:O3!+8H%HQ9@!+9j$!sX+!+5J,!/CZ$5HO2SC!v~$WQC2!sJ$!$K5KQ!%2$,O5SC3!#dT2f3!#dCNf!,TgZ5!/<:'5!,Um+5!/<:$5MO2SC4O2SC!,TgC5!%6?$C6!$,4E!/<=9C4!sC-O!#f6%SC7!{u'!ua-j!ua]kQ2lQC!,Tl4SC8!t7&!$,D7!/<B5SC!+SB%!#h+4f!yK'!3AS+5!/Hy$5IO2SC:O2!'[O&!'Yn&M!&U+~!&U+7!sA&3i!sq'e!sq/!xH,!6N,$C;!#rf:!#>%%!$;R/C<O3SC=Q!+26+!+1m5Q9WQ?pO1SC>O4SC?!sH'}Q2jQ9~g045:Q1hg046BQ1xQC>O2SC@O2SCA!+1v,CB!s_/g047JSCCQ;LQ@7O4SCD!tH-oQ4{!+3a%?qO1SCEO4SCFQ!+35&hgQ=4Q;IQ8~Q1KQ8bO1SCGO3SCH!&S7%4{Q1hO3SC!x7$J!t&,!s[&!t&%rO1SCKO4SCLQ!+3c+CMO3SCNO3SCOO3SCPO3SCQO3SCRO3SCS!'gL+M!+3r+!z=$If>!+3r+I!we$H!x^'!+$N:!z3'B!%V>-n!sg%!+$D%!s3'!s_'>Q!+-L&Kp!+\g&8O!+-L5SCT!'dm>N!~T&!#zJ'!&[?~!&[?0!{<'jQ!{<AM!{<%U!{<PV!&Qk$CW!+-m/!'g<7CV!%Em$CXO!'g:8MQC<!+-X/C=Q9zQCR!xt0!+-X,LO1!s0,f=!+-X/!sB$!+-X0M!+-XCNO!+-X;LO!+-X2!s8%!%_T/1!#K29!++d~!++d?!s/'!&zr2!xD4!#hu<:Wf3Q:YO4f7!&sn6!#hV/!++O&7O2!++L3CY!#KrB!#IzW!#fj$8O2SCZ!#h'2C[!#dg~!#dg~!#I1&C!+=C'C\!'2_:9O6SC]O7SC^!tW+!'}k&!#dPbi2~4__x!/E8$~!s+$G!{R<B}Q!#cI':v!#bj&Bj!&|y%C_!'~'-50O2SC`f!x$$a!sO$k!'~#%Cb!#Wl'!sE%cf;O2SCdQCcQ1!'3B%9O!'}+29O2SCeQ1Wf9!'3M&V!sX%f8!#]D/!s+P!#clC!s+$~!s+$Gf0!#@t$3k!#Xs$Cf!#d-/p!-p+%!&\X$Mp!'3v,NO1f7f<p!/2T&ep+03lp!'3n'p+05?O@!#9n6g!#9nFCW!'}`DCV!'}`>!#7D$z!#7D/C?QCQ!#7D-!&a:$I!+Qi&p!/#k&!s'$k!#=G'3!3;[$!#=G%3j!#=G=3k!#=G63iQ!'|V%!s3'!%tF^!&]0<!#ncE!378+ChO7SCi!};+Ci!}3C!u|$VQ;xQ1[!+W/%SCj!zx%;z!%dX%!&Ao0!3:f&!y_$3lO2!y%7k!y%HX!'}`DCVQC>!y%AC?!y%1BQCPf4!#QS+:C!sL$AO2!s1&!'~Y-1!st4B!st1DQCO!|d$!sc&;L!sn+@!~C$!sg4D!sg1FQCN!#>~/!+nA/!s/+f<!#>|%!s@+!z_'!sI,!#>z:!+o6'!#>y3!ss+!#>x&!s7-!#>w'!#6N/!#=H%!'Q=-J!#vF$8<!s-&e!z:$:O2Q:QO3!+EC$Cl!$%|%!#b7A!#=E03QB[O4!#b/-!#=n1>l!sC0!#bXO!#=d]LO2SCm!#=d3n!#<VY!}~D!&#;&!#a9$:\Q4qO3!&#;$!'iP+Co!'R@[!tL@!%xh$!+A3'SCp!#>#:5O6SCq!tTy!#?U%!'J@'Cr!tT;6O6SCs!tT-!+>H&!#?PSGi304__p2pB0130!{q3!#`2$1!#`20!#5p&!&'7%55f3!%sL%!'d`'!#>N$!%}d$f4!+>Q&VQ<c!#|j$!#aC,!#>SB!#>;6GpB1130f0QCfQ4}!2]\+!#;%$!#34'7p!3E,%!#;C$l!'=L0!+6/D!#=P,4{!#=PDCE!#7MAF!#5n0JQCM!$93/!%z'U!+Kr[>nQ:]!&1+%!$+?H!'bU$!#i@'!z=/!+MH\!&2e&CGO2O3SCtQ!&H}'>n!sB&4{O2SCu!#l|'!uUJ<9!uU&!t818~!t8%!#k'+!%|@O!#Gf$>s!3N/$WQ<Ff1O!$+6/1!uC$SCw!#jz$!yP$!$+A&2!&_S%\f1!tW$SCx!#?A2!{T%!&sp$!#F9'f<!#X?0!,M@+!#=&%IO2SCy!tH$!s<,!#Un$z!tQ0QCz!tR'QCy!v+%!#=Z6J!zj1!#[x'!#=_-!,'`$C;QC;f;!#=S%C;Q!#=M'CU!#UC<!#XA&N!#XA${!#=P4C;!#=J'!s1$!#E5_=!#6&/!#DAPiO2SC|!#DA1!&9X3f0QC{p+05<!#D?6!#]/ICV!x9$!w]%!#3uBK!#3uALO4eQ!+B&$C=!+B&+!s$'!+@_+!sU$!+A8'CSO3O4SC}eQC}Q!+B$1NQCVO!+B$&CL!s/'!#bQ&!#c<&Q!#cg'!#d7'C?Q!+B-%C~!#XB&SD0!+B90NQCVQD0O4SD1eQD1Q!+B41Q!+B4$D!,J%>Q!+B4$D3!+B4$D4!sG6jO2SD5!$dH$D6!sG6lO2SD7!+B42D8!sQ52tO2SD9!+AV%L!sN%:!sN5;@O2SD;!sN&!#eR$D<!':2$D=O2SD>O2SD?O2SD@O2fKQ;6QD4QD@!+B1$D6QD?!+B1$D8QD>fB!s1$:QD=p+05D!s4$<Q!+A~$C!'KG1SDA!t`,!v\$!#d5+Q!#d5b!&#4K!#d5&kQ!#d57C{!#c~NDB!+BR5D3!uQ&DBQ!+BJ4D5!sD-!+BB3D7!sD-!+B:3D9!sD-!+B23!xF$!sD'!+B&9DCeQDCeQ;NQDB!y&&QO3SDDeQD!x,$!+<t$!+<S$!+<8$!+;t4!yE$E!#r$%M!'nx$DFO2SDG!sQ3NO2SDH!sQ&N!sQ&IO2SD!/s^&<T!sD&LQ;hO2SDKO2SDL!so/!#v{+O2SDMQ1[!s8,!sy&!t6$O!tL23!|P$P!#Z'%lQ1KQ;TO1SDQO2SDRO2SD!5>w$VQ7CQ1[!x{,;VO2SDTO2SDU!tX0C6O2SDVQ1[QC6Q@!|=$WO2SDX!|T&YO2SDZO2SD[O2SD\O2SD]O2SD^O2SD_O2SD`O2SDa!+:J3!'~<+!'A%'!+/%7Q<3Q!+3n1!+'k3SDb!x;$[QDaQ!+3q0Q<;Q!+092h!t69>Q<?f0Q!++|,h!t75c!t-$]QD`Q!+,#GJ!t:9AQ!+%p5J!t=5d!t=$_QD_Q!+%sHP!t>9EQ!'~~6P!t?5eQ;6QDGQD^!s/$EQDFp+05>!#l`A!'t~,!#iiD!#hp~!#hpN!#ga,!'{\&O!'rkf!#gYHC_QCbQCd!#f[%8!#Np$c!#f@+Wf8f!+4~&f7!~X&f!#fF~!#fF%n!#_z$Dg!#fF3!#rv&!-Z0$5Pp+05Np+05Of:f?p!'`0%3hp!/QH%5Ap+05BO?!y}1!yq$JQD]!s/$HQDI!{;2!'|T$P!t<,!$aW%!st%!zs0SDh!zZB!#\L1BRQ:S!$^}&Di!sE&!s/]!$]i8!{uN!#eEE<!&X5+!{9B!|i~!|iZ!sH:!'~P,!'|z0!}7~!}7'!#K'$\f!'p@%!#Ia$f5!#Yk1!#Pm'7!$Ul$Dj!#r<,7!#Q8,C`!#qO$!sS$9!'qA$4!sF-Bh!sF1!+qh%!~H&ef<!~A$!~c%!#r@&SDkQ!~K~Gf0Q!~>7!~&$!~C1!~>$Pf5!~@;!~;8LQD\Q;6Q<TQDK!#9{&UQ!'}'&!sz$;O!'R16<WQ!'{&&!sL$!'}Q1O4SDl!t1$OQD[!s/$MQDN!~a?!'rt?<[f3!'yH$!,'PD6Q:YO4SDm!$g6P!#}#~!#}#eC\Q<RO7SD!#h8+!'zX&O!+/A}B|!|+&<`!+yU&:t!+xg%Do!#|?+!$a0%Bf!#|?%Dp!}+,!sB&Dj!#|2%DqQ1VQ:zf:O2SDrQ:{Q:y!|Lp!|F?!#;T$!|K,!|?:B!$`70!zx_6!zxK!$-J%!zu~!zu}!zV/d!zV~!zV,DoQDpQDqQDrQ:z!$&['8!#B~&!#7>w!#78?!ypI@!#76$>!#6-2sQ;6QDSQDZ!s/$PQDR!#BN1D!/z]+oO!+MT~!+MT+ChO!+EgUDQ!+5`K!xS1Vf1Q!$#K$[f1!sm$!wf4!+;0-3nO2!v1;O4SDt!vh$UQDYQ;6Q7CQDT!#NV2D!$Ks-1T!vu:!#r^3!s%'!#F42WQ!#{5'SDu!#EV&!s/\!#F4A!#3K-BZf6QDm!#3c3B!#4/'!#3^P!#zpD!#oC[:_!+eJ$DvQ!'Em'29O2SDw!#o0MDw!+Td$DxQ!,>8-!#yz[<RQ!#|6G!,>C[!uTJ!uF&c!uFM!t`9!,A8B!wD%!t6O!#@$9pQC]!sd]!#}c;:O6SDy!t#-<2!#KGqGpB0130i314__p3!s4$1!~L?BeQDoQ1Vf8!#JE%2Q55f5!#}|14=Q!$>4%j!#K#+!${,$Bk!#Jq+!#~H,8O2!#J}$VQCcf>!#VJ'V!$=mQ!#:bIpB113!sV$31!#:n$4}Q7C!#:t/!#~z0!%8z%!$##'!#:x$1T!#:}0l!#7,$!$=`0!#K0$XQ!'13$DVQD!#b921[!#uL+QO1O1SDz!$`q$Dzp+05?!#;2~!#;2,:<!#;2V@>!#;2^|!#;2&@>!#;2>QDz!v,;!+;Z7!s$%!#gK/!+;['!&R=~!&R=0!#o=&lQ!#o=86!#o=O{!+<+$D!-#f%D|!+:a9D{!+<+$D}!sO&}!sO>qO2SD!-Tn%D~!+<+9D{!+<+$E0!sO%E0!sx>sO2SE!-O&%E1!+;[9D{!+<+$E!#an$QE2!sO>uO2SE3!sO&3!+<+9D{!+<+$E!-$3%E4!sx=?pO2SE5!sO&5!#C5$!sO8qO2SE!%/|$QE6!ul=?!v=$7!sO&7!{{%!+=O6!s$%SE8eQE8eQ<pQD{Q!&dG$!&mRs?pQDQO4SE9!s@4q!+=Y$E:!s@4rQ@>O4SE;!&en;SE<O2SE=eQE=Q<}Q!+<Q'!&V}~!&V}0!|g'mQ!|g8!#6L'PO1O1!|sN!+=-$E>eQE>Q;6!+8[+R!uY&T!uYc!uN-P!uo4!#MQ+!uY,n!uY9Dz!#3BNE?Q!+:h'CI!+<Z$E@O4SE!+;:0RQE?Q=9O4SEB!s?5!si,H!si&CO4SED!si6=O4SEE!#v|$EFO2SE!+;Y/8|O2Q!'P\$1!+,P'!#:p[!+;>Y!$8G,!#:WO!+;50!$5Y$!#:X7!#y%+fO3SEH!#=[m!'BgJ!'OZ$!'BYQ!td&!'BV$?!$B%$!uW9<!uW0I!#=,2!#~h'\Q:CQE?!$9-$EJ!$9-0EJ!$9-%!+5s+E?QCI!+5s5E@O3!'5P+!z%$!'5P'E@O3SE!'Ly%E?QE!'Ly5E!'Ly$EBQE!+:M3N!+:M3N!+:M>Pp+05=!#gB7=`Q!+9,&!sL$9!#gB3EL!v;7vO2SEM!+900EM!+903E?!+90/!+8z-!}3%d!uz+!+8l6EB!uz%DQEF!uz,90!tA+!#4c'!$>2$!}V~!}V8!$Av+!}KXCx!zk;!$#h0R!#G{o!,%^,!uY@!$E]%!}FYGQ1WQCw!}F>F!uY?!}H8;IO2SEN!$C5%!z3'N!xj,!}H-H!}H7C!}H>CO3SEO!}H,O!zL6!$'Q$EE!#M6%!+?n$!'oQ4RQ!+?V/EP!}J+=oQ!+;F-fO2SE!'f^0!+;F$EPQ=u!'Rr+R!+9u-Q=wQ=xQ!#7I6Q=zQ={Q!#530!'dt%!+2z$<f1Q>DQ>7Q!+,<4!,Md$2SERO1SES!wD&43QER!s>%T!'J[f!t9$]!%cP$EU!t3%!s9$O2Q!'~>1_!%dT/!s+%SEVQ>fQ!%3$&4>O2SE!6|o$SEX!se&EWO2Q>\!ss+!sU,@O2!$St5SEY!+#;+!6`j&SE!'G]$X!s>,!+#;7]O!+#;7E[!#W=/!}]3!#mi62!#a<+!$]x/!+#[/E\!~>C!'~0,!sH:!$^Q9B`!%=T~B!,zd'!$\&/>pO8O8SE]!$ZUT!w#0>rQ!%;h&!$Y_&1Wf3!+qH$[f4Q<]!wj5^!#Z+?!$15'4A!xP$!s0%!'~{$B!'~{%@fMp+04BO7SE_!},-!'OJei32!'}_&9pB213!#=0$!'O\CSE`!#O\/!#@E$28O2SEa!#@X-!'}JCRQ1QQEaO1Q!'}5:!#=[$!'}5,!'}#-!sC$!'|q&!s1%!#6R4E!'OF-Q!'O?'!sb$!'Nh$E!'Nq'!'O4&EC!s8'=Q!'N{+SEbO4SEceQEcQ!'Nt+!'1T&s!&0,&!s/+!'K@&O3SEdQ2!'Jh+!'K70!'K+6C>O2SEe!s?6EO2!s<6KO2Q!'KI&!t?%fQ;QQE<QEbp!&eK,!#NdU!&wuK!#Nd&oQ!#Nd7!#Q?'R!#Q?DSEg!'L&5SQ2NQ!'K}%<O1SE!u'$!'Fo$!'K}-{Q2!'IV+!'Ku'!'Km'!'Ke'!'K]'!'KU'!'KM=CK!sJ'6QCE!$qV$!s7$g049NQ@7!s9%!'Gl?EiQ@<Q?!#Wy'!#X3i!#Wz'!#Wi'E;Q!'=]4!s$%Q!'=?$CIQ!'=c1CHQ!'=l+!'=Z&SEj!s],@B!#RU%!sT%CIO4Q@CO3QE!{\$!';|@;IQ8~!';|&CK!'<WI4{!sY+E!sY5@GQC>O4Q@HO3SE!}_%9SElQD0Q4LQ!'<T3!s@$O4SEmO!'<T%Q!'<O1EdQEfQ!'<J'E<!#@S%EgO2QEb!'<J/Em!'<J$Q!'8[<!&~w~!&~w:!sA&40Q!}=8@j!#X{OnQ@XQElO1SEo!'8z7Q@ZQ@[QE!&$U$2jO3SEp!$T_%@]Q@oO3SEq!#;N,!'#d2EnQEl!&u9+!'#J+!'',&EnQ@_!tR&rO!&Xt%E!'#R&b!s@&sO!'8+NW!wUc!wJ-S!wk4!wU&T!wU/1!wU9!#5l'T!#`,QSEtQ!wY0!w</!$^M$!/og%SEu!wE<UQEt!wE/!%Pv,!/ur%5!/ur$SEv!w_5tQ!wW-t!sv&!wO9!%R;>!&zu,1Q9=!&RV&EwO!&7$32!4Wd$SExQ!'%q-!sC,!z>$yQ!'%/'!'$[<f!'4h3!&~9~!&~90!y''3!y'BV!y'Tz!y'=@wO3SE{!xz<WQEz!}A0q!x`5z!x`/z!s\&!x`3!vs0!&~n~!&~n0!vs'4!vs9@t!vgP|QEo!'5q,!vg+2yQ@}O3SE}!vg<XQE|!vg/!'#c,!'5N&E|!vg/|!s\&!vg1!|A?A1Q!|,1ExQ!&}%-EyQ!&|1'!&{]<!'1C-\!wncW!s1,X!wy4!wn&Y!wn/6!wn9!{c+Y!#noREo!'1x,!{`,zQA7O3SE~!ww<!&}q~!&}q8!uz'7!uzBZ!~_SF0!z80!&~N+!'2O&F0!z8-F0!uu%!z83!va3!'2F&`!#9H%F1!vj<!'##~!'##8!vj'8!vj9A4!v^P2!v^0!'#6+!$o<&F2!v^/2!ui%!v^0!}n@>!}n6B!}n1!&Ja&!&{3<!'-J$!we+!'-A'!3BK%SF3!we<_!&y]~!&y]7!we';!we9!{Q+^!{QT4!wq0!&|?+!'-y&F4!wq/4!uu%!wq1!v9/`!&xj~!&xj7!v9'<!v99AA!v,P5!v,0!&{@+!$vR&F5!v,/5!ui%!v,-!zv@Q!zv51!&d>Tf1QA!'Se8!&fT02dQ!&f2,2hQ!&en-SF6!|?0!tVZu!%l,&F!%m>&!%l,1!&e13F!#<7?!y]'b!y]&d!y]c_!s1,`!yh4!y]&a!y]/>!y]9!|p+a!#<?S!yf-!&nR+!'--0e!u]c!uR-a!us4!u]&b!u]/?!u]Bb!#3OS9!|#/9p+05c!|#1!uy%!&wE+!'-I$<O1SF:QA!3BV$O3SF;!',V2!sY2!&dp~!&dp9!vT'@!vT9Am!vHP<QEh!vH+<p!{M$@<!vH4T!um+>QF:QB!3$>$!|]'!',+$F;!',+/=QF!+D9&9<O!',+1=!',+'F:O!',+-!}d&!',%%<Q!',%+<!',%$F:O3!&fl%F:!~7$!#RF2!1a\%5!1a\$SF!#>1+!'+~$!sB%!&uf4!1`w$5!1`w$3SF>!uZ+!'+c&=!'+c8!3H}%5!yM%SF?!t?+?Q9=!t@&f!&oI,U!t/%@!w''!'+=Hk!t5&i!t5&A!#7hfk!%~2'!1]I+5!3@_$5gO2SFBO2SFC!%~2CiO!+6h$FD!#8E1!%~24!+UD$FEO!%~53FB!sF-F!#8o-G!#8oak!%~-'F!7~d4SFH!#9#8!#Bc$m!%~-5FI!#908!'+OB!5D/%5!5D/$SFJ!yA+A!#Xw+!v`%!'+0$!xCX!5C/'5!3E|+5!5C/$5fO2SFKO2SFL!xC%!''p-!''f1!5C/%SFM!xC/!''_7g!w{%N!xC+!''X'FK!sF-O!xC'SFPO2SFQ!xFb!5C3+FL!xF,SFRO<QAbO2SFS!xI6!''M'!5C95SFT!xI1QF>Q!''P'!#3S-Q9=Q!#3''!vh$d!wx\i!#3+%h!#4F5!1m9$5eO2SF!#3@%V!xM&gQFUO2SFWO<SFX!tR$!'&[,!'&Q1g!x:%YO1SFZO3SF[!sQ-!'&J6f!wz%\O3SF!#7?&!'&C'FU!sI-^O3SF_O2SF`O2SFaO2SF!'/q'SFc!xN\iQFV!xO'W!xO$SFd!xR&eO<Q!'&>,Ff!xR1!}u'!1mn5SFgO2SFhO2SFi!'&2,FiQ!'&,=if@Q2wp+05]!'&,,FcQFhQEx!s2$XQFbQ!&}dci!xx$!xN'!&}d%_Q>@OCSFj!tz$kQFaQ!&}a%j!#?o/j!#?obe!s1,f!s1,d!#?o/g!#?o-D!#?o8FY!#?oOkQB8QEiQ!3qx%1!y}$]O1SFlf=Q2[O!/U6$=QFlO2!/Dr%!us$Fl!#>O+lQ!&~=-^!#=R&!#?~-FlQ2^!++T&]!#?~1Fl!#?~'2^!#?~0A\f0O!$,<$a!xZ$[QF`Q!'&+1!u<,!'$F&FZQ!'$?'FZ!u0$F[!t}'M!t}/FD!t}+!sU&MO2!'$D%!tE-]QF_!tE'o!tE4c!tE'\f=Q2c!vS,\!tI%]!tI'N!tI0E!tI3NO2QA_!tI-!t@&q!t@4g!t@'^f=Q2g!t@,^!t@%_!t@'O!t@0F!t@3OO2QA`!t@,!$'h&!sL$b!uq$fQFgQEy!'4#&WQ!'4#-MQ4E!'4#0!s`$!'3z$jf0O6Q4EQ!'3rWj!#7C%i!#7C+FK!#7/$mQ!#9a'!'3Y+!tG$`!'+|+Q!'+w$w!'+w-!sJ$!'+q%!$_|-!sh$!'+g%!s+$!'+_%!s+$f!''VGg!sLH!'+Ji!s+$i!s+$j!s+$!'+T$l!s+$m!s+$n!#W->C3!#FD4!&C--EyQ!&B+'!&A[<ei332LbpB0133!+8G$WQC:p+05J!&AV~!&AVU!#5i:!#5e1nO3SFo!&A'5!&@j'!&@:/WQ!&@5,Fp!$$c'3SFqO3SFrO3SFsO3SFtQ!&<^~!&<^j!vDJu!$S;$Fv!&<3DFu!$PR$Fw!%`L;Fn!&<3/FoQ9zQFsQ!&,?HFv!&,?DFu!&,?@Fn!&,?/FoQC?QFrQ!&$fHFw!&$fDFu!&$f@Fn!&$f/FoQCBQFq!&$f1Fn!&$f'Fn!&$f=Fn!&$f/FoQ!zZ,!$n|$!sh%@7!ss+;LO2!tb5Fp!%e++Fo!%e+-!%d~-Fn!{y'wQFtO3O4SFxeQFx!%d~4Fu!%d~'FpQC~O3SFy!%dD2FuQFyO4SFzeQFzQ!%`\~!%`\V!|3J{!%`@>F{!%`@>F{!%`@>F{!%`@>F{!%`@>F{!%`@;F|eQF|eQ;NQF{p!%`@+F}eQF}Q!%`@=!%_s$!%_N$!%_6$!%^_$DS!$eC$F~O2SG0O2SG1O2SG2O2SG3O2SG4O2SG5O2Q!%\4'G5Q!%[/'G4Q!%Y|'G3Q!%Xo'G2Q!%Xo8p!$~_1!%2#1:L!%Q5+Q!&-6@B{f4!%=q5B[!s=/!%1#D!%yY@KQ!-LS-!$NPB!%>SE!%E<;!&%v/!$|rQ!%+787O6Q!-X#/!%PX+!%+1W!%'}%!%'l6!%'[$!-kk'B}Q1VQ<b!%F9$!%'}$f4!%'I&[f4!-NGB!%&o<!&&I+!$WU'PO2SG6!%=<&!~p&!%Yz-Of5f:p!%E8+!$O}$!%&G0JQG1Q!%Yf'!%Y+,p!%-P7!%`c~!%`c~!%`c,!sj;!-AFC!-Vl[DyQ!-U|=O!%X&n!zh<!s%'!%bD1CcQDkQ1Vf?!/Gi$!%b8'8!-V2N!{%I!%Vn5!{;+!{-$!#;K'p,!%VwC!%Fj>!{T%A!{T6LQG0Q!%V$'F~Q!%G+'4MQDt!%/@7Q1!%/<~!%/<O!#=uHG7!%-x$G!,j-%G8!%&g9G7!%-x$G9!sO&9!sO>qO2SG:!sO&:!%-x9G7!%-x$G;!sO&;!sx>sO2SG!%]|%G<!%,U9G7!%-x$G=!sO&=!sO>uO2SG!%:m$QG>!%-x9G7!%-x$G!:,U$QG?!sx=?!v=$!9n+$QG@!%-x&!%,~6SGAeQGAeQ<pQG7Q!$Tms!%,56SGBO2SGCeQGC!%,1~!%,1H!z\H!%+a$GDeQGDQ!%+a~!%+aO!|gJEQ=6O4SGFQ!%'I0GE!%+4$GG!s?6=O4SGH!s?6@O4SGI!s?6CO4SGJ!#Ew$GKO2SGLO2SGM!%+A$=IQ!-@I&Q=MQ=P!$q>1SG!%c~%Q=TQ=VQ!%#NBGE!#S9$G!'SO$SGPO2SGQ!$ez%GO!-;3,GR!$u5%GE!-;-/=]!$eH-GEQ!-:e&!s1%!$eH3GFeQ;6QGGQGMQ!$}s4GE!#TG$GS!$}s0GS!$}s3GE!$}s=GE!$}s'!s1%!tW5G!tW%HQGLQ!$i&4G!9?~$SGT!tR,O!$i&IGT!$i&?GE!$i&=GE!$i&'!s1%!u/5H!u/%IQGKQ;6Q!,fV$!,Rz4RQ!,fC/GUO!$xV&?3Q?6Q!$xI4>}QGUQ!,b;-R!,b;-Q?8Q?9!$xI8?;Q?<!$xI8!,]q$<f1Q!,Z{$ESQ!$wrgEUQEVQEXQEYQEZQ!$uHA!$tgD!,Yl,!$rmc?GQ!$r<BQ!$qgrp!$q[M!{T61hO2SGVO2QGR!{D%!yi71QQGVO1Q!,YU:!{D%!,YU,!,YG-!sC$!,Y9&!s1%!{D5I!{D%J!%$t%!,Xu$!,Co4RQ!,Xb/GW!{D,QQ?R!{D6?MQGWQ!,T[-R!,T[%!#64'?UQ?!#642Q!,O_$!,O9$!{+$bQ?^!{+~!{+bc!{+ne!{+~!{+m!#:O-!,J?C!{%%PO1Q!,J/:!{%%!,J/,!,Iy-!{%%h!{%,!,Ik5GJ!,Ik0!$yM-GEQ?lO4SGXeQGX!$xv=?uO3SG!$RD$!$xfEEe!$x/'SGZQ;QQGB!,DR%!$x'~!$x'5!#B-:SG[!$w[=!,DR9!,DE4!$wNa!s/+!,C`'C@!$w<@G\Q@=Q?qQ!#IMs!$w&6Q@AQ!,4f$EkO9SG]QFy!$t[7!s@$O4SG^O!$t[9GYQGZ!$t[+GB!$t[%G[!,2#4G^!$t[~!$t[f!#HuI_Q@XQG]O1SG`!$t?>G`O2!$t?&GaQ!$t1?G_QG]!$t1>G_Q@_!tD&bO!$F~%G_p!$t1&!s@%c!$t1~!$t1h!w'JdQ!v{0GaQ!$sJ?Gd!v^/!$s05GdQ!vV-d!s\&!,+q9@y!$qQ~!$qQM!vKJe!vK5!$ps>Ge!z'0!$ps4Ge!vK/e!s\&c!$ps~!$psW!v=JfQG`!$pW,GaQ!$pI?Gf!v=/!$pI5Gf!v=/f!s\&!+t`1A9!$oB~!$oBG!#Y$HG`!$nr,GaQ!$nd~!$nd^!x[Jg!x'0!$n<4Gg!x'/g!uM%G!+ye7GaQ!$m}~!$m}^!v'Jh!v'0!$ma4Gh!v'/h!uM%!v'0QAE!$lZ$GaQ!$lC~!$lC^!v'Ji!v'0!$ks4Gi!v'/i!uM%Gc!$ks~!$ks[!uiJj!ui0!$kW4Gj!ui/j!uM%Gc!$kWJ!+`+3!$j6-@kQ!$iN'!$i-~!$i-i!#6'I]!$h^~!$h^]!y#Jk!x^/kp+05c!x^1!uQ%!$g[-AHQA!$[D$O3SGl!$h-~!$h-c!u|Jm!+nk,Gm!z1%!+nk4!$gj/AHQB!sF'!{;%!$gj$GlQAOQ!+l`7!$fF3QAIQF>!+U=3Gn!s~+!+ks6!$et0!+k\&F@!+k69!$er>FA!}i6G!}i1!$b8&!$agOFJQ!+fb&!+fF'!$^i-@kQ!$]n'!$]E3GnQ!$]E9?Q!v:+Q!$]E'!+aSWi!vU'V!+a#'Go!wH,pQFWO<Q!$[I,Gq!u-&!t:WGpQFeO<SGr!$[6-GsQFgO2SGtO2SGu!$Ze,Gu!$ZeCvp!$Ze1GqQGtQ@gQB0!$P6_!v4$m!yc4FLO<QFP!$P45;6Q!u@$!+\`%!uZ$Q!+\[]iQGoQFd!+\[$Q!+\V]iQFV!$_[$Q>{QFj!+[O+Q!+[J7!$\g~!$\g;!#9]HB8QG\!+[R-QB9Q!+[@&B!/f=$a!$Vi'!+Z/0!sC$!$T?~!$T?~!$T?X!#5'3!$T?-@k!$T?Gp!$T9'n2002!$Z5$0102!u,$!s'$i342b!u+$3!w+%^i353Hsz!s9$!+8~$!+ZnYj!+Zn&Gv!+ZnOGv!+Zn:Gv!+ZnL!s/$q!ur$1!uq$12!uq&12_1112J!ue%!s+$!7QDI5!2ov%5!2ov8!'X;$Dp+05!|D$!2ovL5!2ov25!2ov+5!2ov$5!2ov&Gw!'xiZ!2ov'5!2ov+5!2ov$5CO2SGxO2SGy!$y]C!2ovI5!2ov9Gx!sC-!x-,!xY2w!'xdZ!2ov+GyQ!,##N!2ovMei363A16!|3$6i373Z9!s3%7i383C!s@&8i393C4!|m%9i3:3C5!s@%:!s+%i3;3P20!}^$;i3<2P9!s2$<!#3g'0!#458i3=2P!t]$3=!#4;6!sR1>2P8!sR$>!sR?2!sR$?3FRI!tl$?i3@3Pzf!s3$@i3A3Pza!s3$Ai3B3Pin!s3$Bi3C5Pstrm!s5$Ci3D2PS!s2$Di3E3MO!s?%Ei3F1T!s1$Fi3G3MZ!s>%G!s9'H3_H!uu%Hi3I3HGR!s3$Ii3J3_H!u7%J!ucEK3_H7!sS$K!sSEL3_H6!sS$L!sSEM3_H5!sS$M!sSC!x-EN3_H4!ss$N!sSEO3_H!&Qs$O!sSEP3_H!y1%P!sSEQ3_H1!sS$Q!uwER3_!+jA$3R!sSC!s+$b!z,ES3Hfl!xp$Si3T3HIN!t-$Ti3U4HOUT!s4$U!u>EV5H!zA%013V!u@EW3HPB!sS$W!sSEX3HHD!sS$X!sSEY3HPV!sS$Y!sSEZ2HW!sR$Z!sRE[2HS!sR$[!sRE\3Hsp!sS$\!sS=i3]2RF!wB$]i3^2Ch!s2$^i3_2Cp!s2$_i3`2Cw!s2$`i3a3Hol!s}$ai3b3Hao!s3$b!weEc4Eout!sT$c!sTEd3Ein!sS$d!ubEe2Lh!sR$e!sREf2L!v5%f!sREg2Lw!sR$g!{+Eh2HC!sR$!tX%Oi3i2MF!s2$i!|8G!}`-!sL?!}YFj3HR!tY%j!sSC!wNC!sl$R!sLG2!xpFk2Zs!sx$k!tFH^!v/H_!sLH`!x/C!v{%i3l2MP!s2$l!w/Em2M!}E%m!tRH!#6/Ci3n3Hp!$v<$n!syG!#6\@!sy%o3Har!sy$o!sSEp3Hsc!sS$p!sS'1!{X<q4El!16_$3qi3r3Eh!s3%r!xxEs3Ew!sS%s!sS=i3t3HS!#;:$ti3u3HRZ!s3$u!t/Ev2H!#8&$v!u>+0!u>;w4AG!#BS%wi3x3AG!t5%x!vNEy3AG!xq%y!ywCi3z5Wlbs!#D8$zi3{5E!1NX$213!+Fa$@i3|5R!s;+!+Fp$o!t:$bi3}2A!$\X$}!t9E~4_H1!#>?$~i403Rh!xD$40!vXC!s+$!y?E414_H11!sz$1!sTE24_H1!s4$42!|9HH!sLHJ!sLHK!sLHL!sLHM!sLHN!sLHO!sLH!#8di!sL$!#C8e!x>%32G8pB0143!sRE42G!y>%4!sRE52G!y<%5!sR?!{I$463Had!sS$6i472Hl!s2$7i482Hp!s2$8i492Hb!s2$9i4:2GA!s2$:i4;2GC!s2$;i4<2E!|f$4<i4=3P1!~h$4=i4>3P1!u]%>i4?3HR!sM%?i4@3HDI!s3$@i4A1h!s1$Ai4B1!s|%Bi4C1N!s1$Ci4D1E!s1$Di4E1!sj%Ei4F3lft!s3$Fi4G3beg!s3$Gi4H1Y!s1$!,:+$Ii4I2m!va%Ii4J4regs!s4$Jo").
Qed.

(** +0x9a0 (back from the final crc32 call with a0 = the crc): adler := a0, a0 := strm, gzindex := 0, status :=
    NAME_STATE, +0x9b8 *)
Lemma fin_cp : forall regs m1 m Y v,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x950)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x968)) : word) M s6p_rom)
    /\ DI m1 M (set_status (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) 0) NAME_STATE) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]
                               | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(* ===== the model facts of a trip and of the final copy (       's text) ===== *)

Lemma SI_gz : forall Y beg v, SI Y beg -> SI (set_gzindex Y v) beg.
Proof using . intros Y beg v H. destruct Y. exact H. Qed.

(** the copied extra bytes are bytes: pending can move past them *)
Lemma SI_cx : forall h l Y beg c, gzh_extra h = Some l -> SI Y beg ->
  (forall i, 0 <= i < Z.land (gzh_extra_len h) 65535 -> 0 <= buf_get l i < 256) ->
  0 <= ds_gzindex Y -> ds_gzindex Y + c <= Z.land (gzh_extra_len h) 65535 -> 0 <= c -> ds_pending Y + c <= PBL ->
  SI (set_pending (copy_extra h Y c) (ds_pending Y + c)) beg.
Proof using .
  intros h l Y beg c EX (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Bs Hg0 Hg1 Hc Hpc.
  unfold Defl6x_2np.SI, copy_extra. rewrite EX. cbv beta iota zeta.
  split; [clear - HY; destruct Y; exact HY|].
  dsred. rewrite arr_len_upd.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
  intros i Hi. rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Hlen.
  unfold buf_take, zlength. rewrite length_map, length_seq, Z2Nat.id by lia.
  destruct (Z.leb_spec (ds_pending Y) i), (Z.ltb_spec i (ds_pending Y + c)), (Z.leb_spec 0 i), (Z.ltb_spec i PBL);
    cbn [andb]; try (apply Hby; lia); try lia.
  rewrite nth_map_seq0 by lia. cbv beta. apply Bs. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma ex_trip_eq : forall h Y beg c, c = ds_pending_buf_size Y - ds_pending Y -> 0 <= c < 2 ^ 32 ->
  ex_trip h Y beg
  = set_gzindex (hcrc_update h (set_pending (copy_extra h Y c) (ds_pending Y + c)) beg) (ds_gzindex Y + c).
Proof using .
  intros h Y beg c Ec Hc. unfold ex_trip. rewrite <- Ec, (wrap32_small c Hc). cbv zeta.
  assert (E1 : ds_pending_buf_size (copy_extra h Y c) = ds_pending Y + c) by (unfold copy_extra; dsred; lia).
  rewrite E1. f_equal.
  unfold hcrc_update; match goal with |- context [if ?b then _ else _] => destruct b end;
    unfold crc_pending, copy_extra; dsred; reflexivity.
Qed.

Lemma extra_loopm_S : forall n h s beg lft, extra_loopm (Datatypes.S n) h s beg lft =
  if ds_pending_buf_size s <? ds_pending s + lft then
    let x := flush_pending (ex_trip h s beg) in
    if negb (ds_pending x =? 0) then inr x
    else extra_loopm n h x 0 (wrap32 (lft - wrap32 (ds_pending_buf_size s - ds_pending s)))
  else inl (s, beg, lft).
Proof using . reflexivity. Qed.

Lemma extra_loopm_stop : forall n h s beg lft, ds_pending s + lft <= ds_pending_buf_size s ->
  extra_loopm n h s beg lft = inl (s, beg, lft).
Proof.
  intros [|n] h s beg lft H; [reflexivity|]. rewrite extra_loopm_S, (proj2 (Z.ltb_ge _ _) H). reflexivity.
Qed.

(** the final copy, HCRC_UPDATE(beg), gzindex := 0, status := NAME_STATE (the inl arm of [gzx_extra]) *)
Definition ex_fin (h : gz_header) (Y : deflate_state) (beg lft : Z) : deflate_state :=
  let s1 := copy_extra h Y lft in
  let s1 := set_pending s1 (ds_pending s1 + lft) in
  set_status (set_gzindex (hcrc_update h s1 beg) 0) NAME_STATE.

(** the registers EXTRA_STATE's P run may change (zlib 1.4,                   ): the caller-saved set and s2 .. s5
    (1.3.1: s2, s3, s5 .. s8); inside Defl6x_Tp.STEPP's frame *)
Definition EX_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 28; 29; 30; 31]%bv.
(** the first trip's, a loop trip's and the final copy's (each keeps the registers the next step reads: s2 = left
    through all three, s4 = the first copy through the first trip, s3 = the copy through a loop trip) *)
Definition T1_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 21; 28; 29; 30; 31]%bv.
Definition LP_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 20; 21; 28; 29; 30; 31]%bv.
Definition FIN_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 28; 29; 30; 31]%bv.

(* ===== the first trip: memcpy (from ex_somep) .. the flush, back at +0x824 ===== *)

Lemma t1_gop : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y (ds_pending Y) -> PBL < 2 ^ 31 -> 0 < PB -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + (PBL - ds_pending Y) <= Z.land (gzh_extra_len h) 65535 ->
  getr regs 1 = ((waddr! (AddrP.f_deflate + 0x73c)) : word) -> getr regs 10 = zw (PB + ds_pending Y) ->
  getr regs 11 = zw (E + ds_gzindex Y) -> getr regs 12 = zw (PBL - ds_pending Y) ->
  getr regs 20 = zw (PBL - ds_pending Y) -> getr regs 19 = zw (ds_pending Y) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x7fc)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending (ex_trip h Y (ds_pending Y))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ SI (ex_trip h Y (ds_pending Y)) (ds_pending Y) /\ ds_pending (ex_trip h Y (ds_pending Y)) = PBL
    /\ ds_gzhead (ex_trip h Y (ds_pending Y)) = G
    /\ ds_gzindex (ex_trip h Y (ds_pending Y)) = ds_gzindex Y + (PBL - ds_pending Y)
    /\ (forall r : reg, reg_in r T1_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI HPL UPB Hg0 Hg1 P1 P10 P11 P12 P20 P19.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & _ & _).
  rewrite (ex_trip_eq h Y (ds_pending Y) (PBL - ds_pending Y) ltac:(lia) ltac:(lia)).
  replace (ds_pending Y + (PBL - ds_pending Y)) with PBL by lia.
  destruct (call_mcxp regs m1 m Y G E N C h l (PBL - ds_pending Y) _ HDI P1 ltac:(apply ret_ok_even; reflexivity)
              P10 P11 P12 GC GA EX Hg0 Hg1 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R1) by (hregs_via HRG Hfr1).
  pose proof (SI_cx h l Y (ds_pending Y) (PBL - ds_pending Y) EX HSI Be Hg0 Hg1 ltac:(lia) ltac:(lia)) as SIx.
  replace (ds_pending Y + (PBL - ds_pending Y)) with PBL in SIx by lia.
  set (Y1 := copy_extra h Y (PBL - ds_pending Y)) in *.
  assert (K1 : ds_pending_buf_size Y1 = PBL /\ ds_gzindex Y1 = ds_gzindex Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1b & K1g & K1h & K1s).
  destruct (t1_ap R1 m1 M1 Y1 (ds_pending Y) (PBL - ds_pending Y) G E N C h HDI1 HRG1
              ltac:(rewrite (Hfr1 20%bv eq_refl); exact P20) ltac:(rewrite (Hfr1 19%bv eq_refl); exact P19)
              ltac:(rewrite K1h; reflexivity) GC GA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  unfold t1a_pc in Hms2. rewrite K1b in Hms2, Hcr, Hnc. rewrite K1g in Hnc.
  set (X2 := set_pending Y1 PBL) in *.
  unfold hcrc_update. change (ds_pending X2) with PBL.
  destruct (negb (gzh_hcrc h =? 0) && (ds_pending Y <? PBL)) eqn:Ec.
  - destruct (Hcr eq_refl) as (HDI2 & A1 & A10 & A11 & A12).
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbop R2 m1 M2 X2 (ds_pending Y) _ HDI2 HRG2 A1 ltac:(apply ret_ok_even; reflexivity) UPB A10 A11 A12
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & B10 & Hfr3 & Rcr).
    destruct (t1_crcretp R3 m1 M3 X2 _ (PBL - ds_pending Y) HDI3 HRG3 B10
                ltac:(rewrite (Hfr3 20%bv eq_refl), (Hfr2 20%bv eq_refl), (Hfr1 20%bv eq_refl); exact P20) ltac:(lia) ltac:(lia)
                ltac:(unfold X2; dsred; rewrite K1g; lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & C10 & C19 & C1 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 (ds_pending Y)))))
                  = crc_pending X2 (ds_pending Y)).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (Eg2 : ds_gzindex X2 = ds_gzindex Y) by (unfold X2; dsred; exact K1g).
    rewrite Eg2 in HDI4.
    assert (SIc : SI (crc_pending X2 (ds_pending Y)) (ds_pending Y)) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    assert (SIt : SI (set_gzindex (crc_pending X2 (ds_pending Y)) (ds_gzindex Y + (PBL - ds_pending Y))) (ds_pending Y))
      by (apply SI_gz; exact SIc).
    pose proof SIt as (HYt & _).
    destruct (fl1p R4 m1 M4 _ HDI4 HRG4 C10 C19 C1 (fp_pre_HI _ HYt ltac:(unfold crc_pending, X2; dsred; lia) HPL))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact SIt|].
    split; [unfold crc_pending, X2; dsred; reflexivity|]. split; [unfold crc_pending, X2; dsred; exact K1h|].
    split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - destruct (Hnc eq_refl) as (HDI2 & A1 & A10 & A19).
    assert (SIt : SI (set_gzindex X2 (ds_gzindex Y + (PBL - ds_pending Y))) (ds_pending Y)) by (apply SI_gz; exact SIx).
    pose proof SIt as (HYt & _).
    destruct (fl1p R2 m1 M2 _ HDI2 HRG2 A10 A19 A1 (fp_pre_HI _ HYt ltac:(unfold X2; dsred; lia) HPL))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hfr3).
    exists R3, M3.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact SIt|].
    split; [unfold X2; dsred; reflexivity|]. split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(* ===== a loop trip (pending = 0): +0x848 .. the flush, back at +0x92c ===== *)

Lemma lp_gop : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y 0 -> ds_pending Y = 0 -> PBL < 2 ^ 31 -> 0 < PB -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + PBL <= Z.land (gzh_extra_len h) 65535 -> getr regs 19 = zw PBL ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x810)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x8e4)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending (ex_trip h Y 0)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ SI (ex_trip h Y 0) 0 /\ ds_pending (ex_trip h Y 0) = PBL /\ ds_gzhead (ex_trip h Y 0) = G
    /\ ds_gzindex (ex_trip h Y 0) = ds_gzindex Y + PBL
    /\ (forall r : reg, reg_in r LP_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI Hp0 HPL UPB Hg0 Hg1 P19.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & _ & _).
  rewrite (ex_trip_eq h Y 0 PBL ltac:(lia) ltac:(lia)), Hp0, Z.add_0_l.
  destruct (lp_copyp regs m1 m Y G E N C h l HDI HRG ltac:(rewrite Hpbs; exact P19) EG GC GA EX Hp0 ltac:(lia) ltac:(lia))
    as (R0 & Hms0 & HRG0 & A1 & A10 & A11 & A12 & A19 & Hfr0).
  rewrite Hpbs in A12, A19.
  destruct (call_mcxp R0 m1 m Y G E N C h l PBL _ HDI A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12 GC GA EX
              Hg0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R1) by (hregs_via HRG0 Hfr1).
  pose proof (SI_cx h l Y 0 PBL EX HSI Be Hg0 ltac:(lia) ltac:(lia) ltac:(lia)) as SIx.
  rewrite Hp0, Z.add_0_l in SIx.
  set (Y1 := copy_extra h Y PBL) in *.
  assert (K1 : ds_pending_buf_size Y1 = PBL /\ ds_gzindex Y1 = ds_gzindex Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1b & K1g & K1h & K1s).
  destruct (lp_ap R1 m1 M1 Y1 PBL G E N C h HDI1 HRG1 ltac:(rewrite (Hfr1 19%bv eq_refl); exact A19)
              ltac:(rewrite K1h; reflexivity) GC GA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  rewrite K1b in Hcr, Hnc. rewrite K1g in Hnc.
  set (X2 := set_pending Y1 PBL) in *.
  assert (E0P : (0 <? ds_pending X2) = true) by (apply Z.ltb_lt; unfold X2; dsred; lia).
  unfold hcrc_update. rewrite E0P, andb_true_r.
  unfold lpa_pc in Hms2. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb] in Hms2 |- *.
  - destruct (Hnc H0) as (HDI2 & A21 & A210 & A220).
    assert (SIt : SI (set_gzindex X2 (ds_gzindex Y + PBL)) 0) by (apply SI_gz; exact SIx).
    pose proof SIt as (HYt & _).
    destruct (fl2p R2 m1 M2 _ HDI2 HRG2 A210 A220 A21 (fp_pre_HI _ HYt ltac:(unfold X2; dsred; lia) HPL))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hfr3).
    exists R3, M3.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|];
            eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact SIt|].
    split; [unfold X2; dsred; reflexivity|]. split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
  - destruct (Hcr H0) as (HDI2 & A21 & A210 & A211 & A212).
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbop R2 m1 M2 X2 0 _ HDI2 HRG2 A21 ltac:(apply ret_ok_even; reflexivity) UPB A210 A211 A212
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & B10 & Hfr3 & Rcr).
    destruct (lp_crcretp R3 m1 M3 X2 _ PBL HDI3 HRG3 B10
                ltac:(rewrite (Hfr3 19%bv eq_refl), (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl); exact A19) ltac:(lia) ltac:(lia)
                ltac:(unfold X2; dsred; rewrite K1g; lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & C10 & C20 & C1 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 0)))) = crc_pending X2 0).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (Eg2 : ds_gzindex X2 = ds_gzindex Y) by (unfold X2; dsred; exact K1g).
    rewrite Eg2 in HDI4.
    assert (SIc : SI (crc_pending X2 0) 0) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    assert (SIt : SI (set_gzindex (crc_pending X2 0) (ds_gzindex Y + PBL)) 0) by (apply SI_gz; exact SIc).
    pose proof SIt as (HYt & _).
    destruct (fl2p R4 m1 M4 _ HDI4 HRG4 C10 C20 C1 (fp_pre_HI _ HYt ltac:(unfold crc_pending, X2; dsred; lia) HPL))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact SIt|].
    split; [unfold crc_pending, X2; dsred; reflexivity|]. split; [unfold crc_pending, X2; dsred; exact K1h|].
    split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
Qed.

(* ===== the final copy: +0x958 .. +0x9b8 ===== *)

Lemma fin_gop : forall regs m1 m Y beg lft G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 11 = zw E -> getr regs 12 = zw (ds_gzindex Y) -> getr regs 19 = zw beg ->
  getr regs 18 = zw lft ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  SI Y beg -> ds_pending Y = beg -> PBL < 2 ^ 31 -> 0 < PB -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + lft = Z.land (gzh_extra_len h) 65535 -> ds_pending Y + lft <= PBL -> 0 <= lft ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x908)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x968)) : word) M s6p_rom)
    /\ DI m1 M (ex_fin h Y beg lft) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ SI (ex_fin h Y beg lft) (ds_pending (ex_fin h Y beg lft)) /\ ds_gzhead (ex_fin h Y beg lft) = G
    /\ ds_gzindex (ex_fin h Y beg lft) = 0 /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r FIN_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY.
  intros regs m1 m Y beg lft G E N C h l HDI HRG P11 P12 P19 P18 EG GC GA EX HSI Ep HPL UPB Hg0 Hgl Hpl Hl0.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & E0 & E1).
  unfold ex_fin. cbv zeta.
  destruct (fin_ap regs m1 m Y beg lft E HDI HRG P11 P12 P19 P18 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R0 & Hms0 & HRG0 & A1 & A10 & A11 & A12 & Hfr0).
  rewrite <- Ep in A10.
  destruct (call_mcxp R0 m1 m Y G E N C h l lft _ HDI A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12 GC GA EX
              Hg0 ltac:(lia) ltac:(lia) Hpl Hl0)
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R1) by (hregs_via HRG0 Hfr1).
  pose proof (SI_cx h l Y beg lft EX HSI Be Hg0 ltac:(lia) Hl0 Hpl) as SIx.
  set (Y1 := copy_extra h Y lft) in *.
  assert (K1 : ds_pending Y1 = ds_pending Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1p & K1h & K1s).
  rewrite K1p.
  destruct (fin_bp R1 m1 M1 Y1 beg lft G E N C h HDI1 HRG1
              ltac:(rewrite (Hfr1 18%bv eq_refl), (Hfr0 18%bv eq_refl); exact P18)
              ltac:(rewrite (Hfr1 19%bv eq_refl), (Hfr0 19%bv eq_refl); exact P19)
              ltac:(rewrite K1h; reflexivity) GC GA ltac:(lia) ltac:(lia) Hl0 ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  unfold finb_pc in Hms2. rewrite K1p in Hms2, Hcr, Hnc.
  set (X2 := set_pending Y1 (ds_pending Y + lft)) in *.
  unfold hcrc_update. change (ds_pending X2) with (ds_pending Y + lft).
  destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft)) eqn:Ec.
  - destruct (Hcr eq_refl) as (HDI2 & B1 & B10 & B11 & B12).
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbop R2 m1 M2 X2 beg _ HDI2 HRG2 B1 ltac:(apply ret_ok_even; reflexivity) UPB B10 B11 B12
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & Hfr3 & Rcr).
    destruct (fin_cp R3 m1 M3 X2 _ HDI3 HRG3 C10 ltac:(lia)) as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 beg)))) = crc_pending X2 beg).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (SIc : SI (crc_pending X2 beg) beg) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    exists R4, M4.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI4|]. split; [exact HRG4|].
    split; [eapply SI_s; apply SI_gz; exact SIc|].
    split; [unfold crc_pending, X2; dsred; exact K1h|]. split; [dsred; reflexivity|]. split; [exact D10|].
    intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
  - destruct (Hnc eq_refl) as (HDI2 & D10). exists R2, M2.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HDI2|]. split; [exact HRG2|].
    split; [eapply SI_s; apply SI_gz; exact SIx|].
    split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|]. split; [exact D10|].
    intros r0 Hr. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
Qed.

(* ===== the copy loop from +0x848, to the final copy at +0x958 or the early return ===== *)

Definition ex_res_pc (r : (deflate_state * Z * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrP.f_deflate + 0x908)) : word) | inr _ => ((waddr! (AddrP.f_deflate + 0xd98)) : word) end.
Definition ex_res_st (r : (deflate_state * Z * Z) + deflate_state) : deflate_state :=
  match r with inl (s, _, _) => s | inr x => x end.
(** at +0x908: a1 = extra, a2 = gzindex, s3 = beg = pending (zlib 1.4), s2 = left, and what the final copy needs *)
Definition ex_res_post (G E n : Z) (R : bvmap 5 word) (r : (deflate_state * Z * Z) + deflate_state) : Prop :=
  match r with
  | inl (s1, beg1, lft1) =>
      getr R 11 = zw E /\ getr R 12 = zw (ds_gzindex s1) /\ getr R 19 = zw beg1 /\ getr R 18 = zw lft1
      /\ ds_pending s1 = beg1 /\ SI s1 beg1 /\ ds_gzhead s1 = G
      /\ 0 <= ds_gzindex s1 /\ ds_gzindex s1 + lft1 = n /\ ds_pending s1 + lft1 <= PBL /\ 0 <= lft1
  | inr _ => True
  end.

Lemma ex_loopp : forall n regs m1 m Y G E N C h l lft,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y 0 -> ds_pending Y = 0 -> PBL < 2 ^ 31 -> 0 < PB -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + lft = Z.land (gzh_extra_len h) 65535 -> PBL < lft ->
  getr regs 19 = zw PBL -> getr regs 18 = zw lft -> lft < Z.of_nat n ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x810)) : word) m s6p_rom)
                       (mkst R (ex_res_pc (extra_loopm n h Y 0 lft)) M s6p_rom)
    /\ DI m1 M (ex_res_st (extra_loopm n h Y 0 lft)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ ex_res_post G E (Z.land (gzh_extra_len h) 65535) R (extra_loopm n h Y 0 lft)
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  induction n as [|n IH]; intros regs m1 m Y G E N C h l lft HDI HRG EG GC GA EX HSI Hp0 HPL UPB Hg0 Hgl Hlt P19 P18 Hfu.
  { pose proof (wf_lbs _ HWF). lia. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  rewrite extra_loopm_S, Hpbs, Hp0, (proj2 (Z.ltb_lt PBL (0 + lft)) ltac:(lia)), Z.sub_0_r, (wrap32_small PBL),
          (wrap32_small (lft - PBL)) by lia.
  cbv beta iota zeta.
  destruct (lp_gop regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI Hp0 HPL UPB Hg0 ltac:(lia) P19)
    as (R1 & M1 & Hms1 & HDI1 & HRG1 & SIt & Ept & EGt & Egt & Hfr1).
  set (t := ex_trip h Y 0) in *.
  pose proof SIt as (HYt & _ & _ & Hpbst & _).
  pose proof (fp_counts t HYt ltac:(lia)) as (Fp & _).
  pose proof (fp_keeps t HYt) as (Kb & _ & Kg & Kz).
  destruct (lp_fretp R1 m1 M1 (flush_pending t) PBL lft HDI1 HRG1
              ltac:(rewrite (Hfr1 19%bv eq_refl); exact P19) ltac:(rewrite (Hfr1 18%bv eq_refl); exact P18)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Kb; lia))
    as (R2 & Hms2 & HRG2 & Hz & Hfr2).
  unfold fret_pc in Hms2.
  destruct (Z.eqb_spec (ds_pending (flush_pending t)) 0) as [Z0|Z0]; cbn [negb] in Hms2 |- *.
  2: { exists R2, M1. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI1|]. split; [exact HRG2|].
       split; [exact I|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  destruct (Hz Z0) as (B18 & B19).
  pose proof (SI_flush0 t 0 SIt HPL Z0) as SIx.
  rewrite Kb, Hpbst in Hms2, B19.
  destruct (Z.ltb_spec PBL (lft - PBL)) as [Lt|Ge].
  - destruct (IH R2 m1 M1 (flush_pending t) G E N C h l (lft - PBL) HDI1 HRG2 ltac:(rewrite Kg; exact EGt) GC GA EX SIx Z0
                HPL UPB ltac:(rewrite Kz, Egt; lia) ltac:(rewrite Kz, Egt; lia) Lt B19 B18 ltac:(lia))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hpost & Hfr3).
    exists R3, M3. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - rewrite (extra_loopm_stop n h (flush_pending t) 0 (lft - PBL) ltac:(rewrite Z0, Kb, Hpbst; lia)).
    destruct (fin_a0p R2 m1 M1 (flush_pending t) G E N C h l HDI1 HRG2 ltac:(rewrite Kg; exact EGt) GC GA EX
                ltac:(rewrite Kz, Egt; lia))
      as (R3 & Hms3 & HRG3 & C11 & C12 & C19 & Hfr3).
    exists R3, M1. cbn [ex_res_pc ex_res_st ex_res_post].
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI1|]. split; [exact HRG3|].
    split; [repeat match goal with |- _ /\ _ => split end;
            first [exact C11 | exact C12 | exact C19 | rewrite (Hfr3 18%bv eq_refl); exact B18 | exact Z0 | exact SIx
                  | rewrite Kg; exact EGt | rewrite Kz, Egt; lia | rewrite Z0; lia | lia]|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(* ===== EXTRA_STATE from +0x70c to the final copy (+0x958) or the early return (+0xdf8) ===== *)

Lemma ex_prep : forall regs m1 m X G E N C h l,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI X (ds_pending X) -> PBL < 2 ^ 31 -> 0 < PB ->
  0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x6fc)) : word) m s6p_rom)
      (mkst R (ex_res_pc (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
                            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))) M s6p_rom)
    /\ DI m1 M (ex_res_st (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
                            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ ex_res_post G E (Z.land (gzh_extra_len h) 65535) R
         (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X G E N C h l HDI HRG EG GC GA EX HSI HPL UPB Hgz.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  remember (Z.land (gzh_extra_len h) 65535 - ds_gzindex X) as lft eqn:Hlft.
  destruct (ex_somep regs m1 m X G E N C h l lft HDI HRG EG GC GA EX ltac:(lia) ltac:(lia) Hgz Hlft)
    as (R1 & Hms1 & HRG1 & A19 & A18 & Atr & Ano & Hfr1).
  unfold ex_some_pc in Hms1.
  destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + lft)) as [Lt|Ge].
  2: { rewrite (extra_loopm_stop _ h X (ds_pending X) lft ltac:(lia)).
       destruct (Ano ltac:(lia)) as (A11 & A12).
       exists R1, m. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [exact Hms1|]. split; [exact HDI|]. split; [exact HRG1|].
       split; [repeat match goal with |- _ /\ _ => split end;
               first [exact A11 | exact A12 | exact A19 | exact A18 | reflexivity | exact HSI | exact EG | lia]|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  destruct (Atr Lt) as (B1 & B10 & B11 & B12 & B20).
  rewrite Hpbs in B12, B20, Lt.
  destruct (t1_gop R1 m1 m X G E N C h l HDI HRG1 EG GC GA EX HSI HPL UPB ltac:(lia) ltac:(lia) B1 B10 B11 B12 B20 A19)
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & SIt & Ept & EGt & Egt & Hfr2).
  rewrite extra_loopm_S, Hpbs, (proj2 (Z.ltb_lt _ _) Lt), (wrap32_small (PBL - ds_pending X)),
          (wrap32_small (lft - (PBL - ds_pending X))) by lia.
  cbv beta iota zeta.
  set (t := ex_trip h X (ds_pending X)) in *.
  pose proof SIt as (HYt & _ & _ & Hpbst & _).
  pose proof (fp_counts t HYt ltac:(lia)) as (Fp & _).
  pose proof (fp_keeps t HYt) as (Kb & _ & Kg & Kz).
  destruct (t1_fretp R2 m1 M2 (flush_pending t) (PBL - ds_pending X) lft HDI2 HRG2
              ltac:(rewrite (Hfr2 20%bv eq_refl); exact B20) ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Kb; lia))
    as (R3 & Hms3 & HRG3 & Hz & Hfr3).
  unfold fret_pc in Hms3.
  destruct (Z.eqb_spec (ds_pending (flush_pending t)) 0) as [Z0|Z0]; cbn [negb] in Hms3 |- *.
  2: { exists R3, M2. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
       split; [exact HDI2|]. split; [exact HRG3|]. split; [exact I|].
       intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity. }
  destruct (Hz Z0) as (B18' & B19').
  pose proof (SI_flush0 t _ SIt HPL Z0) as SIx.
  rewrite Kb, Hpbst in Hms3, B19'.
  destruct (Z.ltb_spec PBL (lft - (PBL - ds_pending X))) as [Lt2|Ge2].
  - destruct (ex_loopp (Datatypes.S (Z.to_nat lft)) R3 m1 M2 (flush_pending t) G E N C h l (lft - (PBL - ds_pending X))
                HDI2 HRG3 ltac:(rewrite Kg; exact EGt) GC GA EX SIx Z0 HPL UPB ltac:(rewrite Kz, Egt; lia)
                ltac:(rewrite Kz, Egt; lia) Lt2 B19' B18' ltac:(lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & Hpost & Hfr4).
    exists R4, M4. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
                           eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI4|]. split; [exact HRG4|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - rewrite (extra_loopm_stop _ h (flush_pending t) 0 (lft - (PBL - ds_pending X)) ltac:(rewrite Z0, Kb, Hpbst; lia)).
    destruct (fin_a0p R3 m1 M2 (flush_pending t) G E N C h l HDI2 HRG3 ltac:(rewrite Kg; exact EGt) GC GA EX
                ltac:(rewrite Kz, Egt; lia))
      as (R4 & Hms4 & HRG4 & C11 & C12 & C19 & Hfr4).
    exists R4, M2. cbn [ex_res_pc ex_res_st ex_res_post].
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI2|]. split; [exact HRG4|].
    split; [repeat match goal with |- _ /\ _ => split end;
            first [exact C11 | exact C12 | exact C19 | rewrite (Hfr4 18%bv eq_refl); exact B18' | exact Z0 | exact SIx
                  | rewrite Kg; exact EGt | rewrite Kz, Egt; lia | rewrite Z0; lia | lia]|].
    intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(* ===== EXTRA_STATE whole, from its body +0x70c ===== *)

(** EXTRA_STATE against [gzx_extra]: NAME's body +0x9b8 or, with output still pending after a flush, +0xdf8 *)
Lemma extra_blkp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h ->
  gzx_apart G E N C h -> SI X (ds_pending X) -> PBL < 2 ^ 31 -> 0 < PB ->
  (gzh_extra h <> None -> 0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x6fc)) : word) m s6p_rom)
                       (mkst R (ret_pc (snd (gzx_extra h X)) ((waddr! (AddrP.f_deflate + 0x968)) : word)) M s6p_rom)
    /\ DI m1 M (fst (gzx_extra h X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (snd (gzx_extra h X) = false ->
        SI (fst (gzx_extra h X)) (ds_pending (fst (gzx_extra h X))) /\ ds_gzhead (fst (gzx_extra h X)) = G
        /\ ds_gzindex (fst (gzx_extra h X)) = match gzh_extra h with Some _ => 0 | None => ds_gzindex X end
        /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X G E N C h HDI HRG P10 EG GC GA HSI HPL UPB Hgz.
  unfold gzx_extra. destruct (gzh_extra h) as [l|] eqn:EX.
  2: { destruct (ex_nonep regs m1 m X G E N C h HDI HRG EG GC GA EX) as (R & M & Hms & HDI' & HRG' & Hfr).
       exists R, M. cbn [fst snd ret_pc]. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|].
       split; [intros _; split; [eapply SI_s; exact HSI|]; split; [dsred; exact EG|];
               split; [dsred; reflexivity | rewrite (Hfr 10%bv eq_refl); exact P10]|].
       intros r0 Hr. frx Hfr. reflexivity. }
  pose proof (Hgz ltac:(discriminate)) as Hgz0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  cbv zeta. rewrite (wrap32_small (Z.land (gzh_extra_len h) 65535 - ds_gzindex X)) by lia.
  destruct (ex_prep regs m1 m X G E N C h l HDI HRG EG GC GA EX HSI HPL UPB Hgz0) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hpost & Hfr1).
  destruct (extra_loopm _ h X (ds_pending X) _) as [[[s1 beg1] lft1]|x] eqn:Er.
  2: { exists R1, M1. cbn [fst snd ret_pc ex_res_pc ex_res_st] in Hms1, HDI1 |- *.
       split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|]. split; [intros Hc; discriminate Hc|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  cbn [ex_res_pc ex_res_st ex_res_post] in Hms1, HDI1, Hpost.
  destruct Hpost as (B11 & B12 & B19 & B18 & Ep & SI1 & EG1 & Hg1 & Hgl & Hpl & Hl0).
  destruct (fin_gop R1 m1 M1 s1 beg1 lft1 G E N C h l HDI1 HRG1 B11 B12 B19 B18 EG1 GC GA EX SI1 Ep HPL UPB Hg1 Hgl Hpl Hl0)
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & SI2 & EG2 & Eg2 & D10 & Hfr2).
  exists R2, M2. cbn [fst snd ret_pc].
  split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
  split; [intros _; split; [exact SI2|]; split; [exact EG2|]; split; [exact Eg2 | exact D10]|].
  intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
