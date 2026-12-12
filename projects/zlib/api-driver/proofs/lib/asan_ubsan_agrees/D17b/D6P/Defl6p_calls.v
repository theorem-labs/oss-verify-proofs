(*                      (P deflate() dispatch,          ): the plain-image twin of                   deflate+0xd34 ..
   +0xda4 picks the block function the way run_compress_func does:
     level = 0      -> jal deflate_stored, returns to +0xd64, then j +0xda4;
     strategy = 3   -> jal deflate_rle,    returns to +0xd84, then j +0xda4;
     strategy = 2   -> jal deflate_huff,   returns to +0xd58, then j +0xda4;
     otherwise      -> jalr configuration_table[level].func (fast at 1-3, slow at 4-9), returns to +0xda4.
   The plain build has no bounds check before the table call (the UBSan build's +0x1250 trap), and the table call
   keeps a1 = flush from s4. Here: the four call blocks, the three hops, the generic callee step call_lzp (any
   lz_contract6p whose frame fits deflate's callee area: Defl6_5p.call_slow made generic) and call_stratp. The section
   preamble (variables and walk tactics) is        's D6P/Defl6_5p's (                   ). NEW. *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6p_calls () := KReplay.lz_vm "#%0`C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P9DeflKit6p2DI!suj6Apip8DEFL_K6p!s{o9!s{$FR!s|g8!s|$_1p5HREGS!xA25Logic2eq00C8!x9[PropExec4getrK!ymD!{&>1Z!z{/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strm!ui@1I!sD?!{d]!|r@:ds_pending!t/y9ds_w_bits!z283and00C56Stdlib6ZArith6BinInt1Z2le!tey;ds_strategy!t0y8ds_level!u7~trstart!v]<3mu!tMz>ds_lit_bufsize!|3_7BitsLib2BR!#5>`2DP5DPImg5psegs!#8}oFd!supRZ!||~indow!t-y7ds_prev!t+}head!t+}strm!#5>~!{r$!t-x<ds_hash!t1$!#=U9x00I!#=UZ6CatSim6msteps!#>Fgmkst!|De6Segs6p7s6p_romC<!swc!vu$6p_calls3FXG4Walk8hdr_st_g!#Fl;4bool00!#5A^9!#?@$Tac6reg_inK!t;<list!#A<3!sF31K!t{A2!#7>f6BR_out!#A>g;dsl_scalars!swh:dsl_arrays!}-l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#Ev&_bufC!#Dr7notK!#QZB2!vDf5cell!xyi8p!#=>%!u/<3na!~_?!sE$1!{Zl6ZIface7arr_len!s~xget!#Mcjprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#<5e<DeflBlkApi6p8zsl_outA!#FSn6RZmisc!syo3CST!uqr5rod!#ZEk!ts%GDo!#N@<sub!|[s3arr!#E;x8cs!z-&!uF<add!sC<6of_natC!#72;length!u2y:cs_out_!#Kd{<cs_avai!|H$!#:#76eq_in!#P8o<region_facts!w\=pow!#Y:=t!#4<g6zp!#D6c!sr'5zp_in!vGo9dsh_flush!s|o8!#AN$_iI!#bm<0C4!w@&9micromega;ZifyClasses;rew_iff!zX$!sm2Peano2lt!siB5mkrelI!#>J?!#_'34Znat5Nat2Z6inj_lt!#e&72eq01I!tN5:ZM!tY,!sw$!vj$!#l}=!#KZ$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#PuA1!sxA=!sx0C!xo<4find!#93;3fs!#6t,5Lists7ListDef3nth!x;=prod!#sDf!#?-/3ZRFK!tAA1!uB=snd!#o'@;bv_unsigne!#9Fj6Apip4dp_S!swo7dp!#_<`!sz65d!#8lm!sx+za!#Hcip_zalloc!totf!toh8zp_zfree!tne!#y+'9frame_img!#bY8or00C;!t=_2DP2Zd4DS6p;ds6p!#s;%!#Tde4cell!tkl=!tk$!#sA'!s}k:!s}$!#s6$!tyt!#s'$!s}k@!s}$!#Z3-!#BOnapart_ij!xg_:FillWinMem5!sv$!#8Jq:zr_!#Hf$!#Ha<8leb_spec!#:6;8BoolSpec!#{F=3leb!#K178!#K1$_r!#9Z<orb!s~>t!sC>eq!sC=8lt!uN%!sH=eq!upB7reflec!#F2@9is_nonneg!t8<>pow_po!sND:pow!sJ&!#Es?3!sD@2!#EsE8!#CnD2!#CnH3!sMI!#a8l>Ref!#RM%Hdr34zhdr!};\3D6U!#93$g_M:zhdr15_valK!#CG96Forall02I!#8>^!#pl$8sidecond!#qb`!st+c_deno!#RV_!#rV+3mkE!}i=app!t5i6NoVa!#hy`!ss,2F!#uKi3F0'K!xOo5!st_!$7M,4e!}P%!sto1!u`p1K!$DO?5Instr;branch_!sX$3!tNp!stg6!#;z$!uBV!sXU!#rMf<cell_read_a!#d@<6modul!#g$<9mod_small!#96E5!#96D7!$&xd3rdnC!{Ri2ed!#vyC1!$LK:?!s<26BvBase=bytes_le_to_ZK!#VZ?!#]1/!#;zD5Psatz!#<r7!s{;2!s{K6!sOK5!sOK7!tuN1!ytF3!ytE!sIF5!t8F6!{u<7add_0_r!skF7!#Pz75False00!#?1B1!#>;e9scs!#><n=!tj%_of_rev!#ee73and!u2a!t=,7pins_okI!#:vn0!y8E4!#3cjvv!v#i8vb_go!#AGk8f!sup7rg!su$I!#<Ql!#Fxf7flat_ok!sqf6sok_ok!#8VJ>Riscv!sE+8store!tXb!w5,>symex_!s{'!#3k2!#qI%e!#p_Ee!#qmA7!#rX%!sMB9and_morph!#UA8!#sB$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#t@Dapp!#AK<to_na!#64i8!|-&!|}j;!xn&ound!#^S`3!$D<7dfCs!#GTe9sym!$c@%1!~xgsentry00K!srm!tfg!u]-!#4cf3run!y=j!uZ$!ti%!$_@=N00!#r$@5bv_eq!#76fregs!#76j_reg!#:]jchang!$D'`!st-sr_pi!$GW`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#Eod!vF+_log!#Pe[7CatExec6wbytes!#OSRZ_to_le_!sc%!#mam=DI_st!$hl~te;se!t0e!#om6!u2&b!u,y?!u,-!#qx_!$H}>set!u4y>!$n2+!u3w5wrap8!#|'m;!x;%adler!s}n4FR64!w$y8set!$cr}:cse!v-u<!w,%status!u/z!v6%atus!$;R9x!#qH]!~f67DI_eq!$d5f!$'Q+HREGS_via!#yO;tra!#<og6s!$Tcc!#>W+:!$cx$_sub!#g4S4!sXT6".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* The dispatch's stops: the entry, the three hop sources, the join, the five block functions, and the status-42
   header block's stops (its entry, flush_pending, the return). *)
Definition dfCs : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0xcd4)); (addr! (AddrP.f_deflate + 0xcf8)); (addr! (AddrP.f_deflate + 0xd04));
       (addr! (AddrP.f_deflate + 0xd24)); (addr! (AddrP.f_deflate + 0xd44));
       AddrP.f_deflate_stored; AddrP.f_deflate_huff; AddrP.f_deflate_rle; AddrP.f_deflate_fast; AddrP.f_deflate_slow;
       (addr! (AddrP.f_deflate + 0x1cc)); (addr! (AddrP.f_deflate + 0x320)); AddrP.f_flush_pending] [].

(* configuration_table[L].func: the binary's table (deflate.c), levels 0..9. *)
Definition cfg6p_fn (L : Z) : Z :=
  if L =? 0 then AddrP.f_deflate_stored else if L <=? 3 then AddrP.f_deflate_fast else AddrP.f_deflate_slow.

Lemma cfg6p_fn_cell : forall m L a v, 0 <= L <= 9 -> a = AddrP.d_configuration_table + 16 * L + 8 -> v = cfg6p_fn L ->
  rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> cell DPImg.psegs m (0 + a) 8 v.
Proof using .
  intros m L a v HL -> -> HR. unfold cell.
  rewrite (rdn_ext DPImg.psegs 8 m (fun _ => None) (zw (0 + (AddrP.d_configuration_table + 16 * L + 8)))); [| rewrite u_zw_small by lia; lia |].
  - assert (L = 0 \/ L = 1 \/ L = 2 \/ L = 3 \/ L = 4 \/ L = 5 \/ L = 6 \/ L = 7 \/ L = 8 \/ L = 9) as HL' by lia.
    destruct HL' as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]];
      (etransitivity; [vm_compute; reflexivity|]); f_equal; apply bytes_eq_of_unsigned'; vm_compute; reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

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
    symex DPImg.psegs dfCs fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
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

(* [comment removed for export] *)

(* ===== the four call blocks, from +0xd34 ===== *)

Lemma call_blk_stored : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 11 = zw flush -> ds_level X = 0 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_deflate_stored) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xd04)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P11 Hlv. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_level C196. rewrite Hlv in C196.
  run_gen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS ++ [(11, EVar 34%nat)]) 8%nat [true] [RVal (ELit 0)] NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma call_blk_huff : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 11 = zw flush -> 0 < ds_level X < 2 ^ 31 -> ds_strategy X = 2 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_deflate_huff) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xcf8)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P11 Hlv Hstr. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strategy C200. rewrite Hstr in C200.
  pose proof (sx32_u64_nz (ds_level X) ltac:(lia)) as Hsx.
  run_gen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS ++ [(11, EVar 34%nat)]) 12%nat [false; false; false] [RVal (EVar 36); RVal (ELit 2)] [(36%nat, 2 ^ 31)] [ds_level X].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma call_blk_rle : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 11 = zw flush -> 0 < ds_level X < 2 ^ 31 -> ds_strategy X = 3 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_deflate_rle) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xd24)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P11 Hlv Hstr. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strategy C200. rewrite Hstr in C200.
  pose proof (sx32_u64_nz (ds_level X) ltac:(lia)) as Hsx.
  run_gen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS ++ [(11, EVar 34%nat)]) 12%nat [false; true] [RVal (EVar 36); RVal (ELit 3)] [(36%nat, 2 ^ 31)] [ds_level X].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* The table arm: one symex run per level 1..9 (the table read needs a literal address). a1 keeps flush from s4. *)
Local Ltac cfg_case HRc X L :=
  let a := eval vm_compute in (AddrP.d_configuration_table + 16 * L + 8) in
  let v := eval vm_compute in (cfg6p_fn L) in
  let CF := fresh "CF" in
  pose proof (cfg6p_fn_cell _ L a v ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) HRc) as CF;
  run_gen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS ++ [(11, EVar 34%nat)]) 16%nat [false; false; true] [RVal (ELit L); RVal (EVar 36); RVal (ELit v)]
    [(36%nat, 2 ^ 31)] [ds_strategy X].

Lemma call_blk_cfg : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 11 = zw flush -> 1 <= ds_level X <= 9 ->
  0 <= ds_strategy X < 2 ^ 31 -> ds_strategy X <> 2 -> ds_strategy X <> 3 ->
  rom_clear m1 AddrP.img_lo AddrP.a___init_ssp_1 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R (zw (cfg6p_fn (ds_level X))) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xd44)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P11 Hlv Hsb Hn2 Hn3 HR1. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strategy C200.
  pose proof (img_DI _ _ _ _ _ _ _ _ _ HF m1 m X _ _ HDI HR1 ltac:(lia) ltac:(lia)) as HRc.
  assert (ds_level X = 1 \/ ds_level X = 2 \/ ds_level X = 3 \/ ds_level X = 4 \/ ds_level X = 5 \/ ds_level X = 6 \/
          ds_level X = 7 \/ ds_level X = 8 \/ ds_level X = 9) as HL' by lia.
  destruct HL' as [E | [E | [E | [E | [E | [E | [E | [E | E]]]]]]]]; rewrite E in C196 |- *; unfold cfg6p_fn; cbn [Z.eqb Z.leb Z.compare Pos.compare Pos.compare_cont];
    symex_pc_lit;
    [ cfg_case HRc X 1 | cfg_case HRc X 2 | cfg_case HRc X 3 | cfg_case HRc X 4 | cfg_case HRc X 5 | cfg_case HRc X 6
    | cfg_case HRc X 7 | cfg_case HRc X 8 | cfg_case HRc X 9 ];
    (ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr).
Qed.

(* ===== the hops back to the join +0xda4 ===== *)

Local Ltac hop_tac :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfCs 1%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) NoBounds NoRegions (@nil Z) NoVals F0 F0'
          (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R; split; [exact H|] end;
  lazymatch goal with H : forall r : reg, reg_in r _ = false -> getr _ r = getr _ r |- _ => fr_weak H end.

Lemma hop_d58 : forall regs m,
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcf8)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom)
    /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using . intros regs m. hop_tac. Qed.

Lemma hop_d64 : forall regs m,
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd04)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom)
    /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using . intros regs m. hop_tac. Qed.

Lemma hop_d84 : forall regs m,
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd24)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom)
    /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using . intros regs m. hop_tac. Qed.

(* ===== the callee step: any lz contract whose frame fits deflate's callee area (Defl6_5p.call_slow, generic) ===== *)

(* Defl6_5p's two frame-shrink lemmas (restated: this file does not import Defl6_5p). *)
Lemma apart_from_shrink : forall a n a' n' l,
  apart_from (a, n) l -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> apart_from (a', n') l.
Proof.
  intros a n a' n' l. induction l as [|[b k] l IH]; intros H H1 H2 H3; [exact I|].
  destruct H as [A B]. split; [| exact (IH B H1 H2 H3)]. unfold apart in *. cbn [fst snd] in *. lia.
Qed.

Lemma apart_all_shrink0 : forall a n a' n' l,
  apart_all ((a, n) :: l) -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> apart_all ((a', n') :: l).
Proof. intros a n a' n' l [A B] H1 H2 H3. split; [exact (apart_from_shrink a n a' n' l A H1 H2 H3) | exact B]. Qed.

Lemma call_lzp : forall (entry K : Z) (f : deflate_state -> Z -> deflate_state * block_state) (SAFE : deflate_state -> Z -> Prop) (ra' : word),
  lz_contract6p ROM entry K f SAFE -> 0 <= K <= DEFL_K6p - DEFL_FR6p -> ret_ok ra' ->
  forall regs m1 m X,
  DI m1 m X -> SAFE X flush ->
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs (zw entry) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (fst (f X flush))
    /\ getr R 10 = zw (bs_code (snd (f X flush))) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r).
Proof using HL.
  intros entry K f SAFE ra' LZ HK Hra regs m1 m X HDI HSAFE P10 P11 P2 P1. unfold DEFL_K6p, DEFL_FR6p in HK.
  pose proof HDI as (HB & HR & HS3). pose proof HS3 as (Ews & Ehs & Elbs).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. unfold DEFL_K6p in MF.
  assert (HL' : ZRH6p K m S SP p zp X).
  { constructor.
    - lia.
    - unfold zr_regions. rewrite Ews, Ehs, Elbs, Eout, Ein.
      pose proof (zrh_rng _ _ _ _ _ _ _ HL) as HRG0. unfold zr_regions, DEFL_K6p in HRG0.
      apply Forall_cons_iff in HRG0 as [_ HRG0]. constructor; [cbn [fst snd]; lia | exact HRG0].
    - rewrite Ein. exact (zrh_in _ _ _ _ _ _ _ HL).
    - exact (zrh_W _ _ _ _ _ _ _ HL).
    - exact (zrh_HD _ _ _ _ _ _ _ HL).
    - exact (zrh_PV _ _ _ _ _ _ _ HL).
    - unfold ZRF. rewrite Ews, Ehs, Elbs, Eout.
      pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM0. unfold ZRF, DEFL_K6p in HM0. apply Forall_cons_iff in HM0 as [_ HM0].
      constructor; [cbn [fst snd]; intros x Hx; apply MF; lia|].
      eapply Forall_impl; [| exact HM0]. intros [b k] Hb x Hx. apply HGR. exact (Hb x Hx).
    - unfold zr_regions. rewrite Ews, Ehs, Elbs, Eout, Ein.
      pose proof (zrh_apart _ _ _ _ _ _ _ HL) as HA0. unfold zr_regions, DEFL_K6p in HA0.
      apply (apart_all_shrink0 (sp - 416) 416); [exact HA0 | lia | lia | lia].
    - exact HRC.
    - intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
      unfold ZRF, DEFL_K6p in *. rewrite Ews, Ehs, Elbs, Eout in Hx. cbn [in_franges] in Hx |- *. lia.
    - exact (zrh_O _ _ _ _ _ _ _ HL). }
  assert (HZ : ZR6p m S p zp X).
  { unfold ZR6p, ds6p_windowA, ds6p_prevA, ds6p_headA, ds6p_arrays, ds6p_pendA. rewrite Epbl.
    repeat (split; [assumption|]). exact Zo. }
  destruct (LZ m S p zp X flush ra' SP regs HL' Hra HZ HRD HSAFE Hfl P10 P11 P2 P1)
    as (R & m' & Hms & HZ' & A10 & A2 & Hfr & Hag & Hrod & Hrom & Hgr & Hk).
  exists R, m'. split; [exact Hms|]. split; [| split; [exact A10 | split; [exact A2 | exact Hfr]]].
  set (X' := fst (f X flush)) in *.
  destruct Hk as (Kws & Khs & Klbs & Kwl & Kpl & Khl & Kbl & Kin & Kout & Kao & Kol).
  rewrite Ews in Kws, Kwl, Kpl. rewrite Ehs in Khs, Khl. rewrite Elbs in Klbs, Kbl. rewrite Ein in Kin. rewrite Eout in Kout.
  destruct HZ' as (Zsc & Zar & Ztl & ZwA & ZpA & ZhA & ZbA & Zzs & Zzi & Zzo).
  assert (HFG : forall x, in_franges (ZRFo K S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X'))))) x ->
                          in_franges (DeflKit6p.GDo S p zp ds sp DEFL_K6p DEFL_FR6p (ds_strm X')) x).
  { intros x Hx. unfold DeflKit6p.GDo. unfold ZRFo, DEFL_K6p, DEFL_FR6p, ds6p_SIZE, zsl_SIZE in Hx |- *. rewrite Ews, Ehs, Elbs in Hx.
    cbn [in_franges] in Hx |- *. lia. }
  assert (HFF : forall x, in_franges (ZRFo K S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X'))))) x ->
                          in_franges (DeflKit6p.Fd S p zp ds sp DEFL_K6p) x).
  { intros x Hx. apply (GD_Fd _ _ _ _ _ _ _ _ _ _ _ HH). apply (GDo_GD _ _ _ _ _ _ _ (ds_strm X')); [exact (HFG x Hx) | lia]. }
  split; [| split; [| exact (conj Kws (conj Khs Klbs))]].
  - unfold BR. unfold ds6p_pendA in ZbA. rewrite Kbl in ZbA.
    split; [exact Zsc|]. split; [exact Zar|]. split; [exact Ztl|]. split; [exact ZbA|]. split; [exact Kbl|].
    split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag | exact HFF]]|].
    split; [intros x Hx; apply Hgr; exact (MS x Hx)|]. split; [intros x Hx; apply Hgr; exact (MP x Hx)|].
    intros x Hx. apply Hgr. exact (HGR0 x Hx).
  - unfold DeflKit6p.RZ. unfold ds6p_windowA, ds6p_prevA, ds6p_headA in *.
    split; [exact ZwA|]. split; [exact ZpA|]. split; [exact ZhA|]. split; [exact Zzs|]. split; [exact Zzi|]. split; [exact Zzo|].
    split.
    + unfold DeflKit6p.RZmisc. split; [exact Hrod|]. split; [exact Hrom|].
      split; [eapply agree_out_trans; [eapply agree_out_weaken; [exact HAG | intros x Hx; eapply GDo_mono; [exact Hx | lia]]
                                    | eapply agree_out_weaken; [exact Hag | exact HFG]]|].
      split; [unfold DEFL_K6p; intros x Hx; apply Hgr; apply MF; exact Hx|].
      intros x Hx. apply Hgr. exact (HGR x Hx).
    + unfold DeflKit6p.CST. rewrite Kin. repeat (split; [first [assumption | reflexivity | lia]|]). lia.
Qed.

(* ===== the five block functions as deflate's callees ===== *)

(* A block function's lz contract at some frame that fits deflate's callee area. *)
Definition lz_arm6p (RM : (word -> option byte) -> Prop) (entry : Z) (f : deflate_state -> Z -> deflate_state * block_state)
           (SAFE : deflate_state -> Z -> Prop) : Prop :=
  exists K, 0 <= K <= DEFL_K6p - DEFL_FR6p /\ lz_contract6p RM entry K f SAFE.

Lemma lz_arm6p_slow : forall RM SAFE, deflate_slow_run6p RM SAFE -> lz_arm6p RM AddrP.f_deflate_slow deflate_slow SAFE.
Proof using . intros RM SAFE H. exists DSLOW_FRAME6. split; [unfold DSLOW_FRAME6, DEFL_K6p, DEFL_FR6p; lia | exact H]. Qed.

(* The callee step, its hop to +0xda4, and the frame from the call block's start. *)
Local Ltac lz_hop LZC hop Hms1 Hfr1 HRG regs0 :=
  let R := fresh "R" in let m' := fresh "m'" in let Hms := fresh "Hms" in let HDI' := fresh "HDI'" in
  let A10 := fresh "A10" in let A2 := fresh "A2" in let Hfr := fresh "Hfr" in
  let R' := fresh "R'" in let Hms' := fresh "Hms'" in let Hfr' := fresh "Hfr'" in let Hall := fresh "Hall" in
  destruct LZC as (R & m' & Hms & HDI' & A10 & A2 & Hfr);
  symex_pc_lit_in Hms;
  destruct (hop R m') as (R' & Hms' & Hfr');
  assert (Hall : forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs0 r)
    by (let r := fresh "r" in let Hr := fresh "Hr" in
        intros r Hr; rewrite Hfr' by reflexivity; rewrite (Hfr r Hr); apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity);
  exists R', m'; split; [exact (msteps_trans _ _ _ _ Hms1 (msteps_trans _ _ _ _ Hms Hms'))|];
  split; [exact HDI'|];
  split; [rewrite Hfr' by reflexivity; exact A10|];
  split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hall); reflexivity | exact Hall].

(* deflate+0xd34 .. +0xda4 for whichever block function the model's run_compress_func picks. *)
Lemma call_stratp : forall STS FAS SLS HUS RLS regs m1 m X,
  lz_arm6p ROM AddrP.f_deflate_stored deflate_stored STS ->
  lz_arm6p ROM AddrP.f_deflate_fast deflate_fast FAS ->
  lz_arm6p ROM AddrP.f_deflate_slow deflate_slow SLS ->
  lz_arm6p ROM AddrP.f_deflate_huff deflate_huff HUS ->
  lz_arm6p ROM AddrP.f_deflate_rle deflate_rle RLS ->
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 11 = zw flush ->
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> strat_safe STS FAS SLS HUS RLS X flush ->
  rom_clear m1 AddrP.img_lo AddrP.a___init_ssp_1 ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xd44)) : word) m' s6p_rom)
    /\ DI m1 m' (fst (run_compress_func X flush))
    /\ getr R 10 = zw (bs_code (snd (run_compress_func X flush)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r).
Proof using HL HP.
  intros STS FAS SLS HUS RLS regs m1 m X AST AFA ASL AHU ARL HDI HRG P11 Hlv Hsg HCS HR1.
  unfold strat_safe, Z_HUFFMAN_ONLY, Z_RLE in HCS. unfold run_compress_func, Z_HUFFMAN_ONLY, Z_RLE.
  revert HCS. destruct (Z.eqb_spec (ds_level X) 0) as [L0|L0]; cbv iota; intros HCS.
  - destruct (call_blk_stored regs m1 m X HDI HRG P11 L0) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
    destruct AST as (K & HK & HC).
    lz_hop (call_lzp _ K _ _ ((waddr! (AddrP.f_deflate + 0xd04)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
              R1 m1 m X HDI HCS A10 A11 A2 A1) hop_d64 Hms1 Hfr1 HRG regs.
  - revert HCS. destruct (Z.eqb_spec (ds_strategy X) 2) as [S2|S2]; cbv iota; intros HCS.
    + destruct (call_blk_huff regs m1 m X HDI HRG P11 ltac:(lia) S2) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
      destruct AHU as (K & HK & HC).
      lz_hop (call_lzp _ K _ _ ((waddr! (AddrP.f_deflate + 0xcf8)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                R1 m1 m X HDI HCS A10 A11 A2 A1) hop_d58 Hms1 Hfr1 HRG regs.
    + revert HCS. destruct (Z.eqb_spec (ds_strategy X) 3) as [S3|S3]; cbv iota; intros HCS.
      * destruct (call_blk_rle regs m1 m X HDI HRG P11 ltac:(lia) S3) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
        destruct ARL as (K & HK & HC).
        lz_hop (call_lzp _ K _ _ ((waddr! (AddrP.f_deflate + 0xd24)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                  R1 m1 m X HDI HCS A10 A11 A2 A1) hop_d84 Hms1 Hfr1 HRG regs.
      * destruct (call_blk_cfg regs m1 m X HDI HRG P11 ltac:(lia) ltac:(lia) S2 S3 HR1) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
        assert (Hall : forall (R2 : bvmap 5 word), (forall r : reg, reg_in r LZ_CLOB = false -> getr R2 r = getr R1 r) ->
                       forall r : reg, reg_in r LZ_CLOB = false -> getr R2 r = getr regs r).
        { intros R2 Hfr2 r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity. }
        unfold cfg6p_fn in Hms1. rewrite (proj2 (Z.eqb_neq _ _) L0) in Hms1. cbv iota in Hms1.
        revert HCS Hms1. destruct (Z.leb_spec (ds_level X) 3) as [L3|L3]; cbv iota; intros HCS Hms1.
        -- destruct AFA as (K & HK & HC).
           destruct (call_lzp _ K _ _ ((waddr! (AddrP.f_deflate + 0xd44)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                       R1 m1 m X HDI HCS A10 A11 A2 A1) as (R2 & m2 & Hms2 & HDI2 & B10 & B2 & Hfr2).
           exists R2, m2. split; [exact (msteps_trans _ _ _ _ Hms1 Hms2)|]. split; [exact HDI2|]. split; [exact B10|].
           split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG (Hall R2 Hfr2)); reflexivity | exact (Hall R2 Hfr2)].
        -- destruct ASL as (K & HK & HC).
           destruct (call_lzp _ K _ _ ((waddr! (AddrP.f_deflate + 0xd44)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                       R1 m1 m X HDI HCS A10 A11 A2 A1) as (R2 & m2 & Hms2 & HDI2 & B10 & B2 & Hfr2).
           exists R2, m2. split; [exact (msteps_trans _ _ _ _ Hms1 Hms2)|]. split; [exact HDI2|]. split; [exact B10|].
           split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG (Hall R2 Hfr2)); reflexivity | exact (Hall R2 Hfr2)].
Qed.

(* ===== the zlib header at status 42 for any level / strategy (Defl6_3p.hdr_blk is the level 6 / strategy 0 case) =====
   The plain build inlines putShortMSB: the two header bytes are stored at +0x1dc .. +0x2f0, then adler := adler32(0,
   NULL, 0) (a real call), status := 113, and flush_pending. The level flags: strategy > 1 or level < 2 -> 0 (+0x208);
   else +0x674: level < 6 -> 64, level = 6 -> 128, else 192. *)

Definition hdr_st_g (X : deflate_state) : deflate_state :=
  set_status (set_strm
    (set_pending_buf (set_pending (set_pending_buf (set_pending X 1) (arr_set (ds_pending_buf X) 0 (wrap8 120))) 2)
                     (arr_set (arr_set (ds_pending_buf X) 0 (wrap8 120)) 1 (wrap8 (zhdr X))))
    (cset_adler (ds_strm X) 1)) 113.

Local Ltac zhdr_case Hwb Hss :=
  rewrite (zhdr15_val _ Hwb Hss);
  repeat match goal with
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         end;
  cbn [orb]; first [reflexivity | lia].

Lemma hdr_blk_g : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> ds_w_bits X = 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> ds_strstart X = 0 -> 2 <= PBL ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_g X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  ltac2:(KReplay.run1z (kr_t_Defl6p_calls ()) [] "#:r/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Eg0088S1Ff2f1f0O<g009NS1G!s],5flush!s[$f4O5g00:_S1H!tn%;9S1If5g00<@S1JQ!ux$<cS1K!uf$!v3$LO1S1Mg00=AS1Ng00=]S1OQ15Q1MO2dO3O2g00>@S1Pg00?JS1Qp,1p!uc%RO3Q!t;$Q1If6Q!t1$Q!t+&2Q11!vr+SO1S1TO1S1UQ1NQ!t/&U!t/&Q!t&$@VS1VO1!sy$g00A4S1Wg00ARf4O1Q1V!t:&Wg00C3S1Xf5O1!t;$1!s%'!t;&YO1S1ZO1S1[O3g00DSS1\g00DnS1]Q1Vg00EJS1^f6O1O2Q1]Q!s2%!ss$!xl$_O2O2Q1\Q!sV'FlS1`f7!sV+!s2$!tK'!sY$aO1S1b!s^%!tt&HKS1cf8!u3+]!v9'!tv&dg00ImS1eg00JJS1f!xo$O1Q1_O2S1gO2f9Q!yFHQ1EQ1Ff<f;f:O<Q!ud$KoS1hg00M6S1i!w[-!w^%!s+/!s%22Q!wp%jO1S1kO1!s$'S1l!s3,!s9'm!t$7!s/%lO1S1n!sW3o!tY:!sO4pg00NC!ug=O6S1q!v41Q1gf<f;O;!ux%ORS1r!v\M=f<g00PaS1sf;O1g00RAS1t!s2&S_S1u!s2&U=S1vf;O1O?!y;$!x^&V[S1wf;O1Q1w!x9&O3!sG/X;S1x!sG%x!sG-HQ1WQ1f!s?%!xs'O3O2O2!}3$Y^S1yQ1>!s%$yQ1B!s%$\g00Z8S1zQ1ig00[AS1{p,2fxfA!}?$<!w/41!s5-!wG2!|<$|O1S1}!wD%~!wU1!w[&20Q1NO3S21f?g00\HS22O5Q!tG'1!tG@!s+/!s>+ZO1S23O1S24!t@7!tD%5!tD&6f0Q22O5S27!vw&!|'N@f0g00]YS28f>O1!|5$Q!#6I:1O5S29!x&'=Q1I!uS&5Q1M!t\&:O2Q1RO3S2;!sO9K!~H$!sT&<O2!v<4!v9/!s/+!w@:=!sn&>O3S2?!t?<2Q1aO1!tD+@!tr+AQ16Q15O1S2B!#6_$_:S2Cg00_ZS2D!v;$`gS2EQ2BQ2<Q!s/&:!s/&!t0,1!#9/$2F!t3+G!sJ1U!s=&H!sa7SO1S2I!sa&!sG42Q1YO1S2J!sG8[!s:/2@g00aGS2KQ2B!|=$!s$$S2L!s1,M!|M$agS2!t_$O!vQ,3f1O2S2PQ1IfCf1O2O3!#=I$i201rpB1120!}6%!s$%i211MpB0121O2i221R!s3$2O2f0Q1hQ1iQ1mQ1oQ1pQ!#4D6>f=O!y<%!#4?M@f?Q1sf>O1Q1t!s,%u!s,%v!{$$!#4'+Q1w!s?%!#3~5Q1x!sB%!#3y6>!#3y6!tvSAf@Q1sf?!tv%!s,$u!s,%vf?!tv4?!tv>?!tv;?!tv5Q!#5j6Q1z!wR$!#4?%EQ21fCQ22O5Q!#3:VDf0Q28fB!#35&!~q%!~N%!};%2A!zK$!yq'!yh%G!yh/!yc5!y^'!yY/!w5NCfBQ1sfA!w5%!s,$u!s,%vfA!w54B!w5>B!w5;B!w57!s{-C!s{>C!s{;C!s{3!x0GIQ21fG!x0]H!x0%F!x0RK!~~%Q!x3Q!v='E!v=>F!v=;F!v=5!s]-G!s];G!s]1!vrGMQ21fK!vr]L!vr%J!vrRO!{|U!ut'I!ut;J!ut1g00bG!#73CLfKf=!#GM&cRS2R!sY/fL!sR'fKO8!sK%dcS2SQ1i!sB%fKO4!s>%f3S2TfKO1!s5%gPS2U!sM'p!sM,h_S2V!tY+fL!w9$g00ilS2W!sz%g00k6S2X!wT%2WfLg00lDS2Yp,1pO1Q1gO3!#O<$mWS2Z!uy$A!sw&0O1g00n0S2[Q1@O1S2\O3O1S2]Q!sP'fNf1O1Q!s?%!#;1&31x!wN$3!wN/!z7%!v22M!v2+L!v2$Q!v,%!s=$fL!u^$Q2TfL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!{hGRQ21fP!{h]Q!{h%O!{hRT!{hT!wM2O!wM+N!wM/P!wM$O!wM+O!wM/P!sV$O!wM5P!w<+P!wM3P!wMAR!wMH!tl'Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!y9GVQ21fT!y9]U!y9%S!y9RX!y9U!w'$S!w'$R!w'+S!w'/T!w'$S!w'5T!vr+T!w'3T!w'AV!w'F!tW$T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!xZGZQ21fX!xZ]Y!xZ%W!xZR\!xZUTfV!vn/X!vn$W!vn5!v],X!vn3X!vnAZ!vnD!tK'!sl$fX!tK5Y!t:+Y!tK3Y!tKA[!tK@!x9G^Q21f\!x9]]!x9%[!x9R`!x9U!vb$[!vb$Z!vb5\!vQ+\!vb3\!vbA^!vbB!t61]!s}+]!t63]!t6A_!t6>!wpGbQ21f`!wp]a!wp%_!wpRd!wpU!vM-_!v<+`!vM3`!vMAb!vM@!sh$a!sy3a!syAc!sy<!wFGfQ21fd!wF]e!wF%c!wFRh!wFUWfc!v83d!v8Af!v8>!sf$e!sfAg!sf:!vvGjQ21fh!vv]i!vv%g!vvRl!vvWg!u}Aj!u}:fV!#WWOjfiQ1sfhO1Q1t!s,%u!s,%vfh!#WW%g00nRS2^Q1ifjg00o[S2_!ti'!#dw$g010iS2`g011HS2a!s8$1gS2bQ1WQ1sfiO1O2g013?S2c!s:/O7!vU$!t''14WS2d!t''dQ2`!s%$a!#e?$eQ!sw&t!sc%Q!sr&t!sr95cS2f!sr-!se+u!se1u!se-g016oS2g!sj$Q!#vO&!v[&1SQ1v!sS$6!sQ%8@S2h!sQ$!sH$!sD'!#Pj$19OS2!sA33!sA%:gS2j!wmMkfj!sg'<g01<:S2k!sK$!vf&!uy&!uA&!sQ'5!y|/!|-GoQ21fm!|-]n!|-%l!|-Rq!|-U!xR$lQ!zF3!yC'!xW'sfk!xW/!s5&!y>/mQ!z,0!yx-l!yx1l!s`6!ys:!s`0u!s`0!yn$m!yn9l!yn&Q!yi%m!yN+l!yi&Q2!s<3!#6r$!y_Nnfm!sb'<Q!yZ-l!yZ%!s,$!u$$!sL'!yZ2!us'n!vU<m!vU1m!vU3n!vU<!s`0u!s`0!vU$n!vU9m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'5!}/QsQ21fq!}/]r!}/%p!}/Ru!}/Zp!xl<o!xl1o!xl3q!xl<p!xl1p!xl3q!xl9p!xl1q!xV+p!xl-!s<1!xlTrfq!sb'!xl0!u<$t!s,%!u$$!sL'5!|A7r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!{]OwQ21fu!{]]v!{]%t!{]Ry!{]Zt!x0<s!x01s!x03u!x09t!x01u!wr+t!x0-!s<1!x0Tvfu!sb'!x00t!x0%!s,$u!s,%!sL%5!zy0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$u!s,%!sL%5!z=M{Q21fy!z=]z!z=%x!z=R}!z=U!wL$x!wL9w!wL1y!w6+x!wL-!s<1!wLTzfy!sb'!wL0x!wL%!s,$u!s,%!sL%5!yY-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$u!s,%!sL%5!y1Jp+01@Q21f}!y4]~!y4%|!y4Qp+01B!y7U!w&$|!vl+{!w&-}!s<+|!w&W~f}!sb'!w&0|!w&%!s,$u!s,%!sL%5!xg+if~!tJ+}!tJV!wL$f~!se'!tM0}!tM%!s,$u!s,%!sL%5!xOLDQ21!w5$!xR\p+01C!xU$p+01A!xXUF!xXUi!t9$!vv'!vA$!vyZC!us%!sk%A!w#2!s:&Q1t!s0+u!s0+!sX+5!xX&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!xRJH!xR&F!xR`G!xR+E!xRUJ!xRU!vmQ!s'$E!v;&D!to&g01=JS2l!sG$O1Q1\!sz&!s6+Q2Vg01>_S2!t1A!t#&EO1O!uy$G!si%!z0%W!s3$g01?oS2n!s\'O2S2oQ1EO!#]M2!wY$!#i{@!xx1F!xx+F!xx+F!xx+F!xxNL!xx&J!xx`K!xx+I!xxUN!xxQ!sN%f0Q!x4%H!x42I!x4'Q!x/IH!x/'J!sd%!x/-IQ!wu=K!#nrB!t`,J!t`RI!t`'K!sd%!t`-J!t`>L!#ku>!yU1J!yU+J!yU+J!yU+J!yUNP!yU&N!yU`O!yU+M!yUUR!yUY!wf,L!wfRL!wf'N!u$%!wf-M!wf>O!#p]B!tNKM!tN'O!tS$!tN/N!tN>P!#mx<!y41N!y4+N!y4+N!y4+N!y4NT!y4&R!y4`S!y4+Q!y4UV!#3cZ!wTKO!wT'Q!w'$!wT/Q!wT>S!#rNA!vU&!sf<T!#rN:!x:1R!x:+R!x:+R!x:+R!x:NX!x:&V!x:`W!x:+U!x:UZ!x:[!vl$T!vl>W!vlIU!vl+U!vl+U!vl+UO1O5f0!sZ2V!sZ+V!sZ+V!sZ+V!wH%!$Fu&!#kf&!tb$O1O2Q1eQ1d!$H%,2S2p!w@&!sX/t!sX-!$HU6!#Z1&!sM-x!sM2g01@LS2qg01A`S2r!tp&WO!v9$!s5$!sW&1S2s!t'-g01C?S2tg01C\S2ug01D<S2v!sA%D\S2w!sr/O2O1S2xg01F=S2y!sA/S2zO2Q2tQ2uQ!sf$Q!sa%!tF'O2S2{O1S2|Q!s_%!s?/}!ta&]Q1VQ!so$1]Q2|Q2x!y;/!{TJ]!{T&[!{T`\!{T+Z!{TU_!#GGS!yZ5Y!#_g$!yH<Z!yHIZ!yH9Q2qQ!y>+Z!y>%!y//!x86!sO'!xs%~Q!xn+!s<$S30O2Q!x81!s9$!x8&~!x81!uH7[!uHI[!uHF[!uHK[!uH+31!uH,!s<$S32!uH52!uH+31!zXTa!zX&_!zX``!zX+^!zXUc!zXa!wn$]!wnI^!wnF^!wnK^!wn,3!wn,!s<$S34!wn54!wn,3!z6>!tw$_!twF_!twK_!tw,5!tw,!s<$S36!tw56!tw,5!yeRe!ye&c!ye`d!ye+b!yeUg!yea!wE$a!wEFb!wEKb!wE,7!wE,!s<$S38!wE58!wE,7!y<2!tN/c!tNKc!tN,9!tN,!s<$S3:!tN5:!tN,9!xkPi!xk&g!xk`h!xk+f!xkUk!xkW!vt/e!vtKf!vt,;!vt,!s<$S3<!vt5<!vt,;O!~X3!t/7g!t/,=!t/,!s<$S3>!t/5>!t/,=!w{Nm!w{&k!w{`l!w{+j!w{Uo!}h[!vU7i!vU'!vR,!s9&!vO2!sE+j!sE&!#>T%!sx4!sF&!s&$2!sf6k!sfBk!sf,!wZI21!wZ&o!wZ_20!wZ+n!wZT23!wZU!v41m!v4Bn!v4,g01G`S3?!#7+,s!uu$!sg%W!#~W$!v7&!$9B9f0!$95'!ur$!t&$7i241z!tr$4frQ2pfEO6!st,0!$:8=p!su/1!$00&!tr0t!t7+!tr02!$1,1!th,!sW$!ul%7!tc&o!#@B+fB!tj/1!$1s2!sN+!st00!tg7u!t6+!tg03!$&71!tg,!sW$2!tg0l!#;D+f?!tg/2!$&}2!sN+!st0!u]&g01H<!ztC!%+f'ra!{%/,2HH!zu%!}&&E!sD$!yj$!s0$g01IUS3@Q1dQ1KQ24O1S3AO2S3BO2S3CO2S3D!sf-Vp,1SO2S3E!zT$tp,1S!%090!%7A32F!ze$!s$2S3FO2Q!t4%GO2S3H!t4%g01J2S3I!{o$!yq&!{i&t!z&,2p!sc&O2S3J!tn/!xb+!s[,d!s[7K!s[1f!s[3!wg+!#UD$!#@U'2!sj-L!sj1!$L4%O2S3M!sm'!$LH,!ud'NO2S3O!sa0!%?u'2S3P!sa&!s:'!v|02J!vZ%Q!s,%RO2S3S!s~&TO2S3U!s~/g01JNS3V!y?$!uS-!s8+Q2}O2S3W!uH+X!sb/KZS3Y!sb+S3ZQ3I!se$!s;'!|;&2s!v40[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3b!#8S$3DQ3b!#7vI9!#7v$27!#7v_8!#7v&26!#7vT;!#7vS!uW&\Q3HQ3a!u`J=!u`&;!u``<!u`+:!u`U?!u`U!uW%\Q3JQ3`!u`JA!u`&?!u``@!u`+>!u`UC!u`U!uW%\Q3KQ3_!u`JE!u`&C!u``D!u`+B!u`U!%2-T!uW&\Q3LQ3^!u`JI!u`&G!u``H!u`+F!u`UK!u`U!uW%\Q3OQ3]!u`JM!u`&K!u``L!u`+J!u`U!%-LT!uW&\Q3UQ3\!u`JQ!u`&O!u``P!u`+N!u`US!u`U!uW%\Q3XQ3[!u`JU!u`&S!u``T!u`+R!u`UW!u`UXQ3[g01Le!#DTd!#Ci$!sN%O2S3cQ1]!s6'Q1K!%G]$3dO2S3eO2p+02B!$e]Np+02V!w/%!#K'$T!#qB&!s0%u!s0+v!s0&!%>H$!#Ga'V!$^HD!t,$O1!$Km+!s8,!$TO,!ss&!$U48!si4t!si>!$M@8!si4u!si3g!si+!$Fl6!sT'!$Fo+!sR$!sI$!sE-!$A2%!sB8!zy$!$6aP2W!t`&!sk+!$:P12!#vo'2!#vo'2!#vo'!sX$!$ecRp+02[!}-&Y!}-`Z!}-+X!}-U]!}-T!xs+X!zSIW!zS4W!yh6Y!zS?X!zS4X!si9!zS=X!zS4X!zS6Y!zS<X!zS4Y!z7/X!zS1!sB4!zSWZ!t`&!sk+!zS3X!zS+X!zS+X!zS+XO!$f\:!t'$!w6?Y!w64Y!w66Z!w6?Y!w64Y!w66Z!w6<Y!w64Z!vr/Y!w61!sB4!w6W[!t`&!sk+!w63Y!w6+Y!w6+Y!w6+YO!$g=Rp+02_!~a&]!~a`^!~a+\!~aUa!~a]\!y\?[!y\4[!y\6]!y\?\!y\4\!y\6]!y\<\!y\4]!y@/\!y\1!sB4!y\W^!t`&!sk+!y\3\!y\+\!y\+\!y\+\O!$h,8!t%$!vI?]!vI4]!vI6^!vI<]!vI4^!v,/]!vI1!sB4!vIW_!t`&!sk+!vI3]!vI+]!vI+]!vI+]O!$h]Pp+02c!|}&a!|}`b!|}+`!|}Ue!|}]`!xo?_!xo4_!xo6a!xo<`!xo4a!xS/`!xo1!sB4!xoWb!t`&!sk+!xo3`!xo+`!xo+`!xo+`O!$iD6!t#$!u\<a!u\4b!u@/a!u\1!sB4!u\Wc!t`&!sk+!u\3a!u\+a!u\+a!u\+aO!$ikNp+02g!{K&e!{K`f!{K+d!{KUi!{KU!x&'d!x&<c!x&4e!wf/d!x&1!sB4!x&Wf!vf%!sk,!x&3d!x&+d!x&+d!x&+dO!$jI4!s}%!tj-e!u-1!sB4!u-Wg!sp$!sk-!u-3e!u-+e!u-+e!u-+eO!$jjO2k!z0&i!z0`j!z0+h!z0Um!z0U!wT'h!w8/g!wT1i!sB/h!wTZj!v:%!sk,!wT3h!wT+h!wT+h!wT+hO!$k</!sx%!te-i!teZk!sp$!sk-!te3i!te+i!te+i!te+!%99%!y9Jo!y9&m!y9`n!y9+l!y9T31!y9U!w3$l!w3/k!w3Zn!us%!sk%l!w36l!w3+l!w3+l!w3+!%6j%!tGVo!tL$!sm&m!tG6m!tG+m!tG+m!tG+m!$SaL33!xR%31!xR_32!xR'30!xRU5!xRU!vmP3!uW$0!v;&o!to+l!sB$O!$fA/!s6&!$YyK!uf$!uo$2!sd%!y~%W!vq&!$UK:33!$k8M!tb%t!s0+u!s0+v!s0&!x\L7!x\&5!x\`6!x\+4!x\U9!x\Q!sN%f!$k8%33!wu24!wuR3!wu'5!sd%!wu-4!wu>6!$k8K35!t`R4!t`'6!sd%!t`-5!t`>7!$k8K!t`%t!s0+u!s0+v!s0&!yUL;!yU&9!yU`:!yU+8!yUU=!yUY!wf,7!wfR7!wf'9!u$%!wf-8!wf>:!$k8i!vB$!tN$:!tS$!tN/9!tN>;!$k8I39!y4+9!y4+9!y4+9!y4N?!y4&=!y4`>!y4+<!y4UA!#3cZ!wTK:!wT'<!w'$!wT/<!wT>>!$k8D3=!sf>?!$gJG3=!x:+=!x:+=!x:+=!x:NC!x:&A!x:`B!x:+@!x:UE!x:[!vl$?!vl>B!vlI@!vl+@!vl+@!vl+@O1O5g01N;S3f!v4C!#zm=!%^N&!s%%eO1S3gO1S3hO1S3iO1S3jQ1Ng01OPS3kg01OlS3lg01PWS3mQ3j!sa&3jO1S3nO1S3oO2Q3IQ1K!&CG$3p!s1$8O1S3qO2S3rg01PoS3sg01QTS3tQ1WQ3mQ2uQ3Ig01R3S3uQ3jQ3pg01RUS3v!sH$pO2S3wQ3oQ3qQ!s:&!sw$xO<Q2Kg01RoS3yO1g01S[S3zQ!s3&T;S3{Q1W!s3%YS3|!s3'U7S3}g01U[S3~!s;'VFS40g01VeS41Q41g01WES42g01WeS43!$lK$XPS44!tf+45g01Y3S46Q!s<&qO2S47O4g01YZS48O7g01Z:Q!t6&Q42O2S49g01Z\f0f2Q3vQ2Cg01[NS4:O2S4;Q1H!s9&nf0f2O2Q4:O3dg01\ZQ1WQ1Vf1O3O4S4<i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q3rf0i287__arith!s<$8O4i297liafas!sO%9O>Q2W!yo%g01]9S4=!tH$Wg01]VS4>g01^2S4?!s<%O2S4@Q3jg01^RQ1E!zK%2sp!zP1O6S4Ag01_eS4B!s`%Q1VQ1VO4S4CO4S4DO3g01`ES4E!sF&4DO3!|]%1!$&]$!#[9%g01`bS4FQ1<f0O2S4G!z=%4GQ3SO!w'$Hf4f1!&^T%2S4IO2i2:2Hx!}r$:!s+$!t#$4H!}^0E!}^1!sQ$!}^$!}#a3nQ1NQ3kQ3lQ3mQ3nQ!|@/YO1S4J!yU&KQ3sQ!|-1Q3uQ3nQ4J!{h&4JO2!{y'!{n%!{\$Q!{d&Q!{_&Q!{Z&Q3}!z@,0Q!{F$Q42Q!{<$!zy&!sy$46Q47O4Q48O7Q49Q4<!yq%!ye%!y\&4Kf0!yQ'!yF4Q!yA'Q4>Q4@!u+$AQ!xM%LO3Q!xH,L!xH1!$G\+!x:/W!x:%Mf6f1Q4I!#6x%!x+/M!x+0G!x+:g01aL!wz3HPO4!wH$!$N5%g01b]!sK=!$Jf,g01d1!sP9Zg01eC!sB81\!so%g01fUS4N!ug&!ud&!s5'Q!$P='1;O1S4OO2S4PO2!tD$gd!t$Ci6S4Q!t$1!s5'Q!sm+jD!{2Sp,2HFO:g01kYS4R!$N?&!%=A&!$QY12Q2I!$Q?%4S!s/'TO2S4UQ4TO2!sW6!s%3;!s[%V!$R834!$}e%]!sk1!&c11!st21!&c7$4X!sk'Y!s~3!s$%Q4UO2O2p+03I!&[@:p+03N!%$S+=!#>y%O!&W&%3q!&X'$4ZO2Q1P!yq$!$kf+!sU41d!sU&[!sU$!vq+!xf%\O1S4]!sd>b!sd&^O!&Zd$!sL9!vG$!$V$$S4_!sY&`!tn&!$:,%!&S:Lp+03R!#C2%P!#C2_Q!#C2'O!#C2T!&AaT!v:/QQ!wgBRQ!wY$!wD7RQ!w69RQ!vs<!sg1S!t&=S!t&:S!t&9!wuJV!wu&T!wu`U!wu+S!wuUX!wu`U!vP=V!vP:V!vP;!se1W!se:W!se7!w5JZ!w5&X!w5`Y!w5+W!w5U\!w5`Y!v3:Z!v37g01l3!s\$!uI++03Xp+039O5g01mHS4a!#pS$3Y!$c]41Q1LO1S4b!#7C&cO2S4dQ3hQ1!sl$XO1O5!$gh%!s8%YO1Q1WQ!s|+[Q!sV$f0O5!uH$4f0Q1[p!zh$6!sM,Z!sM%Q1[!tf$nP!sb$!u+/Zp+03;O5!t%/!u#,4YO1S4eO2S4f!sn$^!sZ$!#NT%ogp+03\!su/!tQ$<!su/\!uv5!&v?%S4gO2S4h!t#$`!sd$!t#%21;p+03]!t#/\p+03=!t#/!$gV51Q!vr'O1S4iO2S4j!t+$c!si$!vt/!s8$]!vt2_Q!sV$!vt1Vp+03T!vt/^!sM%Q1V!t|$2R!sb$!t|/!vE$?!t|/_!t|/9O1S4kO2S4lQ3o!$fi+5g023lS4m!#RIbaO1Q3i!#HP/!s=,!#HU+3O1Q3dO2S4n!#HR8!s['!sS+v!v[$!s4%O2S4oQ3iQ3d!#Q_&!sr$p!#Hoh!t4-qQ!#Q$+!t1$r!#I&Cn!#I&2!#KU0iQ2`Q3oO1S4s!v-%3dQ1bO2S4t!#KU9!u^$4pQ4sQ1b!v$'!sX$u!ugdr!uW,!sy%v!uWDt!#K[3@g025AS4w!#KQ%!x'&g026N!#Q\@x!#Kw%y!#L3&iQ!s:&O2Q!zLjj!zL9j!zL2pO2S4z!zLI4o!#Y6$Q3w!wHd!yy%5!w=Dz!ynAjQ!yf+p!x9&{!yf:!u0&!yf&!y[f5!u9$!yPE{!yP5Q4wQ!xl,j!xl,g027hS4|Q1d!#8K%a!#Ov$28JS4}Q1]!s@2!x;$!s5'Q1d!sR%nS4~!sO2O3Q!s:/b!$<T$CQ!s{2c!s{1c!s{&!#?~Ij!#?~%h!#?~_i!#?~'g!#?~T!&E[R1!uu0d!w4&9KS50Q1WQ2CQ1Wg029iS51!v`0eO1O2S52g02:FS53!#<B%e!vP&S54O!#Q>$!'-r7!s%+|O1O1S55O1S56!#P=2S57!tP%Q!t-03pO!#RA'!'5M11Q!sl78!u>+:cS59!sq:!#R>41Q!tg%:!sy5;!tO-!'+m0!sT7<n010!s#$20000!s401!s41Q1W!xB$Wf0Q57O3!#>X$S5=Q!{}/!wD$!z{3e!z{1!wQ'Q5!{d3f!{d:g!sg1g!{d+H!xz+Q51f1!wU,i!x]+>O2Q!wu5i!#6c&5?Q!wM'Q!wH+!sD'Q5;Q!vBAS5@!vE257O3!z|2h!z|&;@S5A!to4BQ4}!uR$!s>0!sg'!s;'O2Q5>O3S5C!u;,j!sj+D!vS&!sm+k!sA+E!sp0k!|+%F!vY2Q4:f!s?$G!vJ6m!vJ+H!vJ6!sD,I!vMGJ!vM9!u/+l!u/+KQ!vK+!t2,L!u\0!s>'Q1]Q3p!s;,O2Q5HO3S5M!u<,n!sj+N!vK3o!sA+O!sp0o!vK%P!vK5Q4:O2S5Q!vL+f1!v9541!s~+R!v97S5S!v<3T!v<A40!sx+U!#BY%57O2S5V!tq1!tf$58!t=3!sT$3eS5Xi2;2H1!}y$;f0O1!um/40!um%Yg02;bS5Z!uD4[g02<DS5!%Cl&!sF03Q5RO2S5]!u~,2!s`+^Q2CQ!s^2!#@~%3S5_!u<6!v|+!v^7`!v^3a!uX$S5bf1!t204!t2+cQ!vK9;!t&3d!vK'ei2<1e!vJ$<!vJ$2ZQ5cO1S5f!sr:!tv4g!sr'hi2=1n!sr$=f0O1i2>1bn10212>12001021112<1112=pB212>!s+$0!wq,n20!sU$00!sU&000!s'$i2?2b!#@a$?!sa%i2@2H!sa%@!xT'!~h+l!xT%iQ5LQ5MQ!{|+5OQ!{X82NO2S5j!uW$!ze:5U!v/4j!zH9k!v/'l!zB-5YQ5[Q5]Q!y=+!y$3!st%!xd4m!xd&nf1Q!xO6j!xO9o!tR'p!xJ-!xB6j!xB9q!se'r!x=,!x8j!x2/!x+,!sUHi2A1H!sZ$A!uF$!#;z'h!#<c'BQ5CQ!#9$'5EQ!#8\42N!#8\$s!uq$!#7Y95K!yQH2N!#6'%t!yQRt!yQ9u!w>'v!yQPt!yQ9w!yQ&x!yQ9t!yQ9y!tR'z!yQAt!yQ9{!se'|!yQ~!yQ/Q!~EJ2N!~E&}!wrAg02<gS5~!%Li14!#E-$2S6!#3s&VQ2uQ6!%Ji$5~Q2{O1S6!sA+|O2S62g02=LS63Q1dQ3AO2S6!#vw'dO2S65!sU&3A!#D2%VQ3B!$0R&!s+%S66!sK&!sY%7Q3kg02>4S68!s}%f1O3pB0000i2B2Ha!v:$BS69Q!sS$!t1'!s~/!sF$:Q!tg%4OO2S6;Q!t\+4O!t\+4P!t\3<!s|&!tL%4O!tL,!tF'=!tF0!sh0!sF$>!vv$!#Rf0g02>XS6?Q1W!#Rq&f1g02?6S6@Q1W!}j$6AO4S6B!#S2&g02?TS6C!#S77!#SN>g02@8S6DQ1WQ1!'^?%2S6E!#Z@,!w1$F!#Sn%S6GQ2[Q41O1Q!t=VQ6Fg02@[S6HQ6E!sz+I!sz+!#^hE58O2S6Jg02ABS6K!s<'7O2S6L!sy+MO8O8!#Ul:i2C4__x!#AP$!{|$3If0!ua&N!#<-$!w,%!#R?$WQ58!#3H$6P!xq/!x5$Cf0!#6{$48O1f?fCO3!t4$8i2D8__sat201!s8$Di2E!s8'2!s8$Ei2F!s8'!s\%Fi2G!s8'!#WW$Gi2H5cstr!~T%Hi2I4cstr!s4$I!~:1}!#6K76Q!u3&Re!#6KO}!#6K76S!st&T!#6K%!~~45!~~'UO1S6V!#3%,U!s>%WQ61Q62Q64Q66Q69Q6:Q6;Q6<Q6=Q!{{8Q!{R,!z6;!zXE!y~R;O2S6XQ6KQ!yn-Y!yn?!yf,6NQ!yR,;!vO&Z!yR><O1fCfGO3S6[!yU%!yI%!y=%!y1%!x}%!xt%!xl=!#:e26\!tM&]e!#:e06VQ!wP~!wPo<O2S6^!wP2_!wPV<!v%&`!wP5Q!w>c!#>>26!#Kl%6be!#Di~!#DiR!#Dd+!sUHg02AiS6cp!#Zp$g02CFS6d!s5$p+03_p+03\O3O6!v2&!sQ+!ut$g02DWS6eg02E8S6fg02FFS6!$q\%3gg02GRS6hp+03ig02H\S6i!vy$EQ1Wp,1S!s0%Q4\!s9'!%AF%!s=%!%ZG'!s5%!%[9'!sD&!#\]&!s6'`!s6+K!z1$!'`x&!s$%g02I9S6j!s0$JFS6kg02KOS6lO4S6mO3S6ng02LYS6og02MgS6p!$GR0!s%[4sO1S6qO1S6rO1S6!s5$tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79Q4cQ3hg02O5S7:Q1[O1S7;O4S7<Q2EQ6fQ6oQ79Q4eQ3hQ!uf5!sm%=O1S7>O1S7?O1S7@O1S7AO1S7BO4S7C!sp%g02PCS7DQ4:g02QQS7EQ7:!#uP'1S7FQ!sW%G!tI1kQ3oQ6pQ!s~%HO4S7I!sH1iQ3h!sr$VO1O4S7J!t@+RCg02SQS7KQ79Q3q!#|-0X!#dR'7LO3S7MQ7KQ7H!#E9%3S7NO2S7O!t;&!u1'T]S7P!t='!tE/Q!sO2UO!sL,FO4S7R!sG'QQ2KQ6fO1O3S7SO3S7TO3S7UO3S7VO3S7WO3S7XO3S7YO3S7Zg02VAS7[!|G'!$$y'Q1[f<Q!#jM$1[Q!#f=&Q1[f0!#f=&!#ql%!#zEf[O2S7\Q6KQ7\!#q2B!tW'Q1[O3!#q=&!s+$9g02WQS7]Q1[!$@`&eQ3qQ2uQ3hO1S7^O2O2S7_O2g02X1S7`Q1[Q7_!uAIg02XTS7a!#EwT!u]&VO2S7bQ6H!u]-!s^@7\Q46g02Y8S7cQ1WQ6FQ10Q1:!xQ%d!sk&!vL?!%h_'[!#K:%[!$Cs,:O1O2S7eO2O2!vi1O3O6S7fO8Q1yQ3z!'Z^$7gQ7g!$4z&?Q7gO1S7hg02Y[S7i!y[&hQ1PQ2tg02ZaS7jQ!#7,$jQ!#7$sg!#7$1g!#7$:Q6jO3Q6kQ6lO4S7kQ79O2S7lQ4cO2O1Q3hO4g02[kS7mQ7gf0O2S7nO!+'^'2\MS7of0O1Q7jQ7kQ7;O2O3O2i2J2bs!{t$JO2eQ!#9x+Q6mQ7<O4eQ6eQ6fQ6nQ7CQ7YQ!|z/!$2,,fO1!s0,f;!}0'!sB,!}7+!uq'!}>4!#B36A!}<I!#Nh%3O2S7p!}<$p!}<B!#A@$S7q!th+f0!t`%1!s>$r!#EY&3hO1O!#Ko$8i2K;!$UJ%_de!$V-$KQ7]!u^-7_O2Q7`!s80!uVH!#DA9!}cW!}X&!uy'S7s!sVBpQ6H!~A'_O2S7t!sa+uO7!#Ej'!tZ:!t,F46Q!~J-S7v!#EyBS7w!t\$!~[&!{8%xQ1]f0!tq&yO!&';+f!~c$zQ3If1Q!~k%S7{!#FE-S7|!x?/p+03aO2!#36,KO3O6!#33$!#3'-7hQ!~v3Q7lQ4e!}-+Q!|w,Q!|r1B!|r%!|l<C!|l1GQ7X!y@_!#V_A!y%0!#K,Iq!x#$!s['!#JuF!#Uz$!wt$!#si$!#@T$f1!#[%/C!wR/f3!wO1Q3IQ7j!v@$FO2S7~!s4'BO2!vd6G!vd1IQ7W!#4R/!$;c/!s/+f7!#4P%!%{T+!#4O&!sI+!#4N'S80!w_&7qQ!~x$!$<['1S81!u3/S82Q7!'U7,!#=[2oO1S83!z_$84O2S85Q7!'R?,8!#5b%p-0p-!#6@$!s%'2EQ3yg02]JS86g02^6S87!s?$!'H1%2S88g02^_S89g02_KS8:!#8L$`4!s-&]!~@'Q!sa&aO2O3S8;Q!sQ$!s<&3hO2Q88!#Iq%aFS8<O2S8=O2!zT'O3S8>!zY,!#_z0!s6&!s+/!sB'4Q!#`9$!up$?O4f4!sM'!s=$3O2S8@f4!sV'O4!sI%!sC$!vQ$AO4O4S8B!#64Xg02b2S8!sY8f6O6!#aIBbVS8DQ!#9e'4XO2!$?7&RO2S8EO3!|t$!#@w,24!vL%!#a_'8GO7S8H!#U`B!#6iY!tm%7pg02c9S8I!t{,1YO2S8JQ7tO3S8K!tx%!te-LO7S8M!teZ!vq:7O6S8N!u$G!vo&b!vo,FO2S8O!tu4PO7S8Q!#eBa!sz$K!sz+R!#;#i!xe+<O3S8S!#;5'O8S8TO8!#Z6Di2L4__x!#9$$Li2M4__x!#42$Mi2N4__x4!s4$Ni2O4__p!#f$$Oi2P4__p!s^%PS8U!#3E51\f4Q1]Q2tf3!zm&V!&/E&8WQ1\Q7z!sF&1Q1ef2Q!+H;$S8X!&1B$8!yW$ZQ1\f7!sO&4Q!&5G+8[O2S8!#<~$dQ1ef4!#=>$8]O2S8^!#=A+!~Z$_Q3If4!$e1%!#\c1!#\o1!s+$L!s+$M!s+$N!s+$O!s+$PS8`f0Q3EQ3P!%K`,1S!+$K+!#6['p!&uB&Op+01_p+03^O:!#>A\k!#>A$o!#>A>H!#>AAI!#:[0JQ7V!#:[/!$P0%Q1Vf8!#Gy&VQ!#:I'1V!#R'p7bQ6KQ7b!#QxIVQ1V!#Qx2Q7]Q1V!#G,+V!#QSK!#Fi^!u$'S8a!sVD!#Eb0!#Q-EVO2S8b!#uE%!#Py;8c!yQMi!#DlE!#Y5%!yVAJ!yV1OQ7U!#@f5!$n8&!|#$7LO2S8df!&cw&!&=g-dO2S8e!sP'3qO2S8f!$E7'4S8g!#Ew+!#?|,Q86!#?7&eO2Q!#>h2h!#>h1!s+/8@f3!#>,+f2!s2-!y7+O4!#>,Ag02c\S8i!yUU!#;v&Q8OO3S8jQ6H!#;v&!+Ue%2S8k!#X8G!sq%8kQ!#<d/8O2!#<a%l!#>[%!#Gt'7!#:dfl!#IG2!u|`!#<j$7L!#DD$m!t0$!utR6F!#=J%!sz+7O3S8n!#;T,O8S8o!#;P@!#;H$!#;@$S8pQ!z-+!{1'f0!#>a%qf!$u-%8Xf0O2!$D%+ef3!#:a'r!s^,2!uU$f3!{d'f3!$27$!sA$3q!$Mf&!#9|>S8sf0!#9W6,1Sf8!#9N$5!#9N-!|s1VO2S8tg02d@!#Jf/uO6!tu+!#La&9O2S8v!u%$!s<-HO2S8w!sp$!}{+8w!u>'Q8v!u?+!#373O!#370QQ7T!$\t&!tf$x!#4:&!t8%!#43&S8yQ8yO3!sv4QO4eS8z!sy-RQ7S!#blKdaS8{!#8DXKQ4q!yk'6!#:HE!#jm%3g02eES8|!xL%!#7o0S8}!%%O&WQ8yQ7~O3O1!uk4R!vc3!#i'%Q8zg02ebS8~!sB%O2O6!s$3g02fCS90!sx/!#it%<Q7ZO3O4S91eQ91g02gPS92!sr$!tP'hQ7k!+Sr$!#jN%!s/%R!s84!#kd'!#lc%Q!#m3'!#m^'!#n@&Q7<!#k>+O3S9!#b[/O3S94f0O4Q!u'+hQ7kQ94O4S95eQ95g02hdS9!#uB$!$o\&kQ4ZO2S97!$x}=kQ4[O2S98Q4]O3S99!sG6^O2S9:!+X|$9;!sG6`O2S9<!$pm1S9=!sQ52:O2S9>!sr&?!sG6HO2S9@Q1P!{_%3S9AQ3kO2S9BO2S9CO2S9DO2S9EO2fIQ96Q99Q9EfE!s1$;Q9DfA!s1$=Q9Cf@!s1$?Q9Bp+03e!s4$AQ3kp+03dQ1NO4!s$,!t[,!vP$Q!#hG'k!#hGth!#hG1h!#hGH9FQ79O2!x7198!t|&9FQ6pQ7=O1S9G!sL4:!sL1?O1S9HO2O1S9I!sO0<!sO1>O1S9J!su4>Q!s]2@!s],!#Aq+1O3!x+$!s$,S9KeQ9Keg02i?S9LQ9F!xh&EQ4?!#U=$jMS9MO2S9NQ!%;y$9MQ3qQ79O4Q2EQ!s=/1dQ9G!s=6bQ9H!s=54_Q9J!sT6M!sT81U!#vB+Q2KQ9N!wd1S9OO3S9PeQ9PQ96Q1\Q3EQ3I!$t}1!s%~!s%N4W!$^}2!s$1S9Q!sGA!s$ES9RO1S9SO2S9TO2S9!&[~/Q4\O2S9VQ3IQ4\Q!sM%WO2S9!&[f$\Q3c!v[$!|[&3pO2S9YO2S9Z!sG'PQ3I!|n,!si%[O2S9\!sH'MQ3I!}%,!sH%]O2S9^!tZ0!}<%iO1O2S9_!$K,+iO1Q1KQ9QO1S9`O2S9aO2S9b!sc1`!sc-cQ!$^:/!s[%dO2S9e!#4f%fO2S9gO2S9hO2S9iO2S9jO2Q96Q3EQ9T!#bO'Q!#n^n7s!#[[:3O6S9kO7S9l!#Yn+s!#XiB!#X7$S9m!#W~&\Q7xf!uy$nQ7z!#C13OS9of0Q3!%9C$+01b!$>}&!#Bq%!ulx9k!#GLAj!#]e09pO7S9q!#kTH!#\T$!#Hq$!yp%!$z_&S9!v^Lt!v^+!$e<$8q!#Z]$9uO2S9v!#pP$!t+%w!vs7xf0Q3E!vs:O4Q96Q9XQ9j!s/$VQ9W!w/y!vG@!%H%%TO2!#oZ09k!#o_J7bQ6Hg02k[Q!#M/-4OO2O3S9y!#EN&!w;Jz!zs,1]Q4Tf0O2!#K}&1VQ2nf1!$M9$9{!#p50!w<'|f0Q3C!%A>&1f!{2~!{2L!#y'$!{2+!vyK9yQ46Q!zy+!vaK}!zv1f0!#cB%Q3IQ9{!zp$!vW7~!&yw$4T!vZ$O2S:0!vd;!z{&ZQ9iQ96Q3cQ9Y!#L6%9mQ!#3T$e!%$5'+01H!wL~!wLR!%-I'!{GLp!%$8/!wLJ:1!wL5d!wL&f!$hs%:!wN7:3f0Q3c!v\>!wD&\Q9h!wD$PQ9[!wD3T!#f`+!'VP$!wE~!wEJ!#\-+EO3S:4!#8,0:5O7S:6!wY+!#7MK:7!#7M1!#X?$R!#k3&:8O2S:9Q!#7J7::f0!#j,/!vK5!w4&^Q9g!w4$MQ9]!w43N!#jW/R!w4:!#n$5!#xh,!#wOD!#u`[8NQ8LO7S:;!#tbp8O6S:<Q8PO7S:=!t&C!#sB,9sO8S:>!#rFF!#]t-!s+$N!xf%!s+$Pi2Q4__p!#lE$QS:?!w,:!y4$6Q8YO2S:@Q1\f8Q8[O2S:AQ8^!#po$!#5n/!#pmU!s+$QS:B!#ps%M!#pvIN!yJ$p+01bp+03aO;!z=6bQ9f!s/$_Q9a!z=21!$5j&kO!,;}$!s5,p+03d!~[~!~[/!$4m/!#B|L`O2!~b+C!~RKD!~R/7y!#6T&9`O2S:E!~G7F!'5u'!v;+!vGB!w@&e!w1$6Q9cQ9d!w@6`!w@+bO2!s5,p+03c!#;<~!#;<Q!%9\&S:G!wm-!w8MH!#:m31bO2S:IO2Q!w89J!w8,`!w8-!v?>O4!#[-1!#[0%!',i'2l>S:K!#[2%l!#[2ti!#[21i!#[2H:LQ78O2S:M!#BC$:MQ9SO!%YL&!#QB&:KQ:LQ7=O2S:N!sO&N!sO>>O2S:!$lj%:OQ3p!sO;?O2S:P!sO&P!sx>@O2S:Q!sO&Q!sO>AO2S:R!sO&R!}Z%!sO72`Q7AO1S:SO2S:T!sW&T!sW'!#\=0O2S:UeQ:Ueg02mHS:V!si$EQ4?!%BL$O2S:WQ4B!%BZ%78Q9SO4S:XQ2EQ!s@0=!s@&Y!s@4>Q3pO4S:Z!s@4?!sZ&[!s@4@!s@&\!s@4AQ9`O4S:]!s@3:S!s@&^Q2KQ:WO1S:_!y91S:`O2S:aeQ:!#7W%eQ3keS:bg02nWS:c!{-&m!{-uj!{-2j!{-JdQ:_O2S:eeQ:eQ96g02ofS:f!#iA%l!u$&n!u$uk!u$2k!u$JgQ4Bg0314S:hQ2CQ7MQ2NO4S:iO4S:jQ1\Q!u5-!sU$Q!sP&N!sP&kO4S:l!sP?KQ9H!#a\,jO1S:mO1O1S:nQ1KQ4SO1S:oO3S:p!s{&qO4S:r!s{A79!s{-L!#`#%:sQ1KQ:mO1S:tO3S:uQ4:O4S:vO4S:w!sxBH!#qu/S:x!sc&yO4S:z!scE!%Nf%1dO3S:{!sc&|O4S:}!sc>:p!sP&~O4S;0!ulD3qQ1UO3S;1!s^%;2O4S;!#hM$S;4O2S;5O2S;6O2S;7O2S;8O2S;9!#_p$!#4/$8fO2S;:Q1]Q8dQ4PO2S;;!#<Pa!#_L,!#XADQ!#}>'S;<!#<4I;=!tj&9n!#Wv&tf1!$+k$;>O2S;?!#<85;@!#`+/dO3S;A!#;~-S;B!upc!#_>I!$$v%S!#RjP;C!um'v!#N_%1!#}=$!%#t1!ug+D!#^x/!ug$E!#>g2!#:$&!#~%$:g!#~?$;F!vl&GO2S;H!t=%Q;F!t>,O2eg032@S;I!s\$MO2eQ2!tp$4E!{7'iO3S;Jg033KS;K!{10=!sJ0LO4Q!so%;LO2!$q5,101eQ:jeQ96Q:lQ;9!$Lr6\Q7x!{$$e!{$&M!$2]';N!#P|%;M!#P|@TO3S;O!x}1P!#Q&~!#Q&1!#PcD!#P%O!#VAH!$/`'!zH'S;QO8S;R!#Pad!#PY%;S!#PY;:@Q!#PE$!$Bx&1d!yr&S;T!#PPe;U!#PPQP!xv$!|9$p+03cO;S;V!|>28tQ8u!&g[$!|F3HO2S;!$-S%;XO2S;Y!|F'W!uR/ZO2e!{S&7N!|D7kO3S;[Q!|?;!sE$\!|?,\!|?6l!|?%rQ;8!#8:+!'R+-:nO2S;]O2S;!wG&!sB-o!tz+_!#8Y~!#8Y4!$7{0!tr%`O3S;a!z^+b!#6'Jc!#8r7!sz%dO2S;e!#616f!#a+4P!#Mt0S;g!v3b!#`,,!}]I!v,&oO2S;h!}h4i!v0Kj!u$&:9!#95'!xY-k!v,7l!#`f4PO3S;m!{}2!{u59!{u$n!w7&o!$8C';n!tC,O2S;p!{r':p!{r7qO3S;q!{r<!sE$r!{r,r!{r6r!{r%wQ;7!{r$!ty,!~j$:sO2S;s!to'!s:%t!tp-t!sY&:s!s>$S;uQ!&BX%34US;v!th+1PQ;sO1S;w!$My$4:O3S;xO2!#9p%1!#{3p9pO7S;y!yb+!$KR\!z#3!v0$zO3S;{!y|+|!zjQ!vG$}!zj2!#@xDS;~Q!#=h'9uO2S<0!wx/f1!tl%<1O2S<2!{-,!ww,!{,/S<3f0!#A6+2S<4!zw/Q96Q;uQ;x!wg&!$OTB!ux@;zQ6HQ;}!ub&!$=u;;u!$=W1<5g035US<6!y`+;sQ3o!#6yl;|!#3%I<7!#63+<!#E%6<8Q!#GZ0!#GW~!#GW-!yu$;{!$Hi$<9!#GeV<:!#Ge1Q<!#JR$!#Gf:<;Q!#GV0!y=&3lg036jS<<!$i?&!&Hr$1]!#O`'3qO2S<=!%uX+<<Q2uQ1]g037DS<>!s`+!%wz-!&HvjqQ6H!&HnE<=!%ug2S<?Q1!&H7&;s!&H0-2tQ;sQ83O2S<@O2O2S<!&b%&g037fS<B!s^-FQ1<f!}Z$CO2S<DQ3IQ<CQ<@O2S<E!#^C$!s<+!t%%!$Iv&S<Fg038MS<GQ<DQ<E!sO31Wf!%;_$3Q3qO1S<HO2S<IO2g0396S<JQ<DO1Q3sQ!#EA$3I!sY0I!s=&<JQ3I!&O[$O1i2R1y!sH$!,qC$3S<K!u#$C!$K1%!u>%LQ<@Q<Ig039TS<MQ!#FP-!s%%2t!t;/!s19!sJ$!th$vQ1Wg03::!s7%g03:!#5#$!td$4O2i2S1m!s]$S!s+$=S<NQ;s!vN$!tf$;sO2Q83Q<Hg03;AS<O!z/&!t]&u!z5$!tU83t!sj&2uf0O!%w1&3S<P!zH-S<QOBO<O6f0O4S<RQ<F!%I]43!'{H%S<SO1S<T!#7U&uQ<S!s>%U!%E3D!#3F6!$Yf$A!$YN-S<V!#;yY!#7d@{Q!$V8MkQ46Q<9!#:u'S<W!#<u`p!tL0S<X!tOG8j!tO-Y!#NmH!y1'\!#<%%0!#<>%Zf1!#r\&2tQ<Z!}E-[!sT%f1f!s5$\Q3If2!#Yh%F!sK']!#N]4f0!~f&9O2S<^p,1Sf7O3S<_!#6R,!%H+;S<`!s/$Ii2T3Hx!#4W$T!zc&!&U-%O8!#oB2!#WL%!uJ%a!#EK+F!#>`-Q1\Q!#CK&Q!#CF0<aO1g03;fS<bQ2nQ:t!sr$O1S<c!#CX%O2O2e!#Eg1:uO4!#F:4vO3S<d!#F:;!sE$e!#F:'<e!#F:5w!#F:$zQ;6!#XG8!#XJ'!$ZN/!&8P'<f!#IT$<gO2S<h!vF,!sI-i!v$3mQ1Pf0O1Q!uz%!#cT'V!v#%j!v#-!wN$4!#G}%3MQ!t6%kQ1\Q!s~5!w$$!$\,,<l!$~G'!#GS%<m!#GS&!#Yg~!#Yg$!$y0D!$w[D!$w-d!#G^+qO3S<n!#OB0<oO7O8S<p!#Z-dS<q!#Y}88ZQ8\Q!$uE$8_Q!#Z''!y7,r!yZ&s!$uNa<tf!$uNM!#Z+3:S<u!#3@,KQ96Q<iQ<m!#I4f!#Lw$!$`,'S<v!#Am<i!#I72wQ!#I2,!#qN+!#Ch%!#a}~!#a}~1O1Q<oO8S<x!#aEk<y!#aED<s!#a3e<zQ!#`J0!#I2'Q!#I,,!%3N'!#I2-!{`-{!#I74Q!#I28!s95!#I<iq!#I<C!&?}3S<|!#I<+!zM+!#IB0!zd,!&DM'O1S<}O2S<~O2O2S=0p!'2z$Q!#IP'!s[+<CO2S=1!#IL&~O2S=!#<G%!s<,f!sm%3Q<GQ=1Q=2!sB,!#:K/!#Es,!%UV'=4O2S=5O2Q<JQ=1!#IE?!#Hx'<LQ<~Q=5Q!#Hh^<!#m,+!s/,!#GN%!#:Y&2Q<}Q=4Q!#H;M<P!y98S=6!#H,,=7Q=3Q<TQ!#GVI1!$zk-8Q89!%:r&!%:{1g!%:{'Q8<O2!${1/=8!#H=68@O4S=9!#H8Y!#F=H<!$v_+S=:!#4CB!sw@!$yP%!$zd$E!$z\$=;!|H'!#=9A!#H;I!#=?&=;O3!#]f,S=<!#5pNS==!x',!#G~$0!#HI-f0!#4-,=>!|Q%?Q8r!sS&!$xU$3If3!$xM$8]O!$xM,S=@!#6$:S=A!$xP/<^!{6+f7p+03kO5S=B!#61,!%ioA!s+$!#H_8!#p3-\Q!#om/!uR,C!#H\,!#DZ9;XO1Q!#EF/!#HG3x!#HG6yO3S=D!#HG;!sE$E!#HG'=E!#HG5z!#HG$}Q;5!#g[/<fO2Q;MO2S=F!s<'!$'t+2S=G!#Jv8fO1S=H!#Fn2=I!#Fn~!#Fn~!#Fn:!#BCE!~V+S=JQ;Q!|S%K!#F`e=L!#F`D!x4&rO2Q;T!#FNa=MQ!#Eh4=GQ=I!#Ehf!#>>$!&&M'!#>>;=G!#Ee1=N!#Ee-<f!#9o+!#gvj=J!#eII=Op!#w'6!~d+!#eM7=PQ!$&g0!$&d~!$&d~!$&dG<n!#Oa$=Q!#iJ1S=!$&dl=!$&dJQ<r!wd,!#j60!#HZ\=T!#HZ2!#Ew-<f!#Eq1<fQ<}O2S=U!#;D$V!#E^3<f!#EX%W!#D~%=UO2S=X!#EX%W!#E<+<f!z'/O2S=YQ<GQ=WQ=X!sO3!#EJ$Z!#EJ%W!#EJK=UQ=Z!#EJb<fQ<f!#h:&f!#E8'!#DM0[Q=Y!#DMP!#Cd,!#CT[!{'@!#WX%!#dfN=Q!#C~,\!#3[+!#A~Q]!w0-!y+$=>!#cJ/=>!xi3^Q!#AU>_Q!#A4i!#bm-=CO2Q;Z!zW&!#>Z8=C!#_Q+d!u&-1S=`!#A1>{!#A16|O3S=a!#A1;!sE$b!#A1+b!#A15}eQ96Q;0Q;!#`g&;^Q;_O2S=c!uP&:!$'K$S=d!#C>8]O1S=e!$%<,=f!$%<z:5!#IXD;bQ;i!$#cE=g!yd&7xQ:8!#gO%eQ;k!$#<1=hf0!$/:1!%fM096Q=dQ=f!$#>g`Q6HQ;h!#>FCd!#>F2i!#>F-;]Q3oQ!$4&~!$4&5;a!#}G$=j!#}GV=!tu'!$3w&Q;d!#}G?=lQ!$3`0Q!#zn/]!#zn2]!#zn$=m!~~%nfZ!#9\-;]!#9\%o!#9\&mO2S=p!~'&o!#93+;]!#p=+=qQ<GQ=oQ=p!sJ3<HO2S=r!#9W%o!#9WLmQ=r!#9Wb;!uG$!#y'%]!#y'&Q!#x,/=sQ=q!#9WM!yU3!#wAya!#9YT!#up,=t!#UWh:4!sz-u!#vl[nO2S=v!#:H0!%L'+S=wQ1\Q!#vc0R!#U9-!#:Y-f0Q<!+;G+f7!$?O/!#vX<=x!s/$!#:bA;p!{M$!#809o!#:R':o!uK$O1S=y!#:M>p!#:M6~O3S=z!#:M;!sE${!#:M+{!#:M4;0!#:M$3!$m6%1\Q!$W5$!'2U&U!$<y+=|!wQ&!$XH$2S=}!uT88fO1S=~!%]D$4:O3S>0!#:^`!$<UD;<!#s/J!&$B$UO2S>1!$;gT>2Q1WQ!$;\$;?!zV&1!vE/!#;1/>3Q!$;:4=}Q>0!#RBg7Q6HQ>1!#:zC}!#:z1>4!#:z-8fQ3hQ!$Yt~!$Yt0!%[?$n!#bF$>5!#:zV>6p!$9C1;>!$y'$!#:z9>7!$9C:!#o7-3h!#o21_O2S>8!#o,K3hQ1_!%Xl&!sb$9!#o-h!&0,'!xR<>8f!#o-2>:!#=T+8!#P528fQ7^O2S>;!~:$><p!$9D$!#=W+8!#P5%>=!#<u%>;O2S>>!#=W$!s<+!sr%!%^v$O2S>?Q<GQ>=Q>>!sJ4!#<N,_O1S>@O2S>A!#=g$>=!#=gK>;Q>A!#=gb8f!{^$!wq$8fO2Q7^Q>@!#nRQ!x^%>9O<!#>E,>BQ>?!#>E~!#>EW8!#PxT>!%8;'7S>C!~;+!$5B\3qO2S>D!#=T/>D!yR-EQ!$4x6Q!$4aI>!s5%!#PkD!$e$-!#7`,Q1\Q!#:q9;G!#Ps+U!#?U$1S>G!#=G=;1!#=G5;2O3S>H!#=G:!sE%I!#=G'>I!#=G53e!%#E3O4g03<FS>J!s}/!$z2$!t$$O2S>KQ:iQ2EQ>KQ:k!s/'q!s/'v!s/'y!s/'|!s/'~!s/&;2Q2KQ>K!$tz2O3S>LO4S>MeQ>Mg03=US>Np,2fxQ1ig03>gS>OQ2`!s%~!s%~!s%a:SO1S>PO1!s$~!s$hS>QQ2EQ2CQ4:!s/@KQ2C!xq'S>RO3S>!$|$$?Q9MO1Q7mQ9MQ7;O2S>T!s?6BO2S>U!s?6HO2!s<6!%`$&Q2K!sA'!tL%S>V!s,%WQ9OQ:`Q>Lp+03oQ!$}fml!$}f1l!$}f:S>XQ6j!$}g$Q20!'CE%mQ22g03@?S>YQ7:Q25O1S>ZQ2EQ9MQ6p!$/l%E!u_&2=O1S>[!s7&9G!sN,3gO1S>\!s7-hO1S>]!s7-iO1S>^!s7-jO1S>_!s7-nO1S>`!t='9!t5'H!s/3!&Xw&!s4W!%az7!'AC'}!z99!tr,6w!s40x!s4+!tk+6pQ6z!sK0{!s40|!sY,J!s=-~!sK/70!s40!tP072!s403!s404!s405!s406!s407O!y?$!zl$3!s$AS>a!sIEbQ2Eg03ANS>cg03BZS>d!%#j%!&_V%KQ11Q!,@`%>eO1O4S>fQ2EQ>cQ>dQ9HQ:nQ3o!&^=$>g!s@,!%%g,2!#FP%7:Q57!%gk$!sL+9Q:s!sf$:Q1dO1S>h!sE0HQ1V!sf/1K!'Fq$>i!sn;F!%hr$>c!#3S+j!s/'kQ>PQ!%3s$!%5N'!%5='!%5+'!%4s'!%4b'!%4Q':^Q!%4Z12a!z\&9R!vB%l!te%!sJ0!u6&!sB8e!s=83g!s=9h!s=9i!s=9j!s=9n!s=9o!s=84s!s=86q!s=9r!s=9!sk:t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=870!s=9!y>972!s=93!s=94!s=95!s=96!s=97!s=%!%<j2!s$cS>m!t9$hQ7M!s/'N!s/&:p!s/'u!s/'x!s/'{!sJ3;1Q2KQ:h!#5c-S>n!s/'oQ!#F%':hO2S>pQ!%6%$!tH%7NO!#30$pO1O3S>qQ>n!sX&!s%%9MQ1WO2S>rQ3tO2S>sQ9MO2S>tQ4BQ!s4$!s/$rQ3!s8$!sV$!&nl$O4!&;Z%!&mQ'>!uF$!saEkO4!&Bh%HO4S>v!s\Ie!t?+B!x6%!sYEc!sY+;!u~&t!#A7&w!v`$9S>xQ94Q3vQ4?g03CfS>yQ3z!&&|$2S>z!t$$!s9+Q!sU$O4S>{O2Q1HQ>zg03E5S>|Q1iQ>OQ>QQ4:Q>SQ>Wg03F<S>}Q20!#BE%!$bZ$>XO2Q>LO5Q!&+5&8Q>{O3dQ4;g03GNS>~Q16f0O1Q1!+R@$1!%|h$6f2O1f1f0!&?l'4Ff3!+;G$F!/Z+$O3S?!$%^%!sI,!%iv$!s/$0O2!sc&6f3O1!sA$!']@%S?1Q?!s\%6f4O1!t$$!sB&g03Gl!+8x%3f0n20!#Mr&12!s-%0i2U2b!#PG$Ui2V2b!&L^$V!s+$=S?2Q!uM4?!+4/$U!s+$V!s+$=S?3f0Q1<Q21Q1PQ20O1S?4!$FF&0O!'XX&4F!sK%!uO$Q1<Q?4O2O3d!#Za%AS?5f4f3!u&&L!'at,\g03HPS?6!%Ec$40!%Ectm!s6,`!s6+!%EcD?7g03I[S?8Q>xO1S?9!xY%\Q2B!#Sb%!/bB$3JeS?:g03L3Q9Og03MAO2S?;Q?9O2O2Q2NO3S?<Q!&0>&!xp%S?!&0J%4!s5$O!'c$/!v6%NJS?>!#Rh%nQ?7Q>xO4!'e;34!#Ht&n!'e;$!s@&f0!&+E%!u>$OTS??!u>&@O2O1g03P\S?AQ?7!sb$g03QiS?B!sJ&CO3!st$!#Uj$O!'dM'!x$/Q!w{+1!w{un!w{2n!w{JDQ!wn0!w=+!w4+3!w48Q!w/+oQ?D!w/:!,m[%3o!w/:DQ!vz%Q?AQ?D!ss&!vh9!'j^H4!+hG%4!+hG$S?E!'jaY4!+hJ'4!+hJT45!zn%FO!+'dO!y913!y9t40!y91!s6%!#R37?G!y<2H!y<=!u]3!y3/41Q?H!y3/?E!xt5H!xt/H!s\&!xt3!v:04!v:u1!v:21!|MJIQ?9f1!v75!xz+6!xz%J!vC>2Q?I!|P:4!{6&2!{6&K!v]+1!v]'I!v]/!#5v$!v]3!|KJ!+l6%4!+l6$S?L!|K[!+l9'4!+l9T49!vO%M!|KMS?Nf0!y4,6!y4u3!y423!y4JOQ?9f3!y451If!y-&PQ!u`3!y105!uJ&7!uJu4!uJ24!~l=Q!uM2R!~10L!zR+4!zR'R!zR/R!u?%!zR4!v147!v1%S!xw&!'oO$?T!v=>!xa'8!v=u5!v=25!xaJU!~$:8!|k&6!|k&V!vT+5!vT'U!vT/U!sS%!vT0!}~J!+p_%4!+p_$S?W!}~[!+pb'4!+pbT4=!x,%X!}~OYf0!y'3!~m&Z!s|&<!#?t@49!y$&;!y$u8!y$28!|?=[!y'2\!|?0W!xi+!&L>&?\!xi/\!u?%!xi2!u[-:!u[&<!u[u9!u[29!{]J]!{]:<!zJ&:!zJ&^!ur+9!ur']!ur/]!sS%!ur-!{[J!+s-%4!+s-$S?_!{[[!+s1'4!+s1T4A!zl%`!{[Oaf0!xI,<!xI&>!xIu;!xI2;!xIJb!z{0_!x/+!&SD&!u#%?!u#u<!u#2<!u#Jc!yg/c!y'%!yg0!yR3@!yR&>!yR&d!uZ+=Q1P!#qt$?eg03S2S?fQ!s%1!s_%;wg03T:S?gQ3o!$k5,?hO3Q1PQ8tO1S?iQ?g!#h;+iO2S?jO3Q;wQ!s^&dO2S?kO3Q=H!sQ/57O2S?lO3Q=eQ!sy$=~!sY$hQ>eO2S?m!uT+S?n!$-2+!wy%!uE2!wy+@!wyu=!wy2=!wyJoQ>Z!wy+o!vq%>k!wy>!-%2%4!-%2$S?p!uZ+>Q?eQ!wl8?!w/$hO3S?qQ?iQ!wB+!w7'!w#3!vt,!~+%ef0O1Q?n!+Mj%8t!u_$!ti3B!ti&@!sb$!tf+?!tf<@!tf'!%7f&!tgP!+Nu%!wU+!$r`$!xh%!v4BqQ<l!t;OQ?2Q!#]w'6Q?e!#]o&5!#]o26!#]o+e!#]o1r!#=r&J!sP$5Q!0O2%<!sm$dO3Q?eO3S?sQ50Q1=Q?e!sT$!w+3!/0c%4!/0c$S?t!ua+Af0!w-9B!xn,u!upR!w,$>f1Q26f0!v~+!t]-!,$i%4!,$i$S?v!t]+@!vI$!t^7A!xf+!t[R!yJ$!#:uQC!ux$!tE$O<g03U7S?w!+LW]!wJ$!t#,!#yA';sf0!$I$G!$Q2@{Q6KQ!%]]'!$9+@!}<$!z<$<ZQ<ZO!'M/%!%\0$O!'A&0?xOC!vYSD!wv&C!yV,yg03VQS?z!us0O2!vy$X3S?{!vybE!tB&D!tB,|Q!t=%C!#9U-}!~W,1VQ>iQ>i!wFg!'QP$!$Lj'7b!%&Z'!wQJf0!%&3%V!#H}%12CQ!'EV1?~!$OA^!u6@!%,o-7p!$JO$@0!u9&S@1!$O|B!'1RH!sx+!$OfE@2!v:$!&~o&0!&~o&@3Q1\Q!'1j'1ef!$J\%@4O!$O{2@5!%+y-p+04;O!'KV1v!tl$]Q>iQ1KQ4VO1S@6!#Sv$H!sA,!'Ia$3qO2S@7O2S@8Q@8O3eS@9OG!|,SEQ?fQ?|!#4s&g03YHS@:Q?}g03ZnS@;!%Xq$\FS@<Q?}!zi$g03]kS@=Q>iO1S@>O4O2O<Q!#4AcF!#6]+E!#6]2S@?Q@:!|T&D!|T-@@Q!ts$Q@<Q@@!|Y%!ta%S@AQ1d!#5'$!#3AV!t]$@?!#8#&S@BQ?zQ!s{$!uf%!#3-bG!#9H/F!#34'@C!#9K2S@D!tJ$!uw'E!uw/E!uw-E!uw/!#Ei$@F!$wx,Q57Q57!#3lf<nQ6K!%,n+!#84J=>Q=>!#3[:@G!#3[^!~xE<v!$S}C!~xS!uK$!~f%<iQ!'W0+Q!~a7I!~a3=!~a;57Q!~Y357Q!~N%JQ@J!~N$K!~NU!z1$@D!#@3&S@LQ@:Q@F!yY-F!$X+,@=Q57O1S@M!~B%g03_AS@N!{_Sp,2H!tN$H!#A~2G!{\,O!{\5P!tw,Q!{d%!{j,F!{j/R!u7-R!{j6S!sF-S!uW/!uO$S@T!#A:+]!#A:gaQ6KQ!&%y'!|+LvQ=v!#A:+!#Nu'!#A?1@U!$b#I!{n`!$dP,!$\o;!{]4!$S[$!$bX1@VOB!zhLg03`XS@W!yE+@Q!#Gr&g03ahS@XQ@Tg03cGS@YQ1vQ@TO!%56/!zf$dhS@Z!zf\I!#Ii5H!zi,[!#:5+\!#Io:S@]Q@X!zt3G!zt/^!zT-^!#:Y0_!zw&`!sI-`!zw6aQ!uz&a!uz1S@bQ>eQ8f!{4g8nQ6K!&C{+!{4K>DQ>D!#IH?@cOA!#4qL!y&%!wa$@]!#Mn&g03f@S@dQ!ug$!xk&gaS@e!#bXF!-Q?%4!-Q?$S@f!#bXZ!-QB'4!-QBT4!-QBOfHQ@e!uI>!/Qz%4!/Qz$S@g!#R+'IQ!0pP+@h!u]X!/R9'4!/R9'!0pQ:IO5S@iQ1!';B+fIQ!0pC+@j!sA3<O2S@kQ2>O3S@l!sD3@O2S@m!sb&n!vf1Q!vf&!/SBGQ!#T~7I!#EG4o!#9~+p!#U+:S@qQ9!#VQ5K!wK&I!w4&r!wK+HQ26Q@q!#^['!wITJ!sd$!wJ$HO1O<S@s!wM?HO5S@t!vl0H!'@/$@u!vl&v!sD3!wP$w!wP&x!sD3!wP$y!sb&z!wP01IfJf1O2S@{!wY&M!s5%|!w\1S@}O2S@~O2SA0O2SA1O2SA2O2f7Q96Q@sQA2g03h;SA3!v;U@d!#6w5H!#6w,A4!#6T+A4!#6w/A5!#6w$A6!sI-6!#6w4A7!#6w%A7!#6w0!#fS$A8!wi,f0!%sM%57!#5r&C!tr9I!tr/9!tO-9!#@a4A:!sF-:!to6;!to';!to6!tN3!t<-!~;&!t>'SA<!tA&!sH&A<!#DM,f0O1!tb$@!-K&%!sa%!t<2!#cq&Q3v!ur6!wT-!vP&!tJ,=!tJ2=!u]2!tF,H!wM8>!#Gh%CQA8QA>O3e!+@p$!w^$R!+A+%!sC$!|`,3eO?!zD$tQA1g03iOSA?!|k8!~H$f!0{-&!0{{+GQ!0y|$SA@p+04Ff@Q4;O:!s{$vQA!x~%!$<R&K!#5k%=!|R%f0!|h$!#c;$SAAp+04EQ@uf@Q2:Q3v!$B%$Q2:QA@!#5,$SABO6!t&$xQ@~g03jdSACQ1=Q@w!#mJ/K!#mJtH!#mJ1H!#mJHADg03kBSAEQ>b!#3v$AFO2O!$G_$=O1SAGfDQ2<O1SAH!yM$=QAGO2SAI!w{&!uT$AGO3SAJ!vn&AG!vd/2>!vd'!#iq-AGQ2>!#iq&=!#iq1AG!#iq'2>!#iq/Q@kf0O6SAKi2W1!&<<$W!w:$zQ@}Q!w5&y!w5&ADQ!uP&@O2SAL!uP%RfDQ2@O1SAM!uH&1RO2SANO!sm$!y&&RQAAQANQ@m!t?%!%TD$W!#6e$fBf1g03lLf1QA@Q2MQ4;f0O5O2i2X2H!+i[$X!s+$0SAP!$s72i2Y4HDI!#Hk$Yi2Z4HDI!#Bp$Z!s:%!s2;i2[3Hms!s3$!+N#$!uz%[i2\4__rc!s4$\!tH$[i2]4Hin!+fy$]!&5o$n211100001012!s/$0!#u@$Ai2^3Hf!u1%^!sSE_2H!&8=$_!sRC!#Ae%!sL&0!sL-123!sL$212<i2`4Hsok!s4$`i2a3Hfb!s3$ai2b3Hv!s3%bi2c5Hpin!uz%ci2d4Hsc!v[%di2e4Hsc!sy%ei2f2Ez!s2$fi2g2S!#?`$gf0O!+lZ,dO!+lZ&!+|/&!,&Q'!+{=-!s;+1!+ru,!,'2$54O3!+|%+f!sO'!+{~1g!sg7!,'2$!,3^Hn!$I@%l!#uj$!,3^Ym!,3^'k!#GGT0!#GGNO2!,$9-!+pa+!%4P$!+jd&!,-P-!'LS$AQQ!,,^&!,+^4!,/g0!,'q$!,-~1!s;%!'M{0dO2QAQ!,/g1j!sO$!,/g4k!sg1!,+L&!#4Q%!u0'!,/g-m!sI&SAR!u/&!+re9!t5/!0JX$!,'=/!sj%S!,'=3!yN4!,'=$ARO3SAT!,'=0!sj%UQ!,'=5!sA%V!sp0!,'=$AW!uT1!,-X5!%8j$pO2SAXQ58Q!,&n3AY!uj93!,&n-!tQ%Z!um+!s|-[!t~/!s>+Q!,&K-1!um%XO3SA\!th,2!sj+]!um2!,%f&2SA^!sp0!#Cc%!,%{?!,,y35!ss+`!,&A7Aa!v13b!v1B4!sx+cQ5!#9#$!,,944!tz%dQ!,,4'!tW,e!,+O2!sA&3QA`O2SAf!u4,6!s[+gQ!,,/47!s^&SAhQ!,+@38!sC+iQ5!,'d1AiO1SAjQ5h!s>$!+wF~!+wF%!z}-!,0M%AkQA[QA\Q!xo+A^QA!,%F6!wX;AcQ!,&=/AdQAeQAfQ!vK+AhQ5nf1QAiQ!,%;/AjQ!,$d~!,$dT!#<d$!#;'0!,87&QASQATQ!~}+AVQ!~Y3s!vE$!~&:AZ!w/Ft!w/Cv!w/Dx!w/&z!w/2!+~B~!+~B/!yhH}!u_B!+m1Z!+%m-!&O#/!&O3/Al!#}ue!+$F%7O2SAm!#}r&An!%rFB!t$@AmQ46!%wd+SAo!su,M!+n,H7}!%?J$!#8}$pQ!+y#:!~b$<O1f;!+y#+!s+$!+n8B!+wk0!zC86T!zC&!+w@39O1!#3}$qO1SArQ!%x,%uQAq!s>%s!xcU!x<E!w\E!w//Y!w/LApQ!+vR:!v}$@O1f?fGO3SAt!w$O!+v#/AjQArQ!v7~!v7L_!v7P!+u96!u}Q!+tf~!+tf~!sU$!+t6%iO1Q!+t\$ip+03!s:$`!+t\3i!+t\%!+%b&!+$R&kQ:dO3SAuQ!+ot'!+#q+DQ2NQ7EQ!+nt&Av!s@&!+nR%g!+p?%:SO1SAwO4SAx!sb/g03m]SAyQAwQ>hO4SAzQ7XO3SA{O3SA|O3SA}O3SA~!+A`+k!+le/@Q!+fu&!+<z:!&T'$tQ;F!+dp-!+<z8:g!+d\'!w2$!+<u0kQ:d!+dV/AuQ7CQA}!tk0!+dV,jO1!s0,f?!+dV/!sB$!+dV0k!+dV5!+W'&!#K<+!#r[/!+bn+jO!+bn2!s8%!sn'wQ!+^T,l!'Lm$eO!+^TQ!vj/e!vjFB!vjBC!vj0AvQA|!$:p{!'UK$!&3]+!%^pG!'Qs%!+4''!$-IBB!xP$6NQ1]!&2M-!$-@/B1!wN/f7!$-=11]!v\$d!v\$!s1'FO2SB2!v`5Av!v`1xQA{!zL0!,v&,!z0$!s0'f>!zL'`!zL5`!zLD`!zL=`!zL4`!zL4!xLX!%|9=!'VQ-!+h>EB!xJ$!%{u%IO2Q!+gf1B4!uZ/p+03d!|8_g!|8EAw!|8AAx!xV1zQ7X!#QA$!y7%Aw!yB+>hO!y?7z!#4e0!+di0k!+di;;!&eT280Q82Q!+cQ9Q8UQ!+TSPOp+0!'$4$cp+03b!+TSR!w-/!+TS?;W!#48?I!v=1!+TK0k!+TK/<Q!+OeB!tc/i!#5}E!+OeA!tp%J!tp1!+Oe6!+Nq'8pQ!+F6><!w1%5!}r0!&L&&!+Em-:d!'FT$B5!+Em-:d!'=J$B6!+Em0B6!#dj%tQB5!+Em6!u?%O!u?1QQ7TQ!+Eb-:d!v0,SB7QB7!+Eb/!sk%QO4eSB8!sn-RQ7SQ!+CZ-B7QB2!+CZ1!sc%R!tP3!+CZ&B8Q!+CU$Au!+CU6O6O6!+AO+!sr$!+B2'A~O3O4SB9eQB9Q!+CO1lQ:gO!+CO`Az!s/'!#Ax&AvQ!+CC$SB:!#s-0SB;!+CJ0lQ:gQB;O4SB<eQB<Q!+CE1o!+CE$B=!+CE=o!+CE$B>!+CE$B?!sG6^O2SB@!$$d$BA!sG6`O2SBB!+CE2BC!sQ52:O2SBD!sr&E!sG6!zA$FQ!+CE+BG!'Tp$B!s@$IO2SBJO2SBKO2fMQ96QB?QBK!+CP$BAQBJ!+CP$BCQBIfD!s1$EQBHp+03i!s4$GQ!+CE$h!+CE;B!$g7/3o!#xk%>X!#wQ0BL!+B'5B>!sb&BLQ!+A{4B@!sD-!+As$BM!sG0B!sG-!+Ak3BDQ!sU2F!sU,!+Ak?BNeQBNeQ9LQB!%`f%9OO3SBOeQBOQ96Q!+<[$!+<:$!+;w$!+;[$!+;?7m!}}%P!#]e+m!+:Z&BQO2SBR!s[1`!s[-S!#jg0!s[%TO2SBU!xX&VO2SBWO2SBXO2SBYO2SBZ!+;73!'Qq+!'Wk'!+0e7Q9tQ!+5L1!+,O8XQBZQ!+5L0Q9zQ!+1r2j!t39}Q9~f0Q!+-],j!t48ZQBYQ!+-]GL!t78:1Q!+'S5L!t:8\QBXQ!+'SH!+#E7Q:7Q!+$[6R!t<8^QBWQ!+$[HV!t<9?Q!'{-SR!su$!xC$p+03e!'{-6BRQBV!s/$PQBQ!th21!#N&&oO!'{-/o!#DR$h!tx9DQ!'xJ3!0-S%!sc>!t\&U!tM$6QBSQBT!t\6`!t\+!'xJ+!sw&g!t\9HQ!'un3!t\&!sc>O!'un@Q:KQ?7!'t1$B!,<g%B[!'r=9?7!'t1$B\!sO&\!sO>>O2SB]!sO&]!'t19?7!'t1$B^!sO&^!sx>@O2SB_!sO&_!sO>AO2SB`!sO&`!'t19?7Q:SO2SBa!sO&a!'t%;BbeQBbeQ:V!s\$`O2SBceQBcQ:bQ:cQ?D!'ob$BdeQBdQ96!'i9'40!$3A%2!%K{to!$3A0!s6%!$3ADBeQ:iO4SBfQ!'k2,40QBeQ:kO4SBg!s?6qO4SBh!s?6vO4SBi!s?6yO4SBj!s?6|O4SBk!s?6~O4SBl!s?5;2O4SBm!#9,%nO2SBoO2SBpO2SBqO2SBrO2SBs!#92$;:Q!'l;&Q;=Q!'iw1hO3SB!#a}-KSBu!sT'CQ!'gd1!sT$v!|]3!y['!#Gx$Be!#H6%w!$gz$BxO2SBy!#G~&w!'gd/Q;I!sW$!'g_,;J!&$g'!ue&!'g>%!s1%!&$Y3BfeQ96QBgQBs!#Jc2!'fwKXO3SBz!u}1{!u}'SQ!'a|ST!s{$!vQ$!#42$;SB|!vV2!'a|9Be!#KX%}!'a|$B~O2SC0!v^'}!$20%PO2SC1!va-!'a|,!'an,!va&\!va,!'a`5Bg!va%hQBr!yI$^Q!'a'&Q;cQ!'^N6T!#6T0SC!&B8&;jQ!'[w6TO3SC3!yPD9HO2SC4!&H0$C5!#NM'C4!'[w/C6!um'!'[w-!'[i,!um&r!um,!'[[5Bh!um%iQBq!um$tQ!'>S640Q!'Zk/C7O!uc+~Q!'V[-hO2SC8!#:I/!'V[$C7Q<5!&@{'40!'U2-Q<7Q<8Q!};1!sA':Q<;Q!}$1!&Rm%<!/'<&Q!'H^942!#r{%C9O1SC:!w1'uQC9!s>%;Q!'B=&!s+$!'B6GBw!'B6$C<!#S1+w!'B6C40Q1PQC<O1Q!'Ay9!#5I%!'Ay,!'Ak,!sC%!'A]&!s1%!x<5i!x<%jQBp!'A]8!'A1$!&zE341!'@y'!'@d8!'@Y940Q!'@K4C=!y3+<qQ!';3P!#3;3:SC>!yd3<iQC=Q!'9d,4!%1e,!%81&!#4j'<yQ<zQ!#4%0!&l#%!'29$:f1Q!'-0$C:QC;!#ulA==Q!'#hBoO5SC?!t>-!'#hj!#5Y/!$R4'C@!'#h>!z6%B~!'#h<!z6&!'#h,!'#Z,!sC%!'#L&!s1%!z65!'z6$BkQBoQ96Q!'#9$!&gM340Q!&~y4CA!yD+=LQ=MQ!x^5=GQCAQ!&x],40!&x]3Q=OQ=PQ!#:_0!sA'SQ=T!xp:V!xp+[Q=Y!xpI]Q=_Q!xOj!#3b-C@O2QC1O2!v\;1PQC@O1Q!&jn9!x7&!&jn,!&j`,!x7&b!x7,!&jR5Bk!x7%lQBn!w@$cQ!&Y2640Q!&j4/CB!x2,gQ!&g|3TO!&g|6CBQ!&fX,40!&fX%!#<4'=kQ=lQ!#;w0!#8G%=nf^f1Q!&`u$!wy%!&[RHC6!uF;1PQC5O1Q!&[B9!vy&!&[B,!&[4,!vy&{!vy,!&Z~5B!'z%$BmQ!#Oj$!&Zb$!&Fd340Q!&ZO/CC!vy+>2Q>3Q!#<K4=}QCCQ!&VH,40!&VH%!#FE'>6Q>7!#<32!&QL$!&P~$>f1Q!&ME$!vm%!&I8K!#FT-!&I8B!#49%xO1Q!&I$9!#@B%!&I$,!&Hr,!sC%!&Hd&!s1%!w,5m!&Hd6Q!&H_&!sj&LO4SCDeQCDQ!&GG+!%}G%!&B?$2N!s/,>RO3SCEO3SCFQ2!&AO+!&B40!&B%6AwO2Q!&AU$O3SCG!&AW-43Q?G!&@:441Q22Q>YQ>ZQ>bQ!&7$$>mQ>oQ!&'7'>tQ!&&<'!&%gJg!&%4&AwO4Q!&%$%3SCHO9SCIQB;Q3vQ!&$p3!s@$O4SCJO!&$p%Q!&$k1CFQCGQ!&$f4?G!&$f4CJ!&$f$Q!%||<Q?6Q?IQ?8QCIO1SCK!%{:7Q?:Q?;QCK!z&$2NO3SCL!#dH%?=Q!%m4DCI!%T0+!%lr+!%pQ'IQ??!tO&MO!%lz2B!s@&NO!%zAN5!$a_t2!$a_12!#UDHCOQ!vu0!vX/!$Uq$7!%aKA3QCO!va/!$q[,5!{+&3!%Nk0!vx'COQ!vp,CO!ss&!vh9Q?Nf!%wm,?R!u,=!%lbA?R!x_0L!x_5R!te-!%k#&!te4!tW'UQCK!%tR,!tW+2PQ!%j|A?U!tW0!%i&+!%t+'U!tW/!%i&%!tW2Q?Y!%qU-:!you7!yo27!yoJPQCK!%qU,!wh,PQ!%i-2!v709Q?\!v70!%fP+!%oi'\!v7/!%fP%!v73!tE3!%o`&>f1O2SCQ!tQ>:Q?]!tQ0!%e/+!%mf']!tQ/!%e/%!tQ0Q?a!%k7$!tQ,!%k-&@!|aB=Q?c!tN0!%aN+!%iK'c!tN/!%_n%!tN1!sx/>Q?o!sx0!%]M+!%gQ'o!sx/!%[m%!sx-!$cS>?v!%']Z!/V-'4!/V-T4E!x9%RO!$c?KSCS!%g7-@!|E&B!|Eu?!|E2?!|EJT!wm0!%X8+!%g70C!u#u@!u#2@!u#J!#4S-CUp+04A!yM1!u@%!%\1+=!%^l6u!%ajQSCV!%e`2!t0/!vJ/D!vJuA!vJ2A!vJJW!%e`,CW!z8%!%e`?!0e2%4!0e2$SCX!uZ+!%bR7y!%eP]CV!%eP@F!tY&D!#=c0!%eP7|!%eCr!uoE!%eCRrQ!%d3B!1hD%4!1hD$SCY!tQ+!%d3+@L!%cZZG!t+&E!t+&Z!t++!%cZ0@B!%c7ED!%K,S!uO$!tN$!%UofH!sz,!%+n'!%U,[HQ@OQ@R!%TofIQ@[Q@!#_y+Q!%`U,!%^_'@2Q!%[B4?!#WM1!%ZZVIQ@\Q@_!w#gJQ@oQA5!%X}_JQ@pQA6!vvgK!z^+!t#%!%HF&C[!%P13C\QA:!%X/6!%VJ'@HQ!%T#4A!wF3!%SRU!tt$C\!|N+A;O<Q!%Rz]L!#3z-!t/%!uo+]!uo5^!%Rz'C_!%9?2J!#f1-!%Ja,C`O!%9?3Ca!sF-!'-Y-!%9?%Cb!}&,]f0Q@UQ!%O6O!%I,%!uT$C_!#3l'@XQCb!%:A%CbO!%O#1Q!%Nz]M!#7b0!vi$L!vi,c!%Ch'Cd!%Nz;Ce!%=55K!vt/f!vT-f!vt/SCg!vw&h!sI-h!vw6i!uu'i!uu1SCj!%Nz'!%M8V!uw$Ce!#7o'@dQ!sx$!vw%!%M-G!0te%4!0te_4!0te'4!0teT4S!%M'n!1qP%4!1qP$SCkQ!%LoY!1qS'4!1qS'!%LS$!%L>$!%K~$!%Kf:R!%Kf\M!%Kf3Cl!~j,m!%Kf;CnQ!%Kf6O!v-&M!v-&o!#>]'HQ26QCn!#Da'!v@TN!sd$!vA$LO1O<SCp!v2$t!s+$v!s+$x!s+$!%JZ0!%JQ'Q!vD5SCqO2SCrO2SCsO2SCtO2SCu!%JN&CpQCuQ!%JIQ!tv$!%HU7L!~F/v!}{-v!~F1!,oq$SCx!sI-x!~F6y!~F'yO!%Ez5Cz!vL,!%JILM!tr/{!tO-{!#805|!sF-|O1SC}!tr4~!tr'~O!%JLD!t?-!{p&!tA'SD0O!%I$/D!'|J'!%JL7MO!%JLR!wW-!vS&!tJ,1!tJ2!wQ3!tF,L!wP7D2O!%JL&CzQD2!%JL+L!%JL/!wx/!%JL-CtQ!%JG=OfHQ!%J-$J!%J-0Cs!%J-/O!%J-$!%Ip$IQ@uQ!%IV,CrQ!%IQ7O!#Q;tL!#Q;1L!#Q;HD3Q!%IA%AGQAHQAIO6QAJQAKpB!%G[,Cq!%G[2D3Q!%GP'QAMQ!%G>&!%G$'!%FN4!s?$!%F2;!s24!%F7/!s+$!%F/%!s+$]!%D~G^!sLH!%Eri!s+$!$2R$a!s+$!%Eb$!%H;$d!s+$e!s+$fi2h2L!#97$hf0O!/8S0hO!%>//!/Fv'!/Eh2!%;=2!/Eh&?!%E=-j!sO'2!/Eb4!sg4!,@F%!&I;G2!#:1%0!#?Y_1!%E='o!#?YT4!%E=\l!uu'!%E==!$VY$D4Q!%C4;1!&0P+58!#5^'!%EP-!%B_$!%Dg1!s;%!$X4/1dO2QD4!%EP1nO!%EP8o!sg1!%C:&!t[%Q!%EP541!sI&SD5!uB%!%7`48!%EP2!%;{$!%Ba0!sj%6!%Ba31!%EP1!%Ba%D5O3SD7!%Ba0!sj%8Q!%Ba5!sA%9!sp0!#;{$D:!uT1!%EP6!%@}'D;Q58Q!%BE3D<!uj9!%BE/!tQ%=!um,!s|,>!t~05!|P645!um%;O3SD?!th,!%B2'D@!um37!sA+A!sp07!um%B!um1!%EPA9!ss+C!%EP7DD!v13E!v1B8!sx+F!%1PZ!/$QEI!%1PB!/$s,!%:L@LQ6KQ6J!%9J&DG!%1}DSD!$mf$}QAp!w4&57!v#$SDI!#3c'!#3i&CSDJ!$}+&!%5J%KO!$3P-!$7WASDK!t3'W!t3$!%9W-!xo/8!xo%L!%IE+!xL,M!%He2!sA&3QDCO2SDN!y%,:!s[+OQ!%IE4;!s^&SD!/?^&5a!~i+!sN-<!sN+Q!$G25=!$G2%DRO1SDS!$FN&uQDR!s>%T!yLBDHQ!vt-DO1fCfO!vtQU!u6'd!vt-!%KD'DQO1SDVQ!sM,g!sM-!%KS~!%KS5!%Ng$DWQD>QD?Q!~r+DAQ!~N3jQ57Q!}[;DFQ!yc,k!yc4DLQDMQDNQ!xh+!xS,m!sj+Q!v2-o!vY4!vQ0q!vQ~!vQ5!%L3Z!%V>'QD6QD7Q!#9`'D9Q!#9<2s!v}$!#8e9D=!wgFt!wgB!%@\|o!%@\C!%@~+!#5]HXQ1!/7$&!#5O8Yf!%Cs-;fG!}YO!y\'u!zgPw!zg/SQ!#3PDXQ!tu-D!#7FV!$~T&5y!{u8!sE+{!#3H~!#3H4!#36G}!zMB!%pX$58!#D['6Q!wUO6S!wUR!{AX!&:K@5Q6HQ!%Q;+D[!%Q;e!,{9'SD\!#?OIX!#?O/!%JKH1]Q3pf0O2SD]Q:!wI'5;!vs$!}#5!{,0!||$SD^!{0M!wz'\!{,8!x'{!wVE!w%L^!w%V!vw0<!vw:Q!veWa!#;D~!#;Db!%NdNm!%Nd'mp+03gp!,ro$!%Nd1mO!#3>$!%Nd2oQ?DO3SD_!%Nd5!%NS'!%N:-4:Q!%N5,D`Q!%NT0nOSDaQAwQ7:Q3pO1SDbO4SDc!%N\$DdO3SDeO3SDfO3SDgO3SDh!%;v+o!%Na/D!%NaB!$P5$!$Pa$!%NaCBe!%Na>oQ?D!%Na/D_Q7CQDg!tk0!%Na,nO1!s0,fC!%Na/!sB$!%Na0o!%NaB40!%Na<n!%Na3n!%Na;40!$}`$iO!%EOP!vj0e!vjFB!vjBC!vj0AvQD!+Cc&B0Q!%L9+40O1f!&_32!%L9$?D!%L9'?D!%L9$Di!t85!%L9-D_QAxQDe!w|0!%L9,!w`$!s0'fB!%L9/!w|1`!w|D`!w|=`!w|4`!w|4B3Q!%JM+!w|'h!w|_g!w|E!%JM=!vj%x!vj0D`QDdf5!wV,>h!wV+AwO2SDj!sj5D`!sj1c!%K9'Dj!sb&DbO2!s_6c!}51!%K10o!%K1;?!%K1~!%K+&Wp+01gp+03f!%K1Q!wj0!%K1?B}!|`@I!v=1!%K10o!%K1/@!%K1B!tc0i!~MF!%K1A!tp%J!tp1!%K1^@!w1%!%K1D?D!%%y$Dk!%K1-?D!$~W$Dl!%K10Dl!#P[$2tQDk!%K16!u?%O!u?1!%K13?D!%K1,DmQDm!%K1/!sk%QO4eSDn!sn-!%K13DmQDi!%K11!sc%R!tP3!%K1&Dn!%K1%D_!%K1:!%K3-!st$!%K3'DhO3O4SDoeQDo!%K3140QBeO!%K3`Dc!s/'`QB:O3SDp!#t]0SDq!%K$/!$e=$DqO4SDreQDrQ!%K$043!%K$$Ds!%K$<43!%K$$Dt!%K$$Du!sG6^O2SDv!%J4$Dw!sG6`O2SDx!%K$2Dy!sQ52:O2SDz!sr&{!sG6!z8$|Q!%K$+D}!%3G$D~O2SE0O2SE1O2SE2O2fQQ96QDuQE!%K3%DwQE1!%K3$DyQE0fH!s1${QD~p+03m!s4$}!%K$%l!%K$;!vP$!zj$H!%Jb5Dt!sD,!%Jb4Dv!sD-!%Jb$E3!sG0x!sG-!%Jb3DzQ!sU2|!tZ-!%Jb>E4eQE4eQ9L!'VO%3!%Jb$E5eQE5Q!%JbQ!#nu$SE6!#\<+1!%J,&E7O2SE8!s[1`!s[-9!#oy0!s[%:O2SE;!x:%E<O2SE=O2SE>O2SE?O2SE@!%JbF!%IU9!%Jb3!%IT8XQE!-mI$!%Jb@n!t39!%Jb4n!t48ZQE?Q!%JbGP!t78!%Jb8P!t:8\QE>Q!%JbH!%IL9!%Jb8V!t<8^QE=Q!%JbHZ!t<9!%JbUV!su$!xC$p+03i!%Jb6E8QE<!s/$6QE7!th21!#J'%!#vW$!%Jb'43!#Dg$l!tx9!%Jb4!#w#$!sc@!t\&;!tM$6QE9QE:!t\6`!t\+!%Jb'!sw'k!t\9!%Jb4!t\'!sc>O!%JbEI!%Jb$E!0-=%EA!%Hn:I!%Jb$EB!sO&B!sO>!~3$C!sO&CQ!%Jb9I!%Jb$ED!sO&D!sx>@O2SEE!sO&E!sO>AO2SEF!sO&F!%Jb:I!%Jb$E!+OK%EG!%Jb;EHeQEH!%Jb$I!%Jb$EIeQEI!%Jb%CO!%Jb$EJeQEJQ!%Jb-4Q?O!%I&$EKQ!%GD-!s?%kO4SEL!s?6qO4SEM!s?6vO4SEN!s?6yO4SEO!s?6|O4SEP!s?6~O4SEQ!s?5;2O4SER!#7M%!vB$TO2SEUO2SEVO2SEWO2SEX!%I&FlO3SEY!zO/SEZ!sT'!%I&3!sT$[!z}3!%BX0?O!#F/$E\!%I&$E]O2SE!,#5&E\!%I&3?O!%I&;!ue%!%I&%!s1%!%$w3EKe!}}$LQEX!%I&[\O3SE_!u}1`!u}'!%I&UX!s{$!vQ$!~R%;SEa!vV2!%I&9?O!#IQ$Eb!%I&$EcO2SEd!v^'b!#IW$4PO2SEe!va-!%I&9!va%\!va,!%I&5EL!va%MQEWQ!%I&HX!#4t0SE!#XL&!%I&9XO3SEg!yPD9!up$h!%I&$Ei!#LF'Eh!%I&/Ej!um'!%I&:!um%r!um,!%I&5EM!um%NQEVQ!%I&=4!%I&0EkO!%I&9lO2SEl!#8i/!%I&$Ek!%I&/4!%I&5!};1!sA':Q<;Q!}$1!%I&/B!%I&=!0`|$2SEmO1SE!,6-'uQE!$8:$Eo!%I&UE\!%I&$Ep!wb,\!%I&D4Q1PQEp!%I&=!#5I$!%I&9!sC$!%I&&!s1%!x<5N!x<%OQEU!%I&P5!%I&Y4!%I&5EqO!%I&[!#3;3:SEr!yd3<iQEq!%I&/4!#[z,!%CP%!#4j'!%I&$!#4%0!%I&/>!%I&'EnQEo!%I&c43O5SEs!t>-!%I&j!#5Y/!$Pm'Et!%I&?!z6%c!%I&=!z6%!%I&9!sC$!%I&&!s1%!z65O!z6%PQETQ!%I&=4!%I&5EuO!%I&0!x^5=GQEu!%I&/4!%I&:!#:_0!sA'SQ=T!xp:V!xp+[Q=Y!xpI]Q=_Q!xOj!#3b-EtO2QEeO!%I&9!x7%t!%I&=!x7%!%I&9!x7%b!x7,!%I&5EP!x7%QQESQ!%I&=4!%I&0EvO!%I&>XO!%I&6Ev!%I&/4!%I&%!#<4'!%I&$!#;w0!%I&+b!%I&'!wy%!%I&HEj!uF;1PQEi!%I&=!vy%!%I&9!vy%{!vy,!%I&5EQ!vy%RQ!%I&@4!%I&0EwO!%I&0!#<K4=}QEw!%I&/4!%I&%!#FE'!%I&$!#<31!%I&-B!%I&'!vm%!%I&K!#FT-!%I&C!w,%]!%I&=!#@B$!%I&9!sC$!%I&&!s1%!w,5R!%I&@!sj%LO4SExeQEx!%I&C4:QCEO3SEyO3SEzQ!%HG17Q?Q!%HG55!%HG+!+\-'!+aN,!+aF4!+a>'!+a6'!+a-'!+`~'!+`v~!+`v8!0}4023O1O1SE{O1SE|O!+a%4!+^3EE}Q!+[}%!+]^'!+]MD8O1O4Q!+\8'E~!%L62CHO9SF0QDq!%K@7!s@$O4SF1O!%K@9!xG%!%K@5Q!%K@4F1!%K@HUQ?8QF0O1SF2!%K@>F2!|@$2NO3SF!#qQ$!%E_$!%D-CF0!%D-6!%E_'UQ??!tO&4O!%D61?B!s@&5!%GV7O!%K@99!$cNt6O!$cN0!s6$!$cNDF6Q!vu0!vX/!#kl$;!%A]A7QF6!va/!$^&,!2|@%47!%4[0!vx'F6Q!vp,F6!ss&!vh9!%H0$!y+,\!u,=!%FVD!x_/W!x_5\!te-!%FV&!te4!tW']QF2!%K@,!tW+2PQ!%F\D!tW/!%F\+!%K@']!tW/!%F\%!tW2!%F^$?6Q?bQF2!%I`,!v0,PQ!+'32Q!%Fe3!tW/!%Fe+!%I`'c!tW/!%Fe%!tW3!tE3!%I`&Bf1O2SF7!tQ>>Q?o!tQ0!%G>+!%I`'o!tQ/!%G>%!tQ0QCS!%I`$!tQ,!%I`&D!{%BAQC!~d1!%Cw+!%I`&CU!tN-!%B?&!tN1!sx/BQCW!sx0!%AM+!%I`&CW!sx/!%?m%!sx-!$gv>CZ!$g_ZF!$}o'D!$g_TI!$g_PSF8!%I]-D!#5S%F!#5StC!#5S1C!#5SG!wg/!%>8,!%IZ0G!t|uD!t|2D!#7QI9!#6,-9p+04E!yG1!u@%!%AX+!%IZ6@C!%Et7!+0W,8O2SF:!%@x;SF;!%Ij1!t@0!vZ/H!vZuE!vZ2E!vZJ<!%Ij,F<!zE%E~O!%Ij<!3,<%4!3,<$SF=!uZ+!%Fy6@O!vt7!vd>!|R%!%Ij$F;!%Ij@J!tY&H!#<50!%Ij6@[!%Ij:!tZ@!%Ij=!uo<!'hD$!s}>!%IT;!'Yb,!+-G/!%>c$!twC!%IE3!'V4,!%I'1p!svC!'RO$!%@^Q!wY$!y9$!%E&fL!sz,!#I''!%E3[LQC]QC`!%E3fMQCcQCf!#d$,!%I'JCO!%I'dMQCdQCg!w#gNQClQCw!%I'_NQCmQCx!vvgO!z^+!t#%;!+568SF>QC|!%I$/8Q58!%I$CEO!'v%:8!'v%48!'v%$F?QF?O3e!wmU!uC$F>!|u+@:Q!%6D'!%6<-=Q58O1SF@O!+%:$!%Iu]P!#5F-!tR%!%F2&FA!%V~6F:O3SFB!%8h2N!#fy,FC!%8H+FCO!%8h3FD!sF-DO!%6-+!uG%SF!+#O'!%Ir_!uQ$FB!%Ir-FE!%9g%FEO!%IrmQQ!#9-0!tL%!vf+F!%At'FG!#9::SFH!%<^5O!vt/I!vT-!'^i,O2SFJ!vw&K!sI-K!vw6L!uu'!%:$1SFM!%Ir_!uw$FH!%Ir-!sx$!%IrM!3<w%4!3<w_4!3<w'4!3<wT4W!%Irn!466%4!466%!%IoY!466'4Q!%IoTV!%Io\Q!%Io3FN!#6J+O!#>G:SF!/}C$!v'3S!v'&Q!#BQ0HQ26QFP!#Dc'!v=TR!sd$!v>$PO1O<SFQQ!%IlOU!%Il5FRO2SFSO2SFTO2SFUO2SFV!%Il&FQQFV!%IlR!tv$!%Gx7P!~@/W!}u-W!~@1X!~@&Y!sI-Y!~@6Z!~@'ZO!%EB5F[!vL,!%Il+8Q1!%Il?Q!tr/\!tO-\!#8&5]!sF-]O1SF^!tr4_!tr'_O!%IlD!t?-!{m&!tA'SF`O!%HH/F`!#;i,f!%Il3QO!%IlR!wW-!vS&!tJ,a!tJ2a!u]2!tF,P!wP8b!#>y%CQF[QFb!%Il+P!%Il/!wx/!%Il-FU!%Il>S!%Il'N!%Il0FT!%Il/S!%Il-M!%Il1FS!%Il8S!#Q=tP!#Q=1P!#Q=IcQAEQE}Q2<O2O2!%ItBFR!%It2!sg,!'o<$!%I|~!%I|~!%I|~!%I|Ei2L6!s|$if0O!%8M/!'a,&!%8J%3!1e+'!%7g0!s>'3Q5IO2!1g#+!1e/&Q!%8A33!1e/%!+ksJ6!#9x%4!#?E_5!#<}'3!#?ET8!%I^S!uf-!1eu&3SFd!%Id=!$U[%FeQ!%GH:SFfQ1!%Ig,;O!%Ig5!sm'g!%I%1!%G6%!$W</1dO2QFeO3SFh!tY02!sj%iQ!%Ip3!%G3%Fj!sp,!%G]'Fk!um&!%Iv65!sL+l!uT%!%5K2SFm!uI$!%Iy1!%:I$Fn!%G50!sp%o!%G531!%I|2!%G5$FlO3SFp!%G50!sj%qQ!%G55!sA%r!sp0!%G5$Fs!uZ1!%I|6!%A\'FtQ58Q!%Fq3Fu!s73v!up'!%Ft/!tT%w!up,!t#,x!u%0!s>'!}u/49!up%tO3SFy!tk,!%Bl'Fz!up3;!sA+{!sp0;!up%|!up1!%J#A=!ss+}!1r_EF~!s72G0!v14!%D0%2SG1!%,SZ!%J#~!%J#9X!%26&G2!%;HEG!'HX$!%J#1;O3SG4!%,\4SG5f!%F1-?!%F1QG!%'7&5W!t3$!%J#:<!xo$G7!%J#+!xL+G8!%IG2!sA&3QF}O2SG9!y%,>!s[+:!#8d44?!#5|&G;!td'a!~o+!sN-@!sN+<!$H/5A!$H/%G=O1SG>!$H/+G=!s>%?!yLBG3Q!vt-HO1fCfS!vtQ@!u6'd!vt-!%J#'G<O1SGAQ!sM,g!sM-!%J#~!%J#5!%OI$GBQFxQFyQ!~r+F{Q!~N3jQ57Q!}^5C!wj'G1Q!yf,k!yf4G7QG8QG9Q!xk+!xV,!#8G'G<!v5-o!v\4!vT0q!vT~!vT5!%J&[!%Zp'GDQFoQFpQ!#9i'FrQ!#9E2s!w'$!#8n2GE!v?'Fw!wpFt!wp9F!wp-!%<k{!%J3O!#5iHGQ!%J3'!#5[8Hf!%@50!%H<O!ye'u!zpPw!zp/>Q!#3\DGQ!tu-H!#7RV!tx+y!{~8!sE+{!#3T~!#3T4!#3BG}!zP9J!zP~!zP+!%Cs,!%D_D!#=h@J!#=h/!%D=H3If0!#;<%K!#<C$f1!#n9'58!ux$!{;5!{807!%REW6Q!{8O6S!{8-!%Nb%;!tv+6\!z28!{_F!wyX!0pIVAmQ6K!%M],GLO6SG!-ueCGL!y4l^!y44!%NPGH!#O4$!#@a$NQ!0qw&!s?&!#@z&!299%f2O2SG!%WB'<!yU7!y[5H!y[%fKO4SGQ!y`Ua!#<Y~!#<Yb!%K?M!xU%d!s0$p+0!'RO%O3SGR!%KB0!sO$5;!%KB343QCOO3SGS!%KBG!%K1-4:Q!%K+$DbO4SGT!s@07P!s@,U!%K>$GVO3SGWO3SG!s5$YO3SGZO3SG[!%<0'43!%KC/H!%KCC4Q!%<0$E\!%KCD?O!%KC=!&jD$7<O4eSG\!vD&GSQ7CQGZ!tn0!%KF+!%vy$!s0'fG!%KF-!sB%!%KF/43!%KFC4!%KF;!sv$!%KF/!s8&!sn'!%KF/4!$~D$mO!%FHQ!vm/e!vmFB!vmBC!vm$]!vm,AvQG!%/0&!%KI04O1f!&O:2!%Fq$CO!%KI'CO!%KI$G^!t;5Av!t;$_!t;-xQGX!x&0!%KL+!wf%!s0'fF!%KL-!x&2`!x&D`!x&=`!x&4`!x&4!%KL0!x&&l!x&_g!x&E!%KL<!vm&x!vm$`!vm,D`QGWf9!w\,!%KO&C!st%SGa!sm5D`!sm$b!sm,GTQGV!%L>'COQDbO2SGcQ!se7GT!se$d!se-U!%L9$!uI%GaQGcO3SGe!s`4U!%CC+GS!%L7143!%L7;C!%L7~!%L2&[p+01kp+03j!%L7R!xU/!%L7?Eb!xM/SGf!}T4IO4SGg!vC/!%L=/43!%L=/D!%L=C!ti/i!#3DE!%L=@!ts&J!xo$h!ts-!%L@^D!w:%!%L@DC!%,7%Gi!%L@-C!%%m%Gj!%L@0Gj!#f#$2tQGi!-j5+Gk!uE4OO4SGl!w:/!%LF3C!v9-SGmQG!%LF/!sn&Q!v5$n!sn-!%LF3GmQG^!%LF0!sc&R!|%1!%LF+G!%LF&GS!%LF&SGo!%LK?!sy%!%LK'G[O3O4SGpeQGp!%LK24Q?OO3SGqQ!%LN^GU!s/'TQDpO3SGr!#w?0SGs!%LN04Q?OQGsO4SGteQGtQ!%LN17!%LN$Gu!%LN=7!%LN$Gv!%LN$Gw!sG6^O2SGx!%KZ$Gy!sG6`O2SGz!%LN2G!%L,37!%LN$G|!sr&}!sG6!zF$~Q!%LN+H0!%6k$H1O2SH2O2SH3O2SH4O2fUQ96QGwQH4!%LY$GyQH3!%LY$G{QH2fL!s1$}QH1p+041Q96Q!sv$p!%WM$!%LN9!vP$!~,$R!%LN5G!%L0'R!%LN5Gx!sD-!%LN$H5!sG0z!sG-!%LN3G|Q!sU2~!tZ-!%LN>H6eQH6!%LN$R!vk%9OO3SH7eSH8QH7Q!%LQR5!}a$H9!#^c+5!%Kt&H:O2SH;!s[1`!s[-<!#rN0!s[%=O2SH>!x=&?O2SH@O2SHAO2SHBO2SHCO2SHDQ!%LTC!%KG9!%LT3!%KF3SH!1;/$XQHCQ!%LWC22!t69!%LW3!sO3O4SHF!t-$ZQHBQ!%LZGT!t:8!%LZ8T!t=5G!t=$\QHAQ!%L]H!%KG9!%L]8Z!t?5H!t?$^QH@Q!%L`H^!sj1SH!/H$&!%LcVZ!sx$!xR$!#J1$!%Lc5H;QH?!s/$9QH!%K,6!{:$7O!%Lc/7!$Jt$0!v<9!%Lc5!7'B%!sc>!t\&>!tM$6QH<QH=!t\6`!t\+!%Lc+!sw%3o!t\9!%Lc5!t\&!sc>O!%Lc&SHJ!#5S1!%Ix-U!%Lf$HK!$#s$HK!%Jr:U!%Lf$HL!sO&L!sO>>O2SH!0fO%HMQ!%Lf9U!%Lf$H!0fO%HN!sx>@O2SH!0fO%HO!sO>AO2SH!0fO%HP!%Lf:U!%Lf$H!0fO%HQ!%Lf;HReQHR!%Lf$U!%Lf$HSeQHS!%Lf%F6!%Lf$HTeSHUQHTQ!%Li-8QCP!%Li$HVQ!%K'-!s?%kO4SHW!s?6qO4SHX!s?6vO4SHY!s?6yO4SHZ!s?6|O4SH[!s?6~O4SH\!s?5;2O4SH]!#7e%^O2SH!uW$!uq$aO2SHbO2SHcO2SHdQ!%LlB20O3SHe!~p1!%FG'!%Ll2!sT%!%FBACP!#F[$Hh!%Ll$HiO2SHj!#FK%Hh!%Ll3CP!%Ll;!uh%!%Ll%!s1%!%+a3HVeSH!~1%WQHc!%Lo[`O3SH!%0l/SH!/u^&!%LoV\!s{$!vT$!~^%;SHn!vY2!%Lo9CP!#J$$Ho!%Lo$HpO2SHq!va'!,t;$!%Lo$HrO2SHs!vg+NO2SHt!%Lu6!vj%\!vj,!%Lu3SHueQHWe!vj$XQHbQ!%LxH\!#9I2v!sV'!%Lx8\O3SHw!y\D9!uy$x!%Lx$Hy!#L~'Hx!%Lx/Hz!us'!%Lx:!up%r!up,!%Lx5HXeSH{!up$YQHaQ!%L{=8!%L{0H|O2SH}!ui'!%L~/20O2SH~!v<0I0!t'$uQH|!%M%/8!%M%5!}P2I!%@|&!%M+$!}@1SI2!%M//F!%M/=!3,\$2SI3O1SI4!w@'uQI!$9g$I5!%M/UHh!%M/$I6!wq,h!%M/D8Q1PQI6!%M/2SI7e!x12:uO4SI8!%M56!sF$!%M5&!s1%!{C3I9eQHY!{C%ZQH`!%M8P9!%M8=SI:Q!%M;=8!%M;5I;O2SI<!x='!%M>R!#3b3:SI=!x{/!t^$iQI;!%M>/8!#]%,!$vt%!#59'!%M>$!#4P0!%M>/B!%M>'I4QI5!%M>d7O5SI!'kh-!%M>j!#6$/!$T?'I?!%M>?!zE$Hp!xP3SI@!zE4xO4SIA!%MD6!sF$!%MD&!s1%!zE4BeQHZ!zE%[QH_Q!%MG=8!%MG5ICO2SID!w|&!%MJ$!xj5=GQIC!%MJ/8!%MJ:!#;:1IE!sD'SQ=T!y#:V!y#+[Q=Y!y#I]Q=_Q!x^j!#4$-I?O2QHrO!%MM9!#3e$?!%MM2SIF!xF4{O4SIG!%MS6!xF%b!xF,!%MS3SIHeQH[!xF%\QH^Q!%MV=8!%MV0IIO2SIJ!w>'!%MY5\!#kv0SI!%M\&II!%M\/8!%M\%!#<p'!%M\$!#<[0SIL!%M_+f!%M_'!x3%!%M_HHz!uO;1PQHy!%M_2SIM!w34pO4SIN!%Me6!w3%{!w3,!%Me3SIOeQH\!w3%]Q!%Mh@8!%Mh0IPO2SI!+B_&!%Mk$!#=82R!sv$}QIP!%Mn/8!%Mn%!#GG'!%Mn$!#<u2S!%Mq/F!%Mq'!w#%!%MqK!#GY-!%MqC!w?%i!%Mq2SIT!w?3;1O4SIU!%Mw6!sF$!%Mw&!s1%!w?4VeQH]!%Mz@!sm%LO4SIWeQIW!%MzF!s/+>S!#e=%IX!%N&2;Q?[!%N&59!%N&~!%N&~!%N&31Q!%MmZIYQ!%MmT;!%Mm0IZ!%Mm7I[QGs!%Mm7!s@$O4SI\O!%Mm9!x2%!%Mm5[!%Mm%SI]!%Mp,I\!%MpH]Q?8QI[O1SI^!%Mp>I^!|?$2NO3SI!,0r$=Q?=QCQO3SI`!$\N-Q!%Fa3I[!%Fa6!%H:']Q??!tR&a!%7F&!-LP'B!s@&b!%MsO=!$gUt:O!$gU0!s6$!$gUDIcQ!vx0!v[/!#m9$!5FE%SId!vd<;QIc!vd/!$bB,!5HV%4!5HV$SIe!v~4IcQ!vv,Ic!sv&!vn9!%Ji$!y5,!u3>?`O3SIf!u&<=!sd$[!%Jr6!xh+!th/!%Jr&!th4!tZ'oQI^!%M|,!tZ+2PQF7O3SIg!tZ<>!sd$[!%J{6!%N#'o!tZ/!%J{%!tZ2!%J}$?6QCTQI^!%N#,!v6,PQCRO3SIh!tZ<AQCU!tZ0!%K/+!%N&&CU!tZ-!%K/&!tZ3!tH3!%N&&!6L2%SIi!tQ<BQCW!tQ0!%K`+!%N&&CW!tQ/!%K`%!tQ0QF8!%N&$!tQ,!%N&&H!tQ'j!tQ<EQF9!tQ/!%HJ,!%N,&F9!tQ-!%Fj&!tQ1!sx/FQF<!sx0!%Eh+!%N,&F<!sx/!%D0%!sx-!$lE>@r!$l-ZJ!$l-'H!$l-N!,lw2O!#f&,!}c$!%M|-Ik!%M|-H!#5\%J!#5\tG!#5\1G!#5\Il!wa/!%C4,!%N#&AD!wa-ADp+04I!wa1!%De2!%LG6C[!%HQ2SIm!%LJ2;O2SIn!%D?;SIo!%LJ1!tC0!$z3-L!v~uI!v~2I!v~Jp!%LJ%SIqQ?AQIp!xn%IZ!v`4f!uC+!%L36C]!v`5rQ=HQ!vP>!zd%!%L6$Io!%L6@N!#:M%L!#:M%s!t\+!%L96Cc!%L96SIt!t`D!%L<=!ux<!'a^$!s}>!%L<;Ck!sy+!%L</!%AM$!twC!%L<3!'Vb,!%L<0!'Wd$!sv?!'TB$!%CHQ!w_$p+04MO<SIu!%H>dP!s},!#GU'!%HG'SIv!tpSPQFAQFCO<SIw!%HMdQQFFQF!224,!%LEKGO!%LE4SIx!uESQQFGQFJO<SIy!w3eRQFNQFX!%LK/SIz!%:5UOQFYO<SI{!w&eS!zs+!t&%!%LQ:I|QF]!%LQ/;Q5;!%LQCI!#Zc2}!%LT,;!%LT4;!%LT$I~QI~!%LTW!uF$I|!}5+@:Q!%9+'!%8|,@=Q5;O1SJ0!%LTdT!#5a-!tR%!vd;J1!tg'SJ2!%;P2R!#f7,J3!%;0+J3O!%;P3J!-'u,J4O1SJ!7|K+!uJ%SJ6!~1,!%LW]!uT$J2!%LW-J6!%<R%J!-+t,O2!%LWbUQ!#9L0!tL%!vi<7!#6a2SJ8!%?F5S!vt/!-,W,J!-,W5J!-,W,J:O1SJ;!vt4<!ur'<!ur1SJ=!%LT_!ut$J8!%LT-!sx$!%LTMY!#=J%WQ2!%45]X!#G,'V!%45T[!%45NSJ>!%LWB!6VS%4!6VS%!%LWY!6VS'4U!%LWT!6VSGSJ?!z|2!{#&U!{#=@!#>b:SJAQ!%LW6W!v'&U!#Br$JB!#?d'HQ26QJA!#Dp'!v@TV!sd$!vA$TO1O<SJCQ!%LZOY!%LZ5JDO2SJEO2SJFO2SJGO2SJH!%LZ&JCQJH!%LZR!tv$!%Jf7T!~F/!%Wt,JI!~F6J!sF-JO1SJK!~F4!%Wt&J!'jv7JM!vL,!%LZ+!sz$1!%LZ<U!tr/N!tR-N!tr6O!sF-OO1SJP!tr4Q!tr'!%KD6!tQ3!t?-!{p&!tA'SJRO!%K6/JR!#;o,f!%LZ3U!v08SO!%L]?!wZ-!vV&!tM,T!uk+U!tP'T!uc2!tL,!-R8/SJV!tO+W!#?0%CQJMQJW!%Lc+T!%Lc/!x%/!%Lc-JG!%Lc>W!%Lc'R!%Lc%SJX!s`$vQJF!%Lf/W!%Lf-Q!%Lf&SJY!sU$xQJE!%Li8W!#Q\tT!#Q\1T!#Q\HJZQAEQIY!%LiIJD!%Li2!sg,!%Li~!%Li~!%Li~!%LiKj2E!%Li$jf0O1Q2ZQFdO1!#3t%!%H91<!}5+FgQFhQ!%GA'FjQ!%Fu'Fm!sO$f1QFn!%2J>Fv!sN+!%2,?G0!sN'!%&>L1!,wL@8A!2z%/2Q6A!2y|C!%AJE!$}>D!'HcD!%B6Q^!$~g&J[!$}A$!08=HSJ\!vE&7}!xM&2!%@=$!$}O&SJ]Q!$}B$3O2SJ^!0|v$1!'oD+57!w]$SJ_!$}O7!#=8&!08e%SJ`f!%+;,!#3A%!%C4$CfGfOO!tt%!$-?GSJa!tS'W!tS$!%4^Ja!y`+!%4^HJ\Q!u--H!u-+!%AF$GfKfS!u-Qb!tX'd!u--!%,`'!sE,g!sE-!%4l~!%4lGGC!}7-!wA,k!wAPm!wA-!u^,o!u}Aq!u}~!u}5!%@kR!%@Y@GE!#55IF!#55T!%?wv!#4kf!%@c,!#4>JSJ!3AN$NQGO!#4',dQGPQ1]Q1df3O2Q!#3kBSJef!%A40!}U$!$rQ/!%A8L<!%A8O!#3XPcQ!ty-!%A8$GfKfO!tyOSJf!tN'y!|O8!sE+{!#3N~!#3NSJ!{P~!{P+!%@wD!{PP!%AAF^!%;3QGKQ!{G&!wl%8!v6$!{B;!{?07fCfGO4!yBM!t2&6Q!{=O6S!{=R!wpX!%?[D!wpnX!wpYN!wp1;!wp@Q!%?<V\!}x7!%EQ%<!#BL'6a!#;Q~!#;Qb!%?cR!%?O8<!%?O'!%??R!%?--2N!%?--Jg!%?-$JhO3SJiO3SJjO3SJkO3SJlO3SJmQ!%=P1JlQ!%9s1JkQ!%8p1JjQ!%5;1JiQ!%4^1JhQ!%41-!tX$f!%^:$e!%&}4Jg!%4$~!%4$&!15-51!18g/!3`;L5!3__%5O2!#MY$!#Mp$?f5!#Mp+O4f5Q8@O4O4SJn!%L^v!-FN%4O2SJo!%Li/O6SJp!#3EB!'u8EJo!#My'q!suC!/FX:NQ8GO7SJr!sgC!1EOD!1<B,!3[|&O!1;?Ui2k4__x!5#i$k!s+$!1;M&!y98!#5\%!3Z{+6!2nn+O2SJ!-{R$]Q1V!3Gb0ef5!/H%$JtO2SJu!2oG$JvO2SJwQ1\f!0tn%f7!3[s,JxO2SJy!#D-$Q1ef7!/I0&Jz!t6,6O2SJ{Q3If6!$NA%!#DR=!#7P1!#QK$!s+$!1<z-k!s+$!1=$%!$a-B!#='$4!}C/3f7p!%=D6!$[M/!%=D%GfeQ!%<65!%:SL!}x0!3SK??!3jR-f2!}H$f!3SFL!}O_SO2SJ|!}O4}!}Og|!}O+~!{z,o!{tW!{Q1]QJ^!3Ox-3F!3Ox+Juf!$Dv%!zZ'6!{F%K0O2!s[,4!3PU$!,`$'f5!%>%&f4!%>$'!zaS!$f4/!z<5p,1Sf3f7!%@=&8!z3/!$e`'GkeQGleQ!%=7PJmO3O4SK1eQK1!%=7%!%=#aJgQ!%<q3K2!%<q5K2O4SK3eQK3Q!%6h-HDQ!%3u-!%2p-!%1e-!%0X7!%0'&!1Ia8!#;Y0!#:WD!#9^D!#91D!#8jD!#9S9:<!2{p$K4!#:<Z!sT8f9O6!2{m$K5!t#+!2{F&!|rW!#9`5B012Q!wI<!#9i$JsQ1\f9QJvO2SK6Q1\f;QJxO2SK7QJz!#8M$9S!#8Kr!s+$Q!%#@E!%2j'!#8T+6f:!%6B7!,]K/O4Q!%3#/!%/W&!%/L%!%/:'HVQHdQ!%%~I!$s;&!{=~!{=t!zvE!z?-!2X|&!z?~!z?6K6Q!z'%!#A1&!%'m+K8!z6~!z6E9!z6/8f<!$yz7>SK9!z92!#8\&HseQHteQ!%,73!%&Q4H}Q!%%XBI1Q!%$z;!$t9F!w@+!#qr>!#KF&!#@U4SK:!{9C!292,!zo;!#@%C!#?T,<YO8O8SK;!zLO!u],<[!#Rc$f3!#q21K<!#q2%4O2SK!125%f3!s5%>!31r$!3}@$F!#?14SK?!z4;!#\9'AO1Q!28u&f@fDO6SK@!y:-!$xP\I7eQI8eQ!%'\B!%&y'!%&K&!#4_~!#4_o!#NbO!23U&!#4_i!#4V@JwQJyQ!#M:$J{!#4\+!$-G'KA!#4d%B!#MC~!#MC<!#4]G=SKC!#4]-Q!%/YR!#;D~!#;D~!#;DC!22{&!#;D~!#;D=KB!#;2vQ!#:;0!%4I]!u4/!2'rGi!2'r=KD!#9t18Af!#^]23Q8?O4O4SKE!ydC!2';D!#SkV8J!#S`1!t3C!#S]E8!+Nf&!sr+=<!#;+$F!#S_a=?!#;5%4!#;50!#;2%5!#S\'Jt!$kU$1]f4!s=$3If5!#SB$K0!#SB:SKG!z?A!#;C/!%:]9f@fD!#IF$8SKH!zV-!%:adI@eQIAeQ!%8v9!%8H&!#;M~!#;M~!#;M@!2$B&!#;M~!#;M7!%9A$KAO2QK8!#;;rQ!#:G4!%=6A!%<s&!#:A~!#:A~!#:AC=!#N_~!#N_IQKA!#A&+Q4P!#Urx!#:V9!%AxU!uI/!#9m,!#9KE!$$y+!#7Cd^Q!#6?BQ!#5hiIFeQIGeQ!%B89IJQ!%A=E!%@z>!#PtY!#PMD!1j>,!|];!#PMN=u!|7S!wv-wQK<Q!#P&$!#Oy&8V!#g};!#Oo@!#I+'!#Ot&!xViMeQINeQ!%C[9IQQ!%BoE!%BTA!xY|!1XR,!#U5Z>EQ!#T9<Q!#SvjTeQIUeQ!%CG=!%C4LEy!#kM$I!%C%~!%C%~!%C%[!s+$E{!%C+4!%C-HKJQ!%C-T<!%C-0KK!%C-7KLQK2!%C-7!s@$O4SKMO!%C-9!x7%!%Bj/KM!%BjMKLO1SKN!%Bj>KNO!%Bj'KOQ!%B\BKL!%B\D!tD%P!%B\5!s@%Q!%B\IIcQ!u20KOQ!%@eB!tm-!%@K8!te,!%@K&!t]:!%@K4!tZ4!%@=A!vI/!%@=7!vA-!%@=%!tZ4!tL'oQKN!%@=,KOQ!%@/B!tL/!%@/7!tL-!%@/%!tL2!%@/-KN!%@/,KOQ!%?yB!tL/!%?y7!tL,!%?y&!tL3!t:,!%?bA!t:/!%?b7!t:-!%?b%!t:0!%?b'KOQ!%?KB!t:-!%?K8!t:,!%?K&!t:1!%?K3!sx/!%?K7!sx-!%?K%!sx-Q!%=B2Il!sx/!%;b8!sx,!%;b&!sx/!s`&!%;b:!%;I4<O2SKR!%;I<KS!%;I>!%9Y0KK!%9YK!%9@$!tG>!x8%!%9@$KS!%9@5!%8~;!%8a$!t%@!%8a\!s}>!%8aY!twC!%8aR!sv?+04LQIuQIvQIwQIxQIyQIzQ!%2Dh!%1v4<Q5<!%1v$!%1K/<!%1K4<!%1K$KTQKT!%1Kb!uw$!%1K=<O1SKU!%1Ki!%0}$KRO3SKVQ@:Q!%0E'!%0=,!t<%SK!2aL'!%0=dKV!%0=-KW!$x5%KWO!%0=u!%/o$!yo/SKX!$wa%!%/7'!%//,!uf'Y!td'Y!td1SKZ!%//dKX!%//-!sx$!%//,!%+f,!%&V-!%&0$!|17SK[Q!%&0'!%%n2K[!#5,'!%%nUK[!%%n/K\Q!%$q+!s3$!%$qTK[!$|'+!%$9'!%$1,!wH']!wH']!$}#6K^!%$16<Q1!%$13!%#Q'!%#I,!t2'!'L}&K!'L}7!$~3<!$}`6!sz%Q!$}I+K`!$}I'K^QK`!$}I:!uA/!$}I1!$|s-!$|P=!$z/$KJ!$zpaKJ!$zp~!$zp~!$zp~!$zpK!sv$j!$XpOi!$XAPh!sUQg!sULi2l3A1!#W@$li2m3A1!#WS$mi2n3C!s@&ni2o4C17!%F3$o!s+%i2p4C19!sH%pi2q4C2!t'&qi2r3C8!y9%!+NC$ri2s3P!ut&si2t2P9!s2$t!wN+0!wt9i2u2P!#M9$u!wz7!sR1v2P8!s2$v!sR?2!sR$w3FR!#Xw$wi2x3Pz!6v@$xi2y3Pz!xc%yi2z3Pi!&%1$zi2{5Pstr!2Q}${i2|2PS!s2$|i2}3MO!s?%}i2~1T!s1$~i303MZ!s>$30!s9'13_H!uu$31i323HGR!s3$2i333_H!u7$33!ucD343_H7!sS$4!sSE53_H6!sS$5!sSE63_H5!sS$6!sSC!x-D373_H4!ss$7!sSE83_H3!sS$8!sSE93_H!y1$39!sSE:3_!65:$3:!uwE;3_!609$3;!sSE<2_H!sR$<!z3D3=3Hfl!x|$=i3>3HIN!s`$>i3?4HOUT!s4$?!uDE@5H!zG%013@!tqEA3HPB!sS$A!sSEB3HHD!sS$B!sSEC3HPV!sS$C!sSED2HW!sR$D!sREE2HS!sR$E!sREF3Hsp!sS$F!sS=i3G2RF!wB$Gi3H2Ch!s2$Hi3I2Cp!s2$Ii3J2Cw!s2$Ji3K3Hol!s}$Ki3L3Hao!s3$L!weEM4Eout!sT$M!sTEN3Ein!sS$N!ubEO2Lh!sR$O!sREP2L!v5%P!sREQ2Lw!sR$Q!{+ER2HC!sR$!#4g$8i3S2MF!s2$S!t8C!sL$9!sLH!}_FT3HR!tY%T!sSC!wNC!sl$;!sLH<!xBEU2Zs!sR$U!sxHH!v/HI!sLHJ!x/C!v{%i3V2MP!s2$V!w/EW2M!}E%W!tRH!#65EX3Hpb!sS$X!syH<!syEY3Har!sS$Y!sSEZ3Hsc!sS$Z!sS'1!{X<[4El!5b7$3[i3\3Eh!s3%\!xxE]3Ew!sS%]!sS=i3^3HS!#;@$^i3_3HRZ!s3$_!t/E`2H!#8&$`!u>+0!u>;a4Hpb!#5&$ai3b3Hs!ti%bi3c3Hlv!s3$ci3d4Hst!vi%di3e3Hw!wq%ei3f3Hp!tJ$3fi3g3P1!#<q$gi3h3P1!s@%hi3i3HRG!s3$ii3j3HDI!s3$ji3k1X!s1$!$'@$Si3l2m!#=0$li3m4reg!tb%mo").
Qed.

(* The block's state is the model's header stage (Defl6g_M.hdr_stg = zl_s3 X (zhdr X)) at 15 window bits and no
   dictionary: zhdr's high byte is 0x78. *)
Lemma hdr_stg_eqp : forall X, ds_pending X = 0 -> ds_w_bits X = 15 -> ds_strstart X = 0 -> hdr_st_g X = hdr_stg X.
Proof using .
  intros X Hp Hw Hs. unfold hdr_st_g, hdr_stg, zl_s3, zl_s2, zl_s1. rewrite (zhdr15_hi X Hw Hs), Hs. cbn [Z.eqb negb].
  unfold put_byte, adler32_init, BUSY_STATE. cbv zeta. dsred. rewrite Hp.
  remember (zhdr X) as h eqn:Eh. clear Eh. destruct X. reflexivity.
Qed.

End Walk.
End FXG.
