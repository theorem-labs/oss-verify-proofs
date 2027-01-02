(*         (Part D, unit E, E15 W4,           ): the P twin of              on the dsl PLAIN image (D6P): deflate()'s
   entry and dispatch at a gzip header state (EXTRA_STATE 69, NAME_STATE 73, COMMENT_STATE 91, HCRC_STATE 103):
   - [pro_axp] the prologue +0 -> +0x78 (deflateStateCheck's mask test takes GZIP_STATE's path, as Defl6w_4p.pro_a57p);
   - [dhx_blkp] +0x1b0 -> +0x344 -> +0x6f0 (not 42 / 666, then not 57);
   - [hd_blkp] +0x6f0's test to the state's body ([hd_pcp]: EXTRA +0x70c, NAME +0x9b8, COMMENT +0xb2c, HCRC +0xc88).
   Kit from Defl6w_4p (D6P/Defl6w_2p's). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6x_0p () := KReplay.lz_vm "#$wmC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3D6P9Defl6x_0p3FXG4Walk3hstC:!t#Z8ZlibSpec6zmodel<DeflateState9ds_statusI!uw+4Init5Logic2eq00C8!tH[PropExec4getrK!v[D!wp>1Z!wi/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strm!xE\!yF1Kit6p7DI_init!szj6Apip8DEFL_K6p!s{o9!s{$FR!s|l!uu$2DI!{'83and00!w{_7BitsLib2BR!u#a2DP5DPImg5psegs!utpFdC56Stdlib6ZArith6BinInt1Z3mul!#3Fx>ds_lit_bufsize!uGpRZ!#5J|window!t-y7ds_prev!t+}head!t+}strmI!#70>0!w^~_!y]`!t-@<ds_hash!t1$!#;59x00!s@29Datatypes6option00I!#;WZ6CatSim6msteps!#<Hgmks!#8>e6Segs6p7s6p_ro!#:3e8Defl6_1p3FRM!#6y_RomRead9rom_clear!#5<<sub!sC=pow!xH<4bool!#8q`9!#>`$Tac6reg_inK!t;<list!#@\3!sF31K!t{A2!t{_6MemRel9!s7$_out!v8=prod00K!sFA1!#<Kf6BR_out!#B;g;dsl_scalars!swh:dsl_arrays!#4Kk9TreeM!s0$tree_len!t{i9dsl_pendA!y;f6mapped!tgh8dsl_SIZE!sth=p!u[$ing_bufC!#D%7notK!#7vB!|Yg5cell!x+i8p!#@+%!u/<3na!#3G>!sE$1!zel6ZIface7arr_len!s~xget!#Mkjprev!srkhea!{_aZ!#4>&z!#4>i!sw'9zsl_inpu!#>;e<DeflBlkApi6p8zsl_outA!#IAn6RZmisc!syo3CST!uqr5rod!#QHp3GDo!|>s3arr!#GFx8cs!yi&!#A{;ad!#Ps<6of_natC!#6m;length!u2y:cs_out_!#N5{<cs_avai!|'$!uz<2le!#]Z?1!#:D76eq_ind!z8o<region_facts!t}>t!#4<g6zp!#CAc!sr'5zp_in!v&o9dsh_flush!s|o8!#AN$_i!#PX7!#bu$0C4!w@&9micromega;ZifyClasses;rew_iff!zu$!sm2Peano2lt!siB5mkrelI!#>J?0!xo34Znat5Nat2Z6inj_lt!#e272eq01I!tN5:ZM!tY,!sw$!vj$!#SA=!#LB$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#Q]A1!sxA=!sx0C!xo<4find!#9P;3fs!#9m,5Lists7ListDef3nth!#>fq3ZRF!tZ=snd!#nK@;bv_unsigne!#8Aj6Apip4dp_S!swo7d!#nao!sz$5d!#8+m!sx+za!#G{ip_zalloc!totf!toh8zp_zfre!#k-e!#`/'9frame_img!#dA8or!#fn]!t=57dfh_img!#d%d9u64_range!vzh:zsl!xl'!#Ufd4cell!#OPl!xc%!sulstateC;!xC_2DP2Zd4DS6p9ds!#zk&!#E?:7add_0_r!tBl;!tB&atus!{somask_!x&$!{s78!#Hw$_rC3!#80$7tactics<f_equal_help!#@t?2!#>,D2!#>,H!#>wE3!sIE4!#G:oapart_ij!zi_:FillWinMem5!sv$!#=Uq:zr_!#M4$sK!#>s96Forall02I!~h_!#m$$8sideco!$#ib!st+c_deno!#N&_!#nj+3mkE!#@Y<app!t5i6NoVa!#dM`!ss,2F!#q_i3F0'K!xOo1K!$:7?5Instr;branch_!sX&!|7_!$3[+4e!#3?$!sto1!v:p5!stp3!stf6!~c%!w|V2!sXT5!#QtE8!sJF7!#C&75False!#3f`!$:@-!#rL`!#A8%<cell_read_a!#^o<6modulo!sF<9mod_small!v<F5!#;5D7!#<JH3!#Eud3rdn!#t%C1!$FI:?!s<26BvBase=bytes_le_to_Z!v1F3!#?s?3!shF6!#;kB1!#:ue9scs!#:vn=!tj%_of_rev!#]s73a!#6~s3!u3i7pins_okI!tjo!~{lvv!u\i8vb_go!#>Tk8f!sup7rg!su$I!#9^l!#D,f7flat_ok!sqf6sok_ok!#4/J>Riscv!sE+8store!tXb!w5,>symex_!s{'!#;+2!#j&%e!#i@Ee!#jNA7!#k9%!sMB9and_morph!#Oo8!#k{$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#lyDapp!v@>9is_nonneg!#<^;>pow_po!sND:pow!sJC6to_na!#7xi8!}G&!~>j;!z/&ou!#vvf!$@<+dfC!#Eqe9sym!#ZC$!$WzA3!#4Nfsentry00K!srm1I!u{p!#69f3run!yRj!uZ$!ti%!$LV=N00!#lw@5bv_eq!#8dfregs!#8dj_reg!#<3jchang!#Jl`!st-sr_pi!$@q`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#Gpd!vF+_lo!#kq\7CatExec6wbytes!#LZRZ_to_le_!sc%!$+?nDI_st_top!uQdD!$4C$_!tz0!$&'9x!#MAa!#S^$@cell_write_other!#dMiSlow6_1pB!t--same_!#=X`!$T-&@!$T-'_!x|&!wA\StoreOk<!sn%_grows!#ku;tra!#39g6s!$E<c!#4y+:!$U9$_sub!y$g!s7$_out!vy'!sze>!sz,refl!ttgsub_franges_here".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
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



(* ===== deflate()'s entry at status 57 (GZIP_STATE) ===== *)

Local Ltac agree_tower :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

(* the four header states (deflate.c EXTRA_STATE 69, NAME_STATE 73, COMMENT_STATE 91, HCRC_STATE 103) *)
Definition hst (st : Z) : Prop := st = 69 \/ st = 73 \/ st = 91 \/ st = 103.

(* ===== the prologue (+0 -> +0x78) at a header state: deflateStateCheck's mask test takes 57's path ===== *)

Local Ltac pro_x st :=
  run_gen [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 40%nat
    [false; false; false; false; false; false; false]
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit st); RVal (ELit 0x100400400011001)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].

Lemma pro_axp : forall regs,
  hst (ds_status ds) ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrP.img_lo AddrP.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof using HH HP.
  ltac2:(KReplay.run1z (kr_t_Defl6x_0p ()) [] "#8{Ep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003Lg004eS1?p,2dsO1O1g006ES1@Q1=g006_S1Af1g007fS1BQ!tN$8IS1C!t<$!ta$DO1S1Eg008gS1Fg009CS1GQ15Q1EO2dO3O2g009fS1Hg00;0S1Ip,1p!tw%JO3Q!t;$Q1Af2Q!t1$Q1CQ11!t+&KO1S1LQ1FQ!sz&L!sz&Q1Hp,5flushO1!sl/3!sl-!v0,M!si-M!si$S1N!sl&2sp!si14!si-3O1!sa-!s7%!sf&OO2p,2raO3g00<<p,3ROMp,3memp,1Sp,1pp,2zp!v{$!t{'!sX$!tB$g00=PS1Pg00>eS1Qp,2HHO<g00@;S1R!suC2spQ1PQ1Q!sI'!s+%2dsO<S1Sf0Q1Sg00AJS1Tg00Aeg00BlS1U!v8'!s%%1!s+1!s%2!sM/!vh&VO1S1WO1S1XO1!s$,S1Y!s5/!s9%Z!t:7!s/%YO1S1[!sW3\!tk:!sO4]g00D9!v6=O6S1^!v[1g00EHS1_g00EeS1`!{Z&!t@$7O1O2S1a!vd/;S1bQ!vZ$GJ!wSXg00HYS1c!t7&g00J9S1d!s5,KWS1e!s5,M5S1f!}@'?S1gQ1TQ1@g00NSS1hg00O1S1i!u-+!s0'O3S1j!sR%Q!sM$PQS1k!sM+k!sM-l!sJ%Q!ut-`!sE-mO2S1nO2S1oO2S!vQ$R4S1qQ1>!s%$q!~u%RNS1rQ!#43%8!wW%sO1S1tpB1000S1uQ1u!vZ%S0S1vQ1Ug00T9S1wp,2fxf:!|p$<!x\-1!y51!s;81!zF/xO1S1y!y&/z!y;1!s;%{Q1FO3S1|!wZ+U@S1}O5Q!tZ'1!tZ:1!z>-!t%8~!t%%20f0Q1}O5S21O3!wN$!}sMf0f0!}k'22!vQ%VQS23!sJ$f0f:!sy$g00W`S24f0!|/1!s%8;!to&25!u$226O1S27!|r:!~P2!sD+WO1S28!uw5!t#/9O3S2:!zB'=Q1A!vu&!#62$8O1S2;!vM&<!#6u%1S!z3$2=!s]9M!sU&>!sU$g00XnS2?!vY&C!u\$S2@O2S2AO1S2BO3S2C!sq9E!sq&DO2Q1JO3S2E!sO9L!sO&F!#9V3S2G!uT<1Q1VO1S2HO1!sf&IO2S2JQ1HQ!#<I,O3S2K!sk<!w+$!tN'M!tN$Q2?g00YKS2NQ1MQ!uc%OQ1MO2O1S2PO3S2Q!sw<3!t\+R!#:F'S2S!sV$6Q15O1S2!#3e%YhS2Ug00ZHS2Vf0g00[US2WQ2TQ2>Q!s/&<!s/'M!s/'I!s/&!#<^/xO1S2X!tJ&!sG4y!s?&g00\5S2YQ2TO1O3!s$,S2ZO2g00\US2[O3S2\!#=p,f1O2S2]Q1Af<f1O2O3!#3v$i201rpB1120g00]5S2^Q2Wg00^BS2_Q1hQ1hO2S2`g00^bS2a!s9%Q2AQ2@O4Q2YQ2`O1S2bO3S2c!}m%f0O3S2dO2!s$9i211MpB0121O2i221R!s3$2O2f0Q1bQ1p!w0$gQ1oQ!#6?/!#5q%Q1vQ1U!#43'>Q!#4P&Q1}O5Q!#3Q&!~r$Q!~m,>!s=&!|z$!|I%!{\%!{9%!zd%!y}%!y2%!x`%2TQ!vh+!v_%@!v_/!vZ%Q!ud=!u_'!uZ/!uQ%TQ1jQ1n!uZGB!uZJB!uZkD!uZd!uQ%TQ1lQ1m!uZGF!uZJF!uZkH!uZdlQ1mg00_B!u>$ZQ1\Q1]Q!#At2Q!#AS/f=O<!#:5$`M!s]/!#;83dsO8S2e!sR%a^Q1U!sI/2dsO4S2f!sE%bnS2g!#?~'Tg00dK!sW/p!sW+h!v&$^!ts-3memO3S2i!s_%eZS2j!t8,g00fdO3S2k!s_$j!#>J'h2S2l!#KU$Q1aO3S2m!#@q$iES2n!w/$t!~m+1g00i^S2oQ1sO1S2pO3O1Q!sM21O1Q!s@%S2q!#4M&31x!wa$3S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO!y>%eQ2x!z,GK!z,JK!z,kM!#7&$y!z0_!uT&TQ2fQ2w!u]GO!u]JO!u]kQ!|dc!uQ&TQ!{8,2v!uaGS!uaJS!uakU!uad!uX0TQ2hQ2u!uaGW!uaJW!uakY!uad!uQ%TQ2iQ2t!uZG[!uZJ[!uZk]!uZd!uQ%TQ2kQ2s!uZG_!uZJ_!uZka!uZd!uQ%TQ2mQ2r!uZGc!uZJc!uZke!uZdmQ2rfVQ1g!#;Y$j@S2z!#<='g00kIS2{!#;B&!#JO$g00lWS2|g00m6S2}!s8$mUS2~Q1hQ!#Wp'O2S30g00nmS31!s@42O7S3!u|%!t>/10ES34!t>'MQ2|!s%$}O1O1S35Q!t2&d!sp-6Q!t,&!s;/7O7S38!t,51QS39!t,,!sx,e!sc-:!sx'!s;/;O7S3!#@]$12]!sz+Q!#c/&!#Tg%1SQ!#Z=+6S3=!sX%3n!#@2,2zp!sK-4S3>!sK%5=!sH93S3?!sH%6U!#\RW!sr-<S3@g017h!s7$!wZ,!v],!um,!s]-5S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3G!|-Gh!|-Jh!|-kj!|-c33Q3!t<$38Q3F!uZGl!uZJl!uZkn!uZd!uQ%TQ3<Q3E!uZGp!uZJp!uZkr!uZd!uQ%TQ3=Q3D!uZGt!uZJt!uZkv!uZd!uQ%TQ3>Q3C!uZGx!uZJx!uZkz!uZd!uQ%TQ3?Q3B!uZG|!uZJ|!uZk~!uZd!uQ%TQ3@Q3A!uZFp+01A!u]I!sQ$!u`jp+01C!ucd@!#:x$98S3H!u7%O1Q1T!#;--!s7$Q2^g01:M!#;;?!#:P,8!#;G-O3S3I!sk$!#U+%Q!#gK'PO2Q1PO3S3JQ2rO2S3KO2S3LO2S3M!wFME!wFME!wFnG!wF`!s]%f0Q!wA-3M!wD53L!v#MI!v#MI!v#nK!v#h!un51TQ3IQ3K!uwMM!uwMM!uwnO!xxj!uc$1TQ!{u$!ulMQ!ulMQ!ulnS!ulj!uc&f0!uh$!#{k%Q30Q1_Q1M!#|4,2S3NO3S3O!sL-6!#|T/3P!sA-:!#|H/3!uE$1@g01;]g01=!#H1-1S3RQ3RO3S3S!sh+g01>PS3Tg01>mS3Ug01?MS3V!sA%?!#IP-!tj$WO1S3Xg01AN!t%1YO2S3ZQ3ZO3S3[!#6r$C1S3\g01CMS3]Q!sI%^Q3\Q3XQ3XO2S3_O2S3`O2S3aO2S3bO2S3cO2S3d!y,JV!y,MV!y,nX!#:5cOQ3dQ1TQ3PQ3c!ucJZ!ucMZ!ucn\!ucd!uZ%TQ3QQ3b!ucJ^!ucM^!ucn`!ucd!uZ%TQ3SQ3a!ucJb!ucMb!ucnd!ucd!uZ%TQ3[Q3`!ucJf!ucMf!ucnh!ucd!uZ%TQ3^Q3_!ucJj!ucMj!ucnl!ucd^Q3_g01CkS3e!#:J&h!#^+-Q!#`F2!#_0&f0Q32O7i241z!sx$4frQ3NfEO6!sfHQ3N!sg$Q!tG&6!tG3!#`O-35f0Q37O7!t8&o!#;r+fB!t?2!s^1!sO,!sf$!t<':!t<49!t<3;!t<+l!#<m+f?!t<3!#a>0!$:j+3;O7g01DG!$BJR!#__&2HHO<!z+$TQ3\Q1P!sD$O2Q3\!sN%!$0y$!$24%1Q!$9W$S3fO1S3gO2S3hO2S3iO2S3j!sn,3]p,1SO2S3k!s5$T!#bL$C!$6J3!s+/KO1S3lO1S3m!$6O33nO2Q!t:%oO2S3!$,c$Tg01E`S3qQ3]!xr+!u3$Q3T!y',3N!sc&O2S3r!tt/!x6+!s[+!xG+!s[0s!s[19!s[3!wf+!#Ba$!#A~'2!sj-t!sj0!#}<&!t|,!#}M,!s[,u!s[0!$JH'2S3v!s^&!s:'!v|02X!vT%w!s,%xO2S3y!v^&zO2S3{!s~/g01F<S3|!yG$!uM/!s8'Q3ZO2S3}!te+~!sb/GHS40!sb+S41Q3qQ3TQ!s;+!#i/%3R!v-/4!s'$3O2S44O2S45O2S46O2S47O2S48O2S49!#~|$3jQ49!#5{H22!#5{K22!#5{l24!#5{c!uZ%TQ3pQ48!ucJ6!ucM6!ucn8!ucd!uZ%TQ3rQ47!ucJ:!ucM:!ucn<!ucd!uZ%TQ3sQ46!ucJ>!ucM>!ucn!$;Kc!uZ&TQ3tQ45!ucJB!ucMB!ucn!$;Tc!uZ&TQ3uQ44!ucJF!ucMF!ucn!$;]c!uZ&TQ3{Q43!ucJJ!ucMJ!ucnL!ucd!uZ%TQ3~Q42!ucJN!ucMN!ucnP!ucd~Q42g01HS!#Dtc!#D%%!$P5%2S4:Q3\!s6'Q1C!$cK$4;O2S4<O2!~[&g!sa$!#z]$!w0HT!w0MT!w0nV!w0d!#}9Rp+02X!ucMX!ucnZ!ucd!#}BRp+02\!ucM\!ucn^!ucd!#}KRp+02`!ucM`!ucnb!ucd!#}TRp+02d!ucMd!ucnf!ucd!#}]Rp+02h!ucMh!ucn!$2bd!#}fU2l!ucMl!ucn!$2kd@!u`$!#yF/!ukK30!ukL30!ukm32!uk`!s]%f!#|3n34!v#M4!v#n6!v#h!#|3e38!uwM8!uwn:!xxj!#|3X3<!ulM<!uln>!ulj!uc&g01IiS4=!#Fw]!$I-&!s%$35O1S4>O1S4?O1S4@O1S4AQ1Fg01K>S4Bg01KZS4Cg01LES4DQ4A!sa&4AO1S4EO1S4FO2Q3qQ1C!$pV$4GQ2;O2S4Hg01L]S4Ig01MBS4JQ1hQ4DQ3UQ3qg01MaS4KQ4AQ4Gg01NCS4L!sH$GO2S4MQ4FQ2;Q!s:%!sw%NO<Q2Yg01N]S4OO1g01OIS4PQ!s3'iS4QQ1h!s3$PGS4R!s3+eS4Sg01QIS4T!s;'R4S4Ug01RSS4VQ4Vg01S3S4Wg01SSS4X!#~H$T>S4Y!tf,Zg01TaS4[Q!s<%!th%\O4g01UHS4]O7g01UhQ!t6&Q4WO2S4^g01VJf0f2Q4LQ2Ug01W<S4_O2S4`Q1@!s9&\f0f2O2Q4_O3dg01XHQ1hQ3]f1O3O4S4ai254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q4Hf0i287__arith!s<$8O4i297liafas!sO%9O>!$e,,1XgS4bQ1h!ux%YDS4cQ2`Q4Ag01Y`Q1P!$f}%sp!z81O6S4dQ!$qV'3]Q3]O4S4eO4S4fO3g01[3S4g!sF&4fO3O3Q1!|r$3\!#gB'g01[PS4hQ1<f0O2S4i!yx%4iQ3yO2O2S4jf4f1f2f1!sG%kO2i2:2Hx!|I$:!s+$!t#$4jQ2q!}/$:!s+$3Q!|La4EQ1FQ4BQ4CQ4DQ4EQ!{e/xO1S4l!y&&mQ4IQ!{[1Q4K!sY$l!{=&4lO2!{N'!{C%!{1$Q!{9&Q!{4&Q!{/&Q4S!ym,UQ!zs$Q4WQ!zi$!zN&!sy%[Q4\O4Q4]O7Q4^Q4a!yF%!y:%!y1'mf0!x~'!xs4Q!xn'Q!xi&EQ4dQ!x7%nO3Q!x2,n!x21!#kK+!w|/}!w|%of6f1Q4k!#59%!wn/o!wn2g01\:!wd3HPO4Q3q!#qf'g01]K!sK=!#n?,g01^_!sP841g01`1!sB81T!so%g01aCS4p!#mL,q!uQ$!s8'Q2OO2S4r!t7$bR!ssCcdS4s!ss-t!ss$s!ss1u!ss$e2!zmSp,2HFO:g01fGS4!#q-&!%&Y-!%+R02H!#ti/4wO2S4xQ4wO2Q27!#pl$29Q4xO2!t`$fa!t`ZS4yQ24!yv&27Q29!~p$h4S4z!#;v%HQ1!ur${!$E/$!#sM$!~g$Q4{O2S4|!yj&|!vC$O2Q!sa+I!%$5%2;!%=F+2;!%>l%S4}!sx6}O2S4~!sx&~!sx4J!%+R07O1S50O1S5!%>P,51!t0'52!t0552O2S53!t0%53!t04K!%&Z/!t'%4O1S55!t0-5!t0+6!t066O2S57!t0&7!t04L!u:050!xQ$58!t,-8!t,+9!t,69O2S5:!t,&:!t,4M!%+k0DO1S5;O1S5<!t0-<!t0+=!t06=O2S5>!t0&>!t04N!wK1D!u7%?!t,-?!t,+@!t,6@O2S5A!t,&A!t,4O!u71KO1S5BO1S5C!t0-C!t0+D!t06DO2S5E!t0&E!t04P!t0,3lO1S5F!t$-F!t$+G!t$6GO2S5H!t$&H!t$4Q!u2-XO1S5I!t$-I!t$+J!t$6JO2S5K!t$&K!t$&g01i@!$dmGp+02NO7g01jPS5L!$+$,!#}w,2!wA$MQ4F!#5~+O5g01kX!t3LOO7Q!t-;!#4x'!|A%N!y0%OO2S5P!tC$s!tC/lg!tCLP!tCA3wO1S5QO2S5RQ4Fp,1S!t0$n6!#5h3dsp+03:O5!sv2!tB$3]O2S5SQ4F!#:F+5!$0Z%5S!s+$!s[,f0!sN1pB0124f0p,1Sg01oIS5!s|$O1O6!s^/!t8$!s`0g01oj!tx:<!tx92;O2S5UQ4?!%:n,5g021?!#>l&yO2!vR33]!#9c0!%C\7!s8+!%Du$5V!#:&/5W!s51XO2S5Y!uF$C!%@<6!s%51!s2:!s%M!t4I!%BJ2!s$uS5Z!w:$2TS5[Q1=!%Qq+!s3$@Q1=f0Q1HQ3T!%:w%2S5\O1S5]O3i2;1b!yJ$;g0232Q1h!si%!sl'Q5\!#Ej%1=!#Q,$Q1HO2!#Fk%1h!#Eq2g023OS5^Q!$>[$S5_!#E{Gg023mS5`!t7$3O2S5ag024PS5bg0257S5c!sL%5ZS5d!{j$a!#N#&!uG$eO3S5fQ!s-%g!#FaAi2<4__x1!uo$<!tB$@Q1hf0!#AG$f0!s{&!t''iO3pB112<f0!vy&!#GF$i2=;!#MD%_de!#N$$=O8!#7,%YQ2>O2p+03UO6!#UW%!s@'1NO2Q5]O3g026=S5j!#Th_}!$=~'!#KJ-!s=,!#7v$!}-&3O!w^$k!#KL82}Q3]!x`&!#47$l!t',!$?;%!x~&!sr,m!#Kih!t>%nQ!#SJ'!t1-o!#K|B5k!#K|2!v'1!u:&2|Q4FO1S5p!#N\+3O1Q5!t4$q!v3:!uw25mQ5pQ5!v$'!sb%r!u{c5o!up,!sy%s!ukDq!#Ni3@g027RS5t!#N_%2}g028_!#TJ?5u!#O$$5v!s['!ug&!s?&O2Q!z`d4A!z[34A!zV+4GO2S5w!zQ?5l!#[X$Q4M!w/d!yy%Z!v|Dw!yi@4AQ!y\'4G!wx&x!#U29!u0&!yM&!yBe4ZQ4[Q!y7Fx!y75Q5tQ!xX+4A!xS-4v!#5_$!#=d+!#J>&V!#9`$yO3S5z!sN>!#BK%{O3S5|!sN=11Q5B!#:]&}O3S5~!sP=!%Vb&S60O3S61O2S62O2S6!$14I3_!#fbL_!#fbm!%4<`p+03[Q5zQ5[!zr$y!v<$!ufHa!uf6S64!ui:aO3S65!ulE!uT&JQ1Hf2O!sy$6!u~Hc!u~>S67!v%FB0124!#G$%!y7-!#G//Q5UQ4?f0!#G%&S68f6Q5yf0!#Fw0!sN%Q5yO5g02:9S69g02:ZS6:g02;hS6;!sR+g02=4S6<!y0$g02>>Q1hQ2WQ1h!#F~$WQ!%V+%!s9%!$2>%!s=%!#L^+!s5$!#[Y,!s6%!#Zt+Y!~D$!%X</6=g02>[S6>O3S6?g02?hS6@g02A1S6AO4S6BO3S6Cg02B;S6DQ2[g02CIS6Eg02D;S6F!#l@/!s%e5pO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6ag02EIS6bQ3]O1O4S6cQ2WQ!x,$FWS6dQ6aQ2@Q4FQ!uz%!s]%eO1S6fO4S6g!sU%Q!vS$Q6EQ6fQ!st-h!sE'!so$5O!so-!sj$iO1S6jO4S6k!so4j!so/l!te+GeS6mg02I3S6n!s|$Q!#Q\,;O1S6o!#58$pO3S6qQ6nQ6FQ!up%rQ3]Q2@O3S6sO2S6t!tn1Q!tn&!vJ%uO4S6v!tf4u!tf/w!sE'm!t6$u!t-$LO3S6xQ!t1%y!t1-!sE$4FQ6aO4S6z!t%/g02J?Q6a!sB&{!s\02;Q4?Q6bQ5yO1S6|O4S6}!sd2K1S6~!sJ$QO1S70Q6bQ2LO1S71O4S72!tw1!u8%Q5X!#PM02Q11Q!#Ow173O3S74!uE%75!tg-!sk,4F!tH$ZO1S76O4S77!vU4b!#EX'1S78!vb-79Q2YQ6:O1O3S7:O3S7;O3S7<O3S7=O3S7>O3S7?O3S7@O3S7AO3S7BO3S7CO3S7DO3S7EO3S7FO3S7GO3S7H!#Mj;Q!#M[+g02KcS7I!#>Y8!#A'D5a!#>p%S7JQ2oQ4V!sz$LGS7K!szVaQ5bQ5n!sz&O6S7LO8!#?s:!#N+$S7MQ1h!#C~$f0O2S7N!#N<%1Q3!#M#$LkS7O!#8}$S7P!#9-,<S7Qf0!#6X'fNO2!#@k$!s+$=!%Yi&hg02MHS7RQ6BQ6aO2S7SQ!s4&!x1&2S7TO3O1eQ!#8=,!sG$cO4eQ69!xw$CQ6gQ7Gg02NRS7U!#9:,!#]T0!s0,f<!#=F%!sB,!#Pl&!sK-0O3!#:C%7V!xdG!wLHa!#D:A!wE'W!t`+f0!tX%!vx%Xf0!#_v,1!vw/S7Yg02ObS7Z!#:f-!$dA$_Q2;Q3U!#Mm$7[O2O2S7\O2S7]g02PBS7^!s[-7\!ugH!{H9g02PeS7_!v'87J!vED4[g02QIS7`Q!#Q''1MO2S7aQ1!}r$b!|,+cO7!|/'Q!t@:!|~Bg02QlS7d!}'/eQ7cO7S7f!|5E!#vG$TQ7NQ3qf0!#r[$7h!$aA%\!#~;$2S7iQ3qf!#rz$O2S7j!|>1k!xD/fL!|?1O3O6O8Q1qQ4P!%cB$7lQ7l!#Ct&rQ7lO1S7mg02RSS7!%L?+!#\=%7RQ!#AS$`Q6?Q6@Q6AO4S7o!}'&pQ2@O2O1Q4FO4g02SYS7qQ7l!~U%rO3!}d+T;S7sf0O1Q7RQ7oQ6fO2O3O2i2>2bs!v0$>O2!}c5g!}c1hQ7F!yu%p-0!yxX!xY;7Jg02U8!sB7f3O6S7tO7S7u!yH,!#5^Ci2?4__p!#\r$?S7v!u%&!x`$!xH%wQ!#5T0!s+$?S7xf0Q4r!xE03!#5^7!#5K&fO2Q!#5F:h!va1kQ7EQ!#5A/!#jR0!s0,f;!#5A&s!#5A4s!#5A5y!~X&7WQ!#3s$s!#3s9zQ7Z!s|-!#3S${Q7^!s;0!st'gQ!{K%!tA+K!{K;!{C/7mQ!{66pQ5O!zp+Q!za,Q!z\1j!z\%!zV=k!vs1lQ7D!t}'vQ!x-%u!u$0!x-Aj!x->l!t91tQ7C!w^&2A!wQ$!$p/36pO2S7|f0!#}Y$5\Q5R!#N5'4S7}!#7H+!#f^7U\Q1hQ!#fa$2O2f!#Wa'O4S7~!#7iDV:S80!#6OUc!s+$!#f{$!#gO$!&<u%2S81!$-d&wO2S82O3S83Q82O3Q!#6~/84!t2H!#h%&3xO!sq$5Q7dQ83!#@u&!#8g+!u>^!t2'6p!t2%6!tx$!uT$81!#i>$87!#=i'!swE87!s[&8!so$!t315QO2S89O3S8:!u<+!#4PD@4__x!y-%@S8;!w:$!yh-2?f1!w8&<!s-&=f0O2S8>!sH%f0!va$S8?Q8<O2!#\P$!s@%!zE&8@Q2?f2!#k-$8AO!$vq&8!#ng%8B!sS%!u7%CO!$@K'!#5h,@S8D!#k_%!#DI+5!|a2!#oc$3]O2S8EQ5TQ2AO1S8FO6!uF,7S!tc$!#:x&BQ6rO2S8G!s]&H!tl,G!tl&I!s]&5Q!#W`$!}U5t!}U1vQ7B!#6]0!#xy&p,1Sf:!}q%!#yq$!#6K%!s?$!#6E+8J!#6E0!#x'$!#6?/8KQ7Z!sj$7\O2S8LQ7^!s5&!#B[]!#;a;e!|bQn!{V%MQ7dQ!#Bg$7aQ10Q3fO1O3S8N!}c+O!#Ba-!#AhD8P!vR$!#AS&!zG$Q!zG,nO2S8R!$~;$8SO2Q!#Aa18T!vk%p+01\!#99_Q!#99EuO2S8U!#9<@v!yR1wQ7!#jb&7MQ7Q!t}%fO!#Ls9!{&'!t8$V!#96;w!t31yQ7@!#967!#^/$LO2S8W!#91-S!#91,8X!z~1!sb%8WQ2!~8&5\f0!sV/Y!#9a>Q!#9CC!#6~:!#85B!z;%!#7wy!vB%ZO3S8[!t5$!#7lH!#7^%a!#7EK!#7=&\Q!#7='!#6v$8R!#6l5!td%]Q!#6b&8Bf1!#6L:^!#6L%!yu$6!#6G15SQ!$,$,8EQ!#6B08V!t9$Q!#6+&!#5y$8VQ3]!#5y:y!z@1zQ7?!#5]1!}-Bf1!|}=!$-^'!|x-!z<'_!#70-p!$/71!#9A+8!{v&!s@,!#Fe&!sI+!#7E,`!#Fd1!tO+!#7J1aQ7Z!sy,!#7O$bQ7^!s:/!#7T~!#7T9!#@z%!#7'+c!#7'Qd!v7$TQ!#6y$8?!#6o%e!#6o5f!v=-p+01H!#6t7!z/1!#7&F8U!z+%!#7&<p!#6w@z!zP1{Q7>!$%'&!x<'2S8g!s{'SQ7SO3!sm5{!sm1}Q7=!#>:0!#nH%Q5yf0!#rF0!t#$5y!yo,!xy&!$&De5yO2S8hQ5bQ8h!#y6B!tW'Q5yO3!#yA&!s+$9Q7ZQ5y!#[L3?!%=E$S8iO2Q7^Q5yQ8i!u4J!#Y^X!zo$h!#6cHhQ4[!#?\/1!#fB$8j!#8Z+!v&<!$@z&5y!$@o%y!%C],:O1S8kO2S8lO2O2!vJ1!#?#M8UQ2;!z{%?!#?#>|!#Q:B}!z<072Q7<!y[g8Z!w6$9!yPC3\Q2LQ5Q!v%3Q3\!#@$%71O2!s1'0!#8i772!u:15Q7;!#R;83]Q73O2S8m!#@&-Y!#?R-n!#6L^!#QgcaQ!#QL$o!s-&pQ7d!#>o&7O2!z|H!sU&9O2!wI$o!#@Mon!t,&73!#Hn$qQ7dQ5f!#Q8Hg!#Q&,!so'5X!so%r!#@`KS8sQ!#Pn10!#Pf%t!$V538t!#@q,8m!#QC$!#NT$u!#Ng+u!s9&v!x{+!#9w-w!#@w%fJ!#Gj1!#@e37T!v7$!#@e17T!u\%!zz85!zz17Q7:!#8L0YQ4FQ5ZQ5Zf6!#8L&ZQ!#8L+Z!#8LwZO2S8xQ5bQ8x!#8LIZQ5Z!#8L7ZQ7\!#84%Z!#@=+!#84}x!#84HxQ4[Q!#l:'!#7yGZ!#7y%Z!#jg%!#7f4S8y!#OjJ!#7H$!#sq&!y:%!#OwA76!#7vA77!yf1!#yx'!w<K!#x-Vo!#x-1!y@B!$@n&3]O3Q!#wi&!vh1S8z!#QX278!#ce<79O4eg02V^S8{!uq%O2O6!s$Ag02W?S8|!sp0!#}r%cQ7HO3O4S8}eQ8}g02XLS8~!sB$!tI-7o!&bC$6:!w0$!s/%!#~_&!$#7'!$$0+!$$h'!$%;'!$%`'!$&''!$&V'!$&~'!$'Q'!$+Y%Q!$,%+!$,\'!$-+'c!x_'!$2G-!$2Q,90!s3/1f0O4Q!uz/7oQ91O4S92eQ92g02Y`S9!&z;+!$8G$2DO2S94Q!&|/$T!sD3FO2S95!&i9296!sQ6>O2S97Q5]O3S98Q4BO2S99!$:6$_Q93Q96Q99p+03^!s4$8Q4Bf7Q1FO4O4!$iL$!sx%94Q1H!#sq+a!#sq-9:!#sq$9;O1!u#/!tr$Q7RQ9:Q6FQ6_O1S9<O2!sL27!sL+g02Z;Q6rQ6bQ2@O1O2S9=!sV&4B!#81$S9>eQ9>eg02[IS9?Q9:!ub&WQ2_!#tw$\WS9@O2S9A!$t\%9@Q1EQ6aO4Q2WQ!s=0LQ9<!s=6MQ9=!&gb$9A!x['S9BO3S9CeQ9CQ9!u9$3kQ3qp!%aE6!s%~!s%H26O1!s$~1S9DO1S9EO2S9!zO$!$?E$!#7q&2AO2S9HQ3qQ2AQ!sM%IO2S9J!sM&4:!vX$!$<[%4GO2S9KO2S9L!sn'vQ3q!#T6+!si%MO2S9N!t80!$qn-9OQ!$qn/!w[%9!$g}$9PO2S9QO2S9R!sh1!$qc,9SQ!$qc/!s[%TO2S9U!|M&VO2S9WO2S9XO2S9YO2S9ZQ93Q3kQ9!#{@zeQ7tO7S9[!#U]+e!#]2G?S9\!#zs+8Qf!u\$]Q7i!#zs59^f0Q3o!#eW&_!#\d1!uQytQ8OO7S9_!uQ+!#;U@a!$Sg+!y'%`!#Xu&9a!v1Kb!v1+f1Q8SO2S9c!$'H$!sy%d!v;7ef0Q3k!v;:O4Q93Q9JQ9Y!s/$HQ9I!vOy!#BT@2!#vj09f!yO&g!v|Jn!#K8/S9h!vqKi!y|,3\Q4wf0O2S9j!z-%!%pG$]Q8uO2S9l!v|7mf0Q3i!#cy$+01c!z:~!z:/!z&C!#_n/9nO7S9o!viJfQ4[Q!z\+!vfKp!zY/3\f0!#`J$9qO2S9rQ3qQ8u!zd$!vc7sf0!wD%!$ch$2S9t!vp;!zo&LQ9XQ93Q4:Q9K!#FD%9\Q!~h$4<!$[W'!&A5$!wX~!wXP!$#M%;!#Ta'!#T+,!#3CFZ!wZRu!wZ4!tJ$2!#39$4G!wS9vf0Q4:!va>!wI&NQ9WQ93Q3vQ9M!wI23z!#es/K!#78~!#78-cO7S9w!vs+!#6XLx!#6X/eO2S9yQ!#6N8zf0Q3v!uV?!v?&RQ9V!s/$OQ9Q!ujcu!#<0U{!t=&7w!#;~9|!$7s2O!wo~!wo/!$@p/!#;~LP!|H,!uyJ}!xF/7h!{b'9P!{b9~f0Q4q!v/=!xH&U!{R$3Q9SQ9T!{a'{Q!vn%!$6[-N!vn7Q9}Q!t8%t!sQ=O4!#L='!#LC,!#D&%g02]eS:0!#LE%b!#LE-:1Q6]O2S:!~G%Q:2Q9E!~T$!#Dk-:0Q:1Q6^O2S:!%2%%:3!sO>_O2S:4!sO&4Q4G!sO;`O2S:5!sO&5!sx>eO2S:6!sO&6!xJ%!sO8iO2S:!%2k%:7!sO'!#Mo&!#Mu%:8eQ:8eg02^oS:9Q:1!#Mp%4JQ1hO2S::Q2a!$j<%6]Q9EO4S:;Q2WQ!s@0^!s@&<!s@4_Q4GO4S:=!s@4`!sZ&>!s@4eQ9PO4S:?!s@4i!s@&@Q2YQ::O1S:A!#T@/:BO2S:CeQ:C!yL%eQ4BeS:Dg02`>S:E!xj&c!xj0FQ:AO2S:GeQ:GQ93g02aMS:H!#Wt,!s\$d!s\0IQ2ag02b[S:JQ2UQ6qQ2[O4S:KO4S:LQ1TQ!si/!sV$Q!sQ&s!sQ&MO4S:N!sQ@x!sQ&OO4S:P!sQ?74!sQ&QO4S:R!s|@nQ6rQ5Q!$]<$:SQ4_O4S:TO4S:U!s_E!#R^%!&0y$:VQ5QO3S:W!sl&XO4S:Y!slH6oO1S:ZQ:VO3S:[!sg&\O4S:]!sgE8kQ:ZO3S:^!s_&!s'$`!uoFIQ8kO3S:a!s_&bO4S:c!uoI9O1S:dQ5IO3S:e!sg&fO4S:g!sgE2;Q:dO3S:h!s_&iO4S:j!s_E3]Q2;O3S:k!s_&lO4S:m!#Q]$:nO2S:oO2S:pO2S:qO2S:rO2S:sO2S:tO2S:uO2S:vO2S:wO2Q93!#e]&RO2S:xQ3\Q7!%B$$S:y!#:`a!#Qo,!#h1F:!#:<P:z!tg&9]!#K/&C!#:67:{!#B24MO3S:|!#=Dm!#An,!#Nj@6Q7d!#j@,!ubJ!#<x&9yQ3\Q8@!wh$!ub7~!#B>4MO3S;0!#;e2!#8v&!#jT$:I!#`]$;!$C7%;2!#r$';!$Cw$!#kd%eg02cgS;3!sY$qO2eQ2Up-0Q4g!zf&:KO3S;4g02e2S;5!{304b!sK06O4Q!sp%;6O2n010!s#$20101eQ:LeQ93Q:NQ:w!#yr/!$-b'5\!zh%;7!#yc';8!#T8%;7!#>n&iQ!#Pv2eO3S;9!v0/S;:!xoc!#P0Jg!xo0S;;!xrJ;<!xr'r!xr$v!ur&=!xu6;>f0Q!#Om,!ug$?!xq2!#vi&!xy6rO2S;@!$Gd$;AO2S;B!x|'@Q2@!x|&S;CO2e!x0&6s!xz7!z:$DQ!xu<!sF$E!xu,E!xu6N!xu%PQ:v!$9T1!$4Z'W!t^&F!xv,G!#`+%;F!#Mt2!#^%'a!#Dc0S;H!xrc!#]eI!$?E$!~cS;I!xo'c!uk$]!~c;;J!#]K/aO3S;K!xk2!$7B1!xq5uO2S;L!xq&M!~l,L!$>d$!~l&!xk'x!xk7OO3S;N!xk=!sF$O!xk,O!xk6P!xk%RQ:u!#:K,YO2S;PQ!$#f%!xi$!#P2%Q!#}@_!#:$%r!#}5B;P!#}&1!tJf!$'~$!y'+!tJ=Q!#{h14S;R!x07!$p?';SQ5XO2S;T!x5,S!$&4$!x5174!x57QO3S;U!x5=!sF$V!x5,V!x56R!x5%UQ:tQ!#pT%!t|'2A!#9i%WO2Q;7O2S;X!sG&!#Eo$2S;YQ!%j-%2f<S;Z!tW,1HQ;WO1S;[!#}{$4_O3S;\O2S;]!w[&!#T'n9fQ9nO7S;^!#VO+!$&2[!$1+%fQ89O3S;_!#8`'`Q;;!$1&E;!%js$TQ9jQ9qO2S;b!vw08u!vw&cO2S;dQ;=!$0T1;e!$JM&+01eO2S;f!#3+-Q93Q;YQ;\!{Dh9!ui$e!{DDY!$$D1;gg02g<S;h!xd,;WQ4!#q'b!#j;,;`!#7$J!#if&9kQ;!#]u6;jQ!#?>0!#?;~!#?;-!ya$;_Q4\O3S;k!#9UWl!#?F/3TQ;cQ2;!#3'%!uc7mQ!#?:0!y>&4Cg02hQS;nQ2!%D|%!%ox$\!$,}'2;O2S;o!%Ai+;nQ3UQ3\g02hk!s]+!%HD,!%oyj5oQ7d!%oqE;o!%Au2S;p!%o:+;WQ4iO2S;!%lc$i!vM$WQ7[O2S;rO2O2S;sp+02Gf1g02iMS;t!sa-hQ1<f1O2S;uO2S;vQ3qQ;uQ;rO2S;w!#Zh$!s<+!t%%2;!#ZK%;xg02j4S;yQ;vQ;w!sO31hf0!xA$3Q2;O1S;zO2S;{O2g02j]S;|Q;vO1Q4IQ1!%w9$q!sY/!s4$!wX$|Q3q!%vK$O1i2A1y!sH$A!sN%S;}!u#$u!$Mt%!u>%~Q;rQ;{g02k;S<!#aq$!s%13T!t;/!s19!sJ$Q1h!t%%g02k!%y4%g02lDQ3T!td&4O2i2B1m!s]$Bi2C1n!s1$CS<1Q;W!w/$!tk%WO2Q7[Q;zg02lh!z1&!t_&UQ3U!tW:4J!%Rm&Uf0O!%?}&3!zJ-S<2OBO<O6f0O4Q!w`$mMQ3WO1S<!#@;&3XO2S<4g02n2S<5Q1MQ3gO2S<6Q!%TI%MO2S<7!sU'gO!%M2&3h!}--000S<8!sK&!sY%9Q4Bg02nZS<:!s}%f1O3pB0000i2D2Ha!u#$DS<;Q!sS$!t1'!s~/!sF$<Q!tg%2@O2S<=Q!t\+2@!t\+!~d0!t\$>!s|&!tL%2@!tL,!tF'?!tF0!#3N1DS<!$9r$!#5p4!$avD!#<eV;_Q7dQ81!~Z+!#:O?1Q4[Q;k!#ss4!#}9Wo!tIT8p!tI+S<A!#7kG!vm'!#>D%TQ5!$sG%<Bf1!#l+&3TQ<B!#7$$<C!#g]&3\Q8<f!#u4%2Q8=O2O2S<D!#8E3@f0!#4m%8O2!$HQ$6O3S<E!#6'$i2E7__sat7!#Mq$Ei2F!s7&!#6E$Fi2G!s7&!u<%Gi2H!s7&!uG%Hi2I4cstr!s4$Ii2J3Hx!#72$JS<!#OH&!%~g%O8!#lL2!#Q[%!um%GO2Q;C!#6N%!#Ds%Q!#Dn1<GO1g02o>S<HQ2?Q2!sc%O1S<I!#E$%!#GJ%!#G#0:SO4!#GS4TO3S<J!#GS<!sF$K!#GS'<K!#GS5U!#GS$YQ:s!#GS5:VO2S<L!#<?$;W!%2]&<M!sO&!#e^$2S<N!uf:LO1S<O!#GV,<PO2S<Q!#GV^!#G7p!#t_$!u_%RO3S<S!#GB&<T!~AG!$J_,!#GlC<U!s^$!#Ga3!tL%!s'$W!w0$c!w0&!#Gi/<XQ!#G[4<NQ<P!#G[f<RQ!$ZPG<N!#G[1<YQ!#GV-<L!#GVo<T!#E%I<Z!#GV+<W!#Dq5<[!#GV~!#GVB<S!#GV$<\!#GVV<]!#GV2<V!#GV?<^!#GV2!#E$-<L!#E$$<_!#E$+<L!#E$$<`!~A%a!#E$%Q!#D{'<L!#BY$<b!#D2%<`O2S<c!#5I$!s<+!sr%!#Dq'<dQ;yQ<bQ<c!sJ3;zO2S<eO2Q;|Q<bO!#DW>!#D2';~Q<`Q<eQ!#Cz^<1Q<L!u}$L!wc$L!#C;&Q!#BC/<dQ<3Q<4Q<6Q<8Q<;Q<<Q<=Q<>Q<?Q!#?8~!#?85<S!#=mS<\!#?84!#=u]!#4U$f!#=u0f!#=u%gO2O2Q!#=\6Q!#=G&!s+$!s2%F!s+$G!s+$H!s+$I!s+$JS<h!#<dI!t\%i!#::$<G!#60%!zI$!#:+:iO1Q!#<g$5Q!sf$O1S<j!#<g?W!#<g6XO3S<k!#<g<!sF$l!#<g+l!#<g5Y!#<g$]Q:r!#<g6ZO2S<m!uS&L!#<g'n!#<g&Z!uv&o!ua:mO1S<p!#<g-qO2S<r!#<g~!#<gW!u_$sO3S<t!#<g'u!{pG!#<gOvQ!#<g8!tL$wO2S<x!w0$V!#<g7y!#<g6oQ<q!#<ggsQ7dQ<R!#<gCo!#<g2z!#<g0m!#<gpu!#::J{!#<g,x!#:&6|!#<g~!#<gCt!#<g%}!#<gW~!#<g3w!#<g?=0!#<g?m!#<g$=1!#<g,m!#<g$=!#;v$=3!#<g4m!#<g$=4!#<,%=!sO$5!#5D$!s<+!sr%!#<g'=6Q;yQ=4Q=5!sJ3;zO2S=7!#<g$=4O!#<gJ=2Q=7!#<gc!zi%!#<g$m!#<g8=6!#<g~!#<gRt!#<gT}!#<gpZO2S=8!#<g/=8!#<g$=9!#<gi=:!#<gJ!t\$;!#::%i!#<g-!#:+9=;!#<g':V!sf$O1S=<!#<g?[!#<g6\O3S==!#<g<!sF$>!#<g'=>!#<g5]!#<g$`Q:q!#<g58kO2S=?!uS&m!#<g&=!&n|$\!$7f%2S=A!ua:?O1S=B!#<g,=CO2S=D!#<g~!#<gV!u_%EO3S=F!#<g&=G!{pG!#<gN=HQ!#<g7!tL%IO2S=J!w0$w!#<g6=K!#<g5=AQ=C!#<gf=EQ7dQ<!&-\C=A!#<g1=L!#<g/=?!#<go=G!#::I=M!#<g+=J!#:&6N!#<g~!#<gB=F!#<g$=O!#<gV=P!#<g2=I!#<g@Q!#<g>=?!#<g%R!#<g+=?!#<g%S!~A%T!#<g3=?!#<g%U!#<g&SO2S=V!#<g%U!#<C+=?!#<g,WQ;yQ=UQ=V!sJ3!#<g$X!#<g%UO!#<gKSQ=X!#<gb=?!u}$L!wc$?!#<g9W!#<g~!#<gQ=F!#<gS=O!#<go!#4U$Y!#<g0Y!#<g%Z!#<gj[!#<gI!t\%\!#::$=;!#<g,!#:+;\!#<g+Z!sf$O1S=]!#<g?^!#<g6_O3S=^!#<g<!sF$_!#<g+_!#<g5`!#<g$cQ:p!$0f6IO2S=`!uS&?!#<g'!'h4$\!$Ln%2S=b!ua:`O1S=c!#<g-dO2S=e!#<g~!#<gV!u_%fO3S=!&Oh&S=h!{pG!#<gOiQ!#<g7!tL%jO2S=k!w0$I!#<g7l!#<g6bQ=d!#<ggfQ7dQ=E!#<gCb!#<g2m!#<g0`!#<gp!$sQJ=n!#<g,k!#:&6o!#<g~!#<gCg!#<g%p!#<gWq!#<g3j!#<g@r!#<g?`!#<g%s!#<g,`!#<g%t!~A%u!#<g4`!#<g%!$,E&=tO2S=!$-+%=!$,[,=`!#<g,xQ;yQ=vQ=w!sJ3!#<g$y!#<g%!$,j@!#<g/tQ=y!#<gc`!u}$!#<g$`!#<g9x!#<g~!#<gRg!#<gTp!#<go!#4U$z!#<g0z!#<g%{!#<gj|!#}wJ!t\$}!#::%\!#<g-!#:+:}!#<g'8k!sf$O1S=~!#<g?a!#<g6bO3S>0!#<g<!sF$1!#<g'>1!#<g5c!#<g$gQ:o!#h96dO2S>!$Y:%=`!#<g&>!sO'!$an$2S>4!ua9>2O1S>5!#<g,>6O2S>7!#h9~!#h9W!u_$8O3S>!#{+&S>:!{pG!#<gN>;Q!#h98!tL$<O2S>=!w0$j!#<g6>>!#<g5>4Q>6!#<gf>8Q7dQ=f!#<gB>4!#<g1>?!#<g/>2!#<go>:!#::I>@!#<g+>!$\:6>A!#<g~!#<gB>9!#<g$>B!#<gV>C!#<g2><!#<g?>D!#<g>>2!#<g$>E!#<g+>2!#<g$>F!~A%G!#<g3>2!#<g$>H!#<,%>FO2S>I!#5D$!s<+!sr%!#<g'>JQ;yQ>HQ>I!sJ3;zO2S>K!#<g$>HO!#<gJ>FQ>K!#<gb>2!u}$L!wc$2!#<g8>J!#<g~!#<gQ>9!#<gS>B!#<go!#4U$L!#<g/>!$'U$S>M!#<gi>N!#h9J!t\$O!#::%}!#<g,!#:+;O!#}z+I!sf$O1S>P!#<g?e!#<g6fO3S>Q!#<g<!sF$R!#<g+R!#<g5g!#<g$jQ:n!#<g5!vr%S!uS%>!$]v&S>!u|'!$vv$2S>U!ua:SO1S>V!#<g-WO2S>X!#<g~!#<gQ\O3S>Y!#<\'Z!{eG!#<\O[Q!#<\7!vz%\O2S>]!v}$<!#<\7^!#<\6UQ>W!#<\f4\Q7dQ>8!#<\CU!#<\2_!#<\0S!#<\pZ!#:/J`!#<\,]!#9w6a!#<\~!#<\CY!yu&b!#<\Wc!#<\3\!#<\@d!#<\?S!#<\%e!#<\,S!#<\%f!~6%g!#<\4S!#<\%h!#<\&fO2S>i!#59%h!#<8,S!#<\,jQ;yQ>hQ>i!sJ3!#<\$k!#<\%!v\$!#<\HfQ>k!#<\cS!u}$!#<\$S!#<\9j!#<\~!#<\RY!#<\Tb!#<\o!#4U$l!#<\0!'SH%>m!#<\jn!#<\I!tE%o!#:/%O!#<\-!#9y:o!#h-+d!z`%1S>p!#<\?h!#<\6iO3S>q!#<\<!sF$r!#<\+r!#<\5j!#<\$mQ4B!%&a2!$|l'>S!uL$S>s!$VJ'!%3l$2S>t!uZ8f0!uY+2;!&1h%S>u!uY-!vt$4S>v!#=z%9HQ>sO2S>w!vY$!s}72!#~_->xO2S>y!#=L~WQ9h!{rG!%'q+>z!#<lF{Q!#<l'9l!v~$!%-d%>|!#<Y2}!#<Y6tQ>x!#<Yf!#?]$!$jHD>t!#<Y2~!#<Y/2AQ4FQ!%0-n>z!#:/I?0!#:/+>|!#9w5?1!#9w>2A!#9w$?2!#9w+2A!#9w$?!ze$S?4!#9w32A!#9w$?5!#9=%?3O2S?6!|'%!s<+>!#{h$?7Q;yQ?5Q?6!sB,!t6%;zO2S?8!#9o$?5O!#9oJ?3Q?8!#9ob2A!uu$L!~Q%!#9o8?7!#9o~!#9oQ5f!#9oTY!#9oi5h!#9d+>l!#9Yi?9!#9Y7!%6t,1TQ!%6V$>o!#9N-!#6r8Q;AO1Q!#6c/!#9>4k!#9>6lO3S?:!#9><!sF$;!#9>'?;!#9>5me!%SW1!s$/g02o^S?<!t-0!%PO$!t1$O2S?=Q:KQ2WQ?=Q:M!s/'O!s/'Q!s/'T!s/'X!s/'\!s/'_!s/'b!s/'f!s/'i!s/'lQ2YQ?=!%}@:O3S?>O4S??eQ??g030mS?@p,2fxQ1Ug032?S?A!'/_+6iO1S?BO1O1S?C!uI$UQ2[!s/[YQ2U!ti3S?DQ2WQ1rQ9@O1Q7qQ9@Q6fO2S?E!s?6jO2S?F!s?6uO2S?G!s?6aO2S?H!s?6|O2!s<576O2Q2Y!s<'O1O3S?I!t}/JQ9BQ:BQ?>p+03eQ6=Q6>!%Rl$Q1{!'9v-g033NS?KQ6bQ1~O1S?LQ2W!tJ$F!'Ha%!s4+!,C}'?M!s<'r!sE,4>O1S?N!s7-?O1S?O!s7-@O1S?P!s7-AO1S?Q!s7-EO1S?R!s7'u!s@,5pO1S?S!s7'a!s/&9<!s8'bg034]Q1!,~z'?TO1S?U!sF'|!s/&78!s/'6!t+,6M!u_/6N!s40OO1S?V!s7-PO1S?W!s7-QO1S?X!s7-RO1S?Y!s7-SO1S?Z!s7-T!t10U!s40V!s40W!s40X!s40Y!s40Z!s40[!s40\!':h$!yF$3!s$ES?[!sEA\Q2Wg035;S?]g036GS?^!%RY%4FQ?Z!&'@$?]Q!s=%2;!s=$Y!s=2:d!s=$X!s=25I!s=$W!s=28k!s=$V!sk3Z!s=$S!s=3VQ!'6y$4FO1!t/3Q!sY$M!&+w$?]!v35S?_Q?BQ!%]k$!%_+'!%^s'!%^b'!%^Q'!%^@':@Q!%^I12}Q9P!tP%!s=0!%0O%!sB735!s=84>!s=9?!s=9@!s=9A!s=9E!s=9F!s=85p!s=86G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=%!%fL0!s$cS?`!t7$JQ6q!s/'s!s/'x!s/&7!t[%JQ:S!s/'W!s/'[!s/'^!s/'a!s/'e!s/'h!s/'kQ2YQ:J!~U7a!s1,bQ!#AV':JO2S?cQ!%`w$!tY%6s!v;%!s=/!'C&$!s=5q!s=&YQ?c!&9l'?dQ?!&:}&!s%%9@Q1hO2S?eQ4!t@$fQ9@O2S?gQ2aQ!s4$!s/$eQ4JQ2a!sV%!'Al,O4!&G,%6O4S?!ue$!saBuQ2;O4Q4?O4S?iQ6|!u3&!s\C3]!t:'!&<k&!sYBaQ5Q!sY+u!sYKO!sY+j!sYJ2@!sY+f!w8&g!xV,S?j!s/$9S?kQ91Q4LQ2_g037SS?lQ4P!&D0$2S?m!t+$!s9+Q!sU$O4S?nO2Q1@Q?mg038bS?oQ1UQ?AQ?CQ4_Q?DQ?Jg039iQ1{!#Bc%3V!ti$=O2Q?>O5S?pQ!&EA&8Q?nO3dQ4`g03;;S?qQ16!&jw$6f1O1Q1!&B'$6f2O1f1f0!&LL'4hf3!+9%$h!-&?$O3S?r!#L}$!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!'UK%S?sQ?r!sB&4O1!t$$!sB&g03;Y!+6o%3f0n20!#K<&12!s-%0i2K2b!#M\$Ki2L2b!'63$L!s+$CS?tQ!uM4?spB112K!s+$L!s+$CS?uf0Q1<Q1|Q1HQ1{O1S?v!&g?&{!w=%!uM$!sK%!uO$Q1<Q?vO2O3dO4i2M1!#OE$MS?wf4f3!u/&L!'Z8,Tg03<=S?x!%s-%f!%s--?yg03=HS?zQ?kO1S?{f!+M,&T!#OW%!-08$3>RS?|g03?`Q9Bg03@nO2S?}Q?!$7J$2[O3S?!'^t$!-Fc$f1O2S@0!&I8%!,0i6!ti$B7S@1!#Nb+?yQ?kO4!'\34!,2q2!sA&!'sQ$7RQ!u@$CAS@2!u@%@3O2O1g03DIS@4Q?y!sc%g03EVS@5!sK&6O3!su$!#Qq$!#Ry%2O!+h%-TQ!vY+g!vY/@7Q!vL0!us+!uj+i!uj8Q!ue/@7!ue:g!ueB@7Q!uX%Q@4Q@7!su'!uF9!'`6Ii!tB1S@8!'by>i!s@&!'`3J!'T#$@9O3S@!sZ%!'`7Bk!yY%;O!+VK]!x02i!x00<!x0=@;O3S@=!x&@<!x&/@8!wj5<!wj/<!wj;!to0j!to0>Q?{f1!to5!vA+l!vA%?!y|B>!y|:!,9q1S@@!u;+1!u;'>!u;/>!u;9!ywJm!t=3A!'g2$@BQ!yz9mO3S@!yk%!y}@!ygJo!vL%D!yg:S@E!yjH!ws+l!ws0FQ?{f3!ws51Af6!tG%GQ!tJ4!wp2!s~%m!s~0H!y}0A!wh+!&Wn&@H!wh/H!wh;!tc47!tc%I!v;%40!s5%J!toGn!to0K!yt:n!x]3L!u2+!&YF&@K!u2/K!u27!yrI41!t;3M!yr&N!yr94!sC$O!yrk4!-C;$@P!yr<Q!yrH!wj29!s|%R!t3&!#<C%S!wjF41!wj0T!y[0M!wO+8!wO'T!wO/T!wO9!t572!t50U!xy94!,7e1S@V!tP+9!tP'U!tP/U!tP5!xwJ5!t93W!xw&X!xw:5O3S@Y!xwl7f!'se=@Z!xtH!w,54!w,0[!x<0W!vj+<Q!&ca,45!sZ0\!v}/\!v}7!vh3!,9}1S@]!t7+!+6Q$~O1S@^g03F_S@_Q!s%7!sf&;[g03GgS@`Q4F!#FP&!vM$6Q2R!v$&3Q<OQ!sH8<!sH,p!sH8!+DO$5!-Op%@a!sV+=B!sV?5!sV&b!sV,c!sV?8!sV&c!sV+>5!sV?<!sV&d!sV,V!sV??!sV&e!sV+1HQ8EO1S@f!s^?C!s^&g!s^,!xB$S@!#w3,!yC%!x22!yC+6!yC0iQ?L!yC+i!x3&?_!yC>7!yC3j!t7+>Q@^Q!y6C!uU67!y1D7!y1D7Q!x{C7Q!xmC7Q!x_C7Q!xQC7Q!xC,S@kQ!x>87Q!x0'S@l!w2+!#3P$ef0O1Q@h!+#]%8EQ1h!wL5!+o[1S@m!wL+?!wLZ8!wLD8!wLD8!wLD8!wLD8!wLD8!wLD8!wL0n!$2S&!sO8!wP+o!wP-0124f0Q2A!#{u%!|b%!{Q6kQ2BQ!x3-Q?tQ!#UF&20Q@^!#U>&~!#U>120!#U>'@^O!#U>$!#U9%@p!#>W&!-fF$~Q!+Re%<!sm$dO3Q@^O3S@qQ!+G`$@^!sT$!y;3!,H@1S@r!u6+Af0!y:W:!y:D:!y:D:!y:D:!y:D:!y:D:!y:D:!y:0s!x6$!sK7!y6+t!y61;f1Q20f0!y5+!w@-9!w@3u!w@+@!y,$!wAU9!wAD9!wAD9!wAD9!wAD9!wAD9!wAD9!wA0v!wA99!wA-wO3S@x!wD'+044Q1Sg03HdS@y!+Cg]!s['2dsQ;W!tS6;!w<&S@zO2S@{f0!$=kG!$32E!&0@'!$2N@Q1h!$2B$Q<BO2!$2-$!+O41!s+$=S@|Q3\!+j5+QO2S@}Q;WO2eS@~Q5[Q4J!uU$J!$F+%;W!%yQ'SA!sy&!#Es$CSA1!u^e!&+7$!'~^I!u^&<Cf0!u]@Q3\Q;r!t{&eSA2Q3VQ1sQ@{O2g03J:SA3Q4FQ@zO2O6OC!-tjN!}81{O3SA4QA4!+=N$<Q!z$`!~<B<!~<-SA5!zP%<L!sP9!~D$SA6O2SA7!zPm!%oN'!zPLf!zPAA8Q3\Q@}Q<L!wr$9!zC6<L!zC-:!zC2;!uQe!%j|$!zCRg!zCF<`!zC,<!zC&A7O2Q!z>%A6!z>XQA5Q<OQA7O3SA=QA=!z;k!z>B=!#5>&A>O2SA?O3SA@!#9]8=!#9],SAA!zi&m!sP8!#9e$SABO2SAC!zint!ziR=8!ziBD!zi'm!x@$E!zi7m!zi-F!zi2G!zif}!ziU=9!ziF=2!zi,H!zi'C!zi,B!ziZAQ<pQACO3SAIQAI!zin!zlB>!#6+/J!zf9>!#6#'KO2SALO3SAM!#AN8>!#AN,SAN!{9%=?!sP9b!s{%OO2SAP!{9m!%Sz'!{9LY!{9BQ!{9&=?!xh$R!{96=?!{9-S!{92T!uQe!%OP$!{9RZ!{9GS!{9,U!{9'P!{9,O!{9ZNQ=BQAPO3SAVQAV!{9q!{<B?!#7&'WO2SAXO3SAY!{B9?!#7&/Z!{<9?!#6}'[O2SA\O3SA]!#Im8?!#Im,SA^!{g&`!sP9c!s{%_O2SA`!{gng!{gSz!{gBa!{g'`!y>$b!{g7`!{g-c!{g2d!{gfp!{gV{!{gGt!{g,e!{g'`!{g,_!{gZ^Q=cQA`O3SAfQAf!{gt!{jB@!#8$/g!{d9@!#8$'hO2SAiO3SAj!{j9@!#8$/k!{d9@!#7{'lO2SAmO3SAn!#R\8@!#R\,SAo!|7%>2!sP9d!s{%pO2SAq!|7m>9!|7R>L!|7Br!|7&>2!yf$s!|76>2!|7-t!|72u!uQe!%5x$!|7Q>M!|7F>F!|7,v!|7'q!|7,p!|7ZoQ>5QAqO3SAwQAw!|7w!|:BA!#[XCA!#8u/x!|19A!#8u'yO2SAzO3SA{!|79A!#8u/|!|19A!#8p'}O2SA~O3SB0!#[p8A!#[p,SB1!|\&S!sP9e!s{$B!s'$3!|\nY!|\Sl!|\AB4!|\'SO2eSB5!|\7S!|\,B6!|\1B7!|\fb!|\Vm!|\Gf!|\+B8!|\&B3!|\+B2!|\YB1Q>VQB3O3SB9QB9!|\z!|_BB!|_DB!#e9CB!#9g-B:!|V9B!#9g&B;O2SB<O3SB=!|\9B!#9g-B>!|V9B!#9b&B?O2SB@O3SBA!#eQ8B!#eQ-BB!}%%2A!sP9g!s{%CO2SBD!}%m5f!}%R5h!}%BE!}%&2A!zX$F!}%62A!}%-G!}%2H!}%fY!}%Vl!}%F?3!}%,I!}%'D!}%,C!}%ZBQ2BQBDO3SBJQBJ!}%&g03KPSBK!$0PF!-m_1SBL!$D6=4!-mbG!$0JIGf!x5$M!$CxYfJQBK!uO>D!$G{9KQ!/]r+BN!u`<D!u`/!$7I'KQ2<O2SBO!/[3-BP!sJ3>O2SBQQ2BO3SBR!sD3!/ZP'BS!sA3!/ZB5BT!sK3IO2SBUQ@9!tq%!sA/MO2SBVQ2PO3SBW!sD3!/Y&,BX!w^4y!w^&Ff!,+iT!#7M7!#7PAC!t_$SBYO2SBZO2SB[O3SB\!#7\8C!#JN&B]O2SB^O3SB_!#7e8C!#AC&B`O2SB!ue$b!#7k8C!#7k'cO2SBdO3SBe!#7k8C!#AI&BfO2SBgO3SBh!#7q8C!#7q'iO2SBjO3SBk!#7q8C!#AJ'lO2SBmO3SBn!#vJ8C!#7r'oO2SBpO3SB!&4Z$!{a3C!{a:JQ20QBq!$25'!/fSOQBqQBq!#3h%SBr!|@-QBq!tE$O3SB!/?h$4QBq!,^L&SBt!zG0J!|R&u!|R0v!sJ3!|R$w!|R&x!sD3DO2SBy!|U&z!sD3FO2SB{!|X4|!sN3!|X$}!|X$SB~!sD3MO2SC0!|[%C1!sD3RO2SC!|^+C3!|^31AfLf1O2SC4!x/&E!|g5SC5Q2^Q!/`,&QBqO3SC6O2SC7O2SC8O2SC9O2SC:O2SC;O2SC<O2SC=O2SC>O2SC?O2SC@O2f9Q93QBrQC@f0!s1$sQC?Q93!,3G$QBq!'$C%BZO5Q1T!s=,!&`&$B]O5SCA!s@1m!s@$`O5SCB!s@0!&54$BcO5SCC!s@1!zw$BfO5SCD!s@0!%b>$BiO5SCE!s@1S!s@$lO5SCF!s=,!%7^$BoO5SCGO2SCHO2SCIO2SCJO2SCKO2SCLO2g03KjSCM!s]$n!u]+Q2AQBpQ!s>&k!s>,>SQBm!s>'h!s>-2QBj!s>'e!s>,=`QBg!s>'b!s>-?QBd!s>'_!s>,<mQBa!s>'\!s>-LQB^g03M>SCN!#5q&W!sF,!#}Dd_Q5b!$#|N1@Q1hQ<BQ<B!zW$!#B|;CO!tl&;iQ;j!'Eb/2DO3SCP!sU1!&l9&;lQ;m!'CP/!sU%R!#AX2;r!%?I$CSeSCTO8QCQQC!#i4&<ZQ<[Q!t23U!#DP2A!,fJ$!#D?%C!,$m&<]Q<^Q!tA5<!%o|$SCWeSCX!#Bt&^O2SCY!#Bw&]O2SCZO6SC[!t<0!+=3$;rQ<LO2SC\!tM&;W!#;Z'CSC!'7fH!+AnV!$&u$!#~',!#|,D!y++!y-G!uU%<CQ<f!&Fr%gQ<B!uR%!#Fg<4vQ!v$%<`!v$&eSC^QCYQCZO6O=!xB1{Q<|!xB4_!xB4F!xB0!+X0&<~Q=0!xB6=!'IN%CaeSCb!xB'aO2SCc!xB'`O2SCdO6SCe!xB:mO2SCf!tM&!xB1g!xB~!xB$t!xBI}!xB]=8!%eP%9!xBJf!vx&!xB+hQCcQCd!xB4=MQ=N!xB4i!xB4S!xB0j!sd'PQ=Q!xB7!%OD%CkeSCl!xB'dO2SCm!xB'cO2SCnO6SCo!xB9=?O2SCp!tM&!xB1q!xB~!#xe1!#vgD!xBZY!xB&Z!xBJp!vx&!xB+rQCmQCn!xB5nQ=o!xB4!#h,3Ac!xB0t!sd'qQ=r!xB7t!xB&ueSC!#fQ&BgO2SCw!xB'fO2SCxO6SCy!xB:!~$$z!tM&!xB1{!xB~!xB$g!xBIp!xB^z!xB&{!xBJz!vx&!xB+|QCwQCx!xB4>@Q>A!xB4}!xB4t!xB0~!sd'CQ>D!xB6>!#7Q$SD0eSD1!xB'jO2SD!#X7'iO2SD3O6SD4!xB9>2O2SD5!tM&!xB0D6!xB~!#qK1!#oMD!xBY>!'/\%>M!xBI!v$%>!#9|&eSD7QD2QD3!xB5`Q>a!xB3D8!xB3B6!xB/D!'UN&>cQ>d!xB7f!xB&:eSD;!xB'mO2SD<!xB'lO2SD=O6SD>!xB:SO2SD?!tM&!xB1@!xB~!xB$Y!xBIb!xB^l!xB&m!xBJ?!vx&!xB+AQD<QD=!xB49iQ9m!xB4B!xB4G!xB0!&^E&?0Q?1!xB6?!-1&$SDDeSDE!xB'pO2SDF!xB'oO2SDGO6SDH!xB92AO2SDI!tM&!xB1J!xB~!#hJ1!#fLD!xBY5h!xB&l!xBJI!vx&!xB+KQDFQDG!xB$93QCAQCL!#Oz&n!#Sz'!#QZ2!s>+!#QZ1!s>,!#QZ0!s>+!#QZ1!s>,!#QZ0!s>+!#QZ%NQB\!'-s&!s>$!x$G!#Ep@SQ5b!$JfN!#Q:%fQ<f!#Q:@DLQCUQCXO8!s-%QC_Q!#I97<`!#I9$DMQ!#I9$<L!z]/N!z]|!#N$$!#I9O!vG+!z]Ng!#I9/f!z]G!v$$=2!v$&eSDO!#I9-!vl%iQ!#Gc7<`!#Gc$DP!vl$S!vl2Q!vl~!#GcS!vlZ!#Gc,!vlH!v$$=S!vl,R!#Gc-!vl%sQ!#F57<`!#F5$DS!vl$c!vl2T!vl~!vl$!#F5N!vlZ!#F5,!vlH!v$$=t!vl,U!#F5-!vl%}Q!#D_7<`!#D_%V!vl$t!vl2W!vl~!#D_S!vlY!#D_-!vlH!v$$>F!vl,X!#D_-!vl$D8Q!#C17<`!#C1%YQ!#C1$!vl1Z!vl~!vl$!#C1N!vlZ!#C1,!vlH!v$$>f!vl,[!#C1-!vl%BQ!#A[7<`!#A[%\!vl$G!vl2]!vl~!#A[S!vlY!#A[-!vlH!v$$?3!vl,^!#A[1BQCK!#A[,!#n=%!#A[3!s>'!#A[2!s>+!#A[1!s>'!#A[2!s>+!#A[$NQB_!'3O&!s>$!#ACdtQ5b!$]@N!#AC$=8Q=8!#ACA_QC_QCbO8!s-%!#=U;=2!#=U%`Q!#=U%m!zE/a!zE}}!#=UTt!zET=9!#=U-=8!zEG!v$$=!v$'eSDb!#=U-!vl%!#=U9=2!#=U%cQ!#=U%!vl0d!vl~!vl$!#=UO!vlY!#=U+!vlI!v$$=t!vl,e!#=U-!vl%!#=U9=2!#=U%!#k2$t!vl2g!vl~!#=UT!vlX!#=U,!vlI!v$$>F!vl,h!#=U-!vl$!#=U:=2!#=U%iQ!#=U%!vl0j!vl~!vl$!#=UO!vlY!#=U+!vlI!v$$>f!vl,k!#=U-!vl%!#=U9=2!#=U%lQ!#=U%!vl0m!vl~!#=UT!vlX!#=U,!vlI!v$$?3!vl,n!#=U1CQCJ!#=U+!$+R&!#=U2!s>+!#=U1!s>,!#=U0!s>+!#=U%NQBb!'3}&!s>$!#==c=FQ5b!$kDN!#==%YQ=Y!#==AoQCiQClO8!s-%!#9O<S!#9O%!#tQ$cQ=?!z,/!#tQ|!#<h$!#9OO!vG+!z,NZ!#9O/Y!z,G!#tQ$t!v$&eSDr!#9O-!vl%!#9O:S!#9O%s!vl$t!vl2t!vl~!#9OS!vlY!#9O-!vlH!v$$>F!vl,u!#9O-!vl$!#9O;S!#9O%!s4$B6!vl2w!vl~!vl$!#9ON!vlZ!#9O,!vlH!s_$>f!vl,x!#9O-!vl%!#9O:S!#9O%y!vl$G!vl2z!vl~!#9OS!vlY!#9O-!vlH!v$$?3!vl,{!#9O1DQCI!#9O,!$>a%!#9O3!s>'!#9O2!s>+!#9O$NQBe!'0M&!s>$!#97dgQ5b!$tlN!#97%zQ=z!#97A|QCsQCvO8!s-%!#5I<t!#5I%}!#5I&`!ym/~!ym}p!#5ITg!ymU{!#5I/z!ymG}!#5I&!v$$eSE0!#5I-!vl$!#5I;t!#5I$E1!#5I&!vl/E2!vl~!vl$!#5IO!vlY!#5I,!vlG!v$%>f!vl,3!#5I-!vl%!#5I:t!#5I$E4!#5I&!vl05!vl~!#5IT!vlX!#5I-!vlH4!#5I&!vl'6!#5I1EQCH!#5I+!$Lj&!#5I2!s>+!#5I%NQBh!'$o&!s>$!#51c>9Q5b!$yfN!#51$>LQ>L!#51@E7QC}QD1O8!s-%!}C<>F!}C&8!}C&>2!yU/9!yU|!#4\$!}CP!vG+!yUM>M!}C/>L!yUG8!}C&!v$%eSE:!}C/!vl%!}C:>F!}C&;!}C&!vl1<!vl~!}CT!vlY!}C-!vlI;!}C&!vl+=!}C2FQCG!}C-!$Vm%!}C'N!}@$S!s>,!}'eY!}'$Y!}'SlQ>l!}'B>!|u$;O8!s-%!y==f!y=&?!y='S!y=/!$6v|!$zV%!y=PY!y=Um!y=0l!y=G?!y='S!y=&A!y=-CNQBn!&hC&FQBo!xte5fQ5b!$v$N!xt%!$v'$!xtAB!xf$E!&eh$!s$,QBseQ93QBtQC>g03N`SEC!uN$7Q29!{V&ECQBk!s8&!#9m$ECQBh!s8'2QBj!s8$e!s8&!#ZU$ECQBb!s8'?QBd!s8$_!s8&!$3U$ECQB\!s8'LQB^QEC!$]~%!s;%;WQB[fk!zm01=Q1TQ!+\u13Uf1!,}c$O2Q!19&&!v0$3!{$'DQ1=Q!+]9$ff1Q!+Mn2!$:v&[O2SEE!$:v&ZO2SEFO6QCQ!tS03\QA0!$<4-EGQCTQEEQEFO6SEHO9!u'6!+@x1!u'/SEI!1;L'!$ooAF!%$A'SEJf1O4!1;r%!uk5Q1=Q<ag03P5SEK!sq6E!$hf$ELO2SEMO2SE!$bF'[f1!vI+hO2!-sq%!vK'!$ZB%QCUQC[!ub8!+,s1!ub1O!ub/!ue0EJO3SEP!$r38F!%&i'SEQ!upD=3Q!uk;!$ry$E!ur$S!tN1NO3SETQ<Of1QEKQ!v/8=:O2O5!v13!$5v$!$9\$!v19!'s=0!v11U!v12Q!u{%EQO3SEV!$th8F!%,O'SEW!v-ET!v-;!$uV%EXO2SEY!tK$T!tK$SO3SEZQ<p!v'&SQ!v9D[!v9%!v;3!#vn$!#zT$!v;9!'`i0!v;1[!v;4!v0$EWO3SE\!$wR8F!%9o'SE]!v;Eu!v;<!$x@$E^O2SE!tK%Z!tK$YO3SE`Q=B!v,&YQ!vIR|!vI'!vK3!#c|$!#gb$!vK8!'NM1!vK1a!vK4!v@$E]O3SEb!$zL8F!%39'SEc!vKD>G!vK<!${:$EdO2SEe!tK$`!tK$_O3SEfQ=c!v/&!s?&!vYZ>N!vY,!v[2!#UH%!#Y-$!v[9!'<L0!v[1g!v[4!vP$EcO3SE!$}V9F!%?y'SEi!v[Eg!v[<!$~D$EjO2SEk!tK$f!tK$eO3SElQ>5!v1&eQ!vinn!vi/!vk3!#K&$!#Nh$!vk8!',@1!vk1m!vk4!v`$EiO3SEn!%$p8F!%9c'SEo!vkD?4!vk<!%%^$EpO2SEq!tK$l!tK$kO3SErQ>V!v3&kQ!vy{?9!vy1!v{3!#Dz$!#H`$O!$|}$vQC=g03QCSEsQ1=QBu!&6G/C!&6G-Etg03QaSEuQ?\!#;`&1!%%\'fFQ2<O1SE!&[=$=!%%u+2SEwO6QB!,8k$!s?,!s2$@!/Lr&!%&J&!t|$;QEwQBOf0O6SExi2N1ApB212N!u+$xQC<Q!u#&w!u#&EtQ!tg&>!tg&2BfFQ2>O1SEy!ta&2BO2SEzO6QBx!t[&2B!tU/2B!tO,zQBQ!tO%{!tJ-zQC;!u>'!%-v%!%5H$!uB-J!sk'SE|p+04AQByfBQ2DQ4L!&\u$Q2DQ2!&Av%SE}O6!t&$|QC:!t&3F!t&2!%+b/!t4'~p+04@QB{fBQ2F!t4-F!t4,F0!t4&~QC9!v\'}!v\4I!v\&@9fFQ2IO1SF!/Gr$=Q@9O2SF2O6QB~!tu&@9!tk/@9!v\+F2QBUf0O6!vY,C1QC8!tG&C0!tG4M!yf+Q?TO1SF3fFQ2MO1SF4!tO&F3O2SF5!/Np'C0QF3O3SF!-82$=QF3!x;0P!t]+!&4`,F3Q2P!&4`&!,R}$1!s%~!s%q3f!,~68!s$~!s$%!&8#0F3!&8#'2PO!&8#-QBV!|B$F7!xg-3QC7!wh&BY!wh-!%3d%!{+&F8p+04>QC2fBQ2R!{+-R!{+-9!{+%C5QC6!%4?$fDf1g03Rkf1Q2ZQ2ZQ4`f0O5O2i2O2Hr!t,$O!s+$0SF:g03T<SF;!%4D,n!#Q0%!s;0k!#Q3%!s;0h!#Q6%!s;0e!#Q9%!s;0b!#Q<%!s;0_!#Q?%!s;0\!#QB%!s;-!#8'&WQB[g03UP!s@+O2SF<QCQQEHg03VbSF=Q2AQ2@Q2b!#QO$QEEO1Q!&08%A!&0'%F>!#P]55\!#P]'F?!#VMd!$d'%!%jAO<CQ5i!#Xh@!$fN$5\!u=$@!#RQ&O7O9!#Ot$Q!ux/<LQ3UQCYO1Q!&'`$2A!&'`%FA!ux4:!ux0B!uxe!$LH%!uxQg!uxG<`!ux'C!%--'!ux$_QCe!ux1m!ux$cO1Q!%~o$2A!%~o%FD!ux4F!ux0E!uxf}!uxU=9!uxG=2!ux'F!$aQ'!ux$iQCo!ux0=?!ux$mO1Q!%yV$2A!%yV%FG!ux4S!ux0!%Sje!$%<%!uxQZ!uxHS!ux'I!$J-'!ux$sQCy!ux1`!ux$wO1Q!%sg$2A!%sg%FJ!ux4c!ux0K!uxfp!uxV{!uxHt!ux'L!$6i'!ux$}QD4!ux0>2Q3UQD2O1Q!%mP$2A!%mP%FM!ux4t!ux0N!#j}eB!uxU>M!uxG>F!ux'O!$#R'7O9!#u1%!ux0S!ux$<O1Q!%fl$2A!%fl%FP!ux3B6!ux0Q!uxfb!uxVm!uxHf!ux'R!#tA'!ux$BQDH!ux02A!ux$FO1Q!%_c$2A!%_c%FS!ux4G!ux0T!#pqg!uxUl!uxG?3!ux'U!#m6'7O9!'O`8!s$%i2P3HDT!sj$Pi2Q4HDT!'\A$Q!s:%!s2Gi2R3Hms!s3$!$}K$M!s2%i2S4__rc!s4$S!uH$Ri2T4Hinv!s4$!,D>%n211100001012!s/$0!&`_$Mi2U3Hf!#C0$U!sSEV2H!210$V!sRC!s+$!0>p%n20!sL-123000i2W1e!u-$Wi2X4Hsok!s4$Xi2Y3Hfb!s3$Yi2Z3Hv!s3%Zi2[5Hpin!v#%[i2\4Hsc!wl%\i2]4Hsc!vz%]i2^2C!x$%^!/^[+f0O6i2_1E!tk$_f0O1Q63Q4vQ5|Q6!&s&9!/aY-!/aHF2KQ!/`MFf0Q5|Q!-^_%{Q1!/cMJ!1pi6SFVQ!%bK73cO3SFW!u'E!/c;I!1pu>SFX!ulE!s-$!/c;468f8Q5{!/bt:{O5!-[j&!-Wt,9:O3SFYQ!/^$&!-VT,!-Vf'!-Vx'!-W2'!-WD'!-WV'!-Wh'!-Wz'!-X4'!/Z[:{O1SFZO4SF[!sH'!/Xm$~Q!/ZN$:dO1SF\O4SF]Q7<O3SF^O3SF_O3SF`O3SFaO3SFbO3SF!wj$dO3SFeO3SFfO3SFgO3SFhO3SF!$1_&!//C%!-}4+PO!//H99;Q!-Uz%!,cl'Fj!-\v49:!/U,/FYQ6gQFhQ!/U$H>!zy&!/Qz,VQ7YQ7]Q!/R88!/Eh'!si+!/WN1!/3UNRQ:1!'Z]$Fk!/Me-!-bg8:1!/MQ'!z>$!-bg39:!/MK/FYQ6hQF!$bC&!/Es'!-:--!-6>2!-a4-9:!/J{$!w<;h!t91kQFf!/J{I=!w<'!sB+7yQ7zQ!/I~MM!w<\Fk!/I~D:1!/I~A9:!/I~/FYQ6lQFe!w13!-:I-M!w1Bj!w1>l!t91tQFdQ!'x:'!/IJ'8;Q!/Ac57!tF2!-pM39;!/AP-9:!,xj$Fl!,rw$F!,5d%3TQFl!,V<$Fn!s]&!/AP89:!/AP/FYQ6vQFc!/AP=!/_>%p,1SQ8JQ8KQ!/@e58PQ!/=\-^!xo`Q!xoFuO2SFo!xrAv!u^1wQFb!#5?0!uV$QO2!xi@!t8$p!xl<w!t31yQFa!xl,!/=,/!/<b'8\Q!/8808!xt2!/88AFp!,xR$!xl'!xa%Fp!/8899:!/88/FYQ6zQF`!th/!/76I!/GK%!s@,8`Q8aQ!/6<:8dQ!/3p3JO!/3phFo!/3pAFk!y3Az!v01{QF_Q!/3_'9;Q9;!/3_29:!/3_/FYQF[QF^!/3_6{Q5{!/3_+!#BX$!$5t${!-z9w{O2SFqQ5bQFq!#KYA!tW+Q5{!-z97{Q!/3G'{!/3G~!/3G&!u$-!sS?FqQ4[Q!/34P{O2Q3q!u>$!/2y`Fo!+2g%!/2y=:1QFZ!#:5AF[!yV1]!/2yi!+XS$!/2yG:d!/2y<9:QF\!/2y$9:!/2y79:QF]!u:0!/2y1!/2K'8sQ!/+T+!/it1!#5%5j!-%F$!#5%1j!/+T99:!/+T/FY!/+TA8Q!/#iN:1!/#iN:1!/#iA9:!/#i/FY!/#i-!-}k19:!-}k$!#9d979O4eQ!-}f$FY!-}fD!-ze/9:!#Jf&cQFiO3O4SFreQFrQ!-}\4:1!-}\FF]!s/'[Q!-|3/Fs!-|33:1QFsO4SFteQF!-,[$@!#{Q'3c!&%K$Fu!-|-7c!&%K$Fv!&%K2Fw!sQ6>O2SFx!-|-$Fy!-H$$Fz!-|-$aQ93QFwQFzp+03`!s4$yQ4Bf9!-|-5F!$%e&:F!#J#%{O!-{M/!t_$!sG&!-{k4Fx!sD-!-{Y3F|eQF|eQ9?Q:F!u0%9BO3SF}eQF}Q93Q9GQ!-tR-!-:|&Q9bQ9eQ!-8`3!-o04!+8B&Q9pQ9sQ!-?#3!-gqPGO!-Zl7uQ!-db5!sR2!-dbBQ!-IA6Q9xQ9zQ!-Fx3!-b;9!-\q+!#MY-QO!-\q?q!sQ=!-^'RPO!-^'KPO!-^'LQ:0Q:I!-]k$F!0iO%F~!-\H:I!-]k$G0!sO%G0!sO>_O2SG!0Po%G1!-]k:I!-]k$G2!sO&2!sx>eO2SG!-_6%G3Q!-]k9I!-]k$G!-_6%G4Q!-]k8G5eQG5eQ:9Q:IQ:BO2SG6eQG6Q:DQ!-[H'e!$42-G7!-[H$G8eQG8Q93!-T;/?yQ:KO4SG9Q!-TU1?yQ:MO4SG:!s@7OO4SG;!s@7QO4SG<!s@7TO4SG=!s@7XO4SG>!s@7\O4SG?!s@7_O4SG@!s@7bO4SGA!s@7fO4SGB!s@7iO4SGC!s@7lO4SGD!#60$GEO2SGFO2SGGO2SGHO2SGIO2SGJO2SGKO2SGLO2SGMO2SGN!-W2$:xQ!-Vt&Q:zQ!-Th6OO3SGO!|96:}Q!-R\6!sV$P!|>3!+OK,7RQ?y!#7F$GQ!#RT%!#?<%GQ!-RY/Q;3!sQ$!-RT,;4!+<F/?yQ!-R3&!s1%!+<83G9eQ93QG:QGN!#A++!-QlGgO3SG!%iF/SGS!sU&;<Q!-OZ2!sU$T!uo2!-OZ9?y!#Un$G!/Yv$SGVO2SGW!u}'U!-OZ,GX!v$-!-OZ,!-OL1?yQ!-O>&!s1%!v$5:!v$%;QGM!#PZ,!-NwF!-zt1SG!#Rx&;IQ!-Lk1cO3SGZ!u|2!-Lk??y!#Tb$G[!#Rn%!u|'[!-Lh3?y!-Lh/!-LZ1?yQ!-LL&!s1%!uy5;!uy%<QGLQ!-I;4?y!#dM,G\!#FJ%!t]'\!-I83?y!-I8/!-I&1?yQ!-Ht&!s1%!t]5<!t]%=QGKQ93Q;XQ!-Gl';aQ!-D]/gO2SG]!}=0!-D]';gQ!-C49!&;G$Q!{+1!sA'lQ;mQ!zp1!+O5%!$]~$I!$]~5!+ZV8GU!-%y$G^O2QGX!#9;$!-+n:G^O1Q!-+Y=?y!-+Y/!-+K1?yQ!-+=&!s1%!vt5=!vt%>QGJQ93Q<MQ!-'2'<UQ<XQ!vf5!-#h$!,~D<!&=j%!vf8!&=G$!vf8!,yw$I!$^C%!vfH:!~h$_!z5%G^!z,&Q!,rp=G_O1Q!,r`=?y!,r`/!,rR1?yQ!,rD&!s1%!vn5>!vn%?QGI!vJ$nQ!,q9'<vQ<y!vn7oQ<qQ!,lK<!&<>%!vn9~Q=0!vn9!,g~$I!$_&%!vnIZO2SG!,Ha%G_!vn/!,`w9G`O1Q!,`g=?y!,`g/!,`Y1?yQ!,`K&!s1%!vn5?!vn%@QGHQ93Q=@Q!,_@'=HQ=K!vn6!,[v$!,ZR<!&:j%!vn8!&:G$!vn9T!vn+[!vnJ8kO2SGa!vn&`!vn-!,N~:GaO1Q!,Nn=?y!,Nn/!,N`1?yQ!,NR&!s1%!vn5@!vn%AQGG!vJ$aQ!,MG'=iQ=l!vn7bQ=dQ!,HY<!&9>%!vn9qQ=r!vn:u!vn+|!#66JIO2SGb!vn&a!vn/!,=,9GbO1Q!,<u=?y!,<u/!,<g1?yQ!,<Y&!s1%!vn5A!vn%BQGFQ93Q>3Q!,;N'>;Q>>!vn6!,8+$!,6`<!&7j%!vn8!&7G$!vn8!,2;$I!$`A%!~NIdO2SGc!vn&b!vn-!,'4:GcO1Q!,&|=?y!,&|/!,&n1?yQ!,&`&!s1%!vn5B!vn%CQGE!vJ$TQ!,%U'>[Q>^!vn7UQ>WQ!+|r<!&6>%!vn9cQ>d!vn:g!vn+n!vnJ2;O2SGd!vn&c!vn/!+qF9GdO1Q!+q6=?y!+q6/!+q$1?yQ!+pr&!s1%!vn5C!vn%DQ!+pr-!+o`$>wQ!+o''>{Q>}!vz7tQ>xQ!+k;7!#IU'!&4;$!vb8!+i8$I!$`/%!vb6!+bO0!#IK$Gd!vW/!+bO9GV!+bO@?y!+bO/!+bA1?yQ!+b3&!s1%!vW5D!+b3>Q!+b--?yQ?>O4SGeeQGeQ!+`B+!+AU%!+_'0!+^x0!+^m0!+^b0!+^W6FZO2Q!+^2/Gf!+^2/g!+^2=Q?KQ!+]}9!+]p4!+]h'!+]`'!+]X'!+]P'!+]H4!+]@=!+]%'FZQ!+Y\AGgQ!+W,$?`Q?bQ!+JN'?gQ!+IS4?iQFZO4Q!+F`'GhQFsQ4LQ!+FK3!s@$O4SGi!$Zs$?mQ!+FF4GfQ!+F$/Gi!+F$$Q!+B9<!+2i+h!#ZP/jQ?zQGhO1SGk!+B/7Q?|Q?}QGk!{U$2[O3SG!3WZ$!+>~,j!+>~DGjQGh!+126h!&mF9!$bb&GjQ@2!tq&m!'xx&G!1Rs&@5!sA&nO!+AVH@<Q!u`0GlQ!+<'C!u/-!+<'8!tg,!+<''!t_:!$=XIk!&{_1Go!+@o>kO!&{_E!wy%!+@o%{O1SGpO3SGqQ!$=kFmf1O2SGrO!&{uX!+@o6k!zF0s!w\4!yy+GrO3SGt!ys@s!wj/Go!y[5s!wj-Gs!wj;!to&@FQGk!+@\,!t\+!v-+n!{WE@F!{W:l!{W:!+@V'F!yf/F!tz9!y^Jo!y^3u!y^?o!y^G!yHI41!yH%v!yH_?xQ@KQGk!+@:,!y/,GQ!t'4!+>@7o!y~0w!y?0!'uk+!+@1&Gw!y?/w!wC;!tZ2IQ!+;0H0!tZ0x!y7940!y7:!+?q&Gx!tr/x!tr7!y5I43!y53y!'0N>3!y5n5!''nU!y20!wF0!+?\&4!z3%z!wRG3!wR0{!y-0y!w:+!+?\&G{!w:/{!w:9!~_2[!xN:4!xN:!+?F'[!~_/[!t:5!xL?@j!x1?7!x1n9!x1c!vK0i!#<T/!+-f+!+>g07!w{0|!wZ/|!vF7!st%!+3a+=!+/\&nQ@fQ!+0?,SG}!+9v2!s\/!tR/8!tR0~!+9v,G~!tR&!+9v4!+&^,!+10'v!tR$wO!+6=6G}!+6=5!+/e,!+5z's!+2y'!++L1!+2\5!tR3!+$^&Q@pQ!+1AB!1}E1SH0!ss+!+1A8A=!%?M8<!++1C<!++1C<!++1C<!++1C<!'E^-H1!'4e8<!++1+H2O!+0LK;!vK33!vK+!+0L<A4!%E~8;!'IiC;!vqD;!vqD;!vqD;!vqD;!vq04!vq9;!vq-5O3SH6!vt'!+DV$SQ!+/wnA?f0Q!+,S-A1Q!+'9'A?!'Y|+>!'FCUA@QA@!'P8hA!'F}$Q<LQALf0Q!+$9-A;Q!'}w+L!u%,K!u%WMQAM!u%jZ!u%&mQA\f0Q!'zQ-AGQ!'x7+\!u%,[!u%W]QA]!u%j!2j6$Q=?QAmf0Q!'tA-ATQ!'r#+m!u%,l!u%WnQAn!u%j|!u%&`QA~f0Q!'m[-AdQ!'kA+~!u%,}!u%VB0QB0!u%iB>!u%%>2QB@f0Q!'fM-AuQ!'d3'B@!'PR+?!u%WAQBA!u%j!y/&>SQBmf0Q!'^r-B7QB8!$t|'!tqRnQB!xwj!#9&6!sp%!%Zw8D!'\:CD!#9OCD!#9OCD!#9OCD!'\--H7!#9R8D!%Ku&H8O2SH9O3SH:!#9[8D!#9[/;!w~%!'\-7D!'K:&H<O2SH=f0Q!'Z7-BHQ!'Wu'H=!zI+H<!'WuXH;Q2BQH=O3SH>QH>!xd'!'WpHG!#>p2?!#I=>G!#I=mIf1O2SH@!#I@Y!'WpB!2h<2!'W\=!2h</!'W>$!'V~$!'Vi$!'VJ-BUQG!3X?%!'V$$!'Ui=H!'Ui\ErQ>VQEqO3SHA!#@]8E!y{+BO2SHCO3SHDQ!'R7'B!+m`+JQ20QHD!#J6'!'QwPHDQHD!yj&SHE!v[-QHD!tW$O3SHF!s>$4QHD!'Qw'H!x{$!'QY$!'QA$!'Q%$!'P_-B}!vm$SHHQ1TQ!'P=$!'O{4C4Q!'^/2SHI!'Oi/HDO3SHJO2SHKO2SHLO2SHMO2SHNO2SHOO2SHPO2SHQO2SHRO2SHSO2SHT!'Oi&HEQHT!'Oi$HFQHSQ!'Oi'HD!$4x%EM!'Oi-HD!$1O%ERO5SHU!s@1m!s@$XO5SHV!s@0!$&K$E^O5SHW!s@1!xQ$EdO5SHX!s@0!#{G$EjO5SHY!s@1S!s@$pO5SHZ!s=,!#t4$HBO5SH[O2SH\O2SH]O2SH^O2SH_O2SH`O2!%xk%HA!uX+Q2AQHC!s>&Er!s>,>SQEq!s>'l!s>-2QEk!s>'f!s>,=`QEe!s>'`!s>-?QE_!s>'Z!s>,<mQEY!s>'T!s>-LQESQ!'O_4EMQ!'Mt>FO3SHa!#vu-SH!$l3&!'Mt5!sU$c!#wL/CSeSHdO8QHbQH!&]x&!$6}$!t#3!&||,!'MU1!sz3WeSHf!#8I%E!z?$g!#8L%E!zR$hO6SH!'D$,C]QC^QHgQHhO6O=!tZ1{Q<|!tZ4j!sc-!'Im0!tZ3aeSHk!tZ'YO2SHl!tZ'XO2SHmO6SHn!su-gQChQHlQHm!tZ4!$2U$!tZ3!&eo,!'F,1!tZ3keSHp!tZ'!z\$q!tZ'!zo$rO6SH!#CT,CqQCrQHqQHr!tZ5nQ=o!tZ4t!sc-!'BE0!tZ3ueSHu!tZ'eO2SHv!tZ'dO2SHwO6SHx!su-{QC|QHvQHw!tZ4!$-,$!tZ3!&Rh,!'>]1!tZ2D0eSHz!tZ'kO2SH{!tZ'jO2SH|O6SH!'?h,D6QD7QH{QH|!tZ5`Q>a!tZ4!#QX,!':u1!tZ3:eSI0!tZ'qO2SI1!tZ'pO2SI2O6SI3!su-@QDAQI1QI2!tZ4!'7I$!tZ2I!&Cg,!'751!tZ3DeSI5!#Ay&CO2SI6!#A|&BO2SI7O6SI!'=\,DJQDKQI6QI7!&/D&HUQH`!#5W+!#7r&!#5W2!s>+!#5W1!s>,!#5W0!s>+!#5W1!s>,!#5W0!s>+!#5W%NQET!'3a+ERQDLQHeQHfO8!s-%QHjQ!}M/DNQDO!}M/!sK%oQ!|>/DQQDR!|>/!sK%tQ!{//DTQDU!{//!sK%yQ!yx0WQDX!yx/!sK%~Q!xi0ZQD[!xi/!sK$I4Q!wZ0]QD^!wZ2VQH_!wZ-!#<4%!wZ4!s>'!wZ3!s>+!wZ2!s>'!wZ3!s>+!wZ%N!wW$m!s>,D_!w4$kO8!s-%!vu4aQDb!vu/!sK%!vu2dQDe!vu/!sK%!vu2gQDh!vu/!sK%!vu2jQDk!vu/!sK$!vu3mQDn!vu2WQH^!vu,!#?i&!vu3!s>+!vu2!s>,!vu1!s>+!vu&NQE`!&c$+E^QDo!vO$pO8!s-%!v84qQDr!v8/!sK%!v82tQDu!v8/!sK%!v82wQDx!v8/!sK$!v83zQD{!v82XQH]!v8-!#Ba%!v84!s>'!v83!s>+!v8%N!v5$`!s>,D|!uj$uO8!s-%!uS4~QE0!uS/!sK%!uS1E2QE3!uS/!sK$!uS2E5QE6!uS2YQH\!uS,!#Dt&!uS3!s>+!uS&NQEl!&Gs+EjQE7!u,$zO8!s-%!tn49QE:!tn/!sK$!tn3<QE=!tn2ZQH[!tn-!#FJ%!tn'N!tk$S!s>,E>!tH$0O8!s-%!t14@QEA!t1-CNQHAQ!&::'HBQEB!sZ$5!&8O3HFe!t`$GQHRQEC!s^$!&8J&HCQECQEr!&8J+Eq!s8$l!&8J+Ek!s8$f!&8J+Ee!s8$`!&8J+E_!s8$Z!&8J+EY!s8$T!&8J+ES!&8J5ENfm!u\-!&7h,h!&7h<ENO2SI9!#=8&MO2SI:O6QH!#`U,EGQHdQI9QI:O6SI;!%{a4!&75LH!&75+I<!&75E!%{78G!&70$I=O2SI>O2SI!2J5&!%z0&h!&708!#GI%QHeQHi!u>6!&6i<I<O3SI!+f09H!&6i+IA!&6i[G!&6i&IBO2SIC!tN1?O3SID!%|r'!uh8!&6i7!#>2%!#>O$!uj6!&6J3!u\%IAO3SIE!#__8H!&6J+IF!&6J[G!&6J&IGO2SIH!tK$D!tK$CO3SII!&#f'ICQ!urD!&6J8!#<d%!#=%$!ut6!&6'3!ui%IFO3SIJ!#b38H!&6'+IK!&6'[G!&6'&ILO2SIM!tK$I!tK$HO3SIN!&&j'IHQ!v&R!&6':!#<3%!#<P$!v+6!&5d3!uy%IKO3SIO!#do8H!&5d+IP!&5d[G!&5d&IQO2SIR!tK$N!tK$MO3SIS!&,~'IMQ!v:_!&5d=!#<O%!#<l$!v<6!&5E3!v1%IPO3SIT!#g`8H!&5E+IU!&5E[G!#hN&IVO2SIW!tK$S!tK$RO3SIX!&1J'IRQ!vJn!&5E>!#=`%!#=}$!vL6!&4~3!vA%IU!#}5:H!#jX'!&4x[G!&4x&IYO2SIZ!tE$X!tE$WO3SI[!&4x'IWQ!vT{!&4xA!#?`%!#?}$!&4x'HQQ!&4s7E!$1D-I\QEuQGg!&4n4QEvQ!&4V&ExpB!&3t,HP!&3t2!sm,!&3t+QEyQ!&3b&!&391HOQ5!&25,E!&39$!&2{$CQByQ!&2a,HN!sR3FO2Q!&2A$BQB{Q!&2#&HHQHM!&2#2!tg,!&2#&GpQ!&1x'GpO2SI]O6QHH!t4&G!-Bm$@!&0A$Gp!$-z&QI]!&1x6HL!&1x2!t@,!&1x&F3QF4QF5O6QF6Q!&+x1HK!tG&ELQ!&+`$@QC2Q!&+F&HIQHJQF:!&&A/!#E3$HC!s;0!#F2$Eq!s;1l!#DS%!s;0f!#DV%!s;0`!#DY%!s;0Z!#D\%!s;0T!#D_%!&'g7ENQF<QHbQI;Q!&'R4I9O1Q!&'C-F?QF@!#D8&O7O9!#B#$!&%;5HgO1Q!&%+-FBQFC!#c%'!sa$jQHn!%~|5HlO1Q!%~m-FEQFF!#Wa'!sa$oQHs!%|e5HqO1Q!%|V-FHQFI!#T$'!sa$tQHx!%zN5HvO1Q!%z?-FKQFL!#Q+'!sa$yQH}!%x75H{O1Q!%x$-FNQFO!#Nm'!sa$~QI3!%ux5I1O1Q!%ui-FQQFR!#M;'7O9!#L+%!%sa4I6O1Q!%sR-FTQFU!#LF'!%qJA!{<$!%q/G!s24!%q4/!s+$!%q+%!s+$T!%o{GU!sLH!%poc!tl$W!s+$X!s+$Y!s+$!%'v$[!s+$\!s+$!$eL$!%p51!t+$!%p0%2Q4vQ5~Q61!$Es8!%n<-!%n'F2KQ!%mBFf0Q5!&@<$hQ5}Q!%p0Ke!%p05Q!#zt73e!#}BF!%p&Ig!$GY_!s-$4SI^!%p&6:Q5}!%p&:}!%p&7:FO3SI_!%p&~!%p&:}O1SI`O4SIa!sH'!%p&01CQ5VO1SIbO1SIcO4SId!%p2$IeO3SIfO3SIgO3SIhO3SIiO3SIjO3SIkO3SIlO3SImO3SInO3SIoO3SIp!#j#%!%p23RO!%av9F{Q!%JZ%!%2c'Iq!%O=4:F!%p2$SIr!w'&I_Q6gQIo!%p5I!1y+&!%p5]!%rF1!%XhM;1!%p&EI!%p&A:F!%p&$SIs!uy-hQI!%VK&!%p,7!%H@2!%SN-:F!%p,$!w7;h!t<$t!t<-kQIm!%p0I!1u{%!%p0^O!w7_!%p0DI!%p0A:F!%p0$SIu!uy-lQIl!w73!%LQ-O!w7Bj!w7>l!t<$v!t<-tQIkQ5!%p6I9O!%p6AF{!%p6-:F!%AF$Iw!%AF$Ix!%<f'Iw!%p6$Iy!s]&!%p68:F!%p6$SIz!u&-vQIj!%p9=!%zO%p!%p9N`!xxY;!xp>;L!xhAv!uN${!uN-wQI!%~B1!uF$SO2!x_@uO2SI|!xb<w!t6$}!t6-yQIh!xb,!%p+I:O!%p+OI|!%Cn$!xb'!xW%I|!%p+9:F!%p+$SI~!tw-zQIg!tk/!%p/I!2VB&!%p/]!2OO8!%p/Q;M!y4>1!y4AzO4eSJ0!v'-{QIf!%p&+F{QF{!%p&2:F!%p&$SJ1!s_,IaQIe!%p,6}Q5}!%p,+!#BU$!%nT$}!%p,w}O2SJ2Q5bQJ2!%p,I}Q5}!%p,7}!%p,+}!%p,~!%p,&J!1tPHJ2!%p,T}!%Yx$5}!%p,b;L!%p,3SJ!#:57I`!#:5AIa!%jH+I_QId!%p0i!xx%Ib!1wh%!%p8FIb!%p8<:FQIc!%p8$:FQ70O2SJ4!uE7d!uE0!%p;G!2dJ2!#584q!%PI$!#581q!%p;9:F!%p;/I_!%p;A:!%p;I;TO!#?kA!%o~@:F!%o~/I_!%o~=:F!%o~$!#9a9!%o~-I_!%o~&SJ5!%p%I:F!#Je&cQIpO3O4SJ6eQJ6!%p%6IO3SJ!%or'!%p+<Id!s/'a!%p+0J8!%p+4IQJ8O4SJ9eQJ9Q!%p+1e!%p+$J:!%p+7e!%p+$J;!%p+2J<!sQ6>O2SJ=!%p+$J>!%`z$J?!%p+$cQ93QJ<QJ?p+03b!s4$>Q4Bf;!%p+5J:!$u1&7Q6aO!%oc1!t\$!sD&!%p%4J=!sD-!%p%3J@eQJ@eQ9?QG7!u,%9BO3SJAeSJBQJAQ!%p+4!%\1'!%p+$!%[y3!%p+4!%=3'!%p+$!%_Q3!%p+PIO!%p+L!sR2!%p+C!%d]7!%p+$!%dH3!%p+OSO!%p+KSO!%p+_RO!%p+KRO!%p+P?y!%p+$JC!#:m$JC!%na9?y!%p+$JD!sO&D!sO>_O2SJ!3Tq%JE!%p+9?y!%p+$J!3fo%JF!sx>eO2SJG!sO&G!%p+9?y!%p+$J!3U:%JH!%p+9JIeQJIeQ:9Q?y!%p+$JJeSJKQJJ!%p/%@!%ot%JLeSJMQJLQ!%ow1Gj!%ow$J!1K@3Gj!%ow$JO!s@7OO4SJP!s@7QO4SJQ!s@7TO4SJR!s@7XO4SJS!s@7\O4SJT!s@7_O4SJU!s@7bO4SJV!s@7fO4SJW!s@7iO4SJX!s@7lO4SJY!#5{%ZO2SJ[O2SJ\O2SJ!z2$!yf$!yB$!xv$aO2SJbO2SJc!%owK!%zA8!%ot9!%zC4!%hB1Gj!%oq$Jd!%oq0Jd!%oq3Gj!%oq>Gj!%oq'!s1%!%Iv3J!1=/$JOQJc!#@b+!%oqGiO3SJe!u@/SJ!'i?&!%oq5!sU$g!uo2!%oq9Gj!#UQ$J!3Jt%J!|]$j!u}'h!%oq,Jk!v$-!%oq<Gj!%oq'!s1%!v$5O!v$%PQJb!#PD,!%oqFe!xl8!%on4e!xg4!%ok?Gj!#TL$Jl!%ok0Jl!%ok3Gj!%ok>Gj!%ok'!s1%!us5!1=9$JQQJa!%ok5G!35p+2SJm!%ok0Jm!%ok3Gj!%ok>Gj!%ok'!s1%!t]5Q!t]%RQJ`Q!%okA!y1$n!wF0!%okL!z~1!sA'lQ;mQ!zj1!%ok/K!%okKJ!0xJ%JoO2QJk!#8z$!%ok:Jo!%ok@Gj!%ok>Gj!%ok'!s1%!vt5!1=W$JSQJ_Q!%ok7!vf5!%okI!vf8!$_]$!vf8!%ok$K!%okKJ!0e;%J!4lC$QJo!%okEJp!%ok@Gj!%ok>Gj!%ok'!s1%!vn5S!vn%TQJ^Q!%ok7!vn6!%okH!vn9~Q=0!vn9!%ok$K!%okKJ!0SB%Jq!vn&p!%okEJq!%ok@Gj!%ok>Gj!%ok'!s1%!vn5T!vn%UQJ]Q!%ok7!vn5!%okI!vn8!$d,$!vn9T!vn+[!vnJ8kO2SJr!vn&q!%okEJr!%ok@Gj!%ok>Gj!%ok'!s1%!vn5!1$R$JVQJ\Q!%ok7!vn6!%okH!vn9qQ=r!vn:u!vn+|!#66JIO2SJs!vn&r!%okEJs!%ok@Gj!%ok>Gj!%ok'!s1%!vn5V!vn%WQJ[Q!%ok7!vn5!%okI!vn8!$hU$!vn8!%ok$K!%okKJ!/uW%Jt!vn&s!%okEJt!%ok@Gj!%ok>Gj!%ok'!s1%!vn5W!vn%XQJZQ!%ok7!vn6!%okH!vn9cQ>d!vn:g!vn+n!vnJ2;O2SJ!2X;%Jt!%okEJu!%ok@Gj!%ok>Gj!%ok'!s1%!vn5X!vn%YQ!%okF!vz6!%ok<!#IO'!$lq$!vb8!%ok$K!%okJ!#IE$Ju!%okEJi!%ok@Gj!%ok>Gj!%ok'!s1%!vW5Y!%okKGj!%ok$JveSJwQJv!%on~@QI`!%on2Jx!%on/i!%on~!%onhI`!%onBJy!%onPI`!%on-JzQJ8!%on7!s@$O4SJ!/2|%!%on7Jx!%on0J{!%onG@>Q?zQJzO1SJ|!%o[>J|!{E$2[O3SJ}!#dj%@0Q@?O3SJ~!%\R>@>QJz!%Wv+!/$<+!%mL'>Q@2!tS%K0!%[3'!/$D'5!sA&1O!%o=HGsQ!uB0J}Q!%jQC!to-!%jQ8!tg,!%jQ'!t_:!$<e8!/%d-!/%SF!w#%!%na%}O1SK2O3SK3Q!/$}I!xP,H!v+4!x',DO3SK4!x'@H!x'0A!x'5H!v:-!/$W'!v:4!t\'KQJ|!%me,!t\+2]Q@JO3SK5!t\@K!t\0!%9G+!%mG'K!t\/K!t\9!wh:!/#Z,!/#IFK3Q!-~]I?xQGxQJ|!%l&,!wL,GQ@PO3SK6!un@T!un0!-~H+!/+}'T!un/T!un;!tJ2IQGzO3SK7!tJ@U!tJ0!-~B+!/+='U!tJ/U!tJ7!w8:!-}s,!-}bFK3Q!-|yI!u\0!%j0&!4c+%SK8!ue@\!ue0!-}=+!/&S'\!ue/\!ue9!sz2i!sz0!-wt+!%i]'i!sz/i!sz5!$IB>@!%tw$SK9!vm,!%D{/9O3SK:!v~H1!%GLE;!':4>K;!wgH!#6}/~!v<0!%ep+!%if09!$]t-K<!vO-K<!vO7!st%!%gM+!%if'sQ@f!%gI-SK=!%if2!s\/!tR/:!tR0>!%if,K!#:M&!%if4!%cx,!%if&H4Q@fQH5O!%if5SK?QK=!%ii5!%h5,!%ii&H1!%ii&!%ei2!%ii,SK@!tX:!%bN'SKA!%ioF>!%qd9!%il2AV!$lm8>!%e/C>!%e/C>!%RR,!%KM8>Q!/&13!v1$!%ht+SKB!uS5=!uS:!%ht6AI!$rL8=!%UYC=!uyD=!uyD=!uyD=!uy5SKCp!/#R$!%g|qX!%g|>X!%_p+W!%VJ$SKD!%avPYQAY!%OS&KE!%ayb!6CU$Q<LQAi!%h&>i!u/,h!u/'F!u/QjQAj!u/+G!u/cx!u/&mQAz!%h0>z!u/,y!u/'H!u/Q{QA{!u/+I!%b,b:!u/%=?QB<!%h6=B<!%d0+;!u/'J!%b@P=QB!-k&&SKK!u/c!69E$Q=`QBg!%h<7!'`$&CSKL!twQhQBh!tw+M!twbH7!tw%>2QH9!%h2=H9!%`g+8!w$'N!%YpP:QH:!u/+O!u/bEr!u/&SQEq!%h87!$iS&CSKP!twQAQH!%j-&SKQ!%h>d!+/|$EoO3SKR!u,%!%e?7F!%^B&KSO2SKT!%e?=KT!wV+KS!wV'U!%eBRKRQ2BQKTO3SKVQK!-cl&SKW!%eEI!6%o6SK!/G^:IO3SKY!#Dzk!6%u>SK!#IcC!%eHBH!%eH5SK[!uR:HO3SK\!uR,!%eNCK2O!%eNHJ!u]@]!u];!#?T%I[Q>VQIZO3SK^!#>/8G!z5+_O2SK`O3SKaQ!%eQ'H?!#@]'JQ20QKa!#>T'b!uH$!z2NKaQKa!y|+c!vd-QKa!tZ$O3SKd!s>$4QKa!%eT'KeQ!%eTF!#X7$fQ!%eT@!%kk2SKg!%eT/KaO3SKhO2SKiO2SKjO2SKkO2SKlO2SKmO2SKnO2SKoO2SKpO2SKqO2SKr!%eT&KcQKr!%eT$KdQKqQ!%eT'Ka!$&a%I>!%eT-Ka!$#8%IBO5SKs!s@1m!s@$GO5SKt!s@0!#x4$ILO5SKu!s@1!xT$IQO5SKv!s@0!#q0$IVO5SKw!s@1S!s@$YO5SKx!s=,!#iu$K_O5SKyO2SKzO2SK{O2SK|O2SK}O2SK~!%eT'K^!uX+Q2AQK!%W;&I[!s>,>SQIZ!s>'X!s>-2QIW!s>'S!s>,=`QIR!s>'N!s>-?QIM!s>'I!s>,<mQI!+k>&ID!s>-LQIC!%eT5I>!%eT?HO3SL!'6>/SL!/5,&!%eT5!sU$!$Qr0CSeSL3O8QL1QL3!sa&!$+f$!t#3!%[|,!%eT1!sz3WeSL!%[|&ICO2SL!%[|&IBO2SL7O6SL!%Jo,!%eT$L6QL!%Jo$!tZ0{Q<|!tZ4!#F_,!%eT1!tZ3aeSL:!tZ'HO2SL;!tZ'GO2SL<O6SL=!su-gQChQL;QL<!tZ4!$$>$!tZ3!%+M,!%eT1!tZ3keSL?!tZ'MO2SL@!tZ'LO2SLAO6SL!,pN,!%eT$L@QLA!tZ5nQ=o!tZ4C!sc-!%eT0!tZ3ueSLD!tZ'RO2SL!+\t&IQO2SLFO6SL!%+w,!%eT$LEQLF!tZ4!#{n$!tZ3!+fu,!%eT1!tZ2D0eSL!#>~&IWO2SLJ!tZ'VO2SLKO6SLL!su,!%eT$LJQLK!tZ5`Q>a!tZ4!%,r,!%eT1!tZ3:eSLN!tZ'ZO2SLO!tZ'YO2SLPO6SL!+`+,!%eT$LOQLP!tZ4!%eT$!tZ3!#JI,!%eT1!tZ3DeSLS!#B6&`O2SLT!#B9&_O2SLUO6SLV!su-JQDKQLTQLU!%UR&KsQK~!#5W+!#7r&!#5W2!s>+!#5W1!s>,!#5W0!s>+!#5W1!s>,!#5W0!s>+!#5W%NQID!%eT+IBQDLQL4QL5O8!s-%QL9Q!}M/!%eT$!}M-!sK%>Q!|>/!%eT$!|>-!sK%CQ!{//!%eT$!{/-!sK%HQ!yx0WQDX!yx/!sK%MQ!xi0ZQD[!xi/!sK%RQ!wZ0]QD^!wZ2tQK}!wZ-!#<4%!wZ4!s>'!wZ3!s>+!wZ2!s>'!wZ3!s>+!wZ%N!wW$m!s>,D_!w4$:O8!s-%!vu4aQDb!vu/!sK%!vu2dQDe!vu/!sK%!vu2gQDh!vu/!sK%!vu2jQDk!vu/!sK%!vu2mQDn!vu2uQK|!vu,!#?i&!vu3!s>+!vu2!s>,!vu1!s>+!vu&NQIN!%eT+ILQDo!vO$?O8!s-%!v84qQDr!v8/!sK%!v82tQDu!v8/!sK%!v82wQDx!v8/!sK%!v82zQD{!v82vQK{!v8-!#Ba%!v84!s>'!v83!s>+!v8%N!v5$`!s>,D|!uj$DO8!s-%!uS4~QE0!uS/!sK%!uS1!%eT$!uS-!sK%!uS1!%eT$!uS1wQKz!uS,!#Dt&!uS3!s>+!uS&NQIX!%eT+IVQE7!u,$IO8!s-%!tn49QE:!tn/!sK%!tn2<QE=!tn2xQKy!tn-!#FJ%!tn'N!tk$S!s>,E>!tH$NO8!s-%!t14@QEA!t1-CNQK^Q!%eT'K_QEB!sZ$S!%eT3KdeSLW!tc$eQKpQEC!sa$!%eW&K`QECQI[!%eW+IZ!s8$X!%eW+IW!s8$S!%eW+IR!s8$N!%eW+IM!s8$I!%eW+IH!s8$D!%eW+IC!%eW5I?f!&$Y,!%eW-j!%eW<I?O2SLX!#=;&>O2SLYO6QL1!sq-GQL3QLXQLYO6SLZ!%eW^J!%eW+L[!%eW[I!sl-!#vl&!%Ra&j!%eQ8!#GF%QL4QL8!%eQOL[O3SL]!%eQ8J!%eQ+L^!%eQ[I!sl-!tK2\O3SL`!%UH'!ue8!%eN7!#>+%!#>I$!%eNF!uY%L^O3SLa!%eN8J!%eN+Lb!%eN[I!sl-c!tH$`!tH$_O3SLd!%X9'L!s?&!uo?!%eK8!#<[%!#<x$!%eKF!uf%LbO3SLe!#q}8J!%eK+Lf!%eK[I!sl-g!tH$d!tH$cO3SLh!%[:'LcQ!v#R!%eH:!#<#%!#<D$!%eHF!uv%LfO3SLi!#t^8J!%eH+Lj!%eH[I!sl-k!tH$h!tH$gO3SLl!%^K'LgQ!v7_!%eE=!#<@%!#<]$!%eEF!v-%LjO3SLm!#wO8J!%eE+Ln!%eE[I!sl-o!tH$l!tH$kO3SLp!%al'LkQ!vGn!%eB>!#=N%!#=k$!%eBF!v>%Ln!#zM:J!%eBdI!si+!t?$p!t?$o!t?$!u]&oQ!vK{!%e9A!#?E%!#?b$O9SLqQ!%e<$Ko!%e<8G!$+r-LrQEuQJy!%e<OKn!%e<2!sm,!%e<GKmQ5!%dh,G!%e<-E!%e<&SLs!sU$|QKl!sU3!%e?+D!%e?&SLtQ93QKfQKk!%eB2!tm,!%eB&K2!%eB+K!{b$uO6QKf!t7&K!+r%/K2!$'H&QLu!%eB6Kj!%eB2!t@,!%eBGKi!tG&I=!%eB%B!%eB-KgQKh!%eB2!#Dy$K`!s;0!#Ex$IZ!s;1X!#D>%!s;0S!#DA%!s;0N!#DD%!s;0I!#DG%!s;0D!#DJ%!%eB7I?QF<QL1QLZ!%eB5LX!%eB7!#C{%O7O9!#Ap$!%eB5L6!%eB7!#bo&!sa$9QL=!%eB5L;!%eB7!#WO&!sa$>QLB!%eB5L@!%eB7!#Sn&!sa$CQLG!%eB5LE!%eB7!#Pr&!sa$HQLL!%eB5LJ!%eB7!#N[&!sa$MQLQ!%eB5LO!%eB7!#M%&!sa$RQLV!%eB5LT!%eB7!#L4&!%eB%SLvO!$TW9!{?$!%eE~!%eE~!%eE~!%eE91!~Y$hQ60Q!%aE:60!%aE960!%aE'!%a4~!%a4;60O1SLwO4SLx!sH'!%a433mO1SLyO1SLzO4SL{!%a4$L|O3SL}O3SL~O3SM0O3SM1O3SM2O3SM3O3SM4O3SM5O3SM6O3SM7O3SM8Q!%`+1M7Q!%]C1M6Q!%\?1M5Q!%YV1M4Q!%XR1M3Q!%V`1M2Q!%TJ1M1Q!%SL1M0Q!%Qe1L~Q!%Nr1L}Q!%NK-LxQL|!%NK560!xX$!x~,!%NK'60!%NKv60O2SM9Q5bQM9!%NKH!tq$!%NK660!%NK'!s1$!ttJ!%NK\M!,m>HM9!%NKS6!+'9%60!%NKJ!%Mw8Lw!%HAALx!%HA/!|#$!xLmLy!%MwMLy!%Mw?LzO2Q!%Ml7L{O4eQ!%ITWM8O3O4SM:eQM:!%IT%!%ICFL!#4;&Lx!%IC0M;!%IC6M;O4SM<eQM<Q!%F1$!%=0$!%<v$!$gd~!$gd%Lw!$gd2M=!$gd~!$gdvLw!$gdBM>!$gdPLw!$gd-M?QM;!$gd7!s@$O4SM@!$gd=M=!$gd0M@!$gdMM?O1SMA!$gd>MAO!$gd'MBQ!$gVCM?!$gVD!tE%C!$gV6!sA%DO!$gVK!u40MB!$gVD!to-!$gV8!tg,!$gV'!t_:!$gVt60O1SMEO3SMF!$gVV!v+3!$gHC!wu/!$gH7!wm-H!v+;!tN'KQMA!$gH,MBQ!$g:C!tN/!$g:7!tN-K!tN9!$g:hMF!$g:PMA!$g:,MBQ!$g+C!u`/!$g+7!u`-T!u`;!t<+!$fvB!t</!$fv7!t<-U!t<7!$fvhMF!$fvMMBQ!$f_C!uN/!$f_7!uN-\!uN9!$f_3!sz/!$f_7!sz-i!sz5!vH9!$fQ-!$f@FMFQ!$eWX!u4/!$eW4K<!u4-!$eD'!u4/!$c:$K@Q!$b#'KBQ!$\`,KDQKEQKFQKGQKHQKIQKJQKKQKLQKMQKNQKOQKPQKQQKUQ!$L%:!$K[-K!yNI!$JaS!$J;-!$J&OMEO3Q!$IA=!$H]$!$H=$!$G\$!$GJ$!$G<I!#7u$GQKkO2SMHO2SMIO2SMJO2SMKO2SMLO2SMMO2SMN!$FB,MN!$FB'MMQ!#{Y'MLQ!#co'MK!#co2!#_d$M>!#c\OMJ!#c\8M>!#c\IMIQ!#c9'MHQ!#bn$!ui$!#bn8M>!#bn+ME!#bn+MEO2SMOO6QMG!#aM%ME!#bn-ME!#bn'MO!#bnNM>!#bnC!#Zv~!#Zv~!#Zv~!#ZvV!1<1'102!t3$!s'$!tR%!sFJ1!sF5i2`3A0!x[%`i2a3A0!,4>$ai2b3P2'!s3$bi2c2C!w5%!&}|$^i2d2C!uS%d!s+%i2e3C5!sq%ei2f3C7!$?z$fi2g3C6!x^%gi2h3U2!s3%hi2i3U2!%XL$ii2j3U2!sZ%ji2k3U2!tZ%ki2l3U2!t<%li2m3U1!2&f$mi2n3U1!#Pm$ni2o2U!s?%oi2p2U!s>%pi2q2U!sq%qi2r4HIM!1fS$ri2s3FR!1fT$si2t3Pz!1qk$ti2u3Pz!#R;$ui2v3Pi!%;_$vi2w5Pstrm!s5$wi2x2PS!s2$xi2y3MO!s?%yi2z1!%n6$zi2{3MZ!s>%{!s9'|3_H9!wf$|i2}3HG!z{%}i2~3_H8!s3$~!yn7!z</i303_H7pB0130!sSE13_H!yj$31!sSE23_H5!sS$2!sSC!sF+0!ss;33_H4!ss$3!sSE43_H3!sS$4!sSE53_H2!sS$5!sSE63_H1!sS$6!uwE73_H!s3$37!sSE82_H!sR$8!sR?2!sR$93HflpB2139i3:3HIN!s`$:i3;4HOUT!s4$;!uDE<5H!zG%013<!tqE=3HPB!sS$=!sSE>3HHD!sS$>!sSE?3HPV!sS$?!sSE@2HW!sR$@!sREA2HS!sR$A!sREB3Hsp!sS$B!sS=i3C2RF!wB$Ci3D2Ch!s2$Di3E2Cp!s2$Ei3F2Cw!s2$Fi3G3Hol!s}$Gi3H3Hao!s3$H!weEI4Eout!sT$I!sTEJ3Ein!sS$J!ubEK2Lh!sR$K!sREL2L!v5%L!sREM2Lw!sR$M!{+EN2HC!sR$!z|%4i3O2MF!s2$O!t8C!sL$5!sLH!}_FP3HR!tY%P!sSC!wNC!sl$7!sLH8!xBEQ2Zs!sR$Q!sxHD!v/HE!sLHF!x/C!v{%i3R2MP!s2$R!w/ES2M!}E%S!tRH!#65ET3Hpb!sS$T!syH8!syEU3Har!sS$U!sSEV3Hsc!sS$!#Cp?!{X%W4El!5i/$3Wi3X3Eh!s3%X!xxEY3Ew!sS%Y!sS=i3Z3HS!#;@$Zi3[3HRZ!s3$[!t/E\2H!#8&$\!u>+0!u>;]3HDIpB213]i3^2P!#;X$^i3_2P!#<9$_i3`3P1!s?%`i3a3P1!t9$3ai3b3Hs!#5,$bi3c4reg!uP%co").
Qed.

(* the stops of this file's +0x1b0 runs: the +0x6f0 header-state test, the four header-state bodies, the block test *)
Definition dfCx0p : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0x6e0)); (addr! (AddrP.f_deflate + 0x6fc)); (addr! (AddrP.f_deflate + 0x968));
       (addr! (AddrP.f_deflate + 0xad4)); (addr! (AddrP.f_deflate + 0xc28)); (addr! (AddrP.f_deflate + 0xcc4))] [].

Local Ltac runx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfCx0p fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* ===== +0x1b0 -> +0x344 -> +0x6f0 at a header state (not 42 / 666, then not 57) ===== *)

Lemma dhx_blkp : forall regs m st,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_0p.FXG.Walk.HREGS regs -> getr regs 13 = zw st -> hst st ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1a0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x6e0)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_0p.FXG.Walk.HREGS R /\ getr R 10 = getr regs 10 /\ getr R 13 = zw st
    /\ (forall r : reg, reg_in r [12; 14]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m st HRG P13 Hst. open_min. open_hregs HRG.
  destruct Hst as [E|[E|[E|E]]]; subst st;
    [ runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 69)] 8%nat
        [false; true; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 73)] 8%nat
        [false; true; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 91)] 8%nat
        [false; true; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 103)] 8%nat
        [false; true; true] NoReads NoBounds (@nil Z) ];
    ex1; (split; [exact Hms|]); (split; [hregs_via HRG Hfr|]); (split; [reg1 HR Hfr|]); (split; [reg1 HR Hfr | fr_weak Hfr]).
Qed.

(* ===== +0x6f0: the header-state test, to the state's body ===== *)

Definition hd_pcp (st : Z) : word :=
  if st =? 69 then ((waddr! (AddrP.f_deflate + 0x6fc)) : word)
  else if st =? 73 then ((waddr! (AddrP.f_deflate + 0x968)) : word)
  else if st =? 91 then ((waddr! (AddrP.f_deflate + 0xad4)) : word)
  else ((waddr! (AddrP.f_deflate + 0xc28)) : word).

Lemma hd_blkp : forall regs m st,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_0p.FXG.Walk.HREGS regs -> getr regs 13 = zw st -> hst st ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x6e0)) : word) m s6p_rom) (mkst R (hd_pcp st) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_0p.FXG.Walk.HREGS R /\ getr R 13 = zw st
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m st HRG P13 Hst. open_min. open_hregs HRG. unfold hd_pcp.
  destruct Hst as [E|[E|[E|E]]]; subst st; cbn [Z.eqb Pos.eqb];
    [ runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 69)] 6%nat
        [false; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 73)] 6%nat
        [false; false; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 91)] 6%nat
        [true; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 103)] 6%nat
        [true; false; true] NoReads NoBounds (@nil Z) ];
    ex1; (split; [exact Hms|]); (split; [hregs_via HRG Hfr|]); (split; [reg1 HR Hfr | fr_weak Hfr]).
Qed.

End Walk.
End FXG.
