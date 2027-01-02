(*         (Part D, the plain twins, E8a / E8b-P,           ): the blocks of deflate() for every flush on the dsl PLAIN
   image (D6P), as D6U/Defl6u_E8: the post-block branches for Z_PARTIAL_FLUSH (_tr_align), Z_SYNC_FLUSH
   (_tr_stored_block without CLEAR_HASH) and Z_BLOCK (straight to flush_pending), the Z_OK return for any flush but
   Z_FINISH, the DI-level _tr_align call (TrAlign6p's contract); and the prologue for any flush 0..5: the entry checks
   (prob_blkh), the RANK test when it lets the call go on (pend0h_blk) and its Z_BUF_ERROR return (rerr_blk). Kit:
   Defl6_5bp's section, copied up to its cfg (               ). NEW. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_4p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_4p Defl6_5p TrStored6p Memset6_runp Defl6_5bp TrAlign6p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Defl6p_E8 () := KReplay.lz_vm "#$s&C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6P9DeflKit6p2DI!sod6Apip8DEFL_K6p!sui9!su$FR6p!w025Logic2eq00C8!w$UPropExec4getrK!xVD!yk>1Z!yd/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!t/Y8DSLayout6p_strmC!{0r9ds!{'$us!xJ83and00!uN<2le!w[@1C!s{8notI!s]?!t??t!w'=pow!v=s;cs_avail_in!t&s7!wA$!xAu<!u&+out!t's:ds_pending!t%tcs_next_in!xR=add!|WZZ!|W&5zp!t0@opp!uPs=ds_last_flush!u6Y7BitsLib2BR!#7|Z2DP5DPImg5psegs!#:SiFd!vj=mul!vjs>ds_lit_bufsize!u;jRZ!#6Wvwind!#4Bt7ds_prev!s~whead!v$x_!wsZ!#5@@ds_hash!t'$!#@&9x00I!#@&T6CatSim6msteps!#@mamkst!zf_6Segs6p7s6p_ro!#8~s>set!#4M-!tx^8Defl6_1p5HREGS!#Hg;4bool00!#5`X9!#BR$Tac6reg_inK!t5<list!#DH3!sF31K!tuA2!#7W`6BR_out!#D,a;dsl_scalars!sqb:dsl_arrays!yaf9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!#B]&_bufK!#RXB2!uq`5cell!x<c8p!#;N%!t{<3na!}\?!sE$1!zif6ZIface7arr_len!sxrget!#OIdprev!slehea!#GLb;z!#3vc!sq'9zsl_inpu!#;K_<DeflBlkApi6p8zsl_outA!#D,h6RZmisc!ssi3CST!u_l5rod!#Zee!tg%GDo!{Zm3arr!#?pr8cs!y?&!#Jp:6of_natC!#5N;length!tgs:cs_out_rev!#Wx76eq_ind!wni<region_fact!}2c6zp!#U\Y!tg69dsh!#DRd!sv,8!#<H$_iC4!x]&9micromega;ZifyClasses;rew_iff!wE7Peano2lt!siB5mkrelI!#9Y?!#\d34Znat5Nat2Z6inj_lt!#bB72eq01!sb>9is_nonneg!{=<>pow_po!sN'!#L97!#cQ$!#^Y<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xl$!#kJ=!#H2$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#MMA1!sxA=!sx0C!xo<4find!#8>;3fs!#8[,5Lists7ListDef3nth!x;=prod!#qo`!#=?/3ZRFK!t;A1!u<=snd!#na@;bv_unsigne!#9\d6Apip4dp_S!sqi7d!#nZ[!st65dp!#k3X!sr:za!#F>cp_zalloc!tcnf!tcb8zp_zfre!#d/_!#ZM'9frame_im!#9q82or!#8}=6eq_dec!s`26Specif7sum!#[3$K!t$;1!s@<2!vCb<zsl!#mi$!#U[b4cell!t\g!#sS'!#N]e!#p;B7add_0_r!t:b=!u-,outC;!z-Y2DP2Zd4DS6p<ds6!#Wm'!svf?!sv$!#pob!xX&<cell_read_a!#KN=modulo!#g=^3rdn!#Z^C1!$1-:?!s<26BvBase=bytes_le_to_Z!u5<=mod_pos_b!#=_$!#?mB7C<!#5Pbp_E83FXG4Walk<sx32_of_modp!wuY!$&X,6szwrap!#S{lzrh_O!#LRiapart_ij!#@p59SatDivModCZ_mod!#I4%!#JK&!v5YFillWinMem5!tI$!v4l:zr_!#QP$s!#Rb78!#Rb$_rK!#Bn96Forall02I!}VY!x_%8sidecond!#mUZ!sn+c_deno!#8fY!#nC+3mkE!#C`<app!t/c6NoVa!#e]Z!sm,2F!#p~c3F0'K!x'i1K!$?7?5Instr;branch_!sX$5K!#3-b4e!#Mi$!sni2!v$j5!v$T1!#SS?2!#S5E8!sJF5!sJF3!#91D2!#QxH3!#8Tc2ed!v6@!tzF3!tzI1!#<F;9mod_small!#\~A9and_morph!sOB6eq_iff!#6p8!#^R$f!t;C6mkapp2!sLB3in!#:C68ZifyInst7Inj_Z_Z!#_PDapp!vg6!#\%:!y7E5Psatz06!sOK2!tLN1!{LF7!#M'75False!#LF-!#;581!#:E_9scs!#:Fh=!t^%_of_rev!#N273and!t~[!t7,7pins_okI!#6fh0!}nE4!#3Cdvv!umc8vb_go!#=?e8f!soj7rg!so$!#BN_6!#Cz$00K!slg!{sa7flat_ok!sk`6sok_ok!#MoJ>Riscv!sE+8store!tR\!wc,>symex_!su'!#3i2!#o>%e!#nTEe!#78A7!#pM%!#R'<to_na!#3gc8!z,&!zvd;!v9&ou!#vQ`!#]u'3dfC!z}`9sym!$ZJ%!#Dmj<!}Lasentry!}Lc!sl&1I!v;j!#NQ`3run!yRd!uH$!t]%!$Uz=N00!#k7@5bv_eq!#4\`regs!#4\d_reg!#8Ydchang!$9|Z!sn-sr_pi!$=8Z!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#B{^!v-+_log!#b&U7CatExec6wbytes!#abRZ_to_le_!sc%!#6gf@DI_s!$J's4FR64!$&Y9x!$aZ98eq_tra!zhb6s!$=-$3!#31$7tactics<f_equal_help!#K\J4!#FF=3Pol!$hnA3!}qc:!$L[$_sub!#LbE6!#W<S2".
Local Open Scope Z_scope.
(* [comment removed for export] *)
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
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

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
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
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
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6p; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.



(* [comment removed for export] *)
Hypothesis TALIGN : tr_align_run6p.

(* Defl6_5bp's cfg with _tr_align as one more stop *)
Definition dfC8p : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0x70)); (addr! (AddrP.f_deflate + 0xe4)); (addr! (AddrP.f_deflate + 0xf0)); (addr! (AddrP.f_deflate + 0x11c)); (addr! (AddrP.f_deflate + 0x170)); (addr! (AddrP.f_deflate + 0x1a0)); (addr! (AddrP.f_deflate + 0x1cc)); (addr! (AddrP.f_deflate + 0x320));
       (addr! (AddrP.f_deflate + 0xcc4)); (addr! (AddrP.f_deflate + 0xccc)); (addr! (AddrP.f_deflate + 0xcd4)); (addr! (AddrP.f_deflate + 0xd44)); (addr! (AddrP.f_deflate + 0xd98)); (addr! (AddrP.f_deflate + 0xd9c)); (addr! (AddrP.f_deflate + 0xda4)); (addr! (AddrP.f_deflate + 0xe4c)); (addr! (AddrP.f_deflate + 0xe54)); (addr! (AddrP.f_deflate + 0xf50)); (addr! (AddrP.f_deflate + 0xfcc));
       AddrP.f_flush_pending; (addr! (AddrP.f_flush_pending + 0x24)); (addr! (AddrP.f_flush_pending + 0x4c)); (addr! (AddrP.f_flush_pending + 0x9c));
       AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_deflate_slow; AddrP.f__tr_stored_block; AddrP.f_memset;
       AddrP.f__tr_align] [].
Local Ltac run8 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC8p fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* ------------------------------------------------------------------ *)
(* +0xda4 (the block function returned block_done), by flush           *)
(* ------------------------------------------------------------------ *)

(* Z_BLOCK: no marker block, straight to flush_pending *)
Lemma bd5_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 5 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xe3c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf5. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf5 in P20.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 5); (10, ELit 1)] 20%nat
    [true; false; false; true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* Z_PARTIAL_FLUSH: _tr_align *)
Lemma bd1_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 1 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_align) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xd8c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf1. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf1 in P20.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 1); (10, ELit 1)] 20%nat
    [true; false; false; false; false] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* after _tr_align: on to flush_pending *)
Lemma bd1b_blk : forall regs m,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd8c)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xe3c)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG. open_min. open_hregs HRG.
  run8 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_1p.HPINS 8%nat NoDirs NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* Z_SYNC_FLUSH: the empty stored block, as Defl6_5bp.bd_a for Z_FULL_FLUSH *)
Lemma bd2_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 2 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw 0
    /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xde4)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf2. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf2 in P20.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 2); (10, ELit 1)] 20%nat
    [true; false; false; false; true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* after _tr_stored_block, Z_SYNC_FLUSH: no CLEAR_HASH, on to flush_pending *)
Lemma bd2b_blk : forall regs m,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> flush = 2 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xde4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xe3c)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG Hf2. open_min. open_hregs HRG. rewrite Hf2 in P20.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 2)] 10%nat [true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* +0xeac for any flush but Z_FINISH: on to the Z_OK return +0xeb4 (Defl6_5bp.bd_e for Z_FULL_FLUSH) *)
Lemma bd_e8 : forall regs m,
  getr regs 2 = zw SP -> getr regs 11 = zw flush -> 0 <= flush <= 5 -> flush <> 4 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xe54)) : word) m s6p_rom)
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2 P11 Hfl Hf4. open_min.
  run8 [(2, EVar 33%nat); (11, EVar 34%nat)] 4%nat [false] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* the _tr_align call at the DI level (as Defl6_5bp.call_tsb; a leaf, no frame) *)
(* ------------------------------------------------------------------ *)

Lemma ta_keeps : forall X,
  ds_window (tr_align X) = ds_window X /\ ds_prev (tr_align X) = ds_prev X /\ ds_head (tr_align X) = ds_head X
  /\ ds_strm (tr_align X) = ds_strm X /\ ds_w_size (tr_align X) = ds_w_size X /\ ds_hash_size (tr_align X) = ds_hash_size X
  /\ ds_lit_bufsize (tr_align X) = ds_lit_bufsize X.
Proof.
  intros X. rewrite TrAlign6p.tr_align_eq.
  assert (K : forall s v l, ds_window (send_bits s v l) = ds_window s /\ ds_prev (send_bits s v l) = ds_prev s
                /\ ds_head (send_bits s v l) = ds_head s /\ ds_strm (send_bits s v l) = ds_strm s
                /\ ds_w_size (send_bits s v l) = ds_w_size s /\ ds_hash_size (send_bits s v l) = ds_hash_size s
                /\ ds_lit_bufsize (send_bits s v l) = ds_lit_bufsize s).
  { intros s v l. destruct (Z.ltb_spec (Buf_size - l) (ds_bi_valid s)) as [T|T];
      [rewrite send_bits_flush_eq by exact T | rewrite send_bits_keep_eq by lia]; repeat split; reflexivity. }
  assert (KB : forall s, ds_window (bi_flush s) = ds_window s /\ ds_prev (bi_flush s) = ds_prev s
                /\ ds_head (bi_flush s) = ds_head s /\ ds_strm (bi_flush s) = ds_strm s
                /\ ds_w_size (bi_flush s) = ds_w_size s /\ ds_hash_size (bi_flush s) = ds_hash_size s
                /\ ds_lit_bufsize (bi_flush s) = ds_lit_bufsize s).
  { intros s. unfold bi_flush, put_short, put_byte. cbv zeta.
    destruct (ds_bi_valid s =? 16); [|destruct (8 <=? ds_bi_valid s)]; repeat split; reflexivity. }
  destruct (KB (send_bits (send_bits X 2 3) 0 7)) as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  destruct (K (send_bits X 2 3) 0 7) as (C1 & C2 & C3 & C4 & C5 & C6 & C7).
  destruct (K X 2 3) as (D1 & D2 & D3 & D4 & D5 & D6 & D7).
  repeat split; congruence.
Qed.

Definition Fta : franges := [(S, ds6p_SIZE); (PB, PBL)].

Lemma call_ta : forall regs m1 m X (ra' : word),
  DI m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_align X) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_align) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (tr_align X)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ (forall r : reg, reg_in r TA_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' HDI Hret HBI Hroom P10 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  unfold mapped, DEFL_K6p, DEFL_FR6p in MF.
  pose proof (DeflKit6p.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (wf_lbs _ HWF) as Wlbs.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apartF 1%nat 5%nat A15.
  assert (HBRH : BRH Fta S p PBL).
  { unfold BRH, Fta, ds6p_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. intros x Hx; cbn; lia. }
  destruct (TALIGN Fta m m S p PBL X ra' regs HBRH Hret (BR_self DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc _ Fta _ _ _ _ _ _ HB)
              HBI Hroom P10 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6P_TR_ALIGN in Hms. symex_pc_lit_in Hms.
  destruct (BR_back DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) Fta mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Fta, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; apply DeflKit6p.in_Fd; unfold DEFL_K6p; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|].
  assert (HFM : forall x : word, in_franges Fta (bv_unsigned x) -> m x <> None).
  { unfold Fta, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx]. }
  destruct (ta_keeps X) as (Kw & Kp & Kh & Ks & Kws & Khs & Klb).
  split.
  { split; [exact HB2|].
    split; [| rewrite Kws, Khs, Klb; exact (conj Ews (conj Ehs Elbs))].
    rewrite Kw, Kp, Kh, Ks.
    eapply (DeflKit6p.RZ_agree _ _ _ _ _ _ _ _ _ _ _ HH m1 m m' _ _ _ _ Fta HR Hag); try exact HGR'; try exact HFM.
    - unfold Fta, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; apply DeflKit6p.in_GDo; unfold DEFL_K6p, DEFL_FR6p; lia.
    - apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 3%nat A13. apartF 3%nat 5%nat A35. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 4%nat A14. apartF 4%nat 5%nat A45. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 8%nat A18. apartF 5%nat 8%nat A58. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 7%nat A17. apartF 5%nat 7%nat A57. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia. }
  split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out DPImg.psegs Fta m m' a w v Hag); [| lia | lia | exact Hc].
  unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* the prologue's checks (+0x78) for any flush 0..5 and no input        *)
(* (Defl6_2p.pro_b, which asks flush in {0, 3, 4} and no input -> FINISH) *)
(* ------------------------------------------------------------------ *)

Lemma sx32_of_modp : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> szwrap 32 (x mod 2 ^ 32) = x.
Proof. intros x Hx. rewrite szwrap_mod by lia. apply szwrap_small; lia. Qed.

(* as Defl6_2p.pro_b, and a5 holds the old last_flush (lw 76(s0)) for the RANK test *)
Lemma prob_blkh : forall regs m1 m X,
  DI m1 m X ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status X) ->
  0 <= flush <= 5 -> (flush <> 4 -> ds_status X <> 666) ->
  0 <= ds_status X < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> 0 < cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_pending X < 2 ^ 63 ->
  0 <= cs_next_in (ds_strm X) -> INP + cs_next_in (ds_strm X) < 2 ^ 63 ->
  (cs_avail_in (ds_strm X) <> 0 -> 0 < INP) ->
  - 2 ^ 31 <= ds_last_flush X < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x70)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xe4)) : word) M s6p_rom)
    /\ DI m1 M (set_last_flush X flush)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 12 = zw (ds_pending X) /\ getr R 13 = zw (ds_status X)
    /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 14 = zw (cs_avail_in (ds_strm X))
    /\ getr R 15 = zw (ds_last_flush X)
    /\ (forall r : reg, reg_in r [9; 12; 14; 15; 22]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6p_E8 ()) [] "#:s?p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003ng005NS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006WS1Cg007fS1Df2f1f0O<g0096S1E!tJ%9PS1Ff4g00:QS1GQ!uQ$;4S1H!tY$S1Ig00;RS1Jg00;nS1KQ15Q1IO2dO3O2g00<QS1Lp,1SO1O3Q!s~$Q1Ff5Q!st$Q1H!v0/MQ1JQ!sj&M!sj&Q1Lg00=US1N!u/$!sY$!vH$OO2S1PO1S1Q!t%/6!t%1!wX$RO1S1S!t+-S!t+0>2S1Tp,1p!tU%U!su/7!su-1!su&VO1S1W!su-W!su,p,5flush!uf18!sl12!s+$!ul&XO1S1YO1S1Z!sy-Z!tp0?8S1[f5O1O1O3g00@RS1\g00@mS1]g00AIS1^!tI+2S1_Q1]!s6'!tD$!u/$`O2S1aO2S1bg00AgS1cQ1Eg00B@S1d!sV0!z\$eO3S1fO1S1gQ!sQ$Q1dQ1[f8O1!v~'!uD+!s/%!w0$h!tv$!s$&S1iO3O1!zk%Q1\Q1]Q1^!sl&!y:$B^S1j!s7&g00C:S1kQ1M!vK'!s%+!vN&lO1S1mO1S1nO1S1oO2S1pO2O2!t'+g00CWS1qg00E3S1rf9!s`%sO2Q1jQ1sQ!sW-j!sW%FKS1tQ1rf:!sR%u!sR&uQ!t'5GhS1vf;O1!sJ&!s2$Q!u'0!ti$wO1S1xO2S1y!si%!sf&ICS1zQ1rf<!vA$2Q1jg00J^S1{g00K;S1|!}e$O1Q!sN%=!sN'yO2!wO-qQ1rf>O1O1Q1^O3O1!uD%Q!se+O2S1}!w@/g00L@Q1p!w/$L]S1~f?!u=+!s2$!ue&f?Q!#3NGQ1CQ1DfBfAf@O<Q!zS$N;S20g00O<S2!y>+2!yD12!xI1!yV+2Q!{v$22O1S23!y^024!s5/!s9%5!t,7!s/$24O1S26!sW37!t^9!sO58g00PC!ul=O6S29!v91g00QLS2:g00QiS2;!sV$O1Q1eO2S2<fBfAO;!vA%SHS2=!v}MCfBg00TQS2>fA!x&$UkS2?!s2&WCS2@fAO1Q1rfAO1O?!x[$EQ1dg00X[S2A!sD$2A!t`&O3!sG/Z5S2B!sG%B!sG-!yy$2;!s?%!uB'O3O2O2!}l$[RS2CQ1=Q1=Q2CQ1A!s%$\g00[lS2DQ21g00\oS2Ep,2fxfGQ1GQ1;!wF-!xi2!#3P12Q1m!wU,F!wf1!s='GQ1JO3S2HfEg00^0S2IO5Q!tA'1!tA42!t241Q!t&;J!t&&Kf0Q2IO5S2L!vW&!|#NFf0g00_;S2MfD!#7G+!|9'`ZS2N!sh,!sE%!sf$f1O5S2O!wo'<Q1F!uF&!{Z$22O1!tn&PO2S2QQ1LQ1vfD!u4$3!s]9Z!sX&RO2S2S!sX$[!sXAS!sX&TO2Q1UO3S2U!sO9W!sO&V!#;K3S2W!u;;12Q1lO1S2X!uC+YO2S2Z!ti$qQ1r!tl&!tn<H!y;$!sb&[O2S2\!sb$~!uM,6Q15O1S2]!#;0$aeS2^g00bES2_!wc$cLS2`Q2]!#=907O1S2aO1S2b!t,&cQ!sM%2P!s/'Y!s/'[Q!sh32Q1VO1!ti+dg00clS2eQ2]!|T$!s$&S2f!|[$dLS2gO3S2h!u[,3f1O2S2iQ1FfIf1O2O3!#7q$i201rpB1120!}D%!s$/i211MpB0121O2i221R!s3$2O2f0Q20Q21Q25Q27Q28Q!#4o2Q2<fDfCO;Q1\Q!#4NNFfEQ2>fDO1Q2?!s,%@!s,$!x0&!#4?+Q2A!sF%!#4:5Q2B!sB%!#456D!#456!tvSGfFQ2>fE!tv%!s,$@!s,$1rfE!tv4E!tv>E!tv;E!tv5Q!#5~6Q2D!wR$!#4Y%KQ2HfIQ!#4m$!#3nUJf0Q2MfH!#3i1Q!#3H-!#3''H!|a3!~k+!s@-!~H%!}s/!}N/H!}N5!}1+!sk'2]Q!{6+!{,%M!{,/!{$;!z{'!zv/!xRNIfHQ2>fG!xR%!s,$@!s,$1rfG!xR4H!xR>H!xR;H!xR6!s{/I!s{>I!s{;I!s{3!yMGOQ2HfM!yM]N!yM%L!yMHL!yM<L!yMKL!yM>L!yM<Q!yMZ!wW+K!wW>L!wW;L!wW4!s]/M!s];M!s]1!x4GSQ2HfQ!x4]R!x4%P!x4HP!x4<P!x4KP!x4>P!x4<U!x4aBfO!w9;P!w91g00dl!#;/CRfQf=!#Bf&f1S2j!sY/fR!sR'fQO8!sK%g<S2kQ21!sB%fQO4!s>%hFS2lfQO1!s5%i]S2m!sM'p!sM,jfS2n!tY+fR!v]$g00kmS2o!sz%g00m1S2p!wK&ofRg00n9S2qp,1pO1Q2<O3Q1<!#Oj&@!sr&0O1g00oFS2rQ1?O1S2sO3O1S2t!sP+fTf1O1Q!s?%!#?-&31x!wO$3!wK1!tK$!v,1S!v,+R!v,$Q!v$%!s=$fR!uY$Q2lfR!u{$Q!uv%!sV'!sC%!uq-S!uV+!sf$Q!ug-SQ!ub4!u;/U!u;4!u65!}$GXQ2HfV!}$]W!}$%U!}$HU!}$<U!}$KU!}$>U!}$<Z!#<]Z!xj1U!xj+T!xj/V!xj$U!xj+U!xj/V!sV$U!xj5V!xY+V!xj3V!xjAX!xjG!tl+W!tl$V!tl+V!tl/W!tl$V!tl5W!t[+W!tl3W!tlAY!tlD!zVG\Q2HfZ!zV][!zV%Y!zVHY!zV<Y!zVKY!zV>Y!zV<^!zV[!xH$Y!xH$X!xH+Y!xH/Z!xH$Y!xH5Z!x7+Z!xH3Z!xHA\!xHE!tW%Z!tW/[!tW$Z!tW5[!tF+[!tW3[!tWA]!tWB!ywG`Q2Hf^!yw]_!yw%]!ywH]!yw<]!ywK]!yw>]!yw<b!yw[lf\!x3/^!x3$]!x35^!wz+^!x33^!x3A`!x3C!tK+_!tK$^!tK5_!t:+_!tK3_!tKAa!tK@!yVGdQ2Hfb!yV]c!yV%a!yVHa!yV<a!yVKa!yV>a!yV<f!yV[!x#$a!x#$`!x#5b!wn+b!x#3b!x#Ad!x#A!t62c!s}+c!t63c!t6Ae!t6>!y5GhQ2Hff!y5]g!y5%e!y5He!y5<e!y5Ke!y5>e!y5<j!y5[!wj-e!wY+f!wj3f!wjAh!wj?!sh%g!sy3g!syAi!sy<!xcGlQ2Hfj!xc]k!xc%i!xcHi!xc<i!xcKi!xc>i!xc<n!xc[ofi!wU3j!wUAl!wU=!sf%k!sfAm!sf:!x;GpQ2Hfn!x;]o!x;%m!x;Hm!x;<m!x;Km!x;>m!x;<r!x;]m!wBAp!wB:fV!#cLOpfoQ2>fnO1Q2?!s,%@!s,$1rfn!#cL%g00ohS2uQ21fpg010kS2v!ti&1HQ13O1g0123S2wg012RS2x!s8$31S2yQ1dQ2>fo!$&b$14CS2z!s:/O7!w<$!t'+5US2{!t''MQ2w!s%$xO1O1S2|Q!sw&?!sc%Q!sr&?!sr96[S2}!sr-!se+@!se1@!se-g017aS2~!sj$Q!$0}&!v[&1SQ1r!sS$6!sQ%8lS30!sQ$!sH$!sD'!#Z$$1:5S3!sA33!sA%;GS32!wmMqf!sg+<g01<TS33!sK$!vf&!uy&!uA&!sQ'5!y|/!}KGuQ2Hfs!}K]t!}K%r!}KHr!}K<r!}KKr!}K>r!}K<w!}K[!yo$rQ!{c3!z`'!yt'>fq!yt/!s5&!z[/sQ!{J0!{=-r!{=1r!s`6!{8:!s`0@!s`0!{3$s!{39r!{3&Q!{-%s!zk+r!{-&Q3!s<3!w4$!z|Otfs!sb'<Q!zw-r!zw%!s,$!u$$!sL'!zw1!us+t!vU<s!vU1s!vU3t!vU<!s`0@!s`0!vU$t!vU9s!vU1t!v?+s!vU-!s<1!vUTuft!sb'!vU0s!vU%!s,$!u$$!sL'!vU-!~LGyQ2Hfw!~L]x!~L%v!~LHv!~L<v!~LKv!~L>v!~L<{!~L`v!z1<u!z11u!z13w!z1<v!z11v!z13w!z19v!z11w!ys+v!z1-!s<1!z1Txfw!sb'!z10v!z1%!s,$!u$$!sL'5!}^7x!uq<w!uq1w!uq3x!uq9w!uq1x!u[+w!uq-!s<1!uqTyfx!sb'!uq0w!uq%!s,$!u$$!sL'5!|zO}Q2Hf{!|z]|!|z%z!|zHz!|z<z!|zKz!|z>z!|z;p+01@!|}`z!yP<y!yP1y!yP3{!yP9z!yP1{!y:+z!yP-!s<1!yPT|f{!sb'!yP0z!yP%!s,$@!s,$!sL&5!|A0!u5$|!u59{!u51|!tw+{!u5-!s<1!u5T}f|!sb'!u50{!u5%!s,$@!s,$!sL&5!{]Lp+01BQ2H!y/$!{c\p+01A!{f%~!{fH~!{f<~!{fK~!{f>~!{f?D!{f[!xu$~!xu9}!xu0!vl$!xb+~!xx,!s?5!x{S!w1$!wt%!sh&!y%0~!y%%!s,$@!s,$!sL&5!{6,!tq+A!tX'!sv$!tt1!sB4!twWB!sp$!sk-!tz/!s:&Q2?!s0+@!s0'!sX,5!{/NF!{/&D!{/`E!{/$p+01C!{2G!sO$!{5;!sC2!{8@!sR,!{;8!sq/!{>8H!{>Z!x}+C!xa/B!x}1D!sB/C!x}ZE!wc%!sk,!x}3C!x}+C!x}+C!x}+C!x}+!te+E!te/D!teZ!v\$E!sk-!te3D!te+D!te+D!te+D!te%!zbJJ!zb&H!zb`I!zb+G!zbKG!zb?G!zbNG!zbAG!zb?L!zb[1!ub&!x\,F!x\ZI!wD%!uB,!x\3G!x\+G!x\+G!x\+G!x\&!tGUJ!tL$!sm&H!tG6H!tG+H!tG+H!tG+HO1O5!y{JN!y{&L!y{`M!y{+K!y{KK!y{?K!y{NK!y{AK!y{?P!y{[!x>QL!tW$!t~&J!x>$1\g01=^S34!sG$O1Q1\!sz&!s6+Q2ng01>mS35!t1@!v#-8!wT$!si%!v]%o!xL%!$o0'CO2S36Q1CO!#hU2p+01N!#y&@!zD1L!zD+L!zD+L!zD+L!zDNR!zD&P!zD`Q!zD+O!zDKO!zD?O!zDNO!zDAO!zD?T!zDW!sT%f0Q!yX%N!yX2O!yX'Q!ySIN!yS'P!sd%!yS-OQ!yF=Q!$#JB!t`,P!t`RO!t`'Q!sd%!t`-P!t`>R!#{0>!z~1P!z~+P!z~+P!z~+P!z~NV!z~&T!z~`U!z~+S!z~KS!z~?S!z~NS!z~AS!z~?X!z~_!y7,R!y7RR!y7'T!tp%!y7-S!y7>U!$%AB!tNKS!tN'U!tS$!tN/T!tN>V!#}?<!z]1T!z]+T!z]+T!z]+T!z]NZ!z]&X!z]`Y!z]+W!z]KW!z]?W!z]NW!z]AW!z]?\!#6]_!x}LU!x}'W!xT$!x}/W!x}>Y!$'>A!w~%!sf=Z!$'>:!yc1X!yc+X!yc+X!yc+X!ycN^!yc&\!yc`]!yc+[!ycK[!yc?[!ycN[!ycA[!yc?`!yca!x=$Z!x=>]!x=I[!x=+[!x=+[!x=+[O1O5f0!sZ2\!sZ+\!sZ+\!sZ+\!xq$!v/&d!#{E'!tb$!#f,$:Q1M!$cX,2S37!va,!sX+?!sX-!$d+7!#g'%!sM-B!sM2g01@7S38g01AES39!tp&]O1O1Q!s5%!sW&1S3:!t'/1{g01B^S3;g01C>S3<Q1dg01C^S3=!sm/O2O1S3>Q1t!s</S3?O2Q1{Q3;Q!sa$Q!s\%!t<'O2S3@O1S3A!s_&!tU,BO2S3C!tZ&]Q1^Q!sr%]Q3AQ3>!y4/!|vJc!|v&a!|v`b!|v+`!|vK`!|v?`!|vN`!|vA`!|v?e!#NXY!z|5_!y{$!zj=`!zjI`!zj9Q38Q!z`+!uH$Q!zQ3!yd3!uq+!zB$D!zB,!s<$S3EO2Q!ya2E!ya,D!ya0!uH8a!uHIa!uHFa!uHKa!uH,F!uH,!s<$S3G!uH5G!uH,FO!|%Sg!|%&e!|%`f!|%+d!|%Kd!|%?d!|%Nd!|%Ad!|%?i!|%g!y?$c!y?Id!y?Fd!y?Kd!y?,H!y?,!s<$S3I!y?5I!y?,H!{_>!tw$e!twFe!twKe!tw,J!tw,!s<$S3K!tw5K!tw,J!{6Rk!{6&i!{6`j!{6+h!{6Kh!{6?h!{6Nh!{6Ah!{6?m!{6g!xn$g!xnFh!xnKh!xn,L!xn,!s<$S3M!xn5M!xn,L!ze2!tN/i!tNKi!tN,N!tN,!s<$S3O!tN5O!tN,N!z<Po!z<&m!z<`n!z<+l!z<Kl!z<?l!z<Nl!z<Al!z<>21!z<]!xE/k!xEKl!xE,P!xE,!s<$S3Q!xE5Q!xE,P!yk0!t/;m!t/,R!t/,!s<$S3S!t/5S!t/,R!yLM23!yL%21!yL_22!yL'20!yLJ20!yL>!sC/!yLC!sR&!yL;!sq+!yL85!#4b_!w~8o!w~'!w{,!s9&!wx2!sE'!tp&!x++!sx3!sF'!s&$2!sf61!sfB1!sf,!y'J7!y'&5!y'`6!y'+4!y'K4!y'?4!y'N4!y'A4!y'?9!y'[!w]13!w]B4!w],g01E9S3T!#;O,>!wF$!sg%d!$<8$!w`&!$Q`9f0!$QS'!wC$!t&$7i241z!tr$4frQ37fEO6!st,6!$RV<37!su0!tX$O7Q!tr0?!t7+!tr08!$H-1!th,!sW$7!sq%!tc&o!#F6+fB!tj/7!$Ht3!sN'!st06!tg7@!t6+!tg09!$?p1!tg,!sW$8!tg0l!#?g+f?!tg/8!$@^3B!tg2!tM,O7g01EU!|EC!|'%p,2ra!|R/,2HH!|>%!~S&C!sD$!yj$!sN&yO2S3UO2S3V!sN-^p,1SO2S3W!s5${p,1S!%W06!s+/V!|@&!s$0S3XO!%a1$S3YO2S3Z!t4'jQ1^!yT+!{L%1{!ye,37!s^&O2S3[!ti/!xE+!s[,{!s[7\!s[1}!s[3!wJ'!#]f%!#D['2!sj-]!sj1q!sj3!$ec,!s[,^!s[0!%kc'2S3_!s^&!s:'!vq02X!vS,`O2S3a!vV&bO2S3c!s{/g01FhS3d!xq$!t%%e!t%&!s;+Q3CO2S3f!te+g!tb-!%e:,3h!wR${!s;,!{k&3:!v%0iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3!yo$\Q3VQ3p!#8wI?!#8w%=!#8w_>!#8w'<!#8wJ<!#8+3!#8w,!sC-!#8wC!sR%!#8w;!sq'!#8w7A!$,MZ!w$$1\Q3ZQ3o!w1JC!w1&A!w1`B!w1+@!w1K@!w1?@!w1N@!w1A@!w1?E!w1[!w$$1\Q3[Q3n!w1JG!w1&E!w1`F!w1+D!w1KD!w1?D!w1ND!w1AD!w1?I!w1[!w$$1\Q3\Q3m!w1JK!w1&I!w1`J!w1+H!w1KH!w1?H!w1NH!w1AH!w1?!%]&Z!w$%1\Q3]Q3l!w1JO!w1&M!w1`N!w1+L!w1KL!w1?L!w1NL!w1AL!w1?!%ZfZ!w$%1\Q3^Q3k!w1JS!w1&Q!w1`R!w1+P!w1KP!w1?P!w1NP!w1AP!w1?!%YcZ!w$%1\Q3cQ3j!w1JW!w1&U!w1`V!w1+T!w1KT!w1?T!w1NT!w1AT!w1?Y!w1[!w$$1\Q3gQ3i!w1J[!w1&Y!w1`Z!w1+X!w1KX!w1?X!w1NX!w1AX!w1?]!w1[gQ3ig01Gn!#Olabp+02B!%2$Np+02\!x$&>!wB$!$+i&!s0%@!s0'!v<%Z!%n`&!#RI'\!%%ND!t,$O1O2!#V,/[!#TD%!ss2!$vu8!si4?!si>!$ma8!si4@!si3~!si+!$ed6!sT'!$eg/2\!sI$!sE-!$]u+!sB5!yj$!$OwP2]!t`&!sk+!$U712!$2>'2!$2>'2!$2>'!sX$!%2-Rp+02a!~#&_!~#``!~#+^!~#K^!~#?^!~#N^!~#A^!~#?c!~#Z!zD+^!{|I]!{|4]!{96_!{|?^!{|4^!si9!{|=^!{|4^!{|6_!{|<^!{|4_!{`/^!{|1!sB4!{|W`!t`&!sk+!{|3^!{|+^!{|+^!{|+^O!%33:!t'$!w6?_!w64_!w66`!w6?_!w64_!w66`!w6<_!w64`!vr/_!w61!sB4!w6Wa!t`&!sk+!w63_!w6+_!w6+_!w6+_O!%3lRp+02e!#42%c!#42_d!#42'b!#42Jb!#42>b!#42Mb!#42@b!#42>g!#42bb!{,?a!{,4a!{,6c!{,?b!{,4b!{,6c!{,<b!{,4c!zi/b!{,1!sB4!{,Wd!t`&!sk+!{,3b!{,+b!{,+b!{,+bO!%4h8!t%$!vI?c!vI4c!vI6d!vI<c!vI4d!v,/c!vI1!sB4!vIWe!t`&!sk+!vI3c!vI+c!vI+c!vI+cO!%5@Pp+02i!~N&g!~N`h!~N+f!~NKf!~N?f!~NNf!~NAf!~N?k!~Ncf!z@?e!z@4e!z@6g!z@<f!z@4g!y|/f!z@1!sB4!z@Wh!t`&!sk+!z@3f!z@+f!z@+f!z@+fO!%606!t#$!u\<g!u\4h!u@/g!u\1!sB4!u\Wi!t`&!sk+!u\3g!u\+g!u\+g!u\+gO!%6WQ2m!|t&k!|t`l!|t+j!|tKj!|t?j!|tNj!|tAj!|t?o!|t[!yS'j!yS<i!yS4k!y7/j!yS1!sB4!ySWl!x7%!sk,!yS3j!yS+j!yS+j!yS+jO!%7%72l!tj/k!u-1!sB4!u-Wm!sp$!sk-!u-3k!u-+k!u-+k!u-+kO!%7%O31!{Y&o!{Y_30!{Y+n!{YKn!{Y?n!{YNn!{YAn!{Y>33!#]+Z!x}'n!xa/m!x}1o!sB/n!x}Y30!wc%!sk,!x}3n!x}+n!x}+n!x}+nO!%7%230!te/o!teZ!sp%!sk-!te3o!te+o!te+o!te+!%dy%!zbJ5!zb%33!zb`4!zb'32!zbJ32!zb>!sC/!zbC!sR&!zb;!sq+!zb87!zb[1!ub&!x\+31!x\Z4!wD%!uB,!x\232!x\'!s0%@!s0'!sX,!%7%W35!tL$!sm&3!tG63!tG+3!tG+3!tG+3!$qGL39!y{&7!y{`8!y{+6!y{K6!y{?6!y{N6!y{A6!y{?;!y{[!x>Q7!tW$!t~&5!%7%%!%0J$37O!%0J/!s6&!$y0K!uV$8!wJ$!sd%!vS%o!xB%!$s1;39!%6jM!tb$!z,%7!z,+7!z,+7!z,N=!z,&;!z,`<!z,+:!z,K:!z,?:!z,N:!z,A:!z,??!z,W!sT%!%6j&39!yF2:!yFR9!yF';!sd%!yF-:!yF><!%6jK3;!t`R:!t`'<!sd%!t`-;!t`>=!%6jK!t`$!z~%;!z~+;!z~+;!z~NA!z~&?!z~`@!z~+>!z~K>!z~?>!z~N>!z~A>!z~?C!z~_!y7,=!y7R=!y7'!x1$>!y7/>!y7>@!%6ji!v2$!tN$!s}$?!tN/?!tN>A!%6jI3?!z]+?!z]+?!z]+?!z]NE!z]&C!z]`D!z]+B!z]KB!z]?B!z]NB!z]AB!z]?G!#6]_!x}L@!x}'B!xT$!x}/B!x}>D!%6jD3C!sf>E!%1SG3!%]2'3!%]2'3!%]2'3C!ycNI!yc&G!yc`H!yc+F!ycKF!yc?F!ycNF!ycAF!yc?K!yca!x=$E!x=>H!x=IF!x=+F!x=+F!x=+FO1O5g01I>S3q!w]C!$2H=!&:|&!s%%|O1S3rO1S3sO1S3tO1S3ug01JMS3vg01K8S3wQ3u!sV&3uO1S3xO1S3yO!';_$H!':3$3zQ1IO2S3{g01KPS3|g01L5S3}Q1dQ3wQ3;Q1jg01LTS3~Q3uQ3zg01M6S40!sH$zO2S41Q3yQ1IQ!s:%!sw$42O<g01MPS43!$ch13!%`g$2S44O1!$Wa%3;Q44O1O2Q43Q3@O1S45!sA'AO2S46g01N5S47Q1MQ1xO2S48!'>Y&MO2S49!$XS&x!uX&^Q1y!x^'S4:!s/';!sN'!s\$<g01N]S4=g01O9S4>!t,%f1O3pB0000i252Ha!yT$5S4?Q4<Q4=!si'!t-+!y/$5S4@Q!to&oO2S4AQ!td,o!td,pO2S4B!t^'C!s/'D!t&&!tR&o!tR,!tL'E!tL1p!tL3Ff1Q40g01O]g01PC!u]'O2Q49eS4GO1S4HQ4Cf4Q!s3%IQ4:Q2eg01PdS4JO1g01QPS4KQ!s3&R0S4LQ1d!s3%NS4M!s3+lS4Ng01SPS4O!s;'T;S4Pg01TZS4QQ4Qg01U:S4Rg01UZS4S!%<]$VES4T!yT,Ug01VhS4VQ!s<%!yV%WO4g01WOS4XO7g01WoQ!t6&Q4RO2S4Yg01XQf0f2Q40Q2^g01YCS4ZO2S4[Q1E!s9&cf0f!ux$ZO3dg01ZO!t2$^f1O3O4S4\i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3{f0i297__arith!s<$9i2:7__sat17!s7$:i2;!s7&5!s7$;i2<!s7&4!s7$<!s='=!s=&6!s7$=!se'>5cstr0!s5$>i2?4cstr!s4$?O4O>Q2o!#3N$g01ZnS4]!uL$dg01[KS4^g01[gS4_!s<%O2S4`Q3ug01\GQ1!'D1%2sp!#4/0O6S4ag01]TS4b!s`%!yY$^O4S4cO4S4dO3g01^4S4e!sF&4dO3!#6<$1!$be$!#k/%g01^QS4fQ1;f0O2S4g!{g%4gQ3aO2O2S4hf4f1!'TS%2S4iO2i2@2Hx!{U$@!s+$!t#$4h!#7=/K!#7=0!sQ$!#7=$!#6^_3xQ3vQ3w!s/$!#5|,lO1S4j!zS&kQ3|Q!#5r0Q3~Q3xQ4j!#5T%4jO2!#5e&2O<Q!#5U4I!#5U&l!#5U/l!#5U$5Q46Q48Q4;Q4?Q4@Q4AQ4DQ4EQ4FQ!}t$Q!}m'!}[$Q!}c&Q!}^&Q!}Y&Q4N!|?,PQ!}E$Q4RQ!};$!|x&!tz$4VQ4WO4Q4XO7Q4YQ4\!{p%!{d%!{[&4kf!zI%9!z^%!z{%!{//!z|/!zs%!zk6Q!zf'Q4^Q4`!vW$aQ!yr%mO3Q!ym,m!ym1!$iv+!y_/f!y_%nf6f1Q4i!#=|%!yQ/n!yQ0M!yQ:g01_;!yG3HPO4!#7Y$p,1SO2g01`F!sK=!$m$,g01aT!sP83hg01b`!sl9!'Tg'1clS4!#kk$!y&$1jQ!s5+!'TA&OO2S4pO2!t<$e5!sxCfAS4q!sx1!s5'Q!sm+gI!|OSp,2HFO:g01hXS4r!$on&!']m,2!s%1!&wC&!s$$S4sO2S4tQ4sO2!sT7!s%2:!sc/!sk,!&B<$1]!sh1!'T?1!sq21Q22!st7!s$,Q4t!v5&i2S4v!#F1+Q!tD%wQ1^!sE%RS4x!yz$dQ!s<%3S4yQ1cQ4!&:#$!sD+!si+R!t/$!sP%z!sP$zO1Q4r!sN3S!t9%{!sQ&|Q1}O2f0Q4|g01j2!sU3T!s}-}Q1}f0O3i2A2UZ!{x$Af0O1!t<$|O1g01jLQ!sM$p+03Ef0O!#?V$!sN&i2B1si2C1ei2D1nn200112B00021012C1012D!~@$BQ4rQ4y!tj$g01jf!#t0$3S!#|c:3RO1p+02DO7g01l2S4~!sY,!$vD023O1S50O2S5!#E:$!$u`/!%%q2!vv%!%/8%5g01m4!t#&T!tZ<S!tZ%EO7Q!tU+T!tU1IO2S52Q3sQ4{!s}$n@!sO&U!s}<T!s}%F!s}/U!s}1^O2S53!uL&!'^\1!x<+O2O5!%$R%53!yx$!st'Wf0!sb=V!sb'!x?$4f0!#=--oK!#4Z+1S54O6!s|,V!to,!t'<U!t''g01ol!t]'!v%<V!v%%H!v%/W!${u39O1S55O2S56Q3s!%/T'!u@&5g0219p+03X!#4E'+03Wp+032O5!t#,X!%$d1hO1S57O1S58O2S59!uL$v!sb$!s}&2Ip+03Y!s}/Xp+033!s}/Y!%%c41Q2aO1S5!#4C%S5;O2S5<!u3$~!sl$!t/&3\S5=!sn&ZQ!sH/YO1g024fS5>!s8,!#8/%2:Q1I!{I$sO1S5?O2S5@O2S5AO2S5Bf0!#?U%5BO2O8Q2CQ4K!';n$5CQ5C!#SU&>Q5CO1S5Dg025FS5E!tW&[Q1LQ5<O1S5FQ3sO4g026FS5GQ5Cf!|~$HO!'?t%g026hS5If0O1Q!tx+Z!tx+!w|%JO2S5KO3O2i2E2bs!z7$EO2g027e!sZ-5J!#AH5Z!yh%S5L!#AH-5L!#AH:7!tF,M!#Mz+55!#Mz'!t]%N!#Mq%5O!s/'P!#Mz/55!#Mz35Q!#Mz/!sn%R!#M}/5S!#OK&OO2S5T!#OK,O!tO+4!#N['S5U!s/'V!#OH0O!tL5W!tL04!#OH25X!#D<85Uf7Q4GO1Q5Of:!s0%!#DPh!#4T$YQ4Vg028LS5Z!sB-MO2S5[Q10!}u$O3S5\!#Dv%S5]!#Dy;5N!#Dy&i2F!#Lj$21!s7$Fi2G!#L{%!#E=$G!#ECFi2H!s[&8!s7$H!sa%i2I!t'&!t<%I!t1%!s+$!#Eq&3!#K{&^Q5K!x&%5K!xc$!zw$8o!zw&[O!|C$!sI$!{y&:KS5^Q55!{x,[!{D$O2O2!s7,O3g02;SQ1C!#B2-!#N73p,2HLO!#Wv&!%1w,g02<b!#[|bxO1Q3u!#LL%!s7,!#LQ+3O1!#T9$5_!#LN8!s['!sS'!#[-%!s4%O2S5`!#[`$Q41!#L`7!%jr%S5aO1S5b!~A-a!s>%c!~D65MQ5PQ5QQ5SQ5TQ5VQ5WQ!{h1g02>1S5d!w7&g!wH&S5e!}H'!s>'O2Q5R!xY'!wx'i!sV+f!|w-!}a$gf2!#Xq$5hQ4Cf5!s3&iQ5Uf8!s3&jQ5Of;!s3&k!}#k!vs,lQ4VQ4U!#NYB5_!|^,J!{Y&2!s7$J!{_-H!|A-!#Np:!|H&!s\-F!sn-!#O6'!#S-&uQ2wQ3yO1S5m!yc%3zQ2bO2S5n!#S-9!y;&Q5mQ2b!y]&2bO2O<Q5bQ!xu[Q5eQ5gQ!wq$Q!wj$Q!wc$Q!w\gUQ!#]/'!tx$!wTCn!#S//!wIzO@g02>b!#SL%!}U&g02?i!#Z|?5oQ4cO4!#T'&uQ!s7&O2Q4!&ka'Q1e!#K{%fQ1g!s1-!#nSI!$`P%3!$`P_3!$`P'3!$`PJ3!$`P>3!$`PM!sR%S5p!#nV<!$`S>3!$`SZ1fQ!#Pv-!%p'$5qQ1^!#PS-!s7%3S5rQ1cQ5r!#Pq05p!sD&s!sD$sO1S5t!x#Jh!x#&f!x#`g!x#+e!x#Ke!x#?e!x#N!%kD$5u!x#=e!x#?!';JZ!#T51cO!#T5'5vg02A=S5w!#B'$Q1d!wSJj!wS&h!wS`i!wS+g!wSKg!wS?!sC$S5x!wV@f2!#D;$y!wI9g!wI?l!#wzX0124!#S,%!wM+!%s:$5zQ!#S<-fQ52Q3sf0!#Ry'@Q1^f0!#Rb-e!sJ%Q1^!#T&+u!sl$!#Z?%f0!xL&{Q1}!tM'S5|fC!#mn$6!#Zi,^!sQ&}!sQ$S5~!tu3f!tu$6!#B0$cQ5{O1Q!+4O&!t$&6!#S:&^f2O6!sL$}!sL-S62!s{3!wn%63!s;$!#Fa%f0O2S64Q1jf0!#t3$65O2S66!t4'7p+03!sP$3!$Wz$!#Az%^O2S68Q4BO2S69g02A[S6:g02B<S6;g02CDS6<!v[&ig02DJS6=p+03kg02ENS6>!{^$`Q1dp,1S!s0%Q1P!s9'!#9n%!s=&!#Ul&!s5&!z6$h!s6,!#[H@!%qL%S6?O1S6@O2S6A!s`'^!s/4t!s\/S6B!s>'v!tB1!#D_'h!#D_&6CQ2eQ1dO!+%-%S6D!+%7+!s$%g02EkS6E!s0$G2S6Fg02H5S6GO4S6HO3S6Ig02I9S6JQ2gg02JAg02K3S6KQ1`O1S6Lg02L;S6M!#~;0!s%a5mO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6!u0$aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO4S6!x^$!yU$MCS6iQ!u\%!sG%jO1S6kQ50Q3yQ!uu+!s=%lO1S6!u:$nO4S6o!sm%Q!vc'NKS6pQ6nQ6KQ1^O1O4S6q!sJ'iQ6kQ1IQ3s!sE/r!si,4ZQ6p!sB'!sJ/s!sJ4g!sE$!uK$tO4S6u!t3055!t3$!x$-!u&%vO1S6wO1S6xO1S6yO4S6z!u9/!t&$y!tI/{!t#-MQ!vj%|Q58!v:,!sr%}O1S6~O4S70!sX-|Q5;!tY,!sK$71O1S72O4S73Q2eQ6;O1O3S74O3S75O3S76O3S77O3S78O3S79O3S7:O3S7;O3S7<Q43Q!|o$7!#WP&!|x$7>!#I5Z!#O#%42!|n'7?!#O#-42!#O#844!sV+@!#O#17A!#J,:p-!#K<$!#J30g02O=S7BQ1df1O2S7C!#J=&g02O[S7D!#JB6g02P?S7E!sB;cS7F!sB7f3O6S7G!#K@?g02QGS7HQ1dQ13O2S7Ig02QjS7J!#P9&`!#KU'S7KO7S7LQ2rQ4QO1Q7KO8!#Kj:i2K4__x1pB012Ki2L4__p!s4%LS7M!v?&1\f1Q1]f0!t6%2S7NQ1]f1!s5$!#=6,K!s+$LS7Of0Q1_!#W5'+04!yl$P!tC$!#L|}Q1]g02RQS7QQ6HQ6gO2S7RQ!s4&LO2O2eQ!#:>+!s<$hO4eQ6:!|3$IQ6oQ7;Q!#e{'iQ!#n'$6AQ6AfEQ!#CC$6A!v4$E!#9{E!&&y%S7SO1S7TO2S7Uf0!#pl%4Q7=Q!|9\7?Q!{A=!ti$!{A7SUS7VQ1dQ!{G%!x<$Wf!#Rh'O4S7X!#RmGg02T3S7Y!sr$IQ!z\&!+WT%2S7ZO3S7[g02TVS7\Q7[!#S5A!zA'M4__x!#B#$MS7!#~b&!w3'f0!}J%^Q7^O3!z4-MS7_f0!wH548!wH%O1S7`!#_6-!tD$!zJ~Q5>!y?$!#l11yO1S7aO2S7bO2S7cO2g02U=S7!ym$7cQ3v!#BN+6AO2S7eQ1j!sC%O2S7fO2Q1\Q!s<+!t//1IO2S7!{\$hO2S7i!t+%`S7jQ7eQ7f!s+$ig02VIS7k!s4$eQ40p-0Q7eO2O3Q3|!w8'jQ1df!#EN$3!s4%!xd%VoS7lQ1j!$0{$O1i2N1y!sM$N!sS%S7m!|?%!#Zt%6AO2Q7cQ7hg02WMS7n!t1'!s%/k!t=0!s19k!sS&!s~$g02X3S7o!tg+XVS7pQ1k!tg&4O2i2O1m!sc$O!s+$DS7qQ1MQ1M!#c>&MO2S7rQ7bQ7gQ!tg82:!tgE2:!tg/Q!tb'Q7pQ2:!t],!tX1s!wx%Q42Q7aQ1Ig02Y:S7t!#^k%!s%%3;Q3;!tD:3}!t>&3;f0O!#Ls&3S7u!$3;,OBOBS7vO<O6!#3te!#oT$!yx%w!#oT+7g!#oT'7h!#oT'7x!s/'y!#oT/7g!#oT37z!#oT/!sk,!#oT%7{Q4HQ7xQ5iQ4CQ5jQ5UQ5kQ5Of>!#eL$7|!#=g$!#:Q&!x0/`Q4Jg02Y_S7}g02ZKS7~!yI%[4S8!va%rO2S81Q!s?$Q!s:%2|O2S82!s:1!'[\%2S83!s9'xO2S84O3S85O3S86O3g02[]S87O2S88!tN%Q7}!so03tO!t$13sO2S89Q84O3O3Q87O2!#7e&O3O3S8:!#c<'!#7g%!s+-!#7d%f5Q!#8'-5O2S8;f5!#8'+O4S8<f2!s7,f1!sX03O2S8=!sm,!sA-4O2S8>!ss/S8?!t&1O4S8@!#93'!#A^8!#e9@5YQ7JQ7Z!#@Z&8A!#@U+!suY4VQ7I!su+B!suC!#CG8Q!#CB97O6S8C!tRA!#;h+!s/%H!tg$:O2!#;y&hO2S8DO3S8EO3Q7JQ!#vW$!#vL%wO1O3S8F!u9&O7S8G!v2`!tU&Z!tM'!xF$HO3Q7\Q8E!vH+I!vHZ!wVF8H!#>I&!vu:8O6S8JO7S8K!tT,E!yd\!#?`&S8L!v9B[Q4V!wE-;O3S8M!w@-NO8!s$'!#@U@!s+$Mi2P4__x!#Cs$Pi2Q4__x4!s4$Qi2R4__x!#\i$!+W'$Li2S4__p!#7n$SS8O!#4~8!#Za$1O2S8P!#6t$!s3%QQ1\f7!sE${f2Q1{f5f6O2S8RO!&''&!#A~+4!~|%SQ1{f6f7O2!#`v%!su$6O2f:O!&=_,!si%jQ8R!$=y%!#Mx-!s+8!#Bv'!s+$P!s+$Q!s+$R!#JD$!s+$SS8Tf0!tD$!#Yw%4;O1O1S8U!#]-$8VQ3eQ3BQ3AQ8U!#Ce5;!#Ce'8W!#Ce+fBfNp!&wV%2<p+040O!#CT$9i2T!#up%!$MS$T!#CA,!#D1-!$Eh@!#D1;i2U!t,&3!s7$U!t3-!#qj+3O6!$0x$!$0p-5DQ!$0c'jQ1LQ1{Q7QQ!#^~$lQ!#^ydi!s6+7UQ!#^HC!&Of$8XQ!#^H-!si,5f!#^618Y!#^62Q6EO3Q6FQ6GO4S8ZQ6kO2S8[Q50O2O1Q3yO4Q!$2|+Q!$2w%7QQ8ZQ6nO2S8\O3!#@f%E!#Nz5o!#Nz0qQ7:!#Mi~!#Mi$!#=d&86!#=;1S8]!#=9+X!#;NB!#:yD!#:L+g02\IS8^!#8<U[Q7\Q5Y!#4s&6S8_!#4mJS8!xg%dQ8PQ8Q!#3B+2!#>f$aQ1^O3g02\mS8b!~dAS8cf0Q!#N@-f?fKO4S8d!tG$!#Uk~!$Nu%d!#U^&nO2!s1'!#_A%2S8eO3O1!yw4q!yw1rQ79!#Us/!#m3%Q1^f3Q!#r8-!#la&!#UB+S8f!zZ~!$$g_5Y!y;0!$$_<}!$$_BS8g!s/$!#S@c1^Q5AO2S8hQ7!vr$5A!#Rx%6!$52&!sF%iO2S8j!s?0!#Rp/eO2S8kO2S8lO2S8mO2S8nQ7jQ68Q8i!s+$mQ7kQ68Q68!#Ri%68!#RiA7m!xc%!#PT&^O2S8oQ5AQ8lQ!#R=^!#QU'7rQ5@Q8k!#QJ_!#Pq-5?Q1eQ!#PlM7u!{B$e!uZ'!vg$pO<S8qOBOBS8rO<O6S8s!{<H!#PG$!wO%t!#PG+8kO2Q8m!#P6%8u!s/'v!#P?/8k!#P?38w!#P?/8l!#P?18x!#h1D!#gY'8y!#h1/4!#h196!sV+z!#h118{!}O38u!#QU$Q7|!}UG!#F\\!}l,5]!}q>!|-%5NO2!}y0!#A3:=S8|!s/$!~#Y!#A'a8[Q1I!#>`$s!#>`>!#7d+}!#>e?r!#7l0sQ78Q8o!sy&8eQ8eO3!s[4s!s[1uQ77f7!#9?&!#gz'tO2!sb6u!sb1zQ76!#9,/6Q3sQ6BQ6BfA!#gz&B!|t$!ta%X!#gI~!#gI-!zV3!#oR+!#?=AIQ7\!#S_+!#?4@S8~!uR+f0!uQ%112KS90f0!#Io+!,B[$91O!$I8$!#eq~5>Q6BQ5AO2Q7!wA$!#9T'!#eN%BO2S92Q1j!sN'S9!%'A%!s<+8lO2S94O2Q7jQ92Q93!s+$4Q7k!s/$2!#9C%92!#9CD!xy$!#d\&BO2!#9@%!#6a$!xpH8tQ8vQ8wQ!#5O=8yQ!#4WC!y&A!#UaP8B!y[D!#Su/0Q1nO1O3!#T]&95O7!#UVf!#[E'96!t_H!$Q0'97O7S9!#GTCS99!xG$!#SD&0O2S9:Q6!%O5%8PQ1jf!$O7&S9;!#GD-S9<f0Q8U!#QY$!#nS-!#7A;!s+$!#7>~!#7>>55!#7>EyO2S9=!#79?z!#5x0{Q75!#5@|!#}~8!{?`7G!zZ-!#NWWI!#NW1!#NRGLS9>!#}''Q9:f1!#Zr&f!$>e$Q!#NG3!#},+9?!#Ya$9!,E\$S9@Q9!wY$mO!#WR$!#NC~!#NC2yO2Q!#N39{!y2070Q74!#<+/!$eP,hO1!s0,f@!#NA&!sB,!#NH'!#Wd&!#<H~!#<H'8~Q!#:z$v!#:w'!w#~!w#%5>!un-7c!#:y$!s8/!#;$/!s?+O2S9AQ1j!sc2S9B!#;6%!sC3hO2S9C!#;=%AQ9B!s+$CQ7k!s/$A!#;=&A!#MZE!x25!#K4&!tm,!#y0$Q!#tqk7wQ7yQ7zQ!#sZ<!#;Ru!#9qH!#lU'S9D!#;BD!szJ!#i7+!#:gD!|:%\Q!$Cb'yO2S9F!#:g0!#g$1!s_$G!{T+;!$cg$o!#:kG!#e;Y!s+$!#e0d8ZQ6|O2S9HQ58!#bpE~O2!#:s>70!#4g0!$;X'f>!t_G9HQ5;!#<LD72!tTB3O4eg02]JS9I!tY%O2O6!s$5g02]kS9J!sc/!$>'%hQ7<O3O4S9KeQ9Kg02_2S9L!sB$!t;'jQ8ZO3S9M!s[&73!s/'!$>r'!$?U'!$?}'!$@h'!$A;'!$Ah'!$B8'!$Be'h!$?8+O3O3S9N!s,%O!#h0+S9Pf0O4Q!u<+jQ8ZQ9PO4S9QeQ9Qg02`@S9R!vh$<!$P$%m!,Jh&I!,J^$9SO2S9TQ!,dy-\!sX9M!sX&UO2S9VQ1QO3S9W!sU52TO2S9X!,O<$9Y!sG6VO2S9Z!,O429[!sQ6RO2S9\!$SA+!&$0%S9]Q4=O2S9^O2S9_O2S9`O2p+03hQ9RQ9WQ9`p+03g!s4$YQ9_p+03f!s4$[Q9^p+03e!s4$]Q4=p+03dQ1J!#}`$O4!%1l%!tY$!v;$!#nK+m!#nKej!$NFJ!ud%2S9aO1S9bO2S9cQ!#n|C!s\$S9!tr&!#9G%j!$NF4j!#Zs%!#o319e!#o3@9f!#3A%g!yE19V!vG&9fQ6MQ6eO1S9hO2!sL2X!sL-kO2S9i!sG2Z!sG-g!se4\!t31lO1S9j!sL&4=!$X++S9keQ9keg02`[S9lQ9f!yi&`Q4_!$/%$acS9mO2S9nQ!%BH$9mQ1IQ6|O4Q2`Q!s=0MQ9h!s=6SQ6k!s=6WQ6g!s=6ZQ9jO4Q2eQ9nO!,T[-9oO3S9peQ9pQ9RQ1\Q3WQ1j!%%c1!s%~!s%N4u!zT$!s$<S9qO1S9r!sLA!s$CS9sO1S9tO2S9uO2S9!#CH$!#CK'PO2S9wQ1jQ1PQ!sM%xO2S9y!sM'_!v^$!}C&3zO2S9!s'${!sG&3_!sc$!}V'!si%!{>$}!t81!}i$k!}>%~!sZ$!s8'Q1HQ!uc$:0O2S:1O2S:2!sc1!~>Ak!ub$2S:3O1S:4O2S:5O2S:6Q1jQ:!,[6&9!'cD$:7O2S:8O2S:9!t31t!su/S::O2S:;!si$:Q!ti%<O2S:=!s\1v!uN,:>!#Fh+k!v'':?O2S:@!s[0!#3B'k!#g7&:AO2S:B!t<$A!v/$rO1S:CO2S:DO2S:E!#7O$:FO2S:GO2S:HO2S:IO2S:!sg$KO2S:LO2Q9RQ3WQ9uQ43Q!v0%M!tE&!v9%N!$Rwb5!u'+O!#il/5!#il97!sV+PO2S:Q!#io/:R!#Sz~!#Sz-96Q7GO7S:S!#G='9!#S:J:T!#S:+64f!x[$UQ8P!#S&5:Vf0Q!%7%%+01l!#Rx~!#Rx%:MQ!xD\:OQ!wI~!wI2!$VdA!$:H+!%YH%XO2O3S:WQ7J!#LH,:!s'$Y!x4+!#L1E!sv%!}F%!$=q':[!xlK\!$W,0Q1{f0Q!'>4+:]O2S:^!#LJ$!t3%_!y07`f0Q3W!y0~!y03O4Q9RQ9yQ:L!s/$wQ9x!yD~!yDr!xF@!%UJ%sO2!#ex/!#_=0!#fZDg02bk!z301O!z3%a!#RS&!y:Jb!#3$+1]Q4sf0O2f!%O2&^Q1Nf1!%<S$:cO!$]I6:df0Q3U!%%b$+020!#3?~!#3?~!#3?~!#3?;I!#3%/!xqK:aQ4VQ!~p+!xYKe!$bt4!$@j%jQ:c!~`$!xO7f!'R]$4!${^$O2S:g!x\~!x\4!~k&{Q:KQ9RQ1_Q9z!xp}Q:TQ:Vf0Q1a!$e\-4!{<~!{<~!{<cL!#:KOU!zNRh!tg&7N!#9y$3z!z?9i!$j334!z5~!z51}Q:JQ9RQ3_Q9|!z5~!z5'3b!%Tr++01X!#Be~!#Be~!#Be~!#BeJ`O2!$Un$!$U[-:j!{:+!#B#Lk!#B#7`!$P+'S:lQ!#Ar8mf0Q3_!xB~!xB8!z{%:2Q:I!{+$~Q:1!#62~!#62&!#R|%4;O!#vh$!s5,p+042!{3~!{3~!{3|!$'m/!#J+K:0!$zP'!z}Kn!z}/!$&|$jf1!sp$!zr7of0!#XL-4!-E#%!x9~!x97!{&&9Q:H!s/$6Q:8!{&~1!$Nn$!$Q?zQ8L!$PLK:p!t\'!$PL$!$C/$aO2S:q!$$r9MS:rf0Q!$Zh/?fNO!$ZH$!}#~!}#~!$nQ<Q88Q!$V;+:s!wz+!$jcD!$g&D!$f?D!$e3,!}lA[!}l-7!%,>+:t!$d8L!s+$P!s+$Q!s+$!$cx%!s+$SS:u!$cp9\f5!#:G'1{f3f4O2S:v!$cV28aQ8S!$cG-4O2f8!#J1%v!u+$!z02!z62!s+$!$c'<:wf0Q!$bi1!zc/!$bI2!z8%!#3\~!#3\$=Q:G!s/$;Q:<p+01h!#;e~nQ!#6R$j!~#$UO2!$:V'!#6D~!#6D-@Q:F!s/$>Q:?!#>H~!#>H,!$%K&!z0$!$%Z2!#>H~!#>H~!#>Hy!$-s-!#EmLx!#=n-9FO2!#E[9y!#=g+v!#=g,!wX~!wX7!zI&EQ4=!s/$BQ:D!zI~!zI-!#lA';!#lA'z!#{B$:zfP!zJ~!zJ~!zJ}7!#ElWC!#ElS{!#Mk/jf0!%qp'jf1!sw$!{27|!{2+:z!x/~!x/1O4!$+M/!$+U/!#us%g02cNS:}!$+W%n!$+Wek!s6+:5Q!$'~:::Q!$'o-!sZ-A!$'`1:~!$'`@;0Q6dO2S;!&9S%;!#m'$O!#zr0:}Q;0Q6eO2S;!#ar%;2!sO>fO2S;3!sO&3Q3z!sO;jO2S;4!sO&4!sx>lO2S;!&#M%;5!#L~$!sO8mO2S;6!sO&6!#Ba$!sO8xO2S;7!sO&7!sx>}O2S;!#AU%;8!tr=71O2S;9!sO&9!|+%2!$,x/!s$'S;:eQ;:eg02dRS;;Q;0Q!$,{$3}Q1!wV$<Q4b!$hL%6dQ9tO4S;=Q2`Q!s@0e!s@&>!s@4fQ3zO4S;?!s@4j!sZ&@!s@4lQ:0O4S;A!s@4mQ:7O4S;B!s@4x!sZ&C!s@4}!t6&D!s@37!~G$4S;EQ2eQ;<O1S;F!zn&;G!zj/S;HO2S;IeQ;IQ1JQ4=eQ4=eS;Jg02e[S;K!}0&o!}0fl!$6aJ!+I`%S;LO1S;MO2S;NQ!}a;!$'0'!+J$$;OQ!}p/l!$6a4l!#:M&;P!~&2;Q!~&BRQ;FO2S;SeQ;SQ9Rg02fdS;T!$>+%n!vK%40!vKfm!vKK!+K|%S;UO1S;VO2S;W!vKE!s\$!vH0m!vH5m!$:'8;X!vEBYQ4bg02glS;ZQ2^g02i2S;[!%]9%!$6:'2!-1e%S;\O3S;]Q2gO4S;^O4S;_Q1\Q!vw-!sz$Q!su$Q;[Q!%[m$!sp%57!sk%`O3S;a!sk&bO4S;c!skE;Q!s^%dQ4ZO4S;eO4S;f!$0,$;g!$/g$!#42$52O2S;h!#Of$!wz,;\O2Q4pO2S;iQ43Q!wM%j!s[&!wV%k!#@3Y!$03'!$/[';l!#EI&!s>'!$0379!sV+m!$ry1;n!#A's!$/i,!$d,F!#gu'W!$e1'!#@jI;o!tr&:U!u|'{f!&E\$!#@d7;p!#li4Z!#En~!#En%;jQ!xa\;lQ!wiwj!#ERI!#lZ0;\!#lZ'M!wqRq!wq'!zo%{f!|8-!wq7r!#l@4Z!#EX~!#EX+!$>U,7QQ;Y!$G$$;s!yn&!~N&;s!u6,O2eg02j8S;tQ;YQ;]O2eQ2^p-0Q4e!#3e&^O3S;ug02k=S;v!#41/]!sJ0wO4Q!so&wO2n010!s#$20101eQ;_eQ9RQ;cQ;g!#4:,9O2S;x!tj%p,1SQ;`!#45'y!z?~!z?\!#3&Y!%zA$8O2!#32Sz!#327!sq$!z?8{!$<W/nO3S;!%#Y$!#30~!#30~!#30YY!#30X`O2S;}!#331S;~!wuJ<!#eE&:^!#36+!{9+<1!wx6<2!$;G/nO3S<!#37~!#37=|O2S<4!ys&!#37%<4!u7/5O2e!~D'a!#356bO3S<6Q!#30:!sE$7!#30'<7!#305c!#30$f!#[P%!tv+5<O2Q;yO2S<8!s<&!#A,$2S<9Q!&rl%2lAS<:!tK+!&RY%Q4ZO3S<;O2!zi}Q1!$Hep:X!$}=h!#421;O2S<<O3S<=!{D'<>Q;~!$i=E<?Q1!$i=&:]O!%Q>,!#4B$!t%$@O2S<AQ<1!$iA1<Bf0!{J,!%lU~!%lU$9RQ<9Q<;!x_~!x\3!%CcO<<Q7JQ;}!$C%&!wA:Q<9!%CcC<C!s/$!vN`g02mAS<D!|H,<Q3s!#<p~!#<pd<>!#7<JE!#<3+<A!#7&6FQ!#;l~!#;l~!#;l~!#;l1<=!$J+&eO2S<GO3S<H!#G|V<I!#;l1Q<@!&KZ%!#G}8<JQ!#;Z~!#;Z$Q3vg02nPS<K!%mf&!%ll$<L!tt$!&Xh%!us%M!&R]+<KQ3;!&$q$nj!s`+!sU'5`!%H~%8pO<S<N!#4>~!#4>^5lQ7JQ<G!#4>CM!#4>DO!s/$!#@/c!&~X&5<!&~Q-1{Q5<Q5?O2S<PO2O2S<Qp+036f1g02oL!s[-fQ1;f1O2S<RO2S<SQ1jQ<RQ<PO2S<T!#:_$!s<+!s~%1e!#eO%<UQ7jQ<SQ<T!sJ4!%&O,eO1S<VO2S<WO2Q7lQ<SO1!%&}@<RQ<R!%&o%<RO2Q<PQ<W!%QV9{!%QVE{!sS&!%{+41{!%{+8!v`$<!&mv&<O2Q5?Q<VQ8qOBO<O6f0O4S<XQ<U!&`y44!,#;%S<Y!&l9-<YO1S<Z!&l<7!#[jO:!#`;&1!#[g,:!#[g9<!#[g&<[O2S<\!#[j-!$73A!#6+3X!#C2Y!#=}@=Q!%v8-!#6eAZQ4VQ<!%q>&!#D-a!$UU$!tIP:!'2D&!#7qIM!ze'!#D7${f0!#D4%]!$['$jf1Q1{Q<]!|f+!sQ%f1f!#wq%2!#Dj$3X!sE%!$2a4f0!}~&BO2p,1Sf@!#YEBS<^!s/$!#4-_i2V3Hx!#5@$V!|K&!'3<%O8!#x+2!#M>%!uq%_O2Q<!%E:%!#K^&Q!#KY,1LQ<_O1g0303Q1NQ;`!%,v%S<`!#Kp%O2O2e!#MZ1;dO4!#N,4eO3S<a!#N,;!sE$b!#N,+b!#N,5fe!#z\'g030SS<c!ss/!#st$!sv$O2S<dQ;^Q2`Q<dQ;b!s/'eQ2eQ<!#jw%S<!tD$fO4S<geQ<gg031\S<hp,2fxQ21g032hS<iQ6!sg$2^Q2g!s/34Z!s/32gQ2eQ!+J8$O3S<j!#l3%<kQ2`Q1>Q9mO1Q5GQ9m!%nb$<l!s?6!%WA&!sA6y!s<8~!s<772!#mb%!s<%!#mg'<m!s,%nQ9oQ;HQ<fp+04!#nM%!#pNYn!#pNJn!#7=&oO1S<pO2S<qQ!#pNCn!#pN3n!#pN4n!#pN8<r!#pN2S<sQ6E!#pO$Q!+uc&3oQ2Ig0341S<tQ6KQ2JO1S<uQ2`!w%$M!+R_%!s4+!-ex'<v!s<&9h!sE,3rO1S<w!s7-sO1S<x!s7-tO1S<y!s7-uO1S<z!s7-xO1S<{!s7'|!s/'k!s/4g!s/'~!tY'j!s8'!&PQ%!s4$g035:Q55!y1&!t6'6T!uO/6U!s40V!s40W!s40X!s40Y!s4,g!s=-[!sK0\!s40]!s40^!s40_!s40`!s40a!s40b!s40cO1Q2e!{Y%3!s$CS<|!sGC}Q2`g036BS<~g037H!&R&,g!%-I$<~O1O3S=0Q2wQ71O1S=!t`$;<Q!$$s'!$$b'!$$Q'!$$@'!$$/'!$#v'!$#e'!$#T';EQ!$#]12xQ:7!%00$!s=0!#IP%!sB8|!s=83r!s=9s!s=9t!s=9u!s=9!tt93y!s=85m!s=86N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=%!$/`&!s$cS=2!s5/!t=$ZQ;]!s/'a!s/'dQ2eQ;Z!}w%!s_$4O3Q2e!#?6%;ZO2O1S=5Q=!sk$4_!s%&9mQ1dO2S=6Q3}O2S=7Q9mO2S=8Q4bQ!s4$!s/$6Q3}Q4b!sV%!#3A$O4!#fm$72O4S=9Q2`Q!s\E8O4!%K#$6~O4S=:!s\FkQ55!t:'6yO4S=;!s\H1I!s\&S=<!&a7+!t?I0!tu+nO4Q2eQ=8!vy%=!wS+9S=>Q9PQ40Q4_g038NS=?Q4K!%H|$2S=@!t&$!s9+Q!sU$O4S=AO2Q1EQ=@g039WS=BQ21Q!#C%$4ZQ<kQ<ng03:XS=CQ2G!#@m%!#?g$<sO2Q<fO5Q!%J5&8Q=AO3dQ4[g03;dS=DQ16!'Jx$6f1O1Q1!%Ah$6f2O1f1f0!%Mh'4ff3!'_q$f!/lw$O3S=E!#O5%!sI+!%#$$!s/$0!&;#$!ss$3O1!sA$!&sa%S=FQ=E!sB&4O1!t$$!sB&g03<B!'\F%3f0n20!#G<&12!s-%0i2W2b!#In$Wi2X2b!&^}$X!#SG$S=GQ!uM4=FpB112W!s+$X!s+$DS=Hf0Q1;Q2HQ1LQ2GO1S=!'i}&2GO!$Xy&4f!sK%!uO$Q1;Q=IO2O3dO4i2Y1!#Ky$YS=Jf4f3!u/&L!&y^+1\g03<fS=!$:E%42!$6xeo!s6,!#EP@!,Vv'O2S=LQ!#EJCo!#EJ3!t9,!#EJ'o!#EJ8=MO!#4>3N!$6u0=Og03=kS=PQ=>O1S=Q!yx%\Q2]!#NM%!/uZ$3>oS=Rg03@7Q9og03A?O2S=SQ=QO2O2Q2gO3S=T!%IT%1F!z7%S=U!%Oi$4!%:Q$=VO3S=W!#Qp,0!wV%BBS=X!#Ma$40Q=OQ=>O4!&~E342!#GL$4!/|]%=Y!sC'f0!%Jm%!uG$CFS=Z!uG&[O2O1g03DHS=\Q=O!se$g03EOS=]!sJ&^O!+Da$!/s;&!zv$2!+EN-1\Q!yF+3!yFe40!yF9<ZO2S=_!y,D!#\F$!y,/!sx-!#[7'0!#[7&=`!y03a!y03!y,2bQ!xx0!xG+!x>+5!x>%cO3!x;2Q!x6+1Q=b!x6:!,cU%4!,cU$S=d!x65bQ!x%%Q=\Q=b!sv&!wo9S=e!'+uH4!+J@%4!sl%S=fQ2LO3S=!,Nt$!'+{O4!+JF'4!+JF/S=hQ!'+~<4!+I9%S=i!sF-!',%+!sF,jQ!'1Y>^!sK%k!s?-!',&+4!+JF>47!x$%l!x$1O2S=mO!$M$1!v}$!'1S1!{r15!{rf2!#6:I!uM&!#6:%n!|3E2!|342!|35!&vc'=o!|33p!|3Bq!|3=!v}3!|#03Q=q!|#/=f!{e5q!{e/q!s\&!{e3!wQ06!wQf3!wQK3!wQ/r!wQE3!wQ43!wQ53!wQ+s!wQ3t!wQBuQ=Qf1!wQ5!{\+8!{\%vO3S=w!w`<4Q=u!w`$S=x!#3D46!#3D%4!#3D%y!w}+1!w}'u!w}&S=z!x$$u!s|&^O3S={!x'-!#4_I!+P|%4!+P|$S=|!#4_%}!#4_U!+Q&'4!+Q&/S=~!#4_>!+Ou%S>0!#4_8!sF+1!#4_2!#4L:!+Po>4!#t2$>!':S3S>3!#4LE!{s+8!{sf5!{sK5!{s'S>4!#d1%!{s@!sV$S>5!{v05!{v5!%X5'>6!{v1!{s@Q=Qf3!{p51Ff6!vz%7Q!v}3!{j07!va&9!vaf6!vaK6!#3V,>8!vaE6!#3V3!t9,8z!#3D1>9!vO@S>:!#74/|!~5+4!~5&>:!#74,>:!vD%!#741!w66!#<X$>;!{A&<!s5%<!wB>8!wB&:!wBf7!wBK7!z},=O2S>>!wEE!$Y4$>?!wH0!t?,:!$^c2>@!wHBA!#6t$>B!#5Y4:!#5Y%8!#5Y$>C!we+5!we'A!#6t&>D!wh$A!sV%=^O3S>E!wk+!#6rI!+Yi%4!+Yi$S>F!#6r$>G!#6rU!+Yo'4!+Yo/S>H!#6r>!+Xb%S>I!#6r8!sF+J!#6rJ!+Y\>4?!zW%K!#6r4L!#6rE!{[29!ss%M!t&&>f!'KH3!{X0;!{X&=!{Xf:!{XK:!#3t-!$gLD!sV%!{R0:!#7T4!$&j&S>O!{d3P!{dBQ!#4-->F!{G+8!{G'Q!#4--Q!vV%!#4-/!vr0<!vr&>!vrf;!vr98WO2S>R!vY<8U!vM0!sl,:!#7C3S!v;BT!~y&U!}`5>!}`&<!}`&V!vX+9!vX'T!~y+W!v[$T!sV%!~y%!-e8$O3!~wJ!+]b%4!+]b$S>Y!'VFY4!+]e'4!+]eJ4!+]e>4!+]e9!~k;!+]I>4!+]IWf0!z<,>!z<&@!z<f=!~0K=!~0,!zR<!~,+=!~,4=!~,5=!~,+Z!#B[O!~#-!#]4+<Q!&,Q,4A!v8f>!v8K>!v8O>!v84>!v85>!#bL7!v5@S>[!#4p-!u8$?!#4p-!|{5!/ES%4!/ES$S>\!vk+=Q1L!$%N$>]g03FRS>^!sP%5Fg03GTQ3!'wm'O2S>_O3S>`!t7&S>a!&gE+!wm%!t$2!wm+B!wmf?!wmK?!wm%S>bO1S>c!wsG?!ws4?!ws5?!wsWdQ<u!ws+d!vz%=0!ws>!-%+%4!-%+$S>e!vq+>Q>]Q!wf%AQ5FQ!wT%!'j2$!#3l&ef0O1Q>aQ=GQ!#lq'KQ>]!#li&J!#li2K!#li'>]!#li%!#ld%>g!#?q&G!sP$J!0uG&;!sm$dO3Q>]O3S>hQ5wQ1<Q>]Q1<!uH5!+g?%4!+g?$S>i!uH+@f0!uG&C!uG,!/zz$O3i2Z1b!yu$Zf1Q2Kf0O6!t'5D!t'&B!t'&k!t'+?!uo$!t+$B!t+,l!vM'!vd$!#9cQ!s'$C!sx$O<g03HQS>m!+E0W!v6$!sy-!{f'5<f0!$F:5C!{9'n!$F:->nO1!$F7dMO!$F75MO!$F78O!sS&O!$zu/!$b:Y!$EXC\Q!$`|'!$C\@!}n$!{<$<]Q<]O!&g9%!$`I$!&S4BS>o!s/$!$O_`!ycMg03IgS>p!xr$!z`&D!z`,q!#@^%!/M0,S>r!z-$K1S>s!#B=F!+j]%4!+j]$S>t!#B=Z!+j`'4!+j`/S>u!#B@>F!#R2$v!#BC:!sF&w!#BFL!sX&x!#BI:K!#MA$y!#BLPfBQ>s!ve>H!ve&F!ve&z!#3c'CQ!0sp+>{!vyXG!vy+E!xX/|!#F;%!0so9CO5S>}!vC,1FfCQ2PO2S>~!wG,E!vM$?0!wG/!sP%RO2S?1!wQ,!sP&2!sP5!0sL'?!sA4!0s>5?4!sK3YO2S?5Q!#pq+?6!sI3[O2S?7!xT,!t[&8!xT21FfE!xN$?9!x]&J!s5%:!x]I!|r&E!|r+?;Q9R!x]5!$D#%4!-:d&!xZ&BQ2KQ?;!#=H&!xXUF!sd$!xY$!-:w,S?<O<S?=!x\?BO5S?>!vU0B!x\%??!x\,D!vU%@O3S?A!sS3!x_$B!x_,!-:h%S?C!sP3TO2S?D!xb&E!sD3VO2S?F!xe4G!sN3!xe$H!xe/I!sI3!xe$J!xe,!ta+K!xe3D!xV%L!xe&!-<W5S?MO2S?NO2S?OO2S?!v;$QO2S?!up$SO2S?TO2f2Q9RQ?=Q?Tf0!s1$>Q?SQ!&Ty,fBQ9!sT$U!&Th,S?V!u429UO2S?W!&TZ$?X!uR3cO2S?Y!vc&Z!sA0dO2S?[!v`4\O2S?]O2S?^!#A~%!uc%G!t]$!s6$EQ1<f0!te-!#AM$S?_p+04BQ?Uf:Q9SQ40!$,<$Q9SQ2f!{i%S?`O6!ug$XQ?]!t03U!t02Q!t&,ap+04AQ?Wf:Q9U!t&-U!t&-b!t&&ZQ?\g03KKS?cQ1<Q?Y!#Iv/G!#IveD!#IvJ!ye%2S?dO1S?e!#IvFD!#Iv3D!#Iv4D!#Q}&?f!#IyN?gg03KiS?hQ<}!y7&iO2O1Q1Uf>Q2cO1S?!+k&$<Q1!yt$kO6Q?Z!wr'U!wh0U!wh,lQ?k!#6H%cO2f0O6S?mi2[1ApB212[Q!wR&[!wR&?gQ!tS&!zI$n!tS%!zM-f>Q2!vS$o!t]'!zj/2S?pO6Q?\!tg'!sC-!ze3!{G,!t{'qQ?p!t{&d!t{'!+rT$[!%V6%?>e!yb$AQ?R!u1'?!u14!~>$s!u1$?@f>Q2PO1S?t!u#&?@O2O6Q?!'/-$<Q?0!th/>v!t^'!sU'0O2S?uQ>~f0O!#E-$[!tR$CQ?Q!|:22R!|:1?2!ss'p+04>Q?Bf:Q2R!|7,2R!|7-v!|7&EQ?P!t#3TO2Q?lp+04@Q?Df:Q2T!sl-T!sl-w!sl&GQ?O!sl3VO2Q?qp+04?Q?Ff:Q2V!sl-V!sl-x!sl&IQ?N!w/'H!w/4YO2S?y!y:&Q1^!y5%YO1S?z!y5+!'5I&?{O6Q?I!y0+!$Vb$!y'0!#8^%!wF&?{Q?5!xt%|!w>-KQ?M!ta'J!ta4[O2S?}!ta'!+Q\$?fO2O1S?~f>Q2[O1S@0!xK'~!xz$!#7%$?JQ?~O3!to,!+RB04E!~;'@1O2S@2O1S@3!yR0x!u2'g03LmS@4Q1d!uc'LQ@2!so-!&s|%<!#M4%1LO2S@5!#O>5E!#4Y%@6!#O>-@6O1S@7!#OAdO!#OA6O!#OA9Q!ux+8!#ODL!#7z$!'gv,g03MJ!s-%N3!s-&T!'w+%Q83O3Q84!'gv3!$o3M!$mQC\!'f-,@9!$nH'@9!&#NI@!uN'1!'8o%1!$Hx%df1f!#?c0!&#L&@;f0!vc&UO1!yp3U!#S9'fiO!%;$~!%;$$8Q?7!#4{,2]Q2hf<f1g03O2f1Q2fQ2fQ4[f0O5O2i2\2Hr!uq$\!s+$0S@<!%fR4O4O4i2]4HDI!#SS$]i2^4HDI!$n$$^i2_3Hms!s3$_!s+$Yi2`4__rc!s4$`!t&$_i2a4Hinv!s4$a!$x2$n211100001012!s/$0!#b3$Yi2b3Hf!tk%b!sSEc2H!%~E$c!sRC!s+$!,&|%n20!sL-123!sL$212Ci2d4Hsok!s4$di2e3Hfb!s3$ei2f3Hv!s3%fi2g5Hpin!ut%gi2h4Hsc!vE%hi2i4Hsc!sy%ii2j3Hai!s3$ji2k4HIN!sA%ki2l5UINP!s^%li2m2C!+a+$mQ5zf0O6i2n2H!-tH$n!+uF&5vO1S@=!&xt&!&vK&e!%a+%g!$Meed!#BUI!+El$O2S@>O1S@?O2S@@!#Ay&z!si,!+q,5!s`+A!#Bv1!+Fh%@!+@M0d!#By3!s9$!#eqR@CO3S@DQ!+=F&!&xy,!+<E7MQ6!w4$EO4S@F!sH'!+:x&@E!+:x,@G!sg1^!+:p%6wO1S@HO4S@I!sg4H!sg/JQ78O3S@KO3S@LO3S@MO3S@NO3S@OO3S@PQ43Q!w1%!&4{&!w:%R!#9'a!$pD'S@S!#9--3n!#9-0=`!#8t0S@T!#8w;7MQ!+6C4!'86~!'86+]Q7QQ@C!+6;$@U!s4'!+6;2e!s<$!+6;,@DQ6oQ@O!'89+e!+6;%@@Q@@!'M?'@@!#8z'!|/C!/AN%S@VO1S@WO2S@!'Mp-@QQ!x'\@SQ!wE?]Q!+3T9!/&0'S@Y!u2,O!+3T~!+3T'@@!'8f'!s1$!'8_/@@O2S@ZQ1j!sN'S@[!$&z$!s<,hO2S@\!'8J$@ZQ@[!s+$\Q7k!s/$Z!'8J%@Z!'8JD!xC$!#C>%@@!'852!wae!'85K!&9p8!+&LI8?O4f2Q8=!+&$,8<!+&P1@]!&Bao!%3;P!+$,Q8D!'~V&1Q1R!zi$3S@^!&Q74@_!t_C!tEG!+#l'XO2S@`!+#l$@^!#D}'a!ulZ!%QfB4VQ@`!#oO&8JO7S@b!t9+!'}}R!s+$!&@k<@cQ!'{'&>?!'HH$@d!&?1+>?Q>=!~i,fBfJp!/z{%28p+03l!'zX&!s+$!'<8~!'<8QfQ1!'zB0h!#A4ee!s6+@!'yp&5uQ!#@[>!#84'eQ!#@[1!+fB$@fQ!#@[-e!#@[4e!#@[Vg!%in$@h!'zlD@g!%30$@i!'=O9!#;S$o!#;S0qQ@N!#:B}8`Q8cf0Q!#9~-f?fG!&N'~!&N'%!'Or-@C!'w7'@C!'fQ,@j!'P&1!vB%q!vB0@FQ@M!#>o/2Q3sQ5zQ5z!'Ot'!+f5$!wZ&u!#>>~!#>>'!'Of'q!#>5-S@k!'On~!'On+5z!'cb'!s1$!#>#/5zO2S@lQ1j!sN'S@m!#>#%!s<'8lO2S@n!#>#%lQ@m!s+$nQ7k!s/$l!#>#&l!#>#D!wS$!#>#%5z!'cb2!wJG!'cbF!#Yx'!$lf'@o!#Y{/0!#Gs1o!#Gs2p!x<3!'dH}96!&^t0!'bBE@qQ1dQ66Q!'av1@r!y~/!$QR$@s!#Id$!'b,~!'b,]!#9-&@h!'rED@gQ@EO2S@t!#69>@F!~u1GQ@Lf0!#3n2@EO2Q!#3^8@G!sg1IQ@K!'\;&!#:D&1d!uK?gQ1Lf1!#8U<!#:Z8f!#:Z&u!uU/!#4N%!#5-,!tS+3yQ@AQ@Af>!#L}&!+\:,@e!#LL~!#LL3!u<'!#54&v!/C<-!x}$!#L?~5>Q@A!#L?+!+XJ3@AO2S@wQ1j!sN'S@x!#5>%!s<+hO2S@y!#5>%wQ@x!s+$yQ7k!s/$w!#5>&w!#L?EAQ@!+WX&@A!#L?~!#L?A!tr&!+PD21Q85!#g-^96!#Ig`[!']w/!#L^CA!#H]3!#gsH!#>'$d!']X$!%]-$2O!21Q&]!+z0$2S@{!y?,!&b,$jQ:v!+Er>!#hK,|!{b/!#6p%}!{b,fYp+03ip+03jO!,k8$!#I1~!#I1<53Q54O6!#71J^!#FDD@HO2S@~!#71?I!#6H0JQ78!{de!#TP/!{@5!s/&2!+XK8!#Tx2W!#TY+=f3!#TY-!#TVC!'rGU8H!'rG/SA0O6SA1!{gBg03P=!s|8A0Q8BO7SA2!|RN!#SDp7J!+T2+SA3!+T5:5O6!'u{-_!#SZYL!#Z=0EQ1df2!'uC0!,/u+3!s?&QO2Q!~C-f5O2SA4f6!$Mc'8SQ!'v-8!~Y>!s+$!&m<$L!#U#$!#BW'0!~e$A5!&~n$A5!#3#+!s@&6!#3#,<fNp+03c!#>@$!#n3$9i2o!+O_$7!v,%oi2p!s7&!sH%pi2q!s7&!#3V$qi2r!s7%8!#o:$ri2s!s7&!#K-$si2t!s7&!#=#$ti2u!s7&!#g1$ui2v!s7&!#O^$vi2w!s7&!#4j$w!#3b-!#B13H!#B1<J!#R,0uQ77f!#3\&!#g>+!+5W2!#OM$u!sb1!+5W0e!+5W%@BQ@Bf=!#A?&!+5W,@f!#OM~!#OM4t!#A?/A7!#OM~!#OM+@!+41+@!+413@BO2SA8Q1j!sN'SA9!#A5$!s<+8lO2SA:!#A5$A8QA9!s+$:Q7k!s/$!+FN&A!+FNE!wS$!#A5&B!#OMz@oQ!#NgC99Q9<f0Q>?p+03l!#Lt~!#Lti!+/{C@g!+/{$A;!#\/?z!|D1{Q75!{d~9>Q!+,$&A7!#5N%7p+03!$&S~!$&S%!#\13y!#46;!++}-@D!++}2e!++}/dO1!s0,f<!#Oh&!sB,!++}0e!++}/!#3n~!#3n%v!#3k'!w#~!w#%5>!un-!++}0!s8%!++}5dO1O2SA<Q!'dv'!sc'SA=!#4&%!sC3hO2SA>!#41%<QA=!s+$>Q7k!s/$<!#41&<O!++}I!x20!$8#&!tm,!#NU~!#NU@9EQ!+%],7!&zO$kO!+%]~!+%]]!#lK,@g!&H@$A?!+%]D@g!+%]>!}G$!+%]-@D!+%]-:!t_GA?!+%]D@g!+%]>!tT%3O4eQ!+%X$@D!+%X8O6O6!+#A+!s]$!+$%'@PO3O4SA@eQA@Q!+%R1fQ@gO3SAA!sV&!+%RO@J!s/'!$-1&!$-\'@FQ!+%;$O3O3SAB!#n[+SAC!+%?0fQ@gQACO4SADeQADQ!+%:1i!$SB$AE!+%+=i!$SB$AF!$SB$AG!sG52TO2SAH!$SE$AI!sG6VO2SAJ!$SK2AK!sQ6RO2SALQ!$XH&!,QF%AMO3SAN!&gI$AOO2SAPO2SAQ!+$y$dQ9RQAGQAQp+03c!s4$IQAPp+03b!s4$KQAOp+03a!s4$N!+$y%`!+$y9!v0$!#u&+i!#u&ef!$78J!#aE%!#6E$!%,7&60!s/&@!#u^'t!sV/SA!tb+v!t<1!#u7'f!#u7UAT!~T&U!y11AF!v>&ATQ!+$h4AH!sD,6kO2SAV!sG2J!sG-!+$h3!xl%!t'&!+$`7AWeQAWeQ9lQAT!zc&oO3SAXeQAXQ9RQ!'{k$!'{J$!'{/$!'zk7g!w+%YQ!'zk'gO!'J'$SAZO2SA!0'Y0!x$B!,\8$2SA\O1SA]O2SA^O2SA_Q1jQA^Q:7O2SA`O2SAa!s~063O2SAbQ1jQ63!tM&cO2SAd!tM3!#ge5!tD+eO2SAf!t:$e!'o&$AgO2SAh!sk1t!s^/SAiO2SAj!s\$i!tI&!wy$l!s\1v!vM-m!#=U+g!'{j&AnO2SAo!s[0!z9+!,u_'ApO2SAq!t<$pQ:CO2SArO2SAs!~8&!sq$uO2SAvO2SAwO2SAxO2SAyO2SAzO2SA{O2SA|!'{l1!w9%}!tG&!wB%~!$NGb1!u,'B0!#sM/1!#sM1s!#sM1B1!#CL;!']r'!&c{'h!#GO~!#GO%A}Q!v+\B0Q!uF?\Q!'uj1!uF~!uF'!'uj'A|Q!'uj'!uZ~bQ!'r81!'~Q~!'~Q'!uG~eQ:ff0Q!'n{+!'zh~!'zh1{QA{Q!'n{'!u[~!'n{70!x#~!x#~!x#'hQ!'lp5!'t#~!'t#0}QAzQ!'lp'!x&~!x&&!'#,1T!x'~!x'~!x''kQ!'iy6T!x+~!x+0A[QAy!s/$YQAZ!}0~!}0+!'iy&7O!'iy/!#RT%n!x<~!x<~!x<'!'Wo&!#D|+!'27%!u[~!u[8!xL&aQAx!s/$_QA`!uo~:pQ:rf0!$EF0?fJ!$>1~!$>1%!uK|!$N}8!'d{,!$N<D!$L9D!$KND!$J],!'dFmB2Q:wf0Q!$JN=!$JJ2!w[%!zr~!zr&dQAw!s/$bQAc!#4@~!#4@+@!38g$Q!$:}&!#42~!#42~!#424@s!uM~!uM4!x0&hQAv!s/$fQAg!ua~!}H%!'tAO!$3rD!$2~-!'tALB!--D$!$2|$]!-/'$2Q!'t==B4f0Q!$2;4j!#60~!#60$p+03Y!wp&lQAu!s/$jQAkp+01d!zX~!zX+jQ1^Q>?O2!#w0'!zX~!zX0oQAt!s/$mQAn!#@|~!#@|,!#lC&!'lU-!#lR'!#3p~!#3p~!u[$xQ!'jX3!#@|%!u[~!u[7!xL&s!'6-%AqQAr!xL~!xL-:P!#dm$:PfL!x;~!x;~!x;'{Q:|f0Q:Q!uB~!uB/!'gY9O!&nW2!'gX'j!#k6eg!s6+A!%>7&63!s8'!$`t&Ai!#jT/!sZ-p!#jENB5!'gU$B!'e8%B6!'d>9B5!'gU$B!'e8%B7!sO>fO2SB!'e8%B8!'gU9B5!'gU$B!'e8%B9!sx>lO2SB:!sO&:!'f[9B5!'gU$B;!sO&;Q!'gU8B5Q6vO2SB<!sO&<!sx>wO2SB=!sO&=!tr>xO2SB>!sO&>!sx>}O2SB?!sO&?!sx=71O2SB@!sO&@!'hO>O2O2SBAeQBAeQ;;QB5Q!&]6$!&f=X!&]l+v!'g5$B!s@5w!'g5$BCQ!'fb0O3O3SBDO2SBEeQBEQ;JQ!'fV'k!|-f!-D=+!-E$+!-H=&!-Dn$BF!s>'!#n67!-Eq&BGQ!-D\4!|-2H!'eY$BIeQBIQ9R!'`n+j!uI&!,h%z!uI'!19>$!uF?!-5<%Q!,giBBJQ!'bn/kQ1^Q;\O3SBK!'cN$BLO4SBMQ!'cN-jQBJQ;bO4SBN!s?6eO4SBO!#ok$BPO2!$[~5!'Ea$;!/24&4SBQ!#_r%!'cJ$7SO1SB!#nS&7TO2SBS!#97Y!#oi'!&D@'BT!#>;&!s>'!#oi->6!#oi2U!#`kRV!#<B~!#<B%BRQ!v1\BTQ!uK>;qQ!'^L6V!#<K~!#<K'!$TR&1!#xw,7QQBJ!#|l$BV!$TF$!'RC&BV!'^T/Q;tQBJQBK!'R@5BLO3SBW!''9+!zl$!''9'!sE%X!''9$BJQBX!''94BMeQ9RQBNQBP!~X$xQ;y!wP~;zQ!'[]1jO3SBY!wN~!wN$!uI~<0Q!'Y-1!uI$Z!uI~!uI$!'Y-4BJ!$+>$B[!'Y-0B[!'Y-,B\!yl,!'Y--!'Xx-!y^$!'Xj&!s1%!yP5N!yP%O!#Ib%!'XW$!'3l4j!'XG0B]O2!wS~<?Q!'U4-jO!'U4~!'U4-B]!uLf!'SDfQ!'S?'j!'S?%!w4~EQ<FQ!}t~!}t~!}t'IQ<JQ!}d~!}d&Q3vQ<LQ<MQ<N!y@g!'LFk!'Kx$2f1Q!'H3';LO1SB!'Rn$^Q;MO2SB_!#@:b!,p%'B`!#@:/6O!%XI88!sV+aO2SB!$`R/SBcQ!'B8f!s+$!'B1GB[!'B1$BdO2QB\!#L9$!#5C61LQBdO1Q!'Aw:!#E#$!'Aw,!'Ai-!#6v$b!#6v+!'A[5BO!'A[+Q!'AV'!s`$!'A9$BLQ<eO3SBeO4SBfeQBfQ!'A$+Q!'@{@!s//<jO3SBg!#L\&!#IS$!'?c%!'@`6@EO!'@/5@HO2Q!'?t$O3SBiQ9oQBDQBep!,?M&!#Jp[!,C2+!,Cu+!#Jp&j!#JpC!,Dc%Q!,CN4SBj!'>y5kQ2IQ<tQ!'>l9!'>_4!'>W'!'>O'!'>G'!'>?'!'>7a@EQ!':zCBkQ=0Q!':Ja!#Rz'BCQ!'1'0O3O!'1/&BKQ=4O3Q!'0V'=8Q!'/`'!'/3'!'-^J^!',{&@H!'-V4=<Q@EO4Q!'-0,3O9SBlQACQ40Q!',u3!s@$O4SBmO!',u%Q!',p1BhQBiQ!',k'BD!$D/%BjO2QBe!',k/Bm!',k$Q!'%|<!&eC'!+GH{!{Q'k!{QD!,Av%Q!+G?4SBn!#SF1oQ=PQBlO1SBp!'${7Q=RQ=SQB!40c$2gO3SBq!$IS%!&{F'0!&W~@3lQBoQBl!&{C53n!|~&l!&'x0!&rY&BoQ=Z!to&rO!&Bd%Bo!sX%=]!s@&sO!'$AM!+B$q!+AO+!wh'l!whD!+B=%Q!+@}BBtQ!w]0!w@51!w@BmQBt!w@:!1jZ%3m!w@:tQ!w8-t!ss&!w09SBu!&V4I!0RX%3!0RX$SBv!&:uZ!0R['3!0R[J3!0R[>3!0R[M!sR%SBw!st2!/,^,!0R^>4!4#O$BxO!&VVT!'#W11!{0f!'S|+!'Td'Bw!z|@!'UF%Q!'T44!z|2y!z|=!ut3!zs0oQBy!zs/Bv!z\5y!z\/y!s\&!z\3!vK0!':8p!'9e+!y+'o!y+%!%k/@!1j5&!'9D4!vZ2{QBp!&}Z,!vZ+2iQ=VO3SB|!v];40QB{!v]$SB}!v`&!'8&,!&}4&B{!v`&SB~!vc${!sb&sO3SC0!vf-!~99!'2E$!'1V-!'1<$!'0zA!%&>&2!vL$C!|5%!'0;G!x7+4!&49e!#7H/!&49>1!ww%SC2O1SC3O2SC4!xh2!sJ%SC5!xh?!sK'6!&4{+t!s@/!s;'v!tl1!#M7'!$Wf'C7!&gZ1C8!ya@QBp!&{H,!y^+>7!'0eB!w3%!'4Bp!'3o'C!#;g?!'4K&Q!'3<BC9!#3--!'2Y,!&zK&C9!#3-,C9!uP%!#3-1!v94;Q=v!v9>4!v9&!'3&p!'2W+!ym'!4MV$C:!vH@!1q$&!'23BC;!~q%C!&Z}&!'1#,!&y1&C;!~q'C=!vN$;!ue%!~q%>!vQ+!~o:}!s+$!'/f,!'/L$!'/24!~o86!ud%?!~o$!'-^G!wz0!&va&:!&vaA!''Wx!''+'C?!wt@!''`%Q!'&cBC@!{>0!'&c+!&u[&C@!{>/@!uP%!{>0!ul0!'&%x!'%S'@s!ul7@}O2Q!'${BCA!zV&!'${&!'$a,!&tf&CA!zV+C!uf$!'$a%!zV%D!&O=&!zT8!'$7$!'#H-!'#-$!&~l4!zT8!4V\$CE!zT%!&~@F!w:+:!w:&<!w:f9!#:MJ9!yw%O1SCF!#9`+q!sD/!z_@!sf&!sJ't!s=/SCG!s>'v!tc1;m!&rtN!{@-!&}u,!&rt0!'%8p!'$e'CE!ut@!'%A%Q!'$2BCH!}4/!'/F%!}4-!uT'!&|q+=!&lh+<!&Wk&!sS&SCI!&q;2!s^/!v4/!'$Rp!'$@+!y6'!-p9$CJ!vC@!-p/%Q!'$:BCK!&pG,CK!uq%!&pG?!1vX%4!1vX$SCL!u}+!&pG,=!&[J'C!1fT$O!&pG/CIQ>gQ!&o77!&yy,!&nu+?!su,N!su+!&npA@!tv&!#;X$SCO!s~+!&np,>!t#,P!t#'!u5$!'%UR!tt$!sx$O<Q!&nk]A!st-!y>'!&nk&>bO!&F<&>c!&F4dIO!&F45I!#li9K!&B<'!#lc-Q!&lA~!&lA5Q!&l<$AQ>`!&`w%!vD+O2SCQO<Q!&l#=>i!#WnZ!0^+'4!0^+/SCR!#:P+!#Wq34B!}_%S!#Wt9!sF'T!#WwH!sU%O1SCU!#Ww9!sw'V!#Wz:Gf1O2SCWO!&l+d>kQ!&kVYC!vj+A!x&/X!#[]$!&k:-!&k0-A!uQ%Y!uq/!&j~-!sF&!44?%!&ji$!&jJ-!&j@%!vj'!sU&[O1SC\!sz0!&jE,!sK&]!vm2!&j<'F!vm%^!vmIQ>fQ!&j+'!'#U,BQ2KQ!'#E'!voVB!sd$!vp$!2%q,SC_O<SC`!v#$!&iQ,!&iG-@!uW%aO3SCb!sI-!&i=,!2%2%SCc!so$E!s+$!%9H,!&hQ%!vv'!sx&dO1SCeO3SCf!sQ-!&hY,!s}+g!vy1!&hP&!2&45SC!uL$iO2SCjO2SCkO2SClO2SCmO2SCnO2SCo!&hP&C`QCo!&hP'Cn!s/$VQ!&fz1C!&fz$!&f^$>Q?UQ!&fD<C!&fD$!&f-$=Q?WQ!&el/Q!&eg7C!#>Je@!#E,J!vs%2SCpO1SCqO2SC!#Qe&Cd!#>l?!s`&!sJ't!s=/!s;'v!tZ1!#8h'@!#XB'!']Y2C!#RLBuQ?hQBk!&f'$CvO2O1Q1UQ?jQ!&eq&?mpB!&e96!sa,dO2SCw!sa%!&dW-?oQ!&du&!&d-8CbQCm!&d-2!s~,PO2SCx!s~$CaQ!&d#'CaO2O6QCb!y2&CYQ!&]S,CSO!&d#0CYO2SCy!&d#3CcQCl!yu2!&d#2CZO!&d#,:Q?BQ!&ce,Ck!se3!&ce+<Q?DQ!&cK,Cj!sR3!&cK+;Q?FQ!&c1&CfQCi!&c12!v2,!uC$z!v2%eQ!&b}'Ce!v2%f!v2'\!u=0U!v23\O2SC!&bv&!v2-gQCh!&bs2!tK,[O2SC|!xW&!&[C%Cs!#M\$}Q!&bl'C}!&bl0C}!&bl=A!zz+~O2SD0O1SD!&d}/CV!u3+!&bg1D0!sj-!&bS7A!}E&D2O!&bS,D2O1SD3!#CEdK!#CE6K!#CE9M!#CE8!$6@:@:Q!&_S,QO!&_S&@8O2feO!$H1~!$H1$!&_D1!&^j:!sE$]!s+$!$3A$!&^S%!s+$!&^K%!s+$a!&]BGb!sLH!&^6i!s+$!/4u$e!s+$!0f~$!//p$!0fS$ii2x3Hn!&\{$xf0O1!0Rd'1021112C11!0Rd'i2y2Ef!sR$y!&-;$gp+03Y!&][&1E!#9J'3aO1Q!52a$Q4v!0'z%2Q4xQ5sQ5t!s1&vQ@=!#y$H3!1_'%3!1_'_3!1_''3!1_'J3!1_'6AM!#Gx@60!#xb<!1^k>3!1^kZ!w@%5zQ1^O3SD4!$Vj&!0'TM!2q8%3!2q8_3!2q8'3!2q8J!$\c%!#L08!sC/!w3/!0'?:h!v{?!2ptW!s-$4!0&B0!0&d&g!0'03A!0'03f!0'0460Q5|fD!0&g&!0&N'63Q!0%}$X!0%}&!0%l'BFQ!0%2$^!0%2&69!%^i%9M!&d#?!-^F'!/xm,!/wi%gQ6tO4SD5!s@,4Zg03PaQ9jQ6KQ1iO1SD6O4SD7Q77O3SD8O3SD9O3SD:O3SD;O3SD<O3SD=!$H=}!&bT7!,{v~!,{v'!&bT$8Z!&bT$D>!s4'!&bT2j!s<$!&bT,9MQ6oQD<!%mh+j!&bT%7UQ7UfF!}X&7U!}^$!}u$9c!%mL,!vl~!&<U%CF!&a_~!&a_67U!%mH'!s1$!%mA/7UO2SD?Q1j!sN'SD@!#n~$!s<,hO2SDA!%m+$D?QD@!s+$AQ7k!s/$?!%m+%D?!%m+D!wN$!%lv%7U!%lo2!wEe!%loL8OQ!/Vl3<O1O1SDB!&Zv$DC!%7N+DB!#NW5!5E$%O1SDD!&[:/Op!3Mt%2!$2H$!&[:~!&[:^kQ1!-nk$i!&XED9fQ6n!%l4;!}A%o!}A1qQD;!|a~!&XB&!|a/f?fL!&XB~!&XB28\Q8}!%{/1!v&%q!v&1rQD:!#4E/!/P;88f!vOf!/N5g!/N&18jQ8nQ8!$]9H!&+kF!,mY$!/E/~!/E/:!{\-!&QhC9f!&]\+!{a@r!x]1sQD9!/E+,}!y<$!s[4s!s[0D5QD8f8!ys,!#;@+t!tL$!y{4D5!sg17!/Em%!&&m,8ZQ9j!&_x$8ZQD6!so:7!u51!&7I0j!&7I%8XQ8XfB!zl&8X!#<3,d!#<3~!#<3'!&&Y&CG!&&R~!&&R+8X!&7:'!s1$!#<%/8XO2SDEQ1j!sN'SD!/&:%!s<+8lO2SDG!#<%%EQDF!s+$GQ7k!s/$E!#<%&E!#<%D!wD$!#<%%8X!&7:2!}Mq!wG2!&7:9DB!#:|$!&7:~!&7:]!#:|-5!~FFy!~ABz!|21{Q75!{R~!&77,CG!%MA$CGp!%ZM~!%ZM,!#3H'9=!#:~:{!v+0!&7/1j!&7//iO1!s0,!'+%'!sB-!&7/0j!&7//!#3T~!#3T$!$/w'!&7/~!&7/2i!&7/3i!&7/:i!#bM$HQ!%x;'!sc'SDI!#3w%!sC3hO2SDJ!#3~%HQDI!s+$JQ7k!s/$H!#3~&H!&7/J!x20!&7//!tm$!#I>~!#I>@!&7/0<!-IA$!/MSH!#H@~!#H@Bg!&6|D9f!&6|>!}<$!&6|-9M!&6|-?!tTK;!#5pD!&6|=!tT%!&6|,9M!&6|:!/7=1!&6z'D=O3O4SDKeQDK!&6z2kQ9fO!&6n'!&6wED7!s/'5Q!/8j-O3SDL!&6S0kQ9fQDLO4SDMeQDMQ!&6S1n!&6S$DN!&6S=n!&6S$DO!&6S$DP!sG52TO2SDQ!&6S$DR!sG6VO2SDS!&6S2DT!sQ6RO2SDU!#`8+!$gU$3SDV!%:Q$DWO2SDXO2SDY!&6P$iQ9RQDPQDYp!/8Y&DRQDXp!/8Y&DTQDWp+!/8Y%!so$p!&ne$!&6P7!v,$Q7QQ;0Q6|O!&2Q1DO!sD,!&3V4DQ!sb-k!sD4S!sD-!&3S3!ul%!t$&!&3S7DZeQDZeQ9lQ;0!wc&oO3SD[eQD[Q!&3SLl!#6o$!-J]$!s8'!&0a$D]O2SD!3600;NO2SD_Q1jQ;N!&2z$D`O2SD!&2z0;OO2SDb!sM$O!st&cO2SD!&2z1v!tQ-e!#7}+l!&1W&DfO2SDg!t&1PO2SDh!t&$P!&1E$DiO2SDj!y,&kO2SDlO2SDmO2SDnO2SDoO2SDpO2SDq!&1;-B^Q!%#%[B`QBc!%?WD!%8`'!%fu~!%fu&!uF~!&0B3!%fn~!%fn/9yQDqQ!&0B'!uZ~!&0B321!w{~!w{~!w{'!&0B3!uG~!uG+!&0B'D!/@\$_Q9z!|x~!|x'!&0B05!x#~!x#~!x#'!&0B75!x&~!x&1}QDoQ!&0B'!#5|~!#5|%!%NU0Y!x'~!x'~!x''!&0B8Y!x+~!x+0D^QDn!s/$\QD]!}0~!}0+!&0B&<O!&0B/!#Kg%3!x<~!x<~!x<'!&0B5<O1!u[~!u[;!xL&aQDm!s/$_QD`!uo~!&0B&!#rN/?fO!#n1~!#n1%!uK~u!&,n$!#uF1!uZ/!#t~2:!ue~!ue$!xF&dQDl!s/$bQDcp+01i!{<~!{<+jQ1^QDBO2!#ch'!{-~!{-0gQDk!s/$eQDf!#4T~!#4T,!#Y-&!%{r-!#Y='!#4T~!#4T~!u[$!%{r5!#4T%!u[~!u[7!xL&j!%Y6%DhQDi!xL~!xL-<[!$D;$<[fQ!x;~!x;~!x;'!%{r%<\!uB~!uB/!-dMEQ:}Q;R!%yh$DrO2Q1jQDr!-_$:R!%yh$D!6LG%Ds!sO>fO2SDt!sO&t!-b?:R!%yh$D!1Y$%Du!sx>lO2SD!'@j%Dv!-aE:R!%yh$Dw!sO&w!%yh9;R!%xn$D!24B%Dx!sx>}O2SD!2$G%Dy!tr=71O2SDz!sO&z!-b??D{eQD{eQ;;Q;RQ;HO2SD|eQD|!%wE%;Y!%u?$D}eQD}Q!%u?-o!%<-1<s!$V}0D~Q;^O4SE0Q!%r}-oQD~!%s>$E1!s?6eO4SE!t{%SE3!#YF$;h!%rp%<oO1SE!&9\%Q<pO2SE5!|5Z!$OO'!%Y+'E6!#59&!s>'!%rp/O!$OC0SE7!|s<;oQ!-Td6[!#3@~!#3@%E4Q!v1\E6Q!uK?!%rp8[!#3I~!#3I+!#`e'{Q7QQD~!%rh$E8!-R>0E8!%rh3D~!-R9/;u!%\&+!z0%!-Qp%!s1%!%\&3E0eQ9RQE1QE3Q!%rL'!w+~!%rL3oO3SE9!w&~!w&$!uI~!%rL4!uI$!#Fz~!#Fz&!yM6|O2SE;!%rL0E;!%rL,E<!yP-!%rL9!yP$!%rL&!s1%!yP51!yP%2!%rLAo!%rL0E=O2!wS~!%rL1oO!%rL~!%rL-E=!uLf!%rLpo!%rL%!w4~EQ<FQ!}t~!}t~!}t'IQ<JQ!}d~!}d&!%rL/!y@f!%rLq7!%rL-C!$hA+C!$h9e;!$h96;!#?e1Z!$h&1!%r'~!%r'4E;!%r'$E>O2QE<O!%r'9oQ1LQE>!%r'=!#<b$!%r'9!#6U$b!#6U+!%r'5E2!%r'6!s`%fO4SE?eQE?!%quL4ZQ!%qg'E@Q!-1t12Q=N!%o?440Q2IQ=>QDL!%jX7!s@$O4SE!,qO'!%jX2!t8%!,qE4=N!,qE4EA!%jX>=e!%ey9!%U9q!%T`+!+av,!%S=ASEB!,f4B6!%K1A2QEB!,f194!wS&2!$f2%!%'w%!%]t&EB!,2?,EB!x<&!,f-8!$gL>=y!,H<$E!$1x$!%+kP5!%0\'3!%4H/EDQ!%4H=!%QF$3SE!+n=,!%4H-!sF+FQ1!+y/H3!$gA/!,\^0O2SEG!#P$2!v6$!%df9!,]r$!,bE9!%UK6x!%S540Q=zQ!,\n/O!%bH07!z|f4!%'a8@YO2SEH!{66!s/%A7!s8'v!sl17@!%&a1EI!{fBJ!,a<B!,Kc$EK!{i>5QEJ!{i:!4MF%4!4MF$SE!%Cs+!%c$&EJ!{l/J!sS%!,V#2!{d>>C!{d&M!{dV9!{d+7!{d1N!{d?7!{D'O!{d9!sF+P!{dK7!$p#8!,XG2O2SEQ!{oF=KQ>:!,]k9>7Q!,YF6>!%TH54Q>DQ!,Uc,O2!ss4!,ZG&=!#5|A9!|C&;!|Cf8!|C97`O2SE!,Mv<9!%480!sl,Ba!|C3!%LbAET!{T:;!{T&9!{T&U!vi+!%_c&ET!{T/T!sS%!,QM0!{R?V!{R&V!{RV=!{R+;!{R1W!{R?;!{2'X!{R9!sF+Y!{RK;!$xS=4!5jo7SEZ!{[F!zV0MQ>!#4`5!,Ro'!%T&,8Q>WQ!,R5'O!%_80=!zu&?!zuf<!zu9DDO2SE[!zu<D!+_;/!sl-<[!zu3\!zuB]!zu/!%S~,!%_h&E]!z[/]!uw%!,K8/!zY>\!%M2ZAf0QCQ!,Ty@?!%#k=!sC/!z>G?!z>?!5iGZ!yH+?Q>[!,R0/!,MA+!%^:&>d!,O?-!,JJ&!,O?3!%IY,!%\F$!%IY&SE^!%\92!sQ/!%Dm|C!,zT6!%C'BE_!%[g,E_!x`$!%[g5!,IG,!%[M$!,I7'!wQ$!%[=$E^!%[=;!#7+,!5i1%4!%gY$SE`!t$+@f0Q>q!t#+!%[G6!,K|,!%[,$!,Km&p+04B!{BS!,Iq,!%Zu`F!st-!wz'!%Zu&?d!#UC'?e!#UCdN!#UC6N!%>V9P!%Zu~!%ZuRFQ?;Q?<!%Zc@!y?-!5gf%4!5gf_4!5gf'4!5gfJ4GO1O1SEa!#5$:G!#5$P!su&b!#5':!5gPU!%ZR8t!%ZR'!,J6$!%Yc1!,J#0?1Q!,Ip&!%YE-!,DL-?7Q!,Ia3?9Q!,IUJ!%eZ%F!%eZ'EcQ!%Xp+!,I;+BQ2KQEc!#3w&!xQUGQEcQ>|O<SEdQ!%X^4?0O3SEe!s:-BQ?2O3SEfQ!%XC1!,A[-?JQ?8O3SE!%Wj3!,Fo2SEhO2SEiO2SEjO2SEkO2SElO2SEmO2SEnO2SE!%Wa'EdQE!%Wa+E!%Wa9H!%Wa-C!%Wa@H!%Wa-B!%WaIH!#9reE!#R~97O!,>'EEO!%V|2!su,@1!&~lNEpQ!,=a'!%V\FEpQ!,<d5!%VQDEeQE!%VQ3EpQ!,;N&0Q?tQ?uO6QEe!#;J&vQ!%P},EaO!%S20>vO2!%V;3EfQE!%V;0H!%V;3>wO!%V;,?!%V;1Ek!se3!%V;+A!%V;1Ej!sR3!%V;+@!%V;-?IQE!%V;3EpQ!,:;0Q?zQ!,9|&!,9I-EgQE!%UT3EpQ!,9>%@3!%U9+@3!%U90@3!%U9=F!#;$'SEqO!%U3/EbO!%U39Eq!sd-!%U37!3C^$2SEr!%U3-E!2Rk%!#=X`P!#=X6P!#=X9R!$,4'!'iK1!#q#;!%U30VO!,5`3V!vQ+fjO!$&[~!$&[$!%UB~!%UB~!%UBq!s+$j!s+$!,4z$l!s+$m!+i4$!2M:$!,3W'D4O1!$rm%AA!%K$>!,/h'!+#t+!+$-'JQD9O3SEtO3SEuO3SEvO3SEwO3SExO3SEyQ43Q@VO1SEz!z6&@WO2SE{!{Ib!-Yu'SE|!{L/3o!{L1C!07%1SE}!{=<!,-{8!%%{~!%%{'!,-{$g!%KM$E~!s4'!%KM2f!s<$!%KM,AAQ6oQEx!%&-+f!,-{&XQ@!%6@+@!%6@,AR!%%j,EzQ!wR\E|Q!vl?!%KM%>4!%KM~!%KM6@X!+`m+X!+`m3XO2SF!'Un$!sN%SF1!#[;$!s<,hO2SF2!%%J$F0QF1!s+$2Q7k!s/$0!%%J%F0!%%JD!wN$!+F^&X!%%52!wEe!%%5L!,#6&9@!$Tk+91!1p&0BfKp!5yF%29p+03m!%Jo~!%Jo^gQ1!+7}$V!%JoDAT!%Jo>!|c%o!|c1qQEw!|'~!%Jo&!|'/f?fH!%Jo~!%Jo2@i!#3m&!+|''F3!%7#1!v:%q!v:0@FQEv!#3w/!+|'$uQ5u!%6q'!%_0$!t7%60!#3w~!#3w'!+|'3!-P1$!+|$~!+|$+u!+|$+u!+|$3uO2SF4Q1j!sN'SF!/<-%!s<+8lO2SF6!#3y%4QF5!s+$6Q7k!s/$4!#3y&4!#3yD!wP$!#3y%5u!%CE2!wGG!%CEF!'Q#7!%CE1@qQ!+y^0!1eB$F7!#<G$!%CT~!%CT]!#3a,!%NtCATQ@E!#3a@!+y[-AAQ@GQEuf!+y[,@tQ!}-9!+yS-AAQ@IQEt!%@`&!#S2&1!+yS?h!+ySAAeO!+y5=f!t5,3yQ@eQ@ef?!#?7&e!~>,@u!#?7~!#?73!&,J'!~>$!&,c+!#?C~!#?C,e!#?C+e!#?C3eO2SF!+^e$!sN%SF!+^{%!s<,hO2SF!+^{%F8QF9!s+$:!~H$8QF!+^{&F!+^{FeQ@!1{o&@e!#?C~!#?CCzQ!+u60!~H&;!wf,fZp+03jp+03k!+u6~!+u6f!~a/^!#?DD@H!~aBI!~$1JQD9!wee!'z^5!+u929!+}\,!+u9+SF<!sP&!s/K!+ui&!#^^,!,Km68>!2Nb78;!+v,P!+u<C!1ipX!,Ih$7O2Q7\!/fg&i!0N6+6SF=!tF~!84X%!tK$!/bd'O6SF>!tCC!+wX}A3Q8C!,&4D!s=:!u1-F=O8!+wY5!+$`e!{K5!}7$f4!+wq1!s<+i!s<8e!+xE77!sk%1j!,'g%O2QA!$YJ+f9!2Jn&!sS$8!sl2!s<%:!t@1!sB/Q1{f7!0g6$!+y%I!s+5!+y;6!0gQ/!$qt$C!+y8%C5!$FU+!#j~'C!+y;0?f@fOp+03dp+03gp+03iO!#6Y$!#77$!#wb$!3rZ$q!s+$!#h{$!,io$!3rc$u!s+$v!s+$!+x99@~!#@g:J!#5e/!%h\$4!s_,!#XO+!%h\4!sg$!%h\-AA!%h\%3!+lK0g!%h\'@g!%h\6!so%7!#O]0!%h\0f!+y#&fQ@f!,;@+f!zC+QAS!#LI~!#LI3>5!+xp~!+xp,f!+xp+f!+xp3fO2SF?Q1j!sN'SF!%}_%!s<+!#L=$!%}_%F?QF@!s+$AQ7k!s/$!%}_&F!%}_E!wD$!#@s&f!#L=~!#L=B!%h\&!1z\&!#L-~!#L-h!%h\CAT!%h\>!#UU$z!|21{Q75!{R~!%h\,>!#5'%>5p+03!#m`~!#m`%!#3H+A;!#4j9!%h\-AA!%h\2f!%h\/e!%cP'eO1!,,G'!sB-!%h\0f!%h\/!#Xw~!#Xw%v!#M\'!vw~!vw%!%h\'eO!%h\2!s8%!%h\5e!#]&$BQ!%W@'!sc'SFC!#3w%!sC3hO2SFD!#3~%BQFC!s+$DQ7k!s/$B!#3~&BO!%h\I!x20!%h\/!4yQ$!#N0~!#N0?!%h\08!+0\$!,-4H!#f,~!#f,BU!%h\DAT!%h\>!}<$!%h\-AA!%h\-;!tTK;!#5pD!%h\=!tT%!%h\,AA!+xZ<!%h`-!s_$!%h`'EyO3O4SFEeQFE!%h`2gQAT!%h`[!+x3-O3SFF!%h`0gQATQFFO4SFGeQFGQ!%h`1j!%h`$FH!%h`=j!%h`$FI!%h`$FJ!sG52TO2SFK!%h`$FL!sG6VO2SFM!%h`2FN!sQ6RO2SFOQ5xO3SFP!%/g$FQO2SF!s@$S!%hT$eQ9RQFJQFSp!+x4&FLQFRp!+x4&FNQFQp!+x4&!so$p+03a!%hT9F!$,_&B5!%hT5FI!sD,!%hT4FK!sb-!%hT3!um$!sD'!%hT3FO!t$-!%hT7FTeQFTeQ9lQB!#;h$!%hT$FUeQFUQ!%hTL!-I&$FVQ!%hT'h!%hT&FWO2SF!$Ti$!313,:7O2SFYO2SFZ!sw0BFO2SF[Q1jQBF!si&\O2SF!5x~0BGO2SF^!sM$G!%h;$F_O2SF`!sM&!2Ku'!si%aO2SFb!sB'!28%1!se%cO2SF!%iW06CO2SF!u&%C!%hz$FfO2SFg!yS&hO2SFiO2SFjO2SFkO2SFlO2SFmO2SFnO2SFoO2SFp!%i+-!2<m|!%i+4!,:q~!,:q&!uF~!%i+3!-@f~!-@f&!%i+&FpQ!%i+'!uZ~!+rH4m!w{~!w{~!w{'!+rH4!%n&~!%n&0{QFoQ!%i+'!|x~!|x&!%i+01!x#~!x#~!x#'hQ:iQ!3K3~!3K3$!%hs'FnQ!%hs'!#5k~!#5k%!%DX0U!wr~!wr~!wr'!%hs8U!|w~!|w0FXQFm!s/$VQFW!|w~!|w+j!$q2,!%hs,!#K~%o!x<~!x<~!x<'!%hs58!%hs,!u[~!u[2!xL&ZQFlQ9RQ7eQFY!uo~:pQ:rQ!3%A~!3%A%!u9}!+oQ&!$:t=!$:p2:!ue~!ue$!x4&]QFk!s/$[QF\!}Z~!}Z-F!,YG%!$0p&!}L~!}L~!}L7F7!uM~!uM4!x0&`QFj!s/$^QF_!{'~B3QB4f0Q!$&M4k!+mH~!+mH+Z!ug&bQFiQ9RQ92QFap+01e!xO~!xO+jQ1^Q91O2!2g>~!2g>0!uf&dQF!2Qi$AQFc!#<5~!#<5,!#`~&!%pT-!#a5'!}g~!}g~!}g&!%pT58!%pT,!u[~!u[2!xL&g!%W>%FeQFf!xL~!xL-Ba!$__$BafM!x;~!x;~!x;'!%pT%Bb!uB~!uB/!+mHMBH!%pX$FqO2Q1jQFq!+g1:H!%pX$F!%q%%Fr!sO>fO2SF!%q%%Fs!+kB:H!%pX$F!%q%%Ft!sx>lO2SF!%q%%Fu!+iN:H!%pX$F!%q%%Fv!+kB:H!+kB$F!%q%%Fw!sx>wO2SF!%q%%Fx!tr>xO2SF!%q%%Fy!sx>}O2SF!%q%%Fz!sx=71O2SF{!sO&{!+kBCF|eQF|!+kB$HQBDO2SF}eQF}!%qV%BJ!%qV$F~eQF~Q!%qV-k!$so$!2aM'Bj!$ql0G0QBLO4SG!%q=0kQG0!%qV$G2!s?6eO4SG!#f%$SG4!+en4!+eZ19aO1SG!5'0&9bO2SG6!}IZ!3/P7!#SPBW!#3n~!#3n%G5Q!uKz!%q&9W!#3w~!#3w'!+dt9G!&V2$SG7!+dt0G7!%q23G0!+dt/!+df-!yd$!+dX&!s1%!%[13G!%j`$G2QG4Q!%q2'!w4~!%q23kO3SG8!w2~!w2$!uI~!%q24!uI$9!uI~!uI$!%q24G!&]=$SG:!%q20G:!%q2,G;!yP,!%q2:!yP$!%q2&!s1%!yP52!yP%3!%q2Ak!%q20G<O2!wS~!%q21kO!%q2~!%q2-G<!uLf!%q2pk!%q2%!w4~EQ<FQ!}t~!}t~!}t'IQ<JQ!}d~!}d&!%q2/!y@f!%q2q3!%q2'!15Td!%pE~!%pE4G:!%pE$G=O2QG;!#DA$!#4561LQG=!%pE=!#B[$!%pE9!#5h$b!#5h+!%pE5G3!%pE6!#<t$eO4SG>eQG>!%pE=BhO3SG?Q!+b,1nQBn!+`H5lQ2IQBlQFFQ!+[a9FFO4SG@O!%p/9!t8%!+[a5n!+[a4G@!%p/>Bu!%p/:!1n_p!1n-+!+KS&!1mt/!+KP7!1nt%Q!1mbBGA!+W&B2!+W&AnQGA!+W&840!wz&!8iw&!%C]%!%pV&GA!+0v,GA!xc&s!%pVT!0,s[1!'Xe'o!%IyI!+OI%!%Iv8!sC/!'\r:Bz!se2!'Xu,o!%X0/!+Oj0!#O%4!v7$!%pW9!+Po$!xE0!0b%3Q!+PN60QB~Q!+P-/!#3a$!0``y!0`N'A!+Mu7A6O2Q!0_gBGB!+SS=!0_[@GB!+Bg/!0_A+!%oK&GB!za/!&V&$!+K#3!zY8!%w{$!%w4-!%vr$!%vX4!y4/C:!xo$!%v4G=KQC9!+Of=!%v-5!+J=64QC=Q!+Iu,!x^%!+MH1!%sMA!%vWv!%vE'@k!y17@vO2Q!%u|BGC!xN/!%ts,!%lE&GC!xN/C!uD%!+H70!xL9M!s+$!%st,!%sZ$!%s@4!xL/@!7Ti$!%riG!+Lm1!0Q=6!+G{68QCCQ!+G['!}r&!%r'~dQ!%qq'F7!wo7F;O2Q!%qPBGD!wo0!%q6+!%iY&GD!wo/!%xR$!+Br0!wm8V!s+$!%p7,!%ou$!%o[4!};0!-gm$!%n{G!vz+;QCH!+Fz/!%nh+!%gf&CK!+E--!+Ai%!+E-4!%lO,=Q>]Q!+A?'SGE!%gf1!sQ0!%Tr-!%o^p!%oL+q!']o-!x\7!$z#'!9|;&!%oCBGF!%h5,GFp!%nz$!%h53!+Bd,>!v3$!+BT'!{{$!%h5$GE!+DL<\!%gs0`!%gs@Y!%gs0!+Dk++04>!%p7Sp!+By'!%gs`B!st-!%gs2Cp!%QF'Cq!%QAdJ!%QA6J!%QA9L!%gs~!%gsRBQ>fQC_!%gs@E`!#DaZEf0Q>r!%gM@CO1O1SGG!#DU94!8WtM!sR&1SGH!#Dd9!t<'I!%gl:H!%glji!%gl'!+F=$!%gl1!+F-0?1Q!+Ew&!+B37!+Ec0?7Q!+ET3?9Q!+EHJQ>lQ!%gg+k!%gg0!%t@'Q!x\UCQ>lQCXO<SGJQ!%gg4CYO3SG!-R:,?BQCZO3SGLQ!+A+:C\O3SGM!s:-JQC]O3SGN!%gu2!+DP2SGOO2SGPO2SGQO2SGRO2SGSO2SGTO2SGUO2SGV!%gu&GJQGV!%gu'GUQ!%gu7D!%gu-?!%gu@D!%gu->!%guID!#:%eA!%gu8D3!%gu'C[!#:+?!+6Q%!sJ't!s=/!s;'v!t81C~!%h8NGWQ!+?nOGWQ!+?cWGKQGT!%h82GWQ!+?X&YQ?tQCyO6QG!/:0$<QCSQ!%d&,GGO!+<D1S!%h85GLQGS!xj2!+?M3TO!%h8,;!%h81GR!se3!%h8+=!%h81GQ!sR3!%h8+<!%h8-GMQGP!%h82GWQ!+?B&\Q?zQC{O6QGM!ut'!0&|/GH!ut3!{7$!+?71GNQGO!%ha2GWQ!+?+%D1!%ha+D1!%ha0D1!%ha=B!%ha+GX!%ha0GIO!%ha9GX!sd-!%ha7!+U6$2SG!1io/GYO!%haeL!#>F6L!#>F9N!+>k^R!%h^'EsO2ff!#z$~!#z$%!%hO~!%hO~!%hOs!+>dHz3Hs!vJ%zi2{3Ef!4\J${!s`E|3A!5~c%|i2}2H!#l5$}i2~3Hsx!s3$~i304HlfmpB2130i314RD7!s[$31i323C!s3&2i333C4!uV$33i343C32!s3$4i353C0z!s3$5!s+,2mi363C!4Yw$3!tV%li373FR!y2$37i383Pz!v9$38i393Pza!s3$9i3:3Pin!s3$:i3;5Pstr!tr%;i3<2PS!s2$<i3=3MO!s?%=i3>1T!s1$>i3?3MZ!s>%?!s9'@3_H9pB013@i3A3HGR!s3$Ai3B3_H8!s3$B!xH7!xn/i3C3_H7!sS$C!sSED3_H6!sS$D!sSEE3_H5!sS$E!sSC!sF+0!ss;F3_H!y@$3F!sSEG3_H3!sS$G!sSEH3_H2!sS$H!sSEI3_H1!sS$I!uwEJ3_H!s3$3J!sSEK2_H!sR$K!sR?2!sR$L3Hfl!xv$Li3M3HIN!s`$Mi3N4HOUT!s4$N!uDEO5H!zG%013O!tqEP3HPB!sS$P!sSEQ3HHD!sS$Q!sSER3HPV!sS$R!sSES2HW!sR$S!sRET2HS!sR$T!sREU3Hsp!sS$U!sS=i3V2RF!wB$Vi3W2Ch!s2$Wi3X2Cp!s2$Xi3Y2Cw!s2$Yi3Z3Hol!s}$Zi3[4Hao!y&%[!wfE\4Eout!sT$\!sTE]3Ein!sS$]!ucE^2Lh!sR$^!sRE_2L!v6%_!sRE`2Lw!sR$`!{,Ea2HC!sR$a!s+$Gi3b2MF!s2$b!t8C!sL$H!sLH!}`Fc3HR!tY%c!sSC!wNC!sl$J!sLHK!xBEd2Zs!sR$d!sxHW!v/HX!sLHY!x/C!v{%i3e2MP!s2$e!w/Ef2M!}F%f!tRH!#66Eg3Hpb!sS$g!syHK!syEh3Har!sS$h!sSEi3Hsc!sS$i!sS'1!{X<j4El!5xj$3ji3k3Eh!s3%k!xxEl3Ew!sS%l!sS=i3m3HS!#;A$mi3n3HRZ!s3$n!t/Eo2H!#8'$o!u>+0!u>;p3Hlf!sS$!~w$2ki3q4Hni!#;a$qi3r4Hni!t%$3ri3s3Hpd!s3$si3t3Hao!s3$t!sb$ji3u3Hs!#5=$ui3v3H!#ho$3vi3w2H!t6%wi3x3P1!uQ%xi3y3P1!t<%yi3z3P1!sY%zi3{2P!#=e${i3|2P!#A?$|i3}3HDI!s3$}i3~1X!s1$~!tQ$Oi402m!su$40i414reg!w2$41o").
Qed.

(* ------------------------------------------------------------------ *)
(* +0xec (pending = 0): the RANK test (+0x4c4) when it lets the call go on *)
(* (Defl6_2p.pend0_blk, which asks no input -> FINISH)                  *)
(* ------------------------------------------------------------------ *)

Lemma szwrap_congrp : forall k a b, 0 < k -> (exists q, a = b + q * 2 ^ k) -> szwrap k a = szwrap k b.
Proof.
  intros k a b Hk [q ->]. apply szwrap_of_mod; [exact Hk|]. apply Z.mod_add. lia.
Qed.

(* the code's RANK of the old flush (a5: sll / slti / and -9 / addw) and of the new one (the compiler knows flush <= 5) *)
Lemma rank_code_lfp : forall lf, - 2 ^ 30 <= lf < 2 ^ 30 ->
  szwrap 64 (szwrap 32 (Z.land ((if szwrap 64 (lf mod 2 ^ 64) <? 5 then 1 else 0) + -1) (-9) + lf mod 2 ^ 64 * 2 ^ 1)) = RANK lf.
Proof.
  intros lf H. rewrite szwrap_mod by lia. rewrite (szwrap64_small lf) by lia.
  set (c := Z.land ((if lf <? 5 then 1 else 0) + -1) (-9)).
  assert (Hc : (lf < 5 /\ c = 0) \/ (5 <= lf /\ c = -9)) by (subst c; destruct (Z.ltb_spec lf 5); [left | right]; split; first [lia | reflexivity]).
  rewrite (szwrap_congrp 32 (c + lf mod 2 ^ 64 * 2 ^ 1) (c + lf * 2)) by
    (try lia; exists (- (lf / 2 ^ 64) * 2 ^ 33); pose proof (Z.div_mod lf (2 ^ 64) ltac:(lia)); nia).
  rewrite szwrap32_small by lia. rewrite szwrap64_small by lia.
  unfold RANK. destruct (Z.ltb_spec 4 lf); lia.
Qed.

Lemma rank_code_fp : forall f, 0 <= f <= 5 ->
  szwrap 64 (szwrap 32 (Z.land ((if 0 <? (f + -5) mod 2 ^ 64 then 1 else 0) + -1) (-9) + f * 2 ^ 1)) = RANK f.
Proof.
  intros f H. assert (E : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5) by lia.
  destruct E as [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity.
Qed.

(* lf is the old last_flush (prob_blkh's a5) *)
Lemma pend0h_blk : forall regs m1 m X lf,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> getr regs 12 = zw 0 -> getr regs 11 = zw flush ->
  getr regs 14 = zw (cs_avail_in (ds_strm X)) -> getr regs 15 = zw lf ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> - 2 ^ 30 <= lf < 2 ^ 30 ->
  (cs_avail_in (ds_strm X) = 0 -> flush <> 4 -> RANK lf < RANK flush) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x1a0)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 12 = zw 0 /\ getr R 11 = zw flush /\ getr R 10 = getr regs 10 /\ getr R 13 = getr regs 13
    /\ (forall r : reg, reg_in r [12; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X lf HDI HRG P12 P11 P14 P15 Hai Hlf Hrk. open_di HDI. open_hregs HRG.
  destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in P14.
    destruct (Z.eq_dec flush 4) as [Ef|Ef4].
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat); (12, ELit 0); (14, ELit 0)] 12%nat
        [true; true; true] NoReads NoBounds (@nil Z).
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
    + pose proof (Hrk Hz Ef4) as Hr.
      rewrite <- zw_mod in P15.
      pose proof (Z.mod_pos_bound lf (2 ^ 64) ltac:(lia)) as Hlb.
      run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat); (12, ELit 0); (14, ELit 0);
               (15, EVar 36%nat)] 24%nat
        [true; true; false; true] NoReads [(36%nat, 2 ^ 64)] [lf mod 2 ^ 64].
      1: rewrite (rank_code_lfp _ Hlf), (rank_code_fp _ Hfl); exact Hr.
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat); (12, ELit 0); (14, EVar 36%nat)] 12%nat
      [true; false] NoReads [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* the RANK test's Z_BUF_ERROR: strm->msg = z_errmsg[7], return -5      *)
(* ------------------------------------------------------------------ *)

(* the GOT slot deflate loads z_errmsg's address from, and z_errmsg[2 - Z_BUF_ERROR] ("buffer error") *)
Lemma got_errmsg_cell : forall m, rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> cell DPImg.psegs m (0 + AddrP.a_deflate_2) 8 AddrP.d_z_errmsg.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext DPImg.psegs 8 m (fun _ => None) (zw (0 + AddrP.a_deflate_2))); [| rewrite u_zw_small by lia; lia |].
  - etransitivity; [vm_compute; reflexivity|]. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

Lemma errmsg7_cell : forall m, rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> cell DPImg.psegs m (0 + (AddrP.d_z_errmsg + 56)) 8 AddrP.d_lit_zerr_buffer_error.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext DPImg.psegs 8 m (fun _ => None) (zw (0 + (AddrP.d_z_errmsg + 56)))); [| rewrite u_zw_small by lia; lia |].
  - etransitivity; [vm_compute; reflexivity|]. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

Lemma zsl_upd_msg : forall mem' strm' p' S' st v,
  zsl_scalars DPImg.psegs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars DPImg.psegs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof.
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field DPImg.psegs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_io : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msg : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_io (ds_strm X) v) as (E1 & E2 & E3).
  apply (DeflKit6p.DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msg m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

(* +0xec with pending = 0, no input, flush <> FINISH and RANK(flush) <= RANK(old flush): ERR_RETURN(strm, Z_BUF_ERROR),
   straight to the epilogue (+0xda4) *)
Lemma rerr_blk : forall regs m1 m X lf,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> getr regs 12 = zw 0 -> getr regs 14 = zw 0 -> getr regs 15 = zw lf -> getr regs 11 = zw flush ->
  getr regs 10 = zw strm ->
  flush <> 4 -> - 2 ^ 30 <= lf < 2 ^ 30 -> RANK flush <= RANK lf ->
  rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrP.d_lit_zerr_buffer_error ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) M s6p_rom)
    /\ DI m1 M (set_strm X (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 12 = zw Z_BUF_ERROR /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [11; 12; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X lf HDI HRG P12 P14 P15 P11 P10 Hf4 Hlf Hrk HR0 HMSG. open_di HDI. open_hregs HRG.
  pose proof (got_errmsg_cell m HR0) as CG. pose proof (errmsg7_cell m HR0) as CE.
  (* the symex reads at a literal address: fold the table sum *)
  let a' := eval vm_compute in (AddrP.d_z_errmsg + 56) in
  change (cell DPImg.psegs m (0 + a') 8 AddrP.d_lit_zerr_buffer_error) in CE.
  rewrite <- zw_mod in P15.
  pose proof (Z.mod_pos_bound lf (2 ^ 64) ltac:(lia)) as Hlb.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0);
           (14, ELit 0); (15, EVar 36%nat)] 32%nat
    [true; true; false; false] [RVal (ELit AddrP.d_z_errmsg); RVal (ELit AddrP.d_lit_zerr_buffer_error)]
    [(36%nat, 2 ^ 64)] [lf mod 2 ^ 64].
  1: rewrite (rank_code_lfp _ Hlf), (rank_code_fp _ Hfl); lia.
  lazymatch type of Hms with
  | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
      pose proof (DI_st_msg m1 M0 X (MSG_ERR Z_BUF_ERROR) a HDI ltac:(lia)) as HD1
  end.
  rewrite HMSG in HD1.
  ex2. split; [exact Hms|]. split; [exact HD1|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
