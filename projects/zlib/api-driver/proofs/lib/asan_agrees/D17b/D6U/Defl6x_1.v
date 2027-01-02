(*         (Part D, unit E, E15 W1,           ): deflate()'s GZIP_STATE with a header record (status 57, wrap 2,
   gzhead <> NULL) on the set-16 UBSan image, on Defl6w_4's kit (       's E14b):
   - [gzx1_blk] +0x280 -> +0x668: strm->adler := 0 (the crc32(0, NULL, 0) result), 31 139 8, the flags byte from the
     record's text / hcrc / extra / name / comment, the four time bytes, the extra-flags byte's value in a0;
   - [gzx2_blk] +0x668 -> +0x774: the extra-flags and os bytes, and with an extra field its two length bytes;
   - [gzx3_blk] +0x774: hcrc = 0 -> status := EXTRA_STATE, gzindex := 0, +0x870; else the crc32 call over
     pending_buf (ra := +0x798); [call_crc_pb] that call (Crc6u.crc32_run6u_rl); [gzx4_blk] +0x798 -> +0x870;
   - [gzx_hdr_blk] all of it from +0x264. Its state is the model's (DeflateGz.deflate_gzip_header_g, non-NULL branch:
     [gzx_st], [gzx_st_eq]).
   The record's memory ([gzx_cells]: the struct, the extra bytes, name / comment up to their NUL) and its apartness
   from the regions deflate writes ([gzx_apart]) are premises over DI's reference memory: stand-ins for E15 M1's
   TREP_GZ_HDR until it lands (        /                interface). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6u_4b Crc6u Defl6w_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_4_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2 Defl6u_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3, text-local per     ;               for                every Section proof pinned by its suggested Proof using *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import L1SymSplitE1.   (*      split:       's helper                            , placed in       *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Defl6x_1 () := KReplay.lz_vm "#%R]C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z!tLh8GzHeader9gz_h!s0$00C!s~U4D17b3D6U9DeflKit6u2DI!sod6uApi8DEFL_K6u!sui9!su$FR!sva8!sv%_15HREGS!yA25Logic2eq00C8!wkUPropExec4getrK!zgD!{|>1Z!{u/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zw!to@1!t0Y8DSLayout6p_strmC!}Br9ds_gzheadC<!y>cx_13FXG4Walk9gzx_cells!s~vapart!zK83and00C56Stdlib6ZArith6BinInt1Z2le!v_s8ds_level!t#s;ds_strategy!t&s:ds_pending!vJ<3add!sC=mu!ugt>ds_lit_bufsize!x3>t!tf=pow!sC<6modulo!}?Y6MemRel4cell!#6Q^6Segs6u8s6u_segsK!#<m:3nat!#5,3!sE21C!#;cm8gzh_tex!v|>opp!t@uime!s{o6gzh_os!syo=gzh_extra_len!uxthcrc!#5|p7gzx_bufC!#Arp!u{&!y6<4land!u@vstr!w;tna!z5q;gzh_commen!#:982ex00I!#A^T6CatSim6msteps!#BIamkst!#4le7s6u_rom!xZu1_!toa!s|%w_46gz_xfl!#LL;4bool00!#8[X9!#C~$Tac6reg_in!#7M;4lis!#7m>!sF%1K!tuA2!w/q:!~}&_nzI!#G]<0I4!~F&9micromega:ZM!s1';!~[%!t[$!#PT=!uW%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!{1>!v>$!uvG3!sj<!#Vr&2!wk<8B!sl&C!z\@CZ!sT$Checker_sound!#P172eq!}5D1!t:A=!t:0C!{2<4fin!#Gy=ltb!~Evstr_nz!tc+5Lists4List2In!{R=prod00K!sFA1!t~vr!#PC$!#Hr^<disj_frange!#Q5q;!tq$egionsC!ye73not!{DD1!#Ki<of_nat!#<Fqnul_len!vsV3D6S@DeflSlow6_1_free6wf_lb!vxr>!#U/'_hull!#Ay8or!#=HW3D6S3DS68ds6_SIZE!#Z&YZ!#Z&%8zsl!sn_!#Zr&=p!#T4&_buf!#6zD5!|~vcell_m!|4v!t#$!#j,-!x721!xQ85False!#<T7!#:N5!#;@E3!spI5!spE7!uA<2!~-<=mod_pos_b!#9w$!#8i:1t!#aWZ7BitsLib2BR!#G^^!#iH,Fd!sojRZ!#[ir9ds_window!t$s7ds_prev!s~whead!s~w!#g6zw_siz!#dWs<ds_hash!t'%!{R`6BR_out!#6|a;dsl_scalars!sqb:dsl_array!#\ff9TreeM!s0$tree_len!toc9dsl_pendA!#B8_9!s7$!wB]!sm&6mapped!uJb8d!#<t_!tZ&5!#EF]!tY,p!#4El6ZIface7arr!#bLi!sx/ge!|Ec6p!#6#$!sldhead!#Bga;z!}yd!sq'9zsl_inpu!#\m_<DeflBlkApi6u:zsl_outA!#}keKit6u6RZmisc!ssi3CST!ual5rod!u\k3GDo!#S+<sub!{ym3arr!#;-r8cs!y^&!#Om;length!tGs:cs_out_!#@Tu<cs_avai!{5$!#RV76eq_in!#Dhi<!#Sh$_fact!~6c6zp!#>j]!sl'5zp_in!uTi9dsh_flush!svi8!#<<$_i!#\h5;ZifyClasses;rew_iff!y7$!x22Peano2lt!siB5mkre!#jr<3nat!$&\44Znat5Nat2Z6inj_l!|$=3fs!sC-!#]B$7ListDef3nth!x4V!#Wh'!#4Y%_free3ZRF!tS=snd!$2P@;bv_unsigne!{Xe6uApi5dpu_S!sri8dpu!#J:Z!su66dpu!{bg!ss,za!#=Bcp_zalloc!tdof!tdb8zp_zfree!tc_!$;x'9frame_img!#=;k6zrh_S8!svl9zrh!z#$!sym7zrh_PB1!swl5zrh_O!su_4DS6u<ds6u!$5I'!stc@!st/_buf!#L0_:fields_!#5vX!#Q}3l!s1$!#NZfvals!#n769nth_error!vhd:!vh$!$<-Z!sr1=!sr$!$;y'!#Jmeadle!#E6w!t#[!#>|6!#k:$ij!ugY:FillWinMem5!sp$!#=9j:zr!#pw'!#p<;eq_dec!#?v16Specif7sum!$'j$K!#?896Forall02I!}5Y!$+3$8sidecond!$+{Z!sn+c_deno!}1Z!$,i+3mkE!#@k<app!t/c6NoVa!#Y&Z!sm,2F!$0Lc3F0'K!x'i5!snY!$O$,4e!$%V$!t^i1K!$[z?5Instr;branch_!sX$6!u8j3!tHT1!tHj8!snj=!snj1!x:j3!sn`6!#5]$!y$V5!sXT2!vXj;!#@`_<cell_read_a!#Vm88!#Vm$_r!#8j;9mod_smallK!$13?!$9}/2!#x{C5Psatz06!sOK2!tLN1!#xn?3!$5oE6!$Cc^3rdnC!xmc2ed!$ic:?!s<26BvBase=bytes_le_to_Z!$J:=xor!uyF7!yF85proj!#}=<6ltb_ge!sFA!$V5=7add_0_r!#?PB1!#>`_9scs!#>ah=!t^%_of_rev!$$f73and!t~[!t7,7pins_okI!#3]h0!$'+D4!}PK5!sOK7!{{evv!vgc8vb_go!#BTe8f!soj7rg!so$I!#:zf!#Ga`7flat_ok!sk`6sok_ok!#4lJ>Riscv!sE+8store!tR\!vu,>symex_!su'I!#f#8e!#e=Ee!#fKA7!#g6%!sMB9and_morph!#<x8!#gx$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#hvDapp!#7u<to_na!#7u<>pow_pos_nonne!$iY<:pow!sJ'!}Mc!|\&!}Md;!yV&ou!$_1r5dfCx!#G9`9sym!$}L%!#JRj<!#4-`sentry00K!slg!uJk:!snj7!snj9I!xcj!#85`3run!|,d!wp$!t]%!%+f=N00!#ra@5bv_eq!#:T`regs!#:Td_reg!#=cdchang!$6QZ!sn-sr_pi!$9eZ!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#I#^!v-+_log!#OAU7CatExec6wbytes!#NWRZ_to_le_!sc%!$\f<orC!#3nb6szwra!#=H<3div!#?e79eq_rect!#N:-!$Mt-ex01!#w6dw_4;DI_put!v'$!#lAs!t#|set!$I]w:cset!#oFk9!t%&Lz:crc32_init!%1nuflag!#md=shiftr!#}Tg;DI_s!v?m>!wB'etters@!#y1&!xMn!t1;!zY+!$`<t!wU$_mach!$\,qland255_mo!$jM<?!x\%_div_pow2!xeh9HREGS_vi!%$r<3eqb!#qT<orb!#6g=e!$@Im>Z_HUFFMAN_ONLY!#e<;tra!#=ea6s!$JU]!#?A+:!${p$_subC3!#By$7tactics<f_equal_help!$?E;sy!%#Vrxfl_val!%$Tt2_s!#5Vrxfl_rang!~#r9low8_of3!%#Iq;!#>O$_low8".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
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
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DEFL_K6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).

Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLN : adler32_null_run6u.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6u ROM SSAFE.
(* [comment removed for export] *)
Hypothesis MEMSET : memset_run6u.
Hypothesis TSB : tr_stored_block_run6u.

(* [comment removed for export] *)
Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Defl6u_1.FRM sp).
Local Abbreviation FRM_keep := (Defl6u_1.FRM_keep ROM mem S p zp ds flush ra sp HF).
Local Abbreviation img_DI := (Defl6u_1.img_DI ROM mem S p zp ds flush ra sp HF).
Local Abbreviation frame_img := (Defl6u_1.frame_img ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_last_flush := (Defl6u_1.DI_st_last_flush ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6u_1.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrap := (Defl6u_1.DI_st_wrap ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6u_1.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation cset_adler_io := Defl6u_1.cset_adler_io.
Local Abbreviation mask_cell := Defl6u_1.mask_cell.
Local Abbreviation dstat_live := Defl6u_1.dstat_live.
Local Abbreviation pro_a := (Defl6u_1.pro_a ROM mem S p zp ds flush ra sp HF).
Local Abbreviation le_bytes4_m1 := Defl6u_1.le_bytes4_m1.
Local Abbreviation x64_blk := (Defl6u_1.x64_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation x38_blk := (Defl6u_1.x38_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation xf0c_blk := (Defl6u_1.xf0c_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reg_in_true_In := Defl6u_1.reg_in_true_In.
Local Abbreviation epi_blk := (Defl6u_1.epi_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Abbreviation prob_pc := Defl6u_2.prob_pc.
Local Abbreviation prob_blk := (Defl6u_2.prob_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation pend0_blk := (Defl6u_2.pend0_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret_blk := (Defl6u_2.fpret_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d42_blk := (Defl6u_2.d42_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d113_blk := (Defl6u_2.d113_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d666_blk := (Defl6u_2.d666_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Abbreviation DI_scratch := (Defl6u_3.DI_scratch ROM mem S p zp ds flush ra sp HF).
Local Abbreviation psm_st := Defl6u_3.psm_st.
Local Abbreviation psm_blk := (Defl6u_3.psm_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation init_blk := (Defl6u_3.init_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hdr2_blk := (Defl6u_3.hdr2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_adl := (Defl6u_3.call_adl ROM mem S p zp ds flush ra sp HF ADLN).
Local Abbreviation hdr_st_eq := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Defl6u_3.hdr_st_eq.
Local Abbreviation adl_blk := (Defl6u_3.adl_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret2_blk := (Defl6u_3.fpret2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation g_blk := (Defl6u_3.g_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via _ _ _ HRG Hfr); reflexivity.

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
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
(*      (             ): E1's symex_cbn_in (SymEx2Tac) word for word except its last step: the recast of Hms to its cbn
   form is done as       's l1_symex_cbn_in does (                  (1);                     BuildTree6u_10), an unchecked
   T2 = T and eq_rect_r, so the elaborator does not compare the two forms; #[local]: this text only *)
#[local] Ltac SymEx2Tac.symex_cbn_in H ::=
  let T := type of H in
  let T1 := eval cbv beta iota delta [sc_denot br_ok flat_ok dj_ok sok_ok r_s r_lo r_hi] in T in
  let T2 := eval cbn [r_s r_lo r_hi e_s e_k e_w e_v
       ed vv vf1 vf2 mkE reg_of_nat F0 F0'
       Nat.ltb Nat.leb Nat.sub nth app
       mem_denot msize_bytes] in T1 in
  let E := fresh "__rcE" in
  let H' := fresh "__rc" in
  assert (E : T2 = T) by exact_no_check (@eq_refl Prop T2);
  assert (H' : T2) by exact (@eq_rect_r Prop T (fun P : Prop => P) H T2 E);
  clear E H; rename H' into H;
  rewrite ?Z.add_0_r in H.
(*      split (             , G02 with       ; statements unchanged): each runw run below is opened by       's L1SymSplitE1
   (l1sx_open, then its cut tactics) and its tagged goals are closed by close1 in goal-range sentences, the last range first:
   symex_auto's branches in their order with a text-local store closer (sx_store_kw), then this text's side_closer
   (side_s: its branches and order unchanged). *)
(* a premise equal to the goal up to syntax only (assumption's conversion checks were the cost on `<=` goals) *)
Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
(* a region's base: its lower bound with numeral offsets stripped (S + 5888 -> S) *)
Local Ltac lo_base lo :=
  lazymatch lo with
  | ?b + ?k => lazymatch isZcst k with true => lo_base b | false => lo end
  | _ => lo
  end.
(* keep_within A: clear every Prop hypothesis that is not a linear relation whose maximal subterms each occur in A, or
   are numerals, or are built by + - * ^ from such *)
Local Ltac kw_z e A :=
  lazymatch A with
  | context [e] => idtac
  | _ => lazymatch e with
         | ?a + ?b => kw_z a A; kw_z b A
         | ?a - ?b => kw_z a A; kw_z b A
         | ?a * ?b => kw_z a A; kw_z b A
         | ?a ^ ?b => kw_z a A; kw_z b A
         | - ?a => kw_z a A
         | _ => lazymatch isZcst e with true => idtac end
         end
  end.
Local Ltac kw_p P A :=
  lazymatch P with
  | ?a /\ ?b => kw_p a A; kw_p b A
  | (?a <= ?b)%Z => kw_z a A; kw_z b A
  | (?a < ?b)%Z => kw_z a A; kw_z b A
  | (?a >= ?b)%Z => kw_z a A; kw_z b A
  | (?a > ?b)%Z => kw_z a A; kw_z b A
  | @eq Z ?a ?b => kw_z a A; kw_z b A
  end.
Local Ltac keep_within A :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac end;
      tryif (kw_p T A) then fail else clear H
  end.
(* symex_store_auto's step (SymEx2Tac) with its writability subgoal in three passes over the candidate region facts W:
   only the stored bytes' range (clear - Hx); then, for a W whose region base occurs in that range, only the facts over
   the range's and the region's atoms (keep_within); then symex_store_auto's own `apply W; lia` *)
Local Ltac sx_store_kw :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx;
    first [ match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; clear - Hx; lia
            end
          | match goal with
            | W : forall y : word, ?lo <= bv_unsigned y < _ -> ?m y <> None |- ?m' x <> None =>
                let b := lo_base lo in let T := type of Hx in
                lazymatch T with context [b] => idtac end;
                apply W; match goal with |- ?G => let A := constr:(T /\ G) in keep_within A end; lia
            end
          | match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia
            end ] ].
(* symex_auto's branches (SymEx2Tac) in their order, the store branch = sx_store_kw *)
Local Ltac auto_f :=
  first [ solve [sassum_ce | lazymatch goal with |- _ = _ => reflexivity end]
        | solve [(lazymatch goal with |- ?G => symex_arith_prop G end); lia]
        | solve [symex_ret_auto]
        | solve [symex_read_auto]
        | solve [sx_store_kw]
        | solve [symex_sok_auto]
        | solve [lia]
        | solve [split; lia] ].
(* this text's side_closer as a solve: closes the goal or fails *)
Local Ltac side_s :=
  solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].
(* one tagged goal (L1SymSplitE1's tags: 0 = scs, 3 = fb, 4 = rg): closed, or close1 fails and `try` leaves it as it was *)
Local Ltac close1 :=
  lazymatch goal with
  | |- l1sx_todo 0%nat ?G => change G; first [ auto_f | side_s ]
  | |- l1sx_todo 3%nat ?G => change G;
      try (intros; symex_cbn; solve [auto | split; auto | lia]);
      first [ auto_f | side_s ]
  | |- l1sx_todo 4%nat ?G => change G;
      try (split; [lia|]); try (split; [lia|]);
      first [ auto_f | side_s ]
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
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
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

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
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6u; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6u; lia)) as H2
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
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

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
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dpu_strm _ _ _ HP) as Pstrm.


(* the stops of this file's runs: W1's joins, the EXTRA_STATE body, the crc32 and flush_pending entries *)
Definition dfCx1 : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrU.f_deflate + 0x65c)); (addr! (AddrU.f_deflate + 0x768)); (addr! (AddrU.f_deflate + 0x864));
       AddrU.f_crc32; AddrU.f_crc32_z; AddrU.f_flush_pending] [].   (* 1.4: the header crc calls crc32_z *)

Local Ltac runw pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCx1 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(*      (             ): runw with symex left open (L1SymSplitE1's l1sx_open), no side_closer step *)
Local Ltac runw_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    l1sx_open s6u_segs dfCx1 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

(* ===== the record's memory (stand-ins for E15 M1's TREP_GZ_HDR) ===== *)

(** the bytes of a string field before its first NUL (DeflateGz.buf_get is 0 past the end, so there always is one) *)
Fixpoint nul_len (l : list Z) : nat :=
  match l with [] => O | b :: l' => if b =? 0 then O else Datatypes.S (nul_len l') end.

(** the extra field: [n] bytes at [E] (NULL when the record has none) *)
Definition gzx_buf (o : option (list Z)) (E n : Z) (m : word -> option byte) : Prop :=
  match o with
  | None => E = 0
  | Some l => 0 < E /\ E + n < 2 ^ 64 /\ cells s6u_segs m E 1 1 n (buf_get l)   (* r2: was <= 2 ^ 63 *)
              /\ (forall i, 0 <= i < n -> 0 <= buf_get l i < 256)
  end.

(** a string field: its bytes up to and with its NUL at [P] (NULL when the record has none) *)
Definition gzx_str (o : option (list Z)) (P : Z) (m : word -> option byte) : Prop :=
  match o with
  | None => P = 0
  | Some l => 0 < P /\ P + Z.of_nat (nul_len l) + 1 < 2 ^ 64   (* r2: was <= 2 ^ 63 *)
              /\ cells s6u_segs m P 1 1 (Z.of_nat (nul_len l) + 1) (buf_get l)
              /\ (forall i, 0 <= i <= Z.of_nat (nul_len l) -> 0 <= buf_get l i < 256)
  end.

(** the gz_header struct at [G] (riscv64 LP64: text 0, time 8, os 20, extra 24, extra_len 32, name 40, comment 56,
    hcrc 68) and the three buffers its pointers [E] / [N] / [C] name *)
Definition gzx_cells (m : word -> option byte) (G E N C : Z) (h : gz_header) : Prop :=
  0 < G /\ G + 80 <= 2 ^ 64 /\ G mod 8 = 0   (* r2: was 2 ^ 63 *)
  /\ cell s6u_segs m G 4 (gzh_text h mod 2 ^ 32) /\ -2 ^ 31 <= gzh_text h < 2 ^ 31
  /\ cell s6u_segs m (G + 8) 8 (gzh_time h) /\ 0 <= gzh_time h < 2 ^ 64
  /\ cell s6u_segs m (G + 20) 4 (gzh_os h mod 2 ^ 32)
  /\ cell s6u_segs m (G + 24) 8 E /\ 0 <= E < 2 ^ 64
  /\ cell s6u_segs m (G + 32) 4 (gzh_extra_len h) /\ 0 <= gzh_extra_len h < 2 ^ 32
  /\ cell s6u_segs m (G + 40) 8 N /\ 0 <= N < 2 ^ 64
  /\ cell s6u_segs m (G + 56) 8 C /\ 0 <= C < 2 ^ 64
  /\ cell s6u_segs m (G + 68) 4 (gzh_hcrc h mod 2 ^ 32) /\ -2 ^ 31 <= gzh_hcrc h < 2 ^ 31
  /\ gzx_buf (gzh_extra h) E (Z.land (gzh_extra_len h) 65535) m
  /\ gzx_str (gzh_name h) N m /\ gzx_str (gzh_comment h) C m.

(** every region deflate may write (DeflKit6u.GDo with the whole output buffer) *)
Definition gzx_regions : franges :=
  [(sp - DEFL_K6u, DEFL_K6u - DEFL_FR6u); (S, ds6_SIZE); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (PB, PBL);
   (strm, zsl_SIZE); (OUTB, OLEN0 + AV0)].

(** r2 (D,                    ): the 8 cells of the struct the walk reads, (offset, width): text, time, os, extra,
    extra_len, name, comment, hcrc *)
Definition gzx_rcells : list (Z * Z) := [(0, 4); (8, 8); (20, 4); (24, 8); (32, 4); (40, 8); (56, 8); (68, 4)].

Definition gzx_apart (G E N C : Z) (h : gz_header) : Prop :=
  (forall o w, In (o, w) gzx_rcells -> disj_franges gzx_regions (G + o) w)   (* r2 (D): was the whole 80 bytes *)
  /\ (E <> 0 -> disj_franges gzx_regions E (Z.land (gzh_extra_len h) 65535))
  /\ (forall l, gzh_name h = Some l -> disj_franges gzx_regions N (Z.of_nat (nul_len l) + 1))
  /\ (forall l, gzh_comment h = Some l -> disj_franges gzx_regions C (Z.of_nat (nul_len l) + 1)).

(** a record cell reads the same in DI's current memory *)
Lemma gzx_cell_m : forall m1 m X a w v,
  DI m1 m X -> disj_franges gzx_regions a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6u_segs m1 a w v -> cell s6u_segs m a w v.
Proof using .
  intros m1 m X a w v HDI Hd Ha Haw Hc.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _ & _) & HC).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & _).
  apply (cell_agree_out s6u_segs _ m1 m a w v HAG); [| exact Ha | exact Haw | exact Hc].
  intros x Hx Hin. apply (Hd x Hx). unfold DeflKit6u.GDo in Hin. unfold gzx_regions. cbn [in_franges] in Hin |- *. lia.
Qed.

(* ===== the model's GZIP_STATE with a record ===== *)

Definition gzx_flags (h : gz_header) : Z :=
  (if negb (gzh_text h =? 0) then 1 else 0) + (if negb (gzh_hcrc h =? 0) then 2 else 0)
  + (match gzh_extra h with Some _ => 4 | None => 0 end) + (match gzh_name h with Some _ => 8 | None => 0 end)
  + (match gzh_comment h with Some _ => 16 | None => 0 end).

(** adler := 0, 31 139 8, the flags, the four time bytes *)
Definition gzx1_st (h : gz_header) (X : deflate_state) : deflate_state :=
  put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte
    (set_strm X (cset_adler (ds_strm X) crc32_init)) 31) 139) 8) (gzx_flags h)) (Z.land (gzh_time h) 255))
    (Z.land (Z.shiftr (gzh_time h) 8) 255)) (Z.land (Z.shiftr (gzh_time h) 16) 255))
    (Z.land (Z.shiftr (gzh_time h) 24) 255).

(** the extra flags, the os, the extra field's length *)
Definition gzx2_st (h : gz_header) (X : deflate_state) : deflate_state :=
  let s := put_byte (put_byte X (Defl6w_4.gz_xfl X)) (Z.land (gzh_os h) 255) in
  match gzh_extra h with
  | Some _ => put_byte (put_byte s (Z.land (gzh_extra_len h) 255)) (Z.land (Z.shiftr (gzh_extra_len h) 8) 255)
  | None => s
  end.

(** the header crc so far, gzindex := 0, status := EXTRA_STATE *)
Definition gzx3_st (h : gz_header) (X : deflate_state) : deflate_state :=
  set_gzindex (set_status (if negb (gzh_hcrc h =? 0) then crc_pending X 0 else X) EXTRA_STATE) 0.

Definition gzx_st (h : gz_header) (X : deflate_state) : deflate_state := gzx3_st h (gzx2_st h (gzx1_st h X)).

Lemma status_gzindex_comm : forall Y v w, set_status (set_gzindex Y w) v = set_gzindex (set_status Y v) w.
Proof using . intros Y v w. destruct Y. reflexivity. Qed.

Lemma gzx_st_eq : forall h X, ds_gzhead X <> 0 -> deflate_gzip_header_g h X = (gzx_st h X, None).
Proof using .
  intros h X Hg. unfold deflate_gzip_header_g. rewrite (proj2 (Z.eqb_neq _ _) Hg). cbv zeta.
  unfold gzx_st, gzx3_st, gzx2_st, gzx1_st, gzx_flags, Defl6w_4.gz_xfl.
  rewrite !DeflateSetters.level_put_byte, !DeflateSetters.strategy_put_byte, DeflateSetters.level_set_strm,
          DeflateSetters.strategy_set_strm, status_gzindex_comm.
  destruct (gzh_extra h); reflexivity.
Qed.

(* ===== the record's cells, apart from deflate's regions ===== *)

Lemma disj_sub : forall F a n b k, disj_franges F a n -> a <= b -> b + k <= a + n -> disj_franges F b k.
Proof using . intros F a n b k H H1 H2 x Hx. apply H. lia. Qed.

(** a range apart from a franges list is apart from its head (a nonempty region) and from its tail *)
Lemma disj_head : forall lo len F a n, disj_franges ((lo, len) :: F) a n -> 0 < n -> 0 < len ->
  a + n <= lo \/ lo + len <= a.
Proof using .
  intros lo len F a n H Hn Hl.
  destruct (Z_le_gt_dec (a + n) lo); [left; lia|]. destruct (Z_le_gt_dec (lo + len) a); [right; lia|].
  exfalso. apply (H (Z.max a lo)); [lia | cbn [in_franges]; left; lia].
Qed.

Lemma disj_tl : forall e F a n, disj_franges (e :: F) a n -> disj_franges F a n.
Proof using . intros [lo len] F a n H x Hx Hin. apply (H x Hx). cbn [in_franges]. right. exact Hin. Qed.

(** the record's range apart from the state, pending_buf and the strm (the regions the header walk stores into) *)
Lemma gzx_apart3 : forall a n, disj_franges gzx_regions a n -> 0 < n -> 0 < PBL ->
  (a + n <= S \/ S + ds6_SIZE <= a) /\ (a + n <= PB \/ PB + PBL <= a) /\ (a + n <= strm \/ strm + zsl_SIZE <= a).
Proof using .
  intros a n H Hn Hp. unfold gzx_regions in H.
  split; [apply (disj_head S ds6_SIZE _ a n (disj_tl _ _ _ _ H) Hn); unfold ds6_SIZE; lia|].
  do 4 apply disj_tl in H.
  split; [apply (disj_head PB PBL _ a n (disj_tl _ _ _ _ H) Hn Hp)|].
  do 2 apply disj_tl in H. apply (disj_head strm zsl_SIZE _ a n H Hn). unfold zsl_SIZE; lia.
Qed.

(** r2 (D): one read cell apart from deflate's regions *)
Lemma gzx_cell_ap : forall G E N C h o w a, gzx_apart G E N C h -> In (o, w) gzx_rcells -> a = G + o ->
  disj_franges gzx_regions a w.
Proof using . intros G E N C h o w a (AG & _) Hin ->. exact (AG o w Hin). Qed.

Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).

(** r2: the whole struct apart gives each read cell apart (for callers that state the 80 bytes) *)
Lemma rcells_of80 : forall F G, disj_franges F G 80 -> forall o w, In (o, w) gzx_rcells -> disj_franges F (G + o) w.
Proof using .
  intros F G H o w Hin. apply (disj_sub F G 80); [exact H | |];
    cbn in Hin; repeat destruct Hin as [Hin|Hin]; try (injection Hin as <- <-; lia); contradiction.
Qed.

Lemma gzx_cell3 : forall G E N C h o w, gzx_apart G E N C h -> In (o, w) gzx_rcells -> 0 < w -> 0 < PBL ->
  (G + o + w <= S \/ S + ds6_SIZE <= G + o) /\ (G + o + w <= PB \/ PB + PBL <= G + o)
  /\ (G + o + w <= strm \/ strm + zsl_SIZE <= G + o).
Proof using .
  intros G E N C h o w GA Hin Hw Hp.
  exact (gzx_apart3 (G + o) w (gzx_cell_ap G E N C h o w (G + o) GA Hin eq_refl) Hw Hp).
Qed.

(** r2 (D): the read cells cover [G, G + 72) but for gaps of at most 8 bytes, so a region of 9 bytes or more apart
    from each of them is apart from all of [G, G + 72). Each step is one small lia: a lia that sees all 8
    disjunctions splits them all *)
Lemma hull8 : forall G R n, 9 <= n ->
  (G + 0 + 4 <= R \/ R + n <= G + 0) -> (G + 8 + 8 <= R \/ R + n <= G + 8) -> (G + 20 + 4 <= R \/ R + n <= G + 20) ->
  (G + 24 + 8 <= R \/ R + n <= G + 24) -> (G + 32 + 4 <= R \/ R + n <= G + 32) ->
  (G + 40 + 8 <= R \/ R + n <= G + 40) -> (G + 56 + 8 <= R \/ R + n <= G + 56) ->
  (G + 68 + 4 <= R \/ R + n <= G + 68) -> G + 72 <= R \/ R + n <= G.
Proof using .
  intros G R n Hn H0 H1 H2 H3 H4 H5 H6 H7.
  destruct (Z_le_gt_dec (R + n) G) as [L|L]; [right; exact L | left].
  assert (K0 : G + 4 <= R) by (destruct H0 as [H|H]; [clear - H; lia | clear - L H; lia]).
  assert (K1 : G + 16 <= R) by (destruct H1 as [H|H]; [clear - H; lia | clear - Hn K0 H; lia]).
  assert (K2 : G + 24 <= R) by (destruct H2 as [H|H]; [clear - H; lia | clear - Hn K1 H; lia]).
  assert (K3 : G + 32 <= R) by (destruct H3 as [H|H]; [clear - H; lia | clear - Hn K2 H; lia]).
  assert (K4 : G + 36 <= R) by (destruct H4 as [H|H]; [clear - H; lia | clear - Hn K3 H; lia]).
  assert (K5 : G + 48 <= R) by (destruct H5 as [H|H]; [clear - H; lia | clear - Hn K4 H; lia]).
  assert (K6 : G + 64 <= R) by (destruct H6 as [H|H]; [clear - H; lia | clear - Hn K5 H; lia]).
  destruct H7 as [H|H]; [clear - H; lia | clear - Hn K6 H; lia].
Qed.

Lemma gzx_apart_hull : forall G E N C h, gzx_apart G E N C h ->
  (G + 72 <= S \/ S + ds6_SIZE <= G) /\ (G + 72 <= strm \/ strm + zsl_SIZE <= G)
  /\ (9 <= PBL -> G + 72 <= PB \/ PB + PBL <= G).
Proof using HWF.
  intros G E N C h GA. pose proof (wf_lbs _ HWF) as Wl. assert (P0L : 0 < PBL) by lia. clear Wl.
  assert (L1 : 9 <= ds6_SIZE) by (unfold ds6_SIZE; lia). assert (L2 : 9 <= zsl_SIZE) by (unfold zsl_SIZE; lia).
  pose proof (gzx_cell3 G E N C h 0 4 GA ltac:(rcin) eq_refl P0L) as (S0 & P0 & Z0).
  pose proof (gzx_cell3 G E N C h 8 8 GA ltac:(rcin) eq_refl P0L) as (S1 & P1 & Z1).
  pose proof (gzx_cell3 G E N C h 20 4 GA ltac:(rcin) eq_refl P0L) as (S2 & P2 & Z2).
  pose proof (gzx_cell3 G E N C h 24 8 GA ltac:(rcin) eq_refl P0L) as (S3 & P3 & Z3).
  pose proof (gzx_cell3 G E N C h 32 4 GA ltac:(rcin) eq_refl P0L) as (S4 & P4 & Z4).
  pose proof (gzx_cell3 G E N C h 40 8 GA ltac:(rcin) eq_refl P0L) as (S5 & P5 & Z5).
  pose proof (gzx_cell3 G E N C h 56 8 GA ltac:(rcin) eq_refl P0L) as (S6 & P6 & Z6).
  pose proof (gzx_cell3 G E N C h 68 4 GA ltac:(rcin) eq_refl P0L) as (S7 & P7 & Z7).
  split; [apply (hull8 G S ds6_SIZE); assumption|]. split; [apply (hull8 G strm zsl_SIZE); assumption|].
  intros H9. apply (hull8 G PB PBL); assumption.
Qed.

(* ===== +0x280 -> +0x668: adler := 0, 31 139 8, the flags, the time, the extra-flags value ===== *)

Local Abbreviation DI_put_byte := (Defl6w_4.DI_put_byte ROM mem S p zp ds flush ra sp HF).

Lemma land255_mod : forall x, Z.land x 255 mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

(** snez of a loaded int (lw sign-extends) *)
Lemma snez32 : forall v x, x = v mod 2 ^ 32 -> -2 ^ 31 <= v < 2 ^ 31 -> (0 <? szwrap 32 x mod 2 ^ 64) = negb (v =? 0).
Proof using .
  intros v x -> Hv. unfold szwrap. change (32 - 1) with 31.
  destruct (Z.ltb_spec 0 (((v mod 2 ^ 32 + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) mod 2 ^ 64)) as [H|H];
    destruct (Z.eqb_spec v 0) as [E|E]; cbn [negb]; try reflexivity; exfalso;
    revert H; Z.div_mod_to_equations; lia.
Qed.

(** the extra-flags value the walk leaves in a0 below level 9: ((level < 2) | ((strategy < 2) ^ 1)) << 2 *)
Lemma xfl_val : forall X, ds_level X <> 9 ->
  Defl6w_4.gz_xfl X = Z.lor (if ds_level X <? 2 then 1 else 0) (Z.lxor (if ds_strategy X <? 2 then 1 else 0) 1) * 2 ^ 2.
Proof using .
  intros X H9. unfold Defl6w_4.gz_xfl, Z_HUFFMAN_ONLY. rewrite (proj2 (Z.eqb_neq _ _) H9).
  destruct (Z.ltb_spec (ds_level X) 2), (Z.leb_spec 2 (ds_strategy X)), (Z.ltb_spec (ds_strategy X) 2);
    cbn [orb]; first [lia | reflexivity].
Qed.

(** a pointer field is nonzero exactly when the record has the buffer *)
Lemma gzx_buf_nz : forall o E n m, gzx_buf o E n m -> 0 <= E ->
  (0 <? E) = match o with Some _ => true | None => false end.
Proof using . intros [l|] E n m H HE; cbn in H; [destruct H as (H & _); apply Z.ltb_lt; lia | subst E; reflexivity]. Qed.

Lemma gzx_str_nz : forall o P m, gzx_str o P m -> 0 <= P ->
  (0 <? P) = match o with Some _ => true | None => false end.
Proof using . intros [l|] P m H HP0; cbn in H; [destruct H as (H & _); apply Z.ltb_lt; lia | subst P; reflexivity]. Qed.

(** the flags byte as the walk computes it *)
Lemma gzx_flags_mach : forall h E N C hc32 tx32,
  hc32 = gzh_hcrc h mod 2 ^ 32 -> -2 ^ 31 <= gzh_hcrc h < 2 ^ 31 ->
  tx32 = gzh_text h mod 2 ^ 32 -> -2 ^ 31 <= gzh_text h < 2 ^ 31 ->
  (0 <? E) = match gzh_extra h with Some _ => true | None => false end ->
  (0 <? N) = match gzh_name h with Some _ => true | None => false end ->
  (0 <? C) = match gzh_comment h with Some _ => true | None => false end ->
  gzx_flags h mod 2 ^ 8 =
  Z.lor (Z.lor (Z.lor ((if 0 <? szwrap 32 hc32 mod 2 ^ 64 then 1 else 0) * 2 ^ 1)
                      (if 0 <? szwrap 32 tx32 mod 2 ^ 64 then 1 else 0))
               (Z.lor ((if 0 <? E then 1 else 0) * 2 ^ 2) ((if 0 <? N then 1 else 0) * 2 ^ 3)))
        ((if 0 <? C then 1 else 0) * 2 ^ 4) mod 2 ^ 8.
Proof using .
  intros h E N C hc32 tx32 H1 R1 H2 R2 HE HN HC.
  rewrite (snez32 _ _ H1 R1), (snez32 _ _ H2 R2), HE, HN, HC. unfold gzx_flags.
  destruct (gzh_text h =? 0), (gzh_hcrc h =? 0), (gzh_extra h), (gzh_name h), (gzh_comment h); reflexivity.
Qed.

(** the low byte of a sign-extended int (lw then sb) *)
Lemma szwrap_low8 : forall x, szwrap 32 x mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. unfold szwrap. change (32 - 1) with 31. Z.div_mod_to_equations. lia. Qed.

Lemma low8_of32 : forall v, (v mod 2 ^ 32) mod 2 ^ 8 = v mod 2 ^ 8.
Proof using . intros v. Z.div_mod_to_equations. lia. Qed.

Local Ltac gx1sc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite land255_mod; reflexivity
        | solve [eapply gzx_flags_mach; eassumption]
        | solve [ rewrite land255_mod, szwrap_low8;
                  first [ reflexivity
                        | match goal with Ex : ?x = ?v mod 2 ^ 32 |- context [?x mod 2 ^ 8] =>
                            rewrite Ex; symmetry; apply low8_of32 end ] ]
        | match goal with |- ?g => fail 100 "SIDE" g end ].

Local Ltac gx1_di HDI :=
  unfold gzx1_st;
  do 8 (eapply DI_put_byte; [| gx1sc | gx1sc | gx1sc | gx1sc | gx1sc]);
  eapply DI_st_adler; [exact HDI | lia | unfold crc32_init; lia].

Lemma gzx1_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw 0 -> getr regs 19 = zw strm ->
  ds_gzhead X = G -> gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_pending X -> ds_pending X + 8 <= PBL -> 9 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x27c)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrU.f_deflate + 0x65c)) : word) M s6u_rom)
    /\ DI m1 M (gzx1_st h X)
    /\ HREGS R /\ getr R 10 = zw (Defl6w_4.gz_xfl X) /\ getr R 19 = zw strm
    /\ (forall r : reg, reg_in r [5; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HP HWF.
  ltac2:(KReplay.run1z (kr_t_Defl6x_1 ()) [] "#HtQp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1CQ!s%'g005lg007DS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg008MS1Eg009\S1Ff7f6f5O<g00:lS1G!s],5flush!s[$f9O5g00<7S1H!u%%<QS1If:g00=RS1JQ!v3$>5S1K!uy$!vF$LO1S1Mg00>SS1Ng00>oS1OQ15Q1MO2dO3S1PO2g00?RS1Qg00@VS1RO1O3Q!t5$Q1If;Q!t'$Q1KQ11!s%$!vu$SO1S1TO1S1UQ1NQ!s|&U!s|$O2Q!st$A4S1Vp,1p!vo%W!s}&Cg00B:S1Xf9O1f8O3g00CTS1Yf<f9f8!v-&6g00DlS1Zf:!s<'!uy$FDS1[g00F_S1\Q1Rg00G;S1]f<O1O2Q1\Q!s2%!u#$!tt$^O2O2Q1[Q!sV'HTS1_f=!sV+!s2$!sV$!uQ$`!sV%!sS&J0S1af>!sS&g00KKS1bQ1af?!s[&!yx$c!vf$KhS1dg00LES1e!xa$O1Q1`O2S1f!sz&^Q1fO2S1gf6Q1YfCf@f?f>f=f<O6Q!uP$MdS1hQ1RfA!u,,bfAQ!xH&!s%%!xI$iO1S1j!v|%k!tO$N@S1l!sP'!{m&m!s6$!{_$nO2S1o!s}&!wQ&N]S1pfAQ1cO2Q1RO3!tT%O=S1qg00P?S1rfDfAg00QKS1sQ!s%'g00QjS1t!t4%uO1S1vO1S1wQ1pg00RIS1x!vx%lQ!tS&!}9$yO2S1zO2O5!tU$[!vu%S^!sN-1!s%-!u<&{O1S1|O1S1}O1S1~O2S20O1S21Q!t5%O2Q1h!s2&Q20!xc+qQ1rfD!va&!uZ$!u9,Q1wO1S22O1S23O1S24O1S25g00T;S26!s}$!tt,Q1RQ!s;&!t:$!s2%Q1o!t:9KQ!wg$27O2Q!v3'UPS28!s\%!ux,!s\3!xS+!ut+29O1S2:O1S2;O1S2<O2Q25f@!tk1f@!tf$f@!ta&S2=!t-5y!t\$g00VcS2>!uX7>!uX->!tz,!uX9jO1S2?!t]%?!t]2?O2S2@Q1hf?!vC?!ue+{O1S2A!ug%BO1S2C!s~%>!s~2>O2S2DQ1hf>!u`+E!t%>1!}Z%2FO1S2G!t-%H!w[-X=S2I!w[3!t;$21Q!s@%!v,&I!ys1g00YRS2Jg00ZhS2Kf=O1f@g00\>S2L!v\+!{72!s%8}O1S2M!tj%NO1!s$1S2OO1S2PO2fDO4!tG%\\S2Qg00^2S2R!tG$?fDO3Q!s;$_GS2S!s;$>fDO3O2!s$Gg00`_S2TQ1>Q1>Q2TQ1B!s%$[g00a9S2UQ1rg00b<S2Vp,2fxfHQ1JQ1<!x512!uM-2!s+'!s%+|!uG%W!uZ3!ub,XQ1NO3S2YfFg00c=S2ZO5Q!tA'1!tA=!s+4!t4?[!t4&\f0Q2ZO5S2]O3!xe$!#=[FQ1EQ1FfGf0g00dHS2^f@fEO2O<!si$!#=[91O5S2_!sH$!#<M&1!#<M&M!t^&`O2S2a!#</$e^S2bfE!u%$3!s]9U!s]&cO2Q1WO3S2dQ16Q15O1S2eQ1Hg00fjS2fg00gJS2g!u$$hQS2hQ2e!#=r,4O1S2i!st$Q!sB%2`Q!sK31!sN&jO1!sP/!sG+2:!s?:11Q!#4r$k!s`;A!s`;|!s?;!sv$l!st9F!s[&g00i1S2mQ2eO1O3!s$3S2n!{^$iQS2oO3S2p!w%,3f1O2S2qQ1IfJf1O2O3!#D;$i201rpB11!~f%!s$%i211MpB0121O2i221R!s3$2O2f0Q!#=e$CO!#=e,DQ1kO2Q!#<{/Q1pfD!#<v/!#5$%GfD!#4[$Q1xf@!#4V8!s@%O!#;K&@!#;K5G!tG&cO2Q25Q26!sX$!#:~3@!#:~,@!#:~5!sm&!#:v+Q28!td3!sO0!#:L%C!#7m1!v-$hfC!#7j'r!ty5!#:L$Q2>!ty7>!ty->!tP,!ty6!#:?%B!tP2B!tP%B!tP+s!sa5!#9z%A!sa2A!sa%A!v<<!#9W'Q2I!wz;!s@%!u8&I!wz22JQ2Kf@O1fCQ!#9C$!sF$PO2fGO4!sH$QQ2R!sH$BfGO3!s6$S!s6$AfG!#8DJ!uI'bfE!zQ:E!zQ7HfE!zQ,A!zQ<A!zQ-A!zQ6H!tG&!zQ,A!zQ7A!zQ-A!zQ6!sm&!zQ1A!zQ6!sO'!zQ&D!xD2D!xD%D!t/;!zN-!tv6>!tv->!tM,!tv6?!{x0!{_/!sH'C!zp0!zW/!sH'!yw0A!yw<!ta,I!wH2!yw%AO1fD!yw&A!yw'H!yw/AO1fCfH!yw+A!z/$H!ywIQ!#?66Q2UQ1r!#=i'LQ2YfJQ!#=}$!#<tUKf0Q2^fDfI!#<o&!#<S-2aQ1QQ2bfI!#<6+2dQ2eQ!#8<'!#83$N!#83-!#8-2!#8%&!#7|-!|D$G!|D:H!|D7KfH!|D,D!|D<D!|D-D!|D6KQ1b!t/'!|D%D!|D7D!|D-D!|D6!sm&!|D1D!|D6!sO'!|D&G!|D2G!|D%G!#6E't!ty5!|G,!ty6>!ty->!tP,!ty6!|G&F!tP2F!tP%F!tP+u!sa5!|`&E!sa2E!sa%E!v<<!|v0D!|v<!u8,I!wz2!|v%DO1fG!|v&D!|v'K!|v/DO1fFfK!|v+DO1fEfK!|vJ1!z:-I!z:7LfI!z:,E!z:<E!z:-E!z:6LQ1b!t/'!z:%E!z:7E!z:-E!z:6!sm&!z:1E!z:6!sO'!z:&H!x,2!wd$hfH!t/;!z7-!tv6>!tv->!tM,!tv6?!{a0!{H/!sH'C!zY0!z@/!sH'!y`0E!y`<!ta,I!wH2!y`%EO1fH!y`&E!y`'L!y`/EO1fGfL!y`+E!yp$L!y`G!#7VFPQ2YfN!#7V\O!#7V$HfM!#7V?M!#7VAR!#7VR!|,'K!|,7OfL!|,,H!|,<H!|,-H!|,6OQ1bfL!|,/H!|,7H!|,-H!|,6!sm&!|,1H!|,6!sO'!|,&K!|,2K!|,%K!#5o'v!ty5!|0,!ty6>!ty->!tP,!ty6!|0&J!tP2J!tP%J!tP+w!sa5!|I&I!sa2I!sa%I!v<<!|_0H!|_<!u8,I!wz2!|_%HO1fK!|_&H!|_'O!|_/HO1fJfO!|_+HO1fIfO!|_H!u++PfM!yx,I!yx<I!yx-I!yx6PQ1bfM!yx/I!yx7I!yx-I!yx6!sm&!yx1I!yx6!sO'!yx&L!wk2L!wk%L!t/;!yu-!tv6>!tv->!tM,!tv6?!{G0!{-/!sH'C!z?0!y~/!sH'!yF0I!yF<!ta,I!wH2!yF%IO1fL!yF&I!yF'P!yF/IO1fKfP!yF+I!yV$P!yFE!#6}FTQ2YfR!#6}\S!#6}$LfQ!#6}?Q!#6}AV!#6}R!wQ$RfO!{k,K!{k<L!{k-L!{k6SQ1bfP!{k/L!{k7L!{k-L!{k6!sm&!{k1L!{k6!sO'!{k&O!{k2O!{k%O!#5;'x!ty5!{n,!ty6>!ty->!tP,!ty6!{n&N!tP2N!tP%N!tP+y!sa5!|/&M!sa2M!sa%M!v<<!|E0L!|E<!u8,I!wz2!|E%LO1fO!|E&L!|E'S!|E/LO1fNfS!|E+LO1fMfS!|EF1!yU1M!yU-M!yU6TQ1bfQ!yU/M!yU7M!yU-M!yU6!sm&!yU1M!yU6!sO'!yU&P!wH2P!wH%P!t/;!yR-!tv6>!tv->!tM,!tv6?!z|0!zc/!sH'C!yt0!y[/!sH'!x{0M!x{<!ta,I!wH2!x{%MO1fP!x{&M!x{'T!x{/MO1fOfT!x{+M!y3$T!x{C!#6@FXQ2YfV!#6@\W!#6@$PfU!#6@?U!#6@AZ!#6@R!{H-O!{H-O!{H6WQ1bfT!{H/P!{H7P!{H-P!{H6!sm&!{H1P!{H6!sO'!{H&S!{H2S!{H%S!#4M'z!ty5!{K,!ty6>!ty->!tP,!ty6!{K&R!tP2R!tP%R!tP+{!sa5!{d&Q!sa2Q!sa%Q!v<<!{z0P!{z<!u8,!sL%!{z3PO1fS!{z&P!{z'W!{z/PO1fRfW!{z+PO1fQfW!{zD!u$+XQ1bfU!y,/Q!y,7Q!y,-Q!y,6!sm&!y,1Q!y,6!sO'!y,&T!vx2T!vx%T!t/;!y&-!tv6>!tv->!tM,!tv6?!zT0!z;/!sH'C!yL0!y3/!sH'!xS0Q!xS<!ta,!sL%!xS3QO1fT!xS&Q!xS'X!xS/QO1fSfX!xS+Q!xc$X!xSA!#5MF\Q2YfZ!#5M\[!#5M$TfY!#5M?Y!#5MA^!#DgWZQ1bfW!zx/S!zx7T!zx-T!zx6[Q1bfX!zx2T!zx6!sO'!zx&W!zx2W!zx%W!#3U'|!sa4!z{-T!z{7!ty,>!tP,!ty6!z{&V!tP2V!tP%V!tP+}!sa5!{<&U!sa2U!sa%U!v<<!{R0T!{R<!u8,!sL%!{R3TO1fW!{R&T!{R'[!{R/TO1fVf[!{R+TO1fUf[!{RB!vg06fU!xb-U!xb6\Q1bfY!xb2U!xb6!sO'!xb&X!vU2X!vU%X!t/;!x_-U!x_7!tv,>!tM,!tv6?!z10!yp/!sH'C!y%0!xh/!sH'!x00U!x0<!ta,!sL%!x03UO1fX!x0&U!x0'\!x0/UO1fWf\!x0+U!x@$\!x0?!#4ZF`Q2Yf^!#4Z\_!#4Z$Xf]!#4Z?]!#4ZAb!#C%W!zU%W!zU-W!zU6_Q1bf\!zU2X!zU6!sO'!zU&[!zU2[!zU%[!~g+~!sa4!zX-X!zX7X!zX-X!zX6!tP'!zX&Z!tP2Z!tP%Z!tP'30!sa5!zq&Y!sa2Y!sa%Y!v<<!{/0X!{/<!u8,!sL%!{/3XO1f[!{/&X!{/'_!{//XO1fZf_!{/+XO1fYf_!{/@!t|+`Q1bf]!x:2Y!x:6!sO'!x:&\!v,2\!v,%\!v,4!s^&!x7-Y!x77Y!x7-Y!x76!tM'?!ya0!yH/!sH'C!xY0!x@/!sH'!w`0Y!w`<!ta,!sL%!w`3YO1f\!w`&Y!w`'`!w`/YO1f[f`!w`+Y!wp$`!w`=!#3gFdQ2Yfb!#3g\c!#3g$\fa!#3g?a!#3gAf!#ACWbQ1bf_!z,2[!z,6cQ1bf`!z,+_!z,2_!z,%_!}o+1!sa4!z0-\!z07\!z0-\!z06!tP'!z0&^!tP2^!tP%^!tP+!sa6!zI&]!sa2]!sa%]!|:4!s^'!z_0\!z_<!u8,!sL%!z_3\O1f_!z_&\!z_'c!z_/\O1f^fc!z_+\O1f]fc!z_>!tz+dQ1bfa!wg+`!uZ2`!uZ%`!uZ4!s^&!wd-]!wd7]!wd-]!wd6!tM'?!y60!xu/!sH'C!x-03!sj6!w50]!w5<!ta,!sL%!w53]O1f`!w5&]!w5'd!w5/]O1f_fd!w5+]!wE$d!w5;!~lGhQ2Yff!~l]g!~l%`fe!~l@e!~lBj!~lXfQ1bfc!yZ+b!yZ2c!yZ%c!|q+!#{<,gQ1bfd!y]/`!y]7`!y]-`!y]6!sm&!y]'!tP3b!tP%b!tP+4!sa5!yv&a!sa2a!sa%a!{g4!s^'!z40`!z4<!u8,!sL%!z43`O1fc!z4&`!z4'g!z4/`O1fbfg!z4+`O1fafg!z4<!u</d!u<%d!u<4hQ1bfe!wF/a!wF7a!wF-a!wF6!sm&!wF'c!}[&3!sH5C!wh0!wO/!sH'!vo0a!vo<!ta,!sL%!vo3aO1fd!vo&a!vo'h!vo/aO1fcfh!vo+a!w#$h!vo9!}{GlQ2Yfj!}{]k!}{%dfi!}{@i!}{Bn!#JRYff!y<%f!|5+5!wd,kQ1bfh!y?/d!y?7d!y?-d!y?6!sm&!y?'f!xu&!t75!y?'e!}F2e!tr%e!{04!s^'!yU0d!yU<!tw,!sL%!yU3dO1fg!yU&d!yU'k!yU/dO1fffk!yU+dO1fefk!yU:!tv+lQ1bfi!vg/e!vg7e!vg-e!vg6!sm&!vg'g!vE2g!vE%g!vE4!s^'C!wG<!sH'!vg0e!vg<!tw,!sL%!vg3eO1fh!vg&e!vg'l!vg/eO1fgfl!vg+e!vw$l!vg7!}<GpQ2Yfn!}<]o!}<%hfm!}<@m!}<Br!#<9WnQ1bfk!y4/g!y47h!y4-h!y46oQ1bfl!y4+j!y42j!y4%j!~G+6!sa5!y7&i!sa2i!sa%i!yo4!s^'!yM0h!yM<!u8,!sL%!yM3hO1fk!yM&h!yM'o!yM/hO1fjfo!yM+hO1fifo!yM8!v]2i!v]-i!v]6pQ1bfm!v]+k!uz2k!uz%k!uz4!s^'C!w=0!v|/!sH'!vD0i!vD<!tw,!sL%!vD3iO1fl!vD&i!vD'p!vD/iO1fkfp!vD+i!vT$p!vD5!|iGtQ2Yfr!|i]s!|i%lfq!|i@q!|iBv!#^S[>fk!xi-k!xi6sQ1bfp!xi+n!xi2n!xi%n!|H+7!sa5!xl&m!sa2m!sa%m!yL4!s^'!y&0l!y&<l!y&-l!y&6lO1fo!y&&l!y&'s!y&/lO1fnfs!y&+lO1fmfs!y&6!tr+tQ1bfq!v5+o!uR2o!uR%o!uR4!s^'C!vm0!vT/!sH'!ut0m!ut<m!ut-m!ut6mO1fp!ut&m!ut't!ut/mO1foft!ut+m!v+$t!ut3!{vGxQ2Yfv!{v]w!{v%pfu!{v@u!{vBz!#9aWvQ1bfs!xA+q!xA2r!xA%r!{P+8!wz,wQ1bft!xD+!sa3q!sa%q!x|4!s^'!xZ0p!xZ<p!xZ-p!xZ6pO1fs!xZ&p!xZ'w!xZ/pO1frfw!xZ+pO1fqfw!xZ4!u4/s!u4%s!u44xQ1bfu!ul+r!{2&8!sH5!uV0q!uV<q!uV-q!uV6qO1ft!uV&q!uV'x!uV/qO1fsfx!uV+q!uf$x!uV1!{0G|Q2Yfz!{0]{!{0%tfy!{0@y!{0B~!#L%Zu!w{%u!zl+9!w\,{Q1bfx!w~+u!w~&!sH6!w~0t!w~<t!w~-t!w~6tO1fw!w~&t!w~'{!w~/tO1fvf{!w~+tO1fuf{!w~2!tn+|Q1bfy!u8+v!|~2v!us%v!zp4!s^'!uN0u!uN<u!uN-u!uN6uO1fx!uN&u!uN'|!uN/uO1fwf|!uN+u!u^$|!uN/!zLFp+01AQ2Yf~!zO\p+01@!zR%xf}!zR@}!zRAp+01C!#6_W~Q1bf{!w|+x!w|2y!w|%y!w|3!u1$Q1bf|!x#2x!x#<x!x#-x!x#6xO1f{!x#&x!x#&!t5$!x&/xO1fz!s<%!x,'xO1fy!s9&!zV2!u<'z!u<%z!u<7AQ1bf}!u<2y!u<<y!u<-y!u<6yO1f|!u<&y!u<-A!u</yO1f{!s<%!u<'y!uO'A!u<,!zDJEQ2Y!xo$!zG`D!zG%|p+01B!zJ?!sG%!zMDG!#5|Z|!ws%|!ws7DQ1!tN$A!wv2|!wv<|!wv-|!wv6|O1!{2%!wy%|!wy-D!wy/|O1f~!s<%!wy'|O1f}!s9&O!#5e2!w_%!t|%B!t|2}!t|<}!t|-}!t|6}!t|%A!t|&}!t|-E!t|/!sN&@!s?%!u#'}!u:'E!u#'!yxJI!yx&G!yx`H!yx$!u6$p+01F!y{CF!y{EK!#5JV!u@%!wa%!%+r1!vS$!wd;!u0$!wg,!s5&!wj3!s=&!t'&LQ2>!sO+!wp&!$~6-!sT-C!sB%!ws&!s?-B!s?&O!#5/1!tc+B!tc1B!tc9B!st%E!tc,B!tc-I!tc2!sT&D!sB%!tc-B!t|-I!tc%!y\JM!y\&K!y\`L!y\+Ep+01J!y\CJ!y\EO!$P1Z!w6%D!wE1D!wE9E!vV%H!wE,E!wE-L!wE2!sT&G!sB%!wE-!s?&!v%%!wE&!t5/F!sF%I!t5,F!t5-M!t52!sT&H!sB%!t5-F!tN-MO3!xRLQ!xR&O!xR`P!xR+!vp$N!xRCN!xRES!xRR!vo+H!v$%K!vo,H!vo-O!vo2I!sT&!u<$!vo/!s?&J!s?&!w|&!s]'J!sD%Lp+01Q!s]/J!sv-!s?$!wLHU!wL&S!wL`T!wL+Mp+01R!wLCR!wLEW!wLS!v?'L!u~%N!uL$!v?/M!s?-TO3g00j1!x$&N!sA%Q!x$,N!x$-Uf5Q1Ng00kJS3:p-0Q1CQ2mg00kfS3;O1g00lRS3<Q!s3&m2S3=Q!#H5$S3>g00mPS3?Q1C!sE%nS3@g00nRS3A!s;'o=S3Bg00o\S3CQ3Cg010<S3Dg010\S3EQ!sQ&Q3BQ!sG$Q!sB$1@S3F!sB;dS3GQ1Cg012OS3!$|]$RO2S3Ig0132S3Jg013YS3K!sA$3O2S3LO4g014<S3MO7S3Ng014\S3O!t27f3O6S3PO7S3Qg015@S3RQ3!sK$NO8g015b!s],DO2S3Sg016Df0f2g0176S3TQ2fg017PS3UO2S3VQ1H!s9%80f0f2O2Q3UO3dg018\!u7%f1O3O4S3Wi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yK$6i274__p!s4%7S3X!xF&1!#E3&0O2S3Y!x1%Z!s:&!s3$[!zR-6!s+$7S3\f0Q1h!|X%1oO2S3]!s3$f[O3i287__arith!tX$8i29;liafast_de!t|%9O6!uq+9;S3^Q1!{5$QO2S3_Q1?Q3<!vh%2f!zt,Q3UQ2oi2:1oi2;1ln10112:00021012;00O3g019XS3`!|-&O!{R&p+01Vf2Q1NQ3:Q3XQ!u:$!u,'LO3!tz%!tk&5!tk%Q!tY5!s{'!tY%!tO7Q3`!}9&P!tJ-W!tJ<E!tJL!s{'!tJ=p+01JQ1Z!}~$p+01T!t2$p+0!v}'!#CB$!%lh$1;1S3ag01;HS3b!s<%O2S3cg01;hS3d!s9%f1f0!|5$<HS3eO3S3fg01=aS3gg01>kS3h!#Dc%Yf2O2f1!#4v&i2<1w!yI$<!s+$:Q1[g01@ES3iQ1HQ!#Ab$UQ1RO3O1Q3gQ3!yj$V!#4G+S!#4G%!sy'Q1[!v1+1H!v?-O1S3j!we&SO1g01@^S3k!sE'!{F%lO3!t4/1bg01A@S3mg01A`f1O1O!%^/$3O!{b$n!#78/;!tH/3j!wV&SO1Q!t#1UQ!s_3!#D:M]!#:@%[!#:@_\!#:@'!xt$Z!#:@BZ!#:@D_!#D:RCQ1CQ3f!v6%!y7&[!y71!y22Q!y,/X!y,4Y!y,,V!y,A!xx+V!wc4YQ!xDH!s_5X!xD8g01C6!wH&3HWFO2S3o!#6T&!y_%Q!%pZ'O2S3pQ1h!s8,!%mK%2lO2S3qO2O2S3rg01DE!vL$!wa$!u+$!tP$p+01Wp!~b$!%p{$1EbS3s!t:$!v}%!%b60SO1S3t!xI$1S3uO2S3vp,1SO!%r&$bp,1Sg01F<O2S3w!sg$!#G]&!s|%3vQ!%uY'!sZ&!s7+g01G@O2S3x!s_-gQ!t]/\Q!tC%yg01HHS3z!sq2!s7'!%sZ$3{!sZ$!ye%1000!tZ2y!u1,!t{%\!sG3!t{2!th%\!th7]!th$Q!t`1!tO%]!tO/!}kJc!}k&a!}k`b!}k+!xg$`!}kC`!}kEe!}kR!vB/^!vB$!w;3^!w;1!sQ%_!vm%!wE7_!wE7`!y/&|!wH8`!wH0!xN,|!t/8`!t/7a!xN=a!t+,!xLJg!xL&e!xL`f!xL+_p+01d!xLCd!xLEi!xL^b!wy=b!vp7d!vp=dO2O2S3}!tV%f0!#@v%1CQ2mQ3;O1Q!#JJ%Q3>Q!#J6%Q3@!#H16Q!#IT8Q3GQ1CQ!#IJ%^O2S3~Q3Jg01IUS40!sB$L!sE'`O2S41O3O4Q3MO7S42Q!#Hv&42O8Q3SQ3W!#Gk$!#G_$!#GV$!#GN$!sh$!&$v$df0Q!&&+,!s8$!&%E%43!yY'!#G=$f0!#7y+p+01VO2!#CY/1Q3}g01J8S44p+0!#G`$g!y+$!yo%!#_M$1!wE$!$Fs&S45p+01`g01KQS46!sP$!w6$p+01c!wp$!sV$Q1RQ1`!sE+Zg01LkS47Q1HQ3cQ!#CM&!sM%O4S48Q48O3!xM$!sH2cQ1cO4S49!sH;27!sj&:!sH<<!sj&;!t4<y!sj&<!sj<?!sj&=!sH<C!sH&>!sH<H!t4&?!sH$g01MES4@!|/,!xH$3TQ3cQ48O2O3Q3a!s3%Q3eO3e!{,I!zn@Lg01MbS4Ag01NIS4B!s<%Q3I!z]+!zMFHQ1Cf0Q1bf0Q1R!~P&!z4$!y]$O1!z&0;!}5}Ig01NlS4CQ3L!|l+DQ!#Rd-!uEAS4E!uH$h!#Q$&4FQ!#Po0S4G!uM&p+01S!|V1!uP|!w_,!#3I$k!x}%Jg01OSS4!s;$!sA&mO2S4IQ1<O3S4J!u|+K!u|,!t7H41O3S4LQ3JQ!sl+!#4JJ!xv$!%f4&S4M!s;&!#4J$!s;$!#4J0!vm+O!vm3!#8'&eQ3m!&2k$4N!si&ep+01EO;!#m0+!si$eQ1wQ45O5Q!#4x$ip!#4}'!sr&fQ1cO2S4O!%%^$p+01b!#5l$aQ!#4s$!#5J$p!#4x0!#4&$Q4Op+01[g01P6S4P!~3&48Q49!~D/49!s7$S4Q!s:-:!sK3;!s73<!s73=!s73>!s73?!s7%!#3?0S4RO2Q47Q4QQ4R!#3K&9O2O3!#3M+9!#3Mj!z\3!v}$SO3S4TQ4AQ4T!#3QP!yW&!sl$UQ4U!#3U0h!#3Un!~{/!#3`@!{o$T!{oN4F!z}$R!{`&!uD$V!{`7!z[$T!#3Ol!~IQ4TQ4SO3!~FT!~4'Q4V!%`}%o!uS<P!~57Q4OQ3mQ25O1S4W!~3'f}!~0/hQ!}\2!~5+jp!~:+!~5&gQ2<O2S4XQ25p!}{'b!~0&!#@Y,p!~5+!#>H$Q4Xp+01\Q!~'0;!~'3;O3S4Y!~'1!s:$Z!~-1!s:$[!~11;!~13;!~13;!~13;!~10S4\O2S4]O2S4^O2Q4PQ4YQ4^!s/$ZQ4]!~I$[Q4\!~I';!~I%!~M/;!~Mz!w=%_O3S4`!~M$`!~MW!sl%aQ4a!~M1i!~M~!~MC`!~M\!uD%b!{x7!zs$U!~M~!~MA`!~Mcb!~M?!uS$Q!~M9XQ!~E-r!~E/iQ!}l,!~@+kp!~E+!~@&!$en$S4c!~@/c!~@&!#Kx2p+01d!#Hv$Q4cp+01]!~@1=!~@3=O3S4d!~@1!s:$e!~@1!s:$f!~@1!s:$g!~C1!s:$h!~F1=!~F3=!~F+S4iO2S4jO2S4kO2S4lO2S4m!~L&dQ4m!s/$eQ4l!s/$fQ4k!s/$gQ4j!~^$hQ4i!~^'=!~^,!~b/=!~b{!w_$nO3S4o!~b$o!~bX!sl$pQ4p!~b1j!~b~!~bC!u?'S4q!~eV!uG$rO2S4s!|;5!{C$V!~h~!~hAo!~h$S4t!~k0S4u!~nQr!~n,S4v!u\:R!~q9c!~q/c!~q/jQ!~E,!~q+lp!~v+!~q&!$m@$S4w!~q/d!~q&!#Iq,!sB+e!#TG$Q4!#ab$!~q1>!~q3>O3S4x!~q1!s:$y!~q1!s:$z!~q1!s:${!~q1!s:$|!~q1!s:$}!~t1>!~t&S4~O2S50O2S51O2S52O2S53O2S54!~w&xQ54!s/$yQ53!s/$zQ5!sA%{Q51!s/$|Q50Q47Q4}Q4~!#3$&>!#3$0!#3&+>!#3&zCO2O3S55Q4AQ55!#3#WCO2S56Q56!#3#0k!#3#~!#3#@!u?+!~|V!uD$7!#<66!{K$W!~y~!~y@55!#>ca57!#>c>!uS$S!~p9w!~p/\!~p/kQ!~D,!~p+mp!~u+!~p&jQ2HO2S58!$C`/f!#c9&59!~d%!#3$$!#Jd,p!#3,'!#`#$Q58p+01_!#3$0?!#3$2?O3S5:!#3$0!s:$;!#3$0!s:$<!#3$0!s:$=!#3$0!s:$>!#3$0!s:$?!#3$0!s:$@!#3'$5AO2S5BO2S5!yh$DO2S5EO2S5F!#3'$5:Q5F!s/$;Q5E!s/$<Q5D!s/$=Q5C!s/$>Q5B!s/$?Q5AQ47Q!t,$!#34&?!#342!#36+?!#36zH!#36$GQ4AQ5G!#36W!xy$HQ5H!#360l!#36~!#36AG!#36\!uD$I!|a7!{i$X!#36~!#36?GQ41!#36_I!#aQ>!uS$T!#36758Q!#aG+fU!#36-lQ!~b%59O5g01PPS5J!~l&g!~l$!v>&!v;2g01Q7S5K!uh&!zvG3IQ4CQ!#e[$4IQ10Q1:O1O3S5L!zsB!#h7$Q1zO2f0!uU%i2=7!$9B%!s7$=S5M!#wu%!xx%p!u;0O2S5!&$&$Q5N!$x|&5J!#q`%!%$n$Q!sh4!sD/O2S5!&&>$Q5O!sh'!t4+!$~:&!u^$TQ1Cf0O2S5PQ!#lc'!sP'j!$SC&3!t0,k!sd-!sZ1!sF%!$y<'3!wx%!#zPP24p+023p+02!#zI$g01QUS5QQ1r!&hN92!s;92kO1O1S5!$FF$!$,e$5SO1S5T!s8,!s<%U!&jk8!sO5V!&iy;5S!sR1O1S5Wg01RV!uh=O6S5X!v51Q1f!u{,O;!uv%S_S5Y!vcP5!sk$g01ThS5Z!ss%1g01VBS5[!s5,WZS5\!s5,Y2S5]!s5&O?!#~_&Cg01ZJS5^!s@&Q5^!$2x&3!sJ/[dS5_!sJ+_!sJ-!#7b$e!sB'!$3`+!$]MO29!$%H$27!$%H^28!$%H&21p+026!$%HA26!x<$!$%H>2;!$%HQ!{3%5UQ5VQ5WQ!xr:6p+025!xr$Q!xmR8!vE%!xh%6O1Q!xc%!s0$\!s0+]!uU'!xY,Q!xT%6!xT:Q!xO%6!xO>6!xO8!u9U9!u>$!u9&7!u9+7!u9+7!u9+7!u977!u9A7!u9>7!u95!z`J=!z`&;!z``<!z`+!}}$:!z`C:!z`E?!z`S!wsQ;!tU$!ws&9!ws+9!ws+9!ws+9!ws7:!wsA:!ws>:!ws6!t+2;!t+A;!t+>;!t+3!xwJA!xw&?!xw`@!xw+!{t$>!xwC>!xwE!$yLS!vf-=!vfA>!vf>>!vf4!sc2?!sc>?!sc1!wIJ!$vE%2!$vE_2D!wI+=p+02!$vHB2!$vHD2G!wIY!vE$A!vE>B!vE1g01]A!#9^FD!y-%=!#BL&^FS5`!s_/!sK%!vH'+02CO8!sQ%_QS5a!#Hi$!sH&!sD$4!sD%`[S5!v3$CO1!s8%b2S5c!sV-p!sV0c;S5d!tt,+02D!vh$g01dBS5e!t4+g01eFS5f!w-%!s?&!$Hf/3Q1=!$NV&A!sv%f0O1Q3RQ1@O1S5gO3O1S5h!sK,+02Ff1O1Q!sB%!we%i2>1x!wj$>!wj,!#3j&!vD5E!vD/D!vD$Q!v?+E!v?'!$z#%!v:%D!v:$Q!v5+E!se,!sL%!v01E!uj/!sx$Q!u~1E!u~5!u\2G!u\4!uW5!|rJJ!|r&H!|r`I!|r+B!tn$!|rCG!|rEL!#;6R!x94G!x9/F!x92H!x9'G!x9/G!x92H!se'G!x98H!w}/H!x96H!x9DJ!x9G!u//I!u/'H!u//H!u/2I!u/'H!u/8I!ts/I!u/6I!u/DK!u/D!z@JN!z@&L!z@`M!z@+!s5$K!z@CK!z@EP!z@S!wi'K!wi'J!wi/K!wi2L!wi'K!wi8L!wU/L!wi6L!wiDN!wiE!tl+L!tl2M!tl'L!tl8M!tX/M!tl6M!tlDO!tlB!yUJR!yU&P!yU`Q!yU+J!tj$!yUCO!yUET!yUS!t#$N!wN2P!wN'O!wN8P!w:/P!wN6P!wNDR!wNC!t]/Q!t]'P!t]8Q!tI/Q!t]6Q!t]DS!t]@!y'JV!y'&T!y'`U!y'+N!th$!y'CS!y'EX!y'S!w?'!#:g'R!w?8T!w'/T!w?6T!w?DV!w?A!tB5U!t-/U!tB6U!tBDW!tB>!xYJZ!xY&X!xY`Y!xY+R!tf$!xYCW!xYE\!xYS!v|1W!vh/X!v|6X!v|DZ!v|?!sn+Y!t&6Y!t&D[!t&<!w~J^!w~&\!w~`]!w~+V!td$!w~C[!w~E`!w~S!vP$[!vd6\!vdD^!vd=!sl+]!slD_!sl:!wPJb!wP&`!wP`a!wP+Z!tb$!wPC_!wPEd!wPX_!vNDb!vN:fV!#^tR!u@$a!#^t%`O!#^t&!s0$\!s0+]!s0&O?!#Ri$fNS5i!#7~%bg01gQS5j!u%'!$wb&sQ1tO1g01hYS5kQ1C!t4&aO1O2g01ikS5l!s=2O7!yM$!t&/k=S5m!t&'mQ1uQ!ss&[!s\+Q!sn&[!sn?lCS5n!sn7\!sn4\!sn1g01mIS5o!ss'!$li'!vt&1S!v@&aO1!$yU&nTS5p!sW'!sN$!sJ-!#Vj%o]S5q!sG83!sG$211S5r!x=Pc!to%!sp,<g022>S5s!sT$!w1,!vK,!ue,!s]-5!ze,!#5fK!$rK%2!$rK_2!$rK'2_p+02!$rKB2!$rKD2!$rKR!yM+dQ!{<;Q!{7/c!yR/!s8,!zB2eQ!{,>d!{,4d!si9!{$=d!{$4!si/!z{'e!z{<d!z{&Q!zv+e!zU/d!zv&Q!zq%!sB4!#9+$!zlQf!uK&!sk+<Q!zg1d!zg+d!zg+d!zg+d!zg4!vK/f!w6?e!w64e!w66f!w6?e!w64e!w66f!w6<e!w64f!vr/e!w61!sB4!w6Wg!uK&!sk+!w63e!w6+e!w6+e!w6+e!w61!~uJk!~u&i!~u`j!~u+cp+02h!~uCh!~uEm!~u[h!yp?g!yp4g!yp6i!yp?h!yp4h!yp6i!yp<h!yp4i!yT/h!yp1!sB4!ypWj!uK&!sk+!yp3h!yp+h!yp+h!yp+h!yp2!vI/j!vI?i!vI4i!vI6j!vI<i!vI4j!v,/i!vI1!sB4!vIWk!uK&!sk+!vI3i!vI+i!vI+i!vI+i!vI/!}9Jo!}9&m!}9`n!}9+gp+02l!}9Cl!}9D31!}9[l!y'?k!y'4k!y'6m!y'<l!y'4m!xg/l!y'1!sB4!y'Wn!t`%!sk,!y'3l!y'+l!y'+l!y'+l!y'0!u\/n!u\<m!u\4n!u@/m!u\1!sB4!u\Wo!t`%!sk,!u\3m!u\+m!u\+m!u\+m!u\,!{_I33!{_%31!{__32!{_+kp+030!{_B30!{_E5!{_S!x>&30!x><o!x>331!wz-!tc$!x>,!sB5!x>V32!vz%!sk,!x>230!x>'!s0%\!s0+!sX+5!zr-!u-'2!tj/1!u-1!sB4!u-W3!sp$!sk-!u-31!u-+1!u-+1!u-+1!u-'!zDJ7!zD&5!zD`6!zD+op+034!zDC4!zDE9!zDS!wh'4!wL/3!wh15!sB/4!whZ6!vN%!sk,!wh34!wh+4!wh+4!wh+4!wh+!te+6!te/5!teZ7!sp$!sk-!te35!te+5!te+5!te+5!te%!yMJ;!yM&9!yM`:!yM'!{\%8!yMC8!yME=!yMS!wG$8!wG/7!wGZ:!v/%!sk%8!wG68!wG+8!wG+8!wG+8!wG&!tGU;!tL$!sm&9!tG6!$>p'3!$>p'3!$>p'!sX$5!xfJ?!xf&=!xf`>!xf+!zs$<!xfC<!xfEA!xfS!w%Q=!tU$!vO&;!w%$1[g023HS5t!sG$O1Q1[!sz&!s6+Q5dg024WS5u!t1@!t#&<O1O8!v?$!si%!zD%e!s3$g025aS5v!s\'O2S5wQ1EO!#eZ53?!#st@!y41=!y4+=!y4+=!y4+=!y4NC!y4&A!y4`B!y4+!{?$@!y4C@!y4EE!y4O!sL%f0Q!xH%?!xH2@!xH'Q!xCI?!xC'!w`$@!xC/@Q!x1=B!#y#B!t`,A!t`R@!t`'B!sd%!t`-A!t`>C!#uG>!yi1A!yi+A!yi+A!yi+A!yiNG!yi&E!yi`F!yi+?p+03D!yiCD!yiEI!yiW!wz,C!wzRC!wz'E!tn%!wz-D!wz>F!#zCB!tNKD!tN'!vn$!$A\-3E!tN>!$AB<!yH2E!yH+E!yH+E!yH+E!yHNK!yH&I!yH`J!yH+Cp+03H!yHCH!yHEM!#43X!whKF!wh'H!w?$!wh/H!wh>J!#{kD3I!sf>!$?P:!xN2I!xN+I!xN+I!xN+I!xNNO!xN&M!xN`N!xN+Gp+03L!xNCL!xNEQ!xNY!w$$K!w$>N!w$IL!w$+L!w$+L!w$+LO1O5f0!sZ2M!sZ+M!sZ+M!sZ+!'k]+!$S$$!#s]+3NO1O2Q1dQ1m!$WY,2S5x!wT&!sX/[!sX,!$X,8!#^^+!sM'_!sM2g026>S5yg027LS5z!tp&NO!v9$!s5$!sW&1S5{!t'/1bQ3mg028eS5|Q1Cg029ES5}!sh/O2O1S5~g02:`S60!sA/S6!u_$bQ3mQ!sf$Q!sa%!t<'!sa$62Q!s\%!s<,S63!tT&\Q1RQ!sl%\Q62Q5~!y+,!#N-KT!{[&R!{[`S!{[+Lp+03Q!{[CQ!{[E!'{wS!ya4!'gg$!yO=Q!yOIQ!yO9Q5yQ!yE+!uF$Q!y66!xI0!uo+!xI$4Q!y#+!s<$S65O2Q!xL25!xL+64!xL0!uH8R!uHIR!uHFR!uHKR!uH,6!uH,!s<$S67!uH57!uH,6!zlTX!zl&V!zl`W!zl+Pp+03U!zlCU!zlEZ!zl_!x&$T!x&IU!x&FU!x&KU!x&,8!x&,!s<$S69!x&59!x&,8!zJ>!tw$V!twFV!twKV!tw,:!tw,!s<$S6;!tw5;!tw,:!yyR\!yy&Z!yy`[!yy+Tp+03Y!yyCY!yyE^!yy_!wY$X!wYFY!wYKY!wY,<!wY,!s<$S6=!wY5=!wY,<!yP2!tN/Z!tNKZ!tN,>!tN,!s<$S6?!tN5?!tN,!$PcO3`!y#&^!y#`_!y#+Xp+03]!y#C]!y#E!'eDS!w01\!w0K]!w0,@!w0,!s<$S6A!w05A!w0,@O!#3$1!t/8^!t/,B!t/,!s<$S6C!t/5C!t/,B!x7Nd!x7&b!x7`c!x7+!|b$a!x7Ca!x7Ef!~8X!vi8`!vi'!vf,!s9&!vc3!sE'!tn%!vo'!sx5!sF&!s&$2!sf6b!sfBb!sf,!wnJh!wn&f!wn`g!wn+`p+03e!wnCe!wnE!'VnS!vH1d!vHBe!vH,g02<=S6D!#7h,Z!v1$!sg%C!$+B'3h!$BL;f0!$B<-3!$6O%i2?1z!tr$?frQ5xfEO6!st,g!$CB=x!su0!tX$O7Q!tr0[!t7+!tr0i!$8I1!th,!sW$!$7N%!tc&o!#A:+fB!tj/!$974!sN'!st0g!tg7\!t6+!tg0!$5|2!tg,!sW$i!tg0l!#<$+f?!tg/!$:54_!tg2!tM,O7g02<!$P|C!,$U'ra!{=/,2HH!{+%!}>&E!sD$!yj$!sN&!,7;&2MO1S6EO2S6FO2S6GO2S6H!sa-Rp,1SO2S6I!s5$bp,1SQ!,'m@2j!z`$!s$2S6JO2Q!t4%KO2S6L!t4'hQ1R!yg+!{_%1b!yx,5x!s^&O2S6M!ti/!xX+!s[,m!s[7N!s[1n!s[3!w]+!#VM$!#A/'2!sj-O!sj0!&>n+S6PQ1\Q3{!uQ&QO2S6R!sS0!&?s+S6S!tB&!s:'!vi&2BO1S6TO1S6UO2S6V!st&WO2S6X!st/g02=lS6Y!xu$!u;-!s8+Q63O2S6Z!u0+!sb0?2S6\!sb+S6]!wE$bQ!s;+!{q'{!ut0^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6e!#8E$6HQ6e!#7hH40!#7h%n!#7h_o!#7h'hp+03m!#7hBm!#7hC42!#7hQ!uk%1[Q6LQ6d!utJ4!ut%42!ut_43!ut+lp+041!utB41!utE6!utS!uk$1[Q6MQ6c!utJ8!ut&6!ut`7!ut'40p+045!utC5!utE:!utS!uk$1[Q6NQ6b!utJ<!ut&:!ut`;!ut+4p+049!utC9!utE>!utS!uk$1[Q6OQ6a!utJ@!ut&>!ut`?!ut+8p+04=!utC=!utEB!utS!uk$1[Q6RQ6`!utJD!ut&B!ut`C!ut+<p+04A!utCA!utEF!utS!uk$1[Q6XQ6_!utJH!ut&F!ut`G!ut+@p+04E!utCE!utEJ!utS!uk$1[Q6[Q6^!utJL!ut&J!ut`K!ut+Dp+04I!utCI!utE!,05R!uk$g02@7!#Ezd!#E<$!sN%O2S6fQ1\!s6'Q2iO2S6gO2p+02B!$q8Q4M!w;%5Z!vU$O!#ss%!s0%\!s0+]!s0&!%Q-$!#I#&4M!$hpG4!+e8$!#Lc,!s8%!$]'04M!$]n=!si1[!si>!$TF;!si1\!si3o!si+!$LP9!sT$!$LP/4M!sI$!sE-!$E^+!sB5!ys$!$:2P4N!uK&!sk+!$>514!#yH'4!#yH'4!#yH'!sX$!$pYU4!%7y%4!%7y_4!%7y'4Jp+04!%7yB4!%7yD4!%7yS!y/'O!zgIN!zg4N!y|6P!zg?O!zg4O!si9!zg=O!zg4O!zg6P!zg<O!zg4P!zK/O!zg1!sB4!zgWQ!uK&!sk+!zg3O!zg+O!zg+O!zg+OO!$pY=4Q!w6?P!w64P!w66Q!w6?P!w64P!w66Q!w6<P!w64Q!vr/P!w61!sB4!w6WR!uK&!sk+!w63P!w6+P!w6+P!w6+PO!$pYU4!%=k%4!%=k_4!%=k'!#54$!%=kB4!%=kD4X!~u[S!yp?R!yp4R!yp6T!yp?S!yp4S!yp6T!yp<S!yp4T!yT/S!yp1!sB4!ypWU!uK&!sk+!yp3S!yp+S!yp+S!yp+SO!$pY;4U!vI?T!vI4T!vI6U!vI<T!vI4U!v,/T!vI1!sB4!vIWV!uK&!sk+!vI3T!vI+T!vI+T!vI+TO!$pYS4!%BK%4!%BK_4!%BK'!#3N$!%BKB4!%BKD4\!}9[W!y'?V!y'4V!y'6X!y'<W!y'4X!xg/W!y'1!sB4!y'W!we&!sk,!y'3W!y'+W!y'+W!y'+WO!$pY94Y!u\<X!u\4Y!u@/X!u\1!sB4!u\W!u@$Y!sk-!u\3X!u\+X!u\+X!u\+XO!$pYQ4!%F+%4!%F+_4!%F+'!}r%!%F+B4!%F+D4!%F+S!x>'[!x><Z!x>4\!wz/[!x>1!sB4!x>W!sc$\!sk-!x>3[!x>+[!x>+[!x>+[O!$pY74]!tj/\!u-1!sB4!u-W!x:$]!sk-!u-3\!u-+\!u-+\!u-+\O!$pYO4!%Hx%4!%Hx_4!%Hx'!|U%!%HxB4!%HxD4!%HxS!wh'_!wL/^!wh1`!sB/_!whZa!vN%!sk,!wh3_!wh+_!wh+_!wh+_O!$pY24a!te/`!teZ!vw$a!sk-!te3!%Jk'4!%Jk'4!%Jk'!sX$!$pYK4f!yM&d!yM`e!yM+!s'$c!yMCc!yMEh!yMS!wG$c!wG/b!wGZe!v/%!sk%c!wG6c!wG+c!wG+c!wG+cO!$pYY4f!tL$!sm&!%C<54!%C<'4!%C<'4!%C<'!sX$!$WnI4j!xf&h!xf`i!xf+!xE$g!xfCg!xfEl!xfS!w%Qh!tU$!vO&f!$pY%!$k2$4hO!$k2/!s6&!$^BK!uT$8!v5$!sd%!z:%!yd$h!$YX<4j!$p=M4!%>+'4!%>+'4!%>+'4h!xpNn!xp&l!xp`m!xp+!z{$k!xpCk!xpD50!xpO!sL%!$p=&4j!x12k!x1Rj!x1'l!sd%!x1-k!x1>m!$p=K4l!t`Rk!t`'m!sd%!t`-l!t`>n!$p=K4!%;G'4!%;G'4!%;G'4l!yiM52!yi%50!yi_51!yi+jp+04o!yiCo!yiE4!yiW!wz,n!wzRn!wz&50!tn%!wz-o!wz=51!$p=i!v0$!tN$1!tS$!tN-50!tN>2!$p=I5!%9s'5!%9s'5!%9s'50!yHN6!yH&4!yH`5!yH+np+053!yHB53!yHE8!#43X!whJ51!wh'3!w?$!wh/3!wh>5!$p=D54!sf>6!$l;G5!%8Q'5!%8Q'5!%8Q'54!xNN:!xN&8!xN`9!xN'52p+057!xNC7!xNE<!xNY!w$$6!w$>9!w$I!&Qi'5!&Qi'5!&Qi'!u6$5g02AGS6h!vHC!#}9=Q23!&cx$g02BVS6ig02CAS6jQ23Q25O2Q1hQ1K!-CN$6k!'?X$6lg02CYS6mg02D>S6nQ1CQ6jQ3mQ1hg02D]S6oQ23Q6k!&aV$Q6kO2S6pQ25Q1c!s:&!sr%qO<!&hY3!&e?PH!t/,rQ4CQ4S!&e7B6l!&e/&O!s9%=O>Q5e!v`%g02E?S6s!tq$Cg02E\S6tQ3cQ23g02F8Q1!&C,%2sp!w11O6S6u!'Vx0RO4S6vO4S6wO3g02GDS6x!sF&6wO3!y9%1!$%]$!#YI%g02GaS6yQ1<f0O2S6!+EF$Q6zQ6VO2O2S6{f4f1f2f!'r@$6|O2i2@2Hx!zN$@!s+$>Q1=Q6{!z:0<!z:1!sQ$!z:$!y[b4!&jU%6iQ6jQ24!yQ/1{O1S6}!x]&~Q6mQ!yG1Q6oQ24Q6}!yB'}O2!y?&!y4l}O2S70!y4J~!y4>Q!y/'Q!y&&4Q6uQ!xP$71O3Q!xK+71!xK1!$HO,!x=-Z!x=$72f6f1Q6|!#3W%!x/-72!x/0>!x/:g02HK!w}3HPO4!$MU$p,1SO2g02IW!sK=!$KO,g02Jf!sP86]g02L3!sl9!$Nk%g02M@S73!ug&!ud%!s5+!+HV%g02NI!smCOVS74!sm14!sm4P^!zzSp,2HFO!&}7$!$OI$!%?]&!$Qo4!$AK$!s$&S75O2S76Q7!{F$!sT2!s%5;!sc/!sk,7O!$NW&!shD!s%$6T!sn7!s$%Q76!u~&QmQ1E!u{/!#4N3p,2HLO8!ye$CQ1!#f5$1!-/}&g02S=!siS!$Q`,!sn-TP!snLh!$S6178g02Ua!sfQ!$RN,p+05?!-Z':p+05I!%+b+=!#>%%J!-VC&c!-YO$79O2Q1Q!|D$!#>d%!sU8m!sU&:!sU$!y\,nO2S7;O1S7<!sd>^!sd&=O!-Zd$!sL9KQ3tO1S7>!sT&?!ti&!$;V%!&h-O5!+GY%5!+GY_5!+GY'5E!ty$!#BKB!+GYD5!+GYS!vI-LQ!wvBMQ!wh$!wS7MQ!wE9MQ!w/;!sg2N!t&=N!t&:N!t&9!x1J!+G8%5!+G8_5!+G8'5!ta%!x1C!+G8D5S!x1^P!vd=Q!vd:Q!vd:!se2R!se:R!se7!wIJ!+G5%5!+G5_5!+G5'5M!t_$!wIC!+G5D5W!wI^T!vG:U!vG83oQ3rg02W0!sJ$!uc++05Tp+03>O5!'0C'5U!$g>&2?O2S7@Q25Q1a!sR$!#L5%X>p+05V!sm/Up+03?!sm/V!sm+lO2S7AQ25!#9/+5g02YP!sP&Wp,1Sg02ZXS7Bg02[b!&`%-!t6$pp,1SO6S7CQ24Q2C!tb$X!sD$O1p+03@Q3TQ1?Q!+=x$6nO2S7DO1g02\jS7EQ7DQ7BQ24!z3$!sQ%1CO1Q7EQ1CQ!s}$O!#Ve%!u7'W!u7+CO2S7F!tB0O5!$n&%!s8%WO1!s3$!sb'YQ!sV$f0O!'5A$?f!w@$Vp+05MO6!sO,X!sO%!s|%5g02]H!sf$!vz/Xp+03B!vz/Y!$l%41Q2!#@M'S7GO2S7!-Wn$]!si$!w:&^Tp+05Z!t+/Yp+03C!t+/Z!$m/71Q2:O1S7I!t4,JO2S7K!t4$_!sq$!t4&_!&Q?%5!$#^;5Z!w}$2[O7!tF,[!$ji512!uN$S7L!tA%MO2S7NQ25g02`l!ss,!tH&bES7O!#M2^!$H8&22!#M:/!s=,O!#M?'3O1!$R-$7P!#M<8!s['!sS'!#SN%!+BX'7QQ22Q2i!s?&!sr%R!#MYh!t4-SQ4!s<'!t1%!'qABQ7P!#Mi2!#P?02Q1s!'k{$7!,u=$Q2i!+-p$7V!#P?9!u^$7RQ7UQ1^!v$'!sX$W!ugc7T!uW$~!uLDV!#P73@g02cTS7X!#P,%!&Go'2d[!#V6?7Y!#PS%Z!#Pg&2Q!s:&O2Q!zAj3!zA93!zA16kO2S7[!zAI7Q!#[-%6p!w=d!yn$6r!w=D[!ycA3Q!y['6k!y%&\!y[:!u0&!y[&!yPe!#\o$!yPF\!yP5Q7XQ!xl,3!xl,g02en!#6u%]O1!uI$g02fNS7]Q1!}S%!sC/3S7^Q3iQ7^O1O2Q!sK2^!sK+_!sK$_O1!#A,I!%4g%5!%4g_5!%4g'!#cY$!%4gB5!%4gD5!%4gY!v,$_!v,+`!#<n&!s>$`!#<n1bQ7HQ1w!#<n,7Q1^f0!#<i-a!sJ%Q1^O5g02fnS7ag02gOS7bg02hWS7!#:f&bg02i]S7d!vw$g02jaS7eQ1CQ2hQ1C!#>d$h!{|$;!s9'!$cx&!s=$!#:t'!s5%!&Vs'!sD&a!vY&!sb&+05`!s1+3c!s1,a!sG,_!s1,^!s1,]!sx&26!wy$O1Q2m!{d$!'Tg2!s$,g02k>S7f!s0$lES7gg02mHS7hO4S7iO3S7jg02nLS7kg02oTS7lQ1s!s%f7UO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85Q2?Q25Q!u?5!sF%6O1S87O1S88O1S89O1S8:O1S8;O4S8<Q2hQ7bQ7kQ85Q2l!sp&!sM%=O4S8>!sH%g030\S8?Q3Ug031dg032VS8@Q8=Q8;O2S8AQ!sW%B!sy&8?Q2og033^S8Cg034PS8Dg035XS8Eg036`S8FQ1RO1Q8=O2S8GQ8EQ8AQ8F!#>0'1S8HO2O2S8IQ!sS&O4S8J!t1/Q8C!tS$!sE,K!u%+7hS8Lg0390S8M!uX&7JO3S8NQ8MQ8AQ1RQ1cO3S8OO2S8P!t#'LQ!sH%7lQ!vV%QQ7M!#CM%!#L}$S8RO3S8SO2S8T!ui2:6S8UQ8@!uD$HO2S8V!v;&W!u04DQ!uo&VQ!ub'X!uC/Y!sX'K!sa1!t-+FQ1mO1S8ZO2S8[!t6&\!t6=[!t6+]!t6/^!t63!y%&C!ys,!yN%_O1S8`O4S8a!t34`!sx/b!v43hS8cg03;ZS8d!vj$!/D^'8eQ8`O2S8f!sg/g!wT-MQ8`Q1RQ3uO3S8hQ!wv%i!sH-hQ8NO2S8j!s:1!wg$k!uJ-`Q2HQ1w!uJ'!uE$lO1S8mO4S8n!sP01R!sP-!sK$oO1S8pO4S8q!sz1<!vF-!sK$rO1S8sO4S8t!sP1!}e-!sK%uO1S8vO4S8w!sP1!wB/!sK$xO1S8yO4S8z!x|<8eO1S8{O2S8|!x|&}!x|=|!z_&~O2S90!wD-91!y#3!x?,g!vC1c!tu-xO1S92O1S93O4S94!tu<1`O1S95O2S96!tu%97!tu<96!zs'98!tr/9!trE!tH52iO1S9:O2S9;!tH&<!tH=;!tH+!#3j-9>!tHW6kO1S9?O2S9@!tH&A!tH=@!tH+B!tH/C!tHX}O1S9DO2S9E!tH&F!tH=E!y'%9GO2S9H!tK/I!tK3!#3+$7GQ1w!sN$^O1S9JO4S9!#4^1cQ9JQ!s@%LQ2mQ7bO1O3S9MO3S9NO3S9OO3S9PO3S9QO3S9RO3S9SO3S9TO3S9UO3S9VO3S9WO3S9XO3S9YO3S9ZO3S9[O3S9\O3S9]O3S9^O3S9_O3S9`O3S9aO3S9bO3S9cO3S9dO3S9eO3S9fO3S9gO3S9hO3S9iO3S9jO3S9kO3S9lO3S9mO3S9nO3S9oO3S9pO3S9qO3S9rO3S9sO3S9tO3S9uO3S9vO3S9wO3S9xO3S9yO3S9zO3S9{O3S9|O3S9}g03<bS9~!#Cd+!#]+,aO1!s0,f<g03=lS:0!#B701!'m&'!s9$bO1f0O3!#DJ$!'ntd3LQ4A!+P>+!'il@S:!t],f0!tU%1!s>$2f0!tn&cO1O!'n]/Q1p!uD/!%I#$dQ1!+%t$O2S:3O2g03>JS:4!sP-:!#PS%p-0!s%%!tI$!s%12hQ3;g03>mS:5g03?YS:6Q1Cg03@BS:7Q1CQ7pO2S:8Q!s?$Q!s:&oO2S:9!s:024O2S::!s:01uO2S:;!s4'tO2S:<O3S:=O3S:>!#E[$3@kS:?O2S:@!t_%Q!s/65!s~'!tW+!tL17UO2S:A!t`1!v<$B!t`1wO2S:CQ!tP%D!#G1&Q!tO%E!t='E!tXO!t;%3O2S:FQ:DO3S:G!sy&!s[B7mO2S:H!so15O2S:I!tp&J!tl-K!st'!s/~!s/O5!uB1qO2S:L!wn=A!uI&M!w90N!st'!s/\!}p%O3!s$a!'r`+3AWS:O!u%$!s+-!#V]%f6!s6&!,21$!wr$Pf6!sE'O4S:QO4S:Rf6!sI&!y-$SO4S:Tf1!syF6O2S:U!sy1VO4S:Wf2!se0!sU%!}+$X!sU/!s2/O4O4S:Y!'x?Ag03B5S:Z!#5>8!'}KE!,38$TO2S:[!$1@&JO2S:\O3S:]Q3J!sJ'iO2S:^!#6+'!t&E:^!sw'!~@$_O3S:`Q3JQ:[!'yb&7S:a!'zO+!'zq8!uSW!u/01Q1LO1O2S:b!u4ObQ!+l-%!sl$29O2S:c!+^]$:dO3S:e!uB4f!uBC!'z,E!ts+S:g!sug!wx'S:h!sug!ue'S:i!suD!,;27Q!,9y98O6S:j!xEB!yU$!'}G-2MO!wW$k!te+lO7!tgq9O6S:m!tgB!xz%!tT,n!tTs:O6S:o!{\G!tT-p!tTE!#3Ac!#R:%2S:q!~M&3uO2S:rO3S:s!t_$!{8,t!veHq!|a-u!~}x!tf%!|%,v!z6G!tf0w!tf~[!#4UG!x\&!tc/x!~@g!sw'S:y!su`4T!tn$d!su+z!suDN!sH,E!sH<!u9@LQ4C!+LB,:{O7S:|O8!s$=!#In@i2A4__x!#iQ$Ai2B4__x!#KI$Bi2C4__x4!s4$Ci2D4__x!s^%Di2E4__x6!s4$E!s+$7i2F4__p!sr%Fi2G4__p!sr%G!#Ia>!$A9&f3Q6JO2f4O!%gX%f4Q6UO2f3!#Jk$}!sP,4!#=[%~f6!sS+6Q1df3!+~e$;0!sn%O2S;1!$=7$f7O2S;2Q!s%%1[f;!s^&9!t3$!%iD$;!$1u$f=!sB&;Q1df8!sz&4!%h<'Q1[f?!sI&:!tY%;5!sh&6O2!tv,9!#33$;7f=O2S;8!s=&=Q1df:!s}&9O2S;:f9!t#$!s`+:!s`&;!s`%<!s`+6UO2S;=f:!sV1;!sV&>f=!v0+=!ti&?f!,@V$!u~%<!sF+<!$M#$;@Q1df>!t]&!&%&%1R!tG%BQ2E!#o|'!s+q!,K\&A!s+$B!s+$C!s+$D!s+$E!s+$7!s+$F!s+$Gf0Q6IQ6PQ6S!'Fc,!$'U'1SQ!,+<-5b!#Qp+f6f7fNfUfVp+01Op!,H'&cp+03np!%eu&4p+05Np+05Sp+05TOG!#RO-O3O6O8Q2TQ3<!'q;$;CQ;C!#s|&?Q;CO1S;Dg03BYS;E!#Uq%cQ1QQ1bg03CYS;FQ!#qi$eQ!#qdsb!#qd-!#qN+3d!s1,bQ!#r,5!#qo5!#qd%]!#qdFQ7fO3Q7gQ7hO4S;GQ85O2S;!/^u$O1Q25O4Q3kQ;!+<S$;IO!06O'3D]S;Jf0O1Q;FQ;GQ8!+lO$2i2H2bspB012HO2eQ!#uM+Q7iQ8<O4eQ7aQ7bQ7jQ8>Q9|Q!#Z%-!$7@/!s/+f;Q!#Yz$!yR,!#Yy&!sI+!#Yx'S;K!#Y{%:1Q:2f0!$88+!#XT/S;LQ1p!sy,:3O2S;MQ:4!s:/!#X@-!#5Z5!#Qn2!#Uq';!#Uz0!$%q$O2S;NQ:<O3S;OO3S;P!#Qk&;Q!sq&!s/9!#QG0!#\A'!#Nz%!#Ol,Wf2Q:XO4O4S;R!+G{B!#BB\:^Q:\O3S;S!#B#/!saHbQ:_O3S;T!#@z/O7S;U!#EqY!#HmB!t9&!#EV';VO7S;W!#G/ZN!#E\GL!#Ne/1{O2!#Nb$;XO3S;Y!t`2ZO7S;[!uv[!#I|A!wl&!t<,\!#HN[!#EhB!t9&!#D',;]!#C4`!yK%c!+[G';X!u=+^!#E,b3JQ:c!su+_!su+!#Bx2!#Bj@!#Bb$!#BZ$!#BR$!#BJ$!#BB-!#B:$!#B%A:~f5!#={'5!#>p%`!#AF&aQ1[f7!#Ak'!sD%b!&%~&;cQ1!%ig%f!s6$d!sP&2Q1df5!#>c%eO2S;f!#A$%g!#AG$:!sO&7!#?\%h!sE&i!#@5-5!#@5%jf8O2S;k!s=&8!sZ&lf!%9b%!sp&!#@-$mQ;4O2S;n!tf&!sa$!,TZ'Rf7O2Q1hf7!$_v%!#?k|!#?e%S!#?Y9!#?T+!#9|$!#9J'6!#?Z4!#?P$!#?K%?!#?K8!#?C-;DQ!#?62Q;HQ2l!#<P+!#<F+Q!#<A0!+v2$2!#<;;>!#<;0BQ9{!#n=+!#n@5!#`s-2O2f1!#aG,;p!#8|B!|[F!#5B%!0J%%2S;!#Nr';r!}b,!#M?A3J!#6A+;qO3S;s!#3T&!}?HS;t!|d'[Q1\f1Q1bf1!{{%uO2!yX5S;v!#p:-!xm+!xR%3S;w!xU/Q1\Q;F!wF$=O2S;x!s4'AO2S;y!wm6B!wm1JQ9zQ:0Q2fQ3U!s+$i!#B4'EZS;zQ2f!+W=%!%k8&Rn010!s#$20000S;{!sJ%Q3^Q!,Zt/!#D|&O2S;|!$HF,;}!ss<O!$eP$O1i2I1b!va$I!tm&2o!tm/Q;z!sk+;{!s]+!sX%S;~!+]U8!$A;2g03F8S<0!yyU7SQ4AQ3I!x{'6!+][<!$K<-!tu$Q4@!xf%!$Ar&!s+$=!uR81R!uR+eS<1!w&9a!vu$<2!w&-<3g03F\S<4Q!,me$<3Q2oO3S<5Q1!,bz+;|!zB'!s</<2O2S<!,qX%Q;}!s`$!sM%g03G7S<7Q!t</!~F0!#Eg>AQ;O!#E;&<8!sE&!s/~!s/~!s/~!#rPqQ!#rK<3Q:QO4f2!#6y,<9!#I6-6!#I6&<:!#78B!#GWD!#IXV!#CI$!,P~+<;!sVBY!#I?2<<!tfC!+na-!u0:!#m{C!#mND!#gjc7O2S<=Q:rO3S<>!v50!v2G<=!v2-?!t|w!tc%!#N>I!#Lu$!tc0@!tc~!#w9H!z+%!tc0A!#IMb4C!sw,S<B!#KFe;q!#KF5<C!t$C!#A+J7!u{$!#@v'S<D!#g:V!#KN@Q!#8z4;a!#IW-6JO2S<Ef!%#F&bf1Q1df4!#JY$<FO2!#I[$S<G!#bp%!s3$H!s3&8O2S<IQ<I!sz,7!#JS$<J!#LE/;4O2S<Kf7!#d708!sS&Lf;O2S<!,YZ&;!#LW$<Nf8!sV-;7f;!sy+;!u1&O!#eb%!t^%:O2S<P!sI&:!#KX$<QQ1df<!uH&R!#d`'!t@$S!#<~-1bf;f<!#K\S!#Kt[f0!#d=H!#Kb,!#dF,!#d7>A!#Kj/4O6!#A'7!#D}$<3!#EJ<<T!#AM+Q3^!%&Y1<UQ!#A-+UQ3UO3S<VQ78!uy%S<WQ78Q<V!s5'Xg03GW!sk3Y!,%,i4D!,dFC<ZQ!,$^%h!-67&<!,dF0<\!#aq,fNO2S<]!vj1S<^!vm2!ve&U!ve>_Q!vh1!sd+!#Jd$IO2!s1'!$C<%2S<`!sR%!#Jv1J!#Jv0KQ9y!v^j!#HmV!$?]%!#Hm+!wIEa!wI'HQ1Cf!#Hx1!wR1bQ!wC1!vV-xQ!v>:KO4eS<c!vA-PQ9x!#gp%<!,#$$sQ1\Q7Kf0O2S<!#Y%%Q;|!#35%eQ7AO!$a?&?!#HBK!$?X1vO2S<f!#fu$<g!#H['h!#EU&!s/a!tE6;Q;NO3S<i!t:+j!s\'!s/F!sw,F!s/'CQ<gO3S<k!sw+l!s\'l!snFI!#j<,CO3S<m!sn+n!snE!s/,n!s84!vbe!#Io~Q!#I]-!$<X94Q:VO4S<of3!$;j-!#l%|3L!#l%$<p!#DiS!#J2,qO7S<r!#Dlw!tf$!#\$+<s!#C#J!#k5-8!#k5&<tO3S<u!u50O7S<v!#J[~!tQ$4O2S<w!#J[%x!uK0!uxB!t|$<w!t|-y!w0xx!#J[T!tc/z!tc}!#M}I!yB%!tc0{!#Ide:!#Id$S<|!t,$t!zI+}!#K`b!#p&-S<~!su+!~,`!$:<$7JO2S=0O3S=1Q!#dr';qQ:qO3S=2!voH!s[%=2!uv%=3Q!#ec-!%'=%lO2S=4O3S=!,P8&S=6O7!#Kp~!#JD+0!#Ib$=7!#Jq&;`f0!#Jg01!sI&8f!#nP%;!$x3$!#JZ'jf3!#JZ'3Q1df6!#J/$=9O2S=:!#o1%!sv+6!#K_$=;f8O2S=!$1H&8!#K_$==f6O2O2S=!,LS$\Q<J!$4x&:~!#LS%1\Q;mQ1df9!t8&?O2Q;o!#M@-7JO2!s}$f!tT$@!tp'Q=@!#?s$=A!sO%2lO2!#p<t!#KF,!#KBDp,1Sf6f7!#K@5!#K;%=!#C2/1bQ<2Q1RO2S=Bg03H7S=CQ<2O1S=DO6!u}+!#Fw&5O2S=E!{8&F!s?$y!se&G!v6+;y!v6&H!vD$E!zW&IO2!#kI5P!#GQ0TQ9w!#p8?!#otD!}h:!#:LK:_!#VM$!#<B+=JO7S=K!~r`!~Y2!~x&MO2S=LO3S=M!~dN!sf+8!w@$NO3S=OQ3JQ!~V-P!#qKJ!}~0=7!#Vc/!|V%Qf0O2S=!t:$S!~+/!xu%TQ1bf2!uB&U!sd+2!tl&V!sR%!xr%WO2S=X!#rI6!#Sm1f6O3!#Jt0!tn%F!zK-QO2S=Y!tG&Z!}M,Y!tH&[Q!z2:T!z21WQ9v!z2b!#vCV;sQ7SO3S=\!#;k&!#vCH=]!wy'!#vC'Q;u!#n?+!#vG7=^Q!#v'5!#ux'V!vF8W!vF1YQ9u!#uu7Q;zQ!#uO1!#u:/=_!s3/`!#uGD!u`$!#uB,;~Q!#rM'!#r8/=a!s3/b!#X8+=b!#r@$=cQ!#\&,=_!#r@6=aO2S=d!s`'`!#r@,Q<7Q!t2/!#Pw8!#Ml2:!#r8,=e!sE&!s/]!#Lw8S=f!#o;H!s<%Xf5!#L4-!#LnE5!s<'P!sa2!s40S=g!#osd!#n3~!#n3+!#jrD!#iWD!#i&D!#h$P!~[+S=h!#gzh!z[3:}Q<!%jZ%f6O2S=iQ=iQ!#AJ-8!#A>%l!#AJ$S=jQ<IQ;o!|2/!#@}%!|z,k!#eVW!#@|=!#8O1!#e4=!#e2&!#e,2TO=S=l!#5;-!#e'A=b!#aD<=m!#aA,<UQ!#b/3<_Q!sJ0!#ae2XO2!#^=:Y!#aU3tQ!#^L/\Q9s!#:0~!#:0<4IO3S=n!#:0QoQ!#:07m!#:':p!#:'?[!#:'7\!vS1^Q9r!#:'NmO2S=q!{$/r!#9~d!s{$s!s{/t!#9y,t!#9y%u!#9c/q!#9y7sO2S=v!s`'r!#9y2s!#9yB!#8[,!#77~!#77~!#77~!#77M!{b'S=w!#77~!#7,'!#6l=!yu$x!#6grQ!#5zPt!#5z=y!#5zEy!#5z=]!#5z<^!#5z3q!#5z0aQ9p!$V_/!%cg&`!s'$f9!#me$!s3$!w@$H!$Y|&!%1I3!$VL%!sn$!%/v3!sg%:3O2Q:4!s3'!#r+_K!}4N!$Kv$!#qeA=zQ1CQ4MQ<[Q1[Q;dQ1hf2!$HJ8!sV${!uc&p+05Jp+05N!#N+0!$FoPC!$FoE`O2S=|!$Fr?a!x`1bQ9o!w,&<aQ<b!u%-NO!,wG0!ym3!t;$}!yp;bO4eS=~!t9-gQ9np+05D!sm1f!z\&!sh4gO4eS>0!sh-iQ9m!#tm51!%WS$!#]=$>1f0!#BH$<e!s@+1RO!%W7+?!zq2!sk%>!$?@$!s_%!#_9$!z|0!#3e1!#KV5FQ!#u3+>!%3,&!s/>!#L8-!#s`+>3!t#7!#tx'>4!sm'!s/+3!s84!s/>2!s/N!#sv'!sJ6!t$4!sS,!s8'!#uV5!#wH'B!#vO$>5O3S>6!uS+7!sj'7!t643!tZ=!s\/!#t}~R!#O58Wf3!$?Y%!$?V~!$?VB!#pjI!#]q';XO3S>8Q!$?a1>9!tqw!#vx+rO3S>:!u#0S>!$AWA!tt%!#tl-><!ttw!tf%!#rn+<qO7S>=!t9~!$=y'<;O7S>>!t9C!sz@!#qd$!$<M+>!$AhC!#q7a!u;%!#phI=3!x34@!#C~f!s+$!$=3?<Ef!$_A+2Q!$<w+!#e;+2Q3u!$|^$!s7&3Q;eO2S>Af2!sP13!#9\%B!#T~&==!$}=$!sI,4!sI&Cf8O2S>DQ!#UL$4!sL$;n!#o^+<JQ!#oN&=A!#Ul$!#ETj!s+$!$;[<!$ZK9b!#o;P!#<0%RO2S>EQ=!#<@$O1O6Q=BQ!#o?0=}!v3&FQ!#o%&!#nv%}!sg&G!#QE7i!#@<0jQ9l!#=T:7AO2Q<d!#=M7!#oEk!#4YB!#oE+\O!{W5H!|}f!t0+=4!/+_+>I!teJ=0!te4!#n~U1bf0!|@%1O2S>J!x=$8!#Ak$S>K!#n{-!xd%L!|s%!#wa$S>!$Er&2Q7J!sk%!#nj8!#]8'!zH$!#ni1!z12!xv&FQ=I!yv&FQ!yk:j!yk1kQ9k!yk<N!~q'!#xm+8!zn$Nf0O2S>O!z-~!z-%=J!$ss,!#7M]!#uQH!#u8$!y5TS>P!y8,>JQ=R!#5h'>LQ!#t^&=V!xZ;S>Q!#4[-!xb'0!xbK!#tF%=[!xb;k!xb1nQ9j!#R5-!#4{&!/lp%p+03c!s'+f!y4+3cQ!#RB,3d!#RB=3e!#RB63c!%[50N!{w%R!#RU&3cQ>R!#RU^!%;f_!-Eu'S>SO7S>T!z6+>T!#R}C>U!v:$[Q3YQ1hf0!-Dx$>VO2!s;$[Q1hf!-Cc%2S>W!#S1/>X!vR&p+03g!#Q-0!#S+L=!0#g$O1Q1w!#S+>m!$ruAn!yB1qQ9i!~~2!t[>dQ1Qf1!tR<!xR$!tL/!yU&!zJ,!t3&!zB$a!s'+!#4P+3a!zB0b!zB?c!zB8aQ!z/-a!z/,>UQ!wO'!{^%!wO8!}:2!w^I1R!w^Fp!w^Bq!w^1tQ9h!}z8!0em$p+05_!s''3!x0-_!v^/5`!%4g,>Y!#]A4a!%4c1>Z!#]D%_!%4_$>[!#]G%_!#]Ga:|!#\}/!||C\!||3oO2S>]!||2o!#6m2S>^!uN&p+04j!|y_<!#]#Es!xABt!xA1wQ9g!xA8?!xA+^!s''3h!xA,^!xA0_!xA/_!xA5`!xA3`!xA&^!xA&a!xA&^!xA,>\Q!vX'`p+04Z!vX_?!vXFv!vXBw!vX1zQ9f!vX8C!vX+]!s''3g!vX,]!vX0^!vX/b!vX5_!vX3c!vX&]!vX&d!vX&]!vX8_p+04R!vX_!#d3Fy!vXBz!vX1}Q9e!#CCa!#xTY!$8l%eO2S>eO3S>f!#BT&!#BRIg!u$&!#x_08e!#BB:h!#x_?|!#Ao7}!vL091Q9d!#x_M!uS%i!#wb,>j!#x_c!s{%k!s{/l!#x_+>l!#x_$>mQ!#rJ,>iO!#x_5>kO2S>n!s`'j!#x_1!t2/!#g,8!#x_~!#x_~!#x_~!#x_W!{b+S>o!#x_~!#x_E!yu%pO!#x_~!#x_C>l!#x_<>qO!#x_C!sJ0!#qp190!#x_;91!#x_3c!#x_0bQ9bQ!#r62aQ!#q^-94Q9`!#:'61!1Or'p!&Eg&!s0'p+03j!#r:%!sE,!#::&!%S[+!#Fl:!sH&^!&&I6!sv,!#yV%!s80!#:E0!sn,p+056!#:J]1c!#:JD93!#:J@94!#6|07Q9_!#:J~!#:J<41O3S>r!#:?Q!'&N&!$3x1`!#:?:t!#:?>96!#:?697!vA19Q9^!$3xN`O2S>!$Hf,S>v!#:?c!s{%w!s{/x!#:?,x!#:?%y!#:%/u!#:?7wO2S>z!s`'v!#:?2w!#:?~!#:?~!#:?~!#:?x!{b'S>{!#:?~!#:?E!yu%|!#:?~!#:?Ex!#:?=}!#:?E}!#:?=8!#:?<9!#:?3]!#:?3\!#:?3[!#:?0<Q9Z!#6F~!#6F<7TO3S>~!#6FP?!%WY&!#6F02i!#6F9?1!#6F?;!#6F7!%g@09>Q9Y!#6FM2iO2S?!$UK-?3!#6Fc!s{%4!s{/5!#6F+?5!#6F$?6!|1/?2!#6F6?4O2S?7!s`'3!#6F1!t2/!#6F~!#6F~!#6F~!#6Fn!{b'S?8!#6F~!#6FE!yu%9!#6F~!#6FD?5!#6F<?:!#6FD!sJ0!#6F2=!#6F<>!#6F3X!#6F3W!#6F3V!#6F0AQ9U!#6F~!#6F<6rO3S?;!#6FQ<Q!#6F66k!#6F:=!#6F?@!#6F7A!#6F0CQ9T!#6FM6kO2S?>!#5I-?!#6Fc!s{%!$[_-?A!#6F,A!#6F%B!#60/>!#6F7@O2S?C!s`'?!#6F2@!#6F~!#6F~!#6F~!#6Fw!{b+S?D!#6F~!#6FE!yu%E!#6F~!#6FEA!#6F=F!#6FEF!#6F=B!#6F<C!#6F3S!#6F3R!#6F3Q!#6F0FQ9P!#Ef~!#Ef=0O3S?G!#6FQHQ!#6F7}!#6F:I!#6F?E!#6F7F!#6F0IQ9O!#6FN}O2S?J!#5I-K!#6Fd!s{$L!s{/M!#6F,M!#6F%N!#60/J!#6F7LO2S?O!s`'K!#6F2L!#6F~!#6F~!#6F~!#6Fx!{b'S?P!#6F~!#6FF!yu$Q!#6F~!#6FEM!#6F=R!#6FER!#6F=H!#6F<I!#6F3N!#6F/9KQ9M!$b$/!'0~%Q1^f0!#g`%1!#~G+!'1X$!#gR0!#6T2!%uq1!#67A~Q4A!'8-E!tL'Q1^O3!%uE11pQ1^!$0L&!s1%!tiK!$7>9!u$@!%~R$~!$=OG3~!$7h/!uW?!,4''!1xZ$!ub$zO2O2!ud1!$b}O7G!$2?D9J!#jLAK!#9%0!&u}'Q7W!zF1JO2S?SQ?S!$am49LO4eg03HXS?T!sp%O2O6!s$~!s$&g03I9S?U!t[/!&xO%<Q9}O3O4S?VeQ?Vg03J@S?W!tl$!u3'cQ;GO3!sX&9L!s/'KQ!&yf1!&yx'!&z^+!&{<'b!sS4!&{r&!&|U+!sS>!&}i&!&~L+!sS>!'#`&!'$C'!'$y+!s\>!'&2'!'&p'!''N'!'+%&!'+\'!',7'!',j'!'-E'!'-b+i!tC=a!tL3!'1Y+\!sA4!'3+'!'3g'!'4B'P!sS4!'6='!'7Q'!'%D'<!zr'!$b'+S?XO3!s${S?Yf0O4Q!z6+cQ;GQ?YO4S?ZeQ?Zg03KNS?!'_@0fQ79O2S?\!'eP=fQ7:O2S?]Q7<O3S?^!sG6=O2S?_!3E^$?`!sG6?O2S?a!'\p1S?b!sQ52`O2S?!#3X$R!sL%d!sL6cO2S?e!t@&fQ3!tq$gO2S?hO2S?iO2S?jO2fIQ?[Q?^Q?jfE!s1$`Q?ifA!s1$bQ?hf@!s1$dQ?gp+05[!s4$fQ3:p!'XB$N!&pw$!s$%!tV,!vP$Q;!&QA&f!&QAtcO!&QA,!&Q'+3e!s1,!'D2+!&Qb,!&QL5!#{R+Q!&QAQ?kQ85O2!y,1?]!ur&?kQ7lQ86O1S?l!sL4_!sL,8QO2O1S?m!sG0a!sm17O1S?n!sm4c!sm-!%l7&!sI2eQ!t$$3!,ev'O2O2S?oeQ?oeg03KiS?pQ?k!yQ&h!'aF$g03M1S?qO2S?r!+'w%?qQ1cQ85O4Q2hQ!s=0mQ?l!s=6^Q8Q!s=57>Q?n!sT6M!'2a+!sB4U!sp&mQ?r!wh1S?sO3S?teQ?tQ?[Q1[Q6IQ1hp,!,M~5!s%~!s%H77O1!s$?S?uO1S?v!sLA!s$AS?wO1S?xO1S?yO2S?zO2S?!2[A$!#@c&7;O2S?|Q1hQ7;Q!sM%}O2S?!2Ai$[Q6f!va$!}O&6kO2S@0O2S@1!sG'SQ1h!}b,!si$@2O2S@3!sH'PQ1h!}u,!sH%4O2S@!1RP/!~0&dO1O2S@6!s|$!s8'Q1KQ!uD$@7O2S@8O2S@9!sc/!~j%2S@:!1,M$5c!xa$!/nt-!3Yh-!s%~!s%?!/?u%!s$~O1S@;O2S@<O2S@=!vA23fO2S@>!vA%3f!vt$vO1S@?O2S@@O2S@A!sY3dO2S@B!sY&dQ!sQ%CO2S@D!wG3bO2S@E!wG&!%?m$2Q?x!td%FO2S@GO2S@H!s^3aO2S@I!s^&aQ!sQ%JO2S@K!sQ3`O2S@L!sQ&`!sQ&MO2S@!,WA0!#7r$_!yb%OQ1h!s8,!s[&PO2S@Q!#;Y$@RO2S@SO2S@TO2S@UO2S@VO2S@WO2S@XO2S@YO2S@ZO2S@[O2S@\O2Q?[Q6IQ?!/{P&!11-&6!/Jv&1f!$_w1!sN$!1;7'!#Lq0!$]C\P!#LY@!%q0%!&YE'@]O7S@^!#^~K!'ix'!}o%_!sn+`!#V1G7S@a!18Z'f1Q1\Q=7!&Tb$@!yG$c!$T'$!t+%d!#U937S@ef0Q6I!vs:O4Q?[Q?~Q@\!s/$|Q?}!w/z!vG@!vA$75O2!$g8/Q3P!$h^,!#QvDg03N9!w?&!'nL%nO2O3S@!$L\O7S@g!1<o/75f0!$mR$!|/&5vf1!+15$@h!#cL57S@if0Q6G!+2k&1j!{2~!{2L!#fM$!{2+!vyK@fQ4CQ!zy+!vaKj!zv1f0!&w>'hQ@h!zp$!vW7k!,nH$75!vZ$O2S@l!vd;!z{%@1Q@[Q?[Q6fQ@0!#3T2g!'oY'!1Q/$!wL~!wLP!'ub'!{GLL!'o\/!wLKm!wL4!$2$$!#3=$6k!wK9nf0Q6f!vY>!wA&3Q@Z!wA$SQ@!1Aw26W!$pr-1R!wB~!wBL!%2:+_O3S@o!#8&1pO7S@q!wV+!#7JLr!#7J1!%uS$!'$@'@sO2S@tQ!#7G8uf0!&c5/!vK5!w4&5Q@Y!w4$PQ@4!w43Q!%&<-1V!w4:!&u2K!'L9'FQ;PO!'GV'@v!sP&!s/G!&3c5!&v1&<f!s}&S@w!t&+x!sg'x!sp=:Q!&vF+@y!sW4!s/+y!s/W!t5,!'M&'CQ<f!uu+!shXIQ@w!v_-z!sY'z!sbF!wL+I!vM&!sm+{!sd'!s/\!}&%O3!s$a!#yl+R!#s`d!&VJD!&wo[:mQ;ZO7S@|!sg[oQ;\O7S@!&,-C!%%nV!';{$!&VoO!&vv-@~!tcZ!'@[B!&|<%!t9-A0!wjD!&xSC!&wsD!&wF,@`!#vi2O!&wLnB!':XB;aQ<GQ1[f!'8#&7!%{K$A1!'8w,:Q1\Q=:!s8-<Q1\Q;l!s8'!%+m$=;!&/1&<K!&,a$!%<M'!&RB&<N!&S3+!&Rw$<O!&Rm%1\Q!&R3$;!$NU$A2O2Q<SQ1hf:!#B-0!s+Y!#xf=!s+$!'7RA!%=U?f!$]{$e!%k|+9f:p!1XG&Vp!0ci%41p+043p+047p!+?^&WOC!#;T59Q@X!s/$6Q@8p!+D,$!#?:,!#:~?g03N\SA3!s1%O!%Bq$!vq$4Q:BO3!%wT,A5!sb&!s/~!s/~!s/~!#98r!'[nCQ!'Y^Ef!#8,Z!'TdBcQ!0S,29!ur$!#Dj%A6O!'05D!'OnD!'NPD!'M5C!'Ki-!#WCJ@7O!%M0&SA7!#6hs!}H8:}Q;1!#6V%hf4Q!1YW$Q3sQ!%KM$1bf8!%LH$A8!%KW%3sQ!',d$==!%M++!&=;$;l!&=1%A!0YT%f6!$lq$;4O2SA:!',R$@7!#5{Q!#5iIf0Q3!'>\,!&`l<e!#5e+f9f:fB!#5J6O>!#5E5=Q@W!s/$:Q@<!#Is%4EQ!1Bo%!+x]$!1$J3!$7t&!#MwT!0_&J!y\0;!y\+!yMCSA;!|X$M!#Q>$@;!#Q>0SA<!uM-M!uM1!v/&AQ@V!s/$>Q@@!#L|1!#eF$hQ1zO2p!-6P&!#Yz~!#Yz->S!#U&P!v[&?!v[L!|d%SA=!#Q+-!%@K$!vk$?!#U'7A>!#YP$!#hg$h!v7=!v~&DQ@U!s/$BQ@C!v~8f!v~+fp+03i!v~7QA=Q!tH$@>!sO;!t>&HQ@T!s/$EQ@G!t>75!2ux$!s0$p+04m!x>~!x>/:{!x>XF!x>T?!x>0]!x>+F!x>9@!x>-5dO2SAA!v:;!w%&KQ@S!s/$IQ@J!w%8!2~F$SAB!s3$p+04]!xD9?Q!tN$@:!sO;!tA&NQ@R!s/$LQ@M!tA8!2~7$SA!$#k$p+0!1Fr$!tA=E!sO;!tA&QQ3:!s/$OQ@P!tA4!#o1%aO!%?X$!s5,p+059!tH@!#p'-!/rj$!sc?O4!$'`1!s$1!#q#-g03OnSAD!$'p%g!$'ptd!$'p-!+Hf,f!s1,!'V>+!$+9,!$'{5!#rj,!$'pQAEQ84O2SA!45h$QAFQ?y!#MF%!#t'+ADQAEQ86O2SA!47c$QAG!sO>7O2SAH!sO&H!$_G%!sO78O2SA!3~5$QAI!sx>9O2SA!4#A$QAJ!sO>:O2SA!4%<$QAK!#A|$!sO8_O2SA!3zk$QAL!#;o$!sO8lO2SA!3pB$QAM!#8c$!sO8!|A$!0pJ%AN!sO>rO2SA!0p1%AO!#4E$!sO8uO2SA!3mC$QAP!sO>xO2SA!3c=$QAQ!sO=92O2SA!3dI$QAR!sO'!$/i0!s$1SASeQASeg03Q2SATQA!+/0$b!+YK$O2SAUQ3d!+YY%84Q?yO4SAVQ2hQ!s@06!s@&W!s@47Q6kO4SAX!s@48!sZ&Y!s@49!s@&Z!s@4:Q@7O4SA[!s@4_Q@;O4SA\!s@4lQ@?O4SA]!s@4o!s@&^!s@4rQ@FO4SA_!s@4u!s@&`!s@4x!s@&a!s@392!s@&bQ2mQAUO1SAc!}{=SAdO2SAeeQA!%ES%eQ3:eSAfg03R;SAg!#4f%h!#4fte!#4f-!'ch,g!s1,!$9c+!#5/,!#4q5!#4f%`!#4fSQAcO2SAheQAhQ?[g03SDSA!,vY%5!us'i!usuf!us/!$<B,h!s1,f!v<7!u~6!#;<,!#7[RjQ3dg03TLSAkQ2fQ8NQ2oO4SAlO4SAmQ1[Q!v'-!sU$Q!sP&S!sP&nO4SAo!sP?O!sP&pO4SAq!sP?h!sP&rO4SAs!tLA3UO4SAtO4SAu!sP?!+V+$?Q1KQ7LO1SAvO3SAw!sf&xO4SAy!sfB!+V[$!$_-%3SAz!sc&{O4SA|!scE!$XU&mO3SA}!sc&~O4SB0!scEmQ8eO3SB1!s^%B2O4SB3!s^D8eQ1`O3SB4!s^&5O4SB6!t>E`Q2iO3SB7!s^&8O4SB9!s^D2iQ6kO3SB:!s^&;O4SB<!s^D6kQ6}O3SB=!s^&>O4SB?!s^E}!+[5$B@!s^&AO4SBB!$3|$BCO2SBDO2SBEO2SBFO2SBGO2SBHO2SBIO2SBJO2SBKO2SBLO2SBMO2SBN!$4%$!#;/$7AO2SBOQ1\Q7!4@U$!#KLbQ!#K0IIQ!&es-!#K$IBP!tg&!2D2&Q=W!#Jz7BQ!$6H/hO3SBR!#G@4!u]\!$5WJ!&iY%J!u]P!td&@cQ1\Q=T!16V3!#ZQ'!$5++!uW$S!#I42!xT'1bQ;FQAj!&nk$BT!%xj%!sD$bQBT!&r-%oO2O2eg03URSBU!sV$NO2eQ2fp-0Q6x!zZ&AlO3g03VWSBV!z{/6s!sG-SBWO4Q!sl%BWO2!$dK,101eQAmeQ?[QAoQBN!zM-NO2SBXQ1\Q>!46k$SBY!zP~!zP5!$&?'=LO3SBZ!#b3&B[!zaK\!za3!&m-$!}2$]O2SB^!zn7_!$,G4T!#NM0SB`!zscq!v$I!uz,N!1>U1SBa!u}Kb!{+'t!y}%f!%}b$!xC&c!uz7d!$+v4TO3SBe!{>EQO2SBf!w+&g!{A,f!tC,O2SBhe!zQ&8S!{?7nO3SBiQ!{=;!sE$j!{=,j!{=6o!{=%qQBM!$k,&!'_53fO1O2SBk!sD$!%mk$!&%'$!sP4g!sP%lQ!1NN'!$fO%?!|B,BkO2SBm!uh'k!sR,SBn!#UW%!#i01!$uf~!$uf~!$uf~!$ufQ!#34$!'Q{+B!%_/~!%_/9RQ=@!$uVr!&hA5g!zK&hO!+,z-fSfZf[p+045p+049p!&9q&YO=SBp!#4h0q!#4h'!$6~KC!#za,Br!sE&!s/9!#wm&SBs!#Iw$SBt!{G+!'b7f!$1'D!$0dD!$0ED!z}FC!#7gN;s!1[N4SBuO!$,[~!$,[>;cQ1[f9Q;gO2SBv!+@+$;iO2SBwQA9QA:!#5^'f6f7O2SBx!#4{+!{Ae!s+$!$+1W!{l=p!2]Z&Xp!1\u%!{p%XO?SBy!#:V2!#7E$RO2SBzQ=CQBkO1SB{!-Be$!#:q2AO2SB!&'S$SB}O2SB~!#82&|!#82,C0O2!#:t'O!#:t6pO3SC1!#:t;!sE$2!#:t'C2!#:t5q!#:t$sQBL!%zl+e!xI$!#:^+p+05fQ3u!#:H:!sZ$!#=1&!sg%!sS+SC!%gA&!#xa,gp+05S!#xa~!#xa8!&CB%!#I'JSC4Q!#xY%\Q>L!#H}3SC5!uF-O!#xZ3!v''1RO2!&1d%!0RU'!y'3`O2SC6!sQ$!#@s'C6!w;/!xz+h!xz7rO3SC7!xz<!sE$8!xz,8!xz6s!xz%uQBK!xI$[QBXQBYO2SC!$e&$\Q7M!&BV$C:Q1HQ2fg03W[SC;!tC+1QQ7NO1SC<!+Am%UO3SC=O2!xM_!&<<<@!+Y9/!sM9B[QBa!x[G>!{],@sO2!uw$^QBc!xc3?!&AZ0!1^A3?[QC:QC!,B2&!uf3!%0=O=LQ3JQ=N!$At'!u99QC:!%,L0SC@g03X[SCA!wb+7NQ25Q!#K3~!#K35BZ!'HS$CB!#S6USCC!#K31QB]!#905!#K1+CDQ!#Jt0!wK&6ig03YjSCE!+E[&!,v_%!%94,cO2SCF!,Ff+CEQ3mQ1\g03ZDSCG!s`+!sX'7Q!,vck!%<4$!,vXDCF!,Fu2SC!$}q$!}V%N!,ur-1bQ7NQ4WO2SCIO2O2SCJf^f1g03ZfSCK!s[-yQ1<f1O2SCLO2SCMQ1hQCLQCIO2SCN!{s%!s<+!s~%1c!#p$%COg03[MSCPQCMQCN!sO4Cf0!x>$>Q1cO1SCQO2SCRO2g03\6SCSQCMO1Q6m!#?;&h!sY0!#hE$CQCSQ1h!,}E$O1i2J1y!sH$J!sN%SCT!u#$L!,R#%!u>%UQCIQCRg03\TSCVQ!#@M41b!t;0!s19!2tQ%!t%%g03]!#N7%g03]]Q1b!td&4O2i2K1m!s]$Ki2L1n!s1$LSCWQ7NQ7N!tk&7NO2Q4WQCQg03^ASCX!z1&!t5&m!z7$!tZ86n!sj&3mf0O!,Hd&>SCY!zJ-SCZOBO<O6f0O4QCO!s~&!z`3!+;3E!$ihUBZQ!&j#L;qQ4CQCB!~u'!#7tC!$-dB!&iI/C[!tLG@!22j&!%NxJ!wp'!#=\$bf0!#WE$C\!$jf$h!%O1$C\!|1+!sQ%!+<l%C]!&zP$=QO!&Yg9!}E&3O2SC^!#9a'!2tl$2128i2M3Hx!~f%MSC_!xs&!-%&%O8!$'K&Bh!}m$!#=B%Q!#==0BgO1g03^fSC`Q5vQ8R!u<$O1SCa!#=O%!#?\%!#?9/8SO4!#?d4tO3SCb!#?d;!sE$c!#?d+c!#?d5u!#?d$yQBJ!#?d%!#AY$7!'VB'p,1SQAv!#AG'SC!%4I$\Q2?!s>$SCe!ua87@O1SCf!#?x-g!#?x{]!{&E4q!#`5I!$6n$!uQ%h!#OW1!#@`Fi!ze&3YQ@b!zE%4!&aK+!vi-!#@o0j!&a&'1h!#@j5eQCg!#@jf4nQ3JQCh!#;:Ce!#@j2kQ!#@e-!,9n$!#gqj!2>ND!s+$7SCl!#g6+!2>E0!#?r&mQ!#nYz!2=cD!ts'n!#Aw&cQ!2=\0!ts'oQ!#mu0Q!#?6/@!#?62@!#?6%p!}8%qp+03>f1Q!#?4+@!#<j%r!#?&&pO2SC!#Gw%!s<+!sr%!#?&+tQCPQCrQCs!sJ3!#>m$uO2QCSQCr!#>h?!#>C'CUQCpQCuQ!#>3^CWQ7@Q7@!#=L&@O2SCv!#=O$Q!#<Q0!+N&&!#<Q~!#<Q+4o!#<QS4t!#<QK!#;|H<p!#;|^4p!#;r/4p!#;r/!#;i'8!#;i;C^p,1S!#;Z+!s+$MSCw!#;S:!#Sz-B!4uF$SCxO!#v&,!#5f,!tS$!#9C8CxO1Q!#;y$Av!&VC%SCy!#;y=Aw!#;y6xO3SCz!#;y;!sE${!#;y+{!#;y5y!#;y$|QBI!#nQ%!#n9'!#n<-B!&FC'O2SC!3_l/\!$+J-2SC}!ui3hQ1Qf0!uh+!%]j+!um%~!um-!w7$?!#V8&!#nu-!t-+D!&^_%D1!w%&}!#@%8kO!/AV'!#=H&D2O2!#h:T8Q:>!#h:&D!'7949!#hY,D!'4R&!s/,3!s/4!sJ~!sJ&:5Q:J!t`&5!sU=5!s/4!sJ~!sJE!vq,LQ!+/=+D6!sE6!$xN+GO!$yt1!tnc6!sJE!tX68Q!,Fw$!u&&7!sk=7!s/4!sJ~!#od+!s$~!s$FSD8!#q%o!+Rt~!+RtN!#rY~!#rY,!'7dD!#{D~!#{D'!+NcP!#dw9!,@-A=\!#t@0D9O7SD:!#|,2!#tU~!#tU?<GQ<HQ!+N[$!,5W,:!${;$D;!+sJ&D<Q!,5Z,6Q=?!/vf+D=Q!,5S&<O!s;+!'gF&;;!'9F&1bf8QA2O2!,4W$SD?!sI'>f>!sI+>!,8/$;!sI%@!'1$+<!'1$$DA!sS1JO2!+NL$SDBQ!'ht$=O2SD!3&}&=!#cK$DDQ1df?!&U8%SDEQ2D!#A6-f>f?O2SDF!#A4'DF!#=<-G!#O|2!s+q!#wp~!#wp5f<!$$`'!#wx23!$$t5Xp+05YOGSDH!#M,/?[QC}QD2!#RXf!$,:$7!#flD}!#RX1DI!#RX-Bk!#ha'!$&gF!$%r~!$%r~!$%rLD9O!$%:~!$%:ABvQ!$$~1Bx!|e/J!$$}~12GQ!$#~0!#o`'Q!#o[,!,6@'!tp$!#ID&!tr,K!#oe4Q!#o`8!s95!#ojh!{|EDK!#oj3DL!#WZ+Bl!#WZ1Bl!u?$!up&1SDMO2SDNO2!$r@$:!#Wd-!$<X4h!v7%O!#W|$DP!#WB+DOQ!sq%QO2SDR!#LA$!sG2!vy-S!#73$TQCPQDPQDR!sR4!#V{,!s]&1SDUO2SDV!#XL$DP!#XLKDQQDV!#XLbDOQDO!#XL%DOO2QDMQDUQ!#nmMCY!y?8SDW!#Y4,DTg03_FSDXQ1mQ6EO2SDY!#:~$!'lF$D!$GX&6!5y,$!s1$F!|Z1SD!#;#'!sY$\Q3:g03_nSD]!s}%!#V'$0000i2N2Ha!tq$NSD^Q!sS$!t1'!$tB0NSD_Q!tg%2lO2SD`Q!t\+!s7%a!t_&3q!t_3b!t#&!tO%2l!tO,!tI'c!tI0!sh0!sF$d!x#0!#L11<f!,k~$De!#M[$BsO3SD!+-g9X!'^42SO4SDg!#]4w!#i5&<!tl$h!#]BT!sg$Dh!+7Y$Di!#]P5@!te[<=!$;B+0!v8$q!&pd$Dj!tp+!t3^!#=p$!+q,'!#GyB!#_QH!vo+Dj!%6U'O7O8O8SDk!#;-TSDlQ!~n0!#tv'f3O2SDm!#`%/Dm!#4s-nO!$3e'f4!%3M%!'ko%1R!%CH$[Q1\f3!+Is$hf4Q>A!#Dz2SDo!#;-@SDpf!,3Q&nO!+HY,!#up%7O2SDq!#Cj+!'9I+_O7SDr!#8l$i2O7__sat3!v5%Oi2P!s7&!v@%Pi2Q!s7&5!s7$Qi2R!s7&6!s7$!#l,$M!#b27BzQ!$=8'[Q!$<r/!vN,!4T=-!#^+:}O1Q!#_0/!#aw3z!#aw6{O3SDt!#aw;!sE$u!#aw'Du!#aw5|eQ?[QB0QBH!#vr/D!xA'!#`N$mO2SDv!#an1!#>z&!sC$w!uP8D0!#`V5xO!#`VE!#Vr~!#Vr~!#Vr~!#Vr~!#Vr~!#Vr_!#6kE!+=l+Dy!#WGAn!#|01SDzO!#WD~!#WDZD<QD=QD>QD?QD@QDBQDCQ!#Tu1DG!#Tl/!}=${!#Tg~!#TgWQ!#SL4DwQDx!#SLf!$;:%I!#JNCw!#SL2|!#SL-D0!#Ey+N!$^R~!$^R~!$^R~!$^RGDy!|Li!wD3!$]}A!+G@sQ!$]80!#YL~!#YL~!#YLn!#G|E=\Q7!$\@3D}!#6K~!#6K?!#Z+7D!&bf,!#Z%~!#Z%5!#WF-C|!#WF1C|!#VF%~!#W97DS!#Vy$E0!#V+,S!sY%E1O2SE!#Bt%!sG2!ub+O2O2SE3QCPQE0QE2!sO3DUO2SE4!#Va$E0!#VaKE1QE4!#VacSQDS!#Va&S!#Va'!#Uv/E3QDYQD[QD^QD_QD`QDbQDcQ!#R}1!#RY,!#R7xDi!#R%Zi!|,$!#Q~4!#N}WE5!w21!y<%n!#Nt0n!xn1Q!#N1CE6Q!#MO&!s+$O!s+$P!s+$Q!s+$!#L{>!$0/-Ds!#J\+!+Os%E7!#J\,!#JL:s!$,=+!#Q&,O1SE8!#M3>}!#M36~O3SE9!#M3;!sE$:!#M3'E:!#M34B0!#M3$3QBG!#M30v!#M3-8eO2SE;!#M31m!s>&<!u`9v!#M-4E=!#M-~!#M-~!#M-~!#M-~!#M-~!#M-~!#M-K!+Sc'E>!sVA>f!#M-2E?!#CT2!#=a~!#=a?!#M-S{!#M--!}=%@!#M-~!#M-jE<QE!$frg4!xm$>e!#M-BE<!#M-1EA!#M-/v!#M-~!#M-~!#M-~!#M-RE>!|Li!wD3!#M-Ax!#M-~!#M-~!#M-~!#M-~!#M-9n!#M-5EB!#6K~!#6K?!#M-7!$$7%mO2!#M6~!#M6K!$K8%mO2SEC!#MA1EC!#Lf%DO!#}T9DO!sa&E!#ML%F!#LZ+EE!sd&GO2SEH!#ML%!sG1!#ML1IQCPQEFQEH!sO3!#ML$J!#ML%F!#MLLGQEJ!#MLbEEQEE!#ML%EE!#ML9I!#ML~!#MLL!#wt'4IO3SEK!#MZYEK!#MZoL!w@1!yU+m!yU&M!#Me/EM!#MeSN!#MejE7!#Me-!#@_$O!#K6,!#K'9E7!#Me'8e!+xm$1SEP!#M`=B1!#M`5B2O3SEQ!#M`:!sE%R!#M`+R!#M`53!#M`$6QBF!#M`/E;!#M`-1`O2SES!#M`0!%Z#$2SET!u[9;!#M`5U!#M`~!#M`~!#M`~!#M`~!#M`~!#M`~!#M`J!+$d+EV!#M`Ar!#M`3W!#D-2!#>;~!#>;?!#M`RE@!#M`-!}=%X!#M`~!#M`kTQEU!#M`f>e!x=$1!#M`CT!#M`2Y!#M`-E;!#M`~!#M`~!#M`~!#M`SV!|Li!wD3!#M`@!+2`u!#M`~!#M`~!#M`~!#M`C>f!#M`6Z!#6K~!#6K?!#M`=8e!#M`~!#M`S!#D`$[!#M`2[!#Lz%\!#M`=!sa%]!#M`%^!#Ln,]!sd&_O2SE`!#E_%!sG1!#M`1aQCPQE^QE`!sO3!#M`$b!#M`%^!#M`L_QEb!#M`c]QE]!#M`&]!#M`9a!#M`~!#M`U>eO3SEc!#M`Zc!#M`o!u{1!#M`-!yU%e!#M`0e!#M`Sf!#M`kO!#M`-!#@_$!62I-!#K':O!#tG+`!+Mn$1SEh!#M`>4!#M`65O3SE!%ls;!sE%!%ls+E!%ls5B6!#M`$9QBE!#M`0S!#M`-2iO2SEk!#tB1`!s>&l!u[9S!#M`5m!#M`~!#M`~!#M`~!#M`~!#M`~!#M`~!#M`K!+<,'En!#HIA~!#M`3!%oo3!#>;~!#>;?!#M`SX!#M`-!}=%p!#M`~!#M`klQEm!#tBg1Q!'0i-!#M`<l!#M`2q!#M`/S!#M`~!#M`~!#M`~!#M`Sn!|Li!wD3!#M`A|!#M`~!#M`~!#M`~!#M`~!#M`9r!#M`6r!#6K~!#6K?!#tB>`!#M`~!#M`S!#D`$s!#M`2s!#Lz%t!#M`=!sa%u!#M`%v!#Ln,u!sd&wO2SEx!#E_%!sG1!#M`1yQCPQEvQEx!sO3!#M`$z!#M`%v!#M`LwQEz!#M`cuQEu!#M`&u!#M`9y!#tB~!#tBV1O3SE{!#M`Z{!#M`o|!w@1!#tB-!yU$}!#M`0}!#M`S~!#M`k!&:h,!+O\%F0!#M`-!#K'9g!#M`'2i!%2}$1SF1!#M`>7!#M`68O3SF2!#M`;!sE$3!#M`'F3!#M`59!#M`$<QBD!#M`0k!#M`-6kO2SF4!#M`0!&N'$2SF5!u[9!%J\5F6!#M`~!#M`~!#M`~!#M`~!#M`~!#M`~!#M`K!+SG'F!#4_A?;!#M`2F!#D+1!s$1!#M`~!#M`dp!#M`-!}=%9!#M`~!#M`jF5QF6!$i+gTQ3J!0GJEF5!#M`1F:!#M`/k!#M`~!#M`~!#M`~!#M`RF7!|Li!wD3!#M`@!+]Cu!#M`~!#M`~!#M`~!#M`D~!#M`5F;!#6K~!#6K?!#M`=2i!#M`~!#M`S!#D`$<!#M`1F<!#Lz$F=!#M`=!sa%>!#M`$F?!#Ln+F>!sd&@O2SF!8d3%!sG2!#M`0FBQCPQF?QFA!sO3DUO2SFC!#M`$F?!#M`KF@QFC!#M`bF>QF>!#M`%F>!#M`8FB!#M`~!#M`U7TO3SFD!#M`YFD!#M`nF!,l81!#M`,!yU%F!#M`/FF!#M`RFG!#M`jF!%5A,!+fv%F!8:4-!#K'9F!%oz+6!#rO$O1SFI!#M`>:!#M`6;O3SFJ!#M`;!sE$K!#M`+K!#M`5<!#M`$?QBC!#M`/F4!#M`/}O2SF!8+]/\!&t,%2SFM!u[94!#M`5N!#M`~!#M`~!#M`~!#M`~!#M`~!#M`~!#M`J!+ja+FO!#M`AG!#M`3!+[s3!#>;~!#>;?!#M`RF9!#M`/!}=$Q!#M`~!#M`kMQFN!#M`f6rQ3JQ70!#M`CM!#M`2R!#M`-F4!#M`~!#M`~!#M`~!#M`SO!|Li!wD3!#M`AE!#M`~!#M`~!#M`~!#M`~!#M`8?;!#M`6S!#6K~!#6K?!#M`=6k!#M`~!#M`S!#D`$T!#M`2T!#Lz%U!#M`=!sa%V!#M`%W!#Ln,V!sd&XO2SFY!#E_%!sG1!#M`1ZQCPQFWQFY!sO3!#M`$[!#M`%W!#M`LXQF[!#M`cVQFV!#M`&V!#M`9Z!#M`~!#M`U6rO3SF\!#M`Z\!#M`o]!w@1!#M`,!yU%^!#M`0^!#M`S_!#M`kH!#M`/}O2SF!7do-!#K':H!#M`+}!'WJ$1SF!&VA>B=!#M`6>O3SF!&VA;!sE%!&VA+F!&VA5B?!#M`$BQ!'^d$!uP,LO2QBn!#MM+!1^I%Fd!uH9L!#MM5e!#MM~!#MM~!#MM~!#MM~!#MM~!#MM~!#MMK!,%h'FfQBuO7SFg!#CI2!#=V~!#=V?!#L{SQ!#L{-!':2/!#DKS!#>Iz!#Lx5dQFe!#sZg0Q3!&qtFFd!#Lx2h!#Lx/L!#Lx~!#Lx~!#Lx~!#LxSf!|Ii!wD3!#LxAQ!#Lx~!#Lx~!#Lx~!#Lx~!#Lx9G!#Lx6i!#6H~!#6H?!#Lx>}!#Lx~!#LxT}O2SFj!#Lx2j!#L:%k!#Lx>!sa$l!#Lx%m!#L-,l!sd&nO2SF!90z%!sG2!#Lx1pQCPQFmQFo!sO3!#Lx$q!#Lx%m!#LxLnQFq!#LxclQFl!#Lx&l!#Lx9p!#sZ~!#sZV0O3SFr!#LxZr!#Lxos!w@1!#Lx-!yU$t!#Lx0t!#LxSu!#Lxk`O2QC!6fB%!#JC:`!$hc+c!,N2$1SFv!#Le>@!#Le6AO3SFw!#Le;!sE$x!#Le+x!#Le5Be!+&m?O4g03`RSFy!t1/2hQ3b!t4%O2SFzQAlQ2hQFzQAn!s/'p!s/'r!s/'t!s/'x!s/'{!s/'~!s/&B2!s/'5!s/'8!s/';!s/'>!s/'AQ2mQFz!&]}>SF{O3SF|O4SF}eQF}g03a[SF~p,2fxQ1rg03bgSG!%xU$!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%=92O1SG1O1SG!s0$3O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$/SG4Q2hQ!,q9%!s/$2o!s/~!s/~!s/~!s/=mQ2f!'&6jSG5Q2hQ1?Q?qO1Q3kQ?q!1lw$G6!s?6=O2SG7!s?6`O2SG8!s?6mO2SG9!s?6pO2SG:!s?6sO2SG;!s?6vO2SG<!s?6yO2SG=!s?593O2SG>!s?6JO2Q2m!s<'O1SG?!v<9@Q?sQAdQF|p+05j!sq$!+D2ig!+D2-!+T\,i!s1,!+G2+!+DS,!+D=5!+D2%b!+D2FSGAQ7f!+D3$Q2!4Dv%5hQ2Zg03d;SGBQ8FQ2[O1SGCQ2hQ?qQ7l!#lD$!s4,!&nK'GD!s<&?l!sE-vO1SGE!s7-wO1SGF!s7&8~!s@,23O1SGG!s7-4O1SGH!sQ'5!s/'Q!s/'Z!s/&9J!s/'!t7'9!s\'9!sv'8E!,XA&Q8dQ1ng03eDSGIQ1y!-x7$2O2SG!so'8=!sf'0!uK'n!tM37lQ7w!v%/7x!s40y!s40z!s40{!s40|!s40}!s40~!s4/80!s401!s402!s403!xp%!{;$3!s$ISGK!sA=LQ2hg03fLSGMg03gRSGN!+B^&!xq%g03hXSGOQ93!-w2$4Q2hQGMQGNQ!1zs'8@Q8;!wP$cO1SGP!sM2AQ6!$gt+!sq&l!sq@9D!si42i!si21c!siA?!si41`!si+93!sa?:!sa48e!v/-i`SGQQ!s%$g03jhSGR!zH4Q!zC&m!#aU%!#jf+GJO2!sc$!s[1sO!/gj$!s>3vO!-nI$!sl$!sB2yO!-[L$!v#A5!v#5!&ye'QGP!x@?{!sa5!u>%!sf+8!$Xj$!,ZE$G!#>?&S!,bb&!s}9Z!s}5R!sx0~!sfAH!sf2QQ7M!sE$!,d,+mQGM!|3GSGTQG!|q$AUQ!+\}'!+\l'!+\['!+\J'!+\9'!+\$'!+[o'!+[^'!+[M'!+[<'!+[''!+Zr'AbQ!+Z{11tQ@F!uN%!s=0!v6&!sB8u!s=9v!s=9w!s=822!s=93!s=94!s=95!s=87U!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9!wR97!w697!w697!w697x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=880!s=9!zB98!yU98!yU&!+b~>!s$ISGU!sC=!tE$kQ8N!s/'S!s/'O!s/'h!sA3Aw!s/'z!s/'}!s/&B1!s/'4!s/'7!s/':!s/'=!s/'@Q2mQAk!#3n8SGV!s/'W!tv%!#o7$AkO2SGXQ!+XA$!to%8SO4SGYQ2hQ!s@3N!vy%!s=3OO4SGZ!s@4N!sq$!s=7OO!#5l$XO1SG[!v_-GV!tj&!s%%?qQ1CO2SG\!2W9$G]Q?qO2SG^Q3dQ!s4$!s/$\Q6nQ3d!sV%!2#C$O4Q1wO4SG_Q9J!tT&!s\A`Q1cO4!'nw$!#=%'!sYC2C!sY'8y!sYK?!sY+v!sYK<!sY+s!uBKR!ux&Q8p!t4KH!sY+m!sYH5!uu/`!sYKl!sY+=!sYK!vP,;O!yP%^!{N7SG`O3O9SGaQ?YQ3TQ3bg03l0SGbQ3<!-,z$2SGc!t4$!s9+Q!sU$O4SGdO2Q1HQGcg03m9SGeQ1rQG0QG4Q3UQG5QG@g03n:SGfQ2X!#Nl%!4P^$GAO2QF|O5Q!-/3&8QGdO3dQ3Vg03oFSGgQ16f0O1Q1!33<$1!,}l$6f2O1f1f0!-8P'6yf3f2O2!s/%1O2O3SGh!#}h$!sI,!,g/$!s/$0O2!sc&6f3O1f!7pK,SGiQGh!sB&4O1!t$$!11\+od!3&4%3f0n20!#{t&12!s-%0i2S2b!#~A$Si2T2b!-JN$T!s+$LSGjQ!uM4GipB112S!s+$T!s+$LSGkf0Q1<Q2YQ1QQ2!~V$!$+P&2X!w=%!uM$!sK%!uO$Q1<QGlO2O3dO4i2U1!$?:$USGmf4f3!u/&L!2O5+1[g040HSGn!+p[%k!+p[th!s6'!#~[$!#SD'j!s1,!+pf+!#Sp,!#SZ5!#SO%cO!+p[SGog041MSGpQGaO1SGq!yT%[Q2!'jf&!:Q{$42QSGrg043YQ?sg044aO2SGsQG!,@t$2oO3SGtQ!-38&!yk%SGu!-3D%!5hF%SG!'t|-0!w/%5dSGw!$%\%iQGoQGaO4!2SM4!5jr%5!5jr$SGx!sC'f0Q!--m$!uD$6hSGy!uD&zO2O1g047jSG{QGo!se$g0491SG|!sJ&}O3!sw$!$+m$!$,|%2!2s]-1[Q!xw+l!xwui!xw/!+vI,k!s1,i!y@7!y&6!xw&d!xwV~Q!xj0!x9+!x0+!9'o5!v8$!x$'jQG~!x$:l!x$&!9-+&!w}3~Q!wp%QG{QG~!ss&!w^9!2YiI!3SH%5!3SH$SH0!2YlZ!3SK'5fp+05!3SKB5!3SKD60!|$$H1O3SH2!vm/!u^%!ub+!2Yr1!zF1n!zFuk!zF/!#44,m!zQ75!zQ-h!z\4!zF&f!zFUH3!zF=H1!z=>lQH3!z=/H0!y~4H3!y~-H3!s\%!y~4!w,0o!w,ul!w,/!~B-n!s1,l!wN7!w86!w,&g!w,V4QGqf1!w,5!zd+1!~MBmQH4!~M:!5q0%5m!~M11!wM'4!wM/4!sP%!wM2!~EI6!3W|%6!:g{%H!2e3Z6!3X#'5j!u8$!~EC!3X#D64!~E%6O!2e6L!z5'61!z5un!z5/!~1,40!z@75!z@-k!zK4!z5&i!z5TQGqf3!z251If6!vK%7Q!vN3!z2/60!v=&2!v=uo!v=/!v#,4!s<,3o!v^7!vH6!v=&j!}LV8!#4p/!|I,4!|I'8!|I/8!v2%!|I3!v|57!v|%9!zX&5!~9A61!w,&3!w,t60!w,/!vo,42!s1,0!wN7!w86!w,&k!w,V:!#4g86!5v8%61!#4g05!wD':!wD/:!sP%!wD0!#4eI!3_A%6!3_A$SH;!#4eZ!3_D'5n!u6$!#4eA63!#4eD!3_DOf0!z%39!z%%<!st&!z8&=!z+>4!z+&6!z+u3!z+-6!yy-5!s1,3!sG,!sR-!zB-o!z+0n!z+V>!~30;!ym+8!ym'>!ym/>!v2%!ym1!vN/5!vN&7!vNu4!vN/!v8,46!s1,4!vo7!vY6!vN&o!vNV?!}T:!5yH%65!}T19!ve'?!ve/?!sP%!ve-!}RJ!3dE%6!3dE$SH@!}R[!3dH'62!u4$!}RC!3dHD6<!}RR!yJ+7!yJ&9!yJu6!yJ/!|g-8!yU76!yU-3!y`4!yJ%61!yJT!|o0@!y0+<Q!-ae,6:!uru7!ur/!|3-9!s1,7!v;7!u}6!ur&2!|>VA!{^/Ap!zz$!{^/3Tp-0!{O5!5|X%6!5|X$SHB!vV+=!zS$[O1SHCg04:4SHDQ!s%R!t$%C<g04;6SHEQ25!+{A$HFO3QCfQ!s9&!0n~%68O1!$ap/3Q!-u4$!'x$368O1O2SHG!+Ed%QH!'{m,~O2SHH!t/=m!t&0HG!tA-!so0GSO2SHI!so<!$$H%!so/m!t[4cO2SHJ!t[=`!sj3!&LR$!sj-g04<3SHKQ!s%%1dQ!/0w+RQ1pg04<PSHLQ1yp+04:!$}V'!$$^+!/#l2HM!;C?,!up$SHNO2!t#2Q!sz+8!szEO2!tk5!{w$!tV@O!tV'mO2SHPO2!sh65!sh@Q!sh&8eO2SH!0[k%!sl64!sl@S!tV'`O2SHT!#6L%!w{;!-JJ$!xg0`!xg3!~$%!yl%!sn;!,fS$!sn/!%\{$!xk1=XSHU!sv,!tx'!yo$V!tv@!/8\$!t-/!%7I$!tv/!t%0!-$;$!zk=c!sv4}!sv@!8[o%<O2SHW!sb%SH!4V>$O3SHYO2Q1Hp-0QHY!#7_&!#4/1!#7_';!#7_t8!#7_-!#7I+4:!s1,8!#8$6!#7j5!uj-!#7_RZQGC!#7_'Zp+069QGT!#C~+3g04>5SH[!#7f7!5-%%6!5-%$SH\!v]+>!v]0<!v]u9!v]/!#>#,;!s1,9!v~7!vh6!v]&4!v]V]!v]/]!v%%!v]-p-0f0i2V1PpB012Vf1!z#'!vH/HCQ!#:{X:QC<Q!#:k99!#:k2SH^!#:n;9!#7'$_!#;e%`O1Q!#:a99!#:a'SHa!}B,!18H,O1SHbQ!#:W99!#:W'SHc!se0!',|$HdQ!#:M99!#:M'SHe!s`/!&_|%Hf!~f0!#:N;!#9M+;!#:IFgQ!#:9?9!sjGh!#:<:7!s]@iQ!#:1&HOQ!#9R-HQQ!#8s&SHj!vL<!#8v$SHk!w-0!&<h$Hl!#8|44!xs%m!sw<!#9#$SHn!sw/!%o#%Ho!#7,74O1Q!#8u$SHp!t#=}!sH%q!t#/!%IF%Hr!t#<!8ll%Hs!yG=c!sH%t!t#0!$|`$Hu!u$=!3%{$Hv!~#+SHwf0O6QHw!3JG&!|U7:!v`%x!,;}$1C!#6/4>!#6/%<!#6/%y!~e+@!~e]<!~e>;!~e5z!+e/&!~A:;!~A-{!#G'=;!ud%|!~Y1}!~Y;;!~Y-~!wV,|!~Y'I0!~Y;;!~Y,I1!s`/!~Y&I2!~YS=!}mFI3!~Y%Hg!}u;9!se@4Q!#E$98!s]@5!~I1i!~I,I6!v<<!~I&I7!vv0!~I%I8!~I56!x%$I9!sw<!~I&I:!sw/!~I&I;!|G86!~I,I<!t#=!~I%I=!t#/!~I&I>!t#<!~I&I?!y7=!~I%I@!t#0!~I%IA!u$=!~I%IB!#=J+B012?f0QHxQ=CQHx!0Q\$!~$3!7eD%6!7eD$SIC!~$+?!~$];!~$>:!~$4IDQ1Q!to$!~%;:!~%,IE!v7,x!}i0IF!}i;:!}i,IG!se0!}i&H!}i;:!}i-I!s`/!}i'J!}iS<!}iGK!}i&M!}i+I5!#<4+i!|i1O!|i-L!u<<!|i'M!uv0!|i&N!|i55!|i%O!sw<!|i'P!sw/!|i'Q!zg85!|i-R!t#=!|i&S!t#/!|i'T!t#<!|i'U!x7=!|i&V!t#0!|i&W!u$=!|i&X!#[M+GjQ!$;B'\QH!,?}%Q2[O!$;:1\!$;:'HCO!$;:$!$;5%IY!#lW&J!sP$[Q!;yC%<!sm$dO3QHCO3SIZQ:0Q1=QHCQ1=!}v5!5P6%6!5P6$SI[!}v+Bf0!}uZ>!}u'SI\!vj6=!}x/SI]!#R',!#<I1=!sH%^!~8&SI_!su;mO2SI`!sp-I!%fF,SIaO1!~;$SIb!sh:8eO2SIc!sh2!s}$dO1!~>$SIe!tM;`O2SIf!sc1!sx%gO1!~AS?!~AE!~>%I3!#=%:;!sb@!#<~8:!#3Y?h!#3;/I4!#3;%SIi!#7&$j!v9:2iO2SIk!vv2!vN$lO!#ZJ58!#ZJ$SIm!sw:6kO2SIn!sw1!t4%oO!#XS88!#3>%SIp!t&%q!t&;}O2SIr!t&1!t?%s!t&>3qO2SIt!t&%u!y:;cO2SIv!t&2!t?$w!u-?WO2SIx!t&%y!#=2-If1Q2\f0!#=+6!6_i%6!6_i$SIz!~4+AQ2\!~5Z=!~5,{!u[6<!~51|!~5=<!sH%}!~5+~!su;mO2SJ0!vR/!&fq,SJ1!~5'J2!sh:!};$J3!sh2!s}$4!~5'J5!tM;`O2SJ6!sc1!sx%7!~5U>!~5LK!#=M+h!}d+I4!}815!}8'J8!y3$J9!u<:!|&$J:!uy2!uQ$;!}877!}8&J<!sw:!{w$J=!sw1!t4%>!{0:7!}8'J?!t&%@!t&;}O2SJA!t&1!t?%B!t&>!}8$J!8Q}$JD!x=;cO2SJE!t&2!t?$F!u-?WO2SJG!t&%!7ps$!#aE$TSJI!#zeFB!}C&@!sb$!#zbZA!#zb':p+06?!#zbB?!#zbDDf!|T$J!#zeHfBQJI!u]>!8&M%6!8&M$SJK!#3z'CQ!;~k+JL!utX!8&d'69p+06>O2O<SJ!5zH$!;~r9CO5SJN!v;,1IfC!/^\$JO!vE,>O1O1SJ!7e\%!sP/!yD$Q!/^`$JR!v`01IfE!vZ%S!vi&!9\p$JT!vi1SJUO2SJV!vo1QIyQ?!v_'!#BO-Q2\Q!#82'!vCV?!sd$!vD$8p+06=O2SJWO<SJX!vG?BO5SJY!uu0B!vG&Z!vG,=!vG%[!vG2B!vG&\!vG&]!vG3!y{&^!vG&B!s5%_!z25SJ!tA$aO2f0Q?[QJXQJag04>nSJb!4WDW!v2&ug04@?SJcQ!s%4g04AXSJd!uW$g04C1SJ!5+H%6=O1g04DLSJfO2SJgO2SJh!#zv$Ji!#z5$Jj!#3[%kg04EdSJlp!#{\'JmQ2L!#=_,1KQ2NO1SJnO2SJoO2SJpQ2Lg04G<SJq!sP/!sy$rQ!sP%sO2SJtQ2LQ!sK02lO2SJu!sK&vO2SJwQIvQ7@QIwQIx!sW5<O2SJx!sW$Q!voaqQJtQIr!t:$sQItQJv!sxbmQJpQIn!sx$oQIpQJs!sxbjQJmQIk!sx$l!u}-Jo!t#beQJkQIf!t#$gQIiQ!xc+!t#bbQJjQIc!t#$d!94B%!sxa_QJiQI`!sx$aQGSQGS!sxb\QJhQI]!sx$^Q1~Q1~g04G\SJy!s}]p+06>p+06=QJfQ7Np+067!%|n+!,Y]>!%jg>BZQ4AQ!-Cm'!%jM@Q1!0%e&C\QC\O3pB1126!,xv,!0}H1Jz!&$EJ!&,v[!2W%'!sSD!3Mi-O!0$?F!-d#%1!;IK&!&%K0!sO,J!:ep$QJ!:eq&eSJ{OBQCv!#WY%1bQ1aQJhO1SJ!+q,-J}O2!sI,!#Iv'J|O2O2!-At&!#M2+!--''hf0Q1f!#;r'?SJ~!&&h/!,Z<U!%q^?TQ3!+y}&;!+y}%K!&Rm&SK1!%{`B!3Roj!tB+!+yK$!%r9FSK2!v2&1\Q4UQ43O2SK3Q3[Q!1j3,;!1do%!#<Y%!%qt1SK4f0!/:m26?!,<z$op+060O4SK5!{`/QJ|g04HmSK6!}j&gO2SK7O6!x^'pQ1~!#`6&K8OHQCv!x`&J}Q!|v+!#Hi'>!#OO&K9!,qA$!y\,K:!#hV&!yI8!sn$!s\$QK:!s]/;O!04^0!#3L]!%w/$3LQ4IO3Q4A!s7&!s=+7SO3SK<!s-&=!#3sGSK>!u~/f0!%;]$!u,%1!sG$?!+|l&!#I>$SK@!wJ2Q!w8$1aQJiO1SKAg04JPSKBQ!#@2&KCO6!w=:!#T?3>!vU%D!vb/E!sN/f0O2SKF!wTF!s]0QK:O2SKG!wU5!~%B!wX?=\!wM,3L!s/&;q!wH&H!9R=I!|S'I!t\&!v<-f!$lD$K!+c3/!wl$bf!#X1-KKO2!wx'!|^'L!w~/!u~+O2SKM!x/8KAQ!wo1J~!#5t9!#77$K:!#77$K:!#5}0KN!#5}a!#5Bg!#:rDK<!#:rGK<!#5l[!-%a&!#5a'!#;9%bf2!x&/!-yC%KP!#5yCQQ!#5W3!x&1!#5M'GS!#5M'R!#5M-1bQKA!tK/S!z01!#5]'8eO2SKTQ!#5N3!}x/KTQ!#57,!}@=T!tF$;!tF/U!#5nu>e!#5n-K=!}>&V!#5`IW!v%/f0!uy$QK!9P$'SKXQ!#5R9!wE'1aQJjO1SKYQKBQ!#NY&KZ!|d+!w52KD!#9e%[Q!#5$3!w-0[Q!#4h,!w-=[!#5H0;O2SK\!#5Hpn!#5H5KH!w0&]!#5HQ!0IQ$!v//J!#9v$!#5:%QKK!yJ/_!#5;4`Q!#4|AKYQ!wF1!#5+'J}QKN!#58@;!}P&;!#581a!#58~!#58m=!#58H=!#58[!-:&&!#583QKP!x$/!;:]$QKc!#59Cd!#59B!x?'!#Ch+c!#5A'e!#5A2Y!tS/f!z%0!#Cx,`O2SKg!#5A4!}d/Kg!#5A4!}Y0gQ!#5&,!}Y=g!tf$U!tf/h!#5amL!#5V,V!}L&i!#5VIj!v>/f!9rU$Q!tl%!#5V$k!#5VB!wb'1aQJkO1SKlQKBQ!#]1&Km!}>,!wR1KD!#9f%n!#5^4!wK0n!#5^4!wK0nQ!#5F,!wK=n!#5~0UO2SKo!#5~o>f!#5~6]!wX&p!#5~Qq!t\&!#5~-8e!#5~-!2ZF-Kr!#5~4s!#5~JKlQ!wn1!#6-'KS!#6-+J}QKa!#6:@!4kz%KU!#6:1t!#6:~!#6:mV!#6:HV!#6:[u!uy&!#6:5c!x</!:o@$QKv!#6:Cw!#6:J!xS&g04L3SKxp!#kl&;p!#r2&9p+04?p+04=p+04>p+04dp!6V=%5Xp!6%m'p+04XO=!#6w2!-+T-Ky!zz0!#6w+2iO2SKz!#6w5!~}-Kz!#6w4!~r0z!#6w4!~r0zQ!#6`,!~r=z!u-$h!u-/{O!#Ezt7T!#Ez/!,+:$SK|!#7JI!#SE/!0,<%Q!tw%!#7J$~!#7JJ!~G'1aQJmO1SL0QKBQJkQ!#mP-L1!~i,!x41KD!#;~$L2!#7Y5!x,-L2!#7Y4!x,/L2!#7Y4!x,/L2Q!#7A,!x,<L2!#7y0hO2SL3!#7ypr!#7y6p!x/%L4!#7yPL!,1,'!#7y,1`!#7y-r!zI-L6!#7y3L7!#7yRL0Q!x>1!#8%+f!#8%+KS!#8%+J}QKt!#85@h!#4L%h!#850L8!#85~!#85mi!#85Hi!#85ZL9!uy&!#855v!xP/!#YD%L:!#85BL;!#85Q!xg2!1XL&!$9B+L<!zH+f0!sF,9!sF&!|T+!#HA$L<O2Q1pQJo!sD$g04MPSL=!$;;,1O6!#8^1L!#dy-L!#bQ/!#8^,6kO2SL?!#8^5!#4&,L?!#8^5f!sF1U!#3w>?!#8^4!#3w/?Q!#8G,!#3w<?!x1${!uN/@!#8~u6r!#8~/|!#3u%A!#8~HLB!u$,!0;3$kO2Q!tw%1!sG$C!#8~R!yc'1aQJpO1SLDQKBQJmQJoO2SLE!y~+!xU2KD!#>-$LF!#9#5!xN/F!#9#5f!sF1\!xN?F!#9#4!xN0FQ!#8g,!xN=F!#9G0{O2SL!#gdp>~!#9G5L4!xP&!#gdQL!#gd3KJ!#>\$!#9G&L6!zj/J!#9G4K!#9GZLDQ!xf1!#9O+y!#9O,f!#9O+KS!#9O+J}QL8!wO8!#9['{!#9[%{!#9[1L!#9[~!#9[m|!#9[H|!#9[[M!uy&!#9[4L!#t<-L!/cP%LN!#9[CO!#9[Z!x{1Ip!zR-pQ2Lf0!$1m$!#9o$PQ1p!$@1+!#9g&!sC&Q!}\3pQIp!sB&R!s}+f0Q!sP-!#:A%R!#:A$2LQIp!t>,QL=QIpO1O6QJrg04NjSLS!$4\/!yf&!y`3!-6NU!''FD!wi&c!$%%2SLTO3!#<04!#uh-LU!vt-!#<0/}O2SLV!#<04!#73-LV!#<05y!sF1U!#7$>V!#<04!#7$/V!#<04!#7$/VQ!#;q,!#7$<V!un$!1Ki-LWO!#<Pt70!#<P-LA!#6~%X!#<PIY!u$,!#<P$}O2Q!tw%!#<P$Z!#<PZ!|X'1aQJtO1SL[QKBQJpQJsO2SL\!#6p+!x}1KD!#B$%]!#<X4!xv0]!#<X5y!sF1\!xv?]!#<X4!xv0]!#<X4!xv0]QL!#o<EL]!#<x/L@O2SL^O!#<xn?;!#<x6!#o<%L_!#<xQ!2tc$!wW/J!#BV$!#<x'!1EZ-La!#<x4b!#<xbL[Q!y61!#=$'L>!#=$,y!#=$,f!#=$+KS!#=$+J}QLL!wc8!#9[&L!=V0$!}`$!#=4/c!#=4~!#=4l!#Gr,!sS?LA!#=4[!''8&!#=45N!xx/!;w>$QLe!#=4Cf!#=4b!y71I!-mH$!|}%!#=&43q!#=&'gO!#=&4t!sB&h!sk+f0Q!sP-!#=&%h!#=&+t!#=&1t!#=&$uQ!#<}/2l!#<}l=4!#<}BDa!#<u2i!#<u6[!ww/!#p@/!#sX-cO2SLk!#<u5!#7P,Lk!#<u4!#7E/k!#<u5y!sF1h!#7E>k!#<u4!#7E/k!#<u4!#7E/kQ!#<^,!~`7!sM'1bQLW!v6/l!#7D4!#==[T!#=2,X!'2b-!#=/Bm!tr,4UQ!tb%!#=$$n!#=$b!|L'1aQJwO1SLoQKBQJtQJvO2SLp!#6x+!y81KD!#C$%q!#=05!y1/q!#=04!y10q!#=05y!sF1o!y1?q!#=04!y10q!#=04!y10qQ!#<p,!y1=q!#=P0WO2SLr!y25!#=P^G!#=P6_!y>%!#=MP!'8a'!wt+J!#CS$!#=M'!3Ou,!#=J4t!#=JjLoQ!yX1!#=R+U!#=R+L>!#=R,y!#=R,f!#=R+KS!#=R+J}QLc!wq8!#=^'!<cU$!~%$!#=^/u!#=^~!#=^mX!#=^HX!#=^[v!uy&!#=^5!,$W,SLw!vg&w!#=^Cx!#=^j!yK1I!6>t$!};%!#Sj5W!#=f'y!}|3pQIx!sB&z!sk+f0Q!sP-!#=f%z!#=f+x!#=f1!%5w$Jx!#=f1<!#Sem_!#SeH2<!#Se4{!#=n%JXeQ?[QJYQJ`g04OSSL|!$g}7p+06@fBQ2np+066f:Q3VO:!vP'!1\N-m!$v1$g04PbSL}f0!1X_%!s>,Q?SL~g04Q\SM0g04R9SM1!5z}$!$L&$Q3^!$M\%O2Q1`!$vW3!%]|1!w[1!$wW$L}!1\Z%!tH,QL~QM0Q!t9+!=t=$3^!sO$!t:K2!5j'$6=O1fMO6!uk-!$ju'3SM2eQM2!%G:&!#<s$!$k',D!$kU$M3!%EI%!$kJ1DQ!=nD'!$kD2!+==$!$rA6!uy&!1QG'!$o{$1mO1SM4O3SM5QJVg04SRSM6!sG,!%W2'A!%W2t>O!%W2,=!%W#+@!s1,>!sG,<!s1,!%WS+6:!%W2/9O!%W2Rg04T0SM7QGL!w;$O2O1QM4f?Q2`O!5~l$=QM4O2SM8O6QM5!{8$=QM4!w8$HQ1=f0QM4!yz&IQM8QM3f0O6i2W1!4?j$W!|P$RQJU!sc&!$p%$A!x5&!sm,1!#Dy&ISM9p+065QJQf;Q2cQ3TQ2fQ2gQ2cQ2nO2O2SM:O2O6!xp%f=f1g04U4f1Q2nQ2nQ3Vf0O5SM;O2i2X2Hr!t#$X!s+$0O4O4!$ug+f0O!-SC$U!'KH+i2Y3Hms!s=$Y!sC%!s2%i2Z4__rc!s4$Zi2[5__rcE!s5$[!t+$Yi2\4Hinv!s4$\!/S1$n211!|6$1012!|?&!sF$Ui2]3Hf!tm%]!sSE^2H!=rP$^!sRC!s+$!6T]%n20!sL-12>000i2_1!/\$$_i2`4Hsok!s4$`i2a3Hfb!s3$ai2b3Hv!s3%bi2c5Hpin!v6%ci2d4Hsc!$gP$di2e4Hsc!#6G$ei2f4C19!vw%fi2g2L9!t`$gf0O1Q3iQ7`O1!1eL&!1bl&a!&?c%c!&5=t`!||-!5%v,!5&?,3!1Wq,!5t}4p+05\!||/5[!t0,]!t00!63P%!0EuG!}H4SM<O3SM=Q!5rB'!1`t+!1a-'!1a@'!1aR'L!0A1&!>6T'2Q11Q!65@,M>O3SM?!5kH$M@!s_,M?!5k4$M!1f''!1bk'!5o'4!1cI'!5n63!1d#+!5c^4!5l^0M?O2SM!uC+!1e4'!1eF'!1eX'!1ej'!1e|'!1f6'!1fH&!5ifF!1gJ'!1g\+!5hPE!1h^'!5g[F!1i`'!5ffF!1jb'!5en@7lQG!x$$CO4SMD!sQ'?Q3UQ8cQMC!5en$ME!sb1J!sb'2O1SMFO4SMGQ!5f8+MHO3SMIO3SMJO3SMKO3SMLO3SMMO3SMNO3SMOO3SMPO3SMQO3SMRO3SMSO3SMTO3SMUO3SMVO3SMWO3SMXO3SMYO3SMZO3SM[O3SM\O3SM]O3SM^O3SM_O3SM`O3SMaO3SMbO3SMcO3SMdO3SMeO3SMfO3SMgO3SMhO3SMiO3SMjO3SMkO3SMlO3SMmO3SMnO3SMoO3SMpO3SMqO3SMrO3SMsO3SMtO3SMuO3SMvO3SMwO3SMxO3SMy!1xR+aQ!5f8-`O1!s0,!537'!sB-!#C?'!s9$a!2aB=!sH%bO!5de;`!2aB,!s8/!sn%!'k_'!'kb8!#5e$!/=i/!5^+$rO2SMz!/=}6!s/%H!3Qk$M{!#3t%:!}5$|!st&!s/b!/?F5!td%nO2SM}!/A4+!tR%~!tP,N0!si&!s/~!s/O!u@/!3U2'!sB6!v}3I!uQ%N1!uQ-!s^'N!sgG!1=y'FQ>5!#8b'!so%!/GL&!s/,2!s/7!#MC$O3!s$a!#N''!3~pEUf7!-wE+SN4O4SN5f7Q:XO4SN6!3~t97!s6&!5#r$7O2!sl17O4SN8!5b;1:P!sK/!s2/O!tD$9!#VZB!4W|V<=!2'</O6SN:!#WHB!1-Qf!+$Of!5]`[:mQ!5\]]:oQ!5[mt;O6SN;Q!5[@G!10a~!10a+!4NQD!5UnO!vCg<O6SN<!{7D!21K-SN=O7SN!3ZX+!5VS@O!+#lai2h4__x!+#n$h!s+$!+#z/i2i4__p!5Vy$i!#;OD!#\`$2Q1^!4ap,SN!/EJ&<E!5U~&;b!4n{%N!/EC,6!4JH$NA!/F;&A8!138%N!/E<&9O2SNCQ!s%%!/GC&<N!5Uf2;!1Cm-A!t,&<Q!8DF'!1C[';;f!8Y}%1bf?Q<R!/GO&!/GL+!sF/!/GL+!sF&DA!sF1!/G?'Q!/G2$!/G$$!2kj$O2!+:I$fIQ1\fAQ!;a@%2=!#bB1!s+w!#c>'!s+$!+'o:h!s+$!+'u/!s+$if!0}0&!#Mh$!'#R$ND!5U[K!s^,!#Co$!#Bp'f2f5f6fMfTfUp!<&K&Rp!;Z8%3mp+03op!/GH%!6dL%p!/GH&UOK!#CV-!29WDb!%S7%!2'7'd!#R-t!6H8y!#R-,a!#R-1a!#R-XNE!0_S$NF!3?$DNE!5Ug'!~i$!2<\0aQM<!5Ua/M=Q8>QMx!#IR/!5Ua9!#eb&!s@+;KQ;LQ!5Tg?!#HWKFQDe!#C:'G!sE&!s/9!#C10!#BQ1!#Ao,!#A>$P!#@r$H!#@rB!#@+D!+;FD!#>T<;VO7SNI!t1D!5Q?C!+;eD!1V0q!uaQN;QN=!#?P,!#;[6!#;M^!#;E:!z+B!#:v'NA!5Lj$\QA1!#:P&J!0PY$1\Q==!/Z>&N!+:L'R!4^227!$e%$NLO2SNM!1hb$N!0:N$f!4]y&9!#:_+SNO!1WX-:O2SNPQ1\Q;5!1W[%!sY'1cO2Q;!+s&&Rf:!#;[+f:!6^R$NQO2SNR!tj,9O2SNSQ1hf!,B1c!#9o[f0Q!#9W%!1W]Ab!#9U4!#3c'2f5!#9L4!#9B$!#9=-C!#9=XNF!5O^DNE!5O^>!#68$>!#680BQM!4^L&;tQ!5L;,bO!3pn0SO3SNT!#Wy0\Q;F!s{$=O2SNU!s4'AO2SNV!tJ6B!tJ1JQMvQ!2_==!5%b,!uE$!2^[9!#>M+!#YD&O2SN!$3--NX!2^h+NXQ2oO3Q<6!yM%!zD$!sP%QNWO2Q<5!s?&<7Q!sl/!#8b'Q!#8\GHQ:=!#8\'Y!#8J&!s/~!s/~!s/~!#W[}N5!4|qG!#Vo$Zf7!#<W'[!#VKww!#VK3\!#=Ed!+d[~!+d[N!+cM~!+cM|!#>VO!5jGB<w!#Sc1]O7SN!#@6+!5Bv:!#?6o!#S2@3!#S22_QNJ!#Q3&h!4,@/=9O2!4ZK%N`!#Rn%3O2SNaQ<PQ<P!#Sk&L!6&k/;9O2SNb!5BM+!6%4$;=!6$x+!6$d$;?!#RX%!t$%!5Bn-!#?&$!6#x+<!#?&$CQ1\f?!#Q~&!#7[,1bf=f>!#>v_!#?6g!#?&$!#QIQ!#>|/!#QR,!#QCCE!#?+/!2ju@NX!vK,!&3k2N!7F|&!2ju&4Q<WQ<XQ!5B-'<ZQ!5@\0MO2SNd!tN1SNe!2kU4!t&0!2kU-M<!5@:'M<!5@:,Nf!2ke1!#>u$J!#>u0KQM!$>h&<aQ<bQ!t[1!t8,NUQ!sx:KO4eSNg!s{,M@QM!$@h&NWQ1!4H,,,1SQM>O2SNhf0O2SNi!s?%Q<2!$N>$Nj!5>$5!#>fK!4DN'C!5={$N!4G4'N!5:u&!s/b!t:5<f!5={$N!03{'Nn!sS4!21h,:BO3SNo!sS+p!t1'n!s/<!sn,!4Fv,NkO3SNq!sn+!0zT&!sw?r!s/4n!s/O!vbe!#@0~4!#U5%!#UG+Z!5=aP!#?pV:c!#?p1!#<CC!#;yC!5;XD!59|D!58aD!57FD!56cD<~!#>=y:c!#>=/!#V?-!57Fd!#4-$sO3SNtQ!4EN/!56<4!#?6~!#?614!#?60!#Uy&8!#WG,1!#i6,1bf2!#i+$!#W6%NM!4E9/=;!6CM/;4O2SNu!2/>2:O2SNvQ1\QD;!#@0&w!#?u+!2/v&E!2/K+1bf8!#7Q%xQA2O2QNS!#l+&f<!#?9%SNy!tu,9!w8$Q1bf:f;O2SNz!sp'QNz!sq&{!sO%!56QW!#?Ki!#?GNp,1S!#?K$!#?E5!#?@-!5[:/!uh$W!&qR$N|Q=CQNWO1SN}O!56x0M<!#f^%~!zj%O0!s`$V!s`%!#SE$\!s9'cO2S!v|$QN~!&0c$!+gb&!#==0M@!#>7/MAQM!4tbb!55ya!}4&!4?5'!54rS!54L0!vI%4!4>b$!53{H5O3!#@{0!st$!w5%!wN&QO2SO5!0j|$O!#Hl'QO5!1#l$O7Q!w5:A!#BF0WQMr!w5&=]Q=^Q!#[E4!#[:+V!sx7!51U-M=Q8YQMq!#[7>!4{4,!vT$!#[79!#Zz/O8!s3/9!#[/+O9!#[/$=!2M;%Q!#JR,O8O2Q=!1G\%Q<7Q!sl/!#CG>!#>U$!0Mw5!s/S!#?<8SO:!#>g1!5x-,<o!6j%0SO;!#m$C!#Vae!,/W~!,/W~!,/WA!#><QjQN]O7SO!#Yf+!5/t4!#<hg!#<b9N_QN@!,9U+!#;8-:!~A%;5!#;8$SO=QNCQNSQN!3q[/!#:Z%!|:,>!#S8c!#:YH!#Rx7!#RnG!#Rl'!#Rg1!#:H&S!6;K1!#Re@O9!#Re<O@!#Re0!#R,6!sJ0!#R,2XO2!#P{:Y!#Qu3pQ!#Q2-8\QM!4t6&=oQ=p!#6g?[!#6g7\!t21^QMn!#6g?y!#6gKmO2SO!%|x-OB!#6b,B!#6b%v!#6b5AO2Q=u!#6b,A!#6bH!#5Z,!#58~!#58~!#58~!#58b!#4q-w!#4q~!#4qD!#4X@!z8$C!#4S~!#4S-Q!#3RPB!#3R=D!#3RED!#3R=]!#3R<^!#3R3m!#3R0aQMl!$/0/F!4Ou/f!$wY%!s3$Q>YQ>ZQ!4O+6=zQ!5'I&ap!7vl&M!#ER0!#zZPC!#zZE`O2SOE!#z]?a!uw1bQMk!#aB-!u%-!2Cl1!w+4!t;$F!w/;bO4eSOG!t9-gQMjp+05C!sm1f!ws&!sh4g!sh$H!sh-iQMi!#bB8+05!<u{%OI!5'I&NjQ>E!#b5,!w~-!sa+OIQ<!#RC%Nj!5'?4!#bcKA!#bl3FQNk!#]P%:?O2SOJ!s[&!s/+!#`p-!#c;+OK!sN'K!sN4IQ!#a2+OL!sm7!#bn'OM!t=3!s/,!sA'!#al'!sS,M!tK3!s/+!sS,K!s/OM!s/FL!sAF!t:A!$T$~!$T$/7QN!5S`:NZf3!#{H%!#<b~!#<b&!5&JD!5$vD!5$,D!5#<D!4~gO!v-;!#x3+!4}n2O!#_s~!#_s&!#wm1!#_C%=:!6;+/>B!#_C/NL!6{j&!sF'C!#Jg&D;!2Xm+1\Q;jf:O2SON!#K'%!6_S'Nx!$7Q$!#_3,;!#wF&!sa&7Q!#^x&N{!#xQ$!#=]~!#w2R!$4X9a!#^eW!#7@%RO2SOO!1\f%_O1O6QN|Q!#^n0OF!#8:%P!>v~%\QO2!s?&!sg%Q!#I[7i!#^M0BQMh!#8d:7AO2QNi!#8]0!yE&!#^tT!4}SD!4|sKNsO!4|s_!4|P$!4|4,M>!4|4Fa!x2$!#^z1!wn2!v[&PQ!'y&$\QO0Q!wP9M!$:#1kQMg!wP<NO2Q!4{q3>PQ!4xD3a!z'$!trK!#`g%O7!tr:!4xD-M=Q8nQM!4dS,a!zp+!4xD,b!s'+e!uD+!=I_%H!$P#&!4q$>d!4q$7b!4q$-b!4q$7dp!4q$;!#E4EOE!4uQDNE!4uQ>!vO%n!vO1qQMe!xC2!3g5A!4uQAbO!4uQ=a!t3&!wO$`!s'+j!wO,!5P1/3!5P1>3!5P173`!wO/`!wO8!xk%!wO8!zG2!w^I!4uQCNE!4uQ>!w^%q!w^1tQMd!{/8!4uQ+!4p69>_Q>`Q!4oHFi!zJ_<!#LXEs!ujBt!uj1wQMc!uj8!4rz+!4oH9>bQ>cQ!4nZFY!uj_!$Z2Fv!ujBw!uj1zQMb!uj8!4r4+\!s''!5,},5\!|6/5]!5YA>^!|675\!5YA-\!vO8^p+04Q!vO_!#RmFy!vOBz!vO1}QM!&T^&>gQ>h!#a}?|!#9&7}!sx091QM`!#a}>!4e?,!ts$!#a}<8eO2SO!1Ft-OS!#a},S!#a}$>n!#=Z$Q!#a}-RO2Q>m!s?&<7Q!sl/!#a}~!#a}~!#a}~!#a}~!#a}8>!/Ez7!#a}~!#a}M!z8%TO!#a}~!#a}\S!#a}=U!#a}EU!#a}<90!#a};!4oP-!#a}%_!#a}0bQM^Q!#^=2]Q!#]e-94QM\!#7G61!4oP/[O1!s0,p!53T+!sE-!#7V&!$mY+!4oPA]O!4oP;[O!4oP2[O!4oP;]!#HG$5!#7o]1c!#7oD!4oP=!wU%4!#6u07QM[!t~'sQ>t!#7o>!4m/3!sx%7!sx19QMZ!#7o?}!#7oJ1`O2SO!-Gp,SOW!#7o,W!#7o%z!#7o5VO2Q>y!#7o,V!#7o~!#7o~!#7o~!#7o~!#7oC{!#7o~!#7oa!z8%X!#7o~!#7o]W!#7o=Y!#7oEY!#7o=8!#7o<9!#7o3Y!#7o3X!#7o3W!#7o0<QMV!#3v%?0Q?1!#3v?;!#3v7!$|>09>QMU!#3v>!4`G,!#3vA2iO2SOZ!#3v-[!#3v,[!#3v$?7!#3v5ZO2Q?6!#3v,Z!#3v~!#3v~!#3v~!#3v~!#3vB!4i|4!#3v~!#3vQ!z8%\!#3v~!#3v][!#3v=]!#3vE]!#3v==!#3v<>!#3v3T!#3v3S!#3v3R!#3v0AQMQ!#3v&<Q?=!#3v?@!#3v7!$EA09CQMP!#3v?F!#3vJ6kO2SO!'t7-O_!#3v,_!#3v%C!#3v5^O2Q?B!#3v,^!#3v~!#3v~!#3v~!#3v~!#3vCD!#3v~!#3va!z8%`!#3v~!#3v]_!#3v=a!#3vEa!#3v=B!#3v<C!#3v3O!#3v3N!#3v3M!#3v0FQM!&Y7&?HQ?I!#3v?E!#3v7F!#3v0IQMK!#3v?R!#3vK}O2SOb!#3v-c!#3v,c!#3v%O!#3v5bO2Q?N!#3v,b!#3v~!#3v~!#3v~!#3v~!#3vCP!#3v~!#3vb!z8$d!#3v~!#3v]c!#3v=e!#3vEe!#3v=H!#3v<I!#3v3J!#3v/MDQMI!$AV/!9+J,`!$,3'`!%bE$!wl%!sB,!%l4'!%LI&!%l4<!%Q1'!%l44!sv+!4dz'!s8-!sn&1!&E_@!zx9!%[7:!'^MD!%-7/Of!$n{,!5uSD!v/$!25O%!&3N%SOgO2Q!5u>0!v3/p+05U!#`CZNF!4eGDNEQMC!#`C@MD!yA0MEQMHf0!z&3MC!%$5'!4f@%!z24ME!so1!%u}'!y}0!92;,!ya$!s0'f!&{4'_!y}5_!y}D_!y}=_!y}4_!y}~!y}K!0VU'SOh!y}``O2SOi!y}8_!y}-T!y}_J!y}FF!y}BGO4eQ!4kT$M=!4kT~!4kT+O6!4dA+!tS$!%~2%<QMyO3O4SOjeQOjQ!4kL1bQNEO3!sS&MG!s/'!%~W&!%~z+!&#M&!4kU~!4kU~!4kUo!&,Y+!4kU{!&/z'M@Q!4jn~O3SOk!4jp0bQNEQOkO4SOleQOl!&@J+!,W<$e!4jk$Om!4jk=e!4jk$On!4jk$Oo!sG6=O2SOp!+-N$Oq!sG6?O2SOr!4jk2Os!sQ52!~x$t!}}$!4jk$Ou!sL6cO2SOv!t@&w!3I:$OxO2SOyO2SOzO2SO{O2fHQ?[QOoQO{fD!s1$qQOz!4j`$OsQOyf?!s1$uQOxp+05Z!s4$wQ!4jk$Y!4jk;!vP$Q;!8=-~!8=-x!%fZ,!t0+!#6q+!%fZVO|!4k75On!v>&O|Q!4k/4Op!sD,!4k/%O}!sG0r!se-!4k#3!y4%!se&!4k#8OvQ!sx$!4k#1O~eQO~eQ?pQO|!x#%?sO3SP0eQP0Q?[Q!4ei$!4eH$!4e,$!4di$!4dM7cO1O2SP!8JL$!s8'Q@7O2SP2O2SP!t`%[Q!4_o,@;O2SP4O2SP!sy0!$=Q%SP6!3vM%e!4`m$P!st$8!sQ3cO2SP9!sQ&c!sQ&:O2SP;!t?$K!s+$N!s]25_O2SP<!t[&_Q@FO2SP=O2SP>!uV0!yH%^!uV%?Q!3p6'^!4`A&P@O2SP!4c#/!ym&!v3&!%vD$!s8'Q1KQ?uO1SPCO2SPDO2SPE!sc1_!sc-!7_A$!s8'Q!s[%GO2SPH!~I%PIO2SPJO2SPKO2SPLO2SPMO2SPNO2SPOO2SPPO2SPQO2SPRO2SPSO2SPTO2SPU!4aeFe!$I@1!sN%@aQ!4^@1!sN2!4^@'PUQ!4^@0Q@gQ!4Zf2!3{j8@jQ@kf0Q!4WQ,!3{j81QPTQ!4WQGK!t79mQ!4TJ5K!t:83QPSQ!4TJHQ!t;9rQ!4QR6Q!t<85QPRQ!4QRH!3xm7!&;NS!&9]+!4MD,De!#5G%:!|m$!-%J$;Q!s/b!$e$-!%s9+PW!ta=!%HZ-!s/%C!tj&SPX!to-!%_@&!s/,W!s/<!t5/!2V|'!s]E!sxG::QPX!tc+Z!sN'Z!sW=!w:+:!uN&!sb&[!sb4!s/+[!s/I!$erq!%w+~!%w++!%`eD!%w/D!&6`<;ZO7SP\!sgZN;!4Qo$P!%wKC!4PTD!4Oc~!4Oc7!vl;!$h6+!4P,8O!%xCzB!&4ZHN?QNJQN`Q1[f:Q!8bP&<Q1\QNu!&3E,>Q!8b&,<J!%`'&Nb!$gr/<L!8a#&;=!%`:3?!7{P&\Q!8`s$=!#T[$P^O2Q;BQ1[fEQ1\f=!%_r'hf<!4P=f!#c[T!&2aJe!#?;$_!4PjIe!#a~'e!#W'$d!%4E+5f8f9p!?'m&Up!>AT%!6gW$2p+046p!9lt%!4P{$X!8aD14Q?[QP3QPQ!s/$1QP2p+05T!#:U-Q!#:OFA3!s+$4Q:FO3!%ss,P`!#5T&!s/~!s/~!s/~!#8Zr9!#8Zd!4Q9~mQ!4PT~!4PT\!#:NR!&0]/A7!#7@~01!8Xw=!#7-%@QNB!#7-$1hf6!4Pv,!$va$1bf:!$wE$!4Pa'!&/T$D;!%Wq+!%Wg$;5!%Wg%Pa!s5$m!%pO$PbQ1[f@QN!@r&%9!4PvT!#6Jaf0QP_!4Q9E!#5}2!#6>'!#5~$fA!#5q:XOB!#5l55QPPQ!4I%$P!#Ik&!3Wg,dp+05!>^=3!sL$A;Q!4OI&!sL$LO!4OI5P8QPO!s/$6QP7!#Js1!#SO$g!4KI'gp!4KIC!#T:'g!sY=!tH&;QPN!s/$9QP:!tH8e!tH+ep+03h!tH@P6!sO;!4Hh'PMQ!4Hh9!4H[,l!t49!4H[4l!t48NQPLQ!4H[9!4HN,\!t4AE!sO;!vZ&>QPK!s/$<QP=!vZ75!@H?$!s0$p+04T!t>AI!sO;!t>&AQPJ!s/$?QP!4U_4!#XV%`O!4If/`!{h%8!tH@!#YP-!@IY$!sc?!t\&EQPI!s/$BQPD!t\3\!}7,!'&e%!}F/X!#Rw9Q!#s=oPQ!#yg/!#sJB!4R/'PC!4R/'SPc!#7kG!$&W'[f1QO!@@E%!#[d&!5%B5!#4u$!v2?!w'&HQ!/oc$PFQPG!w'6_!w'+`O2!s5,p+05W!w'~!w'0!#vm-!vNXiO2Q!vD:!#_h-!@C&%!uZ>O!4Q@@O!/P$2!4Q?'!5V1~!5V1p!#jD,c!#jD1c!#jDXPe!4Qc$P!+f]%Pf!4Oo9Pe!4Qc$P!{F%QPg!sO>7O2SP!+$i%P!5O8$!sO98O2SP!@Bn$QPi!sx>9O2SP!@Cz$QPj!sO>:O2SP!@@l$QPk!4Qc9Pe!4Qc$Pl!sO&l!4Qc9Pe!4Qc$P!@;@$QPm!4Q:9Pe!4Qc$P!@<L$QPn!sO>rO2SP!@9f$QPoQ!4Pi8Pe!4Qc$Pp!sO&p!sO>xO2SP!@4b$QPq!sO=92O2SP!@5n$QPr!sO=G1O2SP!@3N$QPs!#5m$!sO8!sx$t!sO&t!sO'!4R]>O!sY$ueQPueQATQP!{|$!-tA~!-tAGG1QPCO4SPv!s@42!s@&w!-lPCSP!wQ$yeQPyQAfQ!4PD'!4^+~!4^+p!#3k,d!#3k1d!#3kW!4Ph$PzeQPzQ?!4FL,f!v:&!4SX~!4SXp!v:-e!v:2e!#7#Y{Q!4IF'M?!4O\$P|O4SP}Q!4Ip-fQP{QAnO4SP~!s?6pO4SQ0!s?6rO4SQ1!s?6tO4SQ2!s?6xO4SQ3!s?6{O4SQ4!s?6~O4SQ5!s?5B2O4SQ6!s?65O4SQ7!s?68O4SQ8!s?6;O4SQ9!s?6>O4SQ:!s?6AO4SQ;!#w>$Q<O2SQ=O2SQ>O2SQ?O2SQ@O2SQAO2SQBO2SQCO2SQDO2SQEO2SQFO2SQG!#w9$!4Lj$Nh!#H&$!#Bg$BPQ!4J^1gO3SQH!#BUm!4J^JN!>r=0!#BcO!4J^$O4!/ta0!#Bd-!#yJ+!uW$I!#BR2!#{p'bQ;FQP{!&&Q$QJ!4J^0QJ!&-;%!+~{$QBUQP{QM?O!4$N4P|O3!/jc+!x;$!/jc'P|O3SQ!0_+%P{QQ!0_+5P}eQ?[QP~QQG!x+$XQ!4J>&QB\Q!4Gl6S!#Dy0SQ!$U0&BbQ!4EH6SO3SQM!v$EQO2SQN!&%'$Q!1X@+QN!4EH/QP!v-'!4EH-!4E:-!{8%j!um+!4E+6P~!um$Q0QQF!$CD&!&\53!#hB$QQ!sD$[Q3YQBn!$>e%!4D\,Q!u-$R!t|'!AZD%1oO2SQS!{;0!s%2!$U[~!$U[~!$U[~!$U[xB!%54~!%54URQNzO!%}P~!%}P0!|w&]p+!4Ln&QT!%}b6g!#P9$f!{e&gO!%}b,7f:fRfYfZp!<6R&8p!%YE&Xp+05ZOASQU!~w1V!{e+!&vFQB!#os,Q!$#Q&!s/9!#m#0SQX!#lJ+[!|c~!|c+!#}\D!#}=D!#|vD!02LP!sH9!#~K:<!&/>$QY!|>,u!#ke~!#|#S_QNJQNKQ1[f;QNNO2SQZQ1[f=QNOO2SQ[QPaQPbQNRQ1\Q=A!#=50!|`s!#zP>QT!#z>D!|yGp!9Cy&Wp!>|u%!|}%W!|x%CSQ\!#<>2!#9q$RO2SQ]Q=CQQQO1SQ^!4A'4P{!&qU$Q!%cq%Q`O2SQa!#:^&_!#:^-b!#?d+!4G0-!4Fz-fQP{Q!4Fl&!s1%!#<\3Q!2b1$Q1QQE!%OL+!+-%$[Q3YQC3!#<F-A!'5X%!sK%!4Bh'!#?L%!#md,fp!:n<$!v&/!sL&C4Q!4DS&!sL$NO!4DS8dQ!4DS,d!4DS6P{!%y_$QcQ!4DS/Qc!4DS3P{!4DS/!4DE-!vE%8!vE,!4D75Q1!vE%2QQDQ?[Q!4D+$!4,]4fQ!4Cl/Qd!v:+C>Q!4A\3!4Ie2!4A\$QdQC@!0Gj+f!4@3%!#CR'CCQCDQ!#C=0!3{$%CJf]f1Q!4/e<QP!u-;1QQQOO1Q!4/P:f!#C^%!02N'!4/B-!va%c!va,!0Wq5Q2!va%3QQC!u`$dQ!3t@7fQ!4-U/Q!0WL'QCiQ!4'N-g!v\6eQQeQ!4&&-fQ!4&&,QClQCmQ!#LK6QCnQCoQ!#J50!vt'qp!=RB$Q!3w1HQJ!3w1$Qf!#JU-!3w1C!wJ%fO1Q!3vy:!#Q]$!3vy,!3vk-!wJ%{!wJ,!3v]5Q!2Fu$Q4QQB!#H&%!#Gj'!~M%!3tu@f0!3=n2!~y,1[Q!#H9/!$wY'Q!1{V-!s~5!um%QO!0]63QhO2!#@4Z8!#@4-i!sE3!'YA-!'Y&$!sP&!8yt&!s/,i!s/4!sJ~!sJ3:5QM~!ti&k!s:,!u;+!&fs+Ql!t7=k!s/4!sJ=!vA6HQ>6!vA+!sh=l!t4N!sJ~!sJO!yE,LQN1!vi+m!sN'm!t+=!sJ~!$5_j!s$cSQn!#H~~!#H~5!'%e~!'%eN!#JV~!#JV,!'&s~!'&s~!'&s5!#Kg,!3us@!#Kw~!#KwM`Q!'%`'!3um,<!6'K+O2SQoQ!:+B,7!&hi$!sB'p!'A/&Q;?!s;+q!&0g&>f!15_'f9QP^!3uf'Qr!sI&DAf!2R$'f@!'Uc$!3u\$Qs!&-I'f=!8$Y$!sP0JO2f=!sP%tQ!'&~$>O2SQ!8U{$bf>!#JC%dfA!'V%%SQvQ2@Q!'V+&B!&jq&Qw!#@D-f@fAO2SQ!48M+Q!3lX-Qy!'CEb!#OS~!#OSzf;!#YP'!#O[22!#Yd5Wp!#Yi+KSQz!#Eu3}QQhQ!3uG-fQQ!3n5+!#Z3L!#YA~!#YA~!#YA~!#YA%!#49-9!#4%~!#4%YKQQZQ!#Xf2k!#Xf~!#Xf=Q!#WS0!0dp/Bk!3sz2kQDMO2!~c$!=~i$!0db+B!0dW%Q{Q!0ce$DNO2SQ|!#Ik$!s<+C|!#4$$}QCPQQ{QQ|!sB,!0f0$DUO2SQ~!0d?$Q{!0d?KDNQQ~!0d?bBlQB!/^m&B!0d?9Q}!0d?;DlQ!3fc,mO!&xP-!3fY3]p+05^O7SR!+E--!0`oPQ]Q!#\5'[Q!#[o/!#7_'R1!#N<E`!3f,=!#Q'$!3f,,!3ew-!sC$!3ei&!s1%!#Q'44!#Q'$5QQAQ!1-B-Q!1~0+QQ!&\@$R!#S%-!3B34!t|%g!#P:4R3!#P:L!#FV~!#FV~!#FV~!#FV~!#FV~!#FV~!#FV1!3e,?O!#FV~!#FVWQoQQpQQqQQrQQsQQtQQuQ!#D8$!#D#-Qy!#Cv/!}:$4!#Cq~!#CqoQ!#BB4DwQR3Q!3d=-fQQg!#BB'!#~3~!#~3~!#~3~!#~3~!#~37!3e/4O!#~3~!#~3E!&|]~!&|]0Q!#|x0!#Ih~!#Ih~!#Ih~!#Ih]}!#7;~!#7;Y!#Ih61bQ=!819/!#Iu~!#IuWD0!#Iu1D0!#Iu<C|!#Iu$R5!#Iu&~O2SR6!#CN$!s<+!3g?$!ul+O2O2SR7QCPQR5QR6!sO3DUO2SR8!#J&$R5!#J&L~QR8!#J&bC|QC|!#J&%C|!#J&8R7!#J&;E5QE6Q!#IR]!#sZ-R!'B@+Q!/4@$SR9!#GODR1O1Q!3bG:!#IM$!3bG,!3b9-!sC$!3b'&!s1%!#IM45!#IM$6QQ@!#IM/R!#|w,Q!&Ch$R:!t|-!3=s4!t|%2!#IM5;!#IM~!#IM~!#IM~!#IM~!#IM~!#IM~!#IMZ!3aL@O!#IM~!#IM~R4!#IM-!}:%<!#IM~!#IM~Q!3b$$R;Q!3`\-fQR2!#IM~!#IM~!#IM~!#IM~!#IM@!3aN4O!#IM~!#IMFC!#IM~!#IM~!#IM~!#IM~!#IMw!3b<0O!#IM~!#IMdx!#IM~!#IMdv!#IM2v!#IM<E!5OZ%R=!#Hf%EDO2SR!<Ym%!s<+!3cK$!#IM1?QCPQR=QR>!sO3!#IM$@!#IM%=!#IMKEDQR@!2m$cCQE!/8+&EC!#IM9?!#IM<LQEN!#IMk9!#IM-!#=;$A!#GOE9O1Q!3^4:!$^`$!3^4,!3]~-!#IM$R!#IM+!3]p5Q!376$Q7QQ?!#IM0:!#IM-1`O2SRB!t|/T!t|9:!#IM5C!#IM~!#IM~!#IM~!#IM~!#IM~!#IM~!#IM[!3]9?O!#IM~!#IM~R<!#IM-!}:%D!#IM~!#IM~Q!3]m$RCQ!3\I-fQR:!#IM~!#IM~!#IM~!#IM~!#IMAV!|Nx!#IM^T!#IM~!#IM~!#IM~!#IM~!#IMxZ!#7;~!#7;Y!#IM9>p!#IM~!#IMcE;!37h2;!#IM=[!#IM%E!#IM&\O2SRF!#IM%E!#H|,[!#IM2GQCPQREQRF!sO3!#IM$H!#IM%E!#IML\QRH!#IMc[QE[!#IM&[!#IM9G!#IM<dQEf!#IMkA!#IM-!#=;$I!#GOEAO1Q!3Yy:!#IM$!3Yy,E!%%L2E!%%L+!3Y]6Q7!#IM$8QQ>!#IM0B!#IM-2iO2SRJ!t|/l!t|9B!#IM5K!#IM~!#IM~!#IM~!#IM~!#IM~!#IM~!#IM[!3X~?O!#IM~!#IM~RD!#IM-!}:%L!#IM~!#IM~Q!3YZ$RKQ!3X6-fQRB!#IM~!#IM~!#IM~!#IM~!#IMAn!|Nx!#IM^X!#IM~!#IM~!#IM~!#IM~!#IMxr!#7;~!#7;Y!#IM:|!#IM~!#IMdS!#IM2S!#IM=s!#IM%!6>%&EtO2SR!6>h%R!6>?,Es!#IM2OQCPQRMQRN!sO3!#IM$P!#IM%M!#IMLtQRP!#IMcsQEs!#IM&s!#IM9O!#IM<|QE~!#IMkI!#IM-!#=;$Q!#GOEIO1Q!3Uf:!#IM$!3Uf,!3UX-!sC$!3UJ&!s1%!#IM48!#IM$9QQ=!#IM0J!#IM-6kO2SRR!t|-!31:4!t|%J!#IM5S!#IM~!#IM~!#IM~!#IM~!#IM~!#IM~!#IMZ!3Tk@O!#IM~!#IM~RL!#IM-!}:%T!#IM~!#IM~Q!3UG$RSQ!3S{-fQRJ!#IM~!#IM~!#IM~!#IM~!#IM@!3Tm4O!#IM~!#IMF\!#IM~!#IM~!#IM~!#IM~!#IMw!3U[0O!#IM~!#IMc?9!#IM~!#IMd!${a2E!${a=F<!#IM%U!#Hf%F=O2SR!9~|%!s<+!3Vj$!#IM1WQCPQRUQRV!sO3!#IM$X!#IM%U!#IMKF=QRX!2a/c<QF<!#IM%F<!#IM9W!#IM;FEQFG!#IMkQ!#IM-!#=;$Y!#GOEQO1Q!3QS:!#IM$!3QS,!3QE-!#IM$!%q1+!3Q76Q!3wq$Q:QQ<!#IM0R!#IM/}O2SRZ!t|/M!t|9R!#IM5[!#IM~!#IM~!#IM~!#IM~!#IM~!#IM~!#IM[!3PX?O!#IM~!#IM~RT!#IM/!}:$\!#IM~!#IM~Q!3Q4$R[Q!3Oh-fQRR!#IM~!#IM~!#IM~!#IM~!#IMAO!|Nx!#IM^`!#IM~!#IM~!#IM~!#IM~!#IMxS!#7;~!#7;Y!#IM:E!#IM~!#IMcF4!3'o24!#IM=T!#IM%]!#IM&UO2SR^!#IM%]!#H|,T!#IM2_QCPQR]QR^!sO3!#IM$`!#IM%]!#IMLUQR`!#IMcTQFT!#IM&T!#IM9_!#IM<]QF_!#IMkY!#IM/}O2SRa!#GOEYO1QF!%t1>!3M@-F!%t12F!%t1+!3L|6Q:!#IM$;Q!3L|1RZO2QQS!ti&d!ti9Z!#I:5b!#I:~!#I:~!#I:~!#I:~!#I:~!#I:~!#I:[!3Lo?O!#I:~!#I:~R\!#I:-1!3M3~!#9xt!#I74dQRbQ!3L#-fQRZ!#I7~!#I7~!#I7~!#I7~!#I7Af!|Kx!#I7^d!#I7~!#I7~!#I7~!#I7~!#I7xi!#78~!#78Y!#I7:Q!#I7~!#I7dL!#I72L!#I7=j!#I7%c!#I7&kO2SRd!#I7%c!#Hf,j!#I72eQCPQRcQRd!sO3!#I7$f!#I7%c!#I7LkQRf!#I7cjQFj!#I7&j!#I79e!#I7<sQFu!#I7kaO2QQb!#G9@aO1Q!3IW:!#H|$!3IW,!3II-!#H|$x!#H|+!3I;5Q;!3I;BQ!3I6'!sv$!3Gf$P|QF{O3SRgO4SRheQRhQ!3G?+!2P6%!2|$$!3#R~!3#R~!3#R~!3#R@3UQ!3#RpRiQ2!2|y+!3#G0!3#<0!3#10!2~~0!2~s0!2~h0!2~]0!2~R0!2~G6MC!&:E$!s<2FO2Q!2~P8O3SRjQ?sQPxQRgp!2?3,!&qyg!8C^y!t0%]!t00!&qy%f!&qyJSRk!2~v5gQ2ZQGBQ!2~i9!2~\4!2~T'!2~L4!2~D'!2~<=GRQGQQ8EQMCQ8ZO2Q8D!s4$F!s4&HO2SRlO!2v%%!sZ%RlQ!2{&=RmQGTQG!2gO$!&|~~!&|~=!&|m'PwQ!2iC>O3O!2iG&M?Q!2g]&GXQ!2gA7M?!2`Z%XQ!2g04!/'l$4!s=7OO4Q!2g$5!2f_DJO!2c2%MF!2a|4G_QMCO4QG`!s|$9SRnQOkQ3TQ!2a33!s@$O4SRoO!2a3%Q!2a-1RiQRjQ!2a%'Px!2a%%RkO2QRg!2a%/Ro!2a%$Q!2]:<!2Km+j!&},t!31^y!~2-g!~22g!&},XRpQGpQRnO1SR!2]T8QGrQGsQR!2]@,RrQ!'wM$!2X,'l!2AK@5hQR!t4$!2L^5!?1#%5!?1#&!11Q%!2Q,&RpQGy!to&sO!1oW%Rp!sX%G|!s@&tO!2\uN!2bn~!2bnp!x_-h!x_2h!x_ZuQ!xW0RrQ!2b43!w~,iQRu!w~/!2am5RuQ!w_-u!s\&!wW9Q!2\nHm!y%&k!1:_$Rv!2\nZl!2Ch'ep+05j!2QOBj!1=XC5of1O2SRwO!/J=3!u_-!2\k?m!z<uj!z</!#3j,l!zG7!2\`5p!zR,!z<&e!z<2j!z<2j!z<Zx!z<4!#3P'!vr3!zG0kQRx!zG/Rv!zG5x!zG/x!s\&!zG3Q!2a>~!2a>|!wQ-k!wQ2k!wQZyQR!2][-RrQ!2e#0!wF0lQRy!wF/!2aW,!2]0&Ry!wF/y!s\&!wF1!~_I61!~_&o!~_&z!1I9Z0!~_+i!x^$!~_Cn!1I9D!FAb$R{!~_N!2]0'0!z-um!z-/!~N-o!z97!2\}5!zD-!z-&h!z-2m!z-2m!z-XQR!2]T-!~V+H7Q!vi3!z60o!vX&!2`b~!2`bp!vX-n!vX2n!}`Z|!#5P/!1\H+!2]o&R|!}0/|!vV%!}03!w?39!2ad~!2ad~!2ad:!w?-o!w?2o!w?Z}!#5I/!2]j4R}!w?/}!vV%!w?0!#5GI5!1Tx%!s_%SR~!#5GZ4!#5G'm!x+$!1WZB2!#5G>!2\h2!#5;?!ys0!2]X&6!#J6@63!y|&5!/dIt2!y|-!2YY,!2Yz,!2df,!2]J5!z[-!y|&m!y|1!t0,!y|%!2Q5H!y|5S0!~=0~!y|+!2]y&S0!y|-S0!vV%!y|1!2aI~!2aI~!2aI$!vr-3!vr23!vrZ1!}p0!2am+!2^-&S1!vr/1!vV%!vr-!}nJ!Bpj%6!Bpj$SS2!}n[!Bpm'6!tZ$!BpmB6!BpmD6;!2^-Z6!yW&8!yWu5!yW/!}@-7!yb7!2]{5p!ym,!yW%!2oz+!yW&5!yW25!yWX!yT/S2!yT+!2^R0!2aF~!2aFp!v>-6!v>26!|oZ3!|N/3p!{j$!|N/!2^v-!2b4,=!23i\8!23i=7O!2^?J7O1O2SS4Q!2^?&H!sw=!2^/0S!;&H,O1!24$:7!2]w4S4!sq%1!23z:!t;$`!sZ38!2]g2!1uJ/Hh!2IV@7!$60'!u+'!+wq3!1uJ'HQ!23q+SQ!2[S=3!st>Q!2[E?7O!2[E3S!==u$O!1ug5!@v/$!sn;6k!sn32!2[E2!0,_+2!0m4&!sv>}!sv36k!sv@!2[5=!x9$c!sv4}!tnA!2[&%!|J&SS5O!2[#&S5!|R7!#44-!2k`~!2k`p!#44,7!#4417!#44Y6!2Wl,S!t8$8!2[K0Q!2[F-!2^c,!2[+0!2^c~!2^cp!vb-8!vb28!vbZ7!vb/7p+!2_/1p-0!$-D%!2[K,!vg/HCQ!2bz+S8f0O6QS8!00h%H!;s;$!s\$!2E@,!2PBTID!2Oc2IEO3Q!2D1,IGO3Q!2C_,IIO3QIJQ!2AY&IMO3QINQ!2@p&IPO3QIQQ!2@#&ISO3QITQ!2?6&IVO3QIWQ!2>E,!u}$?f0QH_Q=CQH_!2H0,!2^W,!2GnU^Q1Q!sv$!#:/+aO3Q!2\~-cO3Q!2\T-eO3QHfQ!2Y>'kO3QHlQ!2XU'nO3QHoQ!2Wd'qO3QHrQ!2Vs'tO3QHuQ!2V&,QIYQ!2?d7!24<,Bf0Q!2&r'!v-$!25+3!2Ur,!24jUz!v$$|!v$/{O3Q!2TM-~O3Q!2S{,I1O3QI2Q!2Pu&I7O3QI8Q!2P4&I:O3QI;Q!2OC&I=O3QI>Q!2NR&I@O3QIAQ!2Ma,Q!2,>=JK!#I['!2%E$!#Hr1!2$h&!#Hf4!2$;2!#;v%!#H]3!2'~7I[Q!2'PY?f0QJW!#Jn$!2&}-JOQ!2#C&!2&L1JSQ!1~n6!tz/QJHQ!2&1+!y6-Q2\!y7,!t|V>!sd$^p+067p+06<O2O<SS9!tu$!2%j,!2%`-!AsP%SS:!sL$!2%H0!2%?'!AsS5SS;O2SS<O2SS=O2SS>!2%B&S9QS>!1wb^>QJDQ!2%86Q!2%3$<Q!2%-'<O1QJfO2SS?O2SS@!1gu$SA!1YN$SB!-v2$SC!1:R%!#FA%D!2$|+7O1!2#}$SEO2SSF!2#q/!#?y&SSG!sK&HO2SSI!sK42lO2SSJ!sK&KO2SSLQJEQ7@QJFQJG!sW5!vV$M!2$oc>QJ@QSIQJA!t:$BQJCQSK!sxb<QSFQJ=!sx$>QJ?QSH!sxb9QSDQJ:!sx$;!u}-SE!t#b5QSCQJ6!t#$7QJ8!xV,!t#b2QSBQJ3!t#$4!2$od>QI~QSAQJ0!sx$1!2$od>QI{QS@QI|Q7@QI}!2$o$Q!2$j]!2$e$p!|o%!2$j&6QJzQ!1|56S@O1SS!0iT-SOO!1|56SNO2!1|51!}l$!1{r&K2Q!1x$7>!'>>$n!#hT$4SSP!$LK/SNQ!1w{$<Q!~Z%QO6Q!1wh0SO!tA$HQ1CQI`Q!1wG9<O1!sM1!1w72K>Q!1u9,!2<2$SR!t[3!tN$1aQSAO1SSSQKBQ!#4='T!0Tf'!ta0aQ!1tT9!ta1aQ!1tC3KIQ!1qt,>O!1qt/SU!tj8SSQ!tW1!1qt1<O1Q!1qP'KOQKQQ!w95!sp0!1mO3S!7U],SSV!u:-c!wD5!v%0c!1m=:!v%1cQ!1m,3KWQKXQ!wV:!tx'1aQSBO1SSW!w^$!#8m&X!v,,!t{/d!w^5!t{0d!1k2:!t{1dQ!1jy3K^QK`Q!wgBSWQ!th1!wo+SO!1h_2!w{$!-:[&KbQKd!w{C!t+'!1d93S!/+K-S!1%',If!x'6V!sF1;!vN?f!1d#:!vN1fQ!1co3KjQKk!xKC!uH'1aQSCO1SSZ!xS$!#>:&[!vi,!uK/g!xS6V!sF1G!uK?g!1b#:!uK1gQ!1an3KqQKs!xsKSZQ!u81!x{,V!x{,SO!1_T2!y/$!1_0&KuQKw!y/K!t@'!1[<$7p!1[7-68p!1[2&<p!1[A&cp+04;p!'M{%!1[7%p+04W!1[<3S!,zn-S!-EG+QI!0vI5!wu0!0vI5!wu0!0vI5!wu0k!1[&:!wu1!0vP/!v[&}QK~!zBK!v['1aQSDO1SS]!zJ$!#EV1^!x?,!uz/l!zQ6Y!sF1G!uz?l!zQ5!uz0l!1Xw:!uz1lQ!1Xf3L5QL7!zqSS]Q!u`1!zy,Y!zy-V!zy,SO!1VL2<O1Q!1V$'L9QL;!{,S!tT1!1Qq'7!#cc%SS!<Hh+f0QL<!up+!#@X$S_O2Q1pQSE!0is'!sg+!1Q}5S!6tw,SS!-Vx+QIn!{G6\!sF1;!xk?n!{G6V!sF1h!xk?n!1Qk:!xk1nQ!1Q[3LBQLC!{gS!w='1aQSFO1SSa!{o$DQ!#M~$b!y-,!vC/o!{h6\!sF1G!vC?o!{h6V!sF1o!vC?o!1O`:!vC1oQ!1OO3LIQLK!|0[SaQ!v01!|8,\!|8-Y!|8-V!|8,SO!1M52!|D$!+#z&LMQLO!|D[!th1J?!u{,LPQLR!vJ3pQJ?!|e&!<]K+f0!sP/!|e&cO!0sb&J?!0sb0J?O1O6QSG!0sb+!#T6$Q!1Fu7S!=OM-Sd!wl-r!}$6`!sF1;!z'?r!}$6Y!sF1h!z'?r!}$5!z'0r!1Fc:!z'1rQ!1FS3LYQLZ!}H[!xA'1aQSIO1SSe!}P$FQ!#X'$f!zF,!vk/s!}P6`!sF1G!vk?s!}P6Y!sF1o!vk?s!}P5!vk0s!1DX:!vk1sQ!1DG3L`QLb!}pcSeQ!vX1!}x,`!}x-\!}x-Y!}x-V!}x,SO!1B,2!~+$!1Aa&LdQLf!~+c!t|1JC!v?,LPQLh!~46C!~4&g!sQ+f0!sP/!~4&g!~4,C!~42C!~4%J!~412lQ!1<47S!1&M-Sh!x0-v!~46d!sF1;!zg?v!~46\!sF1h!zg?v!~46!zg/v!~45!zg0v!1;z:!zg1vQ!1;j3LmQLn!~Tc!xi'1aQSLO1SSi!~\$IQ!#c<$j!{&,!w;/w!~\6d!sF1G!w;?w!~\6\!sF1o!w;?w!~\6V!sF1!#Nk?w!1:+:!w;1wQ!19s3LsQLt!~|kSiQ!w$1!#3++d!#3+,`!#3+,\!#3+,Y!#3+,V!#3++SO!17_2<O1Q!17;'LvQLx!#38j!u81JG!v[,LPQLz!w&3pQJG!#3@%k!sQ+f0!sP/!#3@%k!#3@+G!#3@1G!#3@$M!#3@1<Q!11^'S9!11^&S=Q!11Y=?!11Y'5!11Y&?[QS:QS<Q!1+f$1IfBQ1PQ2eeSSlO2SS!,h=/6?!$$}t<!$$}-;!$$r+!1+l+4!1+l,!$%;+6!3]A,8!$$}/7!$$}1<!$$}1<!$$}WQM7QRmQS!/k=$1Q1QQ1dQHK!$4X,!t<+1m!$4]>!>Ai'3^!t`-!sZA!$9Y,QHPO2O1SSnf>QSlO!1-g&SnO2!13z%=QSmQSnO3!zG$=!tz<=!tzV=!tzTSSoO1!tU$H!1/Q$JP!{e&Ig04V!#G{$!ts%QQSo!16'+!#jl&!0[B%Q1QO2g04V\!xZ$!sL+Sog04W!2{L$fMO2O4O8QJO!11>$j3A1!%3}$j!|2$]QS;!v4'I!{9%2cO2Q!11&$3QJ\f:Q2cQ!10o/<f1QM;!#z_%!10U,!s$,!t0$!10:/!s+$Z!s+$!10%%!s+$\!1-xG]!sLH!1/lc!tl$_!s+$`!s+$a!s+$!1/W$!12D$!0-a$e!sp$gf0O1i2k1sn200112k01021112_1112L!sQ$ki2l3A1!1/b$li2m3A1!1CI$mi2n3Z!1/|%ni2o4C2!tR&o!s+$fi2p3C5!sG%!5jm$pi2q3C!st&qi2r3C4!sY%ri2s4Wlb!11E$si2t3P18!tv$ti2u2P!11$$u!ut+0!vB9i2v2P!xH%v!vH7!sR1w2P!t2%w!sR?2!sR$x2U!%;'$xi2y4UPB!-0:$yi2z4UST!#:&$zi2{3US!s3%{i2|3FR!+Nh$|i2}3Pz!E_/$}i2~3Pz!wf%~i303PinpB2130i315Pstrm!s5$1i322PS!s2$2i333MO!s?%3i341T!s1$4i353MZ!s>%5!s9'63_H!vR$36i373HGR!s3$7i383_H!ul$38!v@D393_H7!sS$9!sSE:3_H6!sS$:!sSE;3_H5!sS$;!sSC!xcD3<3_H4!ss$<!sSE=3_H3!sS$=!sSE>3_H!yf$3>!sSE?3_H1!sS$?!uwE@3_H!s3$3@!sSEA2_H!sR$A!zhD3B3Hfl!xv$Bi3C3HIN!s`$Ci3D4HOUT!s4$D!uDEE5H!zG%013E!tqEF3HPB!sS$F!sSEG3HHD!sS$G!sSEH3HPV!sS$H!sSEI2HW!sR$I!sREJ2HS!sR$J!sREK3Hsp!sS$K!sS=i3L2RF!wB$Li3M2Ch!s2$Mi3N2Cp!s2$Ni3O2Cw!s2$Oi3P3Hol!s}$Pi3Q3Hao!s3$Q!weER4Eout!sT$R!sTES3Ein!sS$S!ubET2Lh!sR$T!sREU2L!v5%U!sREV2Lw!sR$V!{+EW2HC!sR$!x<%=i3X2MF!s2$X!t8C!sL$>!sLH!}_FY3HR!tY%Y!sSC!wNC!sl$@!sLHA!xBEZ2Zs!sR$Z!sxHM!v/HN!sLHO!x/C!v{%i3[2MP!s2$[!w/E\2M!}E%\!tRH!#65E]3Hpb!sS$]!syHA!syE^3Har!sS$^!sSE_3Hsc!sS$_!sS'1!{X<`4El!?JV$3`i3a3Eh!s3%a!xxEb3Ew!sS%b!sS=i3c3HS!#;@$ci3d3HRZ!s3$d!t/Ee2H!#8&$e!u>+0!u>;f5Etx32pB213fi3g4!s4+gi3h5Ehc!s5&hi3i4!s4+ii3j4Rt!s4&ji3k5R!sC+ki3l3Chc!s3$li3m2C!s2%mi3n2C!#As$ni3o2Ce!s2$oi3p3Ct!#AL$pi3q2Ct!s2$qi3r3AGP!s3$ri3s4AG!#E4$3si3t3AG!v3%t!xLEu3AG!zo%u!{uCi3v5Wlbs!s5$3v!s[$Ai3w2AG!s2$!#EWD3x3NZC!se$xi3y3NZN!s3$yi3z3NZE!s3$zi3{2S!z0%{i3|2S!#8B$|!xPE}2Bx!sR$}!sRE~3Rh!t3%~!sSC!sL$l!vjD402R!sx$40!}_Hm!sxE12R!us$41!sxHn!sxE23Rxl!sy$2!sSE33C!sS&3!sSE42Re!sR$4!tzHo!sxE53Co!~p$45!sSE63Rtm!sS$6!tNHp!syE72Rt!sx$7!sxHq!sxE82G8!sx$!#K}D492G1!sR$!#K|D4:2G!s2$4!#K{?!}:$4;3H!#32$4;i4<3Hp!t`%<i4=3Hp!sm%=i4>3Hsg!s3$>i4?3Hl!~O$4?i4@2GA!s2$@i4A2GC!s2$Ai4B2E!~g$4Bi4C3P1!t3%Ci4D3P1!s~%Di4E3HR!sM%Ei4F3HDI!s3$Fi4G1h!s1$Gi4H1!s|%Hi4I1N!s1$Ii4J1E!s1$Ji4K1!sj%Ki4L1X!s1$LpB012Ki4M2m!vW%Mi4N4reg!yZ%No").
Qed.

(* ===== +0x668 -> +0x774: the extra-flags and os bytes, the extra field's length ===== *)

Lemma xfl_range : forall X, 0 <= Defl6w_4.gz_xfl X < 2 ^ 8.
Proof using .
  intros X. unfold Defl6w_4.gz_xfl. destruct (ds_level X =? 9); [lia|].
  destruct (Z.leb Z_HUFFMAN_ONLY (ds_strategy X) || Z.ltb (ds_level X) 2); lia.
Qed.

Local Ltac gx2_di HDI :=
  unfold gzx2_st;
  repeat (eapply DI_put_byte; [| gx1sc | gx1sc | gx1sc | gx1sc | gx1sc]);
  exact HDI.

Lemma gzx2_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (Defl6w_4.gz_xfl X) ->
  ds_gzhead X = G -> gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_pending X -> ds_pending X + 4 <= PBL -> 9 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x65c)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrU.f_deflate + 0x768)) : word) M s6u_rom)
    /\ DI m1 M (gzx2_st h X)
    /\ HREGS R /\ getr R 10 = zw G
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HP HWF.
  ltac2:(KReplay.run1z (kr_t_Defl6x_1 ()) [] "#=-Zp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&!sX$@O1S1AO1S1BpB1000S1CQ1Cg003nS1Dg005NS1EQ!s%'g005lg007DS1Fp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg008MS1Gg009\S1Hf7f6f5O<g00:lS1I!s],5flush!s[$f9O5g00<7S1J!u/%<QS1Kf:g00=RS1LQ!v9$>5S1M!v#$!vL$NO1S1Og00>SS1Pg00>oS1QQ15Q1OO2dO3O2g00?RS1Rg00e^S1Sf7O1O1O3Q1J!uR%B:S1Tf8O1f7O3g00CTS1Uf;f8!u-%f4O6g00DlS1Vf9!s<'!t{$F_S1Wg00@VS1Xg00J0S1Yf;O1O2Q!s?$KKS1ZQ1Yf<O1Q1MQ!w}%[!tc$KhS1\g00LES1]!v[$O1Q1[O2S1^!sf$!sW$1!sZ&_O1S1`Q1^O2S1af4Q1Uf@f=f<f;f:f9!tq$FDS1bg00MdS1cQ1Xf>O2Q1b!sq$Zf>Q!vW&!s%%!vX$dO1S1e!yh%f!td$N@S1g!sP'!z&&h!s6$!yt$iO2S1j!s}&!v^&N]S1k!t,&!yv$lO2Q1XO3Q!t\$O=S1mg00P?S1nfAf>g00QKS1oQ!s%'g00QjS1p!t<%qO1S1rO1S1sQ1kg00RIS1tf:O1Q1gQ!t[&!{V$uO2S1vO2O5!t]$b!w:%S^!sN-1!s%-!uD&wO1S1xO1S1yO1O2S1zO1S1{Q!t2%O2Q1c!s2&Q1zO2!ub&mQ1nfA!vf&!uW$!u6,Q1sO1S1|O1S1}O1S1~O1S20g00T;S21!s}$!tq,Q1XQ!s;&!t:$!s2%Q1j!t:9MQ!wl$2!sC$!v0&UPS23!s\%!uu,!s\3!xX+!uq+24O1S25O1S26O1S27O2Q20f=!tk1f=O2S28Q1cf=!td<u!t\$g00VcS29!uX79!uX-9!tz,!uX9eO1S2:!t]%<!t]2<!sk$f<!v@?!ub+wO1S2;!ud%<O1S2=!s{%;!s{2;O2S2>Q1cf;!s~E1!{>%2?O1!t$%@!wR-X=S2A!wR3!t5%{Q!s@%!u|&A!yj1g00YRS2Bg00ZhS2Cf:O1f=g00\>S2D!vS+!{'2!s%8yO1S2E!tj%F!ts%!s$,S2GO1S2HO2fAO4!tG%\\S2Ig00^2S2J!tG$<fAO3Q!s;$_GS2K!s;$;fAO3O2!s$Gg00`_S2LQ1>Q1>Q2LQ1C!s%$bg00a9S2MQ1ng00b<S2Np,2fxfEQ1LQ1<!x/1!w5%!s+82Q1x!uI'O!u\3!s?'PQ1PO3S2QfCg00c=S2RO5Q!tA'1!tA4!vb+!t5/1Q!t/=S!t/&Tf0Q2RO5S2UO3!x`$!#;aFQ1GQ1HfDf0g04XNS2Vf=fBO2O<!si$!#;a91O5S2W!sH$JQ1=Q1K!u@&5Q1O!t^&XO2S2YQ1RfA!#:|$6Q1!~I$ZQ1Jg00fjS2[g00gJS2\f0g00hQS2]Q2ZQ2XQ!s/%!sy&!z1%4O1S2^O1!t-$!sG325!s?:11Q!#3m$_!s`;;!s?&g00i1S2`Q2ZO1O3!s$'S2a!yd$iQS2bO3S2c!uk,3f1O2S2dQ1KfGf1O2O3!#@O$i201rpB1120!zO'i211MpB0121O2i221R!s3$2O2f0Q!#;e$@O!#;e,AQ1fO2Q!#:{/Q1kfAQ!#:n-!#3%%DfA!~_%Q1tf=!~Z9!s@%O!#9F&=!#9F5D!tG&lO2Q20Q21!sX$!#8y3=!#8y,=!#8y5!sm&!#8q+Q23!td3!sO0!#8G%@!#5k1!v-$cf@!t/&S2e!ty5!#8G$Q29!ty79!ty-9!tP,!ty6!#8:%?!tP2?!tP%?!tP+f!sa5!#7x%>!sa2>O2S2gQ1cf>!sd+h!sd5!#7a'Q2A!x$;!s@%!u>&A!x$22BQ2Cf=O1f@Q!#7M$=O1Q2HO2fDO4!sH$IQ2J!sH$?fDO3!s6$K!s6$>fD!#6NJ!t\'ZfB!zW:B!zW7EfB!zW,>!zW<>!zW->!zW6E!tG&!zW,>!zW7>!zW->!zW6!sm&!zW1>!zW6!sO'!zW&A!xJ2A!y,%A!t/;!zT-!tv69!tv-9!tM,!tv6:!{~0!{e/!sH'=!zv0!z]/!sH'!yw0>!yw<!ta,A!wH2!yw%>O1fA!yw&>!yw'E!yw/>O1f@fE!yw+>!z/$E!ywIQ!#=@6Q2MQ1n!#;s'IQ2QfGQ!#</$!#;'UHf0Q2VfAfF!#:~&!#:b-!#:J$EO1O3Q2ZQ!#85'!#8+$K!#8+-!#8#0!#7z&!#7u-!|7$D!|7:E!|77HfE!|7,A!|7<A!|7-A!|76HQ1Z!t/'!|7%A!|77A!|7-A!|76!sm&!|71A!|76!sO'!|7&D!|72D!|7%D!#5X'i!ty5!|:,!ty69!ty-9!tP,!ty6!|:&C!tP2C!tP%C!tP+j!sa5!|S&B!sa2B!sa%B!v<<!|i0A!|i<!u8,A!wz2!|i%AO1fD!|i&A!|i'H!|i/AO1fCfH!|i+AO1fBfH!|iJ1!z:-F!z:7IfF!z:,B!z:<B!z:-B!z:6IQ1Z!t/'!z:%B!z:7B!z:-B!z:6!sm&!z:1B!z:6!sO'!z:&E!x,2E!x,%E!t/;!z7-!tv69!tv-9!tM,!tv6:!{a0!{H/!sH'=!zY0!z@/!sH'!y`0B!y`<!ta,A!wH2!y`%BO1fE!y`&B!y`'I!y`/BO1fDfI!y`+B!yp$I!y`G!#7IFMQ2QfK!#7I\L!#7I$EfJ!#7I<I!#7I9O!#7IP!{x'H!{x7LfI!{x,E!{x<E!{x-E!{x6LQ1ZfI!{x/E!{x7E!{x-E!{x6!sm&!{x1E!{x6!sO'!{x&H!{x2H!{x%H!#5b'k!ty5!{{,!ty69!ty-9!tP,!ty6!{{&G!tP2G!tP%G!tP+l!sa5!|<&F!sa2F!sa%F!v<<!|R0E!|R<!u8,A!wz2!|R%EO1fH!|R&E!|R'L!|R/EO1fGfL!|R+EO1fFfL!|RH!u++MfJ!yx,F!yx<F!yx-F!yx6MQ1ZfJ!yx/F!yx7F!yx-F!yx6!sm&!yx1F!yx6!sO'!yx&I!wk2I!wk%I!t/;!yu-!tv69!tv-9!tM,!tv6:!{G0!{-/!sH'=!z?0!y~/!sH'!yF0F!yF<!ta,A!wH2!yF%FO1fI!yF&F!yF'M!yF/FO1fHfM!yF+F!yV$M!yFE!#6pFQQ2QfO!#6p\P!#6p$IfN!#6p<M!#6p9S!#6pP!wD$OfL!{^,H!{^<I!{^-I!{^6PQ1ZfM!{^/I!{^7I!{^-I!{^6!sm&!{^1I!{^6!sO'!{^&L!{^2L!{^%L!#5-'m!ty5!{a,!ty69!ty-9!tP,!ty6!{a&K!tP2K!tP%K!tP+n!sa5!{z&J!sa2J!sa%J!v<<!|80I!|8<!u8,A!wz2!|8%IO1fL!|8&I!|8'P!|8/IO1fKfP!|8+IO1fJfP!|8F1!yU1J!yU-J!yU6QQ1ZfN!yU/J!yU7J!yU-J!yU6!sm&!yU1J!yU6!sO'!yU&M!wH2M!wH%M!t/;!yR-!tv69!tv-9!tM,!tv6:!z|0!zc/!sH'=!yt0!y[/!sH'!x{0J!x{<!ta,A!wH2!x{%JO1fM!x{&J!x{'Q!x{/JO1fLfQ!x{+J!y3$Q!x{C!#63FUQ2QfS!#63\T!#63$MfR!#63<Q!#639W!#63P!{;-L!{;-L!{;6TQ1ZfQ!{;/M!{;7M!{;-M!{;6!sm&!{;1M!{;6!sO'!{;&P!{;2P!{;%P!#4@'o!ty5!{>,!ty69!ty-9!tP,!ty6!{>&O!tP2O!tP%O!tP+p!sa5!{W&N!sa2N!sa%N!v<<!{m0M!{m<!u8,!sL&!{m2MO1fP!{m&M!{m'T!{m/MO1fOfT!{m+MO1fNfT!{mD!u$+UQ1ZfR!y,/N!y,7N!y,-N!y,6!sm&!y,1N!y,6!sO'!y,&Q!vx2Q!vx%Q!t/;!y&-!tv69!tv-9!tM,!tv6:!zT0!z;/!sH'=!yL0!y3/!sH'!xS0N!xS<!ta,!sL&!xS2NO1fQ!xS&N!xS'U!xS/NO1fPfU!xS+N!xc$U!xSA!#5@FYQ2QfW!#5@\X!#5@$QfV!#5@<U!#5@9[!#DMUWQ1ZfT!zk/P!zk7Q!zk-Q!zk6XQ1ZfU!zk2Q!zk6!sO'!zk&T!zk2T!zk%T!#3H'q!sa4!zn-Q!zn7!ty,9!tP,!ty6!zn&S!tP2S!tP%S!tP+r!sa5!{/&R!sa2R!sa%R!v<<!{E0Q!{E<!u8,!sL&!{E2QO1fT!{E&Q!{E'X!{E/QO1fSfX!{E+QO1fRfX!{EB!vg01fR!xb-R!xb6YQ1ZfV!xb2R!xb6!sO'!xb&U!vU2U!vU%U!t/;!x_-R!x_7!tv,9!tM,!tv6:!z10!yp/!sH'=!y%0!xh/!sH'!x00R!x0<!ta,!sL&!x02RO1fU!x0&R!x0'Y!x0/RO1fTfY!x0+R!x@$Y!x0?!#4MF]Q2Qf[!#4M\\!#4M$UfZ!#4M<Y!#4M9_!#BgV!zH$T!zH-T!zH6\Q1ZfY!zH2U!zH6!sO'!zH&X!zH2X!zH%X!~Z+s!sa4!zK-U!zK7U!zK-U!zK6!tP'!zK&W!tP2W!tP%W!tP+t!sa5!zd&V!sa2V!sa%V!v<<!zz0U!zz<!u8,!sL&!zz2UO1fX!zz&U!zz'\!zz/UO1fWf\!zz+UO1fVf\!zz@!t|+]Q1ZfZ!x:2V!x:6!sO'!x:&Y!v,2Y!v,%Y!v,4!s^&!x7-V!x77V!x7-V!x76!tM':!ya0!yH/!sH'=!xY0!x@/!sH'!w`0V!w`<!ta,!sL&!w`2VO1fY!w`&V!w`']!w`/VO1fXf]!w`+V!wp$]!w`=!#3ZFaQ2Qf_!#3Z\`!#3Z$Yf^!#3Z<]!#3Z9c!#A%U_Q1Zf\!yx2X!yx6`Q1Zf]!yx+\!yx2\!yx%\!}b+u!sa4!y{-Y!y{7Y!y{-Y!y{6!tP'!y{&[!tP2[!tP%[!tP+v!sa5!z<&Z!sa2Z!sa%Z!|,4!s^'!zR0Y!zR<!u8,!sL&!zR2YO1f\!zR&Y!zR'`!zR/YO1f[f`!zR+YO1fZf`!zR>!tz+aQ1Zf^!wg+]!uZ2]!uZ%]!uZ4!s^&!wd-Z!wd7Z!wd-Z!wd6!tM':!y60!xu/!sH'=!x-0!wm/!sH'!w50Z!w5<!ta,!sL&!w52ZO1f]!w5&Z!w5'a!w5/ZO1f\fa!w5+Z!wE$a!w5;!~_GeQ2Qfc!~_]d!~_%]fb!~_=a!~_:g!~_VcQ1Zf`!yM+_!yM2`!yM%`!|d+w!wu,dQ1Zfa!yP/]!yP7]!yP-]!yP6!sm&!yP'!tP3_!tP%_!tP+x!sa5!yi&^!sa2^!sa%^!{Z4!s^'!z#0]!z#<!u8,!sL&!z#2]O1f`!z#&]!z#'d!z#/]O1f_fd!z#+]O1f^fd!z#<!u</a!u<%a!u<4eQ1Zfb!wF/^!wF7^!wF-^!wF6!sm&!wF'`!}N&w!sH5=!wh0!wO/!sH'!vo0^!vo<!ta,!sL&!vo2^O1fa!vo&^!vo'e!vo/^O1f`fe!vo+^!w#$e!vo9!}nGiQ2Qfg!}n]h!}n%aff!}n=e!}n:k!#J'Wfc!y/%c!|$+y!wW,hQ1Zfe!y2/a!y27a!y2-a!y26!sm&!y2'c!xh&!t75!y2'b!}92b!tr%b!z{4!s^'!yH0a!yH<!tw,!sL&!yH2aO1fd!yH&a!yH'h!yH/aO1fcfh!yH+aO1fbfh!yH:!tv+iQ1Zff!vg/b!vg7b!vg-b!vg6!sm&!vg'd!vE2d!vE%d!vE4!s^'=!wG<!sH'!vg0b!vg<!tw,!sL&!vg2bO1fe!vg&b!vg'i!vg/bO1fdfi!vg+b!vw$i!vg7!}/GmQ2Qfk!}/]l!}/%efj!}/=i!}/:o!#;wUkQ1Zfh!y#/d!y#7e!y#-e!y#6lQ1Zfi!y#+g!y#2g!y#%g!~:+z!sa5!y&&f!sa2f!sa%f!yb4!s^'!y@0e!y@<!u8,!sL&!y@2eO1fh!y@&e!y@'l!y@/eO1fgfl!y@+eO1fffl!y@8!v]2f!v]-f!v]6mQ1Zfj!v]+h!uz2h!uz%h!uz4!s^'=!w=0!v|/!sH'!vD0f!vD<!tw,!sL&!vD2fO1fi!vD&f!vD'm!vD/fO1fhfm!vD+f!vT$m!vD5!|\GqQ2Qfo!|\]p!|\%ifn!|\=m!|\:s!#]jY9fh!x\-h!x\6pQ1Zfm!x\+k!x\2k!x\%k!|;+{!sa5!x_&j!sa2j!sa%j!y?4!s^'!xu0i!xu<i!xu-i!xu6iO1fl!xu&i!xu'p!xu/iO1fkfp!xu+iO1fjfp!xu6!tr+qQ1Zfn!v5+l!uR2l!uR%l!uR4!s^'=!vm0!vT/!sH'!ut0j!ut<j!ut-j!ut6jO1fm!ut&j!ut'q!ut/jO1flfq!ut+j!v+$q!ut3!{iGuQ2Qfs!{i]t!{i%mfr!{i=q!{i:w!#9GUsQ1Zfp!x4+n!x42o!x4%o!{C+|!wm,tQ1Zfq!x7+!sa3n!sa%n!xo4!s^'!xM0m!xM<m!xM-m!xM6mO1fp!xM&m!xM't!xM/mO1foft!xM+mO1fnft!xM4!u4/p!u4%p!u44uQ1Zfr!ul+o!z}&|!sH5!uV0n!uV<n!uV-n!uV6nO1fq!uV&n!uV'u!uV/nO1fpfu!uV+n!uf$u!uV1!z{GyQ2Qfw!z{]x!z{%qfv!z{=u!z{:{!#KMXr!wn%r!z_+}!wO,xQ1Zfu!wq+r!wq&!sH6!wq0q!wq<q!wq-q!wq6qO1ft!wq&q!wq'x!wq/qO1fsfx!wq+qO1frfx!wq2!tn+yQ1Zfv!u8+s!|q2s!us%s!zc4!s^'!uN0r!uN<r!uN-r!uN6rO1fu!uN&r!uN'y!uN/rO1ftfy!uN+r!u^$y!uN/!z?G}Q2Qf{!z?]|!z?%ufz!z?=y!z?9p+01@!#6?U{Q1Zfx!wi+u!wi2v!wi%v!wi4|Q1Zfy!wi2u!wi<u!wi-u!wi6uO1fx!wi&u!wi'|!wi/uO1fwf|!wi+uO1fvf|!wi0!u0/w!u0%w!u04}Q1Zfz!u02v!u0<v!u0-v!u06vO1fy!u0&v!u0'}!u0/vO1fxf}!u0+v!u@$}!u0,!yqFp+01BQ2Q!xU$!yw\p+01A!yz%yf~!yz=}!yz=D!#5>Xy!wT%y!wT3!t`$Q1Zf}!wW2y!wW<y!wW-y!wW6yO1f|!wW&y!wW&!t5$!wZ/yO1f{!s<%!w]'yO1fz!s9&O!#4y2!wF%1Zf~!tv2z!tv<z!tv-z!tv6zO1f}!tv&z!tv-B!tv/zO1f|!s<%!tv'z!u1'B!tv'!yVJF!yV&D!yV`E!yV%}p+01C!yY<!tn%!y\<H!#4XT!u0%1Z!yH%!wK1|!wK<}!wK-}!wK6}O1!sw&!wN$}!wN-!${%/!sN&@!s?%!wQ'}O1f~!s9&O!#412!tN$~!tN-~!tN6~!s~%B!tN&~!tN-F!tN/!sN&A!s?%!tN'~!td-F!tQ%!xzJJ!xz&H!xz`I!xz$!u7$p+01G!x}@F!x}=L!$M0X2!v,$!$vc,!s5&!w+3!to$!vI%!$p2%!s8&!w2+!$p8-!sT-D!sB%!w5&!s?-C!s?&!t54C!sF%F!t5,C!t5-J!t52!sT&E!sB%!t5-C!tN-JO3!xELN!xE&L!xE`M!xE+Fp+01K!xE@J!xE=P!xEP!vb+E!us%H!vb,E!vb-L!vb2F!sT&!u/$!vb/!s?&G!s?&!wo&!s]'G!sD%Ip+01N!s]/G!sv-!s?$!w?HR!w?&P!w?`Q!w?+!tr$O!w?@N!w?=T!w?Q!v2'I!uq%!x&%!v2/J!s?-QO3g00j1!ws&K!sA%N!ws,K!ws-Rf5Q1Pg00kJS2~p-0Q1EQ2`g00kfS30O1g00lRS31Q!s3&m2S32Q1Ef1O2S33g00mPS34Q1E!sE%nS35g00nRS36!s;'o=S37g00o\S38Q38g010<S39g010\S3:Q!sQ&Q37Q!sG$Q!sB$1@S3;!sB;dS3<Q1Eg012OS3=Q1EQ1XO2S3>g0132S3?g013YS3@!sA$3O2S3AO4g014<S3BO7S3Cg014\S3D!t27f3O6S3EO7S3Fg015@S3GQ38O1Q3CO8g015b!s],9O2S3Hg016Df0f2g0176S3IQ2[g017PS3JO2S3KQ1J!s9%80f0f2O2Q3JO3dg018\!u7%f1O3O4S3Li234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yK$6i274__p!s4%7S3M!xF&!#7>%Xf0O2S3N!x1%O!s:&!s3$P!zP-6!s+$7S3Qf0Q1c!|K%1j!yN%Pf[O3i287__arith!tU$8i29;liafast_de!ty%9O6!un+9;S3RQ1X!|+%2Q1?Q31!vb%2[!zn,Q3JQ2bi2:1oi2;1ln10112:00021012;00O3p+01FQ1!}B$Pp+01O!s{$p+01Mp+01!$lu&!%b3$1;1S3Sg01;HS3T!s<%O2S3Ug01;hS3V!s9%f1f0!y:$<HS3WO3S3Xg01=aS3Yg01>kS3Z!#@o%Tf2O2f1!}y'i2<1w!vN$<!s+$:Q1bg01@ES3[!~Z$E!v]&XO3O1Q3YQ3!sm$Q!}L,!$V|&!sy'Q1b!v;+1J!vI-O1S3\!~o&NO1g01@^S3]!sE'!xK%^O3!t4/1Zg01A@S3_g01A`f1O1O!%UG$3O!xg$`!#4;/;!tH/3\!#3k%NO1Q!t#1PQ!s_3!#@pMX!#78%V!#78_W!#78'!xt$U!#78?T!#78<Z!#@pPEQ1EQ3X!v%%!y&&V!y&1!x}2Q!xx/S!xx4T!xx,Q!xxA!xk+Q!wV4TQ!x7H!s_5S!x78g01C6!w;&3HWFO2S3a!#3L&!yR%Q!%gv'O2S3bQ1c!s8,!%dJ,9O1S3cO2S3dO2O2S3eg01D!v%$!x&$U!u4$!tX$p+0!ws%LO6!|T%EbS3f!tB$!w,%!%Zd0_O1S3gO1S3h!|&%iO2S3jp,1SO!%iQ$Zp,1Sg01F<O2S3k!sj$!#DF&!t#%3jg00A4S3lp,1p!#F,$WQ1ZQ!s7'g01G@O2S3m!sd-aQ!te/WQ!tH%ng01HHS3o!sq3!s7&!%jv$3p!sZ$!yu%1000!t_2n!u6,!u$%W!sG3Q!t{1!th%W!th7X!th$Q!t`1!tO%X!tO/!}nJ^!}n&\!}n`]!}n+!s'$[!}n@Z!}n=`!}nP!v5/Y!v5$!w-3Y!w-1!sQ%Z!v`&!w86Z!w87[!xz&q!w;8[!w;0!xA,q!t/8[!t/7\!xA=\!t+,!x?Jb!x?&`!x?`a!x?+!tp$_!x?@^!x?=d!x?\]!wl=]!vc7_!vc=_O2O2S3r!tT%f0Q1PQ2~!#GB$Q30O1Q!#G8%Q33Q!#F|%Q35!#Dw6Q!#FB8Q3<Q1EQ!#F8%`O2S3sQ3?g01IUS3t!sB$A!sE'[O2S3uO3O4Q!#F9$vQ!#Ed'vO8Q3HQ3L!#DY$!#DM$!#DD$!#D<$!sh$WQ1`Q1\f0Q!yg'!s8'!%xW%3w!yL'!#D'$f0!#7o+p+01TO2!#Cj$!#C[%1Q3rg01J8S3!y[$c!y`$!xw$!v}&`Q2!vc$y!#[M&3p!z]$!#[P$S3zp+01[g01KQS3{!sX$!wA$!y6$!w{$!sV$Q22Q1[Q3yp+01Vg01P6S3|Q1JQ3UQ!#C?&Q1XQ1[O4S3}!s:,!s_$O4S3~O3!xg$!sY2lQ1lO4S40Q3~O3S41!sK-~!s:&2!s_627!s_&3Q!t%;u!tH%44!sH;2:!sj&5!sH<=!sH&6!sH<@!t4&7!sH$g01MES48!|<'O2S49O2S4:O2Q3|Q41Q4:g01LkS4;Q42Q49Q3I!ud%O2!%j0$Q3S!uu'WO3e!{]I!{F>g01NIS4!{Q%!{5'22O2O3S4=g01MbS4>Q4=!{@&!{0F!%IS$Zf0!yu%4?Q4?O3!zs'!zD$O1!zi0;!}t}>g01NlS4@Q3A!}S'4A!}S,!scAQ3?!uq,!}}CS4B!up$c!#O#&4C!}{$XQ1Zf1!v'&D!}{1S4E!v1&p+01Q!}y1!v4|!x]21fO2O3!#52$OSS4FQ!#5N+hO2S4GQ1<O3S4H!v`+I!v`I!t7%4=Q3u!t/$Q!si+!#5jJZf0!%`X+S4J!s;%Q4DQ1[!s<&!#5k0!vk+M!vk3!#Ck$yQ3_!&'&$4K!sg&efrO;!#jA+bQ!#5h$3zO5Q!#6:$dp!#6?'!#6:%aQ27O2S4LQ20!#5p'\Q!#5}$ap!#6&5!#4D$Q4Lp!#Eb$!#5x'}Q43!#3E-40!s7$S4M!#5E/!s:%N!sN-3!s:&O!s:-4!ss35!s736!s737!s7%!#4F+S4PO2S4QO2S4R!#4I%MQ4R!s/$NQ4QQ4;Q4OQ4P!#4M%43!#4M&!#4O'43!#4Oi!zk327!#4J$SQ4>Q4S!#4EW!x$$TQ4T!#4E0c!#4En!#3kQS!{~N!#3^1!uD$U!{n7!zp$R!#3[l!~URS!#3K&lO2S4V!~`V!~N,U!%[p%j!u^<N!~N84LQ3_Q20O1S4W!~N+o!~N/cQ!}|,!~P+ep!~U+!~P&!$]@$S4X!$MM$!~7$!#BX$]!~U&!#B;$p!~Z1!#?Q$Q4Xp!#OO$!~U/4!~U34O3S4Y!~U1!s:$Z!~U1!s:$[!~U1!s:$\!~X14!~X34!~X34!~X-S4]O2S4^O2S4_O2S4`!~[&YQ4`!s/$ZQ4_!s/$[Q4^!~d$\Q4]!~d'4!~d,!~f,4!~fz1u!~f%a!~f$a!~fW!x>%bQ4b!~f1d!~f~!~fCa!~f\!uD%c!|-7!{-$S!~f~!~fAa!#>=X!~[,c!#>'>!uS$O!~[9XQ!#={,h!~S/dQ!~#2O5g01PP!#Ls%_O1Q1v!vB&!v?2g01Q7S4d!ul&!zzG3>Q4@Q!#B7$4GQ10Q1:O1O3S4e!zwB!#D}$Q1vO2f0!uY%i2=7!#l2%!s7$=!#Ud%!xy%k!u80O2S4!$YG$Q4f!$QN'!sJ'`!sJ&!tq$IQ1Ef0O2!|0%f0!sM,!$c]'3g04Y!w6$gO1!tB-S!s9&!t7%!s5+!#b=&lO2S4gO2!#nW$!#W^Sjp+01ip+01hO<!#bO$QUS4hQ1n!&>,92!s;92_!&<n14iO1S4j!s<3k!s}71Q!sO5l!&?U;4i!sR1O1S4mg01RV!ue=O6S4n!v21Q!#Dj$!ux%O;!us%S_S4o!v`Pk!sk$g01ThS4p!ss%1g01VBS4q!s5,WZS4r!s5,Y2S4s!s5&O?!#[j&Eg01ZJS4t!s@&Q4t!#h-&3!sJ/[dS4u!sJ+u!sJ-!#7#$]!sB'!#hn+!$6JPo!#^S%m!#^S_n!#^S'gp+01l!#^S?k!#^S;21!#^SO!z{%4kQ4lQ4mQ!xe:l!tB%;Q1bQ!x`Rn!v8%!x[%lO1Q!xV%!s0$r!s0+s!s0&!xL-Q!xG%l!xG:Q!xB%l!xB>l!xB8!u9Uo!u>$!u9&m!u9+m!u9+m!u9+m!u97m!u9Am!u9>m!u95!zSI23!zS%21!zS_22!zS+kp+0!y`$!zS=o!zS=5!zSQ!wfP21!ti$!wf&o!wf+o!wf+o!wf+o!wf620!wf@!sE%!wf9!sB$!wf3!t+21!t+A1!t+>1!t+3!xjJ7!xj&5!xj`6!xj+op+024!xj?23!xj=9!#{uP!vY-3!vYA4!vY>4!vY4!sc25!sc>5!sc1!w<J;!w<&9!w<`:!w<'23p+028!w<@7!w<==!w<Wu!s{&!v8<8!v81g01]A!#97E2:!xw%=!#Am&^FS4v!s_/!sK%!v;'+029O8!sQ%_QS4w!#GR$!sH&!sD$4!sD%`[S4!wD$9O1!s8%b2S4y!sV-p!sV0c;S4z!tt,+02:!wm$g01dBS4{!t4+g01eFS4|!x3%!s?&!#}0/3Q1=!$'0&B!sv%f0O1Q3GQ1AO1S4}O3O1S4~!sK,+02<f!~P$!sB$!wc%i2>1x!wh$>!wh'O!#:I+!vD4;!vD/:!vD$Q!v?+;!v?':!$AP$!v:%:!#GJ$!v5+;!se,!sL%!v01;!uj/!sx$Q!u~1;!u~5!u\2=!u\4!uW5!|eJ@!|e&>!|e`?!|e+8!tn$!|e@<!|e=B!#:gP!x+4=!x+/<!x+2>!x+'=!x+/=!x+2>!se'=!x+8>!wp/>!x+6>!x+D@!x+G!u//?!u/'>!u//>!u/2?!u/'>!u/8?!ts/?!u/6?!u/DA!u/D!z3JD!z3&B!z3`C!z3+<!tl$!z3@@!z3=F!z3Q!w\'A!w\'@!w\/A!w\2B!w\'A!w\8B!wH/B!w\6B!w\DD!w\E!tl+B!tl2C!tl'B!tl8C!tX/C!tl6C!tlDE!tlB!yHJH!yH&F!yH`G!yH+@!tj$!yH@D!yH=J!yHQ!{Z%!wA2F!wA'E!wA8F!w,/F!wA6F!wADH!wAC!t]/G!t]'F!t]8G!tI/G!t]6G!t]DI!t]@!xvJL!xv&J!xv`K!xv+D!th$!xv@H!xv=N!xvQ!w2'I!w2'H!w28J!vv/J!w26J!w2DL!w2A!tB5K!t-/K!tB6K!tBDM!tB>!xLJP!xL&N!xL`O!xL+!s5$M!xL@L!xL=R!xLQ!vo1M!v[/N!vo6N!voDP!vo?!sn+O!t&6O!t&DQ!t&<!wqJT!wq&R!wq`S!wq+L!td$!wq@P!wq=V!wqQ!vC$Q!vW6R!vWDT!vW=!sl+S!slDU!sl:!wCJ!$Sw%2!$Sw_2!$Sw'2P!tb$!wC@!$Sw<2Z!wCVU!vADX!vA:fV!#]WRX!uc$!#]W$2VO!#]W%!s0%r!s0+s!s0&O?!#Qf$fNS50!#7W%Xg01gQS51!u%'!$S9&oQ1!$Pb$hYS52Q1E!t4&WO1O2g01ikS53!s=2O7Q1bQ!t&0k=S54!t&'hQ1qQ!ss&q!s\+Q!sn&q!sn?lCS55!sn7r!sn4r!sn1g01mIS56!ss'!$HJ'!vt&1S!v@&WO1!$T|&nTS57!sW'!sN$!sJ-!#Ug%o]S58!sG83!sG$211S59!x=PY!to%!sp,<g022>S5:!sT$!w1,!vK,!ue,!s]-5!zc'!#:?M]!}/&[!}/`\!}/+Up+02Z!}/@Y!}/=!&&;P!y@+ZQ!{/;Q!{&/Y!yE/!s8,!z52[Q!zx>Z!zx4Z!si9!zs=Z!zs4!si/!zn'[!zn<Z!zn&Q!zi+[!zH/Z!zi&Q!zd%!sB4!xM$!z_R\!t`%!sk,<Q!zZ1Z!zZ+Z!zZ+Z!zZ+Z!zZ4!vK/\!w6?[!w64[!w66\!w6?[!w64[!w66\!w6<[!w64\!vr/[!w61!sB4!w6W]!t`%!sk,!w63[!w6+[!w6+[!w6+[!w61!~hJa!~h&_!~h``!~h+Yp+02^!~h@]!~h=c!~hY^!yc?]!yc4]!yc6_!yc?^!yc4^!yc6_!yc<^!yc4_!yG/^!yc1!sB4!ycW`!t`%!sk,!yc3^!yc+^!yc+^!yc+^!yc2!vI/`!vI?_!vI4_!vI6`!vI<_!vI4`!v,/_!vI1!sB4!vIWa!t`%!sk,!vI3_!vI+_!vI+_!vI+_!vI/!}+Je!}+&c!}+`d!}++]p+02b!}+@a!}+=g!}+Yb!xv?a!xv4a!xv6c!xv<b!xv4c!xZ/b!xv1!sB4!xvWd!t`%!sk,!xv3b!xv+b!xv+b!xv+b!xv0!u\/d!u\<c!u\4d!u@/c!u\1!sB4!u\We!t`%!sk,!u\3c!u\+c!u\+c!u\+c!u\,!{RJi!{R&g!{R`h!{R+!}e$f!{R@e!{R=!%}RP!x1+f!x1<e!x14g!wm/f!x11!sB4!x1Wh!vm%!sk,!x13f!x1+f!x1+f!x1+f!x1-!u-/h!tj/g!u-1!sB4!u-Wi!sp$!sk-!u-3g!u-+g!u-+g!u-+g!u-'!z7Jm!z7&k!z7`l!z7+!|H$j!z7@i!z7=!%zZP!w[+j!w?/i!w[1k!sB/j!w[Zl!vA%!sk,!w[3j!w[+j!w[+j!w[+j!w[+!te+l!te/k!teZm!sp$!sk-!te3k!te+k!te+k!te+k!te%!y@I31!y@&o!y@_30!y@+!{O$n!y@@m!y@<33!y@Q!w:$n!w:/m!w:Y30!uz%!sk%n!w:6n!w:+n!w:+n!w:+n!w:&!tGU1!tL$!sm&o!tG6!$<]'2!$<]'2!$<]'!sX$5!xYJ5!xY%33!xY`4!xY+mp+032!xY?31!xY=7!xYQ!vtQ3!ti$!vB%!tS$!$5l$23HS5;!sG$O1Q1b!sz&!s6+Q4zg024WS5<!t1@!t#&2O1O8!v2$!si%!vm$4{!s3$g025aS5=!s\'O2S5>Q1GO!#dW535!#rJ@!y#0!ty$!y#$!s0%r!s0+s!s0&!y#L9!y#&7!y#`8!y#'!{2%6!y#@5!y#=;!y#M!sJ%f0Q!x;%5!x;26!x;'Q!x6I5!x6'7!sd%!x6-6Q!w|=8!#wHB!t`,7!t`R6!t`'!te%!t`/7!t`>9!#su>!y\17!y\+7!y\+7!y\+7!y\N=!y\&;!y\`<!y\+5p+03:!y\@9!y\=?!y\U!wm,9!wmR9!wm'!zE$:!wm/:!wm><!#xdB!tNK:!tN'<!tS$!tN/;!tN>!$>z<!y;2;!y;+;!y;+;!y;+;!y;NA!y;&?!y;`@!y;+9p+03>!y;@=!y;=C!#3qU!w[L<!w['>!tT%!w[->!w[>@!#z4D3?!sf>!$=0:!xA2?!xA+?!xA+?!xA+?!xANE!xA&C!xA`D!xA+=p+03B!xA@A!xA=G!xAW!vs$A!vs>D!vsIB!vs+B!vs+B!vs+BO1O5f0!sZ2C!sZ+C!sZ+C!sZ+CO!&H7&JQ1E!#r3-3DO1O2Q1\Q1h!$Tj,2S5!$Ce%!sX0q!sX,!$U>7!#]N,!sM'u!sM2g026>S5@g027LS5A!tp&DO1O1Q!s5%!sW&1S5B!t'/1ZQ3_g028eS5CQ1Eg029ES5D!sh/O2O1S5Eg02:`S5F!sA/S5GO2!sk%Q!sf$Q!sa%!t<'!sa%HQ!s\%!s<,S5I!tT&WQ1XQ!sl%WQ5HQ5E!y&'O!#SRK3!%qs%3!%qs_3!%qs'3!yo$!%qs?3!%qs<3!%qsQ!yT4!'S,$!yB=G!yBIG!yB9Q5@Q!y8+G!y8%!y%5!x<0!sO'!x<%JQ!xr+!s<$S5KO2Q!x?2K!x?,J!x?0!uH8H!uHIH!uHFH!uHKH!uH,L!uH,!s<$S5M!uH5M!uH,L!z_T!%t5%3!%t5_3!%t5'3Fp+03!%t5?3!%t5<3P!z_]q!t%'!wuFK!wuFK!wuKK!wu,N!wu,!s<$S5O!wu5O!wu,N!z=>!tw$L!twFL!twKL!tw,P!tw,!s<$S5Q!tw5Q!tw,P!ylR!%vb%3!%vb_3!%vb'3Jp+03!%vb?3!%vb<3T!yl]r!t%'!wLCO!wLKO!wL,R!wL,!s<$S5S!wL5S!wL,R!yC2!tN/P!tNKP!tN,T!tN,!s<$S5U!tN5U!tN,T!xrPV!xr&T!xr`U!xr+Np+03S!xr@R!xr=X!xrS!v{/R!v{KS!v{,V!v{,!s<$S5W!v{5W!v{,V!~f3!t/8T!t/,X!t/,!s<$S5Y!t/5Y!t/,X!x&NZ!x&&X!x&`Y!x&+!wd$W!x&@V!x&=\!}vV!v\8V!v\'!vY,!s9&!vV3!sE'W!sE&!vb%!sx5!sF&!s&$2!sf6X!sfBX!sf,!waJ!%k;%3!%k;_3!%k;'3!s'$!%k;?3!%k;<3!%k;P!v;2Z!v;B[!v;,g02<=S5Z!#7A,p!u|$!sg%E!$&<'3^!$@+;f0!$?t-3!$4<%i2?1z!tr$?frQ5?fEO6!st,]!$@z=?!su0!tX$O7Q!tr0q!t7+!tr0_!$661!th,!sW$!$5;%!tc&o!#@^+fB!tj/!$6|3!sN+!st0]!tg7r!t6+!tg0!$3i2!tg,!sW$_!tg0l!#;Y+f?!tg/!$7z3!sN+!st0!u]&g02<Y!z{C!+Pg'ra!{0/,2HH!zw%!}1&G!sD$!yj$!sN&!%yp&2EO1S5[O2S5\O2S5]O2S5^!sa-Xp,1SO2S5_!s5$Zp,1SQ!+U=@2^!z`$!s$2S5`O2Q!t4%aO2S5b!t4'c!{e$!yg&!{_%1!$Gt,5?!s^&O2S5c!ti/!xX+!s[,4!s[7d!s[15!s[3!w]+!#UW$!#@`'2!sj-e!sj0!%oz+S5!%tK$p!uQ&gO2S5h!sS1!%q#'S5i!tB&!s:'!vi&2<O1S5jO1S5kO2S5l!st&mO2S5n!st/g02=lS5o!xu$!u;/!s8'Q5IO2S5p!u0+q!sb/?2S5r!sb+S5s!wE$ZQ!s;+!{q&5B!ut0tO2S5uO2S5vO2S5wO2S5xO2S5yO2S5zO2S5{!#88$5^Q5{!#7[If!#7[%d!#7[_e!#7['^p+03c!#7[?b!#7[<h!#v<P!u^$1bQ5bQ5z!ugJj!ug&h!ug`i!ug+bp+03g!ug@f!ug=l!ugQ!u^$1bQ5cQ5y!ugJn!ug&l!ug`m!ug+fp+03k!ug@j!ug<40!ugQ!u^$1bQ5dQ5x!ugI42!ug%40!ug_41!ug+jp+03o!ug@n!ug=4!ugQ!u^$1bQ5eQ5w!ugJ6!ug&4!ug`5!ug+np+043!ug?42!ug=8!ugQ!u^$1bQ5hQ5v!ugJ:!ug&8!ug`9!ug'42p+047!ug@6!ug=<!ugQ!u^$1bQ5nQ5u!ugJ>!ug&<!ug`=!ug+6p+04;!ug@:!ug=!&lQP!u^%1bQ5qQ5t!ugJ!&h5%4!&h5_4A!ug+:p+04?!ug@>!ug=!&h>P!u^$g02@7!#Djd!#D+$!sN%O2S5|Q1W!s6'Q1M!+mm$5}O2S5~O2p+02B!$m[Q4C!w6%4p!vP$!#qu&!s0%r!s0+s!s0&!%L4$!#Gw&4C!$eHG4!+O`$!#K[,!s8%!$Yh04C!$ZS=!si1q!si>!$Q8;!si1r!si36!si+!$IO9!sT$!$IO/4C!sI$!sE-!$Bj+!sB5!{$$!$7XP4D!t`%!sk,!$;N14!#wJ'4!#wJ'4!#wJ'!sX$!$l|U4!%3[%4!%3[_4!%3['4@p+04!%3[?4!%3[<4!%3[P!xz+E!zZID!zZ4D!yo6F!zZ?E!zZ4E!si9!zZ=E!zZ4E!zZ6F!zZ<E!zZ4F!z>/E!zZ1!sB4!zZWG!t`%!sk,!zZ3E!zZ+E!zZ+E!zZ+EO!$l|=4G!w6?F!w64F!w66G!w6?F!w64F!w66G!w6<F!w64G!vr/F!w61!sB4!w6W!w;%!sk-!w63F!w6+F!w6+F!w6+FO!$l|U4!%9M%4!%9M_4!%9M'!#5#$!%9M?4!%9M<4N!~hYI!yc?H!yc4H!yc6J!yc?I!yc4I!yc6J!yc<I!yc4J!yG/I!yc1!sB4!ycW!#6W$!sk-!yc3I!yc+I!yc+I!yc+IO!$l|;4K!vI?J!vI4J!vI6K!vI<J!vI4K!v,/J!vI1!sB4!vIWL!t`%!sk,!vI3J!vI+J!vI+J!vI+JO!$l|S4!%>,%4!%>,_4!%>,'!#3A$!%>,?4!%>,<4R!}+YM!xv?L!xv4L!xv6N!xv<M!xv4N!xZ/M!xv1!sB4!xvWO!t`%!sk,!xv3M!xv+M!xv+M!xv+MO!$l|94O!u\<N!u\4O!u@/N!u\1!sB4!u\WP!t`%!sk,!u\3N!u\+N!u\+N!u\+NO!$l|Q4!%Af%4!%Af_4!%Af'!}e%!%Af?4!%Af<4!%AfP!x1+Q!x1<P!x14R!wm/Q!x11!sB4!x1WS!vm%!sk,!x13Q!x1+Q!x1+Q!x1+QO!$l|74S!tj/R!u-1!sB4!u-WT!sp$!sk-!u-3R!u-+R!u-+R!u-+RO!$l|O4!%DZ%4!%DZ_4!%DZ'!|H%!%DZ?4!%DZ<4!%DZP!w[+U!w?/T!w[1V!sB/U!w[ZW!vA%!sk,!w[3U!w[+U!w[+U!w[+UO!$l|24W!te/V!teZX!sp$!sk-!te3!%FM'4!%FM'4!%FM'!sX$!$l|K4\!y@&Z!y@`[!y@+!{O$Y!y@@X!y@=^!y@Q!w:$Y!w:/X!w:Z[!uz%!sk%Y!w:6Y!w:+Y!w:+Y!w:+YO!$l|Y4\!tL$!sm&!%>v54!%>v'4!%>v'4!%>v'!sX$!$TmI4`!xY&^!xY`_!xY+!zf$]!xY@\!xY=b!xYQ!vtQ^!ti$!vB&\!$l|%!$gb$4^O!$gb/!s6&!$[4K4]!$[4%4_!sd%!vc$4{!vx%!$VW;4`!$l`M4!%9f'4!%9f'4!%9f'4^!xcNd!xc&b!xc`c!xc+!zn$a!xc@`!xc=f!xcM!sJ%f!$l`%4`!w|2a!w|R`!w|'b!sd%!w|-a!w|>c!$l`K4b!t`Ra!t`'c!sd%!t`-b!t`>d!$l`K4!%7%'4!%7%'4!%7%'4b!y\Nh!y\&f!y\`g!y\+`p+04e!y\@d!y\=j!y\U!wm,d!wmRd!wm'f!u&%!wm-e!wm>g!$l`i4e!tN'g!tS$!tN/f!tN>h!$l`I4!%5U'4!%5U'4!%5U'4f!y;Nl!y;&j!y;`k!y;+dp+04i!y;@h!y;=n!#3qU!w[Lg!w['i!tT%!w[-i!w[>k!$l`D4j!sf>l!$hkG4!%43'4!%43'4!%43'4j!xAM50!xA&n!xA`o!xA+hp+04m!xA@l!xA<52!xAW!vs$l!vs>o!vsI!&K''4!&K''4!&K''4mO1O5g02AGS60!v;C!#{b=Q1}!&\F$g02BVS61g02CAS62Q1}Q20O!&Y:$M!,ip$63!&Y5$64g02CYS65g02D>S66Q1EQ62Q3_Q1cg02D]S67Q1}Q63!&Zi$Q63O2S68Q20Q1l!s:&!sr%9O<!&a'3!&]eP=!t/,:Q4@Q4V!&]]B64!&]U&O!s9%=O>Q4{!v`%g02E?S6;!tq$Eg02E\S6<Q3UQ1}g02F8Q1G!w+%2sp!w11O6S6=!',<0XO4S6>O4S6?O3g02GDS6!'P2$EQ6?O3!y9%1bQ1W!#XF'g02GaS6AQ1<f0O2S6!,V>$Q6BQ5lO2O2S6Cf4f1f2f!'HN$6DO2i2@2Hx!zN$@!s+$>Q1=Q6C!z:/!{8$!z:-!sQ$!z:$!y[b~!&b{%61Q62Q1~!yQ/1wO1S6!x]'FQ65Q!yG1Q67Q1~Q6!&a,%Q6EO2!y?&!y4lEO2!y1JF!y1>Q!y+'Q!y#&~Q6=Q!xM%GO3Q!xH,G!xH1!$Ee+!x:/p!x:%Hf6f1Q6D!#3T%!x+/H!x+04!x+:g02HK!wz3HPO4!$Jk$p,1SO2g02IW!sK=!$He,g02Jf!sP85sg02L3!sl9!$L%%g02M@S6I!ug&!ud&!s5'!'rN%g02NI!smCOVS6J!sm1J!sm4P^!zwSp,2HFO:Q3!'=2%Q!%;I'!$O,49!$Nq/6KO2S6LQ6KO2!sT4!s%5!-'3$6M!$Oa36!,+U%W!skF!s%$5!&fk1!s$/Q6L!v%&QmQ1G!u~/!#4N3p,2HLO8!yh$EQ1kp,1SQ!,W['g02S=!siS!$Ny,!sn-TP!snLc!$PO16Og02Ua!sfQ!$Og,p+055!-#V:p+05?!%%,+=!#>#%@!,}[&l!-#Y$6PO2Q1R!|G$!#Z~%!sU8h!sU&Q!sU$!y_,iO2S6RO1S6S!sd>`!sd&T!sd%!}7+1S6UO3!sZ9MQ3gO1S6V!sb&W!tw&!$:5%!&aVO5C!#BL$5A!#BL^5B!#BL&5;!ty$!#BL>5?!#BL<E!#Z?O!v</BQ!wwBCQ!wi$!wT7CQ!wF$!w84CQ!vz;!sg2D!t&=D!t&:D!t&9!w|JG!w|&E!w|`F!w|+?!ta$!w|@C!w|=I!w|\F!vW=G!vW:G!vW:!se2H!se:H!se7!w<JK!w<&I!w<`J!w<+C!t_$!w<@G!w<=M!w<\J!v::K!v:83aQ3eg02W0!sJ$!uV++05Jp+03>O5!'$T'5K!$d>&2:O2S6XQ20Q1Y!sR$!#Kt%X>p+05L!sm/Kp+03?!sm/L!sm'3cO2S6YQ20!#8n+5g02YP!sP&Mp,1Sg02ZXS6Zg02[b!&Y^-!t6$p!~q$6S6[Q1~Q2=!tb$T!sD$O1p+03@Q3IQ1?Q!'km$66O2S6\O1g02\jS6]Q6\Q6ZQ1~!y~$!sQ%1EO1Q6]!sV$[!sA&O<!u7,M!u~+=O2S6^!tB0O5!$k&%!s8%MO1!s3$!sb'OQ!sV$f0O!',R$?f!w@$Lp!}Z$6!sO,N!sO%!s|%5g02bES6_!#I;_!$Bo%1|!#IC0!s=+O!#IH'3O1Q5}O2S6`!#IE9!s['!sS&!#OW%!'lo'6aQ1|Q5}!s?&!sr%b!#Ibh!t4-cQ4@!s<&!t1%d!#IuC`!#Iu2!v'1|Q1o!'<o$6e!v-%5}!'YF$6f!v%:!u^$6bQ6eQ1`!v$'!sX$g!ugc6d!uW$s!uLDf!#LC3@g02cTS6h!#L9&!&>d&2d[!#R?@i!#L_%j!s`'|Q!s:&O2Q!zAj}!zA9}!zA1!#UJ$k!zAI6a!#W7%68!w=d!yn$6:!w=Dk!ycA}Q!y['63!y%&l!uC:!u0&!y[&!yPf:!yPJl!yP5Q6hQ!xl,}!xl-2Cp+05KO1Q3\Q3IQ3\!'7&&3\!sC&LO1f0O3!'|z-!sE/N!sE'JQ2[Q!'}T&5RO!'}T1f!'}L%!'}B6!#=hI!%-=%5!%-=_5Yf0!uB0Df4g04@?S6mQ!s%'!t4%1S!s-$O1O2Q2D!':+$5S!z`%2FO1S6n!#I2$!'w?%!sB$!s:+g04G<S6o!sB-1lO2!sG'!t6+W!t6&W!t61R!sr+!vP%>!vP$1!vP%!#?i<!%0><5!%0>Mi2A3NZE!sK$Ai2B2EX!s2$Bf1!xs8OO!'y#%!xt2S!+-A%Q!#_E%b!sG+!#^F&p!sF&cf2f1!#el&S6qQ1c!sI'r!s[,!sJ$S6s!s[$S6t!sU%Q6tQ1cf3f!#fU'g03GWS6u!si%f1n20010!s#$12!s-%0i2C1m!ug$Ci2D1n!s1$D!tx&6q!uf$C!s+$Df0!uF&Uf1!t{$!s5'O2g02fnS6vg02gOS6wg02hWS6x!#>3%Yg02i]S6yp+05[g02jaS6zQ1EQ2]Q1E!#?[$!#@#$R!s9'!$c#%!s=%!#T['!s5&o!s50!#C3$X!s6'!ye%!s1'3c!s<,V!sW&!zJ,!sg&!{I'Q2`!xE$!'MX+!s$/g02k>S6{!s0$lES6|g02mHS6}O4S6~O3S70g02nLS71g02oTS7!-b41!s%[6eO1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JQ2:Q20Q!u?5!sF%KO1S7LO1S7MO1S7NO1S7OO1S7PO4S7QQ2]Q6wQ71Q7JQ3c!sp&!sM%RO4S7!xf$6wg030\S7TQ2bg03:6S7Ug032VS7VQ7RQ7PO2S7WQ!sZ%X!s|'!sU&3^S7Yg034PS7Zg035XS7[g036`S7\Q1XO1Q7RO2S7]Q7[Q7WQ7\!#BK'1S7^O2O2S7_Q!sS&O4S7`!t1/Q7Y!tS$!sE,a!u++7hS7bg0390S7c!u[&1iO3S7dQ7cQ7WQ!'q%$3S7eO2S7f!v00!#IN$!vz%!vU%gO1S7hO4S7i!tQ4h!tQ/j!u{2:hg03;Z!uO$!-gE'7kQ7hO2S7l!sa/m!sa'b!tq$hQ22Q1MQ3hO1S7nO3S7oQ!t|%p!sP-oQ7dO2S7q!u8-!sa%s!u8'!u3$rO1S7sO4S7t!u81UQ7V!wD$^O2S7u!x;&v!u]4ZQ!wo&u!sQ&wO2S7x!u8/y!s['!wO&Q!v,,m!tm17!w#-!th$zO1S7{O4S7|!tH4{!t2/}!so01u!u^-!sj$~O1S80O4S81!u^:\Q1hO1S82O2S83!uf%84!uf<83Q!zJ&85!tW-86!ucF!tH47kO1S87O2S88!tH&9!tH=8!w0%8:O2S8;!tK/<!tK-`Q6wO1O3S8=O3S8>O3S8?O3S8@O3S8AO3S8BO3S8CO3S8DO3S8EO3S8FO3S8GO3S8HO3S8IO3S8JO3S8KO3S8LO3S8MO3S8NO3S8OO3S8PO3S8QO3S8RO3S8SO3S8TO3S8UO3S8VO3S8Wg03<bS8X!#9X&Q!#Tf-XO1!s0,f=g03=lS8Y!#8z01!'\u'!s9$Y!#CH$!#Qt$!'^gd3AQ4>!'uE+!'tcA8Z!t]+f0!tU%1!s>$[f!uJ'ZO1O!'^P/Q1k!uD/!%=a$\Q1lQ4W!y]%\O2g03>JS8]!sP-8\!uT%p-0!s%%!#>'%!s%/2]Q30g03>mS8^g03?YS8_Q1Eg03@BS8`Q1EQ76O2S8aQ!s?$Q!s:&5O2S8b!s:01~O2S8c!s:1qO2S8d!s4'pO2S8eO3S8fO3S8g!#<[$3@kS8hO2S8i!t_%Q!s/c^!t{1!|,$j!s:'!u@24O2!s7020O2S8kQ!tq%l!'e6%!tn%m!t/'!s/b^!tZ:3O2S8nQ!tD%!tB&o!s[B1}O2S8p!s:1sO2S8q!u:$O3S8r!st+s!st'!s/+o!s/O!wge!|u%!#BV8!s$MS8t!'aW+3AWS8u!ut$!s+4!+Sc$!zl$vf6!#Q:&O4S8wf3!s5/x!sD1yf1!st<6O2!sS1z!s51{f2!sV&!s;&f6!s`&4O2S8|O4S8}O4O4S8~!'f{Ag03B5S90!#4/8!'l/E!#~/$xO2S91!#\X&`O2S92O3S93Q3?!sJ'9O2S94!#4u'!t&E94!sw'kO2S95O3S96Q3?Q91!'hF&7S97!'i3+!'iU8!uSW!u//2?O2S98!u/O8Q!+8`%!up%7O2S99Q3uO3S9:O3S9;!u=4<!u=C!'h`E!ts+S9=!sug!ws'S9>!sug!ue'S9?!suD!+\R7Q!+[A98O6S9@!x@B!yP$!'kz-2EO1O3S9A!wL-B!tgq9O6S9C!tgB!xz%!tT,!tQq:O6S9D!{TG!tQ+S9EO7S9F!|gw!#3</!#J}%2S9G!~H&3iO2S9HO3S9I!tb$!{8,J!veHG!x;-K!~xx!tf%!|%,L!z6G!tf0M!tf~!|r,N!xbH!tf/O!~Cg!sw'!sr`!'~[+uO3S9P!ty$!#h<&S9Q!t'DC!sH,:!sH<!uD@AQ4@!'{#+S9RO7S9SO8O8O8S9T!s/%!s$3!#Hk@i2E4__x!#aL$Ei2F4__x!#JF$Fi2G4__x4!s4$Gi2H4__x!s^%Hi2I4__x6!s4$I!s+$7i2J4__p!sr%Ji2K4__p!sr%K!#H^>!$7Z&f3Q5`O2f4O!%[7%f4Q5kO2f3O2O2S9U!sP,4!#=g%Vf6!sS+6Q1\f3!+KP$9W!sn%O2S9X!#`[$f7O2S9YQ!s%%1bf;!s^&9!t3$!%[M%Q1bf=!s?&;Q1\f8!sw&Z!sI0?!sI&:Q!%a$'O2!tm,9!#3;%[f=!tm+=Q1\f:!+MQ%f9!sW1:!sW&\!sW0!us$:!sP1;!sP&]!sP1`O2f!+dg$!uc%<!sC+<!+$h%\f>!+Nv&28Q2h!#gJ'!s+q!+lb&!#h#$F!s+$G!s+$H!s+$I!s+$7!s+$J!s+$KS9^f0Q5_Q5fQ5i!#d-+!$y$+1SQ!+PW-5Y!#PE+f:f;fOfVfWp!+f>&Tp!+':%!%VX$lp+040p+05Hp+05Mp+05NOG!#P|-O3O6O8Q2LQ31!'`r$9_Q9_!#kB&?Q9_O1S9`g03BYS9a!#TF%ZQ1RQ1Zg03CYS9bQ!#g%$\Q!#f|sY!#f|-X!s1+3dQ!#g:2!#f|%T!#f|1Y!#f|BQ6{O3Q6|Q6}O4S9cQ7JO2S9dQ2:O2O1Q20O4Q3]Q9_f0O2S9e!$-$%Eg03D]S9ff0O1Q9bQ9cQ7PO2O3O2i2L2bs!~^$LO2eQ!#jP+Q6~Q7QO4eQ6vQ6wQ70Q7SQ8VQ!#XA-!$,:/!s/+f<Q!#X:$!'=\+!#X9&!sI+!#X8'S9g!#X;%8ZQ8[f!$-2,!#Vl/S9hQ1k!sy,8\O2S9iQ8]!s:/!#VX-!#4u5!#Qh2!#QK$|O2S9!#T5'd!sC1!#{T$O2S9kQ8eO3S9lO3S9m!#Qp&9n!s|&!s/9!#Pe0S9o!#Zg'!#N~%!#O73zf4!#Ns,9pf2!s5,O4S9q!+6VB!#B>\94Q!#N>$r!#A{/!saH8Q!#N$$s!#@v/O7S9t!#EpY!#HiCs!#G$1S9u!#G'ZC!#??J!#N^-4O2S9v!#?S%wO3S9x!#G71yO7S9z!uv[!#IxBr!t<2{O!#R3Z!#EdCr!#C|3|!#C0e!#R;'}!t,$w!u@+~!#E%b3?Q99!su':0!su+!#Bi$S:1!#B[J!#BS$!#BK$!#BC$!#B;$!#B3-!#B'$!#ArA9Vf5!#>/'5!#WB$:!#A7&:3Q1bf7!#A\'!#@|,S:!$TJ$WQ1Xf!s6$5!sM&2Q1\f5!#A2$:6O2S:7!%wU$:8!#A8$:!sO&7!#A8+S:9!#@8-5!#@8$::f8O2S:!#BM&8!#CA$:<f!%-u%!sm&!t9%=Q9ZO2S:>!tc&!sa$?!ts,7O2Q1cf7!$V&%!#@%|S:@!#?{%i!#?o9!#?j+!#:O$!#9u':!#?p4!#?f$!#?a%?!#?a8!#?Y-9`Q!#?L2Q9dQ3c!#<{+!#<q+Q!#<l0R!#<l$!#<f;S!#<f0XQ8U!#m$+!#m'5!#a<-2O2f1!#98,:A!#9#B!|[F!#5H%!/eW%2S:B!|k+!#MJ,!#M0A3?!#6G+:BO3S:D!#3W&!}<HS:!|a+PQ1Wf1Q1Zf1!{{%FO2!y[5S:G!#n}-!xm+!xR%3S:H!xU/!}\$b!wF$RO2S:I!s4'WO2S:J!wm6X!wm1`Q8TQ8YQ2[Q3!$/Q$[!#B_'EZS:KQ2[!+G;%!%_r&Xn!$/7&20000S:L!sJ%Q3!yf$!#Aw+!#E:&O2S:M!$BI,:N!ss<O!$[\$O1i2M1b!va$M!tm&2b!tm/Q:K!sk+:L!s]+!sX%S:O!+L/8!$;>2g03F8S:P!yyU6cQ4>Q3>!x{'6!+L5<!#v-$!ug+O3Q48!xf%!$;u&!s+$=!uR81X!uR+eS:Q!w&9X!vu%R!w&/Sg03F\S:T!$4q%:SQ2bO3Q1!,/F+:M!z?'!s<0RO2!sZ'N!sZ$!sJ%g03G7S:UQ!t6/!~@01!#F4B6eO2S:VQ9l!#E`&:W!sP&!s/~!s/~!s/~!#r;j:X!#I42!s+%x!#Hr-!#IF'9p!#q5-O4S:Y!#I1Ct!#`rwrQ3?!+th,:Z!sVBx!#I:2:[!tfC!+]7-!u0:!#mrC!#mED!#LI]9Q9HO3S:\!v&0!v#H9!v#-]!tqw!tc%!#N-I!#Le%!tc/^!tc~!#i$':_!#JBG!tf/`!#I=b4@!#I=-a!#K9e:B!+a}'!#K6+:b!t$C!#@tJ6cQ3?Q!#@f,!#K5$c!#fpP!#K;@Q!#8p4:3!#IJ-!#I3$df!$uB&Zf1Q1\f4!#I6%eO2!#IN$S:f!#bi%!s3$g!s3&8O2S:hQ:h!sz,7!#JF%i!#L2/!#I}$jf7!#d,08!sS$f;O2S:k!s:&;!#L_%lf8!sS-9[f;!sv+;!u-&m!#eO%!t[%:!sF+!#en$S:nQ1\!#d`%O2Q2>!#<^-1Zf;f<!#K<S!#KT[S:of0!#d3H!#KB,!#d<,!#d,>A!#KJ/4O6!#@c7!#D]$:S!#E&=p!#A,+!$O:$!#_I+2S:qQ!#@f+q!$NP$:rQ6O!u|%S:sQ6OQ:!,;%%S:tQ6u!si3u!+oAi4A!,/DC:v!~&$C!y5&!tM$w!ww/S:x!#az,fOO2S:y!vh1S:z!vk2!vc&q!vc>{Q!vf1!sd'!#JB%_O2!s1'!$?c%2S:|!sR%!#JT1`!#JT0aQ8S!v^j!#HKV!$=~%!#HK+!wIE}!wI'JQ1Ef!#HV1!wR1~Q!wC1!w<-IQ!v>:aO4eS;0!vA-fQ8R!#gy%:RQ!#YI'!&Tt&iO2S;!$Vd$;!&PV&:M!#35$;3Q6YO!$Xj&?!#H2K!$>,1rO2S;4!#g#$;5!#H@&;6!s^&!s/b!tE6dQ9kO3S;7!t:+8!s\'!s/4!se,k!s/&9jQ8qO3S;9!se+:!sS<!$<R'9jQ;5!#Fi$!s[$!sX4!$<{'q!sO$S;;!t,+<!tc'<!tu<!sJH!s/>!w3e!#I}i;=!#I}7!$;[&2Q8v!#I}0!$=#-;!|x$!#l0z3A!#l0$;?!#E$S!#J>+;@O!$:|w!tc%!#\%'!#C5J!#k9,24O2!#gY$;AO3S;B!u/0O7S;C!#Ja}v!#Ja$;D!u=N!tq%9v!tq-E!vzxD!#JaT!tc,!t`}!#N$I!zn&!vE/F!#Ide9G!yD&GQ3?Q;!{H,H!#K`b!#ou-S;!,-H+!}q`!$|6%iO2S;JO3S;KQ!#db':BQ9GO3S;L!tD+M!s}G;L!uy&NQ!#eV-!$;>%cO2S;OO3S;P!wA+!#Kp~!#JD+0!#Ie$;Q!#Jq&:2f0O2O2S;R!sL,1!sL&Sf!#nF%:!'Z{$2S;T!sL&::f3!#JC'3Q1\f6!#J;%S;U!#LW%;V!sy,6!#L:$;Wf8O2S;X!#K|'5kO2S;Yf6!sY%Z!t-'i!$4\&9V!#LY$S;[!s?$=Q1\f9!#?N%\O2S;]Q:?!#ML-1iO2!t'$f9O2S;^O2S;!&n?%Q;^!s`&`!#Mx%!wR$a!#pAt!#Kh,!#KdDp,1Sf:f;!#Kb5!#K]%=!#CV/1ZQ:RQ1XO2S;bg03H7S;cQ:RO1S;dO6!v'+!#GC&JO2S;e!{J&f!se$J!se&g!x4'!s9$!v9$h!vG$e!v:&iO2!#kK5f!#Gu0iQ8Q!$,z/!%0|&W!s'$f:!#Dw$!s3$!zR$J!$1&&!$^|3!$,g%!sn$!$]Q3!sg%8\O2Q8]!s3'!#I>_I!#4BB!#I`,!#zf$!#HwA;j!~e$JQ:wQ1bQ:5Q1cf2!#w=8!sV$k!uc&p+05Dp+05HO3!um/!#u_O2=!#u_EhO2S;l!#ub?i!xN1jQ8P!w,&:}Q:~!u%-HO2!#K28!z:&!t;$m!#K=:jO4eS;n!t9-mQ8Op+05>!sm1lO2!sj$!sh4m!sh$o!sh-pQ8N!#L#8+05XQ7nO2!%'/$WQ;3!s=+2!$}e-!#KyN!#H^,p!sE4pQ!#L#,q!#G<&!s/+p!s/3!s`0!#KM+r!sN'r!s`4r!s/=:!t>4!s/br!s/Fp!sAFp!t1=p!#JOls!#mN8!s+%w!#m=-!#m`1!#JLG!#mK}!#H{R9wO3S;tQ!#mV0!#Hb|3A!#Hb%u!t|0S;v!#EFAt!#JX3w!#G'wu!#He0!#Mq{u!w90S;xQ:Z!$Rla!#G[$!#jD+;y!suC!#G-p7nO2O3S;zQ3?Q!#Fu'!u&B!#Fd$=!#FK~!#FK+!#k=':df!$5>+2Q!#k%,;{!#D>+2!#j7$!#F+-:6O2S;|f2!sS%}!sS,3!sS%8!#8l%Y!$S$%;~!sI,4!sI+S<0!tU$<!$8^%<1Q:>!#Eb17nO2Q;!0q>%!#EK&2!sT$2!#EK~!$6Q;!$0]/Y!#EKN;bQ!#E30;m!uU$S<3Q!#Du&!#Dj%m!uY&4!#Dj7p!#?B0qQ8M!$5~?!$5bD!{^:!#4>B!#6?+!,oj$!#4I/<5!|e`!|O%!t0+;OO3S<6!#7~P;J!,Y1%!|h'S<7!$6uJQ!#O`3!zu$!#tL%;S!#O]%<8!#O]-!x=%9!|E&cO2S<!#ri+2!#Mo$4DO2S<;!$7`6f0p,!$Ru%!ya$!#FF0!t7&<3Q;i!tT&fQ!y9:q!y91tQ8L!#J}-!#C:$W!/Tj&p+03c!s'+g!#K2'3cQ!#K2,3d!#K2=3e!#K263c!%%X0K!vR%<!#KE&3cQ<<!#KE^!$c7`!,\/&S<=O7S<!$'O+<>!#KmC<?!v:$bQ3NQ1cf0!,[w$<@O2!s;$PQ1cf!,[A%!xX0S<A!vO&p+03f!#Is0!#KqL;l!#H?$1Q1s!#Kq>s!$BRAt!y?1vQ8K!#3Ra!$AQV:DQ6cO3S<!#AA&!$AQI<C!}]'!$AQ'Q:F!$9S+!$AU7<DQ!$A94!$A-+u!|_8v!vF1yQ8J!$A'7Q:KQ!$@]1!$@H/<!%[x-<F!$@UD!u`$!$@P,:OQ!$=['!$=F/<G!s3/H!#{f+<H!$=N3<E!$=N6<GO!$=N&<F!$=N,Q:UQ!t+/!#OB8!#KF$!#O?-!$=;+<I!sE&!s/]!#LC8S<J!#Kk>!s+%|f5!#Ke,3!#K};!sa6v!sa/S<K!sp05!$;-/<L!#Lad!$9F~!$9F+!$68D!$4rD!$4ED!$3CP!~X-O8S<M!#F~d!z^39UQ:w!$&_%6O2S<NQ<NQ!#d_-!#F4%:<!#d_%<OQ:hQ:?!|2/!#d1%!|w,P!$1+W!#E`=S<Q!#E]1p+!$0b;!$0`'!$0[1NO=S<R!#9Q/!$0Y@<H!$+t<<S!#4<'eQ:qQ!$,_3:{Q!sJ0!#]Y2x!#\j%!#]V5y!$,,3IQ!$%|/jQ8HQ!#]w2GQ!#]G/|Q8F!#@m7!/bx$p+05V!s''3f!#dy+!&;@$!#dy&W!#dy>X!#dy7V!#dy-V!#dya9S!#GW+S!,x3F!#?c-jO2S<TO2S<U!#?f/j!#;K2!uE&p+04d!#?c^7!#dVE{!#?cA|!xk1}Q8E!#dS4X!%^X$!#dP={!yu=}!t0081Q8D!y?7!/T@+p!%\P&!s0'p+03e!#d<%!%d;,!$r9&!$u+'!yS;!sH&U!%I~6!sv,!#G9%!s80!sn&<?Q<A!sn/p+04\!x%^1u!#DfD80!x%A81!vw14Q8C!#Df~!#Df<4GO3S<V!#DfOQ!#Dc7h!#D^8!#D[>83!#D[684!v;16Q8B!#D[NhO2S<W!#9[-X!#DVd!s{$Y!s{/Z!#DQ,Z!#DQ4W!#DQ7Y!#DQ+X!#DQ2Y!#DQB!#C3,!#Ad~!#Ad~!#Ad~!#AdM!{V,!#aafQ!#Aa7!#AW'!#A>=!yl$[!#A9rQ!#@IPZ!#@I=\!#@IE\!#@I<85!#9R;86!#@I3A!#@I3@!#@I3?!#@I/89Q8>!#67~!#67<!#h}%kO2S<]O3S<^!#6Bd7k!#6BU8!#6B79!#6B0<Q8=!#6BM!uM%_!#5E-`!#6Bc!s{%a!s{/b!#6B,b!#6B4_!#6B7a!#6B+`!#6B2a!#6B~!#6B~!#6B~!#6Bx^!#6B~!#6BL!yl%c!#6B~!#6BEb!#6B=d!#6BEd!#6B=;!#6B<<!#6B2!%nm%Q;0g03HXS<e!sB%O2O6!s$Yg03I9S<f!tF/!%p+%QQ8WO3O4S<geQ<gg03J@S<hQ6w!tv,ZQ9cO3Q!%r'1!%pp'!%qV+!%r4'j!sS4!%rj&!%sM'!%t'+!%t^'|!snE!%v?+!%v}'!%wS'!%x-'p!sn=!%z:'f!t$4!%|$'!%}<'!%}y%Q7Q!wZ'!#_\-i!#_o2!s$AS<jf0O4Q!wL+ZQ9cQ<jO4S<keQ<kg03KNS<l!yO$!&I[&]Q6PO2S<m!&S2=]Q6QO2S<nQ6SO3S<o!sG6TO2S<pQ6UO3S<q!sG6WO2S<r!&Jl1S<s!sQ52XO2S<tQ1R!%EV%!+7V$3S<uQ2~O2S<vO2S<wO2S<xO2fJQ<lQ<oQ<xfF!s1$qQ<wfB!s1$sQ<vfA!s1$uQ2~p+05RQ1PO4!s$'!tM,!uy$Q!%HW']!%HWtZ!%HW-Y!s1+3eQ!%Hm2!#Q?+Q!%HW-Z!%HWP<yQ7JO2!xA1<n!u]&<yQ72Q7KO1S<z!sL4p!sL1MO1S<{!sL4r!sL1LO1S<|!sL4t!sL01oQ7~O1S<}O1S<~!sT&2~O!$::%O2S=0eQ=0eg03KiS=1Q<!wX&2]!&NS$g03M1S=!sQ$3!&pk%=2Q1lQ7JO!~^$!s=0hQ<z!s=6`Q<{!s=56VQ<|!sT6OQ<~O4Q2`Q=3!}^0=4O3S=5eQ=5Q<lQ1bQ5_Q1c!$$j$!&fKH!s%~!s%16NO1!s$AS=6!sIC!s$?S=7O1S=8O1S=9O2S=:O2S=;!x{$!+7T&6RO2S=<Q1cQ6RQ!sM%=O2S=>!sM&5|!v^$!|n&63O2S=?O2S=@!sG'iQ1!,Dy+!si&AO2S=B!sH'f!sH$o!sH0CO2S=D!tZ0!}O%[O1O2S=!-u2$!s8'Q1MQ!uD%FO2S=GO2S=H!sc/!}H%2S=I!/E3$5!&3%'!w8+!1jL-!s%~!s%?2G!w|E!s$cS=JO2S=KO2S=L!vA23fO2S=M!vA%3f!vt$6O1S=NO2S=OO2S=P!vt3YO2S=Q!vt&!#X@$2Q=8!t9%!yT$SO2S=T!x90!#61$V!x9%UQ1c!s8,Q!t;%VO2S=W!xn1S!xn-!%`z$S!xn-6MO1S=!t]$!xX$[!#9w$=\O2S=]O2S=^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=dO2Q<lQ5_Q=:!#K1%3MQ3Qf0Q5a!#n5%1g!$,Y1!sN$!/R#'!$'4jE!$2%A!$^e$!$]^'=eO7S=f!#RTK!&YL'!|y%g!sn+h!#IcG7S=i!/OJ'f1Q1WQ;Q!%J6$=jO2S=k!#k2$!t+%l!#Hk37S=mf0Q5_!vs:O4Q<lQ=>Q=d!s/$<Q==!w/z!vG@!'#a$KO2!$70/Q3E!$B0-!sh@>Q3?g03N9!w?&;JO3S=n!#VVN7S=o!/SW/6K!&L4$!#wB$1XQ5=f1!$Y@$=p!#Vj57S=qf0Q5]!&v@&1k!{&~!{&L!#Ys$!%yo7!s]?=nQ4@Q!zq+!vaKr!zn1f0!%lP'cQ=p!zh$!vW7s!+W6$6K!vZ$O2S=t!vd;!zs&@Q=cQ<lQ5|Q=?!#3L2~!&^}'!/bb$!wL~!wLP!&e-'!{?LA!&_$/!wLKu!wL5}!wL&f!&aE$!wK7vf0Q5|!vY>!wA&BQ=b!wA$iQ=A!wA3m!$##++01S!wB~!wBL!$Qq+5O3!{s;!#79Lw!#791!$j{$!%uF,!#708xf0!%XG/!v<5!v}&DQ=a!v}$fQ=C!v}3g!$I<-1W!v}:!%joJ:V!$\b+9mO!&>''=y!sP&!s/b!$6R/!%kI'=z!sE4!%%I,!s/%;4!t_&!s[+{!t''{!sd4n!sm<8q!sm+!%&C:n!%&C,4!sM3!ty+!s/c!u44!sA,!w2e!$^ui=|!}B+!%ntE!#f_C!%KKD!%ln[9CQ9yO7S=}!sg[DQ9{O7S=!%i0C!$`ZWIQ!%K{S!%kr,>0!tcZ!&5SCs!t92!t6D!%mLC!%liD!%l<,=hO8O8S>1!#ioh!s+$!%lB0B!&/?B:3Q:fQ1bf8!#7a%7!&-%2:Q1WQ;U!s8-<Q1WQ:<!&,i0;W!$|7'j!$za$!$<}+!%GK%:l!%H9+!%H$$:m!%Gv%1WQ!%G?$;!$vx$>!%GB&cf:!#A[0!s+Y!#ke=!s+$!&+a6>3!&+a/!$\<>]!$\3$\!$=g+=f>p!/fe&Wp!-|G%3mp+03op+043p+05Pp+05QOC!#;;5HQ=`!s/$EQ=Gp+05O!#>j/!#:e?g03N\!s-%O!sH%[O2Q9jO3!$I?,>4!s\&!s/~!s/~!s/~!#95j>5!$L?+!&P^BQ!&NNE<!#8&Z!&#nB9Q!/6U29!uu$!#7#+6!tkD!&DcD!&CED!&B#C!&@P-!#VhKFO2!#JL'S>7!#6eq!}E89UQ9X!#6S%cf4Q!/rl$Q3fQ<!25p&8Q:6!&>>&Q3fQ!%zZ$;Y!%zP%3fQ!%28$:<!%2-%>!#7G&!%2|$!%Wc$>9!%zH$=F!#5xQ!#5fIS>:f0Q3b!#dR+!%V&<\!#5b+f=f>fC!#5G6O>!#5B5LQ=_!s/$IQ=!$]J,!%-AU!$%y,C!$a-C>;!{X$CQ!0+=0S><!$F,$\p+05KO!/Cv~!/Cv7!z|0J!z|-!uFC!sX$4J!#^B%J!#R30S>>!uM-G!$EL1!wO%PQ=^!s/$MQ=O!#N$1!#ep$hQ1vO2!s0$p+03i!#R,~!#R,,<=!#UwP!v[&N!v[L!~+%S>?!#R&-!$g%$!vk$N!#Ux7>@!,2U&!v0$!v7=!v~&TQ=]!s/$QQ=S!v~75[!03@&5[p+04!#fs~!#fs-9R!v~XR!v~R!v{0T!v{+R!v{7!vx-5[!v1=!vx&WQ=\!s/$UQ=V!vx4!#lR%!1Eh&!s5,p+04_!w&7Q>?Q!xL,!sW,!scB!t\&[Q2~!s/$XQ=Z!t\5!#mS$]O1Q4gO2!s5,!#on$!#[g~!#[gI!$pc%!#>P'@!#>K,!y=VY!}=TA!#\A/cf0!vH$!yG+Y!}D9B!wv+!vq+!v}BO4!$'m/!s$/!#r_-g03OnS>C!$'{%^!$'{t[!$'{-Z!s1+3fQ!$+92!#t^,!$'{-[!$'{P>DQ7IO2S>!2DQ$Q>!#qI$O2!#uN/>CQ>DQ7KO2S>!29s$Q>F!sO>LO2S>!2;#$Q>GQ63!sO;MO2S>!2<z$Q>H!sx>NO2S>!26Q$Q>I!sO>OO2S>!2+5$Q>J!#C|$!sO8gO2S>!2,A$Q>K!#<O$!sO8rO2S>!2/<$Q>L!#9C$!sO8zO2S>!2%6$Q>M!#5l$!sO8~O2S>!1w=$Q>N!sx=<}O2S>!1xI$Q>O!|O%2!$-{/!s$/S>PeQ>Peg03Q2S>QQ>DQ2]Q3T!'IF$O2S>RQ3V!'IT%7!vd$4S>!zt$!s@0K!s@&T!s@4LQ63O4S>U!s@4M!sZ&V!s@4N!s@&W!s@4OQ=FO4S>X!s@4gQ=JO4S>Y!s@4rQ=NO4S>Z!s@4zQ=RO4S>[!s@4~!sZ&\!s@3<}Q=YO4S>]Q2`Q>RO1S>^O3S>_!|H7S>`O2S>aeQ>a!#76$eQ2~eS>bg03R;S>c!~v&_!~vu\!~v/[!s1+3gQ!#342!~v&W!~v2\!~v/S>dO!~yCQ>^O2S>eeQ>eQ<lg03SDS>!$>+&^!ua&`!uau]!ua/\!ua,h!uw4!#=e,!ua/]!ua1g!uaDS>hQ3Vg03TLS>iQ2[Q7dQ2bO4S>jO4S>kQ1bQ!uq-!sU$Q!sP&e!sP&lO4S>m!sP?o!sP&nO4S>o!sP?cQ!'C6$!$-I$26O1O1S>pO3S>qQ3!|$$rO4S>s!skB!#;J$!$Q4%3S>t!sc&uO4S>v!scE!$J^&hO3S>w!sc&xO4S>y!scEhQ7kO3S>z!s^&{O4S>|!s^D7kQ1[O3S>}!s^&~O4S?0!$/q$?1O2S?2O2S?3O2S?4O2S?5O2S?6!$/b$!#6=$6YO2S?7Q1WQ;!$p@$S?8!#AybF!#A$I>Q3?Q!%be+!#@xH?9!tg&!0V^&!%94$3cO!$Yt67S?:!$23/iO3S?;!#D_m!$1BJ!%fX%H!udR<!tg&=!&/~&!$+n$!/nR3!ud'=!$0|/!ud$!#V?2!#<&'!%`2$>h!%`2$??!vc&!t7%Q??!t8,O2eg03URS?@!sV$dO2eQ2[p-0Q6@!zS&>jO3S?Ag03VWS?B!zw/6;!sJ0CO4Q!so%?CO2!$Sx,101eQ>keQ<lQ>mQ?6!$t&%!&HB4]O!{F$!'Td$!$xY$!u'$!sP5^!sP%!#fQ%!$xb&012?!{l,?DO2S?F!uo'!01Z,S?G!#Wg+!s%/!$\y~!$\y~!$\y~!$\yQ!~^%!&;@'S?HO8O8S?IO!$]#~!$]#3XQ;^!$\orS?J!%-F5^!zQ&_O!%-F,?fTf[f\p+041p+045p!%Lr&SO=S?K!}s/S?L!$'#S8q!#o%,?M!sE&!s/9!#l5&S?N!#>;$S?O!{M+!&KRg!#}EC!#|~D!#|_D!{'Fb!zaI!$mG+!0#/2S?P!#yu~!#yu@4Q1bf9Q:8O2S?QQ1bf;Q:9O2S?RQ>8Q>!0#n&1Zf6f7O2S?S!#5%+!{De!s+$!#xN5!#xKD!{l=p!0`:&Yp!/|d%!{p%RO?S?T!#:`2!#7K$XO2S?UQ;cQ?DO1S?V!+y%$!#:{2WO2S?W!sU&!s'$Y!#88&W!#88-ZO2e!#:6%7e!#;#6lO3Q!#:w:lO3S?[!#:w+[!#:w5m!#:w$oQ?5!#9r+!%0U$!1~I$S?\!#<m&!s;%7n!tl&!#9{%4BQ!0HG%5^p+05M!#k2~!#k28!%VZ%!0/wT<9!#@C3!u@-I!#j}3!x86hO2S?]!%p<%!x2']!vD,!x/-o!x/7n!x/>nO3S?^!x/,^!x/6o!x/%sQ?4!x/$!tp'6X!w}+,1SQ>p!t^+S?!%3W$WQ2:!s>$S?`!$uV$g03W[S?!%3j&^Q1RQ6XO1S?b!'&v%JO3S?cO2!xD_!%U:<=e!#bx-!$MJV>Q!&,542:O2S?dO3S?!%Uw'?f!#6cF!si+!vD%g!06w2!#r+D?hQ1!#D<&=!3/f&!#J@+!ti%iO2S?j!ws%f1!wq/!zW/S?k!%\>'1i!|s2<lQ?`Q?c!w^&!w[3!&i[1!urA?dQ3?Q?!$LR&!uX;Q?`!&h|0S?lg03X[S?m!#Vf+!'aE$!#Nzj?f!#KjJn!#NP+?j!#9737S?oQ!#N1~!#N1;!yo%?eQ4VO3S?p!#N?Wq!#N?1Q?i!0II8!uc'rQ!#N00!y=&61g03YjS?s!'2@&!+Y0%!#V<,lO2S?t!+,-+?sQ3_Q1Wg03ZDS?u!s`+!sX'6a!+Y4k!$~W$!+Y+D?t!+,=2S?vQ1!+XM&6X!+XF-1ZQ6XQ4WO2S?w!#5f$xp!-^W$g03ZfS?y!s^-AQ1<f1O2S?zO2S?{Q1cQ?zQ?wO2S?|!~/%!s<+!t%%1l!#fP%?}g03[MS?~Q?{Q?|!sO4Ef0!xA$>Q1lO1S@0O2S@1O2g03\6S@2Q?{O1Q65Q!#BH%c!sY0!%fK$EQ@2Q6rO1i2N1y!sB$N!sH%S@3!ty$z!+8D%!u8$@4Q?wQ@1g03\TS@!t%+!s%/Z!t50!s19!'jH$!+^r%g03]:!s7%g03]]Q1Z!+${$O4!#R7%C!s+$DS@6!vt$X!+_R&XO2S@7Q4WQ@0g03^AS@8!z#&!t-&_!z,$!tS866!sm&3_f0O!++`&>S@9!z@-OBO<O6f0O4Q?}!s{&!zS3!'#CE!#:'U?eQ!&$JL:BQ4@Q?p!#wH5!#;NVA!tI0S@:!tLG;?!#:wK!s+$!yG+!#:r$Zf0!#:o$@;!$aU$c!%9>$@;!{y+!sQ%!'$|%@<!&7p$;S!#^e7Ef0!}5&3!0zW$!1,C$2128i2O3Hx!~Q%OS@=!xh&!+cA%O8!#xH2Q!#\%$!tk%>!#C,+?!#<Z-!~$$!#A?%Q!#A:0@>O1g03^fS@?Q5=Q>!1ki$O1S@@!#AL%!#Co%!#CO/>qO4!#Cw4rO3S@A!#Cz;!sE$B!#Cz'@B!#Cz5s!#Cz$vQ?3!#\|%!#\d'!#\g-?!%hj-@C!u^-1!#h&/2S@D!un3_Q1Rf0O1Q!uh%!%3S+!um%E!um-!w<$!#]P$bQ!#]H/!t-,!34\-!t;5!w'$?DO!,em'!#EA&@G!#EA&!#V\NaQ8g!#V\&@H!sE4b!#V{,@!%ha&!s/,H!s/4!sJ~!sJ&8^Q8l!t`&J!sU=J!s/4!sJ4!u],jQ!&^v+@K!sN'K!s`FcQ!'tA+@L!sN'L!tf`!snl!sJP!x1~!x13!sJB!$Jlh!s$cS@M!#^zo!'&0~!'&0O!#`R~!#`R+!'%mC!#iC~!#iC,!&~#O!#>}8?H!#>P@<B!#b90@N!%H#&S@O!#bD-!#bN~!#bN>fQ:gQ!&}w$!'dQ,:!'JS/@PQ!'dT,6Q;\!sB-QQ!'dM&:m!s;+!&ZS&9\!%sD&1Zf8Q>2!'cf&S@S!sI']f!#?1'f>!'d1$;!sI%T!&2b+<!&3,$!sP0`O2!&}u$S@UQ!%to$=O2S@V!sI&=!#a8%\f?!&[J&@WQ2g!#V;/>f?O2S@!#[+'Q@!#=g/Y!#V@2!s+q!#e`US@Z!#ec^f@!#nS'!#ek1!$Ph$!#ng1Rp+05SOGS@[!#RW/<lQ@DQ@G!#Xwf!#\\$6c!#QUB@D!#Xw1@\Q!#Xr,?D!#SJ'!#pZF!#oe~!#oe~!#oeL@NO8S@]!#o0~!#o0@?QQ!#nt1?S!|k/^!#ns~!|9$_Q!#mw0!#ZO'Q!#ZJ,!'el'!ts$!#Hp&!tu,`!#ZT4Q!#ZO8!s95!#ZYh!|&F!+ih3S@a!#ZY+?E!#ZY1?E!u?$!up&1S@b!#Ph$p!/@o$Q!#Z['!$&T4_!v4%c!#XW%d!#Z&+@cQ@bO2S@eO2S@f!#Km%!sG1!vv-g!#79$hQ?~Q@dQ@f!sR4!#WU,!s]&1S@iO2S@jO2Q@2Q@d!#Zw?!#ZX'@4Q@eQ@jQ!#ZH^@6!uX$c!#X|%@cO2Q@bQ@iQ!#YcM@9!y<8S@k!#YX,@hg03_FS@lQ1hQ5[O2S@m!#;%$!%mr$@n!#:`%5!2pr$!s1$\!|Z1S@o!#;,&!sY$pQ2~g03_nS@q!s}%!#U`$0000i2P2Ha!tq$PS@rQ!sS$!t1'!s~/!sF$sQ!tg%3cO2S@tQ!t\+3c!t\+3d!t\3u!s|&!tL%3c!tL,!tF'v!tF0!sh0!sF$w!w|0!#J3$!#N,';4Q8f!%&>&?NO3S@x!}&+!&:V1!&:>0!'^$$3O2O4S@y!#]Yv!%2B+9O3S@z!#]gS!sg%@z!&CU$@{!#]u55!teU!'jH$!'&1$!&{c&@|!te+!#9_A0!#GBB!#^lH!v:+@|!$Xg,!#GH$}!#:RTS@!$761!#_;'f3O2SA0!#_:/A0!#4?,A1O!#yr'!'F^%Q9!-vu%1X!$}#$bQ1Wf3!&xR$cf4Q;|!#DL2SA2!#:R@SA3!'a~'eO!&w+,!#`5%7O!1Uu+f5p!&3\%5YO7SA!us%8i2Q7__sat3!v2%Qi2R!s7&!sH%Ri2S!s7&5!s7$Si2T!s7&6!s7$!#;]$O!#a%7?UQ!$&O'bQ!$&1/!vK,5!#\yEXO1Q!#]z/!#`i3t!#`i6uO3SA6!#`i;!sE$7!#`i'A7!#`i5v!#`i$yQ?2!#}e/@F!#I_'?D!#5o$A8!#``1!#>@&!sC$9!#cP8F!#_K4A:O!#_KE!#V8~!#V8~!#V8~!#V8~!#V8~!#V8_!#M%E!&I3'SA;!#VeAV!#Ve0A<!#Ve'A=O!#Ve~!#VeT@PQ@QQ@RQ@SQ@TQ@UQ@VQ!#TG1@Y!#T>/!}@$>!#T9~!#T9XA?Q!#Rv4A9QA:!#Rvf!#}M%G!#IrBA9!#Rv1A@!#Rv-@F!#EH+!$Ku~!$Ku~!$Ku~!$KuHA;!|\%A!|Re!wG3!$KH@!&RhuABQ!$J[0!#X|~!#X|~!#X|n!#I7E<BQ6c!1Il3SAC!#6T~!#6T>!#YY6@!&Y=,!#YV~12KSAD!#YV2!#Vs-@C!#Vs1@CQ!#Vf;@g!#VN$AE!#UY,g!#VN$AFO2SAG!#C$$!sG2!ub+O2O2SAHQ?~QAEQAG!sO3@iO2SAI!#V6$AE!#V6KAFQAI!#V6cgQ@g!#V6&g!#V6+!#UK-AHQ@mQ@oQ@rQ@sQ@tQ@uQ@vQ!#RU1!#R4,!#Qcx@{!#QUZ{!|,$!#QR4!#O-WAJ!w21!y<$A1!#N}01!xn1Q!#N:DKQ!#M[&!s+$Q!s+$!&7y$S!s+$!#M/>!$/2-A!'n{'Q?W!#@1%L!#Jh,!#JX9A5!$+;+h!u4-1SAM!#M?>w!#M?6xO3SAN!#M?;!sE$O!#M?+O!#M?5y!#M?$|Q?1!#M?/A8!#M?-7kO2SAP!#M?1h!s>&Q!u`98!#M:5R!#M:~!#M:~!#M:~!#M:~!#M:~!#M:~!#M:K!$El&SAS!#M:A^Q!$PD2!s$=!#M4~!#M4cA>!#M4-!}:%T!#M4~!#M4W!#M16QQAR!#M1f4G!xj$]!#M1CQ!#M10!#M--A8!#M-~!#M-~!#M-~!#M-SS!|Ii!wD3!#M'A!&^Zt!#M$~!#M$~!#M$~!#M$DV!#M$6!#6E~!#6E>!#L}6!$#[%hO2SAU!#M0~!#M0/!#M,>!$J0%!t`$V!#M81AVQ!#|x>@c!s^&W!#MC%X!#LQ+AW!#MC%YO2SAZ!#E[%!sG1!#MC1[Q?~QAXQAZ!sO3!#MC$\!#MC%X!#MCLYQA\!#MCbAWQAW!#MC%AW!#MC9[!#MC~!#MCL!#w?'4GO3SA]!#MQYA]!#MQm!w=1!yR'A0!yR&^!#MY0^!#MYQ!#MVkL!#MV-!#@S$_!#MV-!#Jt9L!#MV'7k!&yS$1!#MN>z!#MN6{!$rK={O3SA`!#MK+`!#MK5|eQ<lQ?0Q!%VX$!uJ,PO2Q?G!#M8'!%<5$2SAa!uB9P!#M85b!#M8~!#M8~!#M8~!#M8~!#M8~!#M8~!#M8K!&kW&SAcQ?P!#Lf~!#Lf~1XQAT!#Lf-!%<c/!#D9S!#>7z!#Lc5aQAb!#Lcf<]Q3?Q3u!#LcCa!#Lc=P!#Lc~!#Lc~!#Lc~!#LcS!+SIi!wD3!#LcAc!#Lc~!#Lc~!#Lc~!#Lc~!#Lc9^!#Lc~!#Lcl7kO2!#L`~!#L`Q!#Ci$d!#L`2d!#L`B!s^%e!#L`%f!#Kn,e!#L`%gO2SAh!#De%!sG1!#L`1iQ?~QAfQAh!sO3!#L`$!$J5%Af!#L`LgQA!$J5cAeQAe!#L`&e!#L`9i!#L`~!#L`U<]O3SAk!#L`Zk!#L`~!#L`&!yR%l!#L`0l!#L`~!#L`>_O2Q?!#TH&!#J19_!#r}+[!'7^$!#LM?}!#LM6~!#LM=~O3SAm!#LM+m!#LM4?0e!%w/5g03`RSAn!s}/2]Q3T!t$%O2SAoQ>jQ2]QAoQ>l!s/'n!s/'r!s/'u!s/'x!s/'{!s/'~Q2`QAoO1SAp!$pC3AqO4SAreQArg03a[SAsp,2fxQ1ng03bgSAtQ1o!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%E<}O1SAuO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$7SAvQ2]Q!,G#%!s/~!s/j`Q!1im$!s$GSAwQ2]Q1?Q=2O1Q3]Q=2!-K>$Ax!s?6RO2SAy!s?6hO2SAz!s?6sO2SA{!s?6{!&ut$!s<180O2Q2`!s<'O1SA|!t}1}Q=4Q>`QAqp+05aQ2!&6Il^!&6I-]!s1+3i!s<,!&6_%!&6I%Y!&6I1^!&6I/A~!w78B0Q6{!&6J$Q!23c&5_Q2Rg03d;SB1Q7\Q2SO1SB!v?$=2Q72!%\Z%!s4+!$~M'B3!s<&<z!sE-rO1SB4!s7-sO1SB5!s7-|O1SB6!s7-}O1SB7!s7-~O1SB8!s7'J!t5'{!s8'h!s/'R!s/&8!sS'8;!s/':!sv,78!u7/79!s40:!s4+<|!s=-<!sK0=!s40>!s40?!s40@!s40A!s40B!s40C!s40D!s40E!s40F!s40G!s40HO!xf$!zp$3!s$CSB9!sGC:Q2]g03fLSB;g03gRSB<!&8;&!xh%g03hXQ80!%V#$!xX$B;QB<Q!-W`+VQ7PQ7\Q1!1vj$!sJ/WQ1h!sp-eDSB=Q1u!'{;$!ss=87!sn5!$q9&!#oQ%!sn%7s!snA2!sn5X!si+!'O0$!uF;^!sa%`QB;!w3,SB>!s1,?QAuQ!&F8$!&H{'!&Hj'!&HY'!&HH'!&H7'!&G~'!&Gm'!&G\'!&GK'!&G:'>]Q!&GC11pQ=R!u0%!s=0!uL&!sB8q!s=9r!s=9s!s=9|!s=9}!s=9~!s=820!s=86e!s=873!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=%>^O3!s$cSB@!s=7!tA$iQ7d!s/'e!s/'o!s/&>q!s/'t!s/'w!s/'z!s/'}Q2`Q>i!'[</BA!t1,!#de$>iO2SBBQ!&Gd$!t3%7d!un%!s=3e!s=6d!s=&`QBBO1SBC!t/&BA!t2&!s%%=2Q1EO2SBD!/,q$BEQ=2O2SBFQ3VQ!s4$!s/$DQ66Q3V!sV%!-_N$O4!+3W$80!tM&!sYC27O4Q20O4SBGQ7{!s\K2!t7'7s!sYHJQ2=!t7&Q7h!sYJ3c!sY+R!t4K:!sY+P!w0&F!#80-H!s/$9SBIQ<jQ3IQ3Tg03l0SBJQ31!'kf$2SBK!t+$!s9+Q!sU$O4SBLO2Q1JQBKg03m9SBMQ1nQAtQAvQ3JQAwQA}g03n:SBNQ2P!#E;%!0yr$B0O2QAqO5Q!'lw&8QBLO3dQ3Kg03oFSBOQ16f0O1Q16f1O1Q1!'e6$6f2O1f!-{i'1EQ6A!-tX$!s/%1O2O3SB!&vG%!sI,!'OU$!s/$0O2!sc&6f3O1f!3ra,SBQQBP!sB&4O1!t$$!,gQ+od!/V/%3f0!-uY8U2b!#pY$Ui2V2b!'~=$V!s+$DSBRQ!uM4BQpB112U!s+$V!s+$DSBSf0Q1<Q2QQ1RQ2PO1SBT!#vb%2P!w=%!uM$!sK%!uO$Q1<QBTO2O3dO4i2W1!+%U$WSBUf4f3!u/&L!-~Y+1bg040HSBV!&YA%b!&YAt_!s6'!#q,$!#Iv'jQ!#J42!#Iv%!'mJ'!#Iv%!sg$!#Iv'BWO!#5M6!&YA/BXg041MSBYQBIO1SBZ!yB%bQ2Z!#te%!6Kj$42QSB[g043YQ=4g044aO2SB\QB!3m9$2bO3SB]Q!'qd&!-{s%B^!'qp%!3in5!vr%5dSB_!#sq%`QBXQBIO4!/&\4!3l4%5!3l4&!s@%f0!'mT%!u>$6hSB`!u>&aO2O1g047jSBbQBX!sb$g0491SBc!sJ&dO!1lg$!#vp$!#w|%!uC$!xd,Q!x_+c!x_u`!x_/_!x_,k!xu4!x_&[!x_2`!x_1e!x_FfQ!xR0!wy+!wp+e!wp8Q!wk+aQBf!wk:c!wk&a!wk:fQ!w^%QBbQBf!ss&!wL9!/0cI!25R%5!25R$SBg!/0fZdf0Q!/0Q1b!w'&!4{|$!//A']!/05-!w^&!s:1!/0D']O!/0D/!//_=!26O<5g!|W%hO!/HMK!zv1e!zvub!zv/a!zv,m!s<,`!zv0]!zv2b!zv1i!zvFj!zv=!v:3!zm0cQBj!zm/Bg!zV5j!zV/j!s\&!zV3!vs0f!vsuc!vs/b!vs,n!w14!vs&^!vs2c!vs1k!vsFlQBZ!/2s$!vs1!z;+h!z;%m!w#>dQBl!~n:!1,8%5!1,8$SB!sC+f1!wA'l!wA/l!sv&!wA1!~iJ!28i%5!28i$SBo!~i$SBp!~lVh!~l5f!w+&f!~l1a!~X+SBq!~o,a!~o9a!~oL!29l<5k!wZ%r!~o5SBs!~r:!zw+h!zwue!zw/!-O^+40!s<,c!zw0`!zw2eO!'%;NQBZf3!zq51Kf6!v7%tQ!v:3!zn0g!v$&i!v$uf!v$/!+1/+4!v>5!x~-!v$/f!}y1u!v'DSBv!#53/o!|p+4!|p'v!|p/v!ux%!|p3!vj57!vj%w!z2&l!s5%x!vv>h!vv&j!vvug!vv/!'0&+42!w44!vv&b!vv2g!vv1y!vvFz!#5&9!18S%5!18S$SB{!w8+5!w8'z!w8/z!sS%!w80!#5$I!2?Z%5!2?Z$SB|!#5$%}!#5$Ul!#5$4j!v;&j!#5$0e!#5$,~!#5$+e!#5$8e!#5$K!2@]<5o!yt$C0!#5$5C1!#5$9!zn29!si%2!sx&n!#FCAk!zk&m!zkuj!zk/!#qq+45!s<,h!zk0e!zk2j!zk0C3!zkEC4!~c0|!zQ+8!zQ&C4!zQ-C4!ux%!zQ1!v</l!v<&n!v<uk!v</!#R7+46!vR4!v<&f!v<2k!v<15!v<F6!~%:!1@m%5!1@m$SC7!vV+9!vV'6!vV/6!sS%!vV-!~#I6!2DA%5!2DA$SC8!~#%C9!~#U60!~#5n!v9&n!~#1i!~#,C:!~#,i!~#9i!~#L!2ED<6!2ED9SC;!#?~:!z1'n!z1%60!z1um!z1/l!z1,8!s<,k!z10h!z12mO!#@-P!z',C8!yi+<Q!+Iw,61!u]un!u]/!#NH+49!us4!x`-!u]/n!|h1<!u`DSC=!|,/=p!{I$!|,/3Ip-0!{v5!1H5%6!7'>%C>!vD+=Q1R!$#c$C?g04:4SC@Q!s%7!se%?bg04;6SCAQ20Q1Z!v%&oO!%H}03Q!+v:$!&#I4oO1O2SCB!&LV%QCA!#v0'!v3%!sG$O3Q?bQ!t37h!t-0CB!%H6-!ss-g04<PSCCQ1up+04:!s\&!s{9!+eZ$!s{0h!tk3!sq$!x6&j!u\+!ts:[!sv3!$V+$!tn1=XSCD!sx,!'N8%!x9+SCEO2Q1Jp-0QCE!{E'!x#2!{E+2!{Euo!{E/!#Rr+4:!{[4!u;-!{E/o!{E1F!{EFGQB2!{E+G!z1%B?!#;|+3g04>5SCH!{L8!3iE%6!3iE$SCI!vK+>!vK03!vKt60!vK/o!vK,;!va4!vK&k!vK1!sg%!'PfLCJ!vH/J!ul%!vH-p-0f0i2X1PpB012Xf1!yX'!v3/C?Q!~L>1!{E5!tu$!~GH60!~G%K!~G;!sG%!|R7!t3%!~G2K!~G:Q!~B+;!}J;!sv$!~B3K!~BBk!~B=!tn%!~B2K!~B5Q!~=+k!~=7Lf0O6QCL!/~m&!vc71!vc%M!vc$!yS$!{Z3!2X`%6!s~%SCN!xM+@!xMB!uP72!xM6f0!x+72!x+<2!x+5!uO5!se$SCO!xDD=!wL<2!xD6O!xDBm!xD>2!xD6O!xD?m!xD5!|{$?f0QCMQ;cQC!1/`$!w{44!w{&2!s]$!wx+?!wxB2!u+61!}G7CM!wy71!wy<1!}#6M!waD<!vi<1!wa6M!waBl!wa>1!wa6M!wa?l!wa5QBRQ!#zW'TQC?!#zO&S!#zO2T!#zO'C?O!#zO$!#zJ%CP!#R^&L!sP$SQ1PQ1Q!s2%O2dO3QC?O3SCQQ8YQ1=QC?Q1=!xn5!3vz%6!3vz$SCR!xq+Bf0!xp?5!v;64!xp/SCSO2O3SCT!vF&!}-24!sK%U!y67!sB&VO3SCW!t7;hO2SCXO2SCY!wR,!%HL,SCZO1SC[!yH8?O2SC\O2SC]O3SC^!t3:7kO2SC_!x\/U!tH&`!yW=!#E0%a!uv%b!u7;[O2SCc!t&1!t?%d!yc:o!yc&SCe!t&%f!~L/Mf1Q2Tf0!~F7!1fk%6!1fk$SC!#op+A!zB$!xW=4!u563!~I3SCh!xT9!wP&i!xT7!sB&j!|w8!&53&O2SCk!v@,i!~j/SCl!xK8>!s]%m!t#<!~p3i!~pBn!~p>3!~p6i!~p?n!~p5g04>TSCn!#VOF!2h6%6!2h6$SCo!#{=Y68!#VL366!w`&6O!#VL-61!#{=4!s:2!#VI&!#5v$!#VIF6!2i3<6!2i3KfBQCn!vJ>8!vJ&6!vJ&p!{\+CQ!7UR+Cq!v^X7!v^55!v^&5!v^10!v^60!v^90!v^7!7VP:CO5SCr!vz,1KfC!+{+$Cs!w+&4!w+41Kf!59Y$Ct!w5&:!w5CQCfQ<l!#I,&!#8q,Q2TQ!#42'!vaV6QCf!vb34!#8R0u!#]k+o!vQ&SCvO2SCw!#]n+!s@,xO2SCy!#]t/o!vq&SCz!sK&{O2O<SC|!vz?BO5SC}!vz0B!vz&~!vz&3O1O3SD0!v}3D!v}$D1!v}&!42o5SD2O2SD3O2SD4O2f0Q<lQC|QD4g04>nSD5!0a`W!vq&bQCyQCcQ6XQCdQCeQC{Q!sxa^QCwQC_!sx$`QCaQCx!sxbWQCuQCX!sx$ZQC\QCv!sx`!}+$!yU%CS!s|$U!y^,!s0,!#R\$@7!#BP%CSO2!s1'UO!,<c0!'2VU!%4E>!/YQ$!&Q}$!-qH%SD!,zq&SD!&S&D!%NdD!,uNG!tB+!%?5$!%5[FSD8!v2&1W!'1p$1[O2SD9Q3wO2SD:Q3PQ!-BL,9!513,!{\-!%5K%SD;f0!+L}266!wb%ip+05jO4SD<!%>#/!0KQ%k!xB-!#<1%HQ@7!'/>%CS!sK$J!#Qz&!t#$5!#DY&D=!u2&!#DN'D>O!/~zk!&Uw'4GO3Q4>!s7&!s=+6cO3SD?!s-&@!%MtA!wD%SDA!uG/f!%_B$Q1ZQD>!u=/BO3!w#%SDC!&Tc&6!'sP$DD!ve01YQCuO1SDEg04JPSDF!#6p4DGO6!vo:!#Cd35!sX%H!t\/I!sN/f0O2SDJ!w-5!|oB!%QX?B!v~,3A!s/&:!&;<$SDK!%>,'!{AIL!t\&!u\-f0!#7g$!#Q-,!wE&Zf!#LO-DN!#7~%!{B-O!wG/!u}+O2SDP!wP0DEQ!w/5!,fQ,^!#<l'?SDQ!#4Ga!#3dg!%[JDD?!%C#GD?!#46[R!uy&!#3y'!%A&$!-0-$!w^,!6sE$QDS!#49CTQ!#3o1!w^1!4_p&!#N7+DU!yC+f0Q1k!#K;+@O2SDV!#4E$!{U'!sl'p+04?!+=Q%!z%+k!#DL,!t&%!,nC-!tO61vO2SDX!si,DWQ1k!+;0%SDYO3i2Y4os3!yO%Yg04V\SD!#`b$kQDX!tP%DUg04[<SD[!t&,O1O4!ts$!#MU$6!uP$\!sV$g04\TSD\!#S<$1!sB&v!sB'MPSD]!so06!#7:-1ZQD!'?@-D^Q1!#7J77kO2SD_Q!#7;,!#434D_Q!#5D$!#7[q<]!#7[-D@!#3R%`!#3PG!uG/f!%J+$!um$!#ro,SDa!#3/&Q!#791!z/'1YQCwO1SDbQDFQCuQC!x\$c!zJ+!vX2DH!#:u%dQ!#6^,!vQ6d!#7^/D>O2SDe!#77pV!#775DK!vc&f!#77O!tY&!u],M!#;;&f0!s6$N!vt/g!#7#2Q!#6e9DbQ!vi1DQ!#6y2!#3Q$D>!#3B%>!#7&1h!#7&~!#7&m@!#7&H@!#7&Y!uv&!#7#3QD!'%k-Di!vd&i!#7$A!#6}:!wv1!,v+'!#7,+j!y<+!#7,,!#SJ+O2!#7/6!s\-!sz+!#6}'!#6z,!#ED$DjO2!t%$a!#66%\!#`m,!#5^&x!sB&]!sB1!#5Y2b!v;/k!tT-!#E}/[O2SDl!#5Y4!~Y/Dl!#5Y-!~N6lQ!#3s$!#5yh9P!#5n,`!%YD-!#5kJD9!ux$!,cb,!#5aB!xk'1YQCyO1SDmQDFQCwQCxO2SDn!}~,!vh1DH!#9<%o!#5i4!va0oQ!#5X,!va6o!#610B!y_-!#6-g^!#6-6f!v{%!#6'a!#9t%!#6'%!&Vx0!#6$ODmQ!w01!#60'D^QDh!#6<9!%eL%DB!#6</!#69~!#69m`!#69H`!#69s!#iK,SD!6EU$QDp!#69a!x/1Ce!y@-kQ2Df0Q6n!#5}%Q1k!#hm'!#5f'!#6g%qO!#Eh3Ce!sB&r!sz+f0Q!sP-!#6>%r!t$%2DQCe!t;-D]QC!3h{$Czg04Nj!#`6/!%zbf!'x$%!'lyC!wH&lO2!%zj0O3O6OHQC!&0P$C}QD3g04OSSDs!#ac7p+067fBQ2ap+05mf:Q3KO:Q<lQD0QD2g04SRSDtQ1=QC~Q!$1v-7!$1vt4!$1v,63!$1v+?!s<,2!$1v/o!$1v14!$5C/D!$VGDg04T0SDvQB:Q2XO2O2O1!#dQ+f>Q2XO1SDw!y-$=!#dk,2O6QD0!yo$=!#h~+!s3$JQ1=f0!#mA-!yr$M!sj04O1O2QCsf0O6i2Z1!/Iu$Z!#ef$f<f1g04U4f1Q2aQ2aQ3Kf0O5O2i2[2Hr!sv$[!s+$0SDx!%hT-i2\3Hms!st$\!s+$W!s2%i2]4__rc!s4$]i2^5__rcE!s5$^!sq$\i2_4Hinv!s4$_!'o@$n211100001012!s/$0!%qQ$Wi2`3Hf!tZ%`!sSEa2H!8@O$a!sRC!s+$!1S:%n20!sL-!0vO$i2b1e!u-$bi2c4Hsok!s4$ci2d3Hfb!s3$di2e3Hv!s3%ei2f5Hpin!v6%fi2g4Hsc!-:6$gi2h4Hsc!|U%!5zR$A!vX'0!s2$012Bi2i2xl!s2$i!$}2$!0vI,MO1Q3GQ!5w2'O!0vS3QO!$x{$!#6H%!#kb$2[Q6p!s=%@<!#5}$SDyQ1W!#Ze$!sI's!$y]$Dz!sI%QDzQ1Wf2f!,HW'Q:U!0v3>!u'$!'v'%!tN&DypB1!s;$112>f!0v%&S!$j4$W!s2$!$5E%P!+$b_!#fTA3?!/KS+!#;pC!+QRL!0cR-!#;&I!+qe'W!v+$O2SD{Q1bQ3P!-mC$!#9u$Xf!#ou-!#:u07f!+u-&!7A:$!s0$f2p+04bO!%ux-9!st+p+05TO!'oC%p+05U!wc${i2j1!%wg$jf1!5Zy$6!#8A&!ti$|!sY,VQ1EQ<U!sT%!t;$!/S1$6Q1bQD|Q!'El%jO2SD}O2SD~!sb,!//z$!&4l&[!+:Z%!7Ew+!1:~&j!+_l$!uu$!1:|,Z!/%;+!sW%Q1XO5!t,,!#[6$V!sQ$!-HN+!/1R$V!t%-5OQ1Xf3O6!sS&Y!v9&!sO%!v6$!s}/!#=c$Up+!+9v%[!/,+,!s^%O6!t&,QQ1Xf4O6!sX&]p!u/%Xp!t]26!,}f%!,|0']!+co~!+co?Q1X!s/,!+cLESE0O3SE1Q!0za+SQ!,{_2!,{q'!,|''bQ!0xE/hO3SE2O2SE!,~u'!,|h'!0qz4!0w4-uO3SE4Q!sc%5!sH,E4!0w+$E!-#/&!,~6+!,~H'y!te4!0us@!0rK'E7!sE'TQ3JQ7Y!sB'!sJ/8Q!0rf+E9O3SE:O3SE;O3SE<O3SE=O3SE>O3SE?O3SE@O3SEAO3SEBO3SECO3SEDO3SEEO3SEFO3SEGO3SEHO3SEIO3SEJ!-Mn+]!0r4/\!#n%&5\O1fA!#EZ&!sB,!#FR'!s9$]!-Ma=!sH%^O!0pa;\!0@q%Q!0pI'\!0pII!0hP+!-a=6z!/R'/EKf6Q8}!-aj,!sB&!0gP58vO4SELO4O4SEM!&:hC!/#f\!/P8$;O2SEN!/Rl$EOQ3!0WK,!slG91!0?v$EPQ3?QEN!#M7'SE!0U]C!u2W!tq&!0hvQ9!zz$R!tq4S!tqD!&P#D!0d[D!#<aB@!tc,!srD!#RG8!,BYB!wd%!0cKd!0AaB!w%%!t6fD!xtH!t6M!,Tg:L!uFH!,Uz,ET!t9[N!wiH!t9/U!|Ow!,Xr$!z/-!w-F!tc/V!tc+!0_LX!s+$!&E;MQ!0X`S]!#8D+f>f?fSfZf[p!0?i&Xp+01hp!3,Q&0p+044p!1W%&Qp+05R!0X`:!-^i:^!$CI%!-6m'!+{=~!+{=8!#A/0!+zrEEW!+og$EX!0W~/!-`m7EW!0Wo'!w[$!-`m0]QE0!0Wi/E1Q7SQEI!#=v/!0Wi9@!#=t%!s@+9gQ9hQ!0VoR!0UF4!s+$EK!/Db/1!'dV-!#<Q&!&P;D!#3dD!0tFC!0QS^9E!#56E!,R2+!0N2vQ!0IxJ^!}9'!xO+>!}05!|~%!|y&?!|yYEX!0IxDEW!0Ix>!zu%S!zu1XQEH!#Dq%:EQ!0FU,^O!/<v0RO3SEZ!#E&0W!tC$0!%y'$E[!s4'WO2SE\!tJ6X!tJ1`QEGQ!-WWF!+A//E]!s3'!-WLX!$7C05\!s{%!-zO-E_!-WY+E_!-WY3?!6/K'!s</E^!#Y|'E]!-WY1!t+/!#m</!s%/!0>B9EK!/&a8|f6!~0+`!~0f!#<HV!/?w0SEa!sVBx!#H</O7SE!&k=C!&c<E!#F0e!0<l[!0:ZC!0|\$!0:Z,Ec!wQw!0<B%!#L7H!0|Y%!tc/d!#6L+!09Ip!04vA]!#3t5!#@R/!#@C>!04vNE_!#3<;SEeO!-Z\0TQ:sQ:tQ!04-':vQ!02\0SO2SEf!tN1SEg!-[<4!t&0!-[<-E0!02:'E!#WR+2SEh!-[L1!#69$`!#690aQEF!tj'}Q:~Q!t[1!t8,E[Q!sx:aO4eSEi!s{,E3QEE!#@+%E^Q1EQ3fQ!0/^$A8!0/SH!0%79!1=w$v!#4m0!#V,,O!0%/w!-AJ%!#S@H!}_%!#4z,j!#?jD!0#:D!/}i~!uOP!/}iM!/|ND!/{kD!/[6D!/zBK4GO3SEkQ!,>B/7!#4Pm!{+6RQ;TQ;VQ;ZQ;[Q!/wc'!/wH$<[Q!/w3~!/w33!#5y6p,1Sf>f?!#5w5!#5r%!/w33E^!#l~$ElQ;cQE^O1SEm!/w-1E0!#M9%n!-Dl$Eo!s`$\!s`&!3j?$!s9'hO2SEq!s4$n!+2]$ErO2!#C|4E3!#4i0iQED!#M?/!/w-&[!s'$f>!#l++[!wW$J!#Oj&!/93>]!/937[!/93-[!/93+;jQ!/u&&!sA$Hp+05LO3!#7w/!#HiN!/u&CEW!&A8$Es!#Hl?i!vJ1jQEC!#85-!u%-LO!/7X<E0!t;&t!#8K:jO4eSEu!t9-mQEBp+05B!sm1lO2!sj$!sh4m!sh$v!#95,5QEA!#952!yE$!x'$Q1u!/u&+A8Q?\!#9FFs!#9F<!#G:73!#G:%!#G7~!#G7B!07gJt!#G41!#6SC!/nGZ;xQ!#:mF!#:%Wu!#EN0Ea!u>F!/mE~Q1!6=$$!/m/K!#9Q$!/m/~!/m/1;{Q;}Q;~Q!/kR61u!/kR,<[Q!/kH~!/kH:!#UP2]!#9`NElQ!#9M0Et!6CA$EwQ!#97&!#9+%t!,:k$Ex!#9+75!#5`/E6QE@!$AWa!/jLa!yl%!/j>+!/i^S!/i>'4cQ<:O2Q!/hpB]!w1$!#:40!si&EwQEr!vl&oQ!va:6!#9C0tQE?!#<g-!#7?$[!/hp-g!s'+k!#<t'3gQ!#<t,3h!/hp>i!/hp7gQ!/h],g!/HE3!s_$p+03jO2!#<oYs!/f$DEW!/f$>!#:r$t!vO1vQE!/9/&<CQ<DQ!#^>4!#^3+u!wI7!/cZ-E1Q7yQE!/6aH@!/e8,SEy!#^0`!#]s0z!s3/{!#^$,{!#^$3@F!#^$7z!#^$+y!#^$2z!#^$B!/b+?<K!/arC!#~v&5!s65|!$?~$SE|!#>=d!#\f~!#\f+!#[SD!#Z8,!/`@g!/^87!#Y|9!#Yz&!#Yu2!#8B1!#YpB{!#Yp=}!#Yp0!#Y87}!#Y8=x!#Eu%!#Fa5y!#Y$3<Q!#X=-7jQE;Q!#G&2:Q!#FR/7QE9!#627!$9{'Q1Xf2!$1$&!$n4,1!0C}4!$Nlb!0d}-!$Nl<!tL&!vQ$!'J[11kQ1X!$1t+X!#M#+!tiD!$V-[!u$-!uUC!1]6,!uW>D~!$Q=5!#8uK7!#NfE!#_r&!#8z>E7!#@-0!$8L'!%&c&XO!$CP&Eh!#MX7E8O4eQ!/<k$E1!/<kJ!/8-+!sk$!$:5%QQEJO3O4SE~eQE~Q!/<O1^QEWO!$<X&E8!s/'7!$;D3!/;VN!$<X'!$<u+!/;V<E3Q!/:o@SF0!/:]0^QEWQF0O4SF1eQF!+-P$!%8J%p+05a!/:X$F!2fd>a!/:X$F3!/:X$F4!sG6TO2SF5!/:X$F6!sG6WO2SF7!/:X2F8!sQ52XO2SF9!z+$Sp!$<5&O3SF:!,vl$F;O2SF<O2SF=O2fNQ<lQF4QF=!/:c$F6QF<!/:c$F8QF;fE!s1$:Q!/:X$V!/:X9!uy$!$&i+a!$&it!&o]A!$&i/!&o:8!$&i0F>!/:85F3!u=&F>Q!/:04F5!sD-!/:$3!wf$!sD'!/9x3F9!sD-!/9h7F?eQF?eQ=1QF>!vc%=4O3SF@eQF@Q<lQ!/4s$!/4R$!/47$!/3s$!/3W7!+o}$FAQ!/3W'_O1Q=FO2SFBO2SFC!s[/!w$%2SFD!$O:%^Q=JO2SFEO2SFF!sQ23jO2SFG!-Im%j!//B$FHO2SFI!tY1S!tY-JQ!-@m'!tY$YO2SFKO2SFL!zY&MO2SF!sr$OO2SF!|j$!|K$RO2SFS!//0F!/#+7Q=iQ!/'c1!-{n8>QFS!s/$!/'c+Q=oQ!/$92o!t39rQ=sf0Q!-||,o!t48@QFRQ!-||GQ!t79uQ!-yu5Q!t:8BQFQQ!-yuH!-uv7Q=wQ!-w46W!t<8DQFPQ!-w4H[!t<7!$I1>!-q#,!$2]f!#~5D!$3#D!'\<D!1~/D!-n~E!-^[N!-mE~012KQ!-ioMa!#ZZ$`!#IF+AfBp!-ij&[p!6_c%!,1Z$3p+047p+05Tp+05U!-io6FCQFO!s/$AQFBp!$`D$P!$`?+!s%2!-e:,!$NRD!$LhD!$K?D!-d9D!$E`D!$DoD!$CT,!-c8rQ!-`aM`!xT,fAfBfG!x97!-`a6FFQF!#?]$DQF!/~H&>;Q!-_A&`p+05!6yd3!sL%=Q!-]@&!sL$!-_g1!t-&IQFM!s/$GQFH!#441!#:Q$l!-]@'lp+03m!#5P7!-U</!sR$!sY=!tH&LQ!'}X$FJQFK!tH4!#;C%aO!-U2/!|4%3j!tR9AQ!-Qp3!8]?%!sc>!-Qp9!#=1/!-Qg'!&hq~!&hq8!#C2/!&hNFFT!-QG$F!94&$QFU!-OS9FT!-QG$F!9&|$QFV!sO>LO2SF!9+0$QFW!-QG9FT!-QG$F!9-'$QFX!sx>NO2SF!9%@$QFY!sO>OO2SF!8xb$QFZ!-QG9FT!-QG$F!,/z%F[!-QG9FT!-QG$F!8{i$QF\!-PM9FT!-PM$F!8wQ$QF]!-PM>SF^eQF^eQ>QQF!',q'S!s/'!'-'Z!-M^4SF_O2SF`eQF`Q>bQ!-MJ'!&jk~!&jk8!zY1!&jHD!-M#$FaeQFaQ<l!-FD+!#Lx&d!u9ua!u9/`!u9,l!u96!s/&!#3~'!&1dMFbQ>jO4SFcQ!-Hm-bQFbQ!-Hm'E2!-L-$FdO4SFe!sP?4!sP&fO4SFg!sP5>rO4SFh!s?6uO4SFi!s?6xO4SFj!#J[%kO2SFlO2SFmO2SFn!#JL$?7Q!-I\&Q?9Q!-GI1mO3SFo!#6v5?<Q!-E61!sQ$p!#6d2!%2:,9!tb$7JO2SFq!-E60Fq!-E6/Q?@!sQ$!-E1,?!,fx,!sn$!-Dh&!s1%!'jr3FceQ<lQFeQFn!#a/&!$J53a!#N6$!%1r$!-Dh?b!sP%s!%HP%!+/'%01!-Dh-FrO2SFt!uI'r!sR,SF!1LR,1!#k-8!#j-~!#j-~!#j-A!-CHg!-Ax7b!wa&cO!#j-,CfXf_f`p!,R2%49p!#{J&WO=SFv!z]/SFw!#MkD!+&_,!$N@g!#MI~!#MI'!wF-!sH:!+&_,A<!#L{|!+&&SAU!+%m~!-?~K!yr9p!,Y4&]p+01m!yv+VO?SFx!#5P2!~a%XO2SFyQ;cQFrO1SFz!-?~4Fb!$YD$F{!sU&|O2SF}!#3N&{!#3N-~!#5t+E2O!-:u4Fd!'z%-!t&$!'z%'FdO3SG0!#65'G0!#655e!#65$gQFmQ!-?~1`!-<[/!s8%!0Ig$!-?{7b!}1$O!7I#~!7I#8aQ!-?{X4c!z:1!-?{'!u@$MO!-?{AFb!$<~$G1!-?{0G1!vD,!x+-4!x+7f!x+>fO3SG2!x+,2!x+6g!x+%hQFlQ<lQ!-?W$!,}34bQ!-??/G3!x-+?hQ!-;5-mO!-;56G3Q?l!+@3+b!-9d-Q?nQ?oQ!#>r8qQ?rQ!#>b0Q!-37$!-2i$Cf1Q!-#|HFq!-#|$G4!#?&-!-#|CbQ1RQG4O1Q!-#g:!#An$!-#g,@!#?_2!-#K&!s1%!wJ5h!wJ%iQF!$0m%Q!#?G'!#?J-Fs!$'i,G!,H'@c!-#;'!,~~;!#?^/!s~,6!s~@!v,$FrO!+R33G7O!+R3P!#;bf!$a^~!$a^N!#=:~!#=:+!$blD!#BFO!,sc~!,sc+Q!,nJJ!#B{9D!#B}'!#<723!#C95Vp+05WOGSG8!#442@DQG7Q!,l~-b!{`$!&>_%!#C`~!#C`~!#C`N!,lW|Q@_Q!#@^0!+DL/Fs!+DA1Fs!+DA/?!,gu@c!#4H$9!+DN$G:Q!+C\'G9!+DN$G;O2SG<!#4d$!sG2!#52,=O2O2SG>Q?~QG:QG<!sR3@iO2SG?!+DQ$G:!+DQKG;QG?!+DQbG9QG!&0{&G9!+DQ8G>!+DQ;!,eG$1!u8$@!,eG+1iO2QD}!#G--SGA!,e?/1i!,e?3GB!,e?/!#@t1PSGCQ@~Q!,]=,kO!,]=49!,]=-7p+!%GS%_O7SG!%i3-!+BN5i2k!,\z%7!s7$ki2l!s7&!sZ%l!s+$!+Bp8FyQ!#G\'bQ!#G>/!xz,E!#;-E|!,]3=!#>5$!,]3,!,\}-!sC$!,\o&!s1%!#>54i!#>5$jQ!+h11G6O2QFu!ti%!,8r4!#?x$6!#<q5F!#<q~!#<q~!#<q~!#<q~!#<qb!,Yo~!,Yo+QA?Q!#;V4A9QGFQ!,U^-bQG6!&U{+!#\k~!#\k~!#\k`!,TkgABQ!#[~0!#?A~!#?A~!#?AL!,R?|QAD!#?A>G5!#?A1G5!#?A<G=!#?%%G!#>4,=!#?%%HO2SGI!#?%%!sG1!#9,'!#>~$JQ?~QGGQGI!sO3!#>~$K!#>~%G!#>~LHQGK!#>~c=QG=!#>~&=!#>~9J!#>~;G@QGAQGBQGCQAJQAKQ!#=;B!s+$!%ip$!#<}>!#T7-GEO2QF~!#:z@EO1Q!,LY:!#<e$!,LY,!,LK-!#<e$O!#<e+!,L=5Fj!+XI2Q!+X@'!sf$!+WN%!+X5&Fd!s/'fQ!+X5=!+Ws0SGLO4SGMeQGMQ!+Wj+!'mM%!+71~Q!$\2%!+71>SGNQ2!+5W+!+6n0!+6c0!+6X0!+6M7!$M,&Q!+6/-SGOQ=4QF_QGLp!'Mj,!#wTg!']\A!#yg0!$J}7SGP!+5b5cQ2RQB1Q!+5U9!+5H4!+5@'!+58'!+50'!+5$'!+4xG!%am%!s4&u!s/'x!s/'wQ!+1rCGQQB>!+-@n!'|k4!sB$!'|g,E2!s/'!'~E$!'|g:!'|U-SGR!ss,!'{p-!%f$$4!s=6E2O!'|F6!s=$!'|>'G!ye$!'x{-BG!%e]+QBHO3O9SGSQF0Q3IQ!'x=3!s@$O4SGTO!'x=%Q!'x81GNQGOQ!'x3'F!5s#&GPO2QGL!'x3/GT!'x3$Q!'tD<!'bq~!'bqB!|01!'bNEGUQBYQGSO1SGV!'so7QB[QB\QG!8gj$2bO3SGW!$N#%B^Q!'bgAGUQGS!'Lv+!'bM+!'fh&GUQB`!tO&!'2f$BbQGU!sd%Bc!s@&YO!'nP6O!'rv9g!w>ud!w>/!3on+3o!w>6!s/&S!s^+!$+vLGZQ!wM0!w0/!$Vt$i!'SMAeQGZ!w9/!&qm+5g!#5d%e!',k0!wP+ZQ!wH-Z!ss&!w@9!'M|8!'fW[BqO<Q!'dX;!xL2!'a\~!'a\8!|d1!'a9EG[!x5=!'d8AG[!|?0o!wm5[!wm/[!s\&!wm3!vP0!'a6~!'a68!vP1!'`kEG\QGV!'o^,!vP+2dQ!'cjAG\!vP0!'a4+!'o8&G\!vP/\!s\&!vP1!{7:!'`fZB~O<Q!'^g;!w_+l!w_ui!w_/h!w_,4!w_6!s/&S!s^+!'SXLGV!'l`,!{E,tQ!'ai2Q!'`r~!'`rL!un0!'`OFG]!yl0!'`O+!'l4&G]!yl/]!uU%!yl3!v>3!'l'%60!#7lA!'`}~!'`}@!vG1!'`ZEG^!vG/!'`@,!$f?&G^!vG/^!uU%!vG0!}39!'_r[C:O<Q!']v;!wV/!'hk&62!wVBo!&E/%!'[k~!'[k8!wV1!'[HEG_!wV0!'^,+!'hH&G_!wV/_!uU%!wV1!uq-60!uq&!'V?~!'V?8!uq1!'UtEG`!uq0!'XY+!$l~&G`!uq/`!uU%!uq-!'gc>CN!'7xZ4!'4@&!ve%1Sp!'LN&!'0S+m!'3~'!'7B=!&CD$!'7B7!7#PP!xK+2!xK&4!&MGt1!xK-6!+#_+4<!xK6!s/&S!s^+!#:#M!x_-!'R9+!'fY05!uTu2!uT/!s1,4=!uTB2!uTPSGa!zo/ap+063!zo0!'fM-!'Dl,=!'P70!'D4&CiQ!'Yc&!'Ce&kO3QClQCm!sz+SGbO!'b6&Gb!t&7!vz/6!vzu3!vz/!+#7+4>!vzB3!vzRc!'^`,Gc!{m%B>!#5^+3Q!'a}-!'<O,!'ac0!&Vk~!&Vk8!ux0!&VHESGd!ua/d!{z%!ua-p-0!#hA%!'a>,!uf/!yd0!'PH&CU!yd+V!yd&YO3QC[QC]!yd-ef0O6QGe!']]+DHQ!']E0C!#LU+!']'2!w$%!'IV46O!'\wJ6!%1Q$!sj;!'\wB!'HC$!t9,!'X98A!sl&2!'O^+?f0QDHQ;cQDH!'[+,!'Fl,?!ub66!tv65!ub6!s{$!uc55!uc3D=!sW+I!sW1DV!u$-QCPQ!'W;B!8Jy%6!8Jy$SGf!u?+!'W;1!sK%!u>58!u>/SGg!w>-!w;28!sH%h!uY7!sB$O3SGi!t1;hO2SGj!t+-G!-;t,SGk!x2:CO2SGl!t&%m!x8/!'Tp>!69t%6!69t&!v0&!'Tm2!sI%!t~57O!'jM8!v-27!u0%n!v-77!{F<7!{F5Gn!{1DB!{10Q!'R]H!757%6!757_6<!#A`-:!uV&:!#A`/!{s$!#A`C!75S<6?!'Q|j<!ui&:!ui%!'QeY;!ui/9!ui&9!ui14!ui2!'Pk-!'Pa'8!ui4!'PX'>!'PXCGmQ!'PX'!~6/Q2TQ!{r+!uTV:QG!'PR,8!}x/SGo!uX,3!'P8&GpO2O<SGq!u^$!'OO,!'OE'7O1O3SGr!ua0!'O<'!8Vo5SGsO2SGtO2SGu!'O<&GqQGu!'LI^:QGiQGoQGjQ6XQGkQGlQGp!sx`!xh$!vF%Gg!s|$h!vO,!s0,p+062!'MC+Gg!'MC'Gh!$86&QD8Q!'IG7:!$Gz$!+3k$O4SG!$-M0!'IG18!'IG7G!%[#+!#3r+9!#3r%Q!'I53DAQ!'G#,:!&V$4YQGoO1SGwQ!'Fw$!y=2x!&vl'!tG3!#5}39!#=B0Q!'Fa3DLQ!'D:,:O!'D:-!tc0GwQ!tG1!'Ct'DRQDTQ!vV2!sU1!'?&'3!'0#&Gy!u0+f!'@-0D!'/z8!%0{$C!%$J%!&yY-!~p+!t#%z!'@';!'d1$vO2SG{!si,GzQDY!sX&YQ!'?l'G{!t9%GyQ!'?g&63!'?g+!6DE$!'0k$Gl!'1/&!#;{$!'1&%Gp!'1&+!se-6OHQGq!&x@&GtQ!&x;=;!&x;&61!&x;,GrQGsQ!&x67;!#HIt8!#HI-7!#HI+C!#HI5!s/&!|9+!#QmMDvQGQ!&w}27O1Q!&wv1!#=s$6QGr!#Bz%!#8;'Q!&wv39O!&wv8!|V$!&wv%!zn$ZQ!&w?0!s;$!&w8/!s+$]!s+$!&w#%!s+$_!&uvG`!sLH!&vjc!tl$!&vC$!&y0$d!s+$!&v}$!&4L$g!s+$hi2m2G!%:A$mi2n2G!&7o$ni2o2C!sV%oi2p2R!s2%!$b3$A!v--!&vr5!4s=&1!4ok&1f0p+042!#3O%B!s+$:Q!+O~HU!#wA%S!#Au^5T!52:'!/Gf$!+Cz?Q!#AY;5!;U,Mei2q3A1!yn%qi2r3A1!/+d$ri2s3C5!s@%!&z{$si2t3C!sS&ti2u3C4!x5%ui2v4Wlb!sN%vi2w3P18!t3$wi2x2P9!s2$x!x|+0!yJ9i2y2P!tk%y!yP7!sR1z2P!t2%z!sR?2!sR${2UO!s2${i2|4UPB!#:c$|i2}4UST!#8W$}i2~3US!s3%~i303FRIpB2130i313Pz!zU$31i323Pza!s3$2i333Pin!s3$3i345Pstrm!s5$4i352PS!s2$5i363MO!s?%6i371T!s1$7i383MZ!s>%8!s9'93_H!vR$39i3:3HGR!s3$:i3;3_H!ul$3;!v@D3<3_H7!sS$<!sSE=3_H6!sS$=!sSE>3_H5!sS$>!sSC!xcD3?3_H4!ss$?!sSE@3_H3!sS$@!sSEA3_H!yf$3A!sSEB3_H1!sS$B!uwEC3_H!s3$3C!sSED2_H!sR$D!zhD3E3Hfl!xv$Ei3F3HIN!s`$Fi3G4HOUT!s4$G!uDEH5H!zG%013H!tqEI3HPB!sS$I!sSEJ3HHD!sS$J!sSEK3HPV!sS$K!sSEL2HW!sR$L!sREM2HS!sR$M!sREN3Hsp!sS$N!sS=i3O2RF!wB$Oi3P2Ch!s2$Pi3Q2Cp!s2$Qi3R2Cw!s2$Ri3S3Hol!s}$Si3T3Hao!s3$T!weEU4Eout!sT$U!sTEV3Ein!sS$V!ubEW2Lh!sR$W!sREX2L!v5%X!sREY2Lw!sR$Y!{+EZ2HC!sR$Z!s+$@i3[2MF!s2$[!t8C!sL$A!sLH!}_F\3HR!tY%\!sSC!wNC!sl$C!sLHD!xBE]2Zs!sR$]!sxHP!v/HQ!sLHR!x/C!v{%i3^2MP!s2$^!w/E_2M!}E%_!tRH!#65E`3Hpb!sS$`!syHD!syEa3Har!sS$a!sSEb3Hsc!sS$b!sS'1!{X<c4El!4EX$3ci3d3Eh!s3%d!xxEe3Ew!sS%e!sS=i3f3HS!#;@$fi3g3HR!|j%g!t/Eh2H!#8&$h!u>+0!u>;i3Rx!#@v$ii3j5E!'ip$213j!sH$Yi3k5R!s;+ki3l3Cx!#:O$!$V'$oi3m3Cos!s9$mi3n3AGP!s3$ni3o4AG!#D<$3oi3p3AG!u;%p!wTEq3AG!yw%q!z}Ci3r5Wlbs!s5$3!x^%Di3s2AG!s2$s!{fE212Ai3t2S!xo%ti3u2S!#7%$u!w7Ev2Bx!sR$v!sREw3Rh!t3%w!sSEx3C!sS&x!vPEy2R!sR%!#GsD3z2C!sR%z!sRE{2R!v$%{!sRE|2C!sR%|!sRE}3R!'FF$3}!sSC!sL$l!sLG2p!sLHo!t@Hm!u;E~3Rt!#BT$~!sSD403C!sS%40!sSE12Rt!sR$1!sRE22C!sR%2!sRE32G8!sR$3!sRE42G1!sR$4!sRE52G!s2$45!sR?!}f$463H!~u%46i473Hp4!s3$7i483Hp!sm%!#OS$!5AO$mi492E!~+$49i4:3P1!sK%:i4;3HR!s@%;i4<3HDI!s3$<i4=1h!s1$=i4>1C!s1$>i4?1N!s1$?!t$$ji4@1!se%@i4A1X!s1$!#V5$Ci4B2m!uw%Bi4C4regs!s4$Co").
Qed.

(* ===== gzindex := 0 (the state field at S + 64) ===== *)

Lemma dsl_upd_gzindex6 : forall mem0 S0 p0 ds0 v,
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc mem0 S0 p0 ds0 ->
  0 <= S0 -> S0 + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc
    (wbytes mem0 (zw (S0 + 64)) (Z_to_le_bytes 8 v)) S0 p0 (set_gzindex ds0 v).
Proof using .
  intros mem0 S0 p0 ds0 v H HS0 HS1.
  exact (fields_write_field s6u_segs mem0 S0 _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply (HFS_d S p zp ds sp DEFL_K6u); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_gzindex : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof using HH. scalar_head dsl_upd_gzindex6. Qed.

Lemma DI_st_gzindex : forall m1 m X v a, DI m1 m X -> a = S + 64 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof using HH.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindex; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3 ] ].
Qed.

(* ===== the header crc: crc32(strm->adler, pending_buf, pending) ===== *)

Lemma call_crc_pb : forall regs m1 m X (ra' : word),
  DI m1 m X -> HREGS regs -> getr regs 1 = ra' -> ret_ok ra' ->
  getr regs 10 = zw (cs_adler (ds_strm X)) -> getr regs 11 = zw PB -> getr regs 12 = zw (ds_pending X) ->
  0 <= ds_pending X <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  (forall i, 0 <= i < ds_pending X -> 0 <= arr_get (ds_pending_buf X) i < 256) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_crc32_z) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DI m1 M X /\ HREGS R
    /\ getr R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X)))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r)
    /\ 0 <= crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X)) < 2 ^ 32.
Proof using HL HRL HWF.
  intros regs m1 m X ra' HDI HRG P1 Hret P10 P11 P12 Hp Had Hb. pose proof HRG as (P8 & P2 & P9 & P18).
  assert (Esl : arr_slice (ds_pending_buf X) 0 (ds_pending X)
                = map (fun b : byte => bv_unsigned b) (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X)))).
  { unfold arr_slice. symmetry. apply bZ_fbytes_slice. intros i Hi. apply Hb. lia. }
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DEFL_K6u, DEFL_FR6u in Hsp, MF.
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1.
  apartF 0%nat 5%nat A05. unfold DEFL_K6u in A05.
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hrd : rdn s6u_segs m (zw PB) (length (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X))))
                = Some (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X)))).
  { rewrite fbytes_length. replace PB with (PB + 0) by lia.
    apply (cells_rdn s6u_segs m PB PBL); [exact Hpb | lia | rewrite Z2Nat.id by lia; lia | lia | lia]. }
  rewrite fbytes_length in Hrd.
  (* zlib 1.4 (                 ; STATEMENT CHANGE on a code fact): the header crc's call is `jal crc32_z` (deflate+0xe08
     in the 1.4 UBSan ELF; 1.3.1: crc32), so the entry above is f_crc32_z and the contract is Crc6u.crc32z_run6u *)
  destruct (Crc6u.crc32z_run6u_rl ROM HRL m regs (cs_adler (ds_strm X)) PB
              (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X))) SP ra'
              ltac:(rewrite fbytes_length; exact Hrd) Had ltac:(lia) ltac:(rewrite fbytes_length; lia)
              ltac:(rewrite fbytes_length; lia) ltac:(unfold Crc6u.CRC_FR6U; lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; intros x Hx; apply MF; lia)
              ltac:(rewrite fbytes_length; unfold Crc6u.CRC_FR6U; intros _; lia)
              HRD Hret P1 P2 P10 P11 ltac:(rewrite fbytes_length, Z2Nat.id by lia; exact P12))
    as (R & M & Hms & A10 & A2 & Hfr & Hag & HGR').
  exists R, M. symex_pc_lit_in Hms. split; [exact Hms|].
  split; [eapply (DI_scratch m1 m M X _ HDI Hag); [| exact HGR']; unfold Crc6u.CRC_FR6U, DEFL_K6u; intros x Hx; cbn in Hx; lia|].
  split.
  { unfold HREGS. rewrite (Hfr 8%bv eq_refl), (Hfr 9%bv eq_refl), (Hfr 18%bv eq_refl). repeat split; assumption. }
  split.
  { change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X)))).
    rewrite A10, Esl. reflexivity. }
  split; [exact Hfr|].
  rewrite Esl. apply crc32_upd_range. intros b Hb'. apply in_map_iff in Hb' as (x & <- & _).
  pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia.
Qed.

(* ===== +0x774: hcrc = 0 -> EXTRA_STATE at +0x870; else the crc32 call (ra := +0x798) ===== *)

Definition gzx3_pc (h : gz_header) : word :=
  if gzh_hcrc h =? 0 then ((waddr! (AddrU.f_deflate + 0x864)) : word) else ((waddr! AddrU.f_crc32_z) : word).

Lemma gzx3_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw G ->
  ds_gzhead X = G -> gzx_cells m1 G E N C h -> gzx_apart G E N C h -> 0 <= ds_pending X < 2 ^ 31 ->
  0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x768)) : word) m s6u_rom) (mkst R (gzx3_pc h) M s6u_rom)
    /\ HREGS R
    /\ (gzh_hcrc h = 0 -> DI m1 M (gzx3_st h X))
    /\ (gzh_hcrc h <> 0 -> M = m /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x78c)) : word)
                         /\ getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw PB /\ getr R 12 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HP HWF.
  intros regs m1 m X G E N C h HDI HRG P10 EG GC GA Hp Had.
  pose proof GC as (G0 & G1 & G8 & Ct & Rt & Ctm & Rtm & Cos & Ce & Re & Cxl & Rxl & Cn & Rn & Cc & Rc & Chc & Rhc & _).
  pose proof GA as (AG & _).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia].
  clear Ct Ctm Cos Ce Cxl Cn Cc.
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32.
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_pending_buf C16.
  zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16.
  unfold gzx3_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
      [false; false; true] [RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
    5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_cut_sc.
    (*      (             ): the run's 9 tagged goals, closed per goal by close1 in goal ranges, the last first *)
    1-9: try close1.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [(hregs_via HRG Hfr)|].
    split.
    { intros _. unfold gzx3_st. rewrite (proj2 (Z.eqb_eq _ _) H0). cbv [negb].
      eapply DI_st_gzindex; [| reflexivity]. eapply DI_st_status; [exact HDI | reflexivity]. }
    split; [intros Hc; exfalso; exact (Hc H0)|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    pose proof (FlushPend6u.cell_low4u s6u_segs m (S + 40) (ds_pending X) C40 ltac:(lia) ltac:(lia)) as C40w.
    runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
      [false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 63); (40%nat, 2 ^ 31)]
      [G; hc32; cs_adler (ds_strm X); PB; ds_pending X].
    5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_cut_sc.
    (*      (             ): the run's 11 tagged goals, closed per goal by close1 in goal ranges, the last first *)
    1-11: try close1.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; exfalso; exact (H0 Hc)|].
    split; [intros _; split; [reflexivity|]; repeat (split; [(reg1 HR Hfr)|]); (reg1 HR Hfr)|].
    (fr_weak Hfr).
Qed.

(* ===== +0x798: strm->adler := the crc, EXTRA_STATE, gzindex := 0, on to +0x870 ===== *)

Lemma gzx4_blk : forall regs m1 m X v,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x78c)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrU.f_deflate + 0x864)) : word) M s6u_rom)
    /\ DI m1 M (set_gzindex (set_status (set_strm X (cset_adler (ds_strm X) v)) EXTRA_STATE) 0)
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HL HP.
  intros regs m1 m X v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_cut_sc.
  (*      (             ): the run's 6 tagged goals, closed per goal by close1 in goal ranges, the last first *)
  1-6: try close1.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split.
  { eapply DI_st_gzindex; [| reflexivity]. eapply DI_st_status; [| reflexivity].
    eapply DI_st_adler; [exact HDI | reflexivity | exact Hv]. }
  split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.

(* ===== pending_buf's first [pending] entries stay bytes across put_byte ===== *)

Lemma pb_put : forall s c,
  (forall i, 0 <= i < ds_pending s -> 0 <= arr_get (ds_pending_buf s) i < 256) ->
  0 <= ds_pending s < arr_len (ds_pending_buf s) ->
  forall i, 0 <= i < ds_pending (put_byte s c) -> 0 <= arr_get (ds_pending_buf (put_byte s c)) i < 256.
Proof using .
  intros s c Hb Hr i Hi. rewrite DeflateSetters.pending_put_byte in Hi. rewrite DeflateSetters.pending_buf_put_byte.
  destruct (Z.eq_dec i (ds_pending s)) as [->|Ne].
  - rewrite arr_get_set_same by lia. pose proof (wrap8_range c). lia.
  - rewrite arr_get_set_other by lia. apply Hb. lia.
Qed.

Lemma pblen_put : forall s c, arr_len (ds_pending_buf (put_byte s c)) = arr_len (ds_pending_buf s).
Proof using . intros s c. rewrite DeflateSetters.pending_buf_put_byte. apply arr_len_set. Qed.

Lemma gzx_pb_bytes : forall h X, ds_pending X = 0 -> 12 <= arr_len (ds_pending_buf X) ->
  forall i, 0 <= i < ds_pending (gzx2_st h (gzx1_st h X)) ->
  0 <= arr_get (ds_pending_buf (gzx2_st h (gzx1_st h X))) i < 256.
Proof using .
  intros h X H0 HLn. unfold gzx2_st, gzx1_st. cbv zeta.
  destruct (gzh_extra h);
    repeat (apply pb_put;
            [| rewrite ?DeflateSetters.pending_put_byte, ?pblen_put, ?DeflateSetters.pending_set_strm,
                       ?DeflateSetters.pending_buf_set_strm; lia]);
    rewrite ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_buf_set_strm; intros i Hi; lia.
Qed.

(* ===== the record branch from +0x264 (status 57, gzhead <> NULL) to the EXTRA_STATE body at +0x870 ===== *)

Local Abbreviation g57_blk := (Defl6w_4.g57_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_crc0 := (Defl6w_4.call_crc0 ROM mem S p zp ds flush ra sp HF Crc6u.crc32_null_run6u_ok).

Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

Lemma gzx_hdr_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm ->
  ds_gzhead X = G -> gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> ds_pending X = 0 -> 12 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x260)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrU.f_deflate + 0x864)) : word) M s6u_rom)
    /\ DI m1 M (gzx_st h X) /\ HREGS R
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).
Proof using HL HP HRL HWF.
  intros regs m1 m X G E N C h HDI HRG P13 P10 EG GC GA Hlv Hsg Hp0 Hpl.
  pose proof HDI as (HB0 & _). pose proof HB0 as (_ & _ & _ & _ & Epbl & _).
  destruct (g57_blk regs m HRG P13 P10) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & A19 & A1 & Hfr1).
  destruct (call_crc0 R1 m1 m X _ HDI HRG1 A11 A1 ltac:(apply ret_ok_even; reflexivity))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2).
  assert (B19 : getr R2 19 = zw strm) by (rewrite (Hfr2 19%bv eq_refl); exact A19).
  destruct (gzx1_blk R2 m1 M2 X G E N C h HDI2 HRG2 B10 B19 EG GC GA Hlv Hsg ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & C19 & Hfr3).
  assert (EG1 : ds_gzhead (gzx1_st h X) = G)
    by (unfold gzx1_st; rewrite !DeflateSetters.gzhead_put_byte, DeflateSetters.gzhead_set_strm; exact EG).
  assert (Ex1 : Defl6w_4.gz_xfl (gzx1_st h X) = Defl6w_4.gz_xfl X)
    by (unfold Defl6w_4.gz_xfl, gzx1_st; rewrite !DeflateSetters.level_put_byte, !DeflateSetters.strategy_put_byte,
          DeflateSetters.level_set_strm, DeflateSetters.strategy_set_strm; reflexivity).
  assert (Hp1 : ds_pending (gzx1_st h X) = ds_pending X + 8)
    by (unfold gzx1_st; rewrite !DeflateSetters.pending_put_byte, DeflateSetters.pending_set_strm; lia).
  rewrite <- Ex1 in C10.
  destruct (gzx2_blk R3 m1 M3 (gzx1_st h X) G E N C h HDI3 HRG3 C10 EG1 GC GA ltac:(lia) ltac:(lia) ltac:(lia))
    as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
  assert (EG2 : ds_gzhead (gzx2_st h (gzx1_st h X)) = G)
    by (unfold gzx2_st; destruct (gzh_extra h); rewrite !DeflateSetters.gzhead_put_byte; exact EG1).
  assert (Hp2 : ds_pending (gzx2_st h (gzx1_st h X)) = ds_pending (gzx1_st h X) + match gzh_extra h with Some _ => 4 | None => 2 end)
    by (unfold gzx2_st; destruct (gzh_extra h); rewrite !DeflateSetters.pending_put_byte; lia).
  assert (Hpx : 10 <= ds_pending (gzx2_st h (gzx1_st h X)) <= 12) by (rewrite Hp2, Hp1; destruct (gzh_extra h); lia).
  assert (Had2 : cs_adler (ds_strm (gzx2_st h (gzx1_st h X))) = 0)
    by (unfold gzx2_st, gzx1_st; destruct (gzh_extra h); rewrite !DeflateSetters.strm_put_byte, DeflateSetters.strm_set_strm;
        reflexivity).
  destruct (gzx3_blk R4 m1 M4 (gzx2_st h (gzx1_st h X)) G E N C h HDI4 HRG4 D10 EG2 GC GA ltac:(lia)
              ltac:(rewrite Had2; lia))
    as (R5 & M5 & Hms5 & HRG5 & H5a & H5b & Hfr5).
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0].
  - replace (gzx3_pc h) with ((waddr! (AddrU.f_deflate + 0x864)) : word) in Hms5
      by (unfold gzx3_pc; rewrite (proj2 (Z.eqb_eq _ _) H0); reflexivity).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact (H5a H0)|]. split; [exact HRG5|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - replace (gzx3_pc h) with ((waddr! AddrU.f_crc32_z) : word) in Hms5
      by (unfold gzx3_pc; rewrite (proj2 (Z.eqb_neq _ _) H0); reflexivity).
    destruct (H5b H0) as (EM5 & E1 & E10 & E11 & E12). subst M5.
    destruct (call_crc_pb R5 m1 M4 (gzx2_st h (gzx1_st h X)) _ HDI4 HRG5 E1 ltac:(apply ret_ok_even; reflexivity)
                E10 E11 E12 ltac:(lia) ltac:(rewrite Had2; lia)
                (gzx_pb_bytes h X Hp0 ltac:(lia)))
      as (R6 & M6 & Hms6 & HDI6 & HRG6 & F10 & Hfr6 & Hcr).
    destruct (gzx4_blk R6 m1 M6 (gzx2_st h (gzx1_st h X)) _ HDI6 HRG6 F10 ltac:(lia))
      as (R7 & M7 & Hms7 & HDI7 & HRG7 & Hfr7).
    exists R7, M7.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|];
            eapply msteps_trans; [exact Hms6 | exact Hms7]|].
    split.
    { eapply DI_eqst; [exact HDI7|]. unfold gzx_st, gzx3_st. rewrite (proj2 (Z.eqb_neq _ _) H0). cbv [negb].
      unfold crc_pending. rewrite Z.sub_0_r. reflexivity. }
    split; [exact HRG7|].
    intros r Hr. frx Hfr7. frx Hfr6. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
