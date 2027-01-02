(*         (Part D, unit E, E8a / E8b,           ): deflate() for every flush 0..5 (D6U),          's Defl6u_5
   composition (laid e9f821f5) over        's Defl6h_M: the block_done branch by flush (PARTIAL _tr_align, SYNC the
   stored marker without CLEAR_HASH, BLOCK nothing, FULL as before), calls without input, and the RANK test when it
   lets the call go on. Proves deflate_run6u_okh. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflateHdr3
  RefDeflateHdr4 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import CalleeKits6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import TreesRod6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import TreesApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import TrApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import DeflBlkApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import DeflKit6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import FlushPend6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import DeflSlow6u_8. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import DeflSlow6u_9. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6uApi. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6u_2. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6u_4. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6u_4b. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6u_calls. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import TrAlign6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6w_1. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6w_2. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6w_3.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Defl6w_4 Defl6w_5 Crc6u.
(*         (E14 gzip wrapper,           ): wrap 2 (gzhead == NULL), over Defl6h_M's dliveh / dsafe6h. deflate()'s entry
   at status 57 is Defl6u_1.pro_a57; reach_dispatch's status-57 case is Defl6w_4's gzip header (crc32(0, NULL, 0) by
   Crc6u.crc32_null_run6u_ok, ten put_byte, flush_pending, then the early return or the block test); reach_trailer's
   wrap-2 trailer is Defl6w_5.t30_blk2 / t38_blk2 around flush_pending, and wrap 2 / -2 without a trailer is
   Defl6w_5.t30_blkn. *)
(*         (E9d,           ): every window size and memLevel, and the preset-dictionary header, as in Defl6u_5:
   reach_dispatch's zlib header is Defl6w_2.hdr_blk_w, FULL_FLUSH's CLEAR_HASH is Defl6w_3.bd_bg / call_msg. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Defl6u_E8.
(*         (E16 raw deflate,           ): wrap 0 too, as in Defl6u_5: reach_dispatch's status-42 case splits on wrap
   (Defl6w_1.w0_blk for a raw stream), reach_trailer's FINISH test is Defl6w_1.t30_blkw. *)
(*           (E3 dispatch,             's               10-27, option (b)): deflate() for every level 0..9 and
   strategy 0..4. The model side is Defl6g_M (D6S's stages over run_compress_func); the block-function call is
   Defl6u_calls.call_strat (one lz contract per block function, lz_arm6u); the status-42 header is
   Defl6u_calls.init_blk_g / hdr_stg_equ. The rest of the walk is the level 6 / strategy 0 one unchanged. *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6u_E8M () := KReplay.lz_vm "#$m~C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes4list00C<9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3D6U:Defl6u_E8M3FXG4Walk4KEEP!tD25Logic3and!t_4!sA%2eq00C8!tYU8PropExec4getrK!v-D!wC>1Z!w</!tk-4True01!vh=bool00C9!u5U2E19SymEx2Tac6reg_inK!t6A2C46Stdlib5Lists4List7forallbC!sb<negbK!xzA2!sFB1!thB1C!xd8iff!te=and!u'-7Classes9MorphismsDiff_impl_subrelation!ux+4Bool!s'$=andb_true_!t>0!sx5NReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4impl!sk?B!u?-_proper!sU5>!sU+_Prop@and_iff!tt+!wP=unit!wP/!tO5F!tO/!uH8!sY4@!sY1f!sS@Fr!w#,!uU$_proxy!sY?I!sY,!sc0!s\7?R!xt'!s6%=iff_!xB+!y17neg!y17!zb-8eq_ind_r!~^83and!~]>6option00I:!#4nUZlibSpec6zmodel<DeflateState=d!s3%_state!#3hX3D6U8Defl6h_M7dsafe6h!soag_M:strat_safe!tcd3G4hC:!#9|]9DeflKit6u2DI!spe6uApi8DEFL_K6u!svj9!sv$FR6u!wBd3X4gC!z%f>Ref!z+&Hdr5;blocks_cond!uk`!tw%u_15HREGSC!#=&?4BvWf!#<$Y:!#<$$Expr2zw!skZ7RomRead9rom_clear!#AHs5REACH!s}t3BLK!}3d6dliveh!#=P8not!#5L+!#Ae50C!#5Hr:ds_pending!#C/?1!uoZS!t<$6_M_free7fp_pre6C5!#9'%6ZArith6BinInt1Z3mul!uZt>ds_lit_bufsize!u@h2X1!u;<2le!u:t<cs_avail_out!t+t7ds_strm!v9j2!v9>t!xj=pow!uPt9!uP$atus!t%t;!wY+in!vWiG3!xHxwrap!#;Kc7hdr_stg!y9j3!t_d4X4h!#=,u4<gzip_s3_spec!ttgzg!~luds_lookahead!t+t8ds_leve!#70t;!#3n$ategy!~f=op!zme3X5g!#J=f9!u5&Lz!#C5$!#J8hg_M3BSgK!to}2!x&g9SendModel4BINV!syg5T!s<$tr_align!sym?tr_stored_!u~$K!#PLB2!#CQc4X6dh!slgf!sle3G7h!#CG?!#6od3X7g!}k=ad!#47ucs_adler!v=d7trl!#:\]!w--X8h!#?0wtotal_i!{xh6ZIface7arr_len!w^xinp!#E_X!#My'!#>P$u_calls:call!#8j$!#M175proj1!{&eG4g!#j-9x00I!#j-U6CatSim6msteps!#N`X!v1+6Segs6u8s6u_segs!#kg`mkst!t]g7s6u_rom!#g{;3fs!#KZg7!y{&Arun_compress_fun!#BfZS@DeflBlkApi6!#Q8$bs_code!uB=snd!t<mLZ_CLOB!#W1s8KEEP_via!#dn72eq01!tBt=!#Q6'_bst!#I~a5!v>$6bst_st!#rG<prod00K!sFA!#T8<3eqb!#;>e6!#I8t>set_last_flush!#8Dm4Z_O!#]=d:live_tail!#E|~1!#4M_!#c~&47bst_blk!#9076!#n%$!#8D7!#y_$!#{h85False00!s{89!sC$_i!#f8i4!{o$pc!w1~4!y%W2E18DSLayout6p!#[i$!w&;sym!}><8eqb_spec!~H<7reflect00!sk<6eqb_eq!#5-s9reach_x64C!#>>\<!#>>$_trans!#4><sub!#7X9x!#4u=7eqb_n!uq~38!#BS<!#M>d;dstat_liveh!#B[8or!#iQu!#Vk%star!#d`t9ds_gz!#Yuw9ds_w_bit!#c9t:cs_next_in!|u?_d!}`46Specif7sum!$0K%!#5N^9!zJ+7bd1_blk!sukcall_ta!~$W5Hoare;ret_ok_even!#4\;3nat!$3F[6MemRel4cell!wL=of_na!#I5`7TrApi6u9FB_CLOB!#|Jh_E88bd1b!w|$!#D3`!#g3$5bd_!#Koa;FlushPend6u!xq%fp!vy<>pow_pos_nonne!#Wy<:pow!sJ&!xw<:comparison!#:X=7!sL%eI!$/R&9micromega:ZM!s1';!s\%!ur$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#B84!$512!t\=4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!t?E3Op203!um<8B!t_&C!x>@CZ!sT$Checker_sound!sXA=!sX0C!xR<4find!u<I5!#>rs:!#}Z$_of6C!#F,o=flush!$#t&!~nl9FP!#5Tf!#Hy&19HREGS_via!#;Il5!#6KZ2E17BitsLib2BR!t_e!$7;$Fd!spkRZ!#AUxind!#~ku7ds_prev!t#x!#DZ}siz!$,Huds_hash!t+\!{Q44b4bd_!|Ei4b8!#Cq$sb!#AZhSB!#3+lw_35bd_b!#[}t8set!y`l!#m=-set!#Uwe!th[!v^5!xL%msg!u_n8arr_fill!tqaCallee6u;memset_clo!#bCZS=!uf$_5b_free>tsb0!$'_,!#f@s!t%+_sh2!~2nc!uvi8bd_reset!|Fysli!vru8bd_st_eq!xqo!#6v'!#I|?2!#I^E8!sJF7!#GZD2!#EDH1!t<F5!z6hE87bd2!#V8m8bd2b!svl4b5bd_d!#Xth4b7x68!tjs1!vWj5bd_e8!#i0}3!#5^t!#c}$traile!$\182or02".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition dsafe6uh (CSAFE : deflate_state -> Z -> Prop) (ds : deflate_state) (f : Z) : Prop :=
  dsafe6h CSAFE ds f /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 /\ rank_err ds f = false.
(* the same without the RANK test's exclusion; its Z_BUF_ERROR return then needs the message pointer (deflate_run6um) *)
Definition dsafe6uhm (CSAFE : deflate_state -> Z -> Prop) (ds : deflate_state) (f : Z) : Prop :=
  dsafe6h CSAFE ds f /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30.
End FXG.
Global Strategy expand [dsafe6uh dsafe6uhm].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Variables (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop).
Hypothesis AST : lz_arm6u ROM AddrU.f_deflate_stored deflate_stored STS.
Hypothesis AFA : lz_arm6u ROM AddrU.f_deflate_fast deflate_fast FAS.
Hypothesis ASL : lz_arm6u ROM AddrU.f_deflate_slow deflate_slow SLS.
Hypothesis AHU : lz_arm6u ROM AddrU.f_deflate_huff deflate_huff HUS.
Hypothesis ARL : lz_arm6u ROM AddrU.f_deflate_rle deflate_rle RLS.
Local Abbreviation SSAFE := (strat_safe STS FAS SLS HUS RLS).
(* [comment removed for export] *)
Hypothesis MEMSET : memset_run6u.
Hypothesis TSB : tr_stored_block_run6u.
Hypothesis TALIGN : tr_align_run6u.

(* [comment removed for export] *)
Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.Defl6u_1.FRM sp).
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
Local Abbreviation hdr_blk_w := (Defl6w_2.hdr_blk_w ROM mem S p zp ds flush ra sp HF ADLN).
Local Abbreviation fpret2_blk := (Defl6u_3.fpret2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation g_blk := (Defl6u_3.g_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Abbreviation bc74_blk := (Defl6u_4.bc74_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation b84_pc := (Defl6u_4.b84_pc flush).
Local Abbreviation b84_blk := (Defl6u_4.b84_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_strat := (Defl6u_calls.call_strat ROM mem S p zp ds flush ra sp HF STS FAS SLS HUS RLS).
Local Abbreviation bst_pc := Defl6u_4.bst_pc.
Local Abbreviation bst_blk := (Defl6u_4.bst_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_pc := (Defl6u_4.t30_pc flush).
Local Abbreviation t30_blk := (Defl6u_4.t30_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_blkw := (Defl6w_1.t30_blkw ROM mem S p zp ds flush ra sp HF).
Local Abbreviation w0_blk := (Defl6w_1.w0_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t24_blk := (Defl6u_4.t24_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30b_blk := (Defl6u_4.t30b_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t38_blk := (Defl6u_4.t38_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation trl_st_equ := Defl6u_4.trl_st_equ.
(* [comment removed for export] *)
Local Abbreviation bd_a := (Defl6u_4b.bd_a ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_tsb := (Defl6u_4b.call_tsb ROM mem S p zp ds flush ra sp HF MEMCPY TSB).
Local Abbreviation bd_bg := (Defl6w_3.bd_bg ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_msg := (Defl6w_3.call_msg ROM mem S p zp ds flush ra sp HF MEMSET).
Local Abbreviation bd_c := (Defl6u_4b.bd_c ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd_d0 := (Defl6u_4b.bd_d0 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd_d1 := (Defl6u_4b.bd_d1 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd_e := (Defl6u_4b.bd_e ROM mem S p zp ds flush ra sp HF).
Local Abbreviation x68_blk := (Defl6u_4b.x68_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd5_blk := (Defl6u_E8.bd5_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd1_blk := (Defl6u_E8.bd1_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd1b_blk := (Defl6u_E8.bd1b_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd2_blk := (Defl6u_E8.bd2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd2b_blk := (Defl6u_E8.bd2b_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd_e8 := (Defl6u_E8.bd_e8 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_ta := (Defl6u_E8.call_ta ROM mem S p zp ds flush ra sp HF TALIGN).
Local Abbreviation prob_blkh := (Defl6u_E8.prob_blkh ROM mem S p zp ds flush ra sp HF).
Local Abbreviation pend0h_blk := (Defl6u_E8.pend0h_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation rerr_blk := (Defl6u_E8.rerr_blk ROM mem S p zp ds flush ra sp HF).
(* E14 *)
Local Abbreviation pro_a57 := (Defl6u_1.pro_a57 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d57_blk := (Defl6w_4.d57_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation gz_blk_w := (Defl6w_4.gz_blk_w ROM mem S p zp ds flush ra sp HF Crc6u.crc32_null_run6u_ok).
Local Abbreviation fpret3_blk := (Defl6w_4.fpret3_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_blk2 := (Defl6w_5.t30_blk2 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t38_blk2 := (Defl6w_5.t38_blk2 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_blkn := (Defl6w_5.t30_blkn ROM mem S p zp ds flush ra sp HF).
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


Local Abbreviation bc64_cond := (Defl6_5_free.bc64_cond flush).
Local Abbreviation bst_st := Defl6_5_free.bst_st.
Local Abbreviation trl_st := Defl6_6_free.trl_st.
Local Abbreviation t2_st := Defl6_6_free.t2_st.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* zlib 1.4 (                 ; as D6U/Defl6u_5.KEEP,       's 1.4 text): deflate neither uses nor saves s6 (x22),
   so it is KEPT through the body, not restored (the 1.3.1 epilogue restored it) *)
Definition KEEP (regs0 R : bvmap 5 word) : Prop :=
  getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24
  /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27 /\ getr R 22 = getr regs0 22.

Lemma KEEP_via : forall regs0 R R' L,
  KEEP regs0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [3; 4; 23; 24; 25; 26; 27; 22]%bv = true -> KEEP regs0 R'.
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6u_E8M ()) [] "#%EIp%1p%2p%3p%4p%5p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1!s$,S18O2S19Q!s%$g003LQ16Q15O1S1:O1g003lS1;f3f2O2g005BS1<g005]S1=Q18g0067S1>f3g0079S1?Q!tW$7\S1@Q11!tE&g008:S1AO3S1BO2Q1>f4Q1BO2O3Q1<Q!sq$Q1>f3Q!sg$Q1@Q17O1Q!sX%C!sX+C!sX@1!s%$!v'$DO1!se+E!se+E!se@!vH+!u+'S1FO1S1G!sr-H!sr+H!tYC!s]/I!s]+I!tQC1Q!tD%J!se-K!se+K!tDC!s]/L!s]+L!s]%!tA:!vK/M!sZ+MO2O3O2!s$,Q1:Q1=g008VS1Ng0096S1Of0f3!y1$:>S1P!t4/5f1!ss%6f1O2O3pB1000i201rpB1120!sQ$Ng00:^S1Q!t,$:g00;:S1RQ!t$$4O2O1pB0120g00;XS1S!sM$BQ!s/&C!s/'E!s/'H!s/'I!s/'K!s/'L!s/'Mg00<8Q1:O1O3!s$1S1TO3g00<XS1UO3Q1;f7f5O2!u3%!s+%f0!u[-Q!{7'6!{776Q!z|'7!s0$S1V!sH5E!sH+EO2S1W!sH5H!sH+HO2S1X!sH5I!sH+IO2S1Y!sH5K!sH+KO2S1Z!sH5L!sH+LO2S1[!x;/6Q!y1'7!s0$S1\!y43!ss+VQ1>f8!}d5W!s>&!}=3X!s>&!|a3Y!s>&!|B3Z!s>&!{s3[!s>&!{T0\!s;&!{52!{3%Q1N!z#%7O2Q!z|19!z|':!z|/!zw/Q!zr'Q!zm'8!zm,Q1TO3Q!yY';f9!yY=9!y:+:!#586:!y7+;!y7&]!sH5H!sH+!y7$^!sH5I!sH+!y7$_!sH5K!sH+!y7$`!sH5L!sH+!y7$a!vN/:!y7+;!y7&b!w61!sq+]Q1>f<!xu5^!s>&!xu3_!s>&!xu3`!s>&!xu3a!s>&!xu0b!s;&!xu0!xs2;!xs4=!xs'>!xsM<!xs;?f=!xs==!xT+>!#:F6>!xQ+?!xQ&c!sH5I!sH+!xQ$d!sH5K!sH+!xQ$e!sH5L!sH+!xQ$f!v+/>!xQ+?!xQ&g!vj/!so+cQ1>f@!x75d!s>&!x73e!s>&!x73f!s>&!x70g!s;&!x7-!x52?!x54A!x5'B!x5M@!x5;CfA!x5=A!wn+B!#>a6B!wk+C!wk&h!sH5K!sH+!wk$i!sH5L!sH+!wk$j!ub/B!wk+C!wk&k!vF,!sm+hQ1>fD!wQ5i!s>&!wQ3j!s>&!wQ0k!s;&!wQ+!wO2C!wO4E!wO'F!wOMD!wO;GfE!wO=E!w0+F!#BS6F!w,+G!w,&l!sH5L!sH+!w,$m!u@/F!w,+G!w,&n!uz'!sk+lQ1>fH!vk5m!s>&!vk0n!s;&!vk&!vi2G!vi4I!vi'J!viMH!vi;KfI!vi=I!vJ+J!uB5!s;$!vG&K!vG&o!tv/J!vG+K!vG&p!uV%!si+oQ1>fL!v,2p!s;&!v,$!v'2K!v'4M!v''N!v'ML!v';OfM!v'=M!ud+N!u$2!s8$!ua&O!u/9N!u/4P!u/'Q!u/MO!u/7g00=8S1q!s[%g00=QS1r!sZ%Q1B!s[%S1sQ!s;,C!s;%!s8-E!s84H!s84I!s84K!s84L!s84M!s8'U!#>Q+O2O2S1tO2!w@&<!ug's!s7&!s4%t!s4$O2S1uO2g00=oS1v!sC'!uX-P!uX%w!uX0!s;&x!u[0P!u[4!s83I!s84K!s84L!s84M!s8'!u[0S1yO2S1z!u^5w!s7$S1{!s7'z!s7&|O2f0O3i215lemma!x[$1g00>`S1}!v?$t!sI$2Q1uQ1qQ1|!s}-x!v]0y!v]+~!v]$?AS20p-!s%&i221B!z,$2Q1qg00@<S21!sB%!s7&cS22O4S23Q1<g00AAS24!sf+!sa%!zt%Q!s_'!s>%000Q1qQ!st-Q1qO4S25O4S26!st%B0S27!s_2!tZ%Q23O4S28g00BbS29g00CBS2:!sP6!tv$D5!t3%O2S2;Q25Q23Q!sT'!sK%Q2;!s+$2Q1vO8O8S2<O7S2=!vH'!y_'Q!x3'3S2>g00DbS2?!v-+EU!s1+FKO3S2@Q2>O4!zO4C!sn%S2A!z:0!s;&B!z=0Q!z=4!s83K!s84L!s84M!u0,!z;,2CO2S2D!z;42A!uX&E!s7'D!s7&F!yp$;!z2%Q1}!yg$y!z,'<Q1{Q1~O!wi%F!sw-B!z5/2C!z5'2GO2Q!z0-!xO/Q1<Q!wF5R!wF-HQ!wA'Q2@Q2HO4!{O-!w/'!sW/I!wO4E!sF%S2J!w:0!s;&K!w=0R!w=4!s83L!s84M!tN,!w;+LO2S2M!w;&S2N!vX%2I!vM-J!sB&O!s7'M!s7&PO2S2Q!vS<5!sp$7Q2I!v91IO4Q2NQ2Qf0O;!x,/2BQ2C!x,,2>!s+$EQ2GO2!x5&P!tf-K!x50L!x5+R!x5SS!w\-S!tz1S!x58!sW/T!sF4E!sF0U!xU4H!sF%S2V!x@0!s;&W!xC0S!xC4!s83M!t<,!xA&XO2S2Y!xA+ZO2S2[!vq&!t|$2U!vd-V!sM&\!s7'Y!s7&]O2S2^O2S2_!xQET!vU1TO4Q2[Q2_!s^CU!s^1UO4Q2ZQ2^!y1%!y30KQ2L!y3-H!zf,2OQ2R!ut%!so$]!uU-W!y;0X!y;+`!y;ST!xB-a!u+1a!y;8!sW/b!y;6!sF/c!sF4H!sF0d!y[4I!sF%S2e!yF0!s;&f!yI0T!yI4T!yI-S2gO2S2h!yG+iO2S2jO2S2k!w2&!u5$!ts%2d!v{-e!sX&l!s7'h!s7&mO2S2nO2S2oO2S2p!yWEb!vq1bO4Q2kQ2p!s^Cc!s^1cO4Q2jQ2o!s^Cd!s^1dO4Q2iQ2n!z7'!z90WQ2X!z9-SQ!|Y22\Q2`!#6R&!sy$m!vD-f!zA0g!zA+q!zASU!y$-r!u61r!zA8!sW/s!zA6!sF/t!zA6!sF/u!sF4I!sF0!#Fg4K!sF%S2!#Fg-L!s;'!#Fg-M!sp,2S2yO2S2!#E[&S2{O2S2|O2S2}O2S2~!wK&!uF$!u+%!tj%2v!w:-!#F/%3!#Ka&2!#F/%31O2S32O2S33O2S34O2S35!z]Es!w51sO4Q2~Q35!s^Ct!s^1tO4Q2}Q34!s^Cu!s^1uO4Q2|Q33!s^Cv!s^1vO4Q2{Q32!{=,!{?0fQ2g!{?-a!s+$!~L42lQ2q!#C0+Q1qQ31!w3-!#I=/2!#I='36!{GSV!yf,37!u@037!{G8!sW/8!sF4E!sF09!sF4H!sF0:!sF4I!sF0;!sF4K!sF0<!{g4L!sF%S3=!{R0!s;&>!{U%3?!{P'3@O2S3AO2S3BO2S3CO2S3D!wa%!uT%!u:%!tx%!t^%3<!td,3=!sn&!#GO&3?!s7&FO2S3GO2S3HO2S3IO2S3JO2S3K!{`D38!wN18O4Q3DQ3K!s^C9!s^19O4Q3CQ3J!s^C:!s^1:O4Q3BQ3I!s^C;!s^1;O4Q3AQ3H!s^C<!s^1<O4Q3@Q3G!|@/!|B0xQ2!#K&,2r!s+$!#4<930Q36!|H,!|J&!#KR,!xt%!#Ra'U!ww&LO2S3M!|MSWO2S3N!zO+O!uP1O!|P8W!{$-P!sF4E!sF0Q!sF4H!sF0R!sF4I!sF0S!sF4K!sF0!#Gq4L!sF0!#Gq4M!sF%S3V!|[$!sN&!u~$XO2S3YO2S3ZO2S3[O2S3\!|[&!u_$!uE%!u'%!ti%!tO%3!#GD,!s~%3Q!wW%]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3c!z$CP!wV1PO4Q3\Q3b!s^CQ!s^1QO4Q3[Q3a!s^CR!s^1RO4Q3ZQ3`!s^C!#Lq03SO4Q3YQ3!#IBB3!#Iz03TO4Q3XQ3^!s^C!#Iz03UO4Q3WQ3]!}81!}:/!#6:%!}:'37Q!#5yC3EQ3M!}@/!}B&!#R3&3NQ1PO3S3dO2Q!#[}3i231A!s1$3Q26!u/&28Q29Q2!zq2Bf!z8$e!zt&!t,'e!t,&ff0Q!}<5!sY$g!{O+h!sI4EfX!{o+!sC4H!sC?I!sC?K!sC?L!sC?M!sC/3L!vv/S3iO2S3jQ3j!xH1jO4O=!#aX'G;S3kQ3NO1!x6+dQ3c!w^&h!vW'g!vW&l!#5dJ!wJ$YO!#i6$S3m!tR1m!#5\7YO2S3n!wF+o!wF6!sI$p!sI+q!wL6Y!wL?!sC>K!sC?L!sC?M!sC/!wL/S3rO2S3sO!#n}'NQ3n!v1&tQ!s?$27Q3oQ3tf0Q3sQ3!#Fa03sO4O6!}'+3kQ3g!wp-f!s+$lQ3i!|X+!#l?%Q3p!t5&u!wxPZ!wx+!#FB03v!wx0!wu$!sR,w!wp6ZO2S3x!wp+y!wp6!sI$z!sI+{!wv6Z!wv?!sC>L!sC?M!sC/!wv,S3|O2S3}O2S3!#LN%!uP/3x!ud%40Q!sJ$41!#C=Dw!vc1wO4Q3~Q41!sC$yQ40f0Q3}Q3}!sN1}!xd%!xf0p!xf-m!s+$t!s+$uQ3r!#6H,!#m2&3z!t|&2!xnP[!xB'43!ta043!xn5!sR,!sA2E!sA-5!xf6[O2S46!xf'47!xf6!sI$8!sI+!#JT4Kf[!xl?!sC>M!sC/!xl'S4:O2S4;O2S4<O2S4=!w1%!uQ%!u</46!uP&>Q!sU%?O2S4@!xzD44!vo14O4Q4=Q4@!s^C5!s^15O4Q4<Q4?!sC$7Q4>f0Q4;Q4!#HI04;!yZ'!y\0z!y\-!#GB$!{H$40!s+$2Q3|O!#=-,49!uk'8!uk&A!ydP\!xu+B!tk1B!yd5!sR,C!sA1E!sA-D!sA1H!sA-E!xW4If\O2S4F!y\+G!sI4K!sI%H!sI+I!sI4Lf\!yb?\!yb3S4JO2S4KO2S4LO2S4MO2S4!#l@%!uR%!u=%!u$/4F!u<&OQ!s`%PO2S4QO2S4R!ypEC!v{1CO4Q4NQ4R!s^CD!s^1DO4Q4MQ4Q!s^CE!s^1EO4Q4LQ4P!sC$GQ4Of0Q4KQ4K!sN1K!zP,!zR/48!zR,4!w%$!}'/4>!s+$AQ4:O!#Db/4!#qp&4H!vZ&S!zZP]!yP+!#GX04T!zZ5!sR,U!sA1E!sA-V!sA1H!sA-W!sA1I!sA-XQ!zR5]O2S4Y!zR+Z!sI4L!sI%[!sI+\!sI4Mf]!zX1S4!sZ$^O2S4_O2S4`O2S4aO2S4b!wC&!uS$!u>%!u%%!tl/4Y!u$&cQ!sk%dO2S4eO2S4fO2S4g!zfE!#K%04UO4Q4bQ4g!s^CV!s^1VO4Q4aQ4f!s^CW!s^1WO4Q4`Q4e!s^CX!s^1XO4Q4_Q4d!sC$ZQ4cf0Q4^Q4^!sN1^!{F/!{H0H!{H-BQ!~f84O!s+$SQ4J!{N,!{P&!#rs&4[!wI&h!{PP^!z'+i!u#1i!{P5!sR,j!sA1E!sA-k!sA1H!sA-l!sA1I!sA-m!sA1K!sA-nQ!{H5!yz$o!{H+p!sI4M!sI%q!sI+r!{N&sO2S4tO2S4uO2S4vO2S4wO2S4x!wI&!uQ$!u<%!u#%!tj%!tU/4o!ti&yQ!sv%zO2S4{O2S4|O2S4}O2S4~!{YE!#N:04jO4Q4xQ4~!s^Ck!s^1kO4Q4wQ4}!s^Cl!s^1lO4Q4vQ4|!s^C!#N^04mO4Q4uQ4{!s^Cn!s^1nO4Q4tQ4z!sC$pQ4yf0Q4sQ4!#LE04s!|91!|;0[!|;-TQ!#4F=4c!s+$hQ4]!|A/!|C&r!x8'q!x8%50!|CP_!z['51!u1051!|C5!sR,2!sA1E!sA-3!sA1H!sA-!sw2I!sA-5!sA1K!sA-6!sA1L!sA-!#Gx4Mf_O2S5!#Gx'59!|;%5:O2S5;O2S5<O2S5=O2S5>O2S5?!wI%!uI%!u4%!tw%!tb%!tM%!t8/5!#DR%5@!t%&AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5G!yqB52!w>12O4Q5?Q5F!s^C!#L#053O4Q5>Q5E!s^C!#Hn054O4Q5=Q5D!s^C!#Hn055O4Q5<Q5C!s^C6!s^16O4Q5;Q5B!s^C!#qI057O4Q5:Q5A!sC$9Q5@f0Q3LQ3L!sN03L!}%3!}'0q!}'-iQ!#5{C4y!xl$0!#\b1!}3%<Q51Q5GQ1;fcfaO2f0!|h0a!ze&Q!|T2b!s>8E!s>:H!s>:I!s>:K!s>:L!s>:M!s>,!uZ3!u/3c!u/:!s>9H!s>:I!s>:K!s>:L!s>:M!s>,!u/1Q1;fgfe!wV2Cfe!u5:f!u5:!s>9I!s>:K!s>:L!s>:M!s>,!u53!tm1g!tm:!s>9I!s>:K!s>:L!s>:M!s>,!tm/Q1;fkfi!vz2Efi!ts:j!ts:!s>9K!s>:L!s>:M!s>,!ts1!tS1k!tS:!s>9K!s>:L!s>:M!s>,!tS,Q1;fofm!vF2Hfm!tY:n!tY:!s>9L!s>:M!s>,!tY/!t91o!t9:!s>9L!s>:M!s>,!t9'Q1;fsfq!uj2Ifq!t?:r!t?:!s>9M!s>,!t?,!sw1s!sw:!s>9M!s>,!sw%Q1;fwfu!u62Kfu!s}:v!s}:v!s}3!s]1w!s]:w!s]/Q1;f{fy!tZ2Lfy!sc:z!sc1!sC1{!sC,Q1;p+01@f}!t%2Mf}!sL,g00G\S5H!$YB$p+01BQ1BO2S5I!s9$!t,%8f0!sD&D!sD&J!tg,!s_-CO2S5K!sQ,!s6$L!sQ8EO2S5M!sQ,!s6$N!sQ8HO2S5O!sQ,!s6$P!sQ8IO2S5Q!sQ,!s6$R!sQ8KO2S5S!sQ,!s6$T!sQ8LO2S5U!sQ,!s6$VO3!sN3MO2S5W!sN,!s6$XO3S5YO2S5ZO2S5[O2S5\O2S5]O2S5^O2O2i241bpB0124Q!wQ%5K!wD/!sx&C!wB&_Q5JO3S5`!we/!w,$!su%!sp1M!sp&!sU-!sv,!wg$a!sc$S5b!sv0NO3Q5!#KL%!sx1O!sx0!s]-!s~,!x<$c!sk$S5d!s~0PO3Q5\!#4a&!t$1Q!t$6!se-!t-,!xq$e!ss$S5f!t-0RO3Q5[!t-'!t03S!t0<!sm-!t6,!yV$g!s{$S5h!t60TO3Q5Z!t6,!t83U!t8B!su-!t>,!zC$i!t'$S5j!t>0VO3Q5Y!t>/!t@3W!t@H!s}-!tF,!{8$kQ!{;,f0Q5X!$ys-!t=,g00H:S5!$H%$8Q5IQ5!${P/5KQ5aO3S5m!s:-MQ5cO3S5n!s:-OQ5eO3S5o!s:-QQ5gO3S5p!s:-SQ5iO3S5q!s:-UQ5kO3S5r!s7'W!uC,MO2O3S5sO2S5tO2S5uO2S5vO2S5wO2S5xO2f{Q5lQ5mQ5xfw!s1$nQ5wfs!s1$oQ5vfo!s1$pQ5ufk!s1$qQ5tfg!s1$rQ5sfcfbO4!s$/!tO&A!tO$faQ1Mf1O2O6!s>,L!s>%Lf5!s>1K!s>%Kf9!s>1I!s>%If=!s>1H!s>%HfA!s>1E!s>%EfE!s>1C!s>%CfI!s>1B!s>%BfM!s>%;!v_$!sC$O2ei252_H!xb$5i263X2!xo%6f1f0O2n20010!s#$12!s/&i271!sX%7i283X27!s3$8!sX=!sS'93X26!s3$9!sS+1!sS;:3X25!s3$:!sSE;3X24!s3$;!sSE<3X23!s3$<!sSE=3X4g!s3$=!sSE>2X!t#%>!sR=i2?2HlpB212?!s+~B012?i2@3Hfr!s3$@i2A3A!xM&Ai2B3A!x$&B!t{'1!t{%1!uO5C3A!x$&C!sSED3A!x$&D!sSEE3A!x$&E!sSEF3A!x$&F!sSEG2A!t#%G!wS2!sR6H2A!s~%H!sREI1L!s1$Ii2J2R'!s2$Ji2K1R!s1$Ki2L5regs!sW%Lo").
Qed.

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.

(* [comment removed for export] *)
Definition REACH (regs0 R : bvmap 5 word) (pc : word) (M M0 : word -> option byte) (e : deflate_state * Z) : Prop :=
  exists R' M', msteps s6u_segs (mkst R pc M s6u_rom) (mkst R' ((waddr! (AddrU.f_deflate + 0xf28)) : word) M' s6u_rom)
    /\ DI M0 M' (fst e) /\ KEEP regs0 R' /\ getr R' 12 = zw (snd e) /\ getr R' 2 = zw SP.

Lemma reach_x64 : forall regs0 R M0 M X,
  DI M0 M X -> HREGS R -> KEEP regs0 R -> REACH regs0 R ((waddr! (AddrU.f_deflate + 0xf1c)) : word) M M0 (set_last_flush X (-1), Z_OK).
Proof.
  intros regs0 R M0 M X HDI HRG HK.
  destruct (x64_blk R M0 M X HDI HRG) as (R' & M' & Hms & HDI' & A2 & A12 & Hfr).
  exists R', M'. split; [exact Hms|]. split; [exact HDI'|]. split; [keep_via HK Hfr|]. split; [exact A12 | exact A2].
Qed.

Lemma reach_x38 : forall regs0 R M0 M X,
  DI M0 M X -> getr R 2 = zw SP -> KEEP regs0 R -> REACH regs0 R ((waddr! (AddrU.f_deflate + 0xff4)) : word) M M0 (X, Z_OK).
Proof.
  intros regs0 R M0 M X HDI P2 HK.
  destruct (x38_blk R M P2) as (R' & Hms & A2 & A12 & Hfr).
  exists R', M. split; [exact Hms|]. split; [exact HDI|]. split; [keep_via HK Hfr|]. split; [exact A12 | exact A2].
Qed.

Lemma reach_xf0c : forall regs0 R M0 M X,
  DI M0 M X -> getr R 2 = zw SP -> KEEP regs0 R -> REACH regs0 R ((waddr! (AddrU.f_deflate + 0x11c8)) : word) M M0 (X, Z_STREAM_END).
Proof.
  intros regs0 R M0 M X HDI P2 HK.
  destruct (xf0c_blk R M P2) as (R' & Hms & A2 & A12 & Hfr).
  exists R', M. split; [exact Hms|]. split; [exact HDI|]. split; [keep_via HK Hfr|]. split; [exact A12 | exact A2].
Qed.

Local Ltac reach_step Hms :=
  lazymatch goal with H : REACH _ _ _ _ _ _ |- REACH _ _ _ _ _ _ =>
    let R' := fresh "R" in let M' := fresh "M" in let Hms' := fresh "Hms" in
    destruct H as (R' & M' & Hms' & HD' & HK' & A12' & A2');
    exists R', M'; split; [eapply msteps_trans; [exact Hms | exact Hms'] | split; [exact HD' | split; [exact HK' | split; [exact A12' | exact A2']]]]
  end.

(* [comment removed for export] *)
Lemma fp_pre_of6 : forall X, fp_pre6 PBL X -> FlushPend6u.fp_pre ds X.
Proof.
  intros X (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot). unfold FlushPend6u.fp_pre. cbv zeta.
  pose proof (DeflSlow6_6_free.fp_len_eq (tr_flush_bits X) ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  repeat (split; [first [assumption | lia]|]). lia.
Qed.

(* [comment removed for export] *)
Lemma psm_st_strm : forall X c1 c2, ds_strm (psm_st X c1 c2) = ds_strm X.
Proof. intros X c1 c2. unfold psm_st. cbv zeta. dsred. reflexivity. Qed.
Lemma psm_st_pending : forall X c1 c2, ds_pending (psm_st X c1 c2) = ds_pending X + 2.
Proof. intros X c1 c2. unfold psm_st. cbv zeta. dsred. reflexivity. Qed.
Lemma psm_st_strstart : forall X c1 c2, ds_strstart (psm_st X c1 c2) = ds_strstart X.
Proof. intros X c1 c2. unfold psm_st. cbv zeta. dsred. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma b2z_ltb1' : forall q, (if q =? 0 then 1 else 0) = (if q =? 0 then Z_STREAM_END else Z_OK).
Proof. intros q. unfold Z_STREAM_END, Z_OK. destruct (Z.eqb_spec q 0); lia. Qed.

Lemma reach_trailer : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G7h ds flush ->
  DI M0 M X -> X = X7g ds flush -> HREGS R -> KEEP regs0 R -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0xfec)) : word) M M0 (live_tailg flush X).
Proof.
  intros regs0 R M0 M X HS HG7 HDI EX HRG HK P10 P11. subst X.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct (Htl HG7) as (Hw7 & Hp7 & Hp74 & Ha7 & Htr). clear Htl.
  pose proof Hlive as (Hf & _). set (X := X7g ds flush) in *.
  assert (EX8 : X8h ds flush = flush_pending (trl_stg X)) by reflexivity.
  destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2]; [destruct (Z.eq_dec flush 4) as [Ef|Ef]|].
  { (* E14: wrap 2 at FINISH: the gzip trailer (crc32, total_in), flush_pending, wrap := -2 *)
    destruct (Htr Ef ltac:(lia)) as (Hfp & Hw8 & Hp8 & Hti & H2). destruct (H2 W2) as (Hp78 & Hti64).
    assert (ET : trl_stg X = tb_post X) by (unfold trl_stg; rewrite W2; reflexivity).
    rewrite EX8, ET in Hw8, Hp8. rewrite ET in Hfp.
    destruct (t30_blk2 R M0 M X HDI HRG P10 P11 Ef W2 Ha7 ltac:(lia) Hp7 Hp78) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    destruct (t30b_blk R1 M1 HRG1) as (R5 & Hms5 & HRG5 & D10 & D1 & Hfr5).
    assert (HK5 : KEEP regs0 R5) by keep_via HK1 Hfr5.
    destruct (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R5 M0 M1 (tb_post X) ((waddr! (AddrU.f_deflate + 0x11f4)) : word) HDI1 D10 (proj1 (proj2 HRG5)) D1
                ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6 _ Hfp)) as (R6 & M6 & Hms6 & HDI6 & E2 & E1 & Hfr6).
    assert (HRG6 : HREGS R6) by hregs_via HRG5 Hfr6.
    assert (HK6 : KEEP regs0 R6) by keep_via HK5 Hfr6.
    destruct (t38_blk2 R6 M0 M6 (flush_pending (tb_post X)) HDI6 HRG6 ltac:(rewrite Hw8; exact W2) Hp8)
      as (R7 & M7 & Hms7 & HDI7 & F2 & F12 & Hfr7).
    unfold live_tailg. rewrite (proj2 (Z.eqb_eq _ _) Ef). cbn [negb].
    replace (ds_wrap X <=? 0) with false by (symmetry; apply Z.leb_gt; lia). cbv beta iota zeta. rewrite ET.
    exists R7, M7. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms5|].
      eapply msteps_trans; [exact Hms6 | exact Hms7]. }
    split; [exact HDI7|]. split; [keep_via HK6 Hfr7|]. split; [| exact F2].
    rewrite F12. cbn [snd]. rewrite b2z_ltb1'. reflexivity. }
  { (* E14: wrap 2 below FINISH: no trailer, +0x1020 *)
    destruct (t30_blkn R M0 M X HDI HRG P10 P11 (or_introl W2) ltac:(intros E; exfalso; exact (Ef E)))
      as (R1 & Hms1 & HRG1 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    unfold live_tailg. unfold t30_pc in Hms1.
    replace (flush =? 4) with false in Hms1 |- * by (symmetry; apply Z.eqb_neq; exact Ef). cbn [negb] in Hms1 |- *.
    pose proof (reach_x38 regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1. }
  destruct (Z.eq_dec (ds_wrap X) (-2)) as [Wm2|Wm2].
  { (* E14: wrap -2 (the gzip trailer written): +0x11f4 at FINISH, else +0x1020 *)
    destruct (t30_blkn R M0 M X HDI HRG P10 P11 (or_intror Wm2) ltac:(intros _; exact Wm2))
      as (R1 & Hms1 & HRG1 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    unfold live_tailg. unfold t30_pc in Hms1.
    destruct (Z.eqb_spec flush 4) as [Ef|Ef]; cbn [negb] in Hms1 |- *.
    - replace (ds_wrap X <=? 0) with true in Hms1 |- * by (symmetry; apply Z.leb_le; lia).
      pose proof (reach_xf0c regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    - pose proof (reach_x38 regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1. }
  (* wraps -1 .. 1: D6S's trailer (E16 / E9d) *)
  assert (Hw7' : -1 <= ds_wrap X <= 1) by lia.
  assert (ET : trl_stg X = trl_st X) by (unfold trl_stg; rewrite (proj2 (Z.eqb_neq _ _) W2); reflexivity).
  destruct (t30_blkw R M0 M X HDI HRG P10 P11 Hw7' Ha7) as (R1 & Hms1 & HRG1 & T1 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  unfold live_tailg. rewrite ET. unfold t30_pc in Hms1.
  destruct (Z.eqb_spec flush 4) as [Ef|Ef].
  - replace (flush =? 4) with true in Hms1 by (symmetry; apply Z.eqb_eq; exact Ef). cbn [negb] in Hms1 |- *.
    destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw].
    + replace (ds_wrap X <=? 0) with true in Hms1 by (symmetry; apply Z.leb_le; exact Hw). cbn [negb] in Hms1.
      pose proof (reach_xf0c regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    + replace (ds_wrap X <=? 0) with false in Hms1 by (symmetry; apply Z.leb_gt; exact Hw). cbn [negb] in Hms1.
      destruct (Htr Ef Hw) as (Hfp & Hw8 & Hp8 & Hti & _). rewrite EX8, ET in Hw8, Hp8. rewrite ET in Hfp.
      destruct (T1 Ef Hw) as (A10 & A11 & A1).
      set (a := cs_adler (ds_strm X)) in *.
      (* [comment removed for export] *)
      destruct (psm_blk R1 M0 M X (a / 2 ^ 16) (a / 2 ^ 24) (a / 2 ^ 16) ((waddr! (AddrU.f_deflate + 0x11e0)) : word) HDI HRG1 A10 A11 A1
                  ltac:(apply ret_ok_even; reflexivity)
                  ltac:(split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]) ltac:(lia) ltac:(lia)
                  ltac:(apply byte3_of_hi16; lia) ltac:(reflexivity)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hfr2).
      assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
      (* [comment removed for export] *)
      destruct (t24_blk R2 M0 M2 (psm_st X (a / 2 ^ 24) (a / 2 ^ 16)) HDI2 HRG2 ltac:(rewrite psm_st_strm; lia))
        as (R3 & Hms3 & HRG3 & C10 & C11 & C1 & Hfr3).
      assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
      rewrite psm_st_strm in C11. fold a in C11.
      destruct (psm_blk R3 M0 M2 (psm_st X (a / 2 ^ 24) (a / 2 ^ 16)) (a mod 2 ^ 16) (a / 2 ^ 8) a ((waddr! (AddrU.f_deflate + 0x11ec)) : word) HDI2 HRG3 C10 C11 C1
                  ltac:(apply ret_ok_even; reflexivity)
                  ltac:(pose proof (Z.mod_pos_bound a (2 ^ 16) ltac:(lia)); lia) ltac:(rewrite psm_st_pending; lia) ltac:(rewrite psm_st_pending; lia)
                  ltac:(apply byte1_of_low16; lia) ltac:(apply byte0_of_low16)) as (R4 & M4 & Hms4 & HDI4 & HRG4 & Hfr4).
      assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
      subst a. rewrite (trl_st_equ X) in HDI4.
      (* [comment removed for export] *)
      destruct (t30b_blk R4 M4 HRG4) as (R5 & Hms5 & HRG5 & D10 & D1 & Hfr5).
      assert (HK5 : KEEP regs0 R5) by keep_via HK4 Hfr5.
      destruct (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                  ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R5 M0 M4 (trl_st X) ((waddr! (AddrU.f_deflate + 0x11f4)) : word) HDI4 D10 (proj1 (proj2 HRG5)) D1
                  ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6 _ Hfp)) as (R6 & M6 & Hms6 & HDI6 & E2 & E1 & Hfr6).
      assert (HRG6 : HREGS R6) by hregs_via HRG5 Hfr6.
      assert (HK6 : KEEP regs0 R6) by keep_via HK5 Hfr6.
      destruct (t38_blk R6 M0 M6 (flush_pending (trl_st X)) HDI6 HRG6 ltac:(rewrite Hw8; lia) Hp8) as (R7 & M7 & Hms7 & HDI7 & F2 & F12 & Hfr7).
      exists R7, M7. split.
      { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
        eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|]. eapply msteps_trans; [exact Hms6 | exact Hms7]. }
      split; [exact HDI7|]. split; [keep_via HK6 Hfr7|]. split; [| exact F2].
      rewrite F12. cbn [snd]. rewrite b2z_ltb1'. reflexivity.
  - replace (flush =? 4) with false in Hms1 by (symmetry; apply Z.eqb_neq; exact Ef). cbn [negb] in Hms1 |- *.
    pose proof (reach_x38 regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition BLK : deflate_state * Z :=
  match BSg ds flush with
  | finish_done => live_tailg flush (X6g ds flush)
  | block_done => (if cs_avail_out (ds_strm (X6fh ds flush)) =? 0 then set_last_flush (X6fh ds flush) (-1) else X6fh ds flush, Z_OK)
  | _ => (if cs_avail_out (ds_strm (X6g ds flush)) =? 0 then set_last_flush (X6g ds flush) (-1) else X6g ds flush, Z_OK)
  end.

Lemma avail_out_bst : forall X bs, cs_avail_out (ds_strm (bst_st X bs)) = cs_avail_out (ds_strm X).
Proof. intros X bs. unfold Defl6_5_free.bst_st. destruct bs; try reflexivity; destruct X; reflexivity. Qed.

(* [comment removed for export] *)
Lemma clear_hash_eq : forall X hs0, ds_hash_size X = hs0 ->
  clear_hash X = set_slid (set_head (set_head X (arr_set (ds_head X) (hs0 - 1) 0)) (arr_fill (ds_head (set_head X (arr_set (ds_head X) (hs0 - 1) 0))) 0 (hs0 - 1) 0)) 0.
Proof. intros X hs0 <-. unfold clear_hash, NIL. destruct X; reflexivity. Qed.

Lemma bd_st_eq : forall X hs0, ds_hash_size (tr_stored_block X None 0 0) = hs0 ->
  bd_st X = Defl6_5b_free.bd_reset (set_slid (set_head (set_head (tr_stored_block X None 0 0) (arr_set (ds_head (tr_stored_block X None 0 0)) (hs0 - 1) 0))
                                (arr_fill (ds_head (set_head (tr_stored_block X None 0 0) (arr_set (ds_head (tr_stored_block X None 0 0)) (hs0 - 1) 0))) 0 (hs0 - 1) 0)) 0).
Proof. intros X hs0 E. unfold bd_st, Defl6_5b_free.bd_reset. rewrite <- (clear_hash_eq _ _ E). reflexivity. Qed.

Lemma lookahead_sh2 : forall X a b, ds_lookahead (set_head (set_head X a) b) = ds_lookahead X.
Proof. intros X a b. destruct X; reflexivity. Qed.

Lemma reach_call : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G4h ds flush ->
  DI M0 M X -> X = X4g ds flush -> RefDeflateHdr5.blocks_cond (X4g ds flush) flush = true ->
  HREGS R -> KEEP regs0 R -> getr R 11 = zw flush -> rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0xe44)) : word) M M0 BLK.
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6u_E8M ()) [] "#4N&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g00HUQ!sv&8O1O1O1pB1000S1?Q1?g00I7S1@g00JXg00KaS1Ap,3STSp,3FASp,3SLSp,3HUSp,3RLSO5p,2dsp,5flushO3S1Bg00Lm!s=12S1Cg00N2S1Dp,3ROMp,3memp,1Sp,1pp,2zp!sY&2spg00O<S1Eg00PLS1Ff4f3f2O<g005]S1GQ1@f3g00Q]!t54HO3Q1Gg008VS1Ig00RbQ1H!sH/Jg00<XS1KO3S1Lg00TAS1M!tX,!sP%!tV$f8O5S1Ng003lS1Of:f9O2Q1G!vj%67S1Pf:g0079S1QQ!ww$7\S1RQ11Q!x2%SO1S1Tg008:S1Ug00UMS1VQ15Q1TO2dO3S1WO2g00V0S1X!tu+1O3g00W5f:Q1R!xj7!s%/;!x8%!s$3!s`41!s+4!s/51!ym+YO1S1Z!su,S1[!t683g00G\S1\Q1@Q1H!s+$!xRGQ1EQ1Ff<f;f0!xH$X>S1]f?f>Q1QQ1<!u511!s%'!t{21!sD1!u2&^O1S1_!u-'`!s,%a!u35S1bQ1UO3S1cf<f=g00YUS1dO6i203HDIpB1120i211XpB0121!uQP;f:Q1HO<f9Q!{{$5BS1eg00Zj!zt4fQ!s@$\2S1g!z}%\KS1hg00\iS1i!sV$O1g00^ES1jO3O1!sW%^cS1kg00`0S1lg00`MS1!}1%!xn&!~{$nO2S1og00a!}M3O2Q1e!sq%c5S1pQ1jg00cQS1qg00doS1rg00fH!u#4sO1S1tO1S1u!z}$gPS1vQ1ug00glS1w!x+'!wW&xQ!{{&_O1S1yO1S1zO2S1{!tQ,Q!tL'hIS1|Q!t0%}O2Q1vQ1}Q!sQ-GQ1h!s9$|!u`&!~Q$Q!vM$idS1~Q1tO1Q1~Q1r!sH'1S20O3O2!s$%!#5K%21!ut+kA!uY322!t8'|!vo/!z;+4O1S23!{k'S24Q!x%$!tU%lIS25!s]+jO3S26O1S27!u_'xQ1o!uE&kQ!wb$mbg00nk!tU48O1!vA1Q1ig0103!sP49O1S2:!vP%2:Q1wQ!w>,y!uz%;O2S2<!vh%!uS&Q29!uQ&1!|~-^O1S2=O1S2>!|9&2?!v^'!v\%!s+/Q!vK:1Q!se&3S2@!u7'RQ23O1S2A!uy3119Q!ue;2Y!ue4BO1S2C!ue&CQ!uM4BO1Q!u'9O2S2DQ1e!u,$!t5+~Q1rQ1H!uc%E!s~&E!z7&!yH'F!s]2g013_S2G!s_$S2H!s]&H!s]2I!t<4|!sX&J!sX&J!sX2K!t755=S2L!s]&MO2Q1pQ2M!x$'7O1S2NO1S2O!sm/P!sm56WS2Q!sm&R!sm&RQ1n!s]/SQ!|w,!{e9!#6z&!x:%T!#6V/3S2U!sd'!vt$!xD$!{o%!t0'V!xR+g0184Q1{O1Q25!sQ$S2W!v4&W!v4&S2X!t`,2WQ!|k+O3S2Y!sA$CQ1L!s/$!#@@A!#>L-7S2ZQ!z&0qQ1rg018QS2[!z04\O1S2]O1S2^!tn&^!tn+_Q1Gg019VS2`g01;2!sd4ag01<7S2bO3S2c!tE'!#3:%!sO'!vB$O1S2d!sA6nO3S2eO1S2fO2S2g!v1+!sI,R!#6q$3S2hQ1eg01=SQ1oQ2\O2S2i!u\$ig01>fS2jQ!uG%kO1!}@$S2lO2S2m!wh'n!tn&2hO1S2o!t^6R!#5\%pO3S2qO1S2r!z,$!t6,@9S2sQ2\g01ASS2tQ1h!xv$Q1jO4S2u!tI+vO2S2w!}[/S2x!tO$!~z&B5!vo4yO2S2z!x-8C;!sT4{!~7%|!x$&|!x$+}!uM6!#?1'2~O3S30!t0,2G!vU%31!so%31!so'3!|L'33O2S34O2S35O2S36O2S37O2S38!sH'9O2S3:O2S3;!uj03<!w|%D!#:,2!|</EFS3=!#<L,3>Q25g01Ed!uk33?O1S3@!~C%3@Q1xO!#<3&!#6Y%Q!sI%A!s<'g01FiS3BQ3A!~q$!#7J+!#3G+GFS3CQ1r!sb&DO1S3!#6-%3E!#9m,:O1S3FO2S3G!tE$2eQ1vQ1jQ!t`%!xJ,H`!sq$O!#=u,!uG$Ii!uG4HO1Q3@O3!xd1iQ3HO1S3I!tT&I!#8\'!u+,JnQ!ty%JO!#8t&!v0%!sr%pQ!uk&RQ18O1S3K!us+vQ3J!uM-;O1S3LO2S3M!#61+O2!#9]6!s:/S3N!tZ+LKQ1hg01M^!#@1-!y\%OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[Q1]f@f?Q1cf=f>Q1dO6f:Q1fQ3[Q1eQ21Q3ZQ1]fDfCQ1cfAfB!sJ%0!sA'eQ2DQ3YQ1]fHfGQ1cfEfF!sJ+!sA%eQ2FQ3XQ1]fLfKQ1cfIfJ!sJ+!sA%eQ2IQ3WQ1]fPfOQ1cfMfN!sJ+!sA%eQ2KQ3VQ1]fTfSQ1cfQfR!sJ+!sA%eQ2PQ3UQ1]fXfWQ1cfUfV!sJ+!sA%eQ2SQ3TQ1]f\f[Q1cfYfZ!sJ+!sA%eQ2VQ3SQ1]f`f_Q1cf]f^!sJ+!sA%eQ2XQ3RQ1]fdfcQ1cfafb!sJ+!sA%eQ2YQ3QQ1]fhfgQ1cfeff!sJ+!sA%eQ3<Q3PQ1]flfkQ1cfifj!sJ'!sA&eQ3NQ3OQ1]fpfoQ1cfmfn!sJ+NQ3Of5fmfjO2Q3;!tE$ZQ3:Q1]fuftQ1cfrfs!tE+!sA%eQ2_Q39Q1]fyfxQ1cfvfw!sJ+_Q39g01O8p,2fx!#L3B!}#%p,2rap,2spp,2HF!#<F@f{fzfyQ1Hp,3ASTp,3AFA!s2$Lp,3AHUp,3ARLfnfrfpfRg01PMS3\Q22Q24Q27!~W':!#>e,!s+%Q3\g01Ph!#5i22@!sZ'C!sZ-fvO3O3S3]O1fNQ!s,$5foOPg01QmS3^Q!#X\$3^Q1?!s%$eg01RGS3_g01SKS3`g01TXS3a!vH$f}!#QE&bQ1UQ1V!s2%O2dO3Q1=eS3bf{g01UZS3cO5Q!s]'1!#Q|31!s%-!s5%!#QH63d!t5,3d!t5-ef0Q3cO5!#4^%!#Q>M|f0g01VfS3fQ1@Q2`g01WC!#Xd03gO3S3hO<Q!#7%%=Q1P!u;&5Q2A!tc'5Q2A!#W^$3iO2S3jQ1Xg01XaS3kg01Z2S3l!t3%Q3gO!#:>%m!u&&!#Y[91O5S3nQ16Q15O1S3o!tO$Ig0096S3p!u4$ZOS3qO2g00:>S3rO3S3s!tv,3f1O2S3tQ1Pp+01@!s5%u!y%'i221rpB112!#78%O2i232m'pB0123O2i241R!s3$4O2Q!y:7Q3_Q3`!xL+~Q1cf|Q!x`8!x0$O3S3v!wx&S3w!w{U}f0Q!wVAO3S3xO2S3yQ3mO3S3z!tv$nQ3oQ!v;+!v2+A!v2%{!|i-!v,-!v#'!uz%Q1]f~f}Q1cf{f|!#3I&!v/?!t0$Q1cf~!v2&!uhU!x#%!uk,!uEAC!uE%|!uEA!u#ABQ1c!tD$!x612Q!x$+!u;XA!x$72Q!wr%}Q!{tC2O5S3~!ul01Pf4!uf$40!uu&D!s5%1!uu?Q1]!vH$!ua0!wo&!x@&!v69D!sS&B!v614!v6bC!v674!v6%42!v6D4O5S43!v636!v#%4!v6&F!s5%5!v69!ud8E!ud&C!ud15Q3vf1!ud]Df1!ud55!ud&6!udD5O5S47!ud37!uU%8!ud&G!s5%9!ud7!xl&G!v4$!uY&D!uf&!#?L%!v$3G!sM&E!v$17Q3vf3!v$]Gf4!v$58!v$&:!v$,N!ud3:!uU%;!ud&J!s5%<!ud9!teTHf5!te59!te&=!wgD9O5S4>!u%3;!tr%?!u%&Kf1O2!t~5!wb&K!uL$!w;&Hp+01I!}P+!uBQJf7!uB5<!uB&@!uBD<O5S4A!uB3>!uB%B!uB&N!s5%C!uE7!tD-=!tD&D!tDD=O5S4E!tD3?!t5%F!tD&O!s5%G!tD3!va&O!th$!va&Lp+01M!va+!sx+!t`$!t]D@O5!tZ3B!tK%H!tZ&R!s5%I!tZ5!s|=A!s|5!#:Y$4J!s|&S!s5%K!s|1!uV&S!tF$!uV&!sU$Q!uV+!t@:CO5S4L!tC3!#5o%M!tC&V!s5%N!tC1g01[`S4!vs$Vp+01UfEQ3qp!{0$0g01]:S4PQ1IQ1KO2S4QO7Q!wI%VfEO2!#E0$]TQ2\f0O2i252bspB0125Q2`!tZ$h!#Z@'_3S4R!sP&S4SO1O1S4TQ2^!ta$!sY$aQ2`Q4PQ2`f0!#Tb$2`Q2af0O3S4U!sC$U!#a-+!#`X$2_!sN%f3Q2bO3Q!#Yi&O!#TJ1!sL&2!sL1!vN,M!yK%1XQ3kf!#lT$!#<?&_p+01^!wZ&\p+01]!up%`?Q1@Q1hO2f4g01`_S4V!s8%!vQ$@g01a?S4W!uz+a\!#X-24X!v#%YQ1jO2g01baS4ZQ4XQ3=!#[5$2S4[Q4Xn010!s#$2!$#;$1dAS4\O4S4]Q!tD1Q4WQ2|!sv$S4^Q4ZQ2{!st/_Q2{!st1Q!so%`Q4]g01eQ!tn'Q4XO2S4ai261xn011260004!s`%00O6i273B1!yc%7i283Hbd!s3$8i294Hblk!s4$9i2:3EBS!s3$:f1!xH+g01f]S4bO3!xE;Q4b!wx$S4c!w{+S4d!xL44d!x9,L!#4@%e!x<%Q4b!x=%g01h9S4f!#Ro\fM!xq$fIQ2\Q4bfAf9f0Q4cg01iGS4g!u#'`Q2`p-0!|Q$icS4hg01j?S4iQ!s%$i2;1b!vn$;!vn/i2<1e!|M$<Q1UQ2bf0O6Q4ig01j\Q4i!|H%ji2=2H0pB212=i2>1H!sY$>Q1gQ4cO1efROE!#LAFOQ3efK!#Kw$4k!#LD+g01k;S4l!uZ%O2S4m!#LF&4n!#>OW^f0Q!~Z$!sv&o!#Ig%!#h?$!xU&g01lHS4pO3S4q!#9X/2Q1W!}Q$!|F+!#xO&!sE&3i!sE$g01mdp,1p!|a%rO3O2S4s!y8&!#Pt&Q!#Po$0;XS4tQ3oQ3iQ!s/%1W!s/'QQ15!#Tw&YO1S4uO1S4v!#Rr+4v!#Rr$4w!sY4ZO1S4x!sQ-x!sQ&yg00<8S4zQ3oO1S4{O3!s$%S4|O2Q3r!uK+3tQ1PfQ!#7Y$}O3S4~!#7\-S5!#bH'i2?1M!xn$?!#O2&!#R-HPQ3vfL!xD%51Q!xGZ_f0Q!x<1!x%5!v7%T!#Qv$52O2S53!x:93}Q4rO3S54O2S55!~K&56!x%1!w7&3x!s/&52!wI0!wl$O3S57!s=1x!s=&8Q!w?-59!w?&S5:!wB0!#>8$5;!#;u0S5<O!#N0-?!#SF,p+01`!v2$!#8w%!s8$^Q4]O6S5=!#SUAfRQ3vfN!wV&>!wV[a!wV4!v\%!uT2T!uT%?!uT3@!uT3!u#>SQ3vfO!u#&A!#SR,!#34'!u8Xb!u8/~!yh63Q52!~k>3!#=]$!~[&5B!~[,!uz+40Q1PfU!uz%!#F\1S5D!uz1!xH&dp+01c!xH&a!tw$!xH&E!#S]8fUQ3vfQ!v>&F!#SZ,!v>ad!v>-43!v>65!v>$S5G!vA2S5H!uv'6!|u&IO2S5J!v@74Q1PfW!v@%!#E~1S5LO!#Sd:fVQ3vfR!uk&M!#Sa,4m!#Sa^ef1!uk,7!uk66!y'A6!y'1N!ui78Q1PfX!ui%O!ui3PO!#O,-hp+01g!x{&ep+01f!x{&Q!#Sl2fXQ3vfT!v0&R!#Si,4m!#Si^hf4!v0+1N!v069!xu&S!xu4T!uh'=!xu&UO2S5V!v27;Q1Pf[!v2%W!v23XO!#T7Zif5!x=,>!u36:!x=A:!x=1Y!u17?Q1Pf\!u1%Z!u13[!x;-lp+01k!x;&ip+01j!x;&\!#TETkf7!uP,A!uP6=!w]&]!w]4^!u0'D!w]&_O2S5`!uR7BQ1Pf_!uR%a!uR3b!w['4E!tN6>!vxA>!vx1c!tL7FQ1Pf`!tL%d!tL3e!vv'20p+01o!vv&mp+01n!vv&f!#R&=?O5S5g!u/6A!vW&h!u2<A!#Il$5i!v^&jO2S5k!u87HQ1Pfc!u8%l!u83m!v\&!tM1B!vVAB!vV1n!tD7JQ1Pfd!tD%o!tD3p!vT&4p+023!vT%21p+022!vT&qf0!tc3D!v2&r!tf<D!tf1s!tf7MQ1Pfg!tf%t!tf3uQ4Op+027fffEQ59fPf0Q4QO7S5v!#U`$27fEO2S5wQ1\!#Lm+1GQ1@Q4SQ4!ua$012;Q4P!s:$oO2Q2afMO6!sL'X!sL$S5xeQ5xQ!$J6$4o!$J6Qp+028fDf0O<i2@1d!tC$@S5yf;Q4Xf0O6!stS7fCQ4XO<S5z!uR4hQ2^Q4T!uR'S5{g01nkS5|!#XA'Q4oO1O1Q2^fR!#Q9$4Q2afO!un&!sh%YO3S5}eQ5}Q4g!s;&1h!x{&<p+02;!x{&9p+02:!#UA4f0Q1jO2Q!#U{5Q4\O4O6i2A1z!tv$Ag01oG!t2$!#Vk$oiS5~!t],1jO3S60Q4W!sJ'S61O2Q61Q1IQ5~Q6!#:}2nQ3vfj!#:}$62!s=+M!tm$=!#{Z5!$PR1!s5+!$N1$63O1S64!s2%5O1S66O1S67!#{s'68!#I=$69!$OZ9!#|e,!ss%:O1S6;!sc%<O!#|e+6=!sp&>!vS1fI!#=+'!wK$@p+02?!wK&=p+02>!wK2f!wCAB4Hms!#]y$Bf1!va,!vM069!tF,5|Q1I!w:$K!t2$h!~S'IQ4Wf1f0O2S6?Q1K!~H&hf2f1O3S6@!~=&!s;%1f0O3S6A!sa,2!~C$6B!sa$!sR%S6CQ6@!sI,3f2O2S6D!sI-g020LS6E!tH%f0n20!u_'1!u`$000i2C1m!yy$Ci2D1n!s1$DS6F!u7&6C!uv$!s+%DS6Gf0!yx%f2O3S6HpB212>O4!tW&1KQ61O3g020lp+02AfO!wL$fKQ4Xf7f?f9O8!wf&AfO!xy&!y2$!$&#%68!$&#'fK!x0%!w{+4[!#^-$6IO6g022GS6J!#p#02A!x^&?!{@&K!wq+qQ3vfm!s=&L!#SU,69!#SU&6Mfif2O6!xV'KQ6MO3!#TCFSQ69!#Mj%!s:+!$,,966!{2/N!{2&O!#ZG&6P!#E,V2Cf0Q!$+b$1hQ6IO3S6Q!#E;%!wH$E!yX%R!#9}/1Q57O2S6SQ1XQ!$+;$!sd&O1S6T!#:--!$$]&1!#T<%6UO2S6VQ1Xg023OS6W!t_%3LO2S6XO1S6YO3S6ZO2S6[!#EG$i2E2M!$'O$EO2i2F2R!s4%F!y$&D!u@$!x0&Ap+02BQ6IO6f1!wDAUQ69!#Np%Q!v^ZEf0Q!vP1!#wX$6\Q!u5'!u/'!tW>VQ69!#M\%!s:+2Q!xK-]!tkXF!tk4H!~L%^!x=02!x=&_Q!x&12Q!wt%`Q!wZ%a!#S//E!wC&H!uk$!wC&E!tE$!wC%!#S+8XQ69!#M5%!s:+4!ua/b!uaXH!ua4Jf4O2S6c!ua04!ua&d!ua24!ua&e!ua&f!#RP<YQ69fU!u715Q6O!#RM%S6g!u7XIf1!u72Kf5O2S6h!u705!u7&i!u725!u7&j!u7&k!#Qv-2L!sv$!wj&I!v<$!wj'!uS1[Q69fW!uS17Q6O!#Qp%S6l!uSXLf4!uS2Nf8O2S6m!uS08!uS&n!uS28!uS&o!uS&p!#Q?Z2Mf5!tW2Of9O2S6!#SR3!tW$r!tW29!tW&s!tW&t!w&-P!st$!w&&M!uZ$!{n+!tsQOf7!ts2Rf<O2S6u!ts0<!ts&v!ts2<!ts&w!ts&!$O7+!sr$Sf=O2S6y!sr0=!sr&z!sr2=!sr&{!sr&|!ue+T!sr$!ue&Q!ts$!ue+!t6$Uf?O2S6}!t60@!t6&~!t62@!t6$!t3%70O!$#V0A!s[%71!s[2A!s[/!tf'Xp+02W!tf&Up+02V!tf+!s_'C!sw&3!sw2D!sw/4g023lS75!#=[Bp+02\!t?&Z!#9C+S76!z_V[!#4v3]f1O2S77!#9F3!#;I$fEQ75!th>[!th&Y!}w%78!~6+F!#6t,79O3S7:!u#VZ!u#4\fFO2S7;!x20F!w9&<!w92F!w9/=!#9W0fAg00H:S7>!uM5Z!uM&X!u6&?!uM+EQ6OfA!s=&@O3S7A!uMVYfA!uM$S7B!uP,[fEO2S7C!uP0E!uP&D!uP$S7E!sA/!uS-!v3$GO2S7HO2Q!#EW$!u,-iQ69fe!yU%7@fHf=O6Q7>Q7BQ7Hf9!s1$CQ7Gf5!s1$EQ7Ff1f0O4!s$,i2G3A2!#AQ$Gi2H4A1!s4&H!#IA$!#I?'1012!#IH%!sF$>i2I3HK!sS%I!sS+1!sS;J3HD!sS%J!sSEK3Hm!$+R$K!sS'1!sS<L2M1!s2$L!t#7!$#u$!sR'M2R!s2%M!sR=i2N6Hms123pB212N!#K>$!s+'012Bi2O2H!#S4$Of0O1Q1gQ60O1!#Ns7>!#Ns53r!#Ns26?!#x&%gQ6@O1S7I!#Nf&gQ6AO1!sM'B!sM$!#NV%7JQ7I!s@'D!s@-g024FS7K!#NM@P1y!u:$P!s+$6S7L!td&7JpB1!s>$1!s>$MQ!#N<33r!#N<&4gS7Np!#N?4Q3\!{=,O!#IJ-!#{:%1!#{:%7O!{W+P!|50!s['2O!$P6,O!s[&Q!#]I%!t26RQ12Q2NO1O1S7R!sb,7R!sb&S!#`43O2S7Tg026BS7U!sy53K!sl,3K!sl&V!sl&1S!#_6$eQ7PQ7TO2f?O3O3!#Q58=!#Q5,=!$T6+7W!#Q84X!#Q8$7XO6!~Z&6KQ!#P]0>!#P]&7Y!#P]27Y!#P]K>!#P]&!#Owf7XO3S7Z!#8+$!#Ok-!#Oa17XO3O1S7[O3Q6ZO2S7\!#:J6!#Nm=7X!#NmG>!#Nme!uF+\Q!tu3!#Na@>!#Na&!#NM]!tK+!#NA,6_Q!vX%!#MwL!vM$!#Mw;>!#Mw&!#Mc]!tw+!#MW,6d!tw&!#M5@>!#M5&!#Ly]!tM+!#Lm,6i!tM&!#LKD!v>&!#LK3>!#LK&!#L7]!ti+!#L',6n!ti&!#Ka`!t%+!#KU,6r!t%&!#K3B!y&'!#K3T!tE+!#K#,6v!tE&!#J]'!#JQ-6z!sD&!#J/@!ta&!#I{-6~!s`%!#I\071!s<&!#I=>!uW'!sX%3!sX&4Q!#Hq7!#HL[!v''77Q!#4t8!#H@1!#G\[!t7+!#GP,7<!uL&!#G13Q7>Q!#FH[7ZO<S7]!t<$!#F<,7D!t<$S7^Q!#Eu$_O2S7`!#Eu9>!#Eu7]Q7`!#Eu+_!#Eu%^!#Eu5!u@$G!s+$!#EfC!s+$!#E_C!s+$J!sLH!#EQC!s+$!#EKC!s+$!#EE=!#E;:!s+$Of0O1n10212;12201021112<1112DfCO1!sX$;!s+$2Q4Yf0O6S7a!sn%i2Q4HDI!#FE$Q!s:'R3HK!s9%Ri2S4Hfr!#tN$Si2T3Bf!#uj$T!#HEDU4HRG!sa%U!vnHQ!sLHB!tHEV2M!tF%V!#IgDW2R!sR%W!wHB<!sL$7!s+$8!s+$9!s+$:Q2c!$JV;2b!$OP0S7bO!$JS27b!|I&!$JI'2!$JI%f1!$Q>$Q2bO2O1Q38!t'$gQ37!#5%$!$>&8`O6f0Q!%0v$2dQ2f!sV,!$987`O6!tY%f0!sV-eQ2nQ36!s_&!$3t7!t7&!sM%eQ2xQ35!sV&!$/77!sV&!sM%eQ2zQ3!$@C%!$'o8!sV&!sM%eQ2}Q3!#vO&!$$q7!sV&}Q33!tu$Q1fQ1!%'7+!#IF'2Q1!$+`'Q2pO2O2S7cQ1eg026]!%C#,!%BG%!%+n%1q!%Bx/7dO2Q1vQ7dQ!%D?4Q20!sD%20!sD-2UQ2e!#Nv&!s5$1!#{|$0!$y@,!sm&24!t_%7jS7eQ2!#~-'!%B~+!%63&!tH&!%'k$28DS7f!tt'!to%!s5'!tX&!z>'Q!%@k%!s~3x!#MK%hg029a!s=+jO3!s`'!ub3L!t>-p!s5,Q!%=k$!sR1Q!sR1!s5'!%=`%!sR,2Og02;<S7g!sW0!s5+!uv$_!%-=$!s\,3>!%<S,!t0%!uO/!t\3!%Kj'!vH%!s5+!%I-2g02<W!xl/!v,$!sn,3C!y11h!w@&hQ!%3K$!s$;S7i!{7&9p+028!{7&6p+027!{7'7cQ7ig02>3S7!{'+!xm+2g02>SS7kQ2hQ2oO2Q!s1'!#ODEp!$#}-!#<x$!#=4&!$&T?6!%Tk1S7l!#w2$7!$TT'7!$J[W2>f0Q2{!#@T$3n!#^c%@f1!vP'i2X2M!#6~$XO2i2Y2R!s4%YO2f0Q2hfEf0O1Q2mQ1eQ2iQ2l!u~J!$t[%2!$w>%!u6ZA!u67C!u6,!u0'!u&'S7of0!tv%g02?3!t]%!t@B!$:K'!$[]/s!u<$foQ2\fgf_fVf5OC!us,!#Mm3tQ3efp!xd10!#~g8!%+n/!%Wi-2Q!%Gk$S7p!y$1!y2/q!#Wz+7q!#Wz,r!tL&!w/&!$<|90O5S7s!}A'=Q1Pf0Q3iO2S7t!#YV,S7!#o100!#[4,3O1!#\E,!|G'dO3S7vO2S7w!ul7!s/$65!uA1x!uA-x!uA-yO3!$Uw77vQ4|O3!$U7&7z!to,!$/o$7{Q1Pfvf!$qh7!yG+!$YF/!x74uQ3vfq!},&|!x:4!wF$O3S7}!sK&!#\{%!vr4xO2S7~!vr/80!vrBO3S81O2S82!t;'!$&s%83O3S84!v3881Q59O3S85!v6'86!#J]&!v,$w!v,5S87!v01!~4J!#X3'!~4`F!~47H!~4=!$Y_$!wo4wQ3vfs!}$37}!s:&!w^/!w@%!v_%!v<2y!yC=!tA5xQ3vft!y2%8!#q_+1Q7}!s=&!tD%!$d5'1=Q3y!xr09!xr01Q!x_%:Q83!{[%!tm+!$Zv$z!tm;!wxJ!#Ym'!wx`J!wx7L!wx@!vW1zQ3vfv!wr13Q7}!s:&!tc%!$XK$!ut%4!#fl-S8!#tZ04!vT&<!vT5!$X6$}!~l$8=!vW8!$Vp'!sX&6!t80>!t805!t8&?!t868Q1Pf~!t8%@!t85!wgJ!#[j'!wg`N!wg7P!|aA!#8p97O5S8A!v>-:!v>0B!v>08!v>&C!v>6!%'z&!$|p$8D!vA6!t3,=!t30E!t309!t3&F!t36?Q!%8N4!w@J!#^I'!w@`R!w@7T!w@A!uO';!#8t$8G!us0H!us0<!us&I!us6BQ!%5<4!sc0=!sc&J!sc6FQ!%3;2!vVJ!#a''!vV`V!vV7X!vVI?!uM&K!uM6HQ!%2|2!$RN%Yp+01IfAQ85fr!$RQ%!tE&YfAO2g02@B!#D_\p,6TALIGNfBp!#dM%1FQ2\Q7yf}g02AQS8LQ83Q4PQ1h!$NH$8MO2fGfFf6f2OG!wEFfDQ7rp+01H!#6I01Q7y!$hQ]2Zf0Q2k!wS%1hg02BWS8N!s1%C6S8OQ3`p+01Kf2f1f0O5Q1pQ6Xf3O2S8P!%Y/$f4g02D9S8Qf3O1O2!t1$O2S8RQ!sf$f6f5f4f3O5!wc+000S8S!s/%i2Z1v!ww$Zi2[1w!s1$[i2\1a!s1$\!#A30g02DYS8T!#A&'!#y>&3tQ4M!#8F6!y_$3!#D16!w5=EQ7}!yM$!w5383!#NX&8V!w8X[!w80Q!w3$Q!w-+L!w-+!v='!v8%!v3%!v-,!ul/1Pf!$Ep$8W!uuE!~IJ]!~I&[!~I`\!~I7^!#O+=8Xf!$vZAG!w_&!%$z$Q!wKZ]!wK@N!wKYI!wK%YO3S8Z!wN=!uS>H!uS&L!z412!z4,!udX^!ud@O!udS!$vr$!%Bo$8[!z1=!z%Ja!z%&_!z%``!z%7b!z%?\!#}<9J!wK&N!wK14!wKb`!wK@Q!wKT4Q1PfL!wK%]!#Fm:!uP1K!uP&!$W<15Q83!$wx]2af1!uP>R!uP,PQ!#8a'7!#8a8^!urI8Q1PfM!ur%_!#HO[e!z7&c!z7`d!z77f!z7?`!#M;3M!w_&Q!w_17Q83!$yO]2df4!w_>U!w_8:!w_9a!w_I;Q1PfP!w_%b!#Im9!u:Qef5!u:>V!u:8;!u:9c!u:I?Q4}!#JwYi!yh&g!yh`h!yh7j!yh?d!$,3Tgf7!vv>Y!vv8>!vv9e!vvIBQ!%3k2!y#&!tL4Z!tL8?!tL9f!tLIFQ!%2=2!xBJm!xB&k!xB`l!xB7n!xB?gf0!v96\!v98A!v99h!v9IHQ!%/K2!#MO%ofWfAQ8TfE!#ML0ofA!#P}1X!$B_-O3S8!%Bc$p!$BS,!sR-!$MQ'!sj82O!sj&j!$Di3!sI'7R!sI&kO!$DP4O2Q4LfP!s\,ZQ!t]?[!t]:[Q!tO6[Q!tA;!sa/\!sy:\!sy7\!sy9!#ZD;GO5S8l!#Rs-^!t=:_!t=7_!t=;!s_-`!s_7`!s_7!tt<KO5S8m!tt/b!s{7c!s{9\!sE&d!x$$S8n!s6$!tp&f0!x9;O!$TC,8o!sA2!tL6O!tL7S8pO2S8q!}L+;S8r!ta/6UO2S8s!ta/Q1Pfe!y|3S8t!u&/!we$8qO2S8u!t$'!u`0jO2S8v!s}&!sb-!t'%!uP-w!s}/!uH$!u%%x!u%,!t#0kO2S8y!t#0!sj-!u2&!v<1!w&&!v4/z!#4W,;Q7>!sd&8n!wT88!$dv%8{!s:-v!%1D$8|!s7'y!t44}O2S8~O2!$9n$8{Q8~!$9n$8|Q8}f1!$9n&Q1PfN!uQ%90f=Q8kQ!%]2$3rO2S91O2S92O6!sM&jO2S93f=Q8jQ!sB%4!sB'!x<$95f=Q6U!sB&6!s^+iO2S97f=Q8i!sB&8O6!{Z<NO5S99ei2]3Q1!#|<$]i2^2Q!$4P$^!$50'!$U:+1!$600_2Q!w#%_!$5\1!sR6`2Q!t2%`!sR=!ty<BO5S9:g02Eh!#;/$!#^7VfCf?f0O>!#<7+!#]L6yf!%v`10!$%H92!#{b0!s/+y!#{X:O1S9;!#y?+9;!#y?+9<!tD&S9=!zU%!#wM-7t!zG%9!#la,!#z['7l!#z:,l!sy-?O3S9@Q!#z=:!%V='{O3S9A!#zK+9B!t1'{!#]79S9C!|g&!#z?@EQ83!$d-%!vl4!v$$O3S9D!$dP&9E!up6~!up&F!}M-2Q7mO3S9GQ!#y\9!%Sk+!uR$HO3S9I!uU+J!uU,!#\o8S9K!uU'!#BRH34!#BR$32!#BR^33!#BR535!#BR:S9LO2S9M!#yj9GQ83f!%xt10Q9D!s:&S9N!w4/!v~%!vp%!v?0YO3S9O!vB7PO!#T`5HQ83fD!tD11Q9D!s:&S9Q!tD%!#ym1!xR%!$Zs,8:!xR&S!t`03tQ!#Z_8S9T!wqJ!$6&%36!wq`7!wq79!#GE=9U!#SK3JQ83fF!vJ13Q9D!s:&S9!#aa%!#yc1!vJ%W!vJ-<!vJ&X!vJ044Q!#Vj6O2S9YQ!#yP'5I!so-?!so&Z!so18Q1Pf!%vO$9!wD6S9\!wBJ<!wB&:!wB`;!wB7=!wB?]f0Q!#xw1!vd%!$^8,8C!us&_!us1;!#Sd5O2S9`!v\$U!sg-F!sg&a!sg1?Q!%_p2O2S9b!vQJ@!vQ&>!vQ`?!vQ7A!vQ?c!#G1'8G!vK&d!ub-I!ub&e!ub1B!#Qk3O2S9f!s_-J!s_&g!s_1FQ1Pf!%x5$9h!sh1S9i!vJJ!&2$%3B!vJ`C!vJ7!%92$9j!vM;k!vM,K!uX&l!uX1HQ1PfY!sm%m!uX3n!#Qw$3FfXfAQ9IfF!#Qw/3FfAO2S9oQ1\Q1!$CJ'!s1$GQ1@Q2jQ!&Z_%f0O2S9pO1S9qQ!%H5-!$:\&Q!s>12pO2Q9p!s90~O2g02G8S9rQ9pO1Q2sQ9pQ!&Wv29s!%Dc0!s4?S9tO3i2a!#Bv%B012a!%Mj%!%xE'!uL+!ty+!uM,!s;,S9uO1!s[5!u>%u!s?6~O2Q9rQ!s]$2sQ9u!u?3!u<MO2!#E0&fx!%Oh'2kQ2yO3S9veQ9vQ4g!s;&!%OhS3GfWf0O!$V/$@fNQ2y!%O`U3FfVQ2yO<g02HCS9w!#GVW!su&,2HHg02ITS9xQ1xQ1zO2S9y!$R7&xO2S9z!$M&&zO2!s?'{O!&U]&9{!s/'|!sN'!s\$}Q4hg02J<S9~!t$%f1O3pB0000i2b2Ha!u}$bS:0Q!sS$!sd'!t%+!|J$bS:1f1Q4Pg02J`g02KF!t2'O2Q9zeO1S:2Q9{Q4zg02KgS:3O1g003LS:4Q!s3%2LSS:5!y&$g02M1S:6!s3+OS:7g02N3S:8!s;'N^S:9g02O=S::Q::g02O]S:;g02P=S:<!$#t$Ph!s-%QKS:=Q1h!%DF$:>Q!s4%!#Jl'4u!#J:%:?O2O3g02QnS:@!sM3!#K%+9!#Jp/:AO2O4g00BbS:BO7g02RUQ!t{&Q:;O2S:Cg02S7f0f2Q4Q!zu$Ig02Sif0f2O2Q1KO3dg02TU!t@$jf1O3O4S:Di2c4__ffpB212ci2d8__varmap!s8$di2e5__wit!s5$!&\E'LQ:?O2Q:AO2f0i2f7__arith!sL$fS:Ei2g7__sat1!$ag$gi2h!s7&2!s7$!sQ%g!sw&1F!sw%1EO2S:FeS:GQ9yQ9|Q:0Q:1Q!xO'!x=$Q!xE&Q!x@&Q!x;&Q:7!v4,9Q!x#$Q:;Q!wu$!w3'jO2S:Hg02U4Q:>O4Q:BO7Q:CQ:D!uz%!un%!ue'!&`m$LO2f0!uR'I!u0%!u<1!{{%FO2S:JeS:Kp,6MEMCPYp,6TFBITSfD!~_&Q2yQ9?f0f8!%$v/DQ!%$\+:L!#<>+!sA%!%$B4DQ!%#s8:MQ!%#n-DQ!%#T5:LQ:MO2f<O3O3S:Nf4Q8LQ7mQ8MO2S:Og02U[S:PQ2yp+01HO2OL!#=8EfFQ9<fY!#J:3?!$,v&:QO3S:R!#=IUIf0g02W7Q2yO1S:S!#m<%!u\'1!v[$S:TQ1XQ!%Nd&1FO2O1S:UO3S:V!sV3vO2S:WQ9?O3S:XQ!$1G2XSS:Y!#P_&:Z!sa&!$&4$Hf1O2S:[O3S:\!#4Y$i2i2r'pB112iO2O2S:]!#?,'!&%1QGQ9DfZ!#@o+S:^!vOVJf0Q!vE16VQ!v%%_Q1eQ!#N5$:ZQ!$+F/!u2&`!u25!#C#IL!#C#%J!x_&a!#C&ZK!#C&6Mf!$MnA!vt=IQ9Df\!vt/b!tdVL!vt-!vf2!y7/K!y7%cO3S:d!v}5e!v}/!u&>JQ9Df]!|]12Q!$_/+:fO3S:g!u>VM!y45`!y4&!%O$02!$@+$:i!#Fq$:j!ud040Q8]O3S:k!u[5l!u[,!yRJP!yR&N!#IS_O!yO7Q!yOA!wB6LQ9Df_!wB14!wB/!v,$n!toZ!wB2e!wB&o!yh$X!w&14Q9[O3S:p!w&5qO!$/{7MQ9Df`!u215Q7!&$r&S:rO3S:s!u2VPf1!u23j!u2&t!u2$Z!u218Q1Pf!&La$:uO3S:v!u;5w!$$ZJ3T!y7&R!y7`S!y77Uf!$UVLOQ9Dfb!v}17Q7!&%g&S:xO3S:y!tiX4!v}3o!v}&z!v}$_!v}1;Q5;O3S:{!vt5|O!$-YU3Tf5!tO3s!tO&}!tO$a!tO1?Q1Pf!&OW$:~O3S;0!tX4;1!xLJX!xL&V!xL`W!xL7Y!~]A!t0QVf7!vB3w!vB%;!w9$!#Y$$!vB,BQ9hO3S;3!v954!sj-{!sj&5!sj$g!sj1FQ5KO3S;6!sj1S;7!v{J!%UI%3!#?>$S;8!v~[[!v~7!%UL$;9!w%=!#9F&?!#u4$;:!ud&!$^J0@!#9d$;!#cu%;=!u|1HQ1PfZ!t:%>O3S;?!v,3@!su0A!su&A!su&B!su1JQ5WO3S;C!sl/S;D!vqJ`!vq&^!zn`_!vn7af!$V9GC!uV$!uS&E!uS1MQ1Pf^!vJ%FO3S;G!u\1HQ!%[rG3!%+A%3a!u\`b!u\7d!u\;S;I!%[oA3b!te&!#;+1F!#=8,;J!tyXa!ty-!#zJ:FO5S;K!u=&cfF!u=1!%;E$!u%4!$J3%3!#?;$S;!%Me+EQ7m!#uy&;M!u+X`fA!u+$S;N!u/?EO5S;O!u/&bfEO2S;PO2S;Q!%<5'!tf,p+02RQ3vp+02!&I1%;RQ;Mp!%kX$!sT%R!sT-1!$H\%!sT+S!sT%1G!sT'S!uj+tQ83!$x3%S;TQ;Mfl!sK'T!sK+]Q9D!sK+UQ;MfYf=O6!s$%Q7>Q;NQ;Q!$&w$;OQ;Pg02YfS;V!ut9]fEQ:YfU!#eP$:S;W!#ek%b!sA'K!#ek%!%]=-j4Hfr!$$f$ji2k3F1!%\;$k!$$s&1!%]=;l3F!%]j%l!$%H1!sS6m4HDI!t6%m!sTEn4Hms!sT%n!tW+!%:|>X!sz7!%>l3Y!sL?212<i2o4HDI4!s4$oi2p3EX!#X|$pi2q3HK5!s3$qi2r4Hfr5!s|$ri2s2D!%^i$s!t|Ci2t3D1!s3%t!v#Eu4HRG!t5%u!sTEv4Hms!sT%v!tWEw2R!sR%w!v5Ex4HRG!v5%xi2y3HK!s3%yi2z4Hfr!%E$$zi2{4Hcl!s4%{!$0N1!x$9o!uME|4Hms!sz%|!uME}2M!sR%}!y&Ci2~2R!sR%~!uyC!s+$!',K$Si302C!x^$30!t^D313C!x^%31!uaC!s+$!%C{HB!{}H!%B{Ci326Hroom!xx$32i334HBI!s4%3!x/?212\i342F!v#%4!%3D$oQ!%6i,2p!%6T%qQ2r!s1-Q!%1r$qg02[6!#6]$!#8\A!$4}8qp+02@fmQ2\fef]fTf0!%1o?rQ3efn!#<B00Q9<!s:&!#:9$!$+~%!se$!$3D$!%-;'!%#m$tf1!%-2]sQ3vfo!tR4D!s:&!tR0!$-R,!%%A1u!tRC!#ClH2!'&+%2C!#A6^2D!#A652!&tq$;X!#Co8S;Y!$1n1!%17/9D!%1%5!v-+!%/9+!v~5vQ3vfr!v~11Q9D!s:&!sv%!$14$!$0~$!#]y$!%'R1x!v~;!vvJI!vv&G!vv`H!vv7J!#Gd<S;Z!#T}'!%-r,3Q9D!%-r/!$0_$!$0Q$!#Z-$!%&s1{!uu<!$0F1!#X`$!%&G1|!sd9!vYJM!vY&K!vY`L!vY7N!#K??!$0/$!$/y$!#W1$!%%W-!'?E+!uH-!$/h'!#V8$!%$z/!'<i3!uvJQ!uv&O!uv`P!uv7R!uv@!$/F$!#U6$!%$G/!'9m3Q!#Tr'!%$2-!%+q$!$,?$;!$5}1!urJU!ur&S!ur`T!ur7V!urAl!uD1!'+r&H!{15!$Ya%Wp+01G!%$2$p!$Yd0W!$Yd$\Q1hQ2p!$-c+9pQ9tO!%Y+$!$+k32p!$+f82pO2S;\!$+a-2p!#<H$;\!s:1!$+W%!sS$2sQ;\!$+W[1!$+W,F!$+W+\!$+W$;]eQ;]!$+W&\!$+WT!%&Q%!$+Z,|!$+ZX!wL%EQ2yO<Q!$+XdQ:GQ!#z{;!%+V'!#z~':Nf4Q:OQ:PQ2yfX!#y=Np!%+G+:Q!{KXZ!#k-&!#w1`p!%%i+!||Z[!tW+!#vV6!$~^DI!tT&!#8>`]!tT+!#t,Np!$}Q+:f!tFX^!tF+!#rp-!$zI;L!tC&!#rc%:m!tCX`!tC+!#p1=p!$y-+:r!t5Xa!#ou&:wO2Q!$u\5O!t5&!$u\%:x!t5Xd!#m,&!#lDX2e!#lD&;1Q!$pgZ!sf%4Q1eQ;5Q;7Q8gf0Q;;Q!#eJ$;BQ!#dgK1!#:b%o!{6_30!#b162!#:b?;EQ!#c~'9L!#bAB!%g&%3!#v3%;^Q!#b0Y2!tx&S;_!vI$!#ao&4!#aoI2!tW&!#c^&`Q!#a[Y1!#a['a!tW$!#a?&3!#a?$bO2S;c!#a?+!tS/1c!#a?$1!#cD&d!#`i%[!sT'd!{[+]!{[&!#|+%!#`D+Q7>Q;aQ;c!#`@+bQ!#_k'3!#_k<!v=$j!s+$!#_\C!s+$l!#UxGm!sLH!#_E~!#_E4354HDI2pB213!#_1$p!#YO-p!#YIGp!#YB~!#YB_62F!#Y0$6!#X\$r!#X\/~!#XQ$30Q1gQ30O1S;e!s9+;eQ;Yf0Q30fGf6f3O2Q2wQ!%ea%v!#GfIH!#4&%F!#<:_G!#Gf6I!#4&?!ts$fCf5O1Q32fn!tASIfvQ2\!tA$g02\ES;fQ3`!$D'6!s5/[O1O1S;gO1S;h!$h71;i!sd71Q!sO5j!t5:1Q;g!sR1O1S;kg02]G!uG=O6S;l!ul1Q1ofwQ2\O;!uU%^QS;m!v=PJfwg02_[!+#r$;ng02a6!s3&og02bOS;p!s6&qQ2]O!y5$1!%q8%chS;r!sD$Q;!%p{'3S;s!sK/eCS;t!si&uQ;t!sN-v!sK%Q1m!sk%!+>q'O3S;wO2S;xO2S;y!#RAK!'Tp%2L!ze`M!ze7O!#Xl>zf0Q!yo%;iQ;jQ;kQ!wr7y!wr'Q!wmRMfzQ;nQ;oQ!wL'!v3$!soUNf{!so4!vzJ!'V<%2P!vz`Q!vz7S!vz?{f0!u\SPf}!u\51eQ;sQ;x!ueJV!ue&T!ue`U!ue7W!ue?|f0!tv&1eQ;vQ;w!u#?7?!th[Y!th7[!th?}f0!t_%g02f!vG&!t@B!#j|7p!'_I%2Z!#Qc$2\p+01@fwfnfG!#k,>p+01MQ3ep!%ST4!$y@=!#6x012Q!%uo=;~!$x@+;~!$x@+<0!tB,!w4%!#g_$!%u84WO2S<1Q1XQ1jO1O3S<!%/w00Q4wO2S<3!sI/4!sI3!~;$!sF,5!sF2!$Qh+<6!sA,!%v35!%xg-1Q!'%x$!ug0<7!ug,<7!ug-8O3S<9!#nc2!'dn4!s$1!yC$!#ne?!#QZ%vp+01J!x29!wK$O3S<:!sK,!w;/!%uY352O2S<;!vP/<!sI37O2S<=!sI/>!sI38!w;1?!sF2!%0E+<!$5E,!%ve'!vh$O3S<AO3S<B!#pi4p+01P!#iu:!va3!#4SI!&8w%2]!#4S_^!~i7`!#Bu?!xH:P!xH&!%Vt10Q!x:%L!x::!wu%!wX%!w>%!w%%!ve5!'jS4!s$1!td8Q!td&M!td11!td&M!td-!#qv$!%v_3!yx%C!y5/D!sI,!&X6$!s?'E!sb3!yn2FQ1eQ6Z!sL,8:Q!yK%G!#s62!'l;2!ub2!y:I!$9@%2!$9@_2!$9@62d!y:@!wN4S!wN&!%V313!wN&O!wN-!#sO$!%wY3!wN%H!vm/!$|T,6d!s?/J!sb3!wN2K!wN$!$v@-<!wN&L!#tg2!'oF2!z25!#ti$!%xG-5G!t;/M!tt-i!s?/N!tt05!tt4O!tt$k!tt-?!tt&P!#uw4p+01W!#3i@!yKJ!&DG%2e!yK`f!yK7h!#v&E!%xp3!xg%Q!v8/!&bG-n!s?/S!sb3!vq2T!vq$p!vq-C!vq&U!#wB2!vq%!$Fy$<V!vt>1eQ!%yg-5!~p0!%,$,6r!s?/X!tx09!tx4Y!tx$!%CF,8F!tx&!#{d1!'~f&[!xk?!xiJ!&IZ%2i!xi`j!xi7l!xiA!%zS2!xc%[!v0/\!vi-v!s?/]!sb3!vi2^!vi$x!vi-I!vi&!#}#1!+$5&!$I:$<`!vl<!x[,]!t7/a!tp-z!s?/b!tp0=!tp4c!tp$|!tp-J!tp&d!#{W8_!x[=!xYJ!&N]%2m!xY`n!#gx60!#>}@!u}'?!xS&e!v$/!#7:,6~!s?/g!va0@!va4hQ1eQ7!#DM,;!#7y&i!#|t8b!va>!sk+7!#IE/j!tR0A!tR4k!tR$!se-;A!tR&!#~H1!+'>&c!tR;!x3?;^!wt+!#j<$!w?+4!w?F7!#KD/!'5u0D!uH4n!uH$!#Kj0D!$U9$<o!uR&p!uR1!++M&f!uR<!ss/E!tA4q!tA$F!sL2!tA%r!tA&s!tA08W!tA&g!tA9!{xI37!#mJ%5!{x_36!{x78!{xIG!v'4!%Tn0H!#KO-!#Q50H!v@&v!v@&w!v@1[!v@&j!v@:!sq/I!t4/x!sA2!t4%y!t4&z!t40:c!t4&k!t47!wLJ!'WC%39!wL`:!wL7<!wLIK!uv/{!uv0L!uv&|!uv&}!uv09!w+'n!uv8!so/M!so&~!so%=0!vg1u!so&o!so5!veJ!&U^%3=!ve`!&Tn63@!veIO!$^h$!uV%1!uV05!#B<%22!uV6!#u0$Ap+021fQQ85!#@k$!%<h/AfQO2g02gmS=2!uj%!#\|W!$0c+3TSBfR!uU$!x0$Q2\Q<8p+01fQ8LQ<A!%'-$=3fifhfFfBf>f:f6f!$0mITQ<0p+020!#Q=38!$^z&=4!wiXBf0Q2u!wi%!%lW323!%lW&S=!%~RB1!%&i-i=S=6O!%&i%=!+^V$=Q3tQ!%D63=8!xy-!&55QU!#Od$21!v44A!v4+9!v4XC!v4@4!&%]I!uo/!'zS3=:!uo7!}UJ!$LQ%3!$LQ_3!$LQ63F!}UA!wV?W!wV&!$vS$Q!wBZE!wB@6!wBV!%Hi3=;!wB1!uJ>X!uJ&4!yz12!yz/<!u^XF!u^@7!u^S40Q;>!u^3=!u^/!yrJ!$OM%3!$OM_3!$OM63J!yrA!wE6Z!wE&6!wE14!wE/>!to]!wE<9!wET4Q!'}l3=?O!#AU'!uM1[!uM&7!uM15Q<A!%'x&=@!uMXIf1!uM>:!uM,^!uMI8Q1Pf!$x{$=A!uV3BO!#BwL!$Ra%3!+B}%=C!yp[!$Rd63!%]_$=D!ys<!wF1]!wF&9!wF17Q<A!%+A&=E!tlZ4!wF>=!wF,a!wFI;Q!+$a3=F!yk'!tjRMf5!tj>>!tj,c!tjI?Q1Pfa!w@%!#r<1S=H!y0L!$Us%3!$Us_3!$Us63!$Us@!t0ROf7!v]>A!v],e!v]IBQ!+&T3=I!xG&!t,4B!t,,f!t,IFQ1Pfe!wd%J!t63K!wbJ!$Wc%3!$Wc_3!$Wc63!$Wc@!ux5D!ux,h!uxIHQ1Pfh!ux%L!ux3M!#JH%WfgfAQ=6!&2}13W!&2}3h!&18?h!&-~9h!&'z6hQ!&2S=`!sN,j!tA@k!tA:k!tA7k!&2SGl!sy:l!sy7l!&1<9!&270n!sy:o!sy7o!&27Ep!s_,S=N!s>0!&/o5=OQ!&1y0r!tF7s!sb9P!&-A+t!&&g$=QQ!&0W-t!%53$=R!s6$!ts-u!&0W3=SQ!&0B6t!&+G$=T!sh&=!#nB0u!#VL,=UQ!&0,8t!&,Z$=V!sj0=U!t`3!un+!&/n:=Q!z&8=R!tO&!#nM,=T!wH&X!s7'V!v]4YO2S=Z!&/n&=WQ=ZfX!s1$XQ=!$H#$!&/n$90Q92O6Q93Q94O6Q95Q96O6Q97Q98O6Q99!+\4$]!s+$!&-BC!s+$!&-<C!s+$!&-6=S=[Q9:Q2uQ1@g02jL!#5l$!#V$V!%[P$Xf@f0f8f1p+01FOB!#RBFFQ<8f!+zd11!$3xB!$E+11Q11!%bp'!s$;S=\!$1F+=\!$1F+=]f!&V/\3Zf0g02kXS=^f2g02m2S=_Q1hQ;pf2O1Q6W!$Bv+!%l~,=`Q1jO4O2!#9'+!z7'!,0~%2nES=ap!+^Z&=b!#3e11!+_I&!#d;%!sC24wO2S=c!sF$lQ1xQ=`O2O1S=d!sQ/:T!{_&e!s:-W!wE:!$5E&6:!vz5f!vz-f!vz-g!u+5!'&3'1!'b5&=h!'-/+=h!'-&$=!#3d$Q3Bp,1S!tZ-!'0k1!s/%SO!xb7!uf$j!'-'=!+b'9!+aY'4y!+ab22=O1S=k!t~-k!ud%!sN%=i!+]B,!s$&!+a^%!%_=&!#=6$O!s$4!}d$!$g3S<A!&/A&=l!|N4!{X$O3S=!%?#'=!#@nX[f0Q=^f3Q!{A+3O1Q!{&?yQ=bO3S=oQ1eQ!$2/1=!xN$pQ!$1b4!u,&f!u,&qO3S=r!yV8!yI$O3S=sO2Q=jO3S=tQ!&5oC!s/$!+b\'!+bN'58!xU0!xM$!xA,s!xA4S=u!#a2'vQ!&gl6!xG=!#EnI!&lH%3!&lH_3!&lH63^!#^?\IQ<Af!'2{%!yaZ]!ya%5!ya,5!ya;!yS/!yE/!y%%!x^%=vQ!%bm/!wF>!uN>JQ<A!&4/&=w!s=+2Q=!+a0^3^!ub%6!ub,6!ub6~!{G,3}Q!#86053!#8/66_Q!#7m&6!$&2,:iQ=q!#6n12Q!|0+!vM'k!vMG!ze?;L!zN[!&lm63b!#^sSLQ<Af!&|Q14!wrb`!wr%8!wr,8!wr5!&:31!wr'!$;o1!wb+!$;G0!wb44!wb5p!wbA!v%5MQ<Af!$No15Q=!+f:^3af1Q=^f9!v%,9!v%6!'6a0!v%+!$<|0!v%+!$<T0!v%45!v%5v!v%?!#6DI!&mR%3!&mR_3!&mR63f!zt@!wk1OQ<A!+}M%!s:+7Q=!+gu^3df4Q=^f<!wk,<!wk51!$A9,4:!wk,!$=v0!wk+!$=N0!wk48!wk5{!wk@!uLUef5Q=^f=!uL,=!z96!$D9,4=!uL,!$>J0!uL+!$=z0!uL49!uL4!%fp/!z7Y!&my%3!&my_3!&my63j!#a%ngf7Q=^f?!w6,?!w66!&Ds-@!w6,!$>o0!w6+!$>G0!w64<!w653!w6>!+j5'!tN&D!tN,!$>M0!tN+!$=}0!tN4=!tN56!tN;!x\J!&n;%3!&n;_3!&n;63n!x\@5!$=L23xO2S=xQ!#P<3@!+j+&!#?34~!vY+!$=u1!vY4@!vY5?!vY<!s_+5i!#@c2h!tV771!tV,!$=y0!tV4A!tV5C!tV9!x/I4!%+,%3!%+,_4!%+,642!$2+HC!x%&y!vJ3r!#U89DQ57O2!vQ,!$?&,<o!vQ5D!vQ5G!vQ:!s]/E!yM<7D!tJ,!$?3,<r!tJ5E!tJ$S=z!tM/!sD%8WQ!+uf2!x%R5!x%%43!x%`4!x%76!x%IG!vB<1PfH!wm1!$?<-<v!vI5H!wm4!vF&[Q1Pfb!#lY$!,`n9!so0I!tF2!#7;,<y!tF5I!tF::cQ!+vn2!wdP9!wd&!#~F$S=|!wg[8!wg&S=}!wj0:!wjIK!v,1!s>+L!#l&6<|!v?5L!v?:9!w_$f!w_%~!vH8!sm/M!t>8~!t>5M!wW;uQ!+xA2!wUN=!wU&;!|;`<!|;7>!wO@!&x61P!$@J$!ul4P!ul:5;Q1Pf!$H'FQ!t$:Q!vn;~Q1Pf!$Gw]4!+n7%4?!vr`@!vr7B!{CIS!uj:T!zr;hQ1Pf!$GkDU!wT;KQ1Pf!$Gb[4!$=3%4!$=3_4!$=364F!vPIW!uP:;>Q1Pfr!uP64!t,$GfqfYQ=uf_!#|:/4GfYO2g02o!#pQ]!$GS$SETfZ!u@%VQ=^f^!#Hh+^!#Hh-fN!$GK%6!,O`H\Q=]fX!#Q901Q=g!#Y%]4Hf0Q=^Q=^f`!tt,`!tt/S>0g030[S>1!sE%Q>0!%W@$!sI%5!#Q_'!$%D/f[!$%A'7!&Sf%f3Q8Qf2O!{O$!#o|&!-4a$B!s7+!#oP%!%4v+2O2f3O2O2S>!sR$1jf!td$3!s{&5Q8Qf4!sp$3MO2S>4!tO&7!'Wt$!'6i0!s+%S>!s;,!$I]A31oS>!$I]'>!$BP,;F!#8y6!zi$!$IZQ]Q=m!&Pn4=q!#l`&>8!xJXI!xJ+a!xJ,a!xJ19Q!xE,9!xEG!':u+!vbA!vH/!#DM8!vH1!#3~I!'p:%4!%XI_4!'p:64!'p:@!x/@_Q=mf!#lU%!wsZK!ws+c!ws,c!ws1:!ws-:!wsG^!wsV=G!ws?!u{>`Q=m!&QA&!s:'2!{+,!v4XL!v4+d!v4,d!v41;!v4-;!v4G_!v4S40Q!#I#8!v4%!zyJ!'sL%4!'sL_4!'sL64!'sLA!ws6bQ=mf^!ws14!wsbN!ws+f!ws,f!ws1<!ws-<!wsGa!wsT4!$?Y3!v8%!u{5cQ=m!&Rk25Q=q!#k?]4Of1!u{&g!u{,g!u{1=!u{-=!u{Gb!u{,2Q>3Q!#;&'8!#;&<!vKI8Q!$An2O!#G]L!'wD%4!'wD_4!'wD64!'wD@!x51eQ=mfa!x517Q=q!#ka]4Rf4!x5&j!x5,j!x51>!x5->!x5Ge!x5;;!x5c;Q!$D'2!{X'!unRSf5!un&k!un,k!un1?!un-?!unGf!un;<!unc?Q1Pfi!#O`]!'{o%4!'{o_4!'{o64!'{oA!t0QUf7!w^&m!w^,m!w^1@!w^-@!w^Gi!w^;?!w^cBQ1Pfl!#QT;!tU1j!tU;@!tUcFQ1Pfm!#RC[!,'=%4Y!y3`Z!y37\!y3A!v?1l!v?;B!v?cHQ1Pfp!#S2;]fofAQ>!$PF24]!$PF3p!$O'?p!#^q0=NQ=!+RG$!$Op0r!sk@s!$Mz9s!$Ij,=P!#5N&=WQ=Z!$Nd1v!sh:w!$MD6w!$NdEx!s_7x!'Xx7!$N^0z!s_7{!'YY@|!$N[$>A!$N[/|!$N[$>B!s6$!tj-}!$N[3>C!$N[7|!$N[$>D!sh&>!,0%0}!$N[,>E!$N[9|!$N[$>F!sj0>E!t`3!$N[C>A!xm8>B!tO&G!s:-!,eI%>!,p0&>F!$N[2>IO2S>J!$N[&>GQ>Jf\!s1$HQ>I!$N[~!$N[fQ9:!#8C%u!#8C+u!#8C0K!#8C,K!#8C1Q1@!&4<&GQ2uO1S>!,,g$!+Y|%f!+_Y$f!+_X&!t^$AS>M!s\&31Q>Mp+02FQ>Lg033AQ2\O1O6Q2G!tg%Q2!th,!t0$!ti'S>NO2S>O!tl-O!tl0S>PO2S>QO1g034VQ2uQ>NQ>PO3O6!to+Q2Gf0!+\Z&!s2%!ty&g0365!#7O$!#`7VfEp+04_fAf1f9f2f0!{1,s!#b6$1=!yl%f0Q=jO!,ag%fKQ=zf4Q=s!']Z&pQ=sQ>6!#7r%6!%_E-!#S0<GQ=g!'QX21Q9<!#N;^af0g037AS>Rg038PS>Sf3Q1jO2O1!#9r+!|J'3j!#4&%eQ!'+S$9B!$FB;!uq$!$K[QHQ=q!'Rl7!#]h&T!u[Xbf0Q>RQ>Sf4!uQ,9T!tt5!#=wId!#=w%b!#=w_c!#=w6e!#\<\JQ=q!'R}&!vGZd!vG+6!xr6!&Ln-!'V`/]O3S>U!xuA!u/>KQ=qfG!xd12!xd,!u@Xe!u@+7!u@1~Q1eQ54!{%$j!u@040!'UV9!u=,!y6Jh!y6&f!y6`g!y67i!#ZQSMQ=q!$Cm24!v|bg!v|+9!v|0!&P74!'YT-:uO3S>V!w#9!u/5NQ=qf!%h[15Q9D!#Y]^hf1!u/&:!u/1!&QZ3!'Zl-8bO3S>W!u/7!y$Jl!y$&j!y$`k!y$7m!#XAMPQ=qf!%g+17Q9D!#XA^kf4!vq&=!vq0!$Do$!&R}-!'[j-:~O3S>X!vq8!tRUlf5!tR&>!xE1>Q!&Sy1!'\U/?O3S>Y!tR5!xCI50!xC&n!xC`o!xC651!#U[nnf7!v<&@!v<1!$B{0!#=p&!']:5KO3S>!#=~5Q!$BA'5!'=U$!']<35OO3S>[!sa3!w$J!'m=%5!'m=_5!'m=655!w$@!$AT-=x!v9+!'&a$!']:-5WO3S>!$ev3!v1$j!sY$B!sY1JQ5ZO3S>]!sY1!v/J!'kS%5!'kS_5!'kS659!$%vE=y!v%+!s7%<oQ7m!$&$$!uY,MQ5aO3S>^!uY2!s\,r!s\58WQ5dO3S>_!#VO/!v5I!'jF%5!'jF_5!'jF65=!v5F1PfG!',S+!uM1[Q5lO3S>`!#Xv45>fbfIQ9I!-06'!tB&>fIO!&[W$IQ3rQ1!,Uq$@!}{&P!}{&S>a!&Zn$f0Q2k!&Zy'!#L%&!&[P$>bQ2\!sB6~O2S>cQ9!&86$S>dQ2u!'b`1>e!'`i?!-1_&!tu6!tf-\Q!sm3!s_21K!s_8!t_6!s_+5|!sS$d!v-%Q>Q!v/&g039jQ2\!$v4-\Q1hQ;uQ!&_;%hf0!&:J-!sw$Ap+02UQ;tQ2u!sk$;D!#Qf%O3O4Q>c!'UX&IQ>cQ1KO3S>fQ30!x?%Q30Q>!%3=%Q6E!w$0p+02kO4O6Q>b!sk-b!$+C%gQ2r!s_&2rQ>g!s2&7K!x10p+02n!sk$!x--!$x\+>h!t$-h!t$&iQ2o!t$'oQ>i!t$5!sg+p+031!t,$!yz/O!vq&!&`O$>jeQ>j!&`O%>a!&`OT5?fH!&`L,?!&`LX5>fG!&`Ik!'^N4:Ei37!'_<$21pB2137i38!s7&0!s7$8!s=%Q:Fe!sg7I!sE%!sQ1Je!&aW5L!v3&!']T9L!&2j,>!$d-,!sA%!']T4L!']T9>l!']T/L!']T6>kQ>l!']T&!&c#,p+03@!&c&JNQ9<!#Hz&!&c#X5A!'Uc-VQ!#Va'!'Uc-!+PA1i!#7@/!#VjQOQ9Df!&a{_5B!'Wf<!-_j/!tv:!#:{I!'wL%5!'wL_5!'wL65E!#Vl\QQ9Df!$,j_5D!'[EE:~!x`A!tp>RQ9D!-^c%!&f+Y5E!tp/hQ!#V2'!'ZQ-!+Qj1!tp2!xRJ!&T7%5!&T7_5!&T765I!#V0STQ9Df!&J-%!&h@X!tX$!vW+!'Y~:h!vW9!t_5UQ9D!,f{&!&hjX5H!'Ya,!'YS:!%a~1!t_&!x0J!'f%%5J!x0`!'e~65M!#U8MWQ9Df!%Jp%!&j~X5K!'Y,,!'Xw:!%^M1i!x$,!t;RL!'Xq,!'Xc:!-\<1i!w\N!'d3%5!'d3_5!'d365Q!#TQm5N!'XT,!'XF:!$Io1i!w8'!'X2;a!sV3!vSJ!'aO%5!'aO_5!'aO65!'aO@!'Wf$!'WN4!$A<1i!un&!'W#4!$bN0!+4uI5!'^i%5!'^i_5!'^i65!'^i@!'Vd4!$a>1i!'VUH5!$,H%5!$,H_5!$,H65!$,H;!&s7A5!-0t%5!$V8%!&s4X5!&Wv-!&s1&5[!&s1H5Y!tQ&!,rV$S>m!&s1Y5X!&s1&>nQ!&s1,5ZfEO2S>oO2S>pO!&s1&>m!tS-4J!&GE$4!%82%>q!&s1$4B!sT'q!sT-2k!%dl$!sT+r!'Ux%g!sT'r!sT/EQ<Ap+02!'X<%>s!sT&=!sT's!sT-1mQ=mp+01!&>A$S>t!&tc%e!sT't!#9='~Q=qfz!sN&uQ;Mfv!sK'u!sK+eQ9D!$A7&;Mf]!'VK+!&u5&>nQ>p!&u5'>oQ!'VJ:e!'VJ0!#Xn%Z!s>'!&uZ~!&uZ~!&uZh94HDI!#Pd$9!&uZ$i3:3HK!s9%:i3;4Hfr7pB013;i3<2E!'M9$<!tuCi3=3E!'P:%=!upCi3>4HRG!t5%>!vFG39!szE?4Hms!sz%?!t}E@2M!sR%@!vzCi3A2R!sR%A!w$EB4Hlkc!vm$Bi3C2X!s2%Ci3D4HRG6!s4$Di3E3HK!s3%Ei3F4Hfr6!t1$Fi3G4Hcl!s4%G!zOCi3H4HDI!sT%H!umEI4Hms!sT%I!sTEJ2M!sR%J!vCEK2R!sR%K!vCC!s+$q!s^$ri3L3D19!s_$L!{rH!']=D3M2D2!sx$M!yLEN3D1!sS%N!sSEO3D1!{w%O!ztG!'^dD!s+$!'^\D3P4HD!'X$%P!szH!'_&D3Q2M!sx%Q!xKC!s+$!'_PD3R3X5'!{:$R!s9$x!s+$!->O$!-@i$!'_>i!s+$|!yEH}!uSH!'_&O!vS$!'^|ES2C!yp%S!xOET3C13!sS$T!sSEU3C!zr&!',;Ci3V3C!zr&V!vuG!'-\~!'-\\W3_H!uh%Wi3X4Eh!'gQ$3X!yfCi3Y3_H!uv%Y!sSEZ3_H!s3$3Z!sSE[2_H!sR$[!u]?2!sR$\4Hlk5!|&$\!sZ$!uD%!'c,E]2F!y/%]f0O1Q;eQ!+O6$2;O2Q!+O$'!s4$!+F'$2<O!-#T0!+NB$!+Nj$2;!+Nj+!u>$b!+Na/!sb0!sC$!t:$3F!t:/!s4$!+Gg%G!t:>3F!t:@!sb0!sC$!#i},!tF&L!tF0L!tF,M!tF?L!tFAM!tF21h!+KG2g03<YQ1hf1O2!+KK&g03=7S>v!+KP6g03=[S>w!+Kl8!+L'=g03>?Q1hQ13O2S>xg03>bS>y!+LC%2~O2!+L8%O6Q2tQ::O1Q!tR9Q!tMVQ>xQ!t;,pO2S>z!t>~!t>1!#s>'!t@Kg03?I!tBU:HQ:@Q>x!+Oy'!toB:@Q!u|,7!u|~!u|%n!xQ~!xQ-H!t35!trMx!tr,8!s$,!+Sc:i3^4__x!#6s$^!#{v-2~O3Q4!#y:&!s<%1Q2p!s<52!y5+!sA/!$O\&3O2Q1pf3!-1@%!sZ&4Q1n!sp55Q1j!s<56Q1x!#Xn,!s+A13^f0!#Pt&f9f<f?fCfXfYO7!uh$!+Y[$!+V1%i3_!+X^%4pB213_i3`!s7&!#8N$`i3a!s7&!#Iw$ai3b!s7&!#NF$bi3c!s7&!#xJ$ci3d!s7&9!s7$!/[{$!0=`,xO3fHf7f4!'B[1;Zf!'@q%g03?m!#To$!#WVA!$P~8zp!'@{'fnfff]!-#QA{Q3efw!#U%$!s:'0Q<0!s:&!#Y3$!'/K-!'/-$!'-i$!'-O$!'-:$!',;4!,pA8!s$,pB!'tzC|Q3vfx!tl4:!s:&!tl/!'#hR!,pu6!tl5Q;zf!+~<8~Q3v!#Y#%!ti1z!tid!0&3:!s$'Q!#_d51@Q3vf{!t^11Q<:!s:&!t^%3!'%M,!%oR$!'$u$!'$[-!'$M4!,p}6!t\-;{f!&~c5BQ3vf}!t^13Q<:!s:&!t^%!&~]-!%iO$!&~,$!&}k-!&}]4;[!t^@!&}]1!%gL$!&}7$!&|u-!&|g4!/}}:!u\%|!&zt1!%c_$!&zD$!&z&-!&yt:I!$it4!u,3!&yq$!%b:$!&yK$!&y1-!&x{4!/zZ8!t}%}!&w0'!%^z$!&vX$!&v>-!&v0:M!tw?!s_$a!s+$b!s+$!&uE,!&u74!/x+6O!#r'K2!/o{%2!+[~,Q!#fJS!,ep$!#i\12_!#kn?!&ti$!&tV$!&t<-!&t-:Q!vQ=!s]$j!s+$!&sY,!&sK4!'5$8!vGJ!+Bm%2`!vG`a!vG7c!vGAm!uD$!&sa,!&sI:U!vA;!s[$!&s/,!&ro4!'1,6!v7Jf!v7&d!v7`e!v77g!v7A!}i%!#;y$!&qw9Y!v19!sY$!}X%!&qJ3!'-;4!v#Jj!v#&h!v#`i!v#7k!v#A{!u@$!&pl9]!uy7Q1eQ!&pT4!''I2!uoJn!uo&l!uo`m!uo7o!uo@!&p691a!ui5!&Ll%0p+01`!&p6'J!&Lr00fQO2Q!&p1r2o!wM$!&p1+UQ=3fWfV!&o~[!'i-&!&ojY1f!&aA=1!%9W+!&aA=!&o,e1!#6H%!&jUY2!u;@c!u;H!&nQ8!,D|&!u8=!&lg%1b!u8`4!u8@e!u8H!&lGS1!&%r%!&l3Y5!u&@f!u&H!&kk09Uf!&j%?1!'AN%!&imY7!u#@h!u#H!&iMB1!$mj%!&i9Y8!&i9>1!%7?+!&i9=!&hh%9]f!&fx91!#:3%!&fdY;!&fd>1!%4B+!&fd=!&fD[<!&fD>1m!tJ,!&fD<=HO2Q!,CT$!tJQ>!&d1?0!tJ,!&d1<!&ci<1!se,!&ci<=KQ!,B6$!se'=!&aF?!&`u'F!&`u39oQ=[Q9:g03A<!#;$\!,\-$frO!$Gm,!|#4DQ<8!,\0&9=O3Q!,XzK<A!,Xz&9EO3Q!,W'S!%[[%3!$v[$S>{!#?uY3!%[^63!%[^C!ta+=lQ9NO3Q!,Ux:<A!%&2&9QO3Q!,ThK!%V8%3!$OL_3!%V863!%V8@!uM&wQ9VO3Q!,SD'!,RUK!%P/%3!%P/_3!%P/63!%P/@8AQ!,Q^'!,Q$K!%J&%3!%J&_3!%J&63!%J&@9dQ!,P9$9gQ!,OZK!$?Q%3!/J2%>!%},Z3!$?T63!%Ev@9lQ!,Nx']!,Nx9]!+G3,1xQ!+G3+s!+G3=!0vy%!,Ls4xO2S>}O!,Ln-x!+G3$>}!s:1!+G3%!sS$2sQ>}!+G3fp+01I!+G6+u!$ee%~eQ>~!+G6&u!$eeT3^!,Lgg]!,Lg%!$eez!#l#$!#l>$!s2%!$eO@!sQ2!$eO7D!uu&!+G}:p+01_!$c|<!,AdW`!+GaV!,?MWa!+GB?!t6%;I!$`k6!,<nWc!+G'E!,;WWd!+Fd7!#4OH!'cj%3!'cj_3!'cj63!'cj@!uf&n!t<Z!uf%!+H/'!,8_Wg!+Gh/!vNI!'aO%3!'aO_3!'aO63!'aO@!,7:Wj!+I3`3k!+I3,!v>I!'_4%3!'_4_3!'_464!'_4A!t0Qm!+Ju6!uYH4!+Hj%41!uY_42!uY7!']N@!+L_V4!'Zk%4!'Zk_4!'Zk64!'Zk@!+L_-!tsC:!ts&8!ts`9!ts7;!ts;!$Z07=|!$Yq'!&@N$!$Y<&4:!$Y<H4!%3:%4!%3:$S?0!$Y<Y47!$Y<&?1Q!$Y<,49fEO2S?2O2S?3!$Y<'?0!tS-2i!,/`%!#7|$S?4!$X8%a!sT'4!sT-1!'CJ&!sT'5!$X8%W!sT'!#zc+tQ<A!,/;&?6!,/`-?6Q!,/L7?1Q?3!$W{'?2!+N2'49!+N2~!+N2~!+N2n!s+$o!s+$!+N&$!$PC%!s+$s!tXH!$N@i!s+$v!t@Hw!uLH!$M1~!$M1~!$M1gp!$M'Gp!$L|Gp!$LuGp!$Ln~!$Ln~!w$&!$JONe2F!+WL$ep!$JU'i3f1s!s[$13f!/OX0!sQ$f!sQ$6f0O1!sLD4!sLC!#<kH2=Q3bp+02!&O,%!+mcY!&O,62!&O,=!tkJ>!#xk%<!#<c^2=!tk7?!tk;!/C]%>!v;%!tN%;!tS%!/C]%!u+C!-,H%2!-,H$S?7!u/[!-,K62!-,K5!t]66K!+nOZ!&PL/~!tC&Bf2!tC1!vD&Bp!0@}-!us%!vD'!v;9!/lY'!z-&!+o#XB!ts-43!ts&Df4!ts'!tI8!%66%2!%66%!+o;YCf1!tI,!+}H&Ef5!tG'!v6$!sP$!,52'!tK%!v6&!te4!16+%2!#fQ%!+okYFf4!te+1N!te&Hf8!v-,!swRGf5!u^,>!sw&If9!u\-Jp!,3p-!t?$!xl+!t;QIf7!t;,A!t;&Lf!1YK'4E!s:&Mf=!tM+Np!,1d-!sX$!tM'5g!sV&Pf@O2Q7j!1$a&Q7kQ1!/S>$!s7$3S?8Q1gQ?8O1S?9!sG%?8Q?9!t3&Sp!+Xb-p+02Q!t3'?8!/~6%4^Q1KQ6FQ!0K`$|!,~@%S?:pB!0K`24^O3Q4g!%LX,!t5$Vp!,-<-p+02T!0P620Q!1&Z:O6!}K$;S?;g03B!'Gb^E!tN$fAQ2{f9f5f1!'G`-!|c3fFQ9?!'GW%S?<!s=+!/KR6!0T4,?!/{q,?!/{q,?>!sr&!{g%!,A>-!$0r$<1!%}/2??Q1!$Kt'!0x89!'B17{O3S?@!'AJ-!t1%7{Q:!$EU3S?AO!#5V0!#t8@GQ7m!'AA&?B!v54?!0V:%?C!sK&!uf0!&og-;!uf4!$IK$!$Fw$!-Ph8!'?B8!uf$EO3O3S?F!ui&S?GQ!-Jx2S?H!ua3!z`&Wp!+^l-!zm%!0$a+_!0$a$?!0;c%!v36IQ7m!'=F%S?J!v3-?C!s=&!u}5!ue5?G!wo-c!wo5K!u4,!tQ5JQ7m!'<I&?!,[f+1Q?C!s=&!tQ%3!%u4,!wP&C!wP4!$K=$EQ!$Mo$!ti%!%uJ2S?N!t\,!vd$[p!09f-p+02YQ?!0Gc6LQ7m!'9N%S?O!s=+3Q?C!s=&!tz%!%pp-!tz&H!tz4P!tz$J!tz$f!tz'!%q-1S?Q!vX/!%og-5!$K-$N!sf$k!sf'!%oe1S?R!u`0_p!$IX-p+02]!u`'!,@w-!u&&Q!u&4!$N7$!s+$6p!tB'!%m61S?T!u$,!%lD$5T!s^$X!s^$t!s^'!%lB1S?U!tx-!tp$!$H1'p+02a!tx'!-HA-<[!tr4V!t:$]!t:$x!t:'!%j51S?W!tp+!uh$!$Mo$6|!sV'!%j&1S?X!th+gp!$Fb-p+02e!th'!tb&e!tb4Y!t2$gQ!$LC$!t2&!%h^1S?Z!t`%!$L$$72!sN'!%hS1S?[!tX&kp!$E;-p+02i!tX'!$JB$74!sj'!%fd1S?\!sF$F!sF'!%fN/S?]!t0&op!$CT-p+02m!ub11PfG!&8R,?^!sw'!%dx/S?_!#yG%2fbfIQ?FfQ!#Z[%S?`!#>T$32fIO2S?ag03CY!#;t]Jp+031f_Q2{fWfBf6!'\VHLQ?>!&P72!'S-&6N!08V,N!#;c'!%}3]33f0Q4_!#B;$!'YS-!'Z0%!'#O$!#9A09AO!18a29!$Z49pB!%YaTMQ?C!,}y&!06{X34!uK-!$]o%E!u;3H!#;/'b!u>,:u!u>G!zS%35p!-b:-!vk$!zS+!uW?OQ?Cfd!uW`6!uW:?b!%\:0!u74!te>PQ?C!0'?&!09nX37!te/!';<-_!yc1!w9+40!-Yu5!u$/!w1&9p!-aR-!t9$!w1+!uA6RQ?Cf!'@a%!0:8X39!uA/!$[X$J!u114!%~Q$?c!u47!tb5SQ?Cf!$@{%!0:MX3:f1!tb,!$cN$N!tb18Q5CO3S?!'Vh5!vh&=p!-`x-p+03;!#?J8UQ?C!0v}%!0:bY3=f4!t~,!$dN$S!t~1;!%~1$?e!t~7!t>T>f5!t>,!$Yz$X!t>1?!+993!v9-Ap!-``-p+03?!y{+!tWQ@f7!tW,!$Zl$]!tW1B!+3k3!uj'!$d}%b!sV1FQ!+1k2!u,+Ep!-_C-p+03C!#;b0;:!&P\'<g!s}1H!+-S3!#>9'!sN0J!&q$3!tK&Ip+03!%bn%3!ur$G!#>9,!sj0M!&ii3!#v\>=C!#5rZLf!0Jv,?IO3S?f!#:~%!+qf3!0Jv'?!0sY$?g!0Jv%!#42,!0^?@:aQ7!$SlXKf0Q!th'!#?`$MfF!{^&!tq$7<Q!t^$!0=98!tM%>{Q7!$OCXJfA!tM$S?h!tP,L!#wC$i!tS-D!tS$S?j!0=P$?kO2S?l!%Qu+{!#38'|Q7m!$wC%S?mQ7@ft!#v[&!%RB'fcQ?C!$w|&7@f_!,Et+?hQ?l!#vh$?iQ?k!#C0%LfcfEQ9HfI!$=Q&7>Q!t\$f1f5!#vr+O4i3g5Hfr!%Ki%gi3h3H!%<3%h!#lzBi3i2!%9u%i!sREj5HDI!t6&j!sUEk5Hms!sU&k!#n-Bi3l3M!sS&l!#r]Bi3m3R!sS&m!#nbBi3n3HK!%$+$ni3o4Hfr!%He$oi3p2G!uu%p!uFEq3G!vv&q!sSEr3G!%@'%r!sSEs3G!uD&s!sSEt4HRG!u7%!-$:D3u4Hms!sT%u!wJEv2R!sR%v!vtC!#Kh%Up+02!%d:%2Rp+02SQ?IO6eQ4^f0O6!#`{$!t,$!0a3$?9!#aW+3rQ7LQ7MQ!#aK33r!#aK-3rQ?;g03Dh!#K^]!#`T2Of1!%+T7!#`B?!s%$!14c/?n!#`G,n!#`G,o!#`G;!#`/$!#3n$!,4{$2|O1S?pO3Q!#_<I!#_$6n!#_$%q!#_$;?!#8W,<=Q?pO3S?rQ!#]uX2{!#]u%s!#]u3!#]a0q!#]aA?rQ!#]98!#\}0q!#\};?!'iJ-S!uM$Q!#\SHs!#D/,!#\?0q!#\?;?!0eM,6d!t<&!#[mA!sT&i!sT&!#[[Es!#[[3?!+6V,6n!sp&!#[19!sL&r!sL&!#ZwCs!#Zw,?!-bU,6v!sh&!#ZM1!sD&z!sD&!#Z;A!t+%!#Y{$!s`&~!s`&Z!#>7/1!s<&!#YW?s!#Ci,73!sX&!#YE&!#Y0@!tW&^Q?_Q?`Q?ag03F!&c0^Jf_f2f:fhf}OA!#is=KQ?o!-X+20Q7W!s:&!#E{%!#kr2?@!#kN3!&Y26!#3,=!t:'LQ?q!#YS20Q6!#Yg&!tN&!#jZ2?E!#V&'t!tQ,!#XB6!#3<-!#Uv8!#3'4!tV'NQ?qfc!tj6c!tj4!tU/!/]o:!#Vr3q!#Vr&!#3R+6>!s:&!t'%!#hy%t!#VB3!#T4>s!#PJ5QQ?qff!t<13Q6>!s:&!t<&!#h;$tQ!#SH2Q!#gp+tQ!#R%0!#Q{>s!#aE07!&vF,!sq&!#Pt/!#E5%@fWf9Q?Ef=!$[`0@f9O2Q7Np+03Af!t2$?fmQ2{fef2f0!0q[&3Af:Q7Wfm!sG$!tS$!#Fr%!un&!sJ$!tx&!1C9%?!%o{+rQ7m!-7F%S?v!s=+;Q6>!s=+wfj!#Gm&!sH,YQ?q!-8;&?wfUf7O6!0q~'?uQ?wO!0q~G>Q6>!-4;%!#N-Z!0q~/?sO3S?x!#LD$9!,%^,!#N-2s!#N-$y!0q~&?!&vj-!0q~13D!t6$!vd&Ap+03B!x^%!0q~A@Q6>!0<H&!uTZEf0Q!uF'!y0%Gf1O2Q!t~3!tT>AQ6>!-4P%!#_?ZF!tT4Hf2!#9%-6_Q!vj%!0r873H!u/$!v_&E!sx$!|?+!u$6CQ6>!0;+&!#^~YH!u$4Jf4!u$0d!u$&!0rA=DQ6>!%K#&!#^rYIf1!tV2Kf5!tV0i!tV&!0rJ/3Lp!$qj-!u6$!#5B8FQ6>fy!tr&!#^fXLf4!tr2Nf8!tr0n!tr&!0rS[3Mf5!t22O!3+-$!#A[-y!0r\13Pp!$r8-!th$!yN+!tNQOf7!tN2Rf<!tN0v!tN&!1>D03S!$1K$!#BJ-y!0rn/3Tp!$q|-!t%$!ts+!si$Uf?!si0~!si%!0rw3!s<%!s}'Xp!$p}-p+03V!#BS4y!0rw=!y>%;8!#4%Z[!|Q-;9Q!#5x8!#]'7>|!#]'ZZ!}m4\!#]'4y!#]'A!#;A,!#K/%3!1;D%?!#]E[YfA!tg$S?|!tj,!1;,$?!0xC,7D!tm$S?~!#]E$@0O2S@1!$U~+!#]E+TQ6>p!-4X+!0sr-?|Q@1!#\y%}Q@0!/a&$!sz$f1!0sr~!0sr~!0sr\i3w7Hms1_1!&W?$w!#WK$i3x4HK!s:&xpB013gp!#_$Gp!#^HGp!#]lG!#]e$!sR$op!#]WGp!#]PGp!#]IGp!#]BGp!#]:Gp!#]2Gp!#]+cs!#]+<!$OZ>i3y3HK8!tN$yi3z4HRG!s4%z!{_Hm!sLCi3{5Hms!/hz$3!$X{'!$^7?!$\uci3|3PR!$y4$|!tG$[i3}3Hfl!s3$}!w{?!{k%~2H!%wd$~i404Hao6pB0140!ueD414Hfp!sT%!$W9Ci424Htsb!sT$2!y;Ci433Hta!sS$3!t%E43Hf4!sS$4i453Hf!s@$45!u9C!v;B\!sL$!0{c6!2GK+3GBS@2O!2GK<@!2LE$S@!0{v,@4!#9o$1!t8$1000Q@!#d`$!0{v,@2O1!%ms$!2G<j@2!2G<%@3Q!2G7$@2!2G7,!2G#$Q4hQ4i!2G$4!up$!2F{0Q4j!vF$=!vl%Q1gQ@3!2FdE!2FP-Q!2FK$@2O2S@5!$2$%S@6!#<SV!2FK,!sv%7!#>G$3!'<C&!uh%4pO3S@8Q!2EU'!2C:+!u?$!$1fI51Q!tuZ_f0Q!tj1@8Q!2B3'@9Q!2@Z;!2@;<5>!t\[a!t\59Q!2?VG!2?B/!x'+!tSXb!tS/~!v1'!2>a&!2>83!2=q3!2=]/!tYad!tY-!#gV$@8Q!2<z'!2<Q6!2<=/@5!2<=b!tK+7!tK'!2;\&!2;3'!2:l,!2:X/@5!2:Xb!tK'!'3W$@8Q!29u'!29La!uL+>!t#'!28k&!28B%!27{Z!t#+A!t#'!27@&!26o2@8Q!266'5eO2Q5f!'-<'@8Q!24@'!23o&@8Q!236'5pQ5qf0!s:$!#3>'uQ5vQ!20m'!#6K$1!20m&@7!%</%!20m&@7!20m5@7O3S@:eQ@:Q1\!sM%Q!20$-!2/H'@2Q5{Q!2/+-@7O!2/+'@2!2/+-!2-v%!1:q&!s+$Q!s2-!$or,!1:SD!s+$!1:K~!1:K3!s+$V!#AQG!1:?\!#=Z&!#8^%;!2]}<p!#=X%<!#=X,=O!#=X3=!#=X24p!#=Xr4p!#=X&<!#=X%4p!#=X5iQ4h!#=X[<!#=XX4pO2S@>!#=X'?!#=Xa!sv%@!#=X44p!wx&A!#=Xf?!#=X\!tj0@A!#=X,BQ!2W4Va!#pi&!#=t8?!#=t\!tx1B!#=tV>!#=tc@!#=t/A!#=t=!v0%!1Bt7a!#fr3!#>80>!#>8c@!#>8/A!#>8N>!#>8c@!#>8/A!#>85!v:%!1EO7a!#f\,!#>T0>!#>Tc@!#>T/A!#>Tl@!#>T/A!#>T3!uf%!1G_7a!#fFU!#>p$@!#>p/A!#>p=A!#>p1!#W=$!1Hf7!t]%!#?4%A!#?45A!#?4/!sp%!1I$7!sp%@A!#?P;!#8C$!#?P+@!#?P2@!#?P6@O3S@CeQ@C!#?P&@!#?P1f4!1Mq%4pO2O!1I^$!#z-&H!2M}@H!2L=-!s_0I!s_AI!s_,!v2&!2H&7a!#{d0K!s{>4e!st&!'A%34X!$s5+XQ1H!'A%9!2L|%XO2!s^,4XO3eQ1Jp+026!vu/3?O3S@DeQ@Dg03H^p+02@fNp+02>fJQ4X!xH$Q7>Q1CQ7!$\P'IQ1J!$+B$2dO2S@!'q<$LQ@;O2S@F!'?p$:g03J=Q@EQ@F!sh$LQ@;p+027fUO4O3O4f6f0f>f8f1f2O=!v_&@fNQ?of!tz$>!vY$!#gd&7!~t+pQ3vf!%~V%!s:'OQ?q!2s|&@GfhfG!#}%+7Q@G!#}%HRQ?q!'2h&!1mSYB!#}%-4aO3S@H!#4/%Op+02Df1!y{/!#}214aO3O1S@I!#}2&@J!#9U,!1p22Cp!1Fd-p+02A!z+%!#}2ATQ?q!'1n&!u]ZDf0Q!uO';XQ!tu3!tK>UQ?q!1qW'!1p2XE!tK-!vt%G!#}%3!va%!1p;8Gp!%&}-!sx$!#=56!u$'WQ?q!'09&!1p;YG!u$4I!#}%3!u$%!#}%=XQ?q!1qk'!1pDXHf1!tV2J!#}%3!tV%!1pM0K!sQ$!vP&H!u6$!#=K0!tr'ZQ?qf!'&>%!1pMYKf4!tr2M!#}%3!tr%!1pV\Lf5!t22N!#}%3!t2%!1p_-!sO%!u|&L!th$!#=aX2Nf7!tN2Q!#}%3!tN%!2<G1R!#}%3!sM%!1pq+!%-W7a!#}%+2T!#}%3!si$!#}%3!s<%!s}'!$Gn7a!#}%0!sX%!#}%?7!#}%Z2Z!|Q4\f1O2Q!#5x8!#}277?!#}2Y2Y!tK4[!#}23!ut%!#}2G2!'-/%2!'-/%@K!#}2Y2XfA!tg$S@L!tj,!'-+$@!$Jq,7D!tm$S@N!#}2%OO2S@P!#}2'@!2W1+h!$?U,!#}/-@LQ@P!#}/$@MQ@O!#}/$!sw$f1!1q{~!1q{~!1q{hi462E7pB214!&|S$!&r02!%J+9!#]r~!#]r~!#]r~!#[B%10401!s$%f0f[fMf9O!/Zw$!$Y]$;i472A6!w:$!1or&Wp+01!#4Q%1Tp+01UQ1dO6ei483HK2!sS$8i494Hfr!}V$49i4:4HR!$^~$4:!ww2!+5g87!sLG35!uw2!0eN44;4Hms!tH%;!wA2!sT6<2M!sR%<!t$7!$b8/4=2R!sR%=!sR?!wM+8i4>4Hao5!sZ$>!u0E?3HSF!sS$?!sS?212\i4@3Hil!sS$@i4A3Ht!s3%!'0|'1!w3?9!v7EB4Hw3'!sz$B!u1EC3Hw3!sS$C!sSED4Hai!sT%D!sTEE4Hsg!#}b$E!sTEF4Hlv!sT%F!sTEG4Hst!sT%G!sTEH4Hlk!sT%H!sTEI4Hai!sT%I!sTEJ2Hh!sR$J!waEK3Hf!zG%K!sSEL5Hlive!sU$L!tV=i4M3HS!yt$4!3?J$0f9f5f6O7i4N3H!2H}$4Ni4O3P!$i5$4Oi4P2HK!s2$Pi4Q3HRG!s3$Qi4R3Hbc!s3$Ri4S2EX!s2$!#7&$0i4T3HG!v:%Ti4U2H!s?$4U!sE$!/jx$?i4V2M!tD%V!s8$4i4W5regs!s;%Wo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition AFTER4 : deflate_state * Z :=
  if RefDeflateHdr5.blocks_cond (X4g ds flush) flush then BLK
  else if flush =? 0 then (X4g ds flush, Z_OK) else live_tailg flush (X4g ds flush).

Lemma reach_b84 : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G4h ds flush ->
  DI M0 M X -> X = X4g ds flush -> cs_avail_in (ds_strm (X4g ds flush)) = 0 ->
  HREGS R -> KEEP regs0 R -> getr R 10 = zw strm -> getr R 11 = zw flush -> rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0xe3c)) : word) M M0 AFTER4.
Proof.
  intros regs0 R M0 M X HS HG4 HDI EX Hai0 HRG HK P10 P11 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  pose proof Hlive as (Hf & _).
  destruct (b84_blk R M0 M (X4g ds flush) HDI HRG P11 (Hlk4 (proj1 (proj1 HG4))) (Hst4 (proj1 (proj1 HG4)))) as (R1 & Hms1 & HRG1 & A10 & A11 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
  unfold AFTER4. rewrite (Defl6_5_free.blocks_cond_eq flush (X4g ds flush)), Hai0. cbn [Z.eqb negb orb].
  unfold b84_pc in Hms1.
  destruct (Defl6_5_free.bc64_cond flush (X4g ds flush)) eqn:Ebc.
  - pose proof (reach_call regs0 R1 M0 M (X4g ds flush) HS0 HG4 HDI eq_refl ltac:(rewrite Defl6_5_free.blocks_cond_eq, Hai0; exact Ebc) HRG1 HK1 A11 HR0).
    reach_step Hms1.
  - destruct (Z.eqb_spec flush 0) as [Ef|Ef].
    + pose proof (reach_x38 regs0 R1 M0 M (X4g ds flush) HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    + assert (E7 : X4g ds flush = X7g ds flush) by (unfold X7g; rewrite Defl6_5_free.blocks_cond_eq, Hai0, Ebc; cbn [Z.eqb negb orb]; reflexivity).
      assert (Hbcf : RefDeflateHdr5.blocks_cond (X4g ds flush) flush = false) by (rewrite Defl6_5_free.blocks_cond_eq, Hai0, Ebc; reflexivity).
      pose proof (reach_trailer regs0 R1 M0 M (X4g ds flush) HS0 (conj HG4 (or_introl (conj Hbcf Ef))) HDI E7 HRG1 HK1 A10 A11). reach_step Hms1.
Qed.

Lemma reach_bc74 : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G4h ds flush ->
  DI M0 M X -> X = X4g ds flush ->
  HREGS R -> KEEP regs0 R -> rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0xe2c)) : word) M M0 AFTER4.
Proof.
  intros regs0 R M0 M X HS HG4 HDI EX HRG HK HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct (bc74_blk R M0 M (X4g ds flush) HDI HRG (Hai4 (proj1 (proj1 HG4)))) as (R1 & Hms1 & HRG1 & A10 & A11 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm (X4g ds flush))) 0) as [Hz|Hz].
  - replace (cs_avail_in (ds_strm (X4g ds flush)) =? 0) with true in Hms1 by (symmetry; apply Z.eqb_eq; exact Hz).
    pose proof (reach_b84 regs0 R1 M0 M (X4g ds flush) HS0 HG4 HDI eq_refl Hz HRG1 HK1 A10 A11 HR0). reach_step Hms1.
  - replace (cs_avail_in (ds_strm (X4g ds flush)) =? 0) with false in Hms1 by (symmetry; apply Z.eqb_neq; exact Hz).
    assert (Hbc : RefDeflateHdr5.blocks_cond (X4g ds flush) flush = true) by (rewrite Defl6_5_free.blocks_cond_eq; rewrite (proj2 (Z.eqb_neq _ _) Hz); reflexivity).
    unfold AFTER4. rewrite Hbc.
    pose proof (reach_call regs0 R1 M0 M (X4g ds flush) HS0 HG4 HDI eq_refl Hbc HRG1 HK1 A11 HR0). reach_step Hms1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition AFTER3 : deflate_state * Z :=
  if (ds_status ds =? 42) && negb (ds_wrap ds =? 0) && negb (ds_pending (X4hg ds flush) =? 0) then (set_last_flush (X4hg ds flush) (-1), Z_OK)
  else if (ds_status ds =? 57) && negb (ds_pending (X4zg ds flush) =? 0) then (set_last_flush (X4zg ds flush) (-1), Z_OK)
  else AFTER4.

(* E14: status 57, in pieces (one lemma composing all of it took the kernel more than a minute at Qed):
   [d57_front] +0x154 -> +0x264 -> crc32(0, NULL, 0) -> the ten gzip header bytes -> flush_pending's entry;
   [d57_b1] flush_pending, back at +0x848, to pend3_pc; [d57_b2] the early return (+0xf4c) or the block test (+0xe5c);
   [d57_after] AFTER3 at status 57; [reach_d57] all of it. *)
Lemma d57_front : forall regs0 R M0 M,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DI M0 M (X3 ds flush) ->
  HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm ->
  exists R6 M6,
    msteps s6u_segs (mkst R ((waddr! (AddrU.f_deflate + 0x150)) : word) M s6u_rom) (mkst R6 ((waddr! AddrU.f_flush_pending) : word) M6 s6u_rom)
    /\ DI M0 M6 (gzip_s3_spec (X3 ds flush)) /\ HREGS R6 /\ getr R6 10 = zw strm
    /\ getr R6 1 = ((waddr! (AddrU.f_deflate + 0x83c)) : word) /\ KEEP regs0 R6.
Proof.
  intros regs0 R M0 M HS HG3 E57 HDI HRG HK P13 P10.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct Hlive as (Hf & Hstat & Hao & Hai & Haif & H666 & H42 & Hlv & Hsg & Hwb & Hwrap & Hpd & Hni & Had).
  rewrite E57 in P13.
  destruct (proj2 H42 E57) as (Hw2 & Hgz).
  (* finding 4: pending may be nonzero on entry; past the entry flush X3 keeps these fields and has none *)
  pose proof (X3_keeps ds flush) as (_ & _ & _ & _ & K3lv & K3sg & K3gz & _ & _).
  assert (P3 : ds_pending (X3 ds flush) = 0) by exact (pend_X3 _ ds flush HG3 (fun Hq => proj1 (Hf2 Hq))).
  destruct (proj2 Hh HG3 E57) as (Hpbl & Hfp & Hp4 & Hs4).
  destruct (d57_blk R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
  destruct (gz_blk_w R1 M0 M (X3 ds flush) HDI HRG1 A13 A10
              ltac:(rewrite K3gz; exact Hgz) ltac:(rewrite K3lv; exact Hlv) ltac:(rewrite K3sg; exact Hsg)
              ltac:(rewrite P3; lia) ltac:(rewrite P3; lia))
    as (R6 & M6 & Hms2 & HDI6 & HRG6 & E10 & E1 & Hfr6).
  assert (HK6 : KEEP regs0 R6) by keep_via HK1 Hfr6.
  exists R6, M6. split; [exact (msteps_trans _ _ _ _ Hms1 Hms2)|].
  split; [exact HDI6|]. split; [exact HRG6|]. split; [exact E10|]. split; [exact E1 | exact HK6].
Qed.

Lemma d57_b1 : forall regs0 R6 M0 M6,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DI M0 M6 (gzip_s3_spec (X3 ds flush)) -> HREGS R6 -> getr R6 10 = zw strm ->
  getr R6 1 = ((waddr! (AddrU.f_deflate + 0x83c)) : word) -> KEEP regs0 R6 ->
  exists R8 M7,
    msteps s6u_segs (mkst R6 ((waddr! AddrU.f_flush_pending) : word) M6 s6u_rom) (mkst R8 (Defl6w_4.pend3_pc (X4zg ds flush)) M7 s6u_rom)
    /\ DI M0 M7 (X4zg ds flush) /\ HREGS R8 /\ KEEP regs0 R8.
Proof.
  intros regs0 R6 M0 M6 HS HG3 E57 HDI6 HRG6 E10 E1 HK6.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct (proj2 Hh HG3 E57) as (Hpbl & Hfp & Hp4 & Hs4).
  destruct (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
              ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R6 M0 M6 (gzip_s3_spec (X3 ds flush)) ((waddr! (AddrU.f_deflate + 0x83c)) : word) HDI6 E10 (proj1 (proj2 HRG6)) E1
              ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6 _ Hfp)) as (R7 & M7 & Hms7 & HDI7 & F2 & F1 & Hfr7).
  assert (HRG7 : HREGS R7) by hregs_via HRG6 Hfr7.
  assert (HK7 : KEEP regs0 R7) by keep_via HK6 Hfr7.
  change (flush_pending (gzip_s3_spec (X3 ds flush))) with (X4zg ds flush) in HDI7.
  destruct (fpret3_blk R7 M0 M7 (X4zg ds flush) HDI7 HRG7 Hp4 Hs4) as (R8 & Hms8 & HRG8 & Hfr8).
  assert (HK8 : KEEP regs0 R8) by keep_via HK7 Hfr8.
  exists R8, M7. split; [exact (msteps_trans _ _ _ _ Hms7 Hms8)|]. split; [exact HDI7|]. split; [exact HRG8 | exact HK8].
Qed.

Lemma d57_b2 : forall regs0 R8 M0 M7,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DI M0 M7 (X4zg ds flush) -> HREGS R8 -> KEEP regs0 R8 ->
  rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R8 (Defl6w_4.pend3_pc (X4zg ds flush)) M7 M0
    (if negb (ds_pending (X4zg ds flush) =? 0) then (set_last_flush (X4zg ds flush) (-1), Z_OK) else AFTER4).
Proof.
  intros regs0 R8 M0 M7 HS0 HG3 E57 HDI7 HRG8 HK8 HR0.
  unfold Defl6w_4.pend3_pc.
  destruct (Z.eqb_spec (ds_pending (X4zg ds flush)) 0) as [Hq|Hq]; cbn [negb].
  - assert (E4 : X4zg ds flush = X4g ds flush)
      by (unfold X4g; rewrite E57, (proj2 (Z.eqb_neq 57 42) ltac:(lia)), Z.eqb_refl; reflexivity).
    assert (HG4 : G4h ds flush)
      by (split; [split; [exact HG3 | intros E; rewrite E57 in E; discriminate E] | intros _; exact Hq]).
    exact (reach_bc74 regs0 R8 M0 M7 (X4zg ds flush) HS0 HG4 HDI7 E4 HRG8 HK8 HR0).
  - exact (reach_x64 regs0 R8 M0 M7 (X4zg ds flush) HDI7 HRG8 HK8).
Qed.

Lemma d57_after : ds_status ds = 57 ->
  AFTER3 = if negb (ds_pending (X4zg ds flush) =? 0) then (set_last_flush (X4zg ds flush) (-1), Z_OK) else AFTER4.
Proof.
  intros E57. unfold AFTER3. rewrite E57.
  rewrite (proj2 (Z.eqb_neq 57 42) ltac:(lia)), Z.eqb_refl, !Bool.andb_false_l, Bool.andb_true_l. cbv iota. reflexivity.
Qed.

Lemma reach_d57 : forall regs0 R M0 M,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DI M0 M (X3 ds flush) ->
  HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0x150)) : word) M M0 AFTER3.
Proof.
  intros regs0 R M0 M HS HG3 E57 HDI HRG HK P13 P10 P11 HR0.
  rewrite (d57_after E57).
  destruct (d57_front regs0 R M0 M HS HG3 E57 HDI HRG HK P13 P10) as (R6 & M6 & Hms6 & HDI6 & HRG6 & E10 & E1 & HK6).
  destruct (d57_b1 regs0 R6 M0 M6 HS HG3 E57 HDI6 HRG6 E10 E1 HK6) as (R8 & M7 & Hms8 & HDI7 & HRG8 & HK8).
  pose proof (d57_b2 regs0 R8 M0 M7 HS HG3 E57 HDI7 HRG8 HK8 HR0) as H.
  pose proof (msteps_trans _ _ _ _ Hms6 Hms8) as Hms. reach_step Hms.
Qed.

Lemma reach_dispatch : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G3 ds flush ->
  DI M0 M X -> X = X3 ds flush ->
  HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0x150)) : word) M M0 AFTER3.
Proof.
  intros regs0 R M0 M X HS HG3 HDI EX HRG HK P13 P10 P11 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct Hlive as (Hf & Hstat & Hao & Hai & Haif & H666 & H42 & Hlv & Hsg & Hwb & Hwrap & Hpd & Hni & Had).
  pose proof (X1_keeps ds flush) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
  destruct Hstat as [Hstat|E57]; [| exact (reach_d57 regs0 R M0 M HS0 HG3 E57 HDI HRG HK P13 P10 P11 HR0)].
  unfold AFTER3.
  destruct Hstat as [E42|[E113|E666]]; rewrite E42 || rewrite E113 || rewrite E666;
    rewrite ?E42, ?E113, ?E666 in P13; cbn [Z.eqb Pos.eqb andb].
  - (* [comment removed for export] *)
    destruct (proj1 H42 E42) as (Hw01 & Hss).
    (* finding 4: pending may be nonzero on entry; past the entry flush X3 keeps these fields and has none *)
    pose proof (X3_keeps ds flush) as (_ & K3w & K3ss & K3wb & K3lv & K3sg & _ & K3ad & _).
    assert (P3 : ds_pending (X3 ds flush) = 0) by exact (pend_X3 _ ds flush HG3 (fun Hq => proj1 (Hf2 Hq))).
    destruct (Z.eqb_spec (ds_wrap ds) 0) as [W0|W0]; cbn [negb andb].
    { (* E16 (       ): a raw stream: +0x154 -> +0x178 -> +0x540 (status := 113) -> +0xe5c, no header *)
      destruct (d42_blk R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & Hfr1).
      assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
      destruct (w0_blk R1 M0 M (X3 ds flush) HDI HRG1 ltac:(rewrite K3w; exact W0)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hfr2).
      assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
      assert (E4 : set_status (X3 ds flush) 113 = X4g ds flush) by (unfold X4g; rewrite E42, W0; reflexivity).
      assert (HG4 : G4h ds flush)
        by (split; [split; [exact HG3 | intros _ Hc; exfalso; exact (Hc W0)] | intros E; rewrite E42 in E; discriminate E]).
      pose proof (reach_bc74 regs0 R2 M0 M2 (set_status (X3 ds flush) 113) HS0 HG4 HDI2 E4 HRG2 HK2 HR0).
      pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12. reach_step Hms12. }
    assert (Hw1 : ds_wrap ds = 1) by (destruct Hw01 as [E|E]; [contradiction | exact E]).
    destruct (proj1 Hh HG3 E42 W0) as (Hpbl & Hfp & Hp4 & Hs4).
    destruct (d42_blk R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
    (* E9d: the zlib header for any window size, level and strategy, and a preset dictionary's adler after it *)
    destruct (hdr_blk_w R1 M0 M (X3 ds flush) HDI HRG1
                ltac:(rewrite K3w; exact Hw1) ltac:(rewrite K3wb; exact Hwb) ltac:(rewrite K3sg; exact Hsg)
                ltac:(rewrite K3lv; exact Hlv) ltac:(rewrite K3ss; exact Hss) ltac:(rewrite P3; lia)
                ltac:(pose proof (pending_le_tfb (hdr_stg (X3 ds flush))); destruct Hfp as (_ & Hfp1 & _); lia)
                ltac:(rewrite K3ad; exact Had))
      as (R6 & M6 & Hms2 & HDI6 & HRG6 & E10 & E1 & Hfr6).
    assert (HK6 : KEEP regs0 R6) by keep_via HK1 Hfr6.
    destruct (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R6 M0 M6 (hdr_stg (X3 ds flush)) ((waddr! (AddrU.f_deflate + 0x250)) : word) HDI6 E10 (proj1 (proj2 HRG6)) E1
                ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6 _ Hfp)) as (R7 & M7 & Hms7 & HDI7 & F2 & F1 & Hfr7).
    assert (HRG7 : HREGS R7) by hregs_via HRG6 Hfr7.
    assert (HK7 : KEEP regs0 R7) by keep_via HK6 Hfr7.
    change (flush_pending (hdr_stg (X3 ds flush))) with (X4hg ds flush) in HDI7.
    destruct (fpret2_blk R7 M0 M7 (X4hg ds flush) HDI7 HRG7 Hp4 Hs4) as (R8 & Hms8 & HRG8 & G8 & Hfr8).
    assert (HK8 : KEEP regs0 R8) by keep_via HK7 Hfr8.
    unfold pend_pc in Hms8.
    pose proof (msteps_trans _ _ _ _ Hms1 (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms7 Hms8))) as Hms18.
    destruct (Z.eqb_spec (ds_pending (X4hg ds flush)) 0) as [Hq|Hq]; cbn [negb].
    + destruct (G8 Hq) as (G10 & G13).
      destruct (g_blk R8 M7 HRG8 G13) as (R9 & Hms9 & HRG9 & Hfr9).
      assert (HK9 : KEEP regs0 R9) by keep_via HK8 Hfr9.
      assert (E4 : X4hg ds flush = X4g ds flush)
        by (unfold X4g; rewrite E42; cbn [Z.eqb Pos.eqb]; rewrite (proj2 (Z.eqb_neq _ _) W0); reflexivity).
      assert (HG4 : G4h ds flush)
        by (split; [split; [exact HG3 | intros _ _; exact Hq] | intros E; rewrite E42 in E; discriminate E]).
      pose proof (reach_bc74 regs0 R9 M0 M7 (X4hg ds flush) HS0 HG4 HDI7 E4 HRG9 HK9 HR0).
      pose proof (msteps_trans _ _ _ _ Hms18 Hms9) as Hms19. reach_step Hms19.
    + pose proof (reach_x64 regs0 R8 M0 M7 (X4hg ds flush) HDI7 HRG8 HK8). reach_step Hms18.
  - (* [comment removed for export] *)
    destruct (d113_blk R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & A11 & A13 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    destruct (g_blk R1 M HRG1 A13) as (R2 & Hms2 & HRG2 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
    assert (E4 : X3 ds flush = X4g ds flush) by (unfold X4g; rewrite E113; cbn [Z.eqb Pos.eqb]; reflexivity).
    assert (HG4 : G4h ds flush)
      by (split; [split; [exact HG3 | intros E; rewrite E113 in E; discriminate E] | intros E; rewrite E113 in E; discriminate E]).
    pose proof (reach_bc74 regs0 R2 M0 M (X3 ds flush) HS0 HG4 HDI E4 HRG2 HK2 HR0).
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12. reach_step Hms12.
  - (* [comment removed for export] *)
    destruct (d666_blk R M0 M (X3 ds flush) HDI HRG P13 P10 (Hai3 E666)) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P11 in A11.
    assert (E4 : X3 ds flush = X4g ds flush) by (unfold X4g; rewrite E666; cbn [Z.eqb Pos.eqb]; reflexivity).
    assert (HG4 : G4h ds flush)
      by (split; [split; [exact HG3 | intros E; rewrite E666 in E; discriminate E] | intros E; rewrite E666 in E; discriminate E]).
    pose proof (reach_b84 regs0 R1 M0 M (X3 ds flush) HS0 HG4 HDI E4 ltac:(rewrite <- E4; exact (Hai3 E666)) HRG1 HK1 A10 A11 HR0). reach_step Hms1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition FRONT : deflate_state * Z :=
  if negb (ds_pending ds =? 0) && (cs_avail_out (ds_strm (X2 ds flush)) =? 0) then (set_last_flush (X2 ds flush) (-1), Z_OK)
  else if rank_err ds flush then err_return (X1 ds flush) Z_BUF_ERROR
  else AFTER3.

Lemma live_core_front : live_coreh ds flush = FRONT.
Proof. reflexivity. Qed.

Lemma reach_front : forall regs0 R M1,
  dsafe6uhm SSAFE ds flush -> (rank_err ds flush = true -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrU.d_lit_zerr_buffer_error) ->
  DI M1 M1 ds -> rom_clear M1 AddrU.img_lo AddrU.a___init_ssp_1 ->
  getr R 8 = zw S -> getr R 2 = zw SP -> getr R 10 = zw strm -> getr R 11 = zw flush -> getr R 13 = zw (ds_status ds) ->
  KEEP regs0 R -> REACH regs0 R ((waddr! (AddrU.f_deflate + 0x84)) : word) M1 M1 FRONT.
Proof.
  intros regs0 R M1 [HS Hlf] HMSG' HDI HR1 P8 P2 P10 P11 P13 HK. pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  clear Hh Hai4 Hlk4 Hst4 Hlv4 Hsg4 Hai3 Hw3 Hw3' Hblk Htl.
  pose proof Hlive as (Hf & Hstat & Hao & Hai & Hf666 & H666 & H42 & _ & _ & _ & _ & Hpd & Hni & _). clear Hlive.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hst31 : 0 <= ds_status ds < 2 ^ 31) by (destruct Hstat as [[E|[E|E]]|E]; rewrite E; lia).
  destruct (prob_blkh R M1 M1 ds HDI P8 P2 P10 P11 P13 Hf
              ltac:(intros En4 E666; exact (En4 (Hf666 E666))) Hst31 Hai Hao ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros UZ; destruct (dfh_I _ _ _ _ _ _ _ _ _ HF) as [UI|UI]; [exact UI | exfalso; exact (UZ UI)]) ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A13 & A10 & A11 & A14 & A12 & A1 & Hfr2).
  assert (HK2 : KEEP regs0 R2) by keep_via HK Hfr2.
  change (set_last_flush ds flush) with (X1 ds flush) in HDI2.
  pose proof (X1_keeps ds flush) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
  unfold prob_pc in Hms2.
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hq0|Hq0].
  - destruct (rank_err ds flush) eqn:Hrk.
    { (* the RANK test's Z_BUF_ERROR return *)
      pose proof Hrk as Hrk0.
      unfold rank_err in Hrk. rewrite (proj2 (Z.eqb_eq _ _) Hq0) in Hrk. cbn [andb] in Hrk.
      apply andb_prop in Hrk as [Hrk Hf4b]. apply andb_prop in Hrk as [Ha0b Hrkb].
      apply Z.eqb_eq in Ha0b. apply Z.leb_le in Hrkb. apply negb_true_iff in Hf4b. apply Z.eqb_neq in Hf4b.
      assert (HR2 : rom_clear M2 AddrU.img_lo AddrU.a___init_ssp_1) by (apply (img_DI M1 M2 (X1 ds flush) _ _ HDI2 HR1); lia).
      rewrite Ha0b in A14.
      destruct (rerr_blk R2 M1 M2 (X1 ds flush) HDI2 HRG2 A14 A12 A11 Hf Hf4b Hlf Hrkb HR2 (HMSG' eq_refl))
        as (R3 & M3 & Hms3 & HDI3 & HRG3 & B12 & Hfr3).
      assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
      replace FRONT with (err_return (X1 ds flush) Z_BUF_ERROR)
        by (unfold FRONT; rewrite (proj2 (Z.eqb_eq _ _) Hq0), Hrk0; cbn [negb andb]; reflexivity).
      exists R3, M3. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      unfold err_return. cbn [fst snd].
      split; [exact HDI3|]. split; [exact HK3|]. split; [exact B12 | exact (proj1 (proj2 HRG3))]. }
    assert (HRK : cs_avail_in (ds_strm ds) = 0 -> flush <> 4 -> RANK (ds_last_flush ds) < RANK flush).
    { intros Ha0 Hf4. unfold rank_err in Hrk.
      rewrite (proj2 (Z.eqb_eq _ _) Hq0), (proj2 (Z.eqb_eq _ _) Ha0), (proj2 (Z.eqb_neq _ _) Hf4) in Hrk.
      cbn [andb negb] in Hrk. rewrite andb_true_r in Hrk. apply Z.leb_gt in Hrk. exact Hrk. }
    destruct (pend0h_blk R2 M2 ds HRG2 A14 A12 A11 Hf Hai Hlf HRK) as (R3 & Hms3 & HRG3 & B10 & B11 & B13 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3. rewrite A10 in B10. rewrite A11 in B11. rewrite A13 in B13.
    assert (EX3 : X1 ds flush = X3 ds flush) by (unfold X3; rewrite (proj2 (Z.eqb_eq _ _) Hq0); reflexivity).
    assert (HG3 : G3 ds flush) by (intros P; exfalso; exact (P Hq0)).
    pose proof (reach_dispatch regs0 R3 M1 M2 (X1 ds flush) HS0 HG3 HDI2 EX3 HRG3 HK3 B13 B10 B11 HR1) as H.
    replace FRONT with AFTER3 by (unfold FRONT; rewrite (proj2 (Z.eqb_eq _ _) Hq0), Hrk; cbn [negb andb]; reflexivity).
    pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms. reach_step Hms.
  - (* [comment removed for export] *)
    destruct (Hf2 Hq0) as (Hfp & Hav2 & Hst2 & Est2 & Eai2).
    destruct (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R2 M1 M2 (X1 ds flush) ((waddr! (AddrU.f_deflate + 0x110)) : word) HDI2 A10 (proj1 (proj2 HRG2)) (A1 Hq0)
                ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6 _ Hfp)) as (R3 & M3 & Hms3 & HDI3 & C2 & C1 & Hfr3).
    assert (HRG3 : HREGS R3) by hregs_via HRG2 Hfr3.
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
    change (flush_pending (X1 ds flush)) with (X2 ds flush) in HDI3.
    destruct (fpret_blk R3 M1 M3 (X2 ds flush) HDI3 HRG3 ltac:(lia) Hst2) as (R4 & Hms4 & HRG4 & D4 & Hfr4).
    assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
    unfold Defl6_2_free.avail_pc in Hms4.
    pose proof (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms3 Hms4)) as Hms.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm (X2 ds flush))) 0) as [Hz|Hnz].
    + pose proof (reach_x64 regs0 R4 M1 M3 (X2 ds flush) HDI3 HRG4 HK4) as H.
      replace FRONT with (set_last_flush (X2 ds flush) (-1), Z_OK)
        by (unfold FRONT; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite (proj2 (Z.eqb_eq _ _) Hz); cbn [negb andb]; reflexivity).
      reach_step Hms.
    + destruct (D4 Hnz) as (D10 & D11 & D13). rewrite Est2 in D13.
      assert (EX3 : X2 ds flush = X3 ds flush) by (unfold X3; rewrite (proj2 (Z.eqb_neq _ _) Hq0); reflexivity).
      assert (HG3 : G3 ds flush) by (intros _; rewrite <- EX3; exact Hnz).
      pose proof (reach_dispatch regs0 R4 M1 M3 (X2 ds flush) HS0 HG3 HDI3 EX3 HRG4 HK4 D13 D10 D11 HR1) as H.
      replace FRONT with AFTER3
        by (unfold FRONT, rank_err; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite (proj2 (Z.eqb_neq _ _) Hnz); cbn [negb andb]; reflexivity).
      reach_step Hms.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma DI_fin : forall m1 m X, DI m1 m X -> agree_out [(sp - 64, 64)] mem m1 ->
  ZR6u m S p zp X /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6u m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof.
  intros m1 m X (HB & HR & HS3) Hag1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo, DEFL_K6u. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold DeflKit6u.GDo, ZRFo, DEFL_K6u, DEFL_FR6u, ds6u_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6u, ds6u_windowA, ds6u_prevA, ds6u_headA, ds6u_arrays. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

Lemma bvneq' : forall (r k : reg) (z : Z), (bv_unsigned r =? bv_unsigned k) = false -> bv_unsigned k = z -> bv_unsigned r <> z.
Proof. intros r k z H <-. apply Z.eqb_neq. exact H. Qed.

Local Ltac bvlits :=
  repeat match goal with H : (_ || _)%bool = false |- _ => apply Bool.orb_false_elim in H; destruct H end;
  repeat match goal with H : (bv_unsigned ?r =? bv_unsigned ?k) = false |- _ =>
    let z := eval vm_compute in (bv_unsigned k) in pose proof (bvneq' r k z H eq_refl); clear H end.

Lemma reg_frame_fin : forall (R4 R3 regs : bvmap 5 word),
  getr R4 2 = getr regs 2 ->
  (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21]%bv = true -> getr R4 r = getr regs r) ->
  (forall r : reg, reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21]%bv = false -> getr R4 r = getr R3 r) ->
  KEEP regs R3 ->
  forall r : reg, reg_in r LZ_CLOB = false -> getr R4 r = getr regs r.
(* zlib 1.4 (                 ; as D6U/Defl6u_5.reg_frame_fin,       's 1.4 text): deflate()'s 64-byte frame does not
   save s6, so x22 leaves the epilogue's list and comes from KEEP (its eighth conjunct) *)
Proof.
  intros R4 R3 regs H2 Hrest Hfr (K3 & K4 & K23 & K24 & K25 & K26 & K27 & K22) r Hr.
  pose proof (u5_range r) as Ur.
  destruct (reg_in r [1; 8; 9; 18; 19; 20; 21]%bv) eqn:E1; [exact (Hrest r E1)|].
  destruct (bv_eqb r 2) eqn:E2.
  { assert (Er : r = 2%bv) by (apply bv_eq; unfold bv_eqb in E2; apply Z.eqb_eq in E2; exact E2). subst r. exact H2. }
  destruct (bv_eqb r 10) eqn:E10.
  { exfalso. assert (Er : r = 10%bv) by (apply bv_eq; unfold bv_eqb in E10; apply Z.eqb_eq in E10; exact E10). subst r. discriminate Hr. }
  assert (E3 : reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21]%bv = false).
  { cbn [reg_in] in E1 |- *. rewrite E2, E10. apply Bool.orb_false_elim in E1 as [E1a E1b]. rewrite E1a. cbn [orb]. exact E1b. }
  rewrite (Hfr r E3).
  destruct (bv_eqb r 0) eqn:E0.
  { assert (Er : r = 0%bv) by (apply bv_eq; unfold bv_eqb in E0; apply Z.eqb_eq in E0; exact E0). subst r. reflexivity. }
  destruct (bv_eqb r 22) eqn:E22.
  { assert (Er : r = 22%bv) by (apply bv_eq; unfold bv_eqb in E22; apply Z.eqb_eq in E22; exact E22). subst r. exact K22. }
  destruct (bv_eqb r 3) eqn:E3'.
  { assert (Er : r = 3%bv) by (apply bv_eq; unfold bv_eqb in E3'; apply Z.eqb_eq in E3'; exact E3'). subst r. exact K3. }
  destruct (bv_eqb r 4) eqn:E4'.
  { assert (Er : r = 4%bv) by (apply bv_eq; unfold bv_eqb in E4'; apply Z.eqb_eq in E4'; exact E4'). subst r. exact K4. }
  destruct (bv_eqb r 23) eqn:E23.
  { assert (Er : r = 23%bv) by (apply bv_eq; unfold bv_eqb in E23; apply Z.eqb_eq in E23; exact E23). subst r. exact K23. }
  destruct (bv_eqb r 24) eqn:E24.
  { assert (Er : r = 24%bv) by (apply bv_eq; unfold bv_eqb in E24; apply Z.eqb_eq in E24; exact E24). subst r. exact K24. }
  destruct (bv_eqb r 25) eqn:E25.
  { assert (Er : r = 25%bv) by (apply bv_eq; unfold bv_eqb in E25; apply Z.eqb_eq in E25; exact E25). subst r. exact K25. }
  destruct (bv_eqb r 26) eqn:E26.
  { assert (Er : r = 26%bv) by (apply bv_eq; unfold bv_eqb in E26; apply Z.eqb_eq in E26; exact E26). subst r. exact K26. }
  destruct (bv_eqb r 27) eqn:E27.
  { assert (Er : r = 27%bv) by (apply bv_eq; unfold bv_eqb in E27; apply Z.eqb_eq in E27; exact E27). subst r. exact K27. }
  exfalso. unfold LZ_CLOB in Hr. cbn [reg_in] in Hr, E1, E3. unfold bv_eqb in *.
  bvlits. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem deflate_run : forall regs,
  dsafe6uhm SSAFE ds flush -> (rank_err ds flush = true -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrU.d_lit_zerr_buffer_error) ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst (deflate_core ds flush))
    /\ getr R 10 = zw (snd (deflate_core ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core ds flush))))))) mem m'
    /\ rod6u m' /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core ds flush))
    /\ getr R 1 = ra.
Proof.
  intros regs HSU HMSG' P10 P11 P2 P1. pose proof HSU as [HS Hlf].
  rewrite (core_liveh SSAFE ds flush HS), live_core_front.
  pose proof HS as (Hlive & _). pose proof Hlive as (_ & Hstat & _).
  assert (PRO : exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x84)) : word) M s6u_rom)
    /\ DI M M ds /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.Defl6u_E8M.FXG.Walk.FRM M regs /\ rom_clear M AddrU.img_lo AddrU.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M).
  { destruct Hstat as [Hst|E57]; [exact (pro_a regs Hst P10 P11 P2 P1) | exact (pro_a57 regs E57 P10 P11 P2 P1)]. }
  destruct PRO as (R1 & M1 & Hms1 & HDI1 & HFRM & HR1 & A8 & A2 & A10 & A11 & A13 & A12 & A1 & Hfr1 & Hag1).
  assert (HK1 : KEEP regs R1) by (unfold KEEP; repeat split; apply Hfr1; reflexivity).
  destruct (reach_front regs R1 M1 HSU HMSG' HDI1 HR1 A8 A2 A10 A11 A13 HK1) as (R' & M' & Hms & HDI' & HK' & B12 & B2).
  revert HDI' B12. generalize FRONT. intros [X code] HDI' B12. cbn [fst snd] in HDI', B12 |- *.
  destruct (epi_blk R' regs M1 M' X HDI' (FRM_keep M1 M' X regs HDI' HFRM) P1 B2)
    as (R9 & Hms9 & C2 & C10 & Hrest & Hfr9).
  destruct (DI_fin M1 M' X HDI' Hag1) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
  exists R9, M'. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms | exact Hms9]|].
  split; [exact HZ|]. split; [rewrite C10; exact B12|]. split; [exact C2|].
  split; [apply (reg_frame_fin R9 R' regs); [rewrite C2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK']|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|].
  split; [exact Hk | rewrite Hrest by reflexivity; exact P1].
Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* deflate() for every level / strategy: one lz contract per block function (frame inside deflate's callee area;
   lz_arm6u_slow / _huff / _rle turn deflate_slow_run6u / deflate_huff_run6u / deflate_rle_run6u into these), and
   SAFE = DWF /\ dsafe6uh over strat_safe, which asks each block function's SAFE of the state it is called on. *)
Theorem deflate_run6u_okh :
  forall (ROM : (word -> option byte) -> Prop) (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop),
    memcpy_run6u -> tr_flush_bits_run6u -> adler32_null_run6u ->
    lz_arm6u ROM AddrU.f_deflate_stored deflate_stored STS ->
    lz_arm6u ROM AddrU.f_deflate_fast deflate_fast FAS ->
    lz_arm6u ROM AddrU.f_deflate_slow deflate_slow SLS ->
    lz_arm6u ROM AddrU.f_deflate_huff deflate_huff HUS ->
    lz_arm6u ROM AddrU.f_deflate_rle deflate_rle RLS ->
    rom_local6u ROM ->
    memset_run6u -> tr_stored_block_run6u -> tr_align_run6u ->
    deflate_run6u ROM (fun ds f => DWF ds /\ dsafe6uh (strat_safe STS FAS SLS HUS RLS) ds f).
Proof.
  intros ROM STS FAS SLS HUS RLS MEMCPY TFBITS ADLN AST AFA ASL AHU ARL HRL MEMSET TSB TALIGN.
  unfold deflate_run6u.
  intros mem S p zp ds flush ra sp regs HL HROMC HP HI Hret HZR HROM [HWF HSAFE] P10 P11 P2 P1.
  assert (Hfl : 0 <= flush <= 5) by (destruct HSAFE as [((Hf & _) & _) _]; lia).
  assert (HK6 : 0 <= DEFL_FR6u <= DEFL_K6u) by (unfold DEFL_K6u, DEFL_FR6u; lia).
  destruct (deflate_run ROM mem S p zp ds flush ra sp
              {| dfh_K := {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF; dsh_rom := HROM;
                            dsh_roml := HRL; dsh_K := HK6 |};
                 dfh_P := HP; dfh_I := HI; dfh_img := HROMC |}
              MEMCPY TFBITS ADLN STS FAS SLS HUS RLS AST AFA ASL AHU ARL MEMSET TSB TALIGN regs
              (conj (proj1 HSAFE) (proj1 (proj2 HSAFE)))
              ltac:(intros E; rewrite (proj2 (proj2 HSAFE)) in E; discriminate E) P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
  exists R, m'. unfold A6U_DEFLATE. replace (zw AddrU.f_deflate) with ((waddr! AddrU.f_deflate) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
Qed.

(* deflate_run6u with one more premise on the stream's message pointers: index MSG_ERR(Z_BUF_ERROR) = 7 is
   z_errmsg[7] ("buffer error"), the pointer deflate's ERR_RETURN(strm, Z_BUF_ERROR) stores *)
Definition deflate_run6um (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  forall (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word),
    ZRH6u DEFL_K6u mem S sp p zp ds -> rom_clear mem AddrU.img_lo AddrU.a___init_ssp_1 -> DPTRS6u S p zp ->
    0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0 ->
    zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrU.d_lit_zerr_buffer_error ->
    ret_ok ra -> ZR6u mem S p zp ds -> ROM mem -> SAFE ds flush ->
    getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps s6u_segs (mkst regs (zw A6U_DEFLATE) mem s6u_rom) (mkst R ra m' s6u_rom)
      /\ ZR6u m' S p zp (fst (deflate_core ds flush))
      /\ getr R 10 = zw (snd (deflate_core ds flush))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core ds flush))))))) mem m'
      /\ rod6u m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (deflate_core ds flush))
      /\ getr R 1 = ra.

(* the whole of E8a / E8b: every flush 0..5, with or without input, including the RANK test's Z_BUF_ERROR return *)
Theorem deflate_run6u_okhm :
  forall (ROM : (word -> option byte) -> Prop) (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop),
    memcpy_run6u -> tr_flush_bits_run6u -> adler32_null_run6u ->
    lz_arm6u ROM AddrU.f_deflate_stored deflate_stored STS ->
    lz_arm6u ROM AddrU.f_deflate_fast deflate_fast FAS ->
    lz_arm6u ROM AddrU.f_deflate_slow deflate_slow SLS ->
    lz_arm6u ROM AddrU.f_deflate_huff deflate_huff HUS ->
    lz_arm6u ROM AddrU.f_deflate_rle deflate_rle RLS ->
    rom_local6u ROM ->
    memset_run6u -> tr_stored_block_run6u -> tr_align_run6u ->
    deflate_run6um ROM (fun ds f => DWF ds /\ dsafe6uhm (strat_safe STS FAS SLS HUS RLS) ds f).
Proof.
  intros ROM STS FAS SLS HUS RLS MEMCPY TFBITS ADLN AST AFA ASL AHU ARL HRL MEMSET TSB TALIGN.
  unfold deflate_run6um.
  intros mem S p zp ds flush ra sp regs HL HROMC HP HI HMSG Hret HZR HROM [HWF HSAFE] P10 P11 P2 P1.
  assert (Hfl : 0 <= flush <= 5) by (destruct HSAFE as [((Hf & _) & _) _]; lia).
  assert (HK6 : 0 <= DEFL_FR6u <= DEFL_K6u) by (unfold DEFL_K6u, DEFL_FR6u; lia).
  destruct (deflate_run ROM mem S p zp ds flush ra sp
              {| dfh_K := {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF; dsh_rom := HROM;
                            dsh_roml := HRL; dsh_K := HK6 |};
                 dfh_P := HP; dfh_I := HI; dfh_img := HROMC |}
              MEMCPY TFBITS ADLN STS FAS SLS HUS RLS AST AFA ASL AHU ARL MEMSET TSB TALIGN regs HSAFE (fun _ => HMSG) P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
  exists R, m'. unfold A6U_DEFLATE. replace (zw AddrU.f_deflate) with ((waddr! AddrU.f_deflate) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
Qed.
End FXG.
