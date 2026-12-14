(*         (ZD2_U, DFACTS6x's RANK / FINISH-with-input calls,           ;           items (d) / (e),             's F0b
   finding       ): deflate() on the dsl ubsan image (D6U) at the two call classes SAFEG6x and        's SAFEE leave:
   - (d) the RANK test's return (pending 0, no input, RANK flush <= RANK last_flush, flush <> Z_FINISH) at any status
     but FINISH_STATE: + 0x88 .. + 0x150 (Defl6u_E8.prob_blkh), Defl6u_E8.rerr_blk (ERR_RETURN(Z_BUF_ERROR));
   - (e) FINISH_STATE with input and flush = Z_FINISH: the front (flush_pending when pending <> 0, and its Z_OK return
     if that fills the output), then + 0x164's test and ERR_RETURN(Z_BUF_ERROR) (finin_blk, the + 0x134 code).
   The prologue is        's DeflEarly6u.pro_e (every status), the epilogue Defl6u_1.epi_blk, the post
   Defl6u_E8M.DI_fin. The statement is        's deflate_run6uge (the message pointers) at SAFER. The kit preamble
   (abbreviations and tactics) is Defl6x_M's, copied. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require DeflEarly6u Defl6xApi TrSmall6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateHdr1 RefDeflateHdr2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Defl6u_E8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Defl6u_E8M Defl6x_0.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Defl6x_B.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflRank6u () := KReplay.lz_vm "#$1iI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3D6U8Callee6u<memcpy_run6u!sy`7TrApi6uCtr_flush_bits!t#f!tz+;rom_local6uI!wN=Z00I9!t>U2E18DSLayout7ds_ptrs!sp]Z!sp'z!sp+!uzV8ZlibSpec6zmodel<DeflateState=d!s3%_state00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!zBG1!u$g8GzHeader9gz_h!s0$!v%Y!x}+!uz$Blk!z'$5ZRH6u!{sb9Defl6uApi8DEFL_K6uC!xeY7RomRead9rom_clear!#36=Z02I!u,i7DPTRS6u00!#3=15Logic2or00C56Stdlib6ZArith6BinInt1Z2lt!ts@1C!{ib5zp_in!th9eq!x&Y!|#@;cs_avail_in!t't7ds_strm!v4c6zp_msg!tng6ZIface7MSG_ERR!syn>Z_STREAM_ERRO!t$o;Z_BUF!s}&8!s}U5Hoare6ret_okC!#3Vk4ZR6uC!zi73not!yct9ds_gzhead!|,83and!#>#bDefl6x_19gzx_cells!#6&exApi;gzx_apart6uC;!sy^:DeflRank6u3FXG5SAFER!#<fV3D6S@DeflSlow6_1_free3DWF00!too9rank_case!s|o:finin!s}%!{vV8PropExec4getrK!#FGC1K!z/74True!#8@[:SymEx2Expr2zwC!#Bba6p_strm!#9-9x00I!vEV6CatSim6msteps!|jb6Segs6u8s6u_segs!w~amkst!#@Ui;A6U_DEFLATE!uXg7s6u_romC!#K[:3fs!#5sg9!#5s%Gz>!#F[&core_g!tH=snd!#MB;4bool00!zHZ9!{5%Tac6reg_inC!#4B^!#9X%_free7LZ_CLOBK!u/A2!u/Z6MemRel9!s7$_out!u/l4ZRFo!#Dx;6of_nat!wr<6length!#<4s:cs_out_rev!#>Hl5rod6uK!#T5B2!vzl3lzk!y#=list01I4!wA&9micromega:ZM!s1';!wV%!tS$!#J%3!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKi!~>?uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_soundK!#NF:1!#4<A1!t:A=!t:0C!yU<4find!#QC=e!#;Ji9DEFL_FR!#\ka;DeflEarly6u9dstat_any!#J#wstatus!t%t<FINISH_ST!#>LY!#O$98Z_!t$%!u$u!#Tn'out!yA<3pow!#9Atds_pending!#:Ewnext!#W<i!#UL&arr_le!#X7t8cs_inp!wH?opp!tEt=ds_last!#gj$!#<LY!#RU%h_M8rank_err!#=>Z!tk$6_M!#C?$fp_pre6!v1=mul!v1t>ds_lit_bufsize!u@h2X1!snj2!#X}78eq_ind_rK!#6|^!x5%u_13DFH01K!#8icKit6u3DKH!#iTX!tg:!#BJ=prod!sF/!#s<50C!#T\?;bv_unsigned!sPA5bv_eq!sJA4BvWf!wx86!wx%!z|g7!z|&:err_return!#Ywocore_rank!}><>pow_pos_nonneg!#VC7!#X;$!#j7<:pow!sf&!#GR?2!#E6E8!#D@H5!#E2D!t<G3!sJF7!t`I1!vY85False!#_=p<run_of_reachC!~Hi2DI!#7Q<sub!t5`:!~b&E8M4KEEP!#aDo!u|$!{J$!y%E7!#Sx;4andb!sD=negb!v>=eqbK!#5-@1!#;1tset!#>=,!#tG?3!#A|m4Z_OK!#;Wi3!xwpcore_finin!#Nx73and01!t@o4FINR!#8p77and_i!#PQ:or02!tVo;!{i%!uq$!#O%k?!#b5&run6uge".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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

(* ===== Defl6u_E8M's and Defl6x_0's names this file reuses ===== *)
Local Abbreviation REACH := (Defl6u_E8M.REACH ROM mem S p zp ds sp).
Local Abbreviation KEEP := Defl6u_E8M.KEEP.
Local Abbreviation KEEP_via := Defl6u_E8M.KEEP_via.
Local Abbreviation reach_x64 := (Defl6u_E8M.reach_x64 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fp_pre_of6 := (Defl6u_E8M.fp_pre_of6 ds).
Local Abbreviation DI_fin := (Defl6u_E8M.DI_fin ROM mem S p zp ds sp).
Local Abbreviation reg_frame_fin := Defl6u_E8M.reg_frame_fin.
Local Abbreviation pro_ax := (Defl6x_0.pro_ax ROM mem S p zp ds flush ra sp HF).

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.

Local Ltac reach_step Hms :=
  lazymatch goal with H : REACH _ _ _ _ _ _ |- REACH _ _ _ _ _ _ =>
    let R' := fresh "R" in let M' := fresh "M" in let Hms' := fresh "Hms" in
    destruct H as (R' & M' & Hms' & HD' & HK' & A12' & A2');
    exists R', M'; split; [eapply msteps_trans; [exact Hms | exact Hms'] | split; [exact HD' | split; [exact HK' | split; [exact A12' | exact A2']]]]
  end.

(* =====          the RANK test's return and FINISH_STATE with input ===== *)
Local Abbreviation DI_st_msg := (Defl6u_E8.DI_st_msg ROM mem S p zp ds flush ra sp HF).
Local Abbreviation pro_e := (DeflEarly6u.pro_e ROM mem S p zp ds flush ra sp flush HF).

(** + 0x154 at FINISH_STATE with input: + 0x164's test, then the + 0x134 code: ERR_RETURN(strm, Z_BUF_ERROR)
    (strm->msg := z_errmsg[7], a2 := -5), to the epilogue at + 0xf58 *)
Lemma finin_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 13 = zw 666 -> getr regs 10 = zw strm ->
  0 < cs_avail_in (ds_strm X) < 2 ^ 31 ->
  rom_clear m AddrU.img_lo AddrU.a___init_ssp_1 -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrU.d_lit_zerr_buffer_error ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom)
      (mkst R ((waddr! (AddrU.f_deflate + 0xf28)) : word) M s6u_rom)
    /\ DI m1 M (set_strm X (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR)))
    /\ HREGS R /\ getr R 12 = zw Z_BUF_ERROR
    /\ (forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P13 P10 Hai HR0 HMSG. open_di HDI. open_hregs HRG.
  pose proof (Defl6u_E8.got_errmsg_cell m HR0) as CG. pose proof (Defl6u_E8.errmsg7_cell m HR0) as CE.
  (* the symex reads at a literal address: fold the table sum *)
  let a' := eval vm_compute in (AddrU.d_z_errmsg + 56) in
  change (cell s6u_segs m (0 + a') 8 AddrU.d_lit_zerr_buffer_error) in CE.
  zs_cell Zs (@zsl_avail_in) C8.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (13, ELit 666)] 24%nat
    [false; false; false; true]
    [RVal (EVar 36%nat); RVal (ELit AddrU.d_z_errmsg); RVal (ELit AddrU.d_lit_zerr_buffer_error)]
    [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
  lazymatch type of Hms with
  | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
      pose proof (DI_st_msg m1 M0 X (MSG_ERR Z_BUF_ERROR) a HDI ltac:(lia)) as HD1
  end.
  rewrite HMSG in HD1.
  ex2. split; [exact Hms|]. split; [exact HD1|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(** + 0x88 .. + 0xf58 at the RANK test's return: pending 0 (prob_blkh to + 0x150), then rerr_blk *)
Lemma reach_rank : forall regs0 R M1,
  0 <= flush <= 5 -> flush <> 4 -> ds_status ds <> 666 -> 0 <= ds_status ds < 2 ^ 31 ->
  0 < cs_avail_out (ds_strm ds) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 -> 0 <= ds_pending ds < 2 ^ 63 ->
  cs_next_in (ds_strm ds) = 0 -> 0 <= arr_len (cs_input (ds_strm ds)) -> - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 -> rank_err ds flush = true ->
  zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrU.d_lit_zerr_buffer_error ->
  DI M1 M1 ds -> rom_clear M1 AddrU.img_lo AddrU.a___init_ssp_1 ->
  getr R 8 = zw S -> getr R 2 = zw SP -> getr R 10 = zw strm -> getr R 11 = zw flush -> getr R 13 = zw (ds_status ds) ->
  KEEP regs0 R -> REACH regs0 R ((waddr! (AddrU.f_deflate + 0x84)) : word) M1 M1 (err_return (X1 ds flush) Z_BUF_ERROR).
Proof.
  intros regs0 R M1 Hf Hf4 N666 Hst31 Hao Hai Hpd Hni Hil Hlf Hrk HMSG HDI HR1 P8 P2 P10 P11 P13 HK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & HIN).
  destruct (prob_blkh R M1 M1 ds HDI P8 P2 P10 P11 P13 Hf ltac:(intros _; exact N666) Hst31 Hai Hao ltac:(lia)
              ltac:(lia) ltac:(lia)
              ltac:(intros UZ; destruct (dfh_I _ _ _ _ _ _ _ _ _ HF) as [UI|UI]; [exact UI | exfalso; exact (UZ UI)])
              ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A13 & A10 & A11 & A14 & A12 & A1 & Hfr2).
  assert (HK2 : KEEP regs0 R2) by keep_via HK Hfr2.
  change (set_last_flush ds flush) with (X1 ds flush) in HDI2.
  unfold prob_pc in Hms2.
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hq0|Hq0].
  2: { exfalso. unfold rank_err in Hrk. rewrite (proj2 (Z.eqb_neq _ _) Hq0) in Hrk. cbn [andb] in Hrk. discriminate Hrk. }
  pose proof Hrk as Hrk0.
  unfold rank_err in Hrk. rewrite (proj2 (Z.eqb_eq _ _) Hq0) in Hrk. cbn [andb] in Hrk.
  apply andb_prop in Hrk as [Hrk Hf4b]. apply andb_prop in Hrk as [Ha0b Hrkb].
  apply Z.eqb_eq in Ha0b. apply Z.leb_le in Hrkb. apply negb_true_iff in Hf4b. apply Z.eqb_neq in Hf4b.
  assert (HR2 : rom_clear M2 AddrU.img_lo AddrU.a___init_ssp_1) by (apply (img_DI M1 M2 (X1 ds flush) _ _ HDI2 HR1); lia).
  rewrite Ha0b in A14.
  destruct (rerr_blk R2 M1 M2 (X1 ds flush) HDI2 HRG2 A14 A12 A11 Hf Hf4b Hlf Hrkb HR2 HMSG)
    as (R3 & M3 & Hms3 & HDI3 & HRG3 & B12 & Hfr3).
  assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
  exists R3, M3. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  unfold err_return. cbn [fst snd].
  split; [exact HDI3|]. split; [exact HK3|]. split; [exact B12 | exact (proj1 (proj2 HRG3))].
Qed.

(** what FINISH_STATE with input returns: Z_OK when the pending flush fills the output, else Z_BUF_ERROR *)
Definition FINR : deflate_state * Z :=
  if negb (ds_pending ds =? 0) && (cs_avail_out (ds_strm (X2 ds flush)) =? 0) then (set_last_flush (X2 ds flush) (-1), Z_OK)
  else err_return (X3 ds flush) Z_BUF_ERROR.

(** + 0x88 .. + 0xf58 at FINISH_STATE with input and flush = Z_FINISH *)
Lemma reach_finin : forall regs0 R M1,
  flush = 4 -> ds_status ds = 666 ->
  0 < cs_avail_out (ds_strm ds) < 2 ^ 31 -> 0 < cs_avail_in (ds_strm ds) < 2 ^ 31 -> 0 <= ds_pending ds < 2 ^ 63 ->
  cs_next_in (ds_strm ds) = 0 -> 0 <= arr_len (cs_input (ds_strm ds)) -> - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 ->
  (ds_pending ds <> 0 ->
     fp_pre6 PBL (X1 ds flush)
     /\ 0 <= cs_avail_out (ds_strm (X2 ds flush)) < 2 ^ 31 /\ 0 <= ds_status (X2 ds flush) < 2 ^ 31
     /\ ds_status (X2 ds flush) = ds_status ds /\ cs_avail_in (ds_strm (X2 ds flush)) = cs_avail_in (ds_strm ds)) ->
  zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrU.d_lit_zerr_buffer_error ->
  DI M1 M1 ds -> rom_clear M1 AddrU.img_lo AddrU.a___init_ssp_1 ->
  getr R 8 = zw S -> getr R 2 = zw SP -> getr R 10 = zw strm -> getr R 11 = zw flush -> getr R 13 = zw (ds_status ds) ->
  KEEP regs0 R -> REACH regs0 R ((waddr! (AddrU.f_deflate + 0x84)) : word) M1 M1 FINR.
Proof.
  intros regs0 R M1 Hf4 Hst Hao Hai Hpd Hni Hil Hlf Hf2 HMSG HDI HR1 P8 P2 P10 P11 P13 HK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & HIN).
  destruct (prob_blkh R M1 M1 ds HDI P8 P2 P10 P11 P13 ltac:(lia) ltac:(intros E; exfalso; exact (E Hf4))
              ltac:(rewrite Hst; lia) ltac:(lia) Hao ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros UZ; destruct (dfh_I _ _ _ _ _ _ _ _ _ HF) as [UI|UI]; [exact UI | exfalso; exact (UZ UI)])
              ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A13 & A10 & A11 & A14 & A12 & A1 & Hfr2).
  assert (HK2 : KEEP regs0 R2) by keep_via HK Hfr2.
  change (set_last_flush ds flush) with (X1 ds flush) in HDI2.
  unfold prob_pc in Hms2.
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hq0|Hq0].
  - (* no pending output: the RANK test does not apply (input); + 0x154 *)
    destruct (pend0h_blk R2 M2 ds HRG2 A14 A12 A11 ltac:(lia) ltac:(lia) Hlf ltac:(intros Ha0; exfalso; lia))
      as (R3 & Hms3 & HRG3 & B10 & B11 & B13 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3. rewrite A10 in B10. rewrite A11 in B11. rewrite A13 in B13.
    assert (HR2 : rom_clear M2 AddrU.img_lo AddrU.a___init_ssp_1) by (apply (img_DI M1 M2 (X1 ds flush) _ _ HDI2 HR1); lia).
    destruct (finin_blk R3 M1 M2 (X1 ds flush) HDI2 HRG3 ltac:(rewrite B13, Hst; reflexivity) B10
                ltac:(change (cs_avail_in (ds_strm (X1 ds flush))) with (cs_avail_in (ds_strm ds)); lia) HR2 HMSG)
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & C12 & Hfr4).
    assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
    replace FINR with (err_return (X1 ds flush) Z_BUF_ERROR)
      by (unfold FINR, X3; rewrite (proj2 (Z.eqb_eq _ _) Hq0); reflexivity).
    exists R4, M4. split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    unfold err_return. cbn [fst snd].
    split; [exact HDI4|]. split; [exact HK4|]. split; [exact C12 | exact (proj1 (proj2 HRG4))].
  - (* pending output: flush_pending first *)
    destruct (Hf2 Hq0) as (Hfp & Hav2 & Hst2 & Est2 & Eai2).
    destruct (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R2 M1 M2 (X1 ds flush) ((waddr! (AddrU.f_deflate + 0x110)) : word)
                HDI2 A10 (proj1 (proj2 HRG2)) (A1 Hq0) ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6 _ Hfp))
      as (R3 & M3 & Hms3 & HDI3 & C2 & C1 & Hfr3).
    assert (HRG3 : HREGS R3) by hregs_via HRG2 Hfr3.
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
    change (flush_pending (X1 ds flush)) with (X2 ds flush) in HDI3.
    destruct (fpret_blk R3 M1 M3 (X2 ds flush) HDI3 HRG3 ltac:(lia) Hst2) as (R4 & Hms4 & HRG4 & D4 & Hfr4).
    assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
    unfold Defl6_2_free.avail_pc in Hms4.
    pose proof (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms3 Hms4)) as Hms.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm (X2 ds flush))) 0) as [Hz|Hnz].
    + pose proof (reach_x64 regs0 R4 M1 M3 (X2 ds flush) HDI3 HRG4 HK4) as H.
      replace FINR with (set_last_flush (X2 ds flush) (-1), Z_OK)
        by (unfold FINR; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite (proj2 (Z.eqb_eq _ _) Hz); cbn [negb andb]; reflexivity).
      reach_step Hms.
    + destruct (D4 Hnz) as (D10 & D11 & D13). rewrite Est2 in D13.
      assert (HR3 : rom_clear M3 AddrU.img_lo AddrU.a___init_ssp_1) by (apply (img_DI M1 M3 (X2 ds flush) _ _ HDI3 HR1); lia).
      destruct (finin_blk R4 M1 M3 (X2 ds flush) HDI3 HRG4 ltac:(rewrite D13, Hst; reflexivity) D10
                  ltac:(rewrite Eai2; lia) HR3 HMSG)
        as (R5 & M5 & Hms5 & HDI5 & HRG5 & C12 & Hfr5).
      assert (HK5 : KEEP regs0 R5) by keep_via HK4 Hfr5.
      replace FINR with (err_return (X2 ds flush) Z_BUF_ERROR)
        by (unfold FINR, X3; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite (proj2 (Z.eqb_neq _ _) Hnz); cbn [negb andb];
            reflexivity).
      exists R5, M5. split; [eapply msteps_trans; [exact Hms | exact Hms5]|].
      unfold err_return. cbn [fst snd].
      split; [exact HDI5|]. split; [exact HK5|]. split; [exact C12 | exact (proj1 (proj2 HRG5))].
Qed.

(** entry to return, through a REACH from + 0x88 (DeflEarly6u.early_run's BLK) *)
Lemma run_of_reach : forall regs (e : deflate_state * Z),
  DeflEarly6u.dstat_any (ds_status ds) -> 0 <= flush <= 5 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  (forall R1 M1, DI M1 M1 ds -> rom_clear M1 AddrU.img_lo AddrU.a___init_ssp_1 ->
     getr R1 8 = zw S -> getr R1 2 = zw SP -> getr R1 10 = zw strm -> getr R1 11 = zw flush ->
     getr R1 13 = zw (ds_status ds) -> KEEP regs R1 ->
     REACH regs R1 ((waddr! (AddrU.f_deflate + 0x84)) : word) M1 M1 e) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst e) /\ getr R 10 = zw (snd e) /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst e)))))) mem m'
    /\ rod6u m' /\ ROM m' /\ (forall x, mem x <> None -> m' x <> None) /\ lzk ds (fst e) /\ getr R 1 = ra.
Proof.
  intros regs [X rc] Hst Hf P10 P11 P2 P1 HRE. cbn [fst snd].
  destruct (pro_e regs Hst ltac:(lia) P10 P11 P2 P1)
    as (R1 & M1 & Hms1 & HDI1 & HFRM & HR1 & A8 & A2 & A10 & A11 & A13 & A12 & A1 & Hfr1 & Hag1).
  assert (HK1 : KEEP regs R1) by (unfold KEEP; repeat split; apply Hfr1; reflexivity).
  destruct (HRE R1 M1 HDI1 HR1 A8 A2 A10 A11 A13 HK1) as (R2 & M2 & Hms2 & HDI2 & HK2 & B12 & B2).
  cbn [fst snd] in HDI2, B12.
  destruct (epi_blk R2 regs M1 M2 X HDI2 (FRM_keep M1 M2 X regs HDI2 HFRM) P1 B2)
    as (R9 & Hms9 & C2 & C10 & Hrest & Hfr9).
  destruct (DI_fin M1 M2 X HDI2 Hag1) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
  exists R9, M2. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms9]|].
  split; [exact HZ|]. split; [rewrite C10; exact B12|]. split; [exact C2|].
  split; [apply (reg_frame_fin R9 R2 regs); [rewrite C2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK2]|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|].
  split; [exact Hk | rewrite Hrest by reflexivity; exact P1].
Qed.

End Walk.

(* ===================================================================== *)
(** ** The model at the two call classes, and the contract *)
(* ===================================================================== *)

(** the RANK test's return at any status but FINISH_STATE *)
Lemma core_rank : forall gzh ds f,
  DeflEarly6u.dstat_any (ds_status ds) -> ds_status ds <> FINISH_STATE -> 0 <= f <= 5 ->
  cs_avail_out (ds_strm ds) <> 0 -> rank_err ds f = true ->
  deflate_core_g gzh ds f = err_return (X1 ds f) Z_BUF_ERROR.
Proof.
  intros gzh ds f Hst N666 Hf Hao Hrk.
  rewrite deflate_core_g_front.
  assert (E1 : f1_spec ds f = None).
  { unfold f1_spec.
    replace (deflateStateCheck ds) with false
      by (unfold deflateStateCheck; destruct Hst as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; reflexivity).
    replace (Z_BLOCK <? f) with false by (symmetry; apply Z.ltb_ge; unfold Z_BLOCK; lia).
    replace (f <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    replace (ds_status ds =? FINISH_STATE) with false by (symmetry; apply Z.eqb_neq; exact N666). cbn [andb].
    replace (cs_avail_out (ds_strm ds) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hao). reflexivity. }
  unfold front_spec_g. rewrite E1.
  unfold f2_spec. fold (X1 ds f). change (ds_pending (X1 ds f)) with (ds_pending ds).
  change (cs_avail_in (ds_strm (X1 ds f))) with (cs_avail_in (ds_strm ds)).
  unfold rank_err in Hrk.
  assert (Hq0 : ds_pending ds = 0).
  { case_eq (ds_pending ds =? 0); intros EQ; [apply Z.eqb_eq; exact EQ|].
    rewrite EQ in Hrk. cbn [andb] in Hrk. discriminate Hrk. }
  rewrite (proj2 (Z.eqb_eq _ _) Hq0) in Hrk |- *. cbn [andb negb] in Hrk |- *.
  replace ((cs_avail_in (ds_strm ds) =? 0) && (RANK f <=? RANK (ds_last_flush ds)) && negb (f =? Z_FINISH)) with true
    by (rewrite <- Hrk; reflexivity).
  unfold err_return. peq.
Qed.

(** FINISH_STATE with input, flush = Z_FINISH, room for output *)
Lemma core_finin : forall gzh ds,
  ds_status ds = FINISH_STATE -> cs_avail_out (ds_strm ds) <> 0 -> cs_avail_in (ds_strm ds) <> 0 ->
  (ds_pending ds <> 0 -> cs_avail_in (ds_strm (X2 ds 4)) = cs_avail_in (ds_strm ds) /\ ds_status (X2 ds 4) = ds_status ds) ->
  deflate_core_g gzh ds 4 =
    if negb (ds_pending ds =? 0) && (cs_avail_out (ds_strm (X2 ds 4)) =? 0) then (set_last_flush (X2 ds 4) (-1), Z_OK)
    else err_return (X3 ds 4) Z_BUF_ERROR.
Proof.
  intros gzh ds Hst Hao Hai Hf2.
  rewrite deflate_core_g_front.
  assert (E1 : f1_spec ds 4 = None).
  { unfold f1_spec.
    replace (deflateStateCheck ds) with false by (unfold deflateStateCheck; rewrite Hst; reflexivity).
    replace (Z_BLOCK <? 4) with false by reflexivity. replace (4 <? 0) with false by reflexivity. cbn [orb].
    rewrite Hst, Z.eqb_refl. replace (4 =? Z_FINISH) with true by reflexivity. cbn [negb andb].
    replace (cs_avail_out (ds_strm ds) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hao). reflexivity. }
  unfold front_spec_g. rewrite E1.
  unfold f2_spec. fold (X1 ds 4). change (ds_pending (X1 ds 4)) with (ds_pending ds). fold (X2 ds 4).
  change (cs_avail_in (ds_strm (X1 ds 4))) with (cs_avail_in (ds_strm ds)).
  change (ds_status (X1 ds 4)) with (ds_status ds).
  assert (EAI : (cs_avail_in (ds_strm ds) =? 0) = false) by (apply Z.eqb_neq; exact Hai).
  assert (EST : (ds_status ds =? FINISH_STATE) = true) by (rewrite Hst; apply Z.eqb_refl).
  case_eq (ds_pending ds =? 0); intros EQ; cbn [negb andb].
  - rewrite EAI. cbn [andb].
    try change (ds_status (X1 ds 4)) with (ds_status ds).
    try change (cs_avail_in (ds_strm (X1 ds 4))) with (cs_avail_in (ds_strm ds)).
    rewrite EST, EAI. cbn [negb andb].
    unfold X3. rewrite EQ. unfold err_return. peq.
  - case_eq (cs_avail_out (ds_strm (X2 ds 4)) =? 0); intros EO; cbn [negb andb]; [peq|].
    assert (Hq0 : ds_pending ds <> 0) by (apply Z.eqb_neq; exact EQ).
    destruct (Hf2 Hq0) as (Eai2 & Est2).
    rewrite Est2, Eai2, EST, EAI. cbn [negb andb].
    unfold X3. rewrite EQ. unfold err_return. peq.
Qed.

(** deflate()'s precondition at the two call classes: the RANK test's return, FINISH_STATE with input *)
Definition rank_case (ds : deflate_state) (f : Z) : Prop :=
  DeflEarly6u.dstat_any (ds_status ds) /\ ds_status ds <> FINISH_STATE /\ 0 <= f <= 5 /\ f <> Z_FINISH
  /\ 0 < cs_avail_out (ds_strm ds) < 2 ^ 31 /\ 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31
  /\ 0 <= ds_pending ds < 2 ^ 63 /\ cs_next_in (ds_strm ds) = 0 /\ 0 <= arr_len (cs_input (ds_strm ds))
  /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 /\ rank_err ds f = true.

Definition finin_case (ds : deflate_state) (f : Z) : Prop :=
  ds_status ds = FINISH_STATE /\ f = Z_FINISH
  /\ 0 < cs_avail_out (ds_strm ds) < 2 ^ 31 /\ 0 < cs_avail_in (ds_strm ds) < 2 ^ 31
  /\ 0 <= ds_pending ds < 2 ^ 63 /\ cs_next_in (ds_strm ds) = 0 /\ 0 <= arr_len (cs_input (ds_strm ds)) /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30
  /\ (ds_pending ds <> 0 ->
        fp_pre6 (ds_lit_bufsize ds * 4) (X1 ds f)
        /\ 0 <= cs_avail_out (ds_strm (X2 ds f)) < 2 ^ 31 /\ 0 <= ds_status (X2 ds f) < 2 ^ 31
        /\ ds_status (X2 ds f) = ds_status ds /\ cs_avail_in (ds_strm (X2 ds f)) = cs_avail_in (ds_strm ds)).

Definition SAFER (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop := DWF ds /\ (rank_case ds f \/ finin_case ds f).

(** the contract:        's deflate_run6uge at SAFER, at any local ROM *)
Theorem deflate_run6uge_rank : forall ROM, memcpy_run6u -> tr_flush_bits_run6u -> rom_local6u ROM ->
  DeflEarly6u.deflate_run6uge ROM SAFER.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflRank6u ()) [] "#'3hp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<pB1!t=$=p-0!s2%g002]p,2fxO1g0040!s2,5If2O1Q1=g006[S1>g0079g008Cg009MS1?Q1>Q1:Q!sA$:nQ!u5$;ZS1@!u+$!t|&AO1S1BQ1:O2S1Cg00<!s^%>!s^%=Xg00>jS1Df<f;f5f:f9f8O7g00@:S1Ef=g00ACS1FQ!v54!s%18O1!s$7S1GQ!sc3@!s+4!s/5@!u8+HO1S1I!t+9!t4,JO3g00Aaf=f<f;!s3$C2S1Kg00CLS1Lg00ChS1Mg00DFf<O1O2g00ELS1N!v$%EfS1Og00GCS1Pf;O1O1Q1MO3O2Q!sI'H\S1Q!v0$IcS1Rg00K6O1O2!uW1!u6+!s%27!u5<3!t0%Q1Qf>Q!s~$LPS1S!t%+!sl/!vH/2!t8-!zJ$T!t1=g00Mgf<!yr$NhS1UfCfBfAf@f?O5fHfD!s@$P7S1V!uf+PPS1WfA!v#'1g00QkS1Xg00RFfFQ1WfBO1!yO$:f=O6g00SVfEfD!t&$?!sF3:O2!{]+TiS1Yf=fBfAO3Q!sy$V;S1ZfCO1Q!w|$WJS1[fCfB!wo$X`S1\!s4%!wW&:g00Z7S1]f@g00[9S1^Q1B!wQ'!{]$_O1S1`g00[\S1aO3S1b!ss$\8S1cg00]=S1dfF!wJ-:Q1]fAQ!sq,@!sq&eO1Q!si%fO2Q1cfD!sZ1BQ!tM0!zy&g!sZ&h!sZ%C!sZ1C!sZ-3!t-+iO2fE!wv$^DS1jQ1C!s%$jQ1=!s%$Xg00^^S1kg00_bS1lg00`oS1mp,2fxfFQ!uQ$b1S1nO1fNg00cDS1oO5Q!sI'1fHf0Q1oO5!wA$Q1Uf0fMfLfKg00dPS1pQ1?!xp%dmS1qfEfJfIO3S1rO3S1sO5!s\$!u='1Q1bO2S1t!tH%fJS1u!sg%Q1rO3!uj%!sV1hO2S1vQ1cfG!sE+0Q1BO1S1wQ1Ng00fgS1xg00gGf0g00hO!x$$i`O3S1y!ss,3f1O2S1zQ1]fHf1O2O3!yz%i201rpB1120!vR%j@S1{g00kHS1|Q1DfMfGfLfKfJg00lVS1}g00m6S1~!uq%mVS20Q1PQ1s!y7$2O1O7fNf0!zn'o2S21f0O1Q1XfR!s/&!te$!|P%<fOf0O1g010BS22Q1;O1S23O!xY$!sI'2f1O1Q!s<%S24!u2'11x!u2$1!t9$10dS25fJQ1s!{c'!vg&iO2S26fHO3O2!s$5i222m'pB012!s4$31R!s3$3!}?'!s+5f0Q1ZfE!};$Q1[fFfEO2Q1\!s/%!tL/C!xe$Q1cQ1dfI!|R3DQ!|7'G!s?1EQ!{t'F!s?1F!uD$fHO3g0121S27g012QS28!vb$3=S29Q!s3']S2:Q1>!s3$4;S2;!s3+YS2<g015=S2=!s;'5hS2>g016GS2?Q2?g016gS2@g017GS2AQ!sQ&Q2>Q!sG$Q!sB%kS2B!x{$18VS2C!{8$MO2S2Dg0199S2EQ!s<&FQ18O1S2FO2S2GO4g019`S2HO7Q!t,9Q!t$$Q2GQ!sk0!#7~-!#7s,S2IO2O4Q2HO7O7g01:@!s{,@O2S2Jg01:bS2Kf0f2g01;TS2LQ1xg01;nS2!u+$N!w3$xg01<Nf0f2O2Q2MO3dg01=:!uS%f1O3S2OO4S2Pi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!zh%=YS2QQ1MQ2FO2Q2QQ2FQ!u3$2f0i277__arith!sY$7Q1XQ!sT$g01>5S2R!sY&RQ1DO2O2S2SeQ2S!zI&LfK!zI%!s/&!sb&fL!s\$fL!v_$AO1S2T!t>$5Q1[f!sE%!ti$?FS2Ug01@YS2VfNO1!}g&!#;6%Q!s;%g01B4S2WO3S2X!sH&!t8'M!t8%MQ!t0%!sd/fMg01CRS2YO3S2Z!s_+1L!uU%DfS2[Q1P!tF%S2\O2Q1LQ2\g01FDS2]Q1g!#>&3!#9<$2^O1S2_O1S2`O1S2aO2S2b!v>%c!tn/Q1O!t0-d!t0&dQ2bO2S2e!u#&!w9,FaS2f!sU$!sP%!s2$Q!tY/2`!sr%gO2S2h!tA%i!#7s&>g01H=S2j!tC+Q1MO3S2k!t3/IYS2l!sS%JlS2m!sS+!st%n!tb+g01LF!tL-2Q2_!tL%oO2S2pO1S2qg01LcS2r!u+-!s2$Q2p!sv%s!{J+NBS2tfN!w{%M!#5w6!xG,N!xG%N!xG&S2uf0Q2UQ2VfP!y>7QO1Q!y9%v!y92P!sp%P!y97PQ!y4%w!y41Q!y/%Q!uc%x!uM&xQ!xR'y!xR6!sS&z!sS&z!xR&{!xR1Q2f!sP$!xM'!u,$!x5&|!x5+Q!x0%Q!x0-}!si-l!sI$m!sI+!se%~!t6,2qQ2r!t6-!s2$!wW'30!wW%Q2tfQ!v<%!wR8S3!w'4R!w'&!w$2Q!w$%Q!w$7Q!w$%32!w$8R!vS$33!tv%33!w$'34!w$6!sS&5!sS&5!w$%36!w$5R!w$-R!w$,37!w$3R!w$,38!w$9R!w$+39!w$3!t6,!s2$!w$+:!w$,R!v<%!w$6!v^,!#6c$fR!{R'3;f0!w>0T!w>+S3<!wA0T!sa%T!wA7T!wA&=!wA8U!vl%>!vl&>!wA+?!wA6!sS&@!sS&@!wA&A!wA5U!wA-U!wA-B!wA3U!wA-C!wA9U!wA,D!wA3!t6,!s2$!wA+E!wA,U!v<%!wA6S3F!vd0U!vd%U!vd7U!vd$!va8V!v4%G!v4&G!va&!v^6!sP&H!sP&H!sP72f!sM$!v['V!v[+!vX3V!vX+!vU9V!vU'!vR3!t,,!s2$!vR&!vO,V!v#%!vO4!vG,V!vG%V!vG&f0!sA,W!sA%W!{'+I!ve0X!ve=Y!v;%J!v;&J!zH+K!vh6!sS&L!sS&L!zH&M!vk5Y!vk-Y!zH-N!vn3Y!zH-O!vq9Y!zH,P!vt3!t6,!s2$!zH+Q!vw,YfX!vw8S3Rf1i283_H1pB0128i292Hf!s2$9f1f0O2n20110!s#$12!s/&i2:1H!sK$:i2;3_H0!s3$;!sX=!sS'<2_!s_%<!sRC!#MT$\!#C5'Q2!um%Z!s+$c!x61dO2Q!#@]&!#?u$!#?Y%n!s+$s!#4|,!#@a$!#Wd$!#D4$OLS3Sg01PYS3Tg01Q6S3UfOO1Q1FQ14O1S3VO2g01RVS3WfOfNO!|J4[Q1Pg01S^S3X!sH%S3YO1S3ZO1S3[!yD&[!}-8VQ!sQ%!#D/%3\!sL/!u'$3\Q2VfO!#[^-OQ3ZO1!zS&O!y5$!xK+!#Nv$!xY1Q2uf0!#7x+P!#7x%!tU$w!s+$y!vq1zO2Q!#>|&!#>Y$!#>B%~Q1XQ3!#8o-!#?,$!vq+Q3SQ3TQ3UfRO1Q3VO2Q3W!#:#$!vU7Q3X!sC%S3]O1S3^O1S3_!v&&_!vP;!sQ$`!sL&`!vP5`!#>n%!vP0^O1Q35!vGAS3a!u:$!ss$!#>F'!v3%35O2Q!#>/&!#=d$!#=M$!#=1$3:!v30R!v39S!v3-SfR!v3=!sC$S3bO1S3cO1S3!#I6%3d!v3;!sQ$e!sL&e!v35eQ2VfS!v32c!y]+S!y]CQ!#>X$NQ1>fS!#=t%f!uS$?!vF1@O2Q!#=4&!#<i$!#<R$!#<6$3E!vF0U!vF9V!vF-VfU!vF=!sC$S3gO1S3hO1S3i!ux&i!vF;!sQ$j!sL&j!vF5jQ2VfV!vF2hO1Q3H!v=?S3kg01TfS3!#7a$Y!sa$!#:?&0O2S3mQ2Qf0!#:B%i2=5flushpB012=Q27Q28O1Q!#W|%Q!#Ww%Q!#Wr%Q2<!#V68!#VM?D!#VM+3VO2S3n!#V4%!s^A3n!s^,!t|$!#Vi&Q2JQ2P!#UX$!#UL$!#UC'!w$&!w{$2QQ3!#==+!#U31Q2Y!sI%2Y!sI&efUf1O6!#9=$!#9uB!#8o$!#9=Ln200!s;&2!sM$!s'$!w`,K!#>y$K!tZ&g01UDfUfQfPfOfN!#d6$fJg01VP!s=5Q1DQ2RfDf>f=f0f7f<fRf1O!#ji$CO=g01W]!s]5O9g01Xi!#dD$O2S3oQ1NQ3oQ1qfJfOfNO3f0O3S3pQ!#fp6Q1kQ1l!#f>'NQ1^Q19!#[w,!#n14!s542^O1S3qO1!s$=S3r!#hR$3sfVQ!#gY1P!#gY%S3t!#g\,UfTfSQ!#gW&f3O3S3uO5S3v!|o':Q1tQ1cQ!#g:&f!#cq$3w!#g</vQ1c!#;9$S3x!s>$wQ!#fe+zQ1]fP!#f\-!#fW$S3!#:e${Q!#fP$UfOfTfSfRQ1}Q1~!{4$0Q1PQ3u!#B1%1O7fV!w1%z!y%$!#f?'Z!#f?6W!s;$!#f2%!#et&!#eo$S3{!sg$5fRQ3uO2S3|!t}&26fPO3S3}!#34-!s$'!#ec&!#e^&Q3lQ3of2!x{$!xiEP!vi$nO1fX!wg3R!#lB'S3~!wg+WfVfU!wg,2O3S40!#l//!wd12!#kw3!wa$Q!wa$41!wa9R!wa642!wa0WfQfVfUfT!wa340!wa-X!#j|%!w^-\!w^7Y!w^>4!sg%5fTQ40O2!w[,RO3S44!w[Gi2>1p!s3$>g01YIS45Q10!tW%0f!#[V&NQ10f2O1f1!u+%N!#]|$YgS46f3f2O2Q!s/$!v:$S47!tt%!#9Z%46f2f1!sI%2f0O2!sh&0f3O1!sA$!vm&S48Q47!sB&4O1!t$$!sB&g01ZQf2!tO%f0!#5P,12!s-%0i2?2b!uO%?i2@2b!#Iq$@i2A1n!s1$AQ!uT448!vj$?!s+$@!s+$Af0Q19Q3sQ1cQ3rO1S49Q2L!uA%Q19Q49!vj$4i2B2H!#8Q$B!y;'^!sa$rQ1ag01[5S4:!s7%O2dO3Q1:eS4;Q49O3g01[XS4<Q1:!t9$:!{zGQf2fY!{t3S!#u84XfWfV!{q,6O3S4=!{q>6!{q9R!s;+!{n4S!{n5!{k0XfR!}G'!{k2=!{k-Y!{k5]!{k7Z!{k=!{h&UQ4=!{h/S!#s,8!{e5C1b!s3$Cf1Q49f0O6!x?'!wUEO!#4Q'W!w[3Q!#4Q+4>!w^+!~u&!w^'4O3S4?!w^>4!w^9P!w^=Q!#4N6@!wa0VfP!#:k&!wa2?!wa-W!wa5[!wa7X!#4N>A!wd&SQ4?!wd/Q!wdIeQ1qfLfQfPO3!#A|':i2D2Ee!s2$Di2E1!s1%EQ3oQ!#?;J4;!#>4&!#=y&!#=\/]f1!$$>&`Q1aQ4:!s2%!}{$O2S4BQ!#=k1!sX-g!sX-g!sX+C!#>4'!t<$y!s+$!#=-:!#<^$!#<T'!t+/!$%v'!t1'!s7%!t6+DfP!vzI!vG9!zj<Q1qfNfS!#9P$EO3S4F!zv/4B!zv/Q4E!zw3!uw%!zw+!zQLF!zQJ!z%/F!z%+4D!z%K!zv+!z|'E!#w1%OfNO2Q1\!s/'!#F2G!~t&!yz2!#Du5Q1qfMfRfQO3S4GO3S4H!~m=Q4G!vu,!#Dj$!#DDJ4H!#DD2Q!z9?25fRQ4HO2Q!#CaHf8Q1[fPfO!#P|$!#sU$!#pt$31!vR9!#C?;Q1q!u<%O3S4IO3S4J!v1?I!v1,!#C:$!#BlKJ!#BlI!#BD-JO2Q!#B7HS4K!#vW'SO!#B#%!#m{1S!#N^$S!#j=03f!#6d%!#fL0TO1O1S4!#ew%4L!#fL&4M!sz/!#X@%!sS&N!sS&N!#fL$4O!#V22f!sP$!#fL&TO!#fL'4!#ee$!#Wq$j!sy+!#fL$4Q!si-!#fL,!$'M$!se$R!t6,!#fL$!t6,!s2$!#fL&4S!t3$xQ2t!xb$!#z_>!#qp-UO!#v0'3F!}LGT!}L+\!#=B2V!#Aw4[fZfY!zQ0SfXfWO3S4TO3S4U!zQ?T!#=L8U!#=L<V!#B+A[fUfZfYfX!{'4U!{'-\!{'5`!#=I6]!#B+CXQ4U!#=F-V!#6CHS4V!#v_1WO!#zw-!#ny1W!#ny<X!z~%W!z~&W!{S+XQ!{S5!sS&Y!sS&Y!{S&Z!{S5X!{S-X!{S-[Q!{S2X!{S-\Q!{S8X!{S,]Q!{S2!t6,!s2$!{S+^!{S,X!#r7$!#z^9!#3%'X!#3%$X!#3%&3R!{SGX!{S+`!{S3Z!{S5_f^f]!{S0Wf\f[O3S4_O3S4`!{S?_!{S9Y!{S=Z!{SB_fYf^f]f\!{S4`!{S-`!{S5d!{S7a!{SD\Q4`!{S/Z!{SKa!#wM-Z!wo%Z!#{16[!{O=\!zz%b!zz&b!#{1<!sP&c!sP&c!{L&d!{L5\!{L-\!{L-eQ!{L2\!{L-fQ!{L8\!{L,gQ!{L2!t6,!s2$!{L+h!{L,\f[!#{@;!v=+\!v==]!uk%!#io%4i!v==!sP&!#is%4!#is$S4k!v=5]!v=-]!v=-l!v=3]!v=-m!v=9]!v=,n!v=3!t6,!s2$!v=+o!v=,]f\!v=6!~@G\!~@+d!~@3^!~@5cfbfa!~@0[f`f!~;$pO3S4q!~@?p!~@9]!~@=^!~@Bcf]fbfaf`!~@4q!~@-d!~@5h!~@7e!~@D`Q4q!~@/^!~@Kr!#:m,f^!ze=!$>:$4s!z;&s!ze=!sP&t!sP&t!#r$7f!sM$!zb'`!zb-uQ!zb2`!zb-vQ!zb8`!zb,wQ!zb2!t6,!s2$!zb+x!zb,`f_!zb8!u{4a!uQ%y!uQ&y!u{=!sP&!$=%%4z!u{:a!u{-a!u{-{!u{3a!u{-|!u{9a!u{,}!u{3!t6,!s2$!u{+~!u{,af`!u{4!}]G`!}]+h!}]3b!}]5gfffe!}]0_fdfcO3S50O3S51!}]>50!}]9a!}]=b!}]Bgfafffefd!}]351!}]-h!}]5l!}]7i!}]DdQ51!}]/b!}]J5!$5F%!zK/c!yy$5!$@O%53!zK=d!sP%4!sP&4!zK:d!zK-dO!$8Q:d!zH,55Q!zH8d!zH+56Q!zH2!t3,!s2$!zH'57!zH,dfc!zH6!uL4e!uL%8!uL&8!uL:e!uL-e!uL<e!uL-9!uL9e!uL,:!uL3!t3,!s2$!uL+;!uL,efd!uL2!|lGd!|l+l!|l3f!|l5kfjfi!|l0cfhfgO3S5<O3S5!#j?=Q5<!|l9e!|l=f!|lBkfefjfifh!|l4!#j@-l!|l5p!|l7m!|lDhQ5!#j@/f!|lK>!#Fe,!yt&g!yt%?!yt&?!yt:h!yt-h!yt<hO!$Am@h!yq,@!yq3!t0,!s2$!yq+A!yq,hfg!yq4!tu1i!tu-i!tu<i!tuBi!tu,B!tu3!t0,!s2$!tu+C!tu,ifh!tu0!{fGh!{f+p!{f3j!{f5ofnfm!{f0gflfkO3S5DO3S5E!{f?D!{f9i!{f=j!{fBofifnfmfl!{f4E!{f-p!{f5t!{f7q!{fDlQ5E!{f/j!{fKF!{f/2ffk!yE-k!yE<l!yEBl!yE'!yB3l!yB-l!yB-G!yB,lfk!yB2!tJ1m!tJBm!tJ;m!tJ-m!tJ-H!tJ,mfl!tJ-!zdGl!zd+t!zd3n!zd5sfrfq!zd0kfpfoO3S5IO3S5!#g3>5I!zd9m!zd=n!zdBsfmfrfqfp!zd4!#ge-t!zd5x!zd7u!zdDpQ5J!zd/n!zdKKf0!xr0o!xrBp!xr;p!xr-pO!$QC4pfo!xo0!t'7q!t';q!t'-q!t'6qfp!t'+!yrGp!yr+x!yr3r!yr5wfvfu!yr0oftfsO3S5LO3S5M!yr?L!yr9q!yr=r!yrBwfqfvfuft!yr4M!yr-x!yr5|!yr7y!yrDtQ5M!yr/r!yrIf0!xP6s!xP;t!xP-t!xP6tfs!xP-!sb1u!sb-u!sb6uft!sb&!y2Gt!y2+|!y23v!y25{fzfy!y20sfxfwO3S5NO3S5O!y2?N!y29u!y2=v!y2B{fufzfyfx!y24O!y2-|!y24p+01A!y57}!y5DxQ5O!y5/v!y5L!x2/w!x2-w!x26xfw!x2&fZg01\4S5PQ3WfyfxO2Q1SO2S5Qg01]KftfyfxfUfQfMg01^aS5RQ1gQ2gO2S5SQ!#OU$1!s4$T!za'g!tK%1MQ2hO!#}l/S5U!sK&!sY%Vg01_IS5Wg01_eS5X!t&%!$9E$!$8^$F2Ha!u]$FS5YQ5VQ5W!t6'!t'/!sF$ZQ!tl&aO2S5[Q!ta,a!ta,b!ta3\!s|&!tL&a!tL,!tF']!tF1b!tF3^!tF'oO2S5_!tF-o!tF,p!tF3`!tF1o!tF5a!tF1p!tF3bp-0!zT$!$NZ0g01`IQ1>f1O2S5cQ!%#U+`g!$Ml8!$NzWg01aKS5dg01b2!}f$3O2S5e!$NL%g01bU!sg7f3O6O7Q22Q2?!td$c9!tMU5eg01c]Q2D!$Oc&6O8S5fQ2JQ!%#<$Q2NQ2OO4!$Ot4i2G4__x!$?A$Gi2H4__p!s4%H!vp&1!#Wp%f0O!$A-$1N!vo$Q1MO3g01dD!x:/!wV$G!s+$HS5gf0!}2$[Q1P!~i$O1O1S5h!yO$Q5hfLO3!$Q&$i2I8__sat667!s8$Ii2J!s8'8!s8$Ji2K!s8'9!s8$Ki2L!s8&7!$@G$Li2M!s8'1!s8$Mi2N!s8'2!s8$Nf0O8g01daS5ip+01Bf}f|!#6p$fxfwfvf[fuQ5QfUf\faf`f_f^Q1CQ1=g01f:S5jp+01Dp+01@f~!sc&x!$Po%0f0f{O<Q1Ef1Q1GQ1JO3S5k!#6l&]f3!$5R,5O!%8J$O2S5lQ1c!vB'!%0',4!%62$5mQ1cg01gDS5nf{Q2FO2!sO15!%73$5oQ1cQ1d!uO$O1!sJ16Q1fO2S5p!t:&@!sE17!ti-I!ti-qQ1cQ2V!sy-g01gaS5rf~f8O2g01hnp+01Lp+01Hp+01Gp+01Fp+01E!vK+C!sg$!uZ$fe!v\%9f8fWfSf[Q1K!yo%!t6&DO1!$S+&@Q1_!tD$1S5sO3!sP;@Q12Q3qO1S5t!sS%u!sSB1@!%Hu%!sU%v!sUC!sX%4!sX'O1S5w!sZ@!s]%e!sU,x!sUC!sX%H!t1/y!teB!ud%O1S5z!x:&!vb92!t/-_!t/,!sa%{O!#jm3!#6h%!sp$E!#<4'!s5'!#YY%f_!t@0EO1Q!wj$!$_@$5s!#3G%3mQ1Lf0!s[&i2O1zpB012OS5|Q5[Q5\Q5]Q5^!$_A~C!t`%O2S5}!$_AG5}Q5dg01jE!sl$!%7P$gO2Q11!%0,$3S5~!$_VM5!#qF%5!#qF&!$_V&i2P6__sat!s6%Pi2Q!s6%!#4p$Q!v{&FO1f0O6i2R2Es!v]$!%?a%K!wJ5!{a6!s>$v!s>:w!s>:x!s>:y!s>:!zA3!s;$!ys4!s_1F!u#:F!u#:F!u#:F!u#:F!u#:F!u#7F!u#4!{r3G!{r1G!{r,0!sp0G!uM'!{r&uQ!{R~!{R8uO2S60!{RH60Q5dQ!{5Qu!{5&u!{52!{'%!zy0H!zy%!zs=G!xZ:G!xZ:G!xZ:G!xZ:G!xZ7G!xZ6!s]1H!te:H!te:H!te:H!te:H!te7H!te2!z?3I!z?1I!z?;I!u3'!z?&v!z?~!z?9vO2S61!z?I1!z?Uv!z?&v!z?EJ!z?CI!x@:I!x@:I!x@:I!x@7I!x@4!s[1J!tK:J!tK:J!tK:J!tK7J!tK0!yc3K!yc1K!yc;K!tq'!yc&w!yc~!yc9wO2S62!ycI2!ycUw!yc&w!ycEL!ycCK!w~:K!w~:K!w~7K!w~2!sY1L!t1:L!t1:L!t17L!t1-!y/3M!y/1M!y/;M!tW'!y/&x!y/~!y/9xO2S63!y/I3!y/U!%He%5x!y/EN!y/CM!wd:M!wd7M!wd0!sW1N!so:N!so7N!so+!xS3O!xS1O!xS;O!t='!xS&y!xS~!xS9yO2S64!xSI4!xSU!$84%5y!xSEP!xSCO!wJ7O!wJ-!sU1P!sU7P!sU&!ww3Q!ww1Q!ww;Q!s{'!ww&z!ww~!ww9zO2S65!wwI5!wwU!$<[%5z!wwER!ww5!vH3{!vH,{!vH~!vH9{O2S66!vHI6!vHU{!vH&{!vHV!%0`8!sF$:!sFJ1!sF~!sFZfOfKfGfCf?f;f:fuf7f6f5f4f3!$}$%Qi2S3HK!#d6$Si2T3A13!s3$Ti2U3A1!s@%Ui2V3A1!t>%Vi2W2A!#nE$Wi2X2A8!s2$Xi2Y3HR!sX%Yi2Z4HDI!s4%Zi2[2M!s2%[i2\2!sL&\OCO3i2]3Hrk!s7$]i2^3Hl!%H~$^!%5a'!wA%1!%HL4_3Hil!s3$_!sSE`3Hni!s3$`!%6c1!sS6a3Hpd!s3$a!sSEb3Ha!t$%b!sSEc3Hao!s3$c!sSEd3Hf4!s3$d!sSC!s+$9!syEe4N66!{a%e!sTEf3Hst!s3$f!sSC!#3x$\!$me,vQ3aQ4!$%X,VfSO!%Hv+!%BI$!$i~'!#pB$4NO2Q!$ig&!$iD$!$i,$!$hi$4S!$c-,!$ip$!%BI5U!%BI,Uf!$Zw+!#9Z'!%BI&!sC$S67O1S68O1S69!#3K$69!#3K%!s]1VQ!sQ%:!sL&:!sL/!tb$6:!$i\%!#;-'1OQ68O1Q3@!#M-+!#mY$!s4'O!#Kw'3=Q3kQ!$ed$NQ1>fVQ2Y!vK%!$dp'!vE&YO2Q!$dY&!$d6$!$cw$!$c[$4^!vE0X!vE9Y!vE-YfX!vE=!sC$S6;O1S6<O1S6=!uw&=!vE;!sQ$!%^J%6>!vE5!x{$Y!vE2<O1Q3L!vE?!u5$K!v$03LO2Q!%WV&!%W3$!%Vt$!%VX$3Q!v$0Y!v$9Z!v$-ZfY!v$=!sC$S6?O1S6@O1S6A!uZ&A!v$;!sQ$B!sL&B!v$5BQ2VfZ!v$2@O!%L2&ZO1O!%L2=Q!$cT&!$M[-[O1O1S6C!tC&C!ti1!yW&cO2Q!$bd&!$bA$!$b&$!$af$4h!vU0\!vU9]!vU-]f\!vU=!sC$S6DO1S6EO1S6F!tj&F!vU;!sQ$!%a@%6G!vU5GQ2V!$]b&!vU+EO1Q4j!vL>!ux0jO2Q!$bG&!$a|$!$ae$!$aI$4o!ux0]!ux9^!ux-^f]!ux=!sC$S6HO1S6IO1S6!%`,%6J!ux;!sQ$K!sL&K!ux5KQ2Vf^!ux2I!yO+^!yO?Q!$^a$!v%'!sX%!%t:$6!$zH%6L!tA-!$]W$!$]@$!$\|$4x!v=0`!v=9a!v=-af`!v==!sC$S6MO1S6NO1S6O!tT&O!v=;!sQ$P!sL&P!v=5PQ2V!$Y<&!v=+NO1Q4z!v4<1XQ!$]<$!$\}$!$\a$4~!u`0a!u`9b!u`-bfa!u`=!sC$S6QO1S6RO1S6S!u:&S!u`;!sQ$T!sL&T!u`5TQ2Vfb!u`2R!xw+b!xw=Q5!%hA-Q2ffc!#N6'!s2$!$GK,!$Xf$!$XJ$57!v10d!v19e!v1-efd!v1=!sC$S6UO1S6VO1S6!$y6%6W!v1;!sQ$X!sL&X!v15XQ2V!$U;&!v1+VO1Q58!v$:1XQ!$Xr$!$XV$5;!uX0e!uX9f!uX-ffe!uX=!sC$S6YO1S6ZO1S6!%dp%6!%dp:!sQ%!%dp%6!%dp46\Q2Vff!uX2!%dp+f!xc;Q!$Un$!uO%jQ!$Uk&!$EH'!$TZ$5A!uu0h!uu9i!uu-ifh!uu=!sC$S6]O1S6^O1S6!%d=%6!%d=:!sQ%!%d=%6!%d=46`Q2V!$Q|&!uu+^!uu+i!uu<1XQ!$U>$5C!uY0i!uY9j!uY-jfi!uY=!sC$S6aO1S6bO1S6!$x?%6c!uY;!sQ$!%d1%6d!uY5dQ2Vfj!uY2b!uY+j!uY9Q5F!$D#7k!sU$!ux'G!ur0l!ur9m!ur-mfl!ur=!sC$S6eO1S6fO1S6!$=d%6g!ur;!sQ$h!sL&h!ur5hQ2V!$Oe&!ur+f!ur+m!ur:1XQ5H!uQ0m!uQ9n!uQ-nfm!uQ=!sC$S6iO1S6jO1S6k!u'&k!uQ;!sQ$l!sL&l!uQ5lQ2Vfn!uQ2j!uQ+n!uQ7Q!$P5$!t5$!$C5$o!$C5,oO!$C5+!uq-p!uq9q!uq-qfp!uq=!sC$S6mO1S6nO1S6!$@#%6o!uq;!sQ$p!sL&p!uq5pQ2V!$N7&!uq+n!uq+q!uq8!%hJ/NQ1>f0Q3VO!#WM$=!%TO%3VO2fpfIO6!sJ&p!sJ$!sc&3V!sc&!%bm$nfs!$HN$xQ3og01jhg01kFg01kdS6qQ2ffs!vZ%2O1Q6q!v1,sf0O2S6r!#60&!%e3$lA!$Jn$g01laQ6rg01nA!%Hm%g01n_O4Q5Pg01oo!sh%Q1SO2n!#\?'0000!uF'g0217fmfrfNQ5SQ5UQ5YQ5Z!#`7/5_Q5`Q5aQ!$CS:Q!$CG+Q!$@m%!#^y5!t?$G!s+$HS6sQ!$?k/fy!#D;$!${/$Q6tfM!$?h+g7!$1+$!$>e$gi2h!s7&!sH%hi2i!s7&!t?%ii2j!s7&!tJ%ji2k!s7&!%S}$ki2l!s7&!#`>$l!utGQ!u+-!yY%!u+&!$'0$Q6ufI!u+'!ty%!tn%!tc%!tX%!tM%!tB&!|M/r!|M+f2!#X%$!|S-s!|S-sfr!|S=!sC$S6vO1S6wO1S6!#pt%6x!|S;!sQ$!#km%6y!|S5yQ2Vfs!|S2w!|S+s!|S1!u+0t!u+-tfs!u+=!sC$S6zO1S6{O1S6|!t^&|!u+;!sQ$}!sL&}!u+5}Q2Vft!u+2{!u++t!u+/!s],!sC$Q3Xfu!u-$S6~!}0%!sZ$u!xZ$7!%bw'!tV$~O1Q2V!$Tp$O2f0!us,v!us-vfu!us=wfvO2S7!t'$2O1S7!$z'%73!us:!sQ%!$z#%74!us474Q2Vfw!us172!u?+w!us4!tb4xfwO2S75O1S76O1S77!t<&7!tb;!sQ$!$y=%78!tb58Q2Vfx!tb26!tb+x!tb,!wU6y!wU%79!wU$6u!wI/79!wI%y!wI+!uE5zfyO2!x,%!#_1%7:!u?:3Xf{fzO2S7;O1S7<!sU&<!uH5<Q2Vf{!uH11PQ7;!yJ-{!uM2!t71|f{O2S7=O1S7!#]R%7!#]R47>Q2Vf|!t75=!t7-|!t7'!v\6}!v\&?!sV-}!sV%!ve-?!ve%}!ve6!t{$~f}O!z]$!&>C%7@!tx4!sO$p!$N<$O2S7A!sy$p!$L>/!u4+A!t\,!sH'!u72!su+A!sG%2S7B!sx+A!sx5B!sx1A!uY'!v/3p+01B!v2&C!sZ1B!v54C!t@+B!v8,!tm1!$MU$O2!sP+C!tj4!sO%!$N'$!zH%!tB,D!tB&4<Q1>!s7$Q!#?a&!t2,Ff0!t/-FO1!#=W&f1Q3VfB!#?o&!sX,E!uX$!sY+E!t21E!t2,!tp/G!t5%!tm/G!|F%D!t?1C!t?+!se/F!tB&!sf/!&fJ%g02!&X<%!t@2!wO&E!s\$7D!wC0E!u5+GO1O3f0f1O4i2m4Eai!#>K$mi2n4Est!s4%!%q5$m!s+$n!#qX1!&%688!sLH!&<GC!s+$!&&&=i2o1a!tq$oi2p2Hq!sW$pO6fqf0!vi%!#DZ$mfrfq!vL%iS7F!s4$2O3S7GeQ7GfTQ7F!#=z%7Hf0Q5if{!$nm$ft!$ui$fpfUfoQ7H!#FG&W!s+$Uf0O!#u[$Og024:S7IQ!#fA-s!xT%JO2S7K!~=$!#a^$!$&3+5{Q5sO3S7L!s:1uO3S7M!s:1vO3S7N!s:1wO3S7O!s:1xO3S7P!s:1yO3S7Q!s:1zO3S7R!s7-{O3S7SO2S7TO2S7UO2S7!y]$WO2S7XO2S7YO2S7ZQ!uD%!u[%t!yz$!uM$!uu+70O2S7[!ui$!$Rf$Q7ZQ!s7%!#6%$v!s\0!#5i%f!$i7$S7\!t,$!s5$Q2h!sd&!s;'x!s;+I!#Ma+y!s_%]!sJ$!s5$Q2p!s_&!s;'z!s;&g024WS7^Q7LQ7YQ7^Q7MQ7X!s/$NQ7W!s/$OQ7V!s/$PQ7U!s/$QQ7T!s/$RQ7S!#Ky%5{O2O3!s$/i2q2H!#He$qi2r2H5!s2$rf9O5i2s2H!#xX$si2t2H!~\%tfCO5i2u2H!#}#$ui2v2!&F:%vfEO!sh%B!{{%fGO5!#Dk%fOO6fV!%^,$fX!$`B$Q5jf}!$`h'ufr!$`7,uO<Q!$`&'5lQ1cfz!#6S':Q5mQ1cQ5nfu!$_V2!$_L&!#<h&!s='pQ1c!#>a$!s8'!$^z%!sO+5rfx!$^r$251p!$^c&!$^T$p!$b0/zf_p!$^~'fyf9f8f;fYfQfMfIfEfAf=f<fo!$%44!v5$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$!$$I%w5EcorepB212wi2x2E!&g2$xi2y3Hf!w[%y!s+$^!#}WG_!sLH`!sLHa!sLHb!sLHc!sLH!$$3H!$#0G!$'P,!$-P,i2z4POST!w'$zi2{2HF!s2${i2|3Hfl!s3$|i2}3HK!#Pi$}i2~2P!{y%~i302P!w\$30i313P!$-`$31i323P!$-`$32i332HC!s2$3i343HWF!s3$4!#:;1!uU9<i354HROM!sZ$5i363HZR!s3$6i374Hret!s4$7i383HM!}T$38i393HM!zL$39i3:2HI!s2$:i3;2HP!s2$;i3<5HROM!tk%<i3=2HL!s2$=i3>1!s=%>i3?1N!s1$?i3@1E!s1$@i3A3gzh!s3$Ai3B4regs!s4$Bi3C2sp!s2$Ci3D2ra!s2$DpB012=i3E2d!sP%Ei3F2z!sP%!v2$2>i3G1!u+%Gi3H3mem!s3$Hg026I!$}O$3Q1YO3ei3I3HR!t}%Ii3J6TFBIT!sb%Ji3K6MEMCP!|z$3Ki3L3!vb'Lo").
Qed.

(** at ROM6u, the instance DRG's twin *)
Theorem deflate_run6uge_rank_U6 : DeflEarly6u.deflate_run6uge ROM6u SAFER.
Proof. exact (deflate_run6uge_rank ROM6u memcpy_run6u_ok TrSmall6u.tr_flush_bits_run6u_ok rom_local6u_ok). Qed.
End FXG.
