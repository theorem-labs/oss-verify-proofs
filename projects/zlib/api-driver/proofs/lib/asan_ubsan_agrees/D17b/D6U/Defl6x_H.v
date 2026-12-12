(*         (Part D, unit E, E15 W3,           ): the header part of deflate() on the dsl image (D6U), from the
   status dispatch at +0x154 to the call's REACH, over the header states' walks as Section hypotheses in W1 / W2's
   shape (each state a (state, returned) pair: its body to the next body, or to the early return +0xf4c):
   - [chain_H] / [chain_C] / [chain_N] / [chain_E]: a state's walk, then the next state's chain; a return ends in
     reach_x64; after HCRC the block part over the state it leaves (Defl6x_B.reach_bc74Y);
   - [reach_hdr]: GZIP_STATE with a record (Defl6w_4.d57_blk, then W1) or a header state (Defl6x_0's dispatch), into
     the chain; the model side is Defl6x_G.hdr_x. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflateHdr3
  RefDeflateHdr4 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import CalleeKits6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TreesRod6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TreesApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TrApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflBlkApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflKit6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FlushPend6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflSlow6u_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflSlow6u_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6uApi. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_4b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_calls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TrAlign6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6w_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6w_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6w_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6w_4 Defl6w_5 Crc6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8M Defl6x_0 Defl6x_1 Defl6x_B Defl6w_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6x_B.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6x_H () := KReplay.lz_vm "##PBC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!suj6uApi8DEFL_K6u!s{o9!s{$FR!s|g8!s|%_15HREGS!swe:!sw&E8M4KEEP!y;25Logic2eq!yU/!{U4Z!xC^!yQ@9ds!yL$us!t-y:HCRC_STATE!|+<4prod!uWn9!tO&GzB!|#'hcrc!|+%K!tTA1K!}zC2C9!tvZ!yu,x_G7bsafe_f!stfg_M:strat_safe!sw\2E17RomRead9rom_clear!#7%=Z02C!{278eq_ind_r!x_=bool!{8{>set_last_flush!u7@3!x\D1!tsl6ZIface4Z_OK!#3\o5REACHK!#:=C!{A3!wt%4True01C<!#67hx_H3FXG4Walk3res!y886!y8%!#5`9x!#<73!s@%3and00I8!twZ6CatSim6msteps!#;kf6Segs6u8s6u_segsC!ti[8PropExec4mkstC!x8@4BvWf!u2l7s6u_rom!xmypcC!|n;3snd!sC=fstK!#3C@2I!{3=0!#5Y^9SymEx2Tac6reg_in!tW=list02!#?YeCallee6u6c_clob!y^fgetr!#3ko8KEEP_via!#3K72eq!#<$=!wx%1!t^p9reach_x64!x[_:!x[%Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!un:x!#6U93and01C!#4[a<!#4[$_trans!#FZjx_B;!v\%bc74Y!s}n7AFTER4y!#AXh8live_blk".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_1.FRM sp).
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

(* ===== Defl6u_E8M's, Defl6x_0's, Defl6x_B's and E14's names this file reuses ===== *)
Local Abbreviation REACH := (Defl6u_E8M.REACH ROM mem S p zp ds sp).
Local Abbreviation KEEP := Defl6u_E8M.KEEP.
Local Abbreviation KEEP_via := Defl6u_E8M.KEEP_via.
Local Abbreviation reach_x64 := (Defl6u_E8M.reach_x64 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reach_bc74Y := (Defl6x_B.reach_bc74Y ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS
                                     AST AFA ASL AHU ARL MEMSET TSB TALIGN).
Local Abbreviation bsafe := (bsafe_f SSAFE ds flush).
Local Abbreviation dhx_blk := (Defl6x_0.dhx_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hd_blk := (Defl6x_0.hd_blk ROM mem S p zp ds flush ra sp HF).

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.

Local Ltac reach_step Hms :=
  lazymatch goal with H : REACH _ _ _ _ _ _ |- REACH _ _ _ _ _ _ =>
    let R' := fresh "R" in let M' := fresh "M" in let Hms' := fresh "Hms" in
    destruct H as (R' & M' & Hms' & HD' & HK' & A12' & A2');
    exists R', M'; split; [eapply msteps_trans; [exact Hms | exact Hms'] | split; [exact HD' | split; [exact HK' | split; [exact A12' | exact A2']]]]
  end.

(* the end of a header state's lemma: its next state's body, or the early return (+0xf4c) *)
Definition rpc (b : bool) (pc0 : word) : word := if b then ((waddr! (AddrU.f_deflate + 0xf1c)) : word) else pc0.

(* ===== the header record and the header states' walks, as W1 / W2 give them ===== *)
Variable gzh : gz_header.

(* each header state as a (state, returned) pair (W2's gzx_extra / gzx_name / gzx_comment / gzx_hcrc), with the
   model's state function in its terms and the status it leaves when it does not return *)
Variables (FE FN FC FH : deflate_state -> deflate_state * bool).
Hypothesis FE_eq : forall X, ds_status X = EXTRA_STATE ->
  deflate_extra_state gzh X = let '(st, b) := FE X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FN_eq : forall X, ds_status X = NAME_STATE ->
  deflate_name_state gzh X = let '(st, b) := FN X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FC_eq : forall X, ds_status X = COMMENT_STATE ->
  deflate_comment_state gzh X = let '(st, b) := FC X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FH_eq : forall X, ds_status X = HCRC_STATE ->
  deflate_hcrc_state gzh X = let '(st, b) := FH X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FE_st : forall X, ds_status X = EXTRA_STATE -> snd (FE X) = false -> ds_status (fst (FE X)) = NAME_STATE.
Hypothesis FN_st : forall X, ds_status X = NAME_STATE -> snd (FN X) = false -> ds_status (fst (FN X)) = COMMENT_STATE.
Hypothesis FC_st : forall X, ds_status X = COMMENT_STATE -> snd (FC X) = false -> ds_status (fst (FC X)) = HCRC_STATE.

(* each walk's own precondition, over DI's reference memory and the state *)
Variables (PG PE PN PC PH : (word -> option byte) -> deflate_state -> Prop).

(* W1: +0x264 (status 57, gzhead <> 0) to EXTRA_STATE's body *)
Hypothesis SG : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm -> PG m1 X ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x260)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x864)) : word) M s6u_rom)
    /\ DI m1 M (Defl6x_1.gzx_st gzh X) /\ HREGS R
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).

(* W2 and HCRC: each state's body to the next body, or to the early return; when the state does not return, its walk
   gives the next walk's precondition (W2's lemmas carry it, as SI / gzhead / gzindex). The frame is the widest of the
   four walks (EXTRA's: also s3 s4 s5 s6); none of KEEP's registers is in it *)
Definition STEP (pc_in pc_out : word) (F : deflate_state -> deflate_state * bool)
    (P Pn : (word -> option byte) -> deflate_state -> Prop) (st : Z) : Prop :=
  forall regs m1 m X, DI m1 m X -> HREGS regs -> ds_status X = st -> P m1 X ->
    exists R M,
      msteps s6u_segs (mkst regs pc_in m s6u_rom) (mkst R (rpc (snd (F X)) pc_out) M s6u_rom)
      /\ DI m1 M (fst (F X)) /\ HREGS R /\ (snd (F X) = false -> Pn m1 (fst (F X)))
      /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: 20%bv :: 21%bv :: c_clob) = false -> getr R r = getr regs r).   (* zlib 1.4 (      ): deflate() does not use s6 (x22), which KEEP now carries *)
Hypothesis SE : STEP ((waddr! (AddrU.f_deflate + 0x864)) : word) ((waddr! (AddrU.f_deflate + 0xa9c)) : word) FE PE PN EXTRA_STATE.
Hypothesis SN : STEP ((waddr! (AddrU.f_deflate + 0xa9c)) : word) ((waddr! (AddrU.f_deflate + 0xc04)) : word) FN PN PC NAME_STATE.
Hypothesis SC : STEP ((waddr! (AddrU.f_deflate + 0xc04)) : word) ((waddr! (AddrU.f_deflate + 0xd50)) : word) FC PC PH COMMENT_STATE.
Hypothesis SH : STEP ((waddr! (AddrU.f_deflate + 0xd50)) : word) ((waddr! (AddrU.f_deflate + 0xe2c)) : word) FH PH (fun _ _ => True) HCRC_STATE.

(* ===== the chain: each state's walk, then the next state's, ending in the block part or a return ===== *)

(* the model's result from a state on *)
Definition res (r : deflate_state * option Z) : deflate_state * Z :=
  match r with (s, Some rc) => (s, rc) | (s, None) => live_blk flush s end.

(* each state's step: a return ends the call's REACH (+0xf4c, reach_x64), otherwise the next state's chain goes on;
   after HCRC, the block part over the state the header states leave (Defl6x_B.reach_bc74Y), whose bsafe the caller
   gives through the model (dsafe6x's bsafe clause over HX) *)
Lemma chain_H : forall regs0 R M0 M Y,
  DI M0 M Y -> HREGS R -> KEEP regs0 R -> ds_status Y = HCRC_STATE -> PH M0 Y ->
  (forall Yf, deflate_hcrc_state gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0xd50)) : word) M M0 (res (deflate_hcrc_state gzh Y)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6x_H ()) [] "#$vCp%1p%2p%3p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1!s4%9O1S1:O1S1;O2S1<Q1<Q1;g003LS1=Q!ss&!sU&pB1000S1>Q1>g003nS1?g005TS1@p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Ag0088S1Bf2f1f0O<g009NS1C!s],5flush!s[$f4O5S1Dg00:_S1Ef6f5O2g00<1S1Fg00<KS1Gg00<if3O1g00>IO3p,2PHf6f4O2Q1?Q!sO$?jS1H!s4$=Q1GO1O2S1Ig00@JS1Jp,3gzhf6!t%$B0S1K!sP-f0g00BPS1L!s_%4S1MO3g00C2g00D@p,3STSp,3FASp,3SLSp,3HUSp,3RLSO5!ux&!uK%f!sf$N!vi%i202YfpB1120g00EQf8g00F_S1O!x07!s%/9!wY%!s$3Q!s`31!s+4!s/51!y3+P!s|9!s$-3g00G=Q1IQ!vl$g00G[S1QQ1Ip,2FHf7O1Q!s5$f0Q!vd0g00H;S1Rf1g00I`S1S!tD%2g00J>Q!x3$J`S1TO2S1UO4!sd1f1Q!wE+i211bn0112100020!zR$Vi221xi232stn2001122000120123121S1WQ!x^$L5S1Xp,2fx!zqFf<f;g00MHS1YQ1:!v|-1!w&4!s2+1!s/-!vy'!s$'S1ZO1S1[!vz7S1\g00MkS1]O3S1^f9f:g00NGS1_f0O1O>i241ppB0124g00O_!wM$!z{'7O2S1`!s9$?Q1FQ1If1Q1MO3Q!z,'!z#%!sf%f1Q1Wp,5FH_eqf7f3O2S1aO6!sc+!xN%Q!xI-8O1Q1V!v{7!t58,2SHf;f:f9f8f7f6f4f3O8g00P;S1bQ!#3r%bQ!#3U&PUS1cg00Q0S1dg00R9S1eg00SKS1f!ww$f=Q!wM&\Q1]g00TRS1g!s7%O2dO3Q1;e!ww$U5S1hO5Q!s_'1g00VFS1ig00W^S1j!uQ%!uN%:O1O3S1kQ!xR3!xO51Q!x%;lQ1]Q!t[&l!t[+S1mO2f0Q1hO5O3Q1cQ!#6$GQ1AQ1Bf<f0g00X;S1n!t~4O<!st$!#6391O5S1o!sH$F!x1$kg00XXS1pO3!w7$?g00Y8S1qpB0!wy$0000f=Q!t81;!v8%rO2!xH%Q16Q15O1S1s!t#%g00YTS1t!tw$ZaS1uQ1s!vf$5!vf$3O1!v6'!s7+!v;&!sP2!|:%7!vm'v!s]-v!sX9!wX%4O1S1w!s[%x!s[-x!t5<!sS&y!sS-y!sS$g00[AS1zO3!s$&2Q!vN%F!#;Y$\SS1{f3f1O2S1|Q1{f?!s2%}O3!#7v&51r!{e$5O2!s$%i261M!}%$6O2i271R!s3$7O2Q!{k4!wv$dQ1e!zv+>Q1^f<Q!{21Q1iQ!{$1!wn&~!{$'lQ1]O3S20!z;^=f0Q1r!y}&!ya/~!v4&q!y&'!xz&Q1tf0Q!xp9!wP3v!s:6x!s:6y!s:&!wZ+S21!w]&S22!w`%Q!wR%@f1O2!wO'!wJ1!wE'!w@%Q!#8MM>f=Q1^f;f<Q1_!#5h4:!#5h;O1O>f0!xKA@Q1^f>!xKD=!xK$23Q!x=`?f0!~;2=!#3M,!xN-23!xN5!w12B!{]$24!w4A!up>AQ1^f?!up12!up5>!up%5!upa@!up4>!#6?D2O5!v1-5!v1?{f4f!zS${fC!v7%6!v7?!z=OB!vH&f@!z=8>!z=D!wB6CQ1^fA!wB14!wB5@!wB%7!wBaB!wB4@!wB-D!w%-7!w%A6!w%'E!~E=!ub5DQ1^fB!ub15!ub5A!ub%8!ub%1!ubZCf1!ub2A!y~E5!y~08!u{A7!u{'F!y~%9!u~7!yvOFfEQ1^fCfD!yv8B!yvD!w40FQ1^fD!w417!w45CO1O!#4{%3!w1ZFf4!w12D!w1E8!w1/!ta1!sd$!wBA:!wB'I!z?;!u;SGf5!u;2E!u;E9!u;=E!u;E;!u;'J!u;9!yROJfIQ1^fGfH!yR8F!yRD!vINIf7!vI2G!vIE<!vI=H!vIE>!vI'M!vI;!tH==!tH=I!tHC}Q1{fN!tB7!wcONfMQ1^fKfL!wc8J!wcD!uP:?!uP=L!uPB24Q1{fQ!uP9!sy9M!syC6Q1{fR!sy5!vIORfQQ1^fOfP!vI8N!vID!u/6O!u/C9Q1{fU!u/5g00]ZfUfTfEQ21fNf0g00_0S2:!#N'$_JS2;O2O7Q1EfUfEO2!t?%RO1!u1+O2S2<Q2:Q2<f0O!tA$2<!sM%SO1f0O3!u\-!sB,U!sB'!#UV5f2!#UOM!#8d1ZQ1^fX!#8d0K!#8d-f2!#8]&G!#8]'!~zNZfH!~z+f3!~s%!xlM]f\Q1^fZf[!xl2f4!xe>i284HDI1!ug$8i294Hms!s4%9i2:2HB!s2$:i2;2EF!s2$;f1!w:5XO1!#]}&Qf1f0O4!wG0!wA'!#^G-Q1Rf3Q!#^{'Q!#^i53!#^i+!#^d0!wtF]Q1^f[!wt1N!wt/!t~,3f2!t~$!x%$J!x%W]fK!x%+!s~,4f3O4!x6%!vK0]!vK/6!vKL8!vK,S2=!vN$S2>!vQ28!vQ,S2?!vTTbQ1^f`!vT1SQ1if2!v<%O!v<+!zXMdfcQ1^fafb!zX$!uU$3!uU59!xzA9!xz;O1O>!zo%!zi%!zc&4!w8/\!w8/5Q2;!w92!tZ37!tZ4!vXDaQ1^f_!v=$S2@!s=+RQ1iQ2;!v\%N!v\&g00_j!v^H!#:Q'ra!vk$p,2HFfcfSfafOf8f3fCf=OC!wUOcfS!#aV91!s54Z!#aQ/2A!s3/B!#a^+2B!#c;+Ofa!vn'GQ2=Q1TO4O>!#[iFV!te&!t$$O3S2CfR!zH11Q!#i351Q!tf/!sa&D!#OO%S2EO!#HcSd!#OR+G!uB,1Rf;!y,/TO4S2F!#CB'Eff!#L:$G!#>C&;Q1{!u%&!#`v'P!tr-HO2S2Ig00aAS2J!#4F&GQ!s{$1O3!sk<3!sk-KO2Q2Jg00bK!u9&O!#pa$2O1S2LO3S2M!#Pe&i2<2M'pB012<O2i2=2R!s4%=!yVOefdQ1^fbfc!v:0:!v:2!#[|DXQ2CfT!xP%!wmWf!wm;=!wm4N!wm-h!wm%O!wm,2IQ!wF0N!wF&!vX,!vR'!uD>YQ2CfU!zn12Q!zG-P!uXUg!uX;>!uX4Q!uX-if2O2S2R!zG02Q!z/%S!ub1Q!z&32Q!yj%!yQ$T!uw1!y=OifhQ1^fffgQ2Q!#Zb;[Q2CfW!vT14!vT/U!vTUi!vT;@!vT4V!vT-kf4O2S2W!vT04!vT&X!vT1V!vT34!vT/YO!#Zf;\Q2C!#Dr25Q2D!#ZJ%S2Z!ufUj!#ZM+!uf1A!uf4[!uf-lf5O2S2\!uf05!uf&]!uf1[!uf35!uf/^O!#ZNSmflQ1^fjfk!u$0B!#3K7!v`0^Q2CfZ!v`17Q2D!#Yy%S2_!v`Um!#Y|+!v`1D!v`4`!v`-of8O2S2a!v`08!v`&b!v`1`!v`38!v`/cO!#YoWn!#Yo+!u-1E!u-4d!u--pf9O2S2e!u-09!u-&f!u-1d!u-39!u-/g!xfSqfpQ1^fnfo!t~0F!xf8!v$Np!#YN+!v$1G!t$3!u},sf<O2S2h!u}0<!u}&i!u}0!sx/H!sx5!v?0<!v?/j!xE+Eftf=O2S2k!t>0=!t>&l!t><I!t>B=!t>/m!wUQuftQ1^frfs!tA0J!wU8Efvf?O2S2n!u80@!u8&o!u8<L!u8B@!u8/pO2!t,0A!t,&q!t,<M!t,BA!t,/r!v=OyfxQ1^fvfw!t?0N!v=8!t='C!u#&s!u#<O!u#BD!u#/tg00bhS2u!#GfC}Q1^f{!#B-+S2v!#3WR|!#<%:S!#3W3w!|X-~!#B1$x!x#,!#B12w!#B1;!#EW$fEQ2u!uO;|Q1^fz!#8A0F!#>c+O3S2y!u`S{!u`;R!u`4z!u`-}fFO2S2{!za0F!x`&|!uj1z!xF3F!xF/}!v#1fAg00cBS2~!us2{Q1^fy!#:z$30!s=+EQ2D!#uS%S31O3S3!#94SzfA!uy9Q!uy333O3O<S34!u|&|fEO2S35!u|0E!u|%36!u|0!sa$!tn$7!sQ0!v#+38O2S39O2S3:O2g00c]S3;Q1eQ!ud-lQ2Cfh!xp%31fIf=O6Q2~Q34Q3:f9!s1$5Q39f5!s1$7Q38!#\t%!s$+i2>3A2!#L^$>i2?4A1!s4&?!sQ$2n2001000010!#V\$000i2@1H!sK$@i2A3HK!sX%A!sX+1!sX3!sS'B3HD!sS%B!sSEC3Hms!s3$C!sS'1!sS<D2M!yJ%D!t#7!#`r$!sR'E2R!s2%E!sR?212@!#V@P!#[m$faQ1_Q2>O1O>S3<eQ3<e!t<$9!s+$:!s+$;Q!#Y~<1p!#Y~=f7!#[8+!#Yv=!#Yb21p!#Yb3d!#Yb]p,6MEMCPYp,6TFBITS!$Fc@p,3ASTp,3AFA!s2$Lp,3AHUp,3ARL!st%SETp,3TSBp,6TALIGNf8!#Zr,1f8Q2:Q1IQ2?O2O2f3!s5$?f8O2fCf=fXOV!#[7SmfOfag00fAS3=!$HQ'8O2!#Z:J20!#Z+&!#YIc!tO-;O2S3>!#6_&!#Y2-!#981!sK$!#98>!#WiXg00gTS3?!t_+:O2!#W`G0!#W`k!v+-=O2S3@!v++!#WI<!sK$!#WIV0!#WI&!#W5c!u,->O2S3A!u,+!#Vv,!#Vl1!sK$!u,$!#VWh!w~->!w~'!#Vc80!#Vc&!#VOc!un-@O2S3B!un+!#V8,!#V-1!sK$!un$!#Uq@0!#Uq&!#U]c!tt-AO2S3C!tt+!#UF,!#U<1!sK$!tt$!#U#`!w\-B!w\'!#Tq20!#Tq&!#T]c!u`-DO2S3D!u`+!#TF,!#T<1!sK$!u`$!#T#f!tP-EO2S3E!tP+!#Sh,!#S^1!sK$!tP$!#SI^!w0-F!w0'!#S;Z!u<-GO2!u9+!#R|,!#Rr1!sW-H!sW$!uE$!#RO'!#RF-!#R<1!s`-I!s`,!#Qq\!u}-J!u}&!#QZ-!#QP1!tL-L!tL,!#Q,/!#P{1!sX-M!sX,!#PXZ!t|-N!w{'!tD%s!tD;O!tD,tQ!#Op7!#OQa!tb-SO2S3!#o='!#O:=3F!#O:P!#Nba!tq-RO2S3G!tq+!#NK,!#NA1!sK$!tq$!#N+3Q2~Q!#MIa!t`-QO2S3H!#M;$IQ1cQ!#M2-!#M$2H!#M$&JQ!#Lk$KO2S3LO2Q!#Lf60!#Lf7IQ3L!#Lf+K!#Lf%J!#Lf5!ug$>!s+$!#LW=!#JO$!s+$!#LKC!s+$B!sLH!#L=C!s+$!#L7C!s+$!#L1~?!#L1$MeQ3M!#L15!$#W%1020101f3f2f1O!$%:O`f_Q1^f]f^!$%:+!$$p1Q1Rf5!#T$-!$%:45!$%:>!u-%8!u45!s+$1!s+$3!vb%i2F1d!$21%4!vg'F121f0fLf@f<O4!vq$;i2G2p!v}%Gi2H3HK1!s3$Hi2I4Hfr!s|%Ii2J2_!#S-$J!#RLDK4HRG!s`%K!y\H8!sLH9!#SADL2M!tF%L!#SADM2R!sR%M!sR=i2N1e!v/$N!s+$:Q1`Q1aO6i2O3H!#T%%O!s+$:i2P3HPr!s3$Pi2Q3Hst!s3$Qi2R2HK!s2$Ri2S3HRG!s3$Si2T3HDI!s3$Ti2U1Y!s1$U!s+$6i2V2M!t1%V!s+$7i2W5regs!s;%Wo").
Qed.

Lemma chain_C : forall regs0 R M0 M Y,
  DI M0 M Y -> HREGS R -> KEEP regs0 R -> ds_status Y = COMMENT_STATE -> PC M0 Y ->
  (forall Yf, from_comment gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0xc04)) : word) M M0 (res (from_comment gzh Y)).
Proof.
  intros regs0 R M0 M Y HDI HRG HK Hst HPr HB HR0.
  unfold from_comment in HB |- *. rewrite (FC_eq Y Hst) in HB |- *.
  destruct (SC R M0 M Y HDI HRG Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & HPn & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  pose proof (FC_st Y Hst) as Est.
  destruct (FC Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpc in Hms1; cbv iota in HB |- *.
  - unfold res. pose proof (reach_x64 regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - pose proof (chain_H regs0 R1 M0 M1 st HDI1 HRG1 HK1 (Est eq_refl) (HPn eq_refl) HB HR0). reach_step Hms1.
Qed.

Lemma chain_N : forall regs0 R M0 M Y,
  DI M0 M Y -> HREGS R -> KEEP regs0 R -> ds_status Y = NAME_STATE -> PN M0 Y ->
  (forall Yf, from_name gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0xa9c)) : word) M M0 (res (from_name gzh Y)).
Proof.
  intros regs0 R M0 M Y HDI HRG HK Hst HPr HB HR0.
  unfold from_name in HB |- *. rewrite (FN_eq Y Hst) in HB |- *.
  destruct (SN R M0 M Y HDI HRG Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & HPn & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  pose proof (FN_st Y Hst) as Est.
  destruct (FN Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpc in Hms1; cbv iota in HB |- *.
  - unfold res. pose proof (reach_x64 regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - pose proof (chain_C regs0 R1 M0 M1 st HDI1 HRG1 HK1 (Est eq_refl) (HPn eq_refl) HB HR0). reach_step Hms1.
Qed.

Lemma chain_E : forall regs0 R M0 M Y,
  DI M0 M Y -> HREGS R -> KEEP regs0 R -> ds_status Y = EXTRA_STATE -> PE M0 Y ->
  (forall Yf, from_extra gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0x864)) : word) M M0 (res (from_extra gzh Y)).
Proof.
  intros regs0 R M0 M Y HDI HRG HK Hst HPr HB HR0.
  unfold from_extra in HB |- *. rewrite (FE_eq Y Hst) in HB |- *.
  destruct (SE R M0 M Y HDI HRG Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & HPn & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  pose proof (FE_st Y Hst) as Est.
  destruct (FE Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpc in Hms1; cbv iota in HB |- *.
  - unfold res. pose proof (reach_x64 regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - pose proof (chain_N regs0 R1 M0 M1 st HDI1 HRG1 HK1 (Est eq_refl) (HPn eq_refl) HB HR0). reach_step Hms1.
Qed.

(* ===== +0x154: the entry status's way into the chain ===== *)

(* what the header part needs at the state after the front, by its status (the walk it starts with) *)
Definition HOK (m1 : word -> option byte) (X : deflate_state) : Prop :=
  (ds_status X = GZIP_STATE -> PG m1 X /\ PE m1 (Defl6x_1.gzx_st gzh X))
  /\ (ds_status X = EXTRA_STATE -> PE m1 X) /\ (ds_status X = NAME_STATE -> PN m1 X)
  /\ (ds_status X = COMMENT_STATE -> PC m1 X) /\ (ds_status X = HCRC_STATE -> PH m1 X).

Lemma reach_hdr : forall regs0 R M0 M X,
  DI M0 M X -> HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status X) -> getr R 10 = zw strm ->
  hstat (ds_status X) -> (ds_status X = GZIP_STATE -> ds_gzhead X <> 0) -> HOK M0 X ->
  (forall Yf, hdr_x gzh X = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0x150)) : word) M M0 (res (hdr_x gzh X)).
Proof.
  intros regs0 R M0 M X HDI HRG HK P13 P10 Hst Hg (HG & HE & HN & HC & HH0) HB HR0.
  unfold hdr_x in HB |- *.
  destruct (Z.eqb_spec (ds_status X) GZIP_STATE) as [E57|N57].
  - (* GZIP_STATE with a record: +0x264, W1, then EXTRA_STATE's chain *)
    rewrite (Defl6x_1.gzx_st_eq gzh X (Hg E57)) in HB |- *. cbv iota beta in HB |- *.
    destruct (HG E57) as (HPG & HPE).
    rewrite E57 in P13. unfold GZIP_STATE in P13.
    destruct (d57_blk R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
    destruct (SG R1 M0 M X HDI HRG1 A13 A10 HPG) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
    assert (Es : ds_status (Defl6x_1.gzx_st gzh X) = EXTRA_STATE) by reflexivity.
    pose proof (chain_E regs0 R2 M0 M2 _ HDI2 HRG2 HK2 Es HPE HB HR0).
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12. reach_step Hms12.
  - (* a header state: +0x154 -> +0x854 -> the state's body, then its chain *)
    cbv iota beta in HB |- *.
    assert (Hx : Defl6x_0.hst (ds_status X)).
    { unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hst, N57.
      unfold Defl6x_0.hst. lia. }
    destruct (dhx_blk R M (ds_status X) HRG P13 Hx) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    destruct (hd_blk R1 M (ds_status X) HRG1 A13 Hx) as (R2 & Hms2 & HRG2 & B13 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12.
    unfold Defl6x_0.hd_pc in Hms12.
    unfold Defl6x_0.hst in Hx. destruct Hx as [E|[E|[E|E]]]; rewrite E in Hms12; cbn [Z.eqb Pos.eqb] in Hms12.
    + pose proof (chain_E regs0 R2 M0 M X HDI HRG2 HK2 E (HE E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_N regs0 R2 M0 M X HDI HRG2 HK2 E (HN E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_name in HB |- *. rewrite (name_other gzh X ltac:(rewrite E; unfold NAME_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_C regs0 R2 M0 M X HDI HRG2 HK2 E (HC E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_name in HB |- *. rewrite (name_other gzh X ltac:(rewrite E; unfold NAME_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_comment in HB |- *. rewrite (comment_other gzh X ltac:(rewrite E; unfold COMMENT_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_H regs0 R2 M0 M X HDI HRG2 HK2 E (HH0 E) HB HR0). reach_step Hms12.
Qed.

End Walk.
End FXG.
