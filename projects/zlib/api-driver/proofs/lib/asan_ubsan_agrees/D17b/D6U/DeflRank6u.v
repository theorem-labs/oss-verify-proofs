(*         (ZD2_U, DFACTS6x's RANK / FINISH-with-input calls,           ;           items (d) / (e),             's F0b
   finding       ): deflate() on the dsl ubsan image (D6U) at the two call classes SAFEG6x and        's SAFEE leave:
   - (d) the RANK test's return (pending 0, no input, RANK flush <= RANK last_flush, flush <> Z_FINISH) at any status
     but FINISH_STATE: + 0x88 .. + 0x150 (Defl6u_E8.prob_blkh), Defl6u_E8.rerr_blk (ERR_RETURN(Z_BUF_ERROR));
   - (e) FINISH_STATE with input and flush = Z_FINISH: the front (flush_pending when pending <> 0, and its Z_OK return
     if that fills the output), then + 0x164's test and ERR_RETURN(Z_BUF_ERROR) (finin_blk, the + 0x134 code).
   The prologue is        's DeflEarly6u.pro_e (every status), the epilogue Defl6u_1.epi_blk, the post
   Defl6u_E8M.DI_fin. The statement is        's deflate_run6uge (the message pointers) at SAFER. The kit preamble
   (abbreviations and tactics) is Defl6x_M's, copied. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflEarly6u Defl6xApi TrSmall6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateHdr1 RefDeflateHdr2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8M Defl6x_0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6x_B.
Import ListNotations.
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
  intros ROM MEMCPY TFBITS HRL. unfold DeflEarly6u.deflate_run6uge.
  intros mem S p zp ds flush ra sp regs gzh E N C HL HROMC HP HI HMS HMB Hret HZR HROM _ [HWF HC] P10 P11 P2 P1.
  assert (HK6 : 0 <= DEFL_FR6u <= DEFL_K6u) by (unfold DEFL_K6u, DEFL_FR6u; lia).
  assert (Hfl : 0 <= flush <= 5)
    by (destruct HC as [(_ & _ & Hf & _)|(_ & Hf & _)]; [exact Hf | rewrite Hf; unfold Z_FINISH; lia]).
  pose (HF := {| dfh_K := {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF;
                             dsh_rom := HROM; dsh_roml := HRL; dsh_K := HK6 |};
                 dfh_P := HP; dfh_I := HI; dfh_img := HROMC |}).
  assert (POST : forall e : deflate_state * Z, deflate_core_g gzh ds flush = e ->
    (exists R m',
       msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
       /\ ZR6u m' S p zp (fst e) /\ getr R 10 = zw (snd e) /\ getr R 2 = zw sp
       /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
       /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst e)))))) mem m'
       /\ rod6u m' /\ ROM m' /\ (forall x, mem x <> None -> m' x <> None) /\ lzk ds (fst e) /\ getr R 1 = ra) ->
    exists R m',
      msteps s6u_segs (mkst regs (zw A6U_DEFLATE) mem s6u_rom) (mkst R ra m' s6u_rom)
      /\ ZR6u m' S p zp (fst (deflate_core_g gzh ds flush))
      /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
      /\ rod6u m' /\ ROM m' /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (deflate_core_g gzh ds flush))
      /\ getr R 1 = ra).
  { intros e Ee H. rewrite Ee. unfold A6U_DEFLATE.
    replace (zw AddrU.f_deflate) with ((waddr! AddrU.f_deflate) : word) by (apply bv_eq; reflexivity). exact H. }
  destruct HC as [(Hst & N666 & Hf & Hf4 & Hao & Hai & Hpd & Hni & Hil & Hlf & Hrk)
                 |(Hst & Hf4 & Hao & Hai & Hpd & Hni & Hil & Hlf & Hf2)].
  - apply (POST _ (core_rank gzh ds flush Hst N666 Hf ltac:(lia) Hrk)).
    apply (run_of_reach ROM mem S p zp ds flush ra sp HF regs _ Hst Hfl P10 P11 P2 P1).
    intros R1 M1 HDI1 HR1 A8 A2 A10 A11 A13 HK1.
    exact (reach_rank ROM mem S p zp ds flush ra sp HF regs R1 M1 Hf ltac:(unfold Z_FINISH in Hf4; exact Hf4)
             ltac:(unfold FINISH_STATE in N666; exact N666)
             ltac:(destruct Hst as [Es|[Es|[Es|[Es|[Es|[Es|[Es|Es]]]]]]]; rewrite Es; lia)
             Hao Hai Hpd Hni Hil Hlf Hrk HMB HDI1 HR1 A8 A2 A10 A11 A13 HK1).
  - assert (Ef : flush = 4) by (rewrite Hf4; reflexivity).
    assert (Ecore : deflate_core_g gzh ds flush = FINR ds flush).
    { unfold FINR. rewrite Ef.
      apply core_finin; [exact Hst | lia | lia |].
      intros Hq. destruct (Hf2 Hq) as (_ & _ & _ & Est2 & Eai2). rewrite Ef in Est2, Eai2. split; assumption. }
    apply (POST _ Ecore).
    apply (run_of_reach ROM mem S p zp ds flush ra sp HF regs _
             ltac:(rewrite Hst; unfold DeflEarly6u.dstat_any, FINISH_STATE; tauto) Hfl P10 P11 P2 P1).
    intros R1 M1 HDI1 HR1 A8 A2 A10 A11 A13 HK1.
    exact (reach_finin ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs R1 M1 Ef
             ltac:(unfold FINISH_STATE in Hst; exact Hst) Hao Hai Hpd Hni Hil Hlf Hf2 HMB HDI1 HR1 A8 A2 A10 A11 A13 HK1).
Qed.

(** at ROM6u, the instance DRG's twin *)
Theorem deflate_run6uge_rank_U6 : DeflEarly6u.deflate_run6uge ROM6u SAFER.
Proof. exact (deflate_run6uge_rank ROM6u memcpy_run6u_ok TrSmall6u.tr_flush_bits_run6u_ok rom_local6u_ok). Qed.
End FXG.
