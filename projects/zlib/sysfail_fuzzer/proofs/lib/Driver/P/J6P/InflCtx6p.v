(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflCtx6p to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/InflCtx6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflInvC.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.    
Import ListNotations.
Local Open Scope Z_scope.
 
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
 
 

Definition pc6p_inflate : Z := AddrPS.f_inflate.     
Definition pc6p_disp : Z := (addr! (AddrPS.f_inflate + 0x16c)).        
      
     
    
Definition pc6p_leave : Z := (addr! (AddrPS.f_inflate + 0x1b70)).       
Definition pc6p_ret : Z := (addr! (AddrPS.f_inflate + 0x1cfc)).         
Definition pc6p_mem : Z := (addr! (AddrPS.f_inflate + 0x1ca0)).         
Definition pc6p_need_dict : Z := (addr! (AddrPS.f_inflate + 0x1d84)).   
Definition INF_FRAME : Z := 224.           
Definition INF_SCRATCH : Z := 192.         

 
Definition saved_slots : list (Z * Z) :=
  [(1, 216); (8, 208); (9, 200); (18, 192); (19, 184); (20, 176); (21, 168); (22, 160); (23, 152);
   (24, 144); (25, 136); (26, 128); (27, 120)].    

 
Definition msg6p_addr (m : Z) : Z :=
  if m =? MSG_NULL then 0
  else if m =? MSG_incorrect_header_check then AddrPS.d_lit_imsg_incorrect_header_check
  else if m =? MSG_unknown_compression_method then AddrPS.d_lit_imsg_unknown_compression_method
  else if m =? MSG_invalid_window_size then AddrPS.d_lit_imsg_invalid_window_size
  else if m =? MSG_unknown_header_flags_set then AddrPS.d_lit_imsg_unknown_header_flags_set
  else if m =? MSG_header_crc_mismatch then AddrPS.d_lit_imsg_header_crc_mismatch
  else if m =? MSG_invalid_block_type then AddrPS.d_lit_imsg_invalid_block_type
  else if m =? MSG_invalid_stored_block_lengths then AddrPS.d_lit_imsg_invalid_stored_block_lengths
  else if m =? MSG_too_many_length_or_distance_symbols then AddrPS.d_lit_imsg_too_many_length_or_distance_symbols
  else if m =? MSG_invalid_code_lengths_set then AddrPS.d_lit_imsg_invalid_code_lengths_set
  else if m =? MSG_invalid_bit_length_repeat then AddrPS.d_lit_imsg_invalid_bit_length_repeat
  else if m =? MSG_invalid_code_missing_end_of_block then AddrPS.d_lit_imsg_invalid_code_missing_end_of_block
  else if m =? MSG_invalid_literal_lengths_set then AddrPS.d_lit_imsg_invalid_literal_lengths_set
  else if m =? MSG_invalid_distances_set then AddrPS.d_lit_imsg_invalid_distances_set
  else if m =? MSG_invalid_literal_length_code then AddrPS.a_inflate_18
  else if m =? MSG_invalid_distance_code then AddrPS.a_inflate_16
  else if m =? MSG_invalid_distance_too_far_back then AddrPS.a_inflate_17
  else if m =? MSG_incorrect_data_check then AddrPS.d_lit_imsg_incorrect_data_check
  else if m =? MSG_incorrect_length_check then AddrPS.d_lit_imsg_incorrect_length_check
  

  else if m =? MSG_ERR Z_NEED_DICT then AddrPS.d_lit_zerr_need_dictionary
  else if m =? MSG_ERR Z_STREAM_END then AddrPS.d_lit_zerr_stream_end
  else if m =? MSG_ERR Z_ERRNO then AddrPS.d_lit_zerr_file_error
  else if m =? MSG_ERR Z_STREAM_ERROR then AddrPS.d_lit_zerr_stream_error
  else if m =? MSG_ERR Z_DATA_ERROR then AddrPS.d_lit_zerr_data_error
  else if m =? MSG_ERR Z_MEM_ERROR then AddrPS.d_lit_zerr_insufficient_memory
  else if m =? MSG_ERR Z_BUF_ERROR then AddrPS.d_lit_zerr_buffer_error
  else if m =? MSG_ERR (-6) then AddrPS.d_lit_zerr_incompatible_version
  else 0.

 
 
 

 
Definition IMG6P_TOP : Z := AddrPS.img_hi.
Definition offimg (a n : Z) : Prop := a + n <= AddrPS.img_lo \/ IMG6P_TOP <= a.
 
Definition offrod (a n : Z) : Prop := a + n <= AddrPS.img_lo \/ AddrPS.a___init_ssp_1 <= a.

 

 
Record icv : Type := ICV {
  cv_sp : Z; cv_R0 : bvmap 5 word; cv_ZP : Z; cv_S : Z; cv_I0 : Z; cv_P0 : Z; cv_WB : Z;
  cv_NI : Z; cv_NO : Z; cv_WN : Z; cv_flush : Z; cv_TOT0 : Z; cv_fa : Z; cv_ff : Z; cv_opq : Z; cv_hd : Z }.

Section Ctx.
  Variable v : icv.
  Local Abbreviation sp := (cv_sp v). Local Abbreviation R0 := (cv_R0 v). Local Abbreviation ZP := (cv_ZP v).
  Local Abbreviation S := (cv_S v). Local Abbreviation I0 := (cv_I0 v). Local Abbreviation P0 := (cv_P0 v).
  Local Abbreviation WB := (cv_WB v). Local Abbreviation NI := (cv_NI v). Local Abbreviation NO := (cv_NO v).
  Local Abbreviation WN := (cv_WN v). Local Abbreviation flush := (cv_flush v). Local Abbreviation TOT0 := (cv_TOT0 v).
  Local Abbreviation FA := (cv_fa v). Local Abbreviation FF := (cv_ff v). Local Abbreviation OPQ := (cv_opq v).

  Record ictx : Prop := ICTX {
    ic_ret : ret_ok (getr R0 1);
     
    ic_sp : IMG6P_TOP + INF_FRAME + INF_SCRATCH <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0;
    ic_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63 /\ ZP mod 8 = 0;
    ic_S : 0 < S /\ S + 7176 < 2 ^ 63 /\ S mod 16 = 0;
    ic_I0 : 0 < I0 /\ I0 + NI < 2 ^ 63 /\ 4 <= NI < 2 ^ 31;
    ic_P0 : 0 < P0 /\ P0 + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31;
    ic_WB : 0 <= WB /\ WB + WN < 2 ^ 63 /\ (WN = 0 /\ WB = 0 \/ 0 < WN <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0);
    ic_flush : 0 <= flush <= 6;
    ic_TOT0 : 0 <= TOT0 < 2 ^ 64;
    ic_hooks : 0 <= FA < 2 ^ 64 /\ 0 <= FF < 2 ^ 64 /\ 0 <= OPQ < 2 ^ 64;
     
    ic_nofast : True;
     
    ic_o_Z : offimg ZP 112;
    ic_o_S : offimg S 7176;
    ic_o_I : 0 < NI -> offimg I0 NI;
    ic_o_P : 0 < NO -> offimg P0 NO
      \/ (AddrPS.a___init_ssp_1 + 8 <= P0 /\ P0 + NO <= AddrPS.img_hi
          /\ (P0 + NO <= AddrPS.d_aef_ext \/ AddrPS.d_aef_ext_len + 8 <= P0)
          /\ (P0 + NO <= AddrPS.d_builtin_tls + 36 \/ AddrPS.d_builtin_tls + 40 <= P0)
          /\ (P0 + NO <= AddrPS.d___stack_chk_guard \/ AddrPS.d___stack_chk_guard + 8 <= P0)
          /\ (P0 + NO <= AddrPS.d___libc \/ AddrPS.d___malloc_context + 928 <= P0));
    ic_o_W : offimg WB WN;
     
    ic_d_fZ : sep (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) ZP 112;
    ic_d_fS : sep (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) S 7176;
    ic_d_fI : 0 < NI -> sep (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) I0 NI;
    ic_d_fP : 0 < NO -> sep (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) P0 NO;
    ic_d_fW : sep (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) WB WN;
    ic_d_ZS : sep ZP 112 S 7176;
    ic_d_ZI : sep ZP 112 I0 NI;
    ic_d_ZO : sep ZP 112 P0 NO;
    ic_d_ZW : sep ZP 112 WB WN;
    ic_d_SI : 0 < NI -> sep S 7176 I0 NI;
    ic_d_SP : 0 < NO -> sep S 7176 P0 NO;
    ic_d_SW : sep S 7176 WB WN;
    ic_d_IP : sep I0 NI P0 NO;
    ic_d_IW : 0 < NI -> sep I0 NI WB WN;
    ic_d_PW : 0 < NO -> sep P0 NO WB WN;
     
    ic_sp47 : sp <= 2 ^ 47;
    ic_Sbelow : S + 7176 <= sp - INF_FRAME - INF_SCRATCH
  }.

   
  Lemma ic_o_P_lo : ictx -> 0 < NO -> offrod P0 NO.
  Proof.
    intros CX HN. unfold offrod. destruct (ic_o_P CX HN) as [[H|H]|(H & _)]; unfold IMG6P_TOP in *; clear - H; lia.
  Qed.

 
 
 

   
  Definition izs6p (M : word -> option byte) (c : icall) : Prop :=
    cell DPSImg.psegsS M (ZP + 0) 8 (I0 + ic_next_in c) /\ cell DPSImg.psegsS M (ZP + 8) 4 (ic_avail_in c)
    /\ cell DPSImg.psegsS M (ZP + 16) 8 (ic_total_in c)
    /\ cell DPSImg.psegsS M (ZP + 24) 8 (P0 + ic_next_out c) /\ cell DPSImg.psegsS M (ZP + 32) 4 (ic_avail_out c)
    /\ cell DPSImg.psegsS M (ZP + 40) 8 (ic_total_out c)
    /\ cell DPSImg.psegsS M (ZP + 48) 8 (msg6p_addr (ic_msg c))
    /\ cell DPSImg.psegsS M (ZP + 56) 8 S
    /\ cell DPSImg.psegsS M (ZP + 64) 8 FA /\ cell DPSImg.psegsS M (ZP + 72) 8 FF /\ cell DPSImg.psegsS M (ZP + 80) 8 OPQ
    /\ cell DPSImg.psegsS M (ZP + 96) 8 (ic_adler c)
    /\ cell DPSImg.psegsS M (ZP + 88) 4 (ic_data_type c).

   
  Definition iframe6p (M : word -> option byte) : Prop :=
    (forall r o, In (r, o) saved_slots -> cell DPSImg.psegsS M (sp - INF_FRAME + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 104) 8 flush          
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 96) 8 ZP              
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 88) 8 (-16180)        
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 72) 8 16209           
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 56) 8 (NI - IPAD)              
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 48) 8 (S + 7160)      
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 40) 8 (flush - 5)     
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 32) 8 (S + 160)       
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 24) 8 (S + 808)       
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 16) 8 (S + 1384)      
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 8) 8 (S + 136)        
    /\ cell DPSImg.psegsS M (sp - INF_FRAME + 0) 8 (S + 140).       
   

   
  Record LMEM (w : iw) (M : word -> option byte) : Prop := LM {
     
    lm_rod : rod6p_clear M;
     
    lm_sc : is6_scalars M S (ISP ZP WB) (iset_head (w_s w) (cv_hd v));
    lm_lens : cells DPSImg.psegsS M (S + 168) 2 2 320 (arr_get (is_lens (w_s w)));
    lm_work : cells DPSImg.psegsS M (S + 808) 2 2 288 (arr_get (is_work (w_s w)));
    lm_codes : cells DPSImg.psegsS M (S + 1384) 4 4 1444 (arr_get (is_codes (w_s w)));
    lm_win : WN <> 0 -> cells DPSImg.psegsS M WB 1 1 WN (arr_get (is_window (w_s w)));
     
    lm_in : cells DPSImg.psegsS M I0 1 1 NI (arr_get (ic_input (w_c w)));
    lm_out : cells DPSImg.psegsS M P0 1 1 (ir_put (w_r w)) (arr_get (ic_outbuf (w_c w)));
     
    lm_zs : izs6p M (w_c w);
     
    lm_fr : iframe6p M;
     
    lm_outc : cell DPSImg.psegsS M (sp - INF_FRAME + 80) 8 (ir_out (w_r w));
     
    lm_map_f : mapped M (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH);
    lm_map_Z : mapped M ZP 112;
    lm_map_S : mapped M S 7176;
    lm_map_P : mapped M P0 NO;
    lm_map_W : WN <> 0 -> mapped M WB WN }.

   
  Definition live_mode (m : Z) : Prop := m <> SYNC.
  Definition bk_ok (m bk : Z) : Prop := (m = LENEXT -> 0 <= bk <= 64) /\ (m = DIST -> 0 <= bk <= 128).
  Definition fl_guard (m m' : Z) : Z := if m' =? FLAGS then m else 0.

   
  Definition LX (w : iw) : Prop :=
    let s := w_s w in let c := w_c w in let r := w_r w in
    (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s))
     \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
    /\ (((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23) /\ (WN = 0 \/ (1 <= is_wbits s /\ WN = 2 ^ is_wbits s))) /\ live_mode (is_mode s)
    /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r = ir_left r)
        \/ (is_flags s = -1 /\ is_wrap s = 0)
        \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
    /\ ir_in r = NI /\ - 2 ^ 31 <= ir_ret r < 2 ^ 31
    /\ - 1 <= ic_msg c <= 27
    /\ (is_havedict s = 0 \/ is_havedict s = 1)
    /\ bk_ok (is_mode s) (is_back s)
    /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).

   
   
  Definition LFIX (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (sp - INF_FRAME) /\ getr R 8 = zw S /\ getr R 10 = zw ZP /\ getr R 11 = zw flush
    /\ getr R 22 = zw (S + 168) /\ getr R 31 = zw (-16180) /\ getr R 29 = zw 30 /\ getr R 25 = zw A6P_JTAB
    /\ getr R 20 = zw 16209
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.
   
  Definition LVARS (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 18 = zw (ir_have r) /\ getr R 19 = zw (P0 + ir_put r) /\ getr R 1 = zw (ir_left r)
    /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r)
    /\ getr R 27 = zw (I0 + ir_next r).

   
  Definition LREG_arm (w : iw) (R : bvmap 5 word) : Prop :=
    LFIX R /\ LVARS w R /\ (is_mode (w_s w) = BAD -> getr R 9 = zw (-3)).

   
  Definition LREG_leave (w : iw) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (sp - INF_FRAME) /\ getr R 8 = zw S /\ getr R 10 = zw ZP /\ getr R 11 = zw flush
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
    /\ LVARS w R /\ getr R 9 = zw (ir_ret (w_r w)).

   
  Definition LREG_ret (rc : Z) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (sp - INF_FRAME) /\ getr R 21 = zw rc /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.

   
  Definition same_blocks (s s' : inflate_state) : Prop :=
    is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s /\ is_wbits s * is_wbits s' = is_wbits s * is_wbits s.

   
  Definition MFRAME (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp) -> ~ (S <= bv_unsigned x < S + 7176) ->
          ~ (ZP <= bv_unsigned x < ZP + 112) -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1) ->
          M' x = M x).

 
 
 

   
  Inductive bkind : Type :=
    | BK_ARM (m : Z)             
    | BK_LEAVE                   
    | BK_RET (rc : Z).           

 
   
  Definition RETC (w : iw) (M : word -> option byte) : Prop := cell DPSImg.psegsS M (sp - INF_FRAME + 64) 8 (ir_ret (w_r w)).

   
  Definition ENTRY (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEM w M /\ RETC w M /\ LX w /\ LREG_arm w R.

   
  Definition loop_post (w0 : iw) (stop : istop) (w' : iw) (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    LMEM w' M' /\ LX w' /\ same_blocks (w_s w0) (w_s w')
    /\ match stop with
       | SLeave => LREG_leave w' R'
       | SRet rc => LREG_ret rc R' /\ rc <> Z_OK /\ - 2 ^ 31 <= rc < 2 ^ 31
                    /\ ic_next_out (w_c w') = ir_put (w_r w')
            
       end.
  Definition stop_pc (stop : istop) : Z := match stop with SLeave => pc6p_leave | SRet _ => pc6p_ret end.

   
  Definition arm_post (w : iw) (M : word -> option byte) (res : ares unit)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match res with
    | ARun _ w' => pc' = arm6p_pc (is_mode (w_s w')) /\ ENTRY w' R' M'
                   /\ same_blocks (w_s w) (w_s w') /\ MFRAME (ir_put (w_r w)) (ir_put (w_r w')) M M'
    | ALeave w' => pc' = pc6p_leave /\ loop_post w SLeave w' R' M' /\ MFRAME (ir_put (w_r w)) (ir_put (w_r w')) M M'
    

    | ARet rc w' => pc' = pc6p_ret /\ loop_post w (SRet rc) (InflCallC.ndfix rc w') R' M'
                    /\ MFRAME (ir_put (w_r w)) (ir_put (w_r w')) M M'
    end.
End Ctx.

 
 
 

Section Stmts.
   
  Definition arm_stmt (m : Z) : Prop :=
    forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictx v ->
      is_mode (w_s w) = m ->
      ENTRY v w R M ->
      pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
      exists R' M' pc',
        msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (arm6p_pc m)) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
        /\ arm_post v w M (dispatch ivar_16 (cv_flush v) w) R' M' pc'.

  Definition arm_stmt0 (m : Z) : Prop :=
    forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      cv_hd v = 0 ->
      ictx v ->
      is_mode (w_s w) = m ->
      ENTRY v w R M ->
      pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
      exists R' M' pc',
        msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (arm6p_pc m)) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
        /\ arm_post v w M (dispatch ivar_16 (cv_flush v) w) R' M' pc'.
  Lemma arm_stmt0_of : forall m, arm_stmt m -> arm_stmt0 m.
  Proof. intros m H v w R M _. exact (H v w R M). Qed.

   
  Definition loop_stmt : Prop :=
    forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictx v ->
      cv_hd v = 0 ->
      ENTRY v w R M ->
      pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
      let '(stop, w') := inf_loop ivar_16 (cv_flush v) w in
      exists R' M',
        msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (arm6p_pc (is_mode (w_s w)))) M s6p_rom) (mkst R' (Z_to_bv 64 (stop_pc stop)) M' s6p_rom)
        /\ loop_post v w stop (InflCallC.lfix stop w') R' M'    
        /\ MFRAME v (ir_put (w_r w)) (ir_put (w_r w')) M M'.
End Stmts.

 
 
 
Lemma wrap15_eqb0 : forall w, w = 5 \/ w = 1 -> (w =? 0) = false.
Proof. intros w [-> | ->]; reflexivity. Qed.
Lemma wrap15_ne0 : forall w, w = 5 \/ w = 1 -> w <> 0.
Proof. intros w [-> | ->]; discriminate. Qed.
Lemma wrap15_and2 : forall w, w = 5 \/ w = 1 -> (Z.land w 2 =? 0) = true.
Proof. intros w [-> | ->]; reflexivity. Qed.
Lemma wrap15_and1 : forall w, w = 5 \/ w = 1 -> (Z.land w 1 =? 0) = false.
Proof. intros w [-> | ->]; reflexivity. Qed.
 
Lemma wrap15_range : forall w, w = 5 \/ w = 1 -> 0 <= w < 8.
Proof. intros w [-> | ->]; lia. Qed.
End FXG.
