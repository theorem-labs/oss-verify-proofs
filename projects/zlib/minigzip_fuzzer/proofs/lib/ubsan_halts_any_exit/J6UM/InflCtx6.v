(* [comment removed for export] *)
(* sizeof_args: 7160 -> 7176 (zl14-ubsan) *)
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import IS6 InflRod6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require Import InflInvC.   (* E9p (      ): pinvc *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateNoUnder.   (* P4c (pc-inflate U5, from J6P/InflCtx6p): NU *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition pc6_inflate : Z := AddrU.f_inflate.    (* [comment removed for export] *)
Definition pc6_disp : Z := (addr! (AddrU.f_inflate + 0x170)).       (* [comment removed for export] *)
(* [comment removed for export] *)    (* [comment removed for export] *)
(* [comment removed for export] *) (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
(* [comment removed for export] *) (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
Definition pc6_leave : Z := (addr! (AddrU.f_inflate + 0x25f8)).      (* [comment removed for export] *)
Definition pc6_ret : Z := (addr! (AddrU.f_inflate + 0x27dc)).        (* [comment removed for export] *)
(* [comment removed for export] *)   (* [comment removed for export] *)
Definition pc6_mem : Z := (addr! (AddrU.f_inflate + 0x276c)).        (* [comment removed for export] *)
Definition pc6_need_dict : Z := (addr! (AddrU.f_inflate + 0x2564)).  (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
Definition INF_FRAME : Z := 256.          (* [comment removed for export] *)
Definition INF_SCRATCH : Z := 208.        (* [comment removed for export] *)

(* [comment removed for export] *)
Definition saved_slots : list (Z * Z) :=
  [(1, 248); (8, 240); (9, 232); (18, 224); (19, 216); (20, 208); (21, 200); (22, 192); (23, 184);
   (24, 176); (25, 168); (26, 160); (27, 152)].   (* [comment removed for export] *)

(* [comment removed for export] *)
Definition msg6_addr (m : Z) : Z :=
  if m =? MSG_NULL then 0
  else if m =? MSG_incorrect_header_check then AddrU.a_inflate_11
  else if m =? MSG_unknown_compression_method then AddrU.a_inflate_6
  else if m =? MSG_invalid_window_size then AddrU.a_inflate_19
  else if m =? MSG_unknown_header_flags_set then AddrU.a_inflate_2
  else if m =? MSG_header_crc_mismatch then AddrU.a_inflate_15
  else if m =? MSG_invalid_block_type then AddrU.a_inflate_8
  else if m =? MSG_invalid_stored_block_lengths then AddrU.a_inflate_5
  else if m =? MSG_too_many_length_or_distance_symbols then AddrU.a_inflate_7
  else if m =? MSG_invalid_code_lengths_set then AddrU.a_inflate_3
  else if m =? MSG_invalid_bit_length_repeat then AddrU.a_inflate_20
  else if m =? MSG_invalid_code_missing_end_of_block then AddrU.a_inflate_9
  else if m =? MSG_invalid_literal_lengths_set then AddrU.a_inflate_4
  else if m =? MSG_invalid_distances_set then AddrU.a_inflate_12
  else if m =? MSG_invalid_literal_length_code then AddrU.a_inflate_18
  else if m =? MSG_invalid_distance_code then AddrU.a_inflate_17
  else if m =? MSG_invalid_distance_too_far_back then AddrU.a_inflate_16
  else if m =? MSG_incorrect_data_check then AddrU.a_inflate_14
  else if m =? MSG_incorrect_length_check then AddrU.a_inflate_13
  (* FP1 (       10-30): zmsgU's z_errmsg rows, so msg6_addr is zmsgU's value on its whole domain *)
  else if m =? MSG_ERR Z_NEED_DICT then AddrU.d_lit_zerr_need_dictionary
  else if m =? MSG_ERR Z_STREAM_END then AddrU.d_lit_zerr_stream_end
  else if m =? MSG_ERR Z_ERRNO then AddrU.d_lit_zerr_file_error
  else if m =? MSG_ERR Z_STREAM_ERROR then AddrU.d_lit_zerr_stream_error
  else if m =? MSG_ERR Z_DATA_ERROR then AddrU.d_lit_zerr_data_error
  else if m =? MSG_ERR Z_MEM_ERROR then AddrU.d_lit_zerr_insufficient_memory
  else if m =? MSG_ERR Z_BUF_ERROR then AddrU.d_lit_zerr_buffer_error
  else if m =? MSG_ERR (-6) then AddrU.d_lit_zerr_incompatible_version
  else 0.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition IMG6_TOP : Z := AddrU.img_hi.
Definition offimg (a n : Z) : Prop := a + n <= AddrU.img_lo \/ IMG6_TOP <= a.

(* P4c (pc-inflate U5 2026-11-04, carried from g-residue's J6P/InflCtx6p, itself from J6A/InflCtx6a): the input's bytes
   past the pad, [P + 4, P + n), at the model's own indices. gzio / minigzip call inflate with next_in at the buffer's
   start, so the 4 bytes below it are not the pad; the walks read only at next >= 4 (spec/zmodel/InflateNoUnder.nu_next). *)
Definition cells4 (M : word -> option byte) (P n : Z) (f : Z -> Z) : Prop :=
  forall i, 4 <= i < n -> cell s6u_segs M (P + 1 * i) 1 (f i).
Lemma cells4_of : forall M P n f, cells s6u_segs M P 1 1 n f -> cells4 M P n f.
Proof using. intros M P n f H i Hi. exact (H i ltac:(lia)). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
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

  (* P5 (pc-inflate U5, carried from        's J6P/InflCtx6p 2026-11-02): ic_ret (ret_ok (getr R0 1)) removed. The gz
     call contracts allow any return address and return to ret_pc ra, so the epilogue (Infl6.epi_run) ends at ra with
     bit 0 cleared instead. *)
  Record ictx : Prop := ICTX {
    (* [comment removed for export] *)
    ic_sp : IMG6_TOP + INF_FRAME + INF_SCRATCH <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0;
    ic_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63 /\ ZP mod 8 = 0;
    ic_S : 0 < S /\ S + 7176 < 2 ^ 63 /\ S mod 16 = 0;
    ic_I0 : 0 < I0 /\ I0 + NI < 2 ^ 63 /\ 4 <= NI < 2 ^ 31;   (* E9p (      ): NI counts the 4-byte pad (IPAD) *)
    ic_P0 : 0 < P0 /\ P0 + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31;
    ic_WB : 0 <= WB /\ WB + WN < 2 ^ 63 /\ (WN = 0 /\ WB = 0 \/ 0 < WN <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0);   (* E9 (      ): any window size up to 2^23 (was WN = 32768) *)
    ic_flush : 0 <= flush <= 6;   (* E8c (      ): + Z_BLOCK / Z_TREES; was <= 4 *)
    ic_TOT0 : 0 <= TOT0 < 2 ^ 64;
    ic_hooks : 0 <= FA < 2 ^ 64 /\ 0 <= FF < 2 ^ 64 /\ 0 <= OPQ < 2 ^ 64;
    (* [comment removed for export] *)
    (* [comment removed for export] *)
    ic_nofast : True;
    (* [comment removed for export] *)
    ic_o_Z : offimg ZP 112;
    ic_o_S : offimg S 7176;
    ic_o_I : 0 < NI -> offimg (I0 + 4) (NI - 4);   (* P4c: the input past the pad, [I0 + 4, I0 + NI) *)
    ic_o_P : 0 < NO -> offimg P0 NO;
    ic_o_W : offimg WB WN;
    (* [comment removed for export] *)
    ic_d_fZ : sep (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) ZP 112;
    ic_d_fS : sep (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) S 7176;
    ic_d_fI : 0 < NI -> sep (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) (I0 + 4) (NI - 4);
    ic_d_fP : 0 < NO -> sep (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) P0 NO;
    ic_d_fW : sep (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) WB WN;
    ic_d_ZS : sep ZP 112 S 7176;
    ic_d_ZI : sep ZP 112 (I0 + 4) (NI - 4);
    ic_d_ZO : sep ZP 112 P0 NO;
    ic_d_ZW : sep ZP 112 WB WN;
    ic_d_SI : 0 < NI -> sep S 7176 (I0 + 4) (NI - 4);
    ic_d_SP : 0 < NO -> sep S 7176 P0 NO;
    ic_d_SW : sep S 7176 WB WN;
    ic_d_IP : sep (I0 + 4) (NI - 4) P0 NO;
    ic_d_IW : 0 < NI -> sep (I0 + 4) (NI - 4) WB WN;
    ic_d_PW : 0 < NO -> sep P0 NO WB WN;
    (* [comment removed for export] *)
    ic_sp47 : sp <= 2 ^ 47;
    ic_Sbelow : S + 7176 <= sp - INF_FRAME - INF_SCRATCH
  }.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition izs6 (M : word -> option byte) (c : icall) : Prop :=
    cell s6u_segs M (ZP + 0) 8 (I0 + ic_next_in c) /\ cell s6u_segs M (ZP + 8) 4 (ic_avail_in c)
    /\ cell s6u_segs M (ZP + 16) 8 (ic_total_in c)
    /\ cell s6u_segs M (ZP + 24) 8 (P0 + ic_next_out c) /\ cell s6u_segs M (ZP + 32) 4 (ic_avail_out c)
    /\ cell s6u_segs M (ZP + 40) 8 (ic_total_out c)
    /\ cell s6u_segs M (ZP + 48) 8 (msg6_addr (ic_msg c))
    /\ cell s6u_segs M (ZP + 56) 8 S
    /\ cell s6u_segs M (ZP + 64) 8 FA /\ cell s6u_segs M (ZP + 72) 8 FF /\ cell s6u_segs M (ZP + 80) 8 OPQ
    /\ cell s6u_segs M (ZP + 96) 8 (ic_adler c)
    /\ cell s6u_segs M (ZP + 88) 4 (ic_data_type c).   (*        (data_type, 10-30): set by inf_leave's store *)

  (* [comment removed for export] *)
  Definition iframe6 (M : word -> option byte) : Prop :=
    (forall r o, In (r, o) saved_slots -> cell s6u_segs M (sp - INF_FRAME + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
    /\ cell s6u_segs M (sp - INF_FRAME + 136) 8 flush        (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 128) 8 (S + 168)    (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 120) 8 (- (S + 169))  (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 104) 8 (-16180)      (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 96) 8 A6_JTAB        (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 80) 8 16209          (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 72) 8 (NI - IPAD)    (* E9p (      ): in = avail_in; NI counts the 4-byte pad *)
    /\ cell s6u_segs M (sp - INF_FRAME + 56) 8 (S + 7160)     (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 48) 8 (flush - 5)    (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 40) 8 (S + 160)      (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 32) 8 (S + 808)      (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 24) 8 (S + 1384)     (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 16) 8 (S + 136)      (* [comment removed for export] *)
    /\ cell s6u_segs M (sp - INF_FRAME + 8) 8 (S + 140).      (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Record LMEM (w : iw) (M : word -> option byte) : Prop := LM {
    (* [comment removed for export] *)
    lm_rod : rod6_clear M;
    (* [comment removed for export] *)
    lm_sc : is6_scalars M S (ISP ZP WB) (iset_head (w_s w) (cv_hd v));
    lm_lens : cells s6u_segs M (S + 168) 2 2 320 (arr_get (is_lens (w_s w)));
    lm_work : cells s6u_segs M (S + 808) 2 2 288 (arr_get (is_work (w_s w)));
    lm_codes : cells s6u_segs M (S + 1384) 4 4 1444 (arr_get (is_codes (w_s w)));
    lm_win : WN <> 0 -> cells s6u_segs M WB 1 1 WN (arr_get (is_window (w_s w)));
    (* [comment removed for export] *)
    lm_in : cells4 M I0 NI (arr_get (ic_input (w_c w)));   (* P4c *)
    lm_out : cells s6u_segs M P0 1 1 (ir_put (w_r w)) (arr_get (ic_outbuf (w_c w)));
    (* [comment removed for export] *)
    lm_zs : izs6 M (w_c w);
    (* [comment removed for export] *)
    lm_fr : iframe6 M;
    (* [comment removed for export] *)
    lm_outc : cell s6u_segs M (sp - INF_FRAME + 88) 8 (ir_out (w_r w));
    lm_leftc : cell s6u_segs M (sp - INF_FRAME + 112) 8 (ir_left (w_r w));
    (* [comment removed for export] *)
    lm_map_f : mapped M (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH);
    lm_map_Z : mapped M ZP 112;
    lm_map_S : mapped M S 7176;
    lm_map_P : mapped M P0 NO;
    lm_map_W : WN <> 0 -> mapped M WB WN }.

  (* [comment removed for export] *)
  Definition live_mode (m : Z) : Prop := m <> SYNC.   (* E12 (      ): the gzip header modes FLAGS .. HCRC are live; was ~ (FLAGS <= m <= HCRC) /\ m <> SYNC *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Definition bk_ok (m bk : Z) : Prop := (m = LENEXT -> 0 <= bk <= 64) /\ (m = DIST -> 0 <= bk <= 128).
  (** E12 (      ): `fl_guard m m' = fl_guard m' m'` says a step from mode m into FLAGS starts in FLAGS (only HEAD enters
      FLAGS); reflexivity proves it when the new mode is a literal other than FLAGS, or the mode is unchanged *)
  Definition fl_guard (m m' : Z) : Z := if m' =? FLAGS then m else 0.

  Definition LX (w : iw) : Prop :=
    let s := w_s w in let c := w_c w in let r := w_r w in
    (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s))   (* E10 (      ): + raw (wrap 0), whose window size is set (windowBits -8..-15) *)
     \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))   (* E12 (      ): + gzip (2 / 6) and auto-detect (3 / 7) *)
    /\ (((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23) /\ (WN = 0 \/ (1 <= is_wbits s /\ WN = 2 ^ is_wbits s))) /\ live_mode (is_mode s)   (* [comment removed for export] *)   (* E9z (      ): wbits 0 (no header yet) or 8..23, was 0..23 *)
    /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r = ir_left r)
        \/ (is_flags s = -1 /\ is_wrap s = 0)   (* E10 (      ): raw decodes with flags = -1 (no header ever sets it) *)
        \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))   (* E12 (      ): gzip: -1 before FLAGS, the header's flags after (0: auto-detect found zlib) *)
    /\ ir_in r = NI /\ - 2 ^ 31 <= ir_ret r < 2 ^ 31
    /\ - 1 <= ic_msg c <= 27
    /\ (is_havedict s = 0 \/ is_havedict s = 1)   (* E11 (      ): 1 after inflateSetDictionary; was = 0 *)
    /\ bk_ok (is_mode s) (is_back s)     (* [comment removed for export] *)
    /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).   (* E12 (      ): FLAGS only under a gzip header (it stores any 32-bit flags) *)

  (* [comment removed for export] *)
  Definition LFIX (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (sp - INF_FRAME) /\ getr R 8 = zw S /\ getr R 13 = zw ZP /\ getr R 18 = zw ZP /\ getr R 11 = zw flush
    /\ getr R 1 = zw 16209
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.
  (* [comment removed for export] *)
  Definition LVARS (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 23 = zw (ir_have r) /\ getr R 9 = zw (P0 + ir_put r)
    /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 26 = zw (I0 + ir_next r).

  (* [comment removed for export] *)
  Definition LREG_arm (w : iw) (R : bvmap 5 word) : Prop :=
    LFIX R /\ LVARS w R /\ (is_mode (w_s w) = BAD -> getr R 27 = zw (-3)).

  (* [comment removed for export] *)
  Definition LREG_leave (w : iw) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (sp - INF_FRAME) /\ getr R 8 = zw S /\ getr R 13 = zw ZP /\ getr R 18 = zw ZP /\ getr R 11 = zw flush
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
    /\ LVARS w R /\ getr R 27 = zw (ir_ret (w_r w)).

  (* [comment removed for export] *)
  Definition LREG_ret (rc : Z) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (sp - INF_FRAME) /\ getr R 10 = zw rc /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.

  (* [comment removed for export] *)
  (* E9z (      ): wbits is fixed once it is nonzero; HEAD may set it from 0 (windowBits 0). The third conjunct says
     `is_wbits s = 0 \/ is_wbits s' = is_wbits s`, written as a product so that every arm's reflexivity proof of the
     frame stays as it was (InflArmLib6.same_blocks_wbits reads it back). *)
  Definition same_blocks (s s' : inflate_state) : Prop :=
    is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s /\ is_wbits s * is_wbits s' = is_wbits s * is_wbits s.

  (* [comment removed for export] *)
  Definition MFRAME (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp) -> ~ (S <= bv_unsigned x < S + 7176) ->
          ~ (ZP <= bv_unsigned x < ZP + 112) -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1) ->
          M' x = M x).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
  Inductive bkind : Type :=
    | BK_ARM (m : Z)            (* [comment removed for export] *)
    | BK_LEAVE                  (* [comment removed for export] *)
    | BK_RET (rc : Z).          (* [comment removed for export] *)

(* [comment removed for export] *)
  (* [comment removed for export] *)
  Definition RETC (w : iw) (M : word -> option byte) : Prop := cell s6u_segs M (sp - INF_FRAME + 64) 8 (ir_ret (w_r w)).

  (* [comment removed for export] *)
  Definition ENTRY (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEM w M /\ RETC w M /\ LX w /\ LREG_arm w R.

  (* [comment removed for export] *)
  (*        2026-11-12, zlib 1.4 (the twin of S1's J6P/InflCtx6p change): the need-dictionary exit (inflate + 0x2564)
     writes strm->total_in += in - have, with `in` = the frame's slot 72 = NI - IPAD. The model runs on the padded
     world (ir_in = NI), where arm_DICT adds IPAD more; so at SRet Z_NEED_DICT the memory holds the model's record
     with total_in - IPAD. dict_fix says so; for every other return code it is the identity. *)
  Definition dict_fix (rc : Z) (w : iw) : iw :=
    if rc =? Z_NEED_DICT then wset_c w (icset_total_in (w_c w) (wrap64 (ic_total_in (w_c w) - IPAD))) else w.
  Definition loop_post (w0 : iw) (stop : istop) (w' : iw) (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    LMEM (match stop with SLeave => w' | SRet rc => dict_fix rc w' end) M' /\ LX w' /\ same_blocks (w_s w0) (w_s w')
    /\ match stop with
       | SLeave => LREG_leave w' R'
       | SRet rc => LREG_ret rc R' /\ rc <> Z_OK /\ - 2 ^ 31 <= rc < 2 ^ 31
                    /\ ic_next_out (w_c w') = ir_put (w_r w')   (* RR exits (      ): the call state's next_out is put *)
           (* [comment removed for export] *)
       end.
  Definition stop_pc (stop : istop) : Z := match stop with SLeave => pc6_leave | SRet _ => pc6_ret end.

  (* [comment removed for export] *)
  Definition arm_post (w : iw) (M : word -> option byte) (res : ares unit)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match res with
    | ARun _ w' => pc' = arm6_pc (is_mode (w_s w')) /\ ENTRY w' R' M'
                   /\ same_blocks (w_s w) (w_s w') /\ MFRAME (ir_put (w_r w)) (ir_put (w_r w')) M M'
    | ALeave w' => pc' = pc6_leave /\ loop_post w SLeave w' R' M' /\ MFRAME (ir_put (w_r w)) (ir_put (w_r w')) M M'
    | ARet rc w' => pc' = pc6_ret /\ loop_post w (SRet rc) w' R' M' /\ MFRAME (ir_put (w_r w)) (ir_put (w_r w')) M M'
    end.
End Ctx.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Stmts.
  (* [comment removed for export] *)
  Definition arm_stmt (m : Z) : Prop :=
    forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictx v ->
      is_mode (w_s w) = m ->
      ENTRY v w R M ->
      pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
      exists R' M' pc',
        msteps s6u_segs (mkst R (Z_to_bv 64 (arm6_pc m)) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
        /\ arm_post v w M (dispatch ivar_ref (cv_flush v) w) R' M' pc'.

  (* E13 (      ): a header arm (HEAD .. HCRC) with no gz_header, cv_hd v = 0; with one, harm_stmt *)
  Definition arm_stmt0 (m : Z) : Prop :=
    forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      cv_hd v = 0 ->
      ictx v ->
      is_mode (w_s w) = m ->
      ENTRY v w R M ->
      pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
      exists R' M' pc',
        msteps s6u_segs (mkst R (Z_to_bv 64 (arm6_pc m)) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
        /\ arm_post v w M (dispatch ivar_ref (cv_flush v) w) R' M' pc'.
  Lemma arm_stmt0_of : forall m, arm_stmt m -> arm_stmt0 m.
  Proof. intros m H v w R M _. exact (H v w R M). Qed.

  (* [comment removed for export] *)
  (* g-residue (P4c): the loop takes NU (the padded record is wpad of a pinv record at the plain length NI - 4) *)
  Definition loop_stmt : Prop :=
    forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictx v ->
      cv_hd v = 0 ->   (* E13 (      ): no gz_header *)
      ENTRY v w R M ->
      pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
      InflateNoUnder.NU (cv_NI v - 4) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->   (* P4c (g-residue): the loop takes NU *)
      let '(stop, w') := inf_loop ivar_ref (cv_flush v) w in
      exists R' M',
        msteps s6u_segs (mkst R (Z_to_bv 64 (arm6_pc (is_mode (w_s w)))) M s6u_rom) (mkst R' (Z_to_bv 64 (stop_pc stop)) M' s6u_rom)
        /\ loop_post v w stop w' R' M'
        /\ MFRAME v (ir_put (w_r w)) (ir_put (w_r w')) M M'.
End Stmts.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma wrap15_eqb0 : forall w, w = 5 \/ w = 1 -> (w =? 0) = false.
Proof. intros w [-> | ->]; reflexivity. Qed.
Lemma wrap15_ne0 : forall w, w = 5 \/ w = 1 -> w <> 0.
Proof. intros w [-> | ->]; discriminate. Qed.
Lemma wrap15_and2 : forall w, w = 5 \/ w = 1 -> (Z.land w 2 =? 0) = true.
Proof. intros w [-> | ->]; reflexivity. Qed.
Lemma wrap15_and1 : forall w, w = 5 \/ w = 1 -> (Z.land w 1 =? 0) = false.
Proof. intros w [-> | ->]; reflexivity. Qed.
(* [comment removed for export] *)
Lemma wrap15_range : forall w, w = 5 \/ w = 1 -> 0 <= w < 8.
Proof. intros w [-> | ->]; lia. Qed.
End FXG.
