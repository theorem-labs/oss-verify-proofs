(* ZIB_P, P-CTX (g-residue): inflateBack's walk context on the plain dsl image (set 16; table form, AddrP), the P twin
   of J6B/IbCtx6 (       ).  The P code is mapped in                            (offsets from AddrP.f_inflateBack).
   Registers through the walk: s2 hold, s5 bits, s4 have, s11 put (window + ir_put), s3 left, s10 state, s6 in
   (ib_in's address), s1 strm, s7 = state + 152 (lens), s8 = 24 (NEEDBITS(32)'s bound); next lives in the frame at
   128 (its address is in()'s second argument).  At inf_leave s9 = ret and s0 = (ret = Z_STREAM_END).  The frame is
   240 bytes (U: 256) and its slots are not U's shifted.  infback.c's message strings are numbered differently in
   AddrP and AddrU (first-use order), so ib_msg_addr is re-read, not renamed.  The model is InfBack's BM monad over
   bst (iw, the in / out descriptors), shared with U. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** ** Code points (          ) *)
Definition pcb_ib : Z := AddrP.f_inflateBack.
Definition pcb_disp : Z := (addr! (AddrP.f_inflateBack + 0x124)).    (* the mode dispatch (a0 = mode) *)
Definition pcb_leave : Z := (addr! (AddrP.f_inflateBack + 0xea4)).   (* inf_leave: s9 = ret, s0 = (ret = Z_STREAM_END) *)
Definition pcb_ret : Z := (addr! (AddrP.f_inflateBack + 0xed8)).     (* a0 = s9; restore; ret *)
(* the jump table's targets (AddrP.a_inflateBack_1 = lenfix+0x71a): every other mode goes to inf_leave with ret = Z_STREAM_ERROR *)
Definition pcb_arm (m : Z) : Z :=
  if m =? TYPE then (addr! (AddrP.f_inflateBack + 0x154))
  else if m =? STORED then (addr! (AddrP.f_inflateBack + 0x1dc))
  else if m =? TABLE then (addr! (AddrP.f_inflateBack + 0x17c))
  else if m =? LEN then (addr! (AddrP.f_inflateBack + 0x8a4))
  else if m =? DONE then (addr! (AddrP.f_inflateBack + 0xf48))
  else if m =? BAD then (addr! (AddrP.f_inflateBack + 0xf3c))
  else pcb_leave.
Definition IB_FRAME : Z := 240.
(* callee-saved registers and their slots (offsets from sp - IB_FRAME) *)
Definition ib_saved : list (Z * Z) :=
  [(1, 232); (8, 224); (9, 216); (18, 208); (19, 200); (20, 192); (21, 184); (22, 176); (23, 168);
   (24, 160); (25, 152); (26, 144); (27, 136)].

(** strm->msg as inflateBack writes it: the model's message to infback.c's own strings (AddrP's numbering) *)
Definition ib_msg_addr (m : Z) : Z :=
  if m =? MSG_NULL then 0
  else if m =? MSG_invalid_code_lengths_set then AddrP.a_inflateBack_4
  else if m =? MSG_invalid_stored_block_lengths then AddrP.a_inflateBack_3
  else if m =? MSG_too_many_length_or_distance_symbols then AddrP.a_inflateBack_2
  (* zlib 1.4 (                 , read off DP/AddrP l.535-536 and the code: inflateBack + 0x528 writes         for
     the bad block type): the 1.4 table numbers "invalid block type" 5 (       ) and "invalid literal/lengths set" 6
     (       ); the 1.3.1 table had them the other way round. The other ten numbers keep their strings. *)
  else if m =? MSG_invalid_block_type then AddrP.a_inflateBack_5
  else if m =? MSG_invalid_literal_lengths_set then AddrP.a_inflateBack_6
  else if m =? MSG_invalid_code_missing_end_of_block then AddrP.a_inflateBack_7
  else if m =? MSG_invalid_distances_set then AddrP.a_inflateBack_8
  else if m =? MSG_invalid_literal_length_code then AddrP.a_inflateBack_10
  else if m =? MSG_invalid_distance_too_far_back then AddrP.a_inflateBack_12
  else if m =? MSG_invalid_distance_code then AddrP.a_inflateBack_11
  else if m =? MSG_invalid_bit_length_repeat then AddrP.a_inflateBack_9
  else 0.

(** ** The call's constants (IbCtx6's) *)
Record ibcv : Type := IBCV {
  bc_sp : Z;              (* the caller's sp; the frame is [sp - IB_FRAME, sp) *)
  bc_R0 : bvmap 5 word;   (* the registers at entry (callee-saved values, ra, gp, tp) *)
  bc_ZP : Z;              (* strm *)
  bc_S : Z;               (* strm->state *)
  bc_CP : Z;              (* in_desc = out_desc (dsl.c's ctx) *)
  bc_W : Z;               (* state->window, the caller's WIN_P bytes *)
  bc_WN : Z;              (* the window's length (WIN_P) *)
  bc_NIN : Z;             (* strm->next_in (0 when in_null) *)
  bc_INP : Z;             (* the bytes in() serves (the ctx's first cell) *)
  bc_INN : Z;             (* how many (the ctx's in_n) *)
  bc_NN : Z               (* how many bytes strm->next_in holds (0 when in_null) *) }.

Section Ctx.
  Variable v : ibcv.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation R0 := (bc_R0 v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation NIN := (bc_NIN v). Local Abbreviation INP := (bc_INP v).
  Local Abbreviation INN := (bc_INN v). Local Abbreviation NN := (bc_NN v).
  Local Abbreviation FR := (sp - IB_FRAME).

  (** the call's ranges and separations (IbCtx6's, over AddrP's image bounds) *)
  Record ibctx : Prop := IBCTX {
    bx_ret : bv_unsigned (getr R0 1) mod 2 = 0;
    (* 4096 bytes below the frame are the callees' stack (inflate_table, inflate_fast) *)
    bx_sp : AddrP.img_hi + IB_FRAME + 4096 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0 /\ sp <= 2 ^ 47;
    bx_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63 /\ ZP mod 8 = 0;
    bx_S : 0 < S /\ S + 7176 < 2 ^ 63 /\ S mod 16 = 0;
    bx_CP : 0 < CP /\ CP + 48 < 2 ^ 63 /\ CP mod 8 = 0;
    bx_W : 0 < W /\ W + WN < 2 ^ 63 /\ 0 < WN < 2 ^ 31;
    bx_d_fZ : ZP + 112 <= FR - 4096 \/ sp <= ZP;
    bx_d_fS : S + 7176 <= FR - 4096 \/ sp <= S;
    bx_d_fC : CP + 48 <= FR - 4096 \/ sp <= CP;
    bx_d_fW : W + WN <= FR - 4096 \/ sp <= W;
    bx_d_ZS : ZP + 112 <= S \/ S + 7176 <= ZP;
    bx_d_ZC : ZP + 112 <= CP \/ CP + 48 <= ZP;
    bx_d_ZW : ZP + 112 <= W \/ W + WN <= ZP;
    bx_d_SC : S + 7176 <= CP \/ CP + 48 <= S;
    bx_d_SW : S + 7176 <= W \/ W + WN <= S;
    bx_d_CW : CP + 48 <= W \/ W + WN <= CP;
    (* in()'s bytes [INP, INP + INN) are read only: apart from everything the call writes; in() returns an int *)
    bx_INP : 0 < INP /\ INP + INN < 2 ^ 63 /\ 0 <= INN < 2 ^ 31;
    bx_d_If : INP + INN <= FR - 4096 \/ sp <= INP;
    bx_d_IZ : INP + INN <= ZP \/ ZP + 112 <= INP;
    bx_d_IS : INP + INN <= S \/ S + 7176 <= INP;
    bx_d_IC : INP + INN <= CP \/ CP + 48 <= INP;
    bx_d_IW : INP + INN <= W \/ W + WN <= INP;
    (* off the image (the read-only data [img_lo, ROD6P_HI) stays None in M): strm and ctx on the caller's stack,
       the state and the window in heap blocks *)
    bx_o_Z : AddrP.img_hi <= ZP;
    bx_o_C : AddrP.img_hi <= CP;
    bx_o_S : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S;
    bx_o_W : W + WN <= AddrP.img_lo \/ AddrP.img_hi <= W;
    (* strm->next_in's bytes [NIN, NIN + NN) are read only too; avail_in fits an int, a non-empty next_in is not NULL *)
    bx_NIN : 0 <= NIN /\ NIN + NN < 2 ^ 63 /\ 0 <= NN < 2 ^ 31 /\ (0 < NN -> 0 < NIN);
    bx_d_Nf : NIN + NN <= FR - 4096 \/ sp <= NIN;
    bx_d_NZ : NIN + NN <= ZP \/ ZP + 112 <= NIN;
    bx_d_NS : NIN + NN <= S \/ S + 7176 <= NIN;
    bx_d_NC : NIN + NN <= CP \/ CP + 48 <= NIN;
    bx_d_NW : NIN + NN <= W \/ W + WN <= NIN;
    (* the state is a heap block below the stack: inflate_table's and inflate_fast's specs ask for it *)
    bx_Sbelow : S + 7176 <= FR - 4096 }.

  (** the frame's constants (          , Frame): all written once in the entry *)
  Definition ibframe (M : word -> option byte) : Prop :=
    (forall r o, In (r, o) ib_saved -> cell DPImg.psegs M (FR + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
    (* zlib 1.4 (                 , STATEMENT EDIT, read off the 1.4 entry code + 0x38 .. + 0x108): out_desc is at
       80(sp) (1.3.1: 72); `out` is NOT in the frame, it lives in s1 (IBFIX below); S + 808 at 40(sp) (32), S + 160 at
       72(sp) (48), S + 140 at 24(sp) (8), S + 136 at 48(sp) (40), STORED at 32(sp) (24); no 5 * 2^32 + 9 spill (the
       fixed tables come from a call to inflate_fixed). The two conjuncts that are gone stay as True, so that the
       17-part shape every consumer destructs stays. 8(sp) and 16(sp) are the arms' spills of strm and out. *)
    /\ cell DPImg.psegs M (FR + 120) 8 CP /\ cell DPImg.psegs M (FR + 80) 8 CP
    /\ True
    /\ cell DPImg.psegs M (FR + 96) 8 BAD /\ cell DPImg.psegs M (FR + 64) 8 TYPE /\ cell DPImg.psegs M (FR + 112) 8 (- TYPE)
    /\ cell DPImg.psegs M (FR + 56) 8 (S + 1384) /\ cell DPImg.psegs M (FR + 40) 8 (S + 808)
    /\ cell DPImg.psegs M (FR + 72) 8 (S + 160) /\ cell DPImg.psegs M (FR + 24) 8 (S + 140)
    /\ cell DPImg.psegs M (FR + 48) 8 (S + 136) /\ cell DPImg.psegs M (FR + 32) 8 STORED
    /\ True /\ cell DPImg.psegs M (FR + 88) 8 65535
    (* the dispatch's jump table (lenfix+0x71a), read at every trip *)
    /\ cell DPImg.psegs M (FR + 104) 8 AddrP.a_inflateBack_1.

  (** the registers every arm sees at its entry (the dispatch's) *)
  (* zlib 1.4 (                 , STATEMENT EDIT, read off the 1.4 entry code): state in s3 (x19), `in` in s7 (x23),
     strm in s11 (x27), state->lens in s8 (x24); the sixth conjunct was `s8 = 24` at 1.3.1, a constant 1.4 no longer
     keeps in a register; in its place: `out` in s1 (x9), which 1.3.1 kept in the frame *)
  Definition IBFIX (R : bvmap 5 word) : Prop :=
    getr R 2 = zw FR /\ getr R 19 = zw S /\ getr R 23 = zw AddrP.f_ib_in /\ getr R 27 = zw ZP
    /\ getr R 24 = zw (S + 168) /\ getr R 9 = zw AddrP.f_ib_out
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.
  (** the C locals in registers: hold, bits, have, put, left *)
  Definition IBVARS (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 18 = zw (ir_hold r) /\ getr R 22 = zw (ir_bits r) /\ getr R 21 = zw (ir_have r)
    /\ getr R 26 = zw (W + ir_put r) /\ getr R 20 = zw (ir_left r).
  (* at inf_leave only have and left matter (IbCtx6's IBVARSL); v kept as its first argument *)
  #[using="v"]
  Definition IBVARSL (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 21 = zw (ir_have r) /\ getr R 20 = zw (ir_left r).
  (* r2 (              , mmap-port       ): at inf_leave, and at an in() call, s8 may hold an arm's temp (LEN / DIST /
     CODELENS's here.bits, MATCH's wsize, STORED's copy): every IBFIX register but s8. inf_leave does not read s8. *)
  (* zlib 1.4 (                 , STATEMENT EDIT, as IBFIX above). 1.4 keeps no constant in a register, and
     inf_leave needs every IBFIX register (it calls out through s1 and writes strm through s11: +0xeb8, +0xed0), so
     at 1.4 IBFIXL holds the same eight facts as IBFIX. It keeps its SEVEN-part shape (the texts destruct seven
     names): the fifth part is the pair (lens in s8, out in s1). The arms that use s1 / s11 as temporaries (+0x54c,
     +0x9ac, +0xc20: out spilled to 16(sp), strm to 8(sp)) do NOT have IBFIXL at their in() calls: their refusal
     stubs (+0xf20, +0xf54: IbLib6p.in_fail_s1_run, in_fail_s1o_run) reload from the spills and take the facts one
     by one. *)
  Definition IBFIXL (R : bvmap 5 word) : Prop :=
    getr R 2 = zw FR /\ getr R 19 = zw S /\ getr R 23 = zw AddrP.f_ib_in /\ getr R 27 = zw ZP
    /\ (getr R 24 = zw (S + 168) /\ getr R 9 = zw AddrP.f_ib_out) /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.
  Lemma IBFIX_L : forall R, IBFIX R -> IBFIXL R.
  Proof.
    intros R (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). unfold IBFIXL.
    repeat split; assumption.
  Qed.
  (* 1.3.1 had a second premise (`s8 = 24`); every use passes one more argument, to be dropped *)
  Lemma IBFIXL_8 : forall R, IBFIXL R -> IBFIX R.
  Proof.
    intros R (F2 & F26 & F22 & F9 & (F23 & F24) & F3 & F4). unfold IBFIX.
    repeat (split; [assumption|]). assumption.
  Qed.

  (** the memory (IbCtx6's IBMEM over the P image; next at FR + 128) *)
  Definition ibst : Type := @bst ZArmsGen.ib_inst ZArmsGen.ib_outst.
  (* a code-table pointer's address: the state's codes array, or infback.c's fixed tables *)
  Definition ib_codeptr (c : codeptr) : Z :=
    match c with
    | CDyn ofs => S + 1384 + 4 * ofs
    | CLenfix => AddrP.d_infback__fixedtables__lenfix
    | CDistfix => AddrP.d_infback__fixedtables__distfix
    end.
  Definition ibarrs (s : inflate_state) (M : word -> option byte) : Prop :=
    arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
    /\ cells DPImg.psegs M (S + 168) 2 2 320 (arr_get (is_lens s))
    /\ cells DPImg.psegs M (S + 808) 2 2 288 (arr_get (is_work s))
    /\ cells DPImg.psegs M (S + 1384) 4 4 1444 (arr_get (is_codes s))
    /\ (forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens s) i < 65536)
    /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work s) i < 65536)
    /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2 ^ 32)
    /\ cell DPImg.psegs M (S + 80) 4 (is_wnext s) /\ cell DPImg.psegs M (S + 7160) 4 (is_sane s).

  Record IBMEM (b : ibst) (I0 : Z) (M : word -> option byte) : Prop := IBM {
    bm_rod : rod6p_clear M;
    bm_mode : cell DPImg.psegs M (S + 8) 4 (is_mode (w_s (b_w b)));
    bm_last : cell DPImg.psegs M (S + 12) 4 (is_last (w_s (b_w b)));
    bm_wsize : cell DPImg.psegs M (S + 72) 4 (is_wsize (w_s (b_w b)));
    bm_whave : cell DPImg.psegs M (S + 76) 4 (is_whave (w_s (b_w b)));
    bm_window : cell DPImg.psegs M (S + 88) 8 W;
    bm_win : cells DPImg.psegs M W 1 1 WN (arr_get (is_window (w_s (b_w b))));
    bm_in : cells DPImg.psegs M (I0 + ir_next (w_r (b_w b))) 1 1 (ir_have (w_r (b_w b)))
              (fun j => arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j));
    bm_next : cell DPImg.psegs M (FR + 128) 8 (I0 + ir_next (w_r (b_w b)));
    bm_inrng : 0 <= ir_have (w_r (b_w b))
               /\ (ir_have (w_r (b_w b)) = 0
                   \/ (NIN <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= NIN + NN)
                   \/ (INP <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= INP + INN));
    bm_ctx : cell DPImg.psegs M CP 8 INP /\ cell DPImg.psegs M (CP + 8) 4 (zlength (snd (b_i b)))
             /\ cell DPImg.psegs M (CP + 12) 4 (if fst (b_i b) then 1 else 0)
             /\ cell DPImg.psegs M (CP + 16) 8 (ZArmsGen.ibo_total (b_o b)) /\ cell DPImg.psegs M (CP + 24) 8 (ZArmsGen.ibo_calls (b_o b))
             /\ cell DPImg.psegs M (CP + 32) 4 (ZArmsGen.ibo_stopped (b_o b)) /\ cell DPImg.psegs M (CP + 40) 8 (ZArmsGen.ibo_h (b_o b));
    bm_inp : fst (b_i b) = false ->
             zlength (snd (b_i b)) = INN /\ cells DPImg.psegs M INP 1 1 INN (arr_get (arr_of_list (snd (b_i b))));
    bm_zs : cell DPImg.psegs M (ZP + 48) 8 (ib_msg_addr (ic_msg (w_c (b_w b)))) /\ cell DPImg.psegs M (ZP + 56) 8 S;
    bm_tabs : is_mode (w_s (b_w b)) = LEN ->
      cell DPImg.psegs M (S + 120) 8 (ib_codeptr (is_lencode (w_s (b_w b))))
      /\ cell DPImg.psegs M (S + 128) 8 (ib_codeptr (is_distcode (w_s (b_w b))))
      /\ cell DPImg.psegs M (S + 136) 4 (is_lenbits (w_s (b_w b))) /\ cell DPImg.psegs M (S + 140) 4 (is_distbits (w_s (b_w b)))
      /\ (forall o, is_lencode (w_s (b_w b)) = CDyn o ->
                   cells DPImg.psegs M (S + 1384) 4 4 1444 (arr_get (is_codes (w_s (b_w b)))));
    bm_fr : ibframe M;
    bm_map_f : mapped M FR IB_FRAME;
    bm_map_Z : mapped M ZP 112;
    bm_map_S : mapped M S 7176;
    bm_map_W : mapped M W WN;
    bm_map_C : mapped M CP 48;
    bm_arrs : ibarrs (w_s (b_w b)) M }.

  Lemma ibarrs_same : forall (s s' : inflate_state) (M : word -> option byte),
    is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s ->
    is_wnext s' = is_wnext s -> is_sane s' = is_sane s -> ibarrs s M -> ibarrs s' M.
  Proof. intros s s' M E1 E2 E3 E4 E5 H. unfold ibarrs in *. rewrite E1, E2, E3, E4, E5. exact H. Qed.

  Lemma ibarrs_agree : forall (F : franges) (s : inflate_state) (M M' : word -> option byte),
    0 < S -> S + 7176 < 2 ^ 63 -> agree_out F M M' ->
    disj_franges F (S + 80) 4 -> disj_franges F (S + 168) 6996 -> ibarrs s M -> ibarrs s M'.
  Proof.
    intros F s M M' HS HS2 HA D1 D2 (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    unfold ibarrs. split; [exact L1|]. split; [exact L2|]. split; [exact L3|].
    split; [eapply cells_agree_out; [exact HA | intros x Hx; apply D2; lia | lia | lia | lia | exact Cl]|].
    split; [eapply cells_agree_out; [exact HA | intros x Hx; apply D2; lia | lia | lia | lia | exact Cw]|].
    split; [eapply cells_agree_out; [exact HA | intros x Hx; apply D2; lia | lia | lia | lia | exact Cc]|].
    split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
    split; [eapply cell_agree_out; [exact HA | intros x Hx; apply D1; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; lia
                                   | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Cn]|].
    eapply cell_agree_out; [exact HA | intros x Hx; apply D2; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; lia
                           | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Cs].
  Qed.

  Lemma ibarrs_wbytes : forall (s : inflate_state) (M : word -> option byte) (b : Z) (bs : list byte),
    0 < S -> S + 7176 < 2 ^ 63 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
    (b + Z.of_nat (length bs) <= S + 80 \/ S + 88 <= b) -> (b + Z.of_nat (length bs) <= S + 168 \/ S + 7164 <= b) ->
    ibarrs s M -> ibarrs s (wbytes M (zw b) bs).
  Proof.
    intros s M b bs HS HS2 Hb Hbn D1 D2 H.
    apply (ibarrs_agree [(b, Z.of_nat (length bs))] s M); [exact HS | exact HS2 | | | | exact H].
    - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | intros x Hx; cbn [in_franges]; lia].
    - intros x Hx Hin. cbn [in_franges] in Hin. lia.
    - intros x Hx Hin. cbn [in_franges] in Hin. lia.
  Qed.

  (** the frame's constants survive any change outside the frame but next's slot (FR + 128 .. 136): the one lemma the
      relational files use instead of IbCtx6's per-cell enumerations (the P frame has other cells) *)
  Lemma ibframe_agree : forall (F : franges) (M M' : word -> option byte),
    0 <= FR -> sp <= 2 ^ 63 -> agree_out F M M' ->
    (forall a n, (FR <= a /\ a + n <= FR + 128) \/ (FR + 136 <= a /\ a + n <= sp) -> disj_franges F a n) ->
    ibframe M -> ibframe M'.
  Proof.
    intros F M M' H0 H1 HA Dj
      (Fsv & F120 & F72 & F80 & F96 & F64 & F112 & F56 & F32 & F48 & F8 & F40 & F24 & F16 & F88 & F104).
    unfold ibframe, IB_FRAME in *.
    split.
    { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
      assert (Ho : 136 <= o <= 232).
      { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
      eapply cell_agree_out; [exact HA | apply Dj; lia | lia | lia | exact Fq]. }
    (*                    two conjuncts are True at 1.4 *)
    repeat match goal with |- _ /\ _ => split end;
      first [exact I | eapply cell_agree_out; [exact HA | apply Dj; lia | lia | lia | eassumption]].
  Qed.

  (** what an arm may write (IbCtx6's ib_mframe): the frame and the callees' stack, the state, the z_stream's first
      56 bytes, the ctx's served flag and out()'s counters, the window *)
  Definition ib_mframe (M M' : word -> option byte) : Prop :=
    (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (FR - 4096 <= bv_unsigned x < sp) -> ~ (S <= bv_unsigned x < S + 7176) ->
          ~ (ZP <= bv_unsigned x < ZP + 56) ->
          ~ ((CP + 12 <= bv_unsigned x < CP + 36) \/ (CP + 40 <= bv_unsigned x < CP + 48)) ->
          ~ (W <= bv_unsigned x < W + WN) ->
          M' x = M x).

  (** an arm's end: back at the dispatch (a0 = the next mode) on BOk, or at inf_leave (s9 = ret, s0 = (ret =
      Z_STREAM_END)) on BOut *)
  Definition ib_arm_post {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_mframe M M' /\
    match res with
    | BOk _ _ b' => pc' = pcb_disp /\ (exists I0', IBMEM b' I0' M') /\ IBFIX R' /\ IBVARS (b_w b') R'
                  /\ getr R' 10 = zw (is_mode (w_s (b_w b')))
    | BOut _ b' => pc' = pcb_leave /\ (exists I0', IBMEM b' I0' M') /\ IBFIXL R' /\ IBVARSL (b_w b') R'
                 /\ getr R' 25 = zw (ir_ret (w_r (b_w b')))
                 /\ getr R' 8 = zw (if ir_ret (w_r (b_w b')) =? Z_STREAM_END then 1 else 0)
    end.
End Ctx.
End FXG.

(* ibarrs across stores elsewhere: peel each wbytes (the side goals are the stores' separations), then the hypothesis *)
Ltac arrs_w H :=
  lazymatch goal with
  | |- ibarrs _ _ (wbytes _ _ _) =>
      apply ibarrs_wbytes; [lia | lia | lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; lia
                           | rewrite ?length_Z_to_le_bytes; lia | arrs_w H]
  | |- _ => exact H
  end.
