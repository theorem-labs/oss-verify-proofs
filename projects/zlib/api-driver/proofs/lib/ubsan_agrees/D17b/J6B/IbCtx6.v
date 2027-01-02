(* E24b, IbCtx6 (       ): inflateBack's walk context on the UBSan image (set 16; table form, AddrU), the twin of
   J6U/InflCtx6 for inflate().  The machine code is mapped in                           (offsets from
   AddrU.f_inflateBack).  Registers through the walk: s0 hold, s8 bits, a0 have, s11 put (window + ir_put), s3 left,
   s10 state, s5 in (ib_in's address), s1 = 2 (the pointer-overflow guard); next lives in the frame at 144 (its
   address is in()'s second argument).  The model is InfBack's BM monad over bst (iw, the in / out descriptors). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(** ** Code points (        ) *)
Definition pcb_ib : Z := AddrU.f_inflateBack.
Definition pcb_disp : Z := (addr! (AddrU.f_inflateBack + 0x138)).    (* the mode dispatch (a1 = mode) *)
Definition pcb_leave : Z := (addr! (AddrU.f_inflateBack + 0x1168)).  (* inf_leave: s7 = ret, s2 = (ret = Z_STREAM_END) *)
Definition pcb_ret : Z := (addr! (AddrU.f_inflateBack + 0x11ac)).    (* a0 = s7; restore; ret *)
(* the jump table's targets (lenfix+0x71a): every other mode goes to inf_leave with ret = Z_STREAM_ERROR *)
Definition pcb_arm (m : Z) : Z :=
  if m =? TYPE then (addr! (AddrU.f_inflateBack + 0x16c))
  else if m =? STORED then (addr! (AddrU.f_inflateBack + 0x384))
  else if m =? TABLE then (addr! (AddrU.f_inflateBack + 0x194))
  else if m =? LEN then (addr! (AddrU.f_inflateBack + 0xa00))
  else if m =? DONE then (addr! (AddrU.f_inflateBack + 0x1208))
  else if m =? BAD then (addr! (AddrU.f_inflateBack + 0x11fc))
  else pcb_leave.
Definition IB_FRAME : Z := 256.
(* callee-saved registers and their slots (offsets from sp - IB_FRAME) *)
Definition ib_saved : list (Z * Z) :=
  [(1, 248); (8, 240); (9, 232); (18, 224); (19, 216); (20, 208); (21, 200); (22, 192); (23, 184);
   (24, 176); (25, 168); (26, 160); (27, 152)].

(** strm->msg as inflateBack writes it: the model's message to infback.c's own strings *)
Definition ib_msg_addr (m : Z) : Z :=
  if m =? MSG_NULL then 0
  else if m =? MSG_invalid_code_lengths_set then AddrU.a_inflateBack_2
  else if m =? MSG_invalid_stored_block_lengths then AddrU.a_inflateBack_3
  else if m =? MSG_too_many_length_or_distance_symbols then AddrU.a_inflateBack_4
  else if m =? MSG_invalid_block_type then AddrU.a_inflateBack_5
  else if m =? MSG_invalid_literal_lengths_set then AddrU.a_inflateBack_6
  else if m =? MSG_invalid_code_missing_end_of_block then AddrU.a_inflateBack_7
  else if m =? MSG_invalid_distances_set then AddrU.a_inflateBack_8
  else if m =? MSG_invalid_literal_length_code then AddrU.a_inflateBack_9
  else if m =? MSG_invalid_distance_too_far_back then AddrU.a_inflateBack_10
  else if m =? MSG_invalid_distance_code then AddrU.a_inflateBack_11
  else if m =? MSG_invalid_bit_length_repeat then AddrU.a_inflateBack_12
  else 0.

(** ** The call's constants *)
Record ibcv : Type := IBCV {
  bc_sp : Z;              (* the caller's sp; the frame is [sp - IB_FRAME, sp) *)
  bc_R0 : bvmap 5 word;   (* the registers at entry (callee-saved values, ra, gp, tp) *)
  bc_ZP : Z;              (* strm *)
  bc_S : Z;               (* strm->state *)
  bc_CP : Z;              (* in_desc = out_desc (dsl.c's ctx) *)
  bc_W : Z;               (* state->window, the caller's WIN_U bytes *)
  bc_WN : Z;              (* the window's length (WIN_U) *)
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

  (** the call's ranges and separations (from inflateBack_stmtU's premises) *)
  Record ibctx : Prop := IBCTX {
    bx_ret : bv_unsigned (getr R0 1) mod 2 = 0;
    (* 4096 bytes below the frame are the callees' stack (inflate_table, inflate_fast) *)
    bx_sp : AddrU.img_hi + IB_FRAME + 4096 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0 /\ sp <= 2 ^ 47;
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
    (* off the image (the read-only data [img_lo, ROD6_HI) stays None in M): strm and ctx on the caller's stack,
       the state and the window in heap blocks *)
    bx_o_Z : AddrU.img_hi <= ZP;
    bx_o_C : AddrU.img_hi <= CP;
    bx_o_S : S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S;
    bx_o_W : W + WN <= AddrU.img_lo \/ AddrU.img_hi <= W;
    (* strm->next_in's bytes [NIN, NIN + NN) are read only too; avail_in fits an int, a non-empty next_in is not NULL *)
    bx_NIN : 0 <= NIN /\ NIN + NN < 2 ^ 63 /\ 0 <= NN < 2 ^ 31 /\ (0 < NN -> 0 < NIN);
    bx_d_Nf : NIN + NN <= FR - 4096 \/ sp <= NIN;
    bx_d_NZ : NIN + NN <= ZP \/ ZP + 112 <= NIN;
    bx_d_NS : NIN + NN <= S \/ S + 7176 <= NIN;
    bx_d_NC : NIN + NN <= CP \/ CP + 48 <= NIN;
    bx_d_NW : NIN + NN <= W \/ W + WN <= NIN;
    (* the state is a heap block, below the stack (as J6U/InflCtx6.ic_Sbelow): inflate_table's and inflate_fast's
       specs ask for it *)
    bx_Sbelow : S + 7176 <= FR - 4096 }.

  (** the frame's constants (        , Frame) *)
  Definition ibframe (M : word -> option byte) : Prop :=
    (forall r o, In (r, o) ib_saved -> cell s6u_segs M (FR + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
    /\ cell s6u_segs M (FR + 136) 8 CP /\ cell s6u_segs M (FR + 80) 8 CP
    /\ cell s6u_segs M (FR + 88) 8 AddrU.f_ib_out /\ cell s6u_segs M (FR + 72) 8 ZP
    /\ cell s6u_segs M (FR + 64) 8 BAD /\ cell s6u_segs M (FR + 40) 8 TYPE /\ cell s6u_segs M (FR + 104) 8 (- TYPE)
    /\ cell s6u_segs M (FR + 128) 8 (S + 168) /\ cell s6u_segs M (FR + 120) 8 (- (S + 169))
    /\ cell s6u_segs M (FR + 16) 8 (S + 1384) /\ cell s6u_segs M (FR + 24) 8 (S + 808)
    /\ cell s6u_segs M (FR + 32) 8 (S + 160) /\ cell s6u_segs M (FR + 56) 8 (S + 140)
    /\ cell s6u_segs M (FR + 112) 8 (S + 136) /\ cell s6u_segs M (FR + 8) 8 STORED
    (* zlib 1.4 (                 , STATEMENT EDIT, a 1.4 code fact): 1.3.1's prologue spilled lenbits / distbits
       (5 * 2^32 + 9) to FR + 0 for the fixed-tables arm; 1.4 calls inflate_fixed instead and has no such store (the map's
       hunk 131 [0x128..0x144) -> 14 [0x124..0x134)). The conjunct is kept as True so that the 19-part shape every
       consumer destructs stays; drop it for good once the J6B cone builds. *)
    /\ True /\ cell s6u_segs M (FR + 48) 8 65535
    (* the dispatch's jump table (lenfix+0x71a), read at every trip *)
    /\ cell s6u_segs M (FR + 96) 8 AddrU.a_inflateBack_1.

  (** the registers every arm sees at its entry (the dispatch's) *)
  Definition IBFIX (R : bvmap 5 word) : Prop :=
    getr R 2 = zw FR /\ getr R 19 = zw S /\ getr R 22 = zw AddrU.f_ib_in /\ getr R 9 = zw 2
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.
  (** the C locals in registers: hold, bits, have, put, left *)
  Definition IBVARS (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 8 = zw (ir_hold r) /\ getr R 25 = zw (ir_bits r) /\ getr R 10 = zw (ir_have r)
    /\ getr R 24 = zw (W + ir_put r) /\ getr R 20 = zw (ir_left r).
  (* at inf_leave only have and left matter (hold and bits are dropped: STORED's copy loop keeps length in s0;
     put is dropped: MATCH's ROOM exit on out() != 0 keeps the old put in s11); v kept as its first argument *)
  #[using="v"]
  Definition IBVARSL (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 10 = zw (ir_have r) /\ getr R 20 = zw (ir_left r).

  (** the memory: the state's always-live scalars, the window, the current input buffer (at I0: strm->next_in's
      bytes, or in()'s once it has served), next in the frame, the ctx's cells, the z_stream's and the frame *)
  Definition ibst : Type := @bst ZArmsGen.ib_inst ZArmsGen.ib_outst.
  (* a code-table pointer's address: the state's codes array, or infback.c's fixed tables *)
  Definition ib_codeptr (c : codeptr) : Z :=
    match c with
    | CDyn ofs => S + 1384 + 4 * ofs
    | CLenfix => AddrU.d_infback__fixedtables__lenfix
    | CDistfix => AddrU.d_infback__fixedtables__distfix
    end.
  (* the arrays inflate_table and the decoders read (lens, work, codes), and the two fields inflate_fast reads and
     inflateBack never writes (wnext, sane): held at every mode, so the model's arrays ARE the bytes in memory (the
     entry bridge takes a model state whose arrays are the memory's: brep_infU leaves them free) *)
  Definition ibarrs (s : inflate_state) (M : word -> option byte) : Prop :=
    arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
    /\ cells s6u_segs M (S + 168) 2 2 320 (arr_get (is_lens s))
    /\ cells s6u_segs M (S + 808) 2 2 288 (arr_get (is_work s))
    /\ cells s6u_segs M (S + 1384) 4 4 1444 (arr_get (is_codes s))
    /\ (forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens s) i < 65536)
    /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work s) i < 65536)
    /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2 ^ 32)
    /\ cell s6u_segs M (S + 80) 4 (is_wnext s) /\ cell s6u_segs M (S + 7160) 4 (is_sane s).

  Record IBMEM (b : ibst) (I0 : Z) (M : word -> option byte) : Prop := IBM {
    bm_rod : rod6_clear M;
    bm_mode : cell s6u_segs M (S + 8) 4 (is_mode (w_s (b_w b)));
    bm_last : cell s6u_segs M (S + 12) 4 (is_last (w_s (b_w b)));
    bm_wsize : cell s6u_segs M (S + 72) 4 (is_wsize (w_s (b_w b)));
    bm_whave : cell s6u_segs M (S + 76) 4 (is_whave (w_s (b_w b)));
    bm_window : cell s6u_segs M (S + 88) 8 W;
    bm_win : cells s6u_segs M W 1 1 WN (arr_get (is_window (w_s (b_w b))));
    (* only the unread input is in memory: I0 is a virtual base (the model's lift re-reads, after a refill, the
       bytes the C already holds, so the model's input array may start before the machine's buffer) *)
    bm_in : cells s6u_segs M (I0 + ir_next (w_r (b_w b))) 1 1 (ir_have (w_r (b_w b)))
              (fun j => arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j));
    bm_next : cell s6u_segs M (FR + 144) 8 (I0 + ir_next (w_r (b_w b)));
    (* the unread input lies in strm->next_in's bytes or in in()'s (none to place at have = 0: next is Z_NULL after in()
       answered 0) *)
    bm_inrng : 0 <= ir_have (w_r (b_w b))
               /\ (ir_have (w_r (b_w b)) = 0
                   \/ (NIN <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= NIN + NN)
                   \/ (INP <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= INP + INN));
    bm_ctx : cell s6u_segs M CP 8 INP /\ cell s6u_segs M (CP + 8) 4 (zlength (snd (b_i b)))
             /\ cell s6u_segs M (CP + 12) 4 (if fst (b_i b) then 1 else 0)
             /\ cell s6u_segs M (CP + 16) 8 (ZArmsGen.ibo_total (b_o b)) /\ cell s6u_segs M (CP + 24) 8 (ZArmsGen.ibo_calls (b_o b))
             /\ cell s6u_segs M (CP + 32) 4 (ZArmsGen.ibo_stopped (b_o b)) /\ cell s6u_segs M (CP + 40) 8 (ZArmsGen.ibo_h (b_o b));
    (* in()'s bytes, until it has served them *)
    bm_inp : fst (b_i b) = false ->
             zlength (snd (b_i b)) = INN /\ cells s6u_segs M INP 1 1 INN (arr_get (arr_of_list (snd (b_i b))));
    bm_zs : cell s6u_segs M (ZP + 48) 8 (ib_msg_addr (ic_msg (w_c (b_w b)))) /\ cell s6u_segs M (ZP + 56) 8 S;
    (* the code tables LEN reads: set by TYPE (fixed: infback.c's lenfix / distfix, 9 / 5) or by TABLE (dynamic, in
       the state's codes array); lenbits / distbits as two 4-byte cells *)
    bm_tabs : is_mode (w_s (b_w b)) = LEN ->
      cell s6u_segs M (S + 120) 8 (ib_codeptr (is_lencode (w_s (b_w b))))
      /\ cell s6u_segs M (S + 128) 8 (ib_codeptr (is_distcode (w_s (b_w b))))
      /\ cell s6u_segs M (S + 136) 4 (is_lenbits (w_s (b_w b))) /\ cell s6u_segs M (S + 140) 4 (is_distbits (w_s (b_w b)))
      (* dynamic tables: the state's codes array (ENOUGH = 1444 four-byte codes at state + 1368) *)
      /\ (forall o, is_lencode (w_s (b_w b)) = CDyn o ->
                   cells s6u_segs M (S + 1384) 4 4 1444 (arr_get (is_codes (w_s (b_w b)))));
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

  (** what an arm may write: the frame, the state, the z_stream's first 56 bytes (next_in .. msg), the ctx's
      served flag and out()'s counters (in_desc, in_n and the pad stay), the window *)
  Definition ib_mframe (M M' : word -> option byte) : Prop :=
    (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (FR - 4096 <= bv_unsigned x < sp) -> ~ (S <= bv_unsigned x < S + 7176) ->
          ~ (ZP <= bv_unsigned x < ZP + 56) ->
          ~ ((CP + 12 <= bv_unsigned x < CP + 36) \/ (CP + 40 <= bv_unsigned x < CP + 48)) ->
          ~ (W <= bv_unsigned x < W + WN) ->
          M' x = M x).

  (** an arm's end: back at the dispatch (a1 = the next mode) on BOk, or at inf_leave (s7 = ret, s2 = (ret =
      Z_STREAM_END)) on BOut *)
  Definition ib_arm_post {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_mframe M M' /\
    match res with
    | BOk _ _ b' => pc' = pcb_disp /\ (exists I0', IBMEM b' I0' M') /\ IBFIX R' /\ IBVARS (b_w b') R'
                  /\ getr R' 11 = zw (is_mode (w_s (b_w b')))
    | BOut _ b' => pc' = pcb_leave /\ (exists I0', IBMEM b' I0' M') /\ IBFIX R' /\ IBVARSL (b_w b') R'
                 /\ getr R' 26 = zw (ir_ret (w_r (b_w b')))
                 /\ getr R' 18 = zw (if ir_ret (w_r (b_w b')) =? Z_STREAM_END then 1 else 0)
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
