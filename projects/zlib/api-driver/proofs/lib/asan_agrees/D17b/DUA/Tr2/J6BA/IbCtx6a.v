(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, A-CTX (g-residue,           ): inflateBack's walk context on the dsl ASan image (set 16; table form, AddrA), the
   ASan twin of               The code is mapped in                            (offsets from AddrA.f_inflateBack).
   - The frame: the save area at sp - 576 (s0 = sp is the frame pointer), the slots off FA = s1 = (sp - 576) & -32,
     and ASan's frame for the one addressable local, `next`, at NF (s7 = NF + 32 for the whole call). NF is the real-stack
     frame FA - 64 when the use-after-return flag is 0 and a fake frame from __asan_stack_malloc_0 when it is 1, so NF
     and the callees' sp CSP are constants of the call: the arms are proved for any NF / CSP and only the entry and the
     epilogue look at the flag.
   - Registers at the dispatch head (+0x37c): s10 hold, s2 bits, s5 have, s6 left, s9 in_desc, s8 the shadow base SHB.
     put lives in the frame at FA + 288 (W + put); state and strm are reached only through frame slots.
   - At an arm's entry (after the jump table): left is in the frame at FA + 392, s11 = in_desc, s9 = (S + 108) >> 3,
     s6 = s3 = -2 (ret and its END-twin for the default exit).
   - The shadow facts are          's vocabulary (DUA/ShadowA, DUA/StackA), read through D6A/ShadowE1. strm->msg is
     only written by the walk and the statement leaves it free, so IBMEM keeps it as some value: inffast.c's three
     messages are separate strings from infback.c's on this image (ASan pads globals, so the linker does not merge them).
   The model is InfBack's BM monad over bst, shared with U and P. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** ** Code points (          ) *)
Definition pcb_ib : Z := AddrA.f_inflateBack.
Definition pcb_disp : Z := (addr! (AddrA.f_inflateBack + 0x378)).    (* the dispatch head (mode in memory) *)
Definition pcb_setbad : Z := (addr! (AddrA.f_inflateBack + 0x364)).  (* mode = BAD, then the head *)
Definition pcb_leave : Z := (addr! (AddrA.f_inflateBack + 0x2764)).  (* inf_leave: s6 = ret, s3 = ret's END-twin *)
Definition pcb_epi : Z := (addr! (AddrA.f_inflateBack + 0x27e8)).    (* the ASan epilogue (the `next` frame) *)
Definition pcb_ret : Z := (addr! (AddrA.f_inflateBack + 0x2850)).    (* a0 = s6; restore; ret *)
(* the jump table's targets (AddrA.a_inflateBack_4 =         at 1.4): every other mode goes to inf_leave with
   ret = -2. zlib 1.4 (unit-d           , walk-internal pc table,             's              ): read off the 1.4
   ASan image's table (                 on mat14-dsl1's Tgt_checksum_fuzzer_dsl_asan_seg_000.hex):
   STORED + 0x494 -> + 0x490, TABLE + 0x430 -> + 0x410, LEN + 0x14e8 -> + 0x14d4 (TYPE, DONE, BAD, leave unchanged) *)
Definition pcb_arm (m : Z) : Z :=
  if m =? TYPE then (addr! (AddrA.f_inflateBack + 0x3c0))
  else if m =? STORED then (addr! (AddrA.f_inflateBack + 0x490))
  else if m =? TABLE then (addr! (AddrA.f_inflateBack + 0x410))
  else if m =? LEN then (addr! (AddrA.f_inflateBack + 0x14d4))
  else if m =? DONE then (addr! (AddrA.f_inflateBack + 0x28a8))
  else if m =? BAD then (addr! (AddrA.f_inflateBack + 0x289c))
  else pcb_leave.
(* the save area [sp - 576, sp) and its slots (offsets from sp - 576) *)
Definition IB_SAVE : Z := 576.
Definition ib_saved : list (Z * Z) :=
  [(1, 568); (8, 560); (9, 552); (18, 544); (19, 536); (20, 528); (21, 520); (22, 512); (23, 504);
   (24, 496); (25, 488); (26, 480); (27, 472)].
(* the slots' base: sp - 576 realigned to 32 *)
Definition fa_of (sp : Z) : Z := Z.land (sp - IB_SAVE) (-32).
(* the `next` frame's size (ASan's descriptor "1 32 8 8 next:245": a 32-byte redzone, next at 32, a redzone) *)
Definition IB_NFR : Z := 64.
(* the stack the callees (inflate_table, inflate_fast, __asan_memcpy, in(), out()) may use below CSP *)
Definition IB_CSTK : Z := 16384.
(* the read-only part of the image (r-- and r-x), None in the walk's memory: rom reads come from the image *)
Definition RODA_LO : Z := AddrA.seg0_lo.
Definition RODA_HI : Z := AddrA.seg1_hi.
Definition roda_clear (mem : word -> option byte) : Prop :=
  forall x : word, RODA_LO <= bv_unsigned x < RODA_HI -> mem x = None.
(* infback.c's tables (read with a shadow check): the fixed codes and the code-length order *)
Definition IB_LENFIX : Z := AddrA.d_infback__fixedtables__lenfix.
Definition IB_DISTFIX : Z := AddrA.d_infback__fixedtables__distfix.
Definition IB_ORDER : Z := AddrA.d_inflateBack__order.

Lemma fa_of_eq : forall sp, fa_of sp = (sp - IB_SAVE) / 32 * 32.
Proof.
  intros sp. unfold fa_of. change (-32) with (Z.lnot (Z.ones 5)).
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma fa_of_bounds : forall sp, sp - IB_SAVE - 31 <= fa_of sp <= sp - IB_SAVE /\ fa_of sp mod 32 = 0.
Proof.
  intros sp. rewrite fa_of_eq. pose proof (Z.div_mod (sp - IB_SAVE) 32 ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound (sp - IB_SAVE) 32 ltac:(lia)) as B.
  split; [lia|]. apply Z.mod_mul. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** ** The call's constants *)
Record ibcv : Type := IBCV {
  bc_sp : Z;              (* the caller's sp *)
  bc_R0 : bvmap 5 word;   (* the registers at entry (callee-saved values, ra, gp, tp) *)
  bc_ZP : Z;              (* strm *)
  bc_S : Z;               (* strm->state *)
  bc_CP : Z;              (* in_desc = out_desc (dsl.c's ctx) *)
  bc_W : Z;               (* state->window *)
  bc_WN : Z;              (* the window's length *)
  bc_NIN : Z;             (* strm->next_in (0 when in_null) *)
  bc_INP : Z;             (* the bytes in() serves *)
  bc_INN : Z;             (* how many *)
  bc_NN : Z;              (* how many bytes strm->next_in holds *)
  bc_NF : Z;              (* the `next` frame [NF, NF + 64) (s7 = NF + 32) *)
  bc_CSP : Z              (* the callees' sp: they use [CSP - IB_CSTK, CSP) *) }.

Section Ctx.
  Variable v : ibcv.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation R0 := (bc_R0 v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation NIN := (bc_NIN v). Local Abbreviation INP := (bc_INP v).
  Local Abbreviation INN := (bc_INN v). Local Abbreviation NN := (bc_NN v). Local Abbreviation NF := (bc_NF v).
  Local Abbreviation CSP := (bc_CSP v).
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation CS := (bc_CSP v - IB_CSTK).

  (** the call's ranges and separations (IbCtx6p's, plus the `next` frame, the callees' stack and its shadow) *)
  Record ibctx : Prop := IBCTX {
    bx_ret : bv_unsigned (getr R0 1) mod 2 = 0;
    bx_sp : AddrA.img_hi + IB_SAVE + 32 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0 /\ sp <= 2 ^ 47;
    bx_NF : AddrA.img_hi <= NF /\ NF + IB_NFR <= 2 ^ 47 /\ NF mod 32 = 0;
    bx_CSP : AddrA.img_hi + IB_CSTK <= CSP /\ CSP <= 2 ^ 47 /\ CSP mod 16 = 0;
    bx_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63 /\ ZP mod 8 = 0;
    bx_S : 0 < S /\ S + 7176 < 2 ^ 63 /\ S mod 16 = 0;
    bx_CP : 0 < CP /\ CP + 48 < 2 ^ 63 /\ CP mod 8 = 0;
    bx_W : 0 < W /\ W + WN < 2 ^ 63 /\ 0 < WN < 2 ^ 31;
    (* the stack pieces: the slots and the save area [FA, sp), the `next` frame, the callees' stack, pairwise apart *)
    bx_d_fN : NF + IB_NFR <= FA \/ sp <= NF;
    bx_d_fC : CSP <= FA \/ sp <= CS;
    bx_d_NC : NF + IB_NFR <= CS \/ CSP <= NF;
    (* everything else apart from the three stack pieces *)
    bx_d_sZ : forall x, ZP <= x < ZP + 112 -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IB_NFR);
    bx_d_sS : forall x, S <= x < S + 7176 -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IB_NFR);
    bx_d_sC : forall x, CP <= x < CP + 48 -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IB_NFR);
    bx_d_sW : forall x, W <= x < W + WN -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IB_NFR);
    bx_d_sI : forall x, INP <= x < INP + INN -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IB_NFR);
    bx_d_sN : forall x, NIN <= x < NIN + NN -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IB_NFR);
    bx_d_ZS : ZP + 112 <= S \/ S + 7176 <= ZP;
    bx_d_ZC : ZP + 112 <= CP \/ CP + 48 <= ZP;
    bx_d_ZW : ZP + 112 <= W \/ W + WN <= ZP;
    bx_d_SC : S + 7176 <= CP \/ CP + 48 <= S;
    bx_d_SW : S + 7176 <= W \/ W + WN <= S;
    bx_d_CW : CP + 48 <= W \/ W + WN <= CP;
    (* in()'s bytes [INP, INP + INN) and next_in's [NIN, NIN + NN) are read only: apart from what the call writes *)
    bx_INP : 0 < INP /\ INP + INN < 2 ^ 63 /\ 0 <= INN < 2 ^ 31;
    bx_d_IZ : INP + INN <= ZP \/ ZP + 112 <= INP;
    bx_d_IS : INP + INN <= S \/ S + 7176 <= INP;
    bx_d_IC : INP + INN <= CP \/ CP + 48 <= INP;
    bx_d_IW : INP + INN <= W \/ W + WN <= INP;
    bx_NIN : 0 <= NIN /\ NIN + NN < 2 ^ 63 /\ 0 <= NN < 2 ^ 31 /\ (0 < NN -> 0 < NIN);
    bx_d_NZ : NIN + NN <= ZP \/ ZP + 112 <= NIN;
    bx_d_NS : NIN + NN <= S \/ S + 7176 <= NIN;
    bx_d_NC' : NIN + NN <= CP \/ CP + 48 <= NIN;
    bx_d_NW : NIN + NN <= W \/ W + WN <= NIN;
    (* off the image's read-only part *)
    bx_o_Z : AddrA.img_hi <= ZP;
    bx_o_C : AddrA.img_hi <= CP;
    bx_o_S : AddrA.img_hi <= S;
    (* r6 (                ): the window is above the image, as the driver's sc_win is a heap block *)
    bx_o_W : AddrA.img_hi <= W;
    (* the layout (DUA/LayoutA): every range the call reads or writes is client memory, so no shadow byte the walk
       reads is one of them (ShadowSym.sh_sep) *)
    bx_am : amem_rng CS IB_CSTK /\ amem_rng FA (sp - FA) /\ amem_rng NF IB_NFR /\ amem_rng ZP 112 /\ amem_rng S 7176
            /\ amem_rng CP 48 /\ amem_rng W WN /\ amem_rng INP INN /\ amem_rng NIN NN /\ amem_rng IB_LENFIX 2048
            /\ amem_rng IB_DISTFIX 128 /\ amem_rng IB_ORDER 38 /\ amem_rng A_SHGOT 8 /\ amem_rng A_SHVAR 8;
    (* the shadow bytes the callees poison and give back (their stack's) miss the shadow facts IBMEM keeps *)
    bx_sh_CN : shadow_of CS + Z.of_nat (nshz CS IB_CSTK) <= shadow_of NF \/ shadow_of NF + 8 <= shadow_of CS;
    bx_sh_Cx : forall P len, (P, len) = (ZP, 112) \/ (P, len) = (S, 7176) \/ (P, len) = (CP, 48) \/ (P, len) = (W, WN)
                             \/ (P, len) = (INP, INN) \/ (P, len) = (NIN, NN) \/ (P, len) = (IB_LENFIX, 2048)
                             \/ (P, len) = (IB_DISTFIX, 128) \/ (P, len) = (IB_ORDER, 38) ->
               shadow_of CS + Z.of_nat (nshz CS IB_CSTK) <= shadow_of P \/ shadow_of P + Z.of_nat (nshz P len) <= shadow_of CS;
    (* r5 (                ): the callees' stack in HighMem (__asan_memcpy / __asan_memset's HIGHMEM_LO <= sp - AM_STK) *)
    bx_CShi : HIGHMEM_LO <= CS;
    (* r5: the window ends on a granule, so its shz is an shz0 (out()'s run reads it whole); the driver's is 32 KiB *)
    bx_W8 : (W + WN) mod 8 = 0 }.

  (** the frame's constants (          , frame slots: the CONST ones, all written once in the entry) *)
  Definition ib_fslots : list (Z * Z) :=
    (* zlib 1.4 (                 , STATEMENT EDIT): the slot numbers are the 1.4 entry's, read off the 1.4 code
       (+0x50 .. +0x374) by                  ; the same run on the 1.3.1 code gives the 1.3.1 list back
       (                               ). The entries keep the 1.3.1 order; (16, S) is new at 1.4 (the state pointer,
       stored at +0x328). *)
    [(8, S + 680); (24, STORED); (40, S + 116); (48, S + 112); (56, S + 808); (64, TYPE); (72, ZP + 32);
     (96, NF); (104, shadow_of NF); (120, S + 140); (128, S + 160); (136, 65535); (144, S + 96);
     (152, ZP + 24); (160, S + 104); (176, CP); (168, S + 128); (192, shadow_of (ZP + 48)); (200, ZP + 48);
     (208, shadow_of (S + 12)); (216, S + 12); (224, S + 152); (384, S + 156); (232, S + 148);
     (248, shadow_of ZP); (256, ZP + 8); (272, BAD); (304, shadow_of (S + 88)); (312, S + 88); (288, S + 76);
     (184, AddrA.f_ib_out); (280, shadow_of (S + 76)); (264, ZP); (320, shadow_of (S + 72)); (328, S + 72);
     (352, - TYPE); (376, S + 144); (360, shadow_of (S + 8)); (368, S + 8); (80, S + 1384); (432, CP);
     (408, S + 136); (416, S + 108); (424, S + 120); (400, AddrA.f_ib_in); (440, S + 168); (464, NF); (112, NF);
     (16, S)].
  (* 112 (1.3.1: 104;           , ZIB_A): the fake frame, which the epilogue reads into a6 for the flag write
     (`ld a0,56(a6); sb zero,0(a0)`); with use-after-return on it is NF *)
  Definition ibframe (M : word -> option byte) : Prop :=
    (forall r o, In (r, o) ib_saved -> cell s6a_segs M (sp - IB_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
    /\ (forall o c, In (o, c) ib_fslots -> cell s6a_segs M (FA + o) 8 c).

  (** the registers every arm and the head share. zlib 1.4 (unit-d           , walk-internal,             's ruling
            ): x22 = s6 holds strm (ZP) at the head: the entry's `mv s6,a0` (+0x70) and every rejoin's
      `ld s6,264(s1)` (frame 264 = ZP) or `mv s6,s10` after `mv s10,s6`. At 1.3.1 it was S + 144 (&ncode); at 1.4
      S + 144 is reloaded from frame 376 into temporaries and no saved register keeps it. *)
  Definition IBFIX (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 23 = zw (NF + 32) /\ getr R 25 = zw SHB
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 22 = zw ZP.
  (* at inf_leave (r10,               , P's IbCtx6p.IBFIXL): IBFIX without s4 = &ncode. TABLE's CODELENS and LEN's
     decodes call in() with s4 holding a bit count, and the leave path restores s4 from the save area *)
  Definition IBFIXL (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 23 = zw (NF + 32) /\ getr R 25 = zw SHB
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.
  Lemma IBFIX_L : forall R, IBFIX R -> IBFIXL R.
  Proof. intros R (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _). repeat split; assumption. Qed.
  (* at the head (zlib 1.4, unit-d           ): x26 = s10 holds the in() pointer (the entry's `mv s10,a1` at +0x54;
     each rejoin reloads `ld s10,400(s1)`; in() is `jalr s10`, with in_desc from frame 432); x19 = s3 holds left (the
     head spills it, `sd s3,392(s1)` at +0x374). At 1.3.1 x26 held CP. *)
  Definition IBHEAD (w : iw) (R : bvmap 5 word) : Prop :=
    IBFIX R /\ getr R 26 = zw AddrA.f_ib_in /\ getr R 19 = zw (ir_left (w_r w)).
  (* at an arm's entry (zlib 1.4, unit-d           ): x20 = s4 = (S + 108) >> 3 (`ld a1,416(s1); srl s4,a1,3` at
     +0x3b0, just before the jump table), x26 = s10 still the in() pointer, ret = s3 = -2 and its END-twin s8 = -2;
     left in the frame at FA + 392. At 1.3.1 x20 held CP and x26 held (S + 108) >> 3. *)
  Definition IBARM (R : bvmap 5 word) : Prop :=
    IBFIX R /\ getr R 20 = zw (Z.shiftr (S + 108) 3) /\ getr R 26 = zw AddrA.f_ib_in /\ getr R 19 = zw (-2)
    /\ getr R 24 = zw (-2).
  (** the C locals in registers: hold, bits, have (v kept as the first argument, as on P). zlib 1.4 (unit-d
                ): and put, in x12 = a2 (W + put), at the head and at an arm's entry (the dispatch does not touch a2).
      At 1.3.1 put lived in the frame (IBMEM's bm_put) *)
  Definition IBVARS (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 27 = zw (ir_hold r) /\ getr R 18 = zw (ir_bits r) /\ getr R 21 = zw (ir_have r)
    /\ getr R 12 = zw (W + ir_put r).
  (* at inf_leave: ret in s6, its END-twin (Z_BUF_ERROR when ret = Z_STREAM_END) in s3; have in s5; left in the frame *)
  #[using="v"]
  Definition IBVARSL (w : iw) (R : bvmap 5 word) : Prop :=
    getr R 21 = zw (ir_have (w_r w)).

  (** the memory (IbCtx6p's IBMEM over the ASan image; next at NF + 32, put at FA + 288, the shadow facts) *)
  Definition ibst : Type := @bst ZArmsGen.ib_inst ZArmsGen.ib_outst.
  (* a code-table pointer's address: the state's codes array, or infback.c's fixed tables *)
  Definition ib_codeptr (c : codeptr) : Z :=
    match c with
    | CDyn ofs => S + 1384 + 4 * ofs
    | CLenfix => IB_LENFIX
    | CDistfix => IB_DISTFIX
    end.
  Definition ibarrs (s : inflate_state) (M : word -> option byte) : Prop :=
    arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
    /\ cells s6a_segs M (S + 168) 2 2 320 (arr_get (is_lens s))
    /\ cells s6a_segs M (S + 808) 2 2 288 (arr_get (is_work s))
    /\ cells s6a_segs M (S + 1384) 4 4 1444 (arr_get (is_codes s))
    /\ (forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens s) i < 65536)
    /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work s) i < 65536)
    /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2 ^ 32)
    /\ cell s6a_segs M (S + 80) 4 (is_wnext s) /\ cell s6a_segs M (S + 7160) 4 (is_sane s).
  (* the shadow facts: the base, every range the call reads or writes (one shz0 over the state block,          
           ), the tables, `next`'s shadow byte, and the callees' stack *)
  Definition ibshadow (M : word -> option byte) : Prop :=
    cell s6a_segs M A_SHGOT 8 A_SHVAR /\ cell s6a_segs M A_SHVAR 8 SHB
    /\ shz0 s6a_segs M S 7176 /\ shz0 s6a_segs M ZP 112 /\ shz0 s6a_segs M CP 48 /\ shz s6a_segs M W WN
    /\ (0 < INN -> shz s6a_segs M INP INN) /\ (0 < NN -> shz s6a_segs M NIN NN)
    /\ shz0 s6a_segs M IB_LENFIX 2048 /\ shz0 s6a_segs M IB_DISTFIX 128 /\ shz s6a_segs M IB_ORDER 38
    /\ cell s6a_segs M (shadow_of (NF + 32)) 1 0
    /\ StackA.stk_shz0 s6a_segs M CSP IB_CSTK.

  Record IBMEM (b : ibst) (I0 : Z) (M : word -> option byte) : Prop := IBM {
    bm_rod : roda_clear M;
    bm_mode : cell s6a_segs M (S + 8) 4 (is_mode (w_s (b_w b)));
    bm_last : cell s6a_segs M (S + 12) 4 (is_last (w_s (b_w b)));
    bm_wsize : cell s6a_segs M (S + 72) 4 (is_wsize (w_s (b_w b)));
    bm_whave : cell s6a_segs M (S + 76) 4 (is_whave (w_s (b_w b)));
    bm_window : cell s6a_segs M (S + 88) 8 W;
    bm_win : cells s6a_segs M W 1 1 WN (arr_get (is_window (w_s (b_w b))));
    bm_in : cells s6a_segs M (I0 + ir_next (w_r (b_w b))) 1 1 (ir_have (w_r (b_w b)))
              (fun j => arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j));
    bm_next : cell s6a_segs M (NF + 32) 8 (I0 + ir_next (w_r (b_w b)));
    (* zlib 1.4 (unit-d           ): put's SPILL slot is FA + 296 (`ld a3,296(s1)` at +0x1a00 is put, shadow-checked
       at +0x1a80 before `*put++`); FA + 288 holds S + 76 (ib_fslots; `ld a0,288(s1); sw s3,0(a0)` = whave = left).
       At 1.4 put itself lives in a2 at the head (IBVARS): the entry loads it there (`ld a2,88(a7)` at +0x27c, the
       window), every rejoin sets a2, and only TABLE's entry (+0x410) and LEN's slow path (+0x1628) spill it to
       FA + 296. So the slot holds SOME value at the head (after LEN's fast path an older put): IBMEM keeps only that.
       At 1.3.1 put lived in this slot (then FA + 288) for the whole loop. *)
    bm_put : exists p0 : Z, cell s6a_segs M (FA + 296) 8 p0;
    bm_inrng : 0 <= ir_have (w_r (b_w b))
               /\ (ir_have (w_r (b_w b)) = 0
                   \/ (NIN <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= NIN + NN)
                   \/ (INP <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= INP + INN));
    bm_ctx : cell s6a_segs M CP 8 INP /\ cell s6a_segs M (CP + 8) 4 (zlength (snd (b_i b)))
             /\ cell s6a_segs M (CP + 12) 4 (if fst (b_i b) then 1 else 0)
             /\ cell s6a_segs M (CP + 16) 8 (ZArmsGen.ibo_total (b_o b)) /\ cell s6a_segs M (CP + 24) 8 (ZArmsGen.ibo_calls (b_o b))
             /\ cell s6a_segs M (CP + 32) 4 (ZArmsGen.ibo_stopped (b_o b)) /\ cell s6a_segs M (CP + 40) 8 (ZArmsGen.ibo_h (b_o b));
    bm_inp : fst (b_i b) = false ->
             zlength (snd (b_i b)) = INN /\ cells s6a_segs M INP 1 1 INN (arr_get (arr_of_list (snd (b_i b))));
    bm_zs : (exists ma, cell s6a_segs M (ZP + 48) 8 ma) /\ cell s6a_segs M (ZP + 56) 8 S;
    bm_tabs : is_mode (w_s (b_w b)) = LEN ->
      cell s6a_segs M (S + 120) 8 (ib_codeptr (is_lencode (w_s (b_w b))))
      /\ cell s6a_segs M (S + 128) 8 (ib_codeptr (is_distcode (w_s (b_w b))))
      /\ cell s6a_segs M (S + 136) 4 (is_lenbits (w_s (b_w b))) /\ cell s6a_segs M (S + 140) 4 (is_distbits (w_s (b_w b)))
      /\ (forall o, is_lencode (w_s (b_w b)) = CDyn o ->
                   cells s6a_segs M (S + 1384) 4 4 1444 (arr_get (is_codes (w_s (b_w b)))));
    bm_fr : ibframe M;
    bm_sh : ibshadow M;
    bm_map_f : mapped M FA (sp - FA);
    bm_map_N : mapped M NF IB_NFR;
    bm_map_Z : mapped M ZP 112;
    bm_map_S : mapped M S 7176;
    bm_map_W : mapped M W WN;
    bm_map_C : mapped M CP 48;
    bm_map_cs : mapped M (bc_CSP v - IB_CSTK) IB_CSTK;
    bm_arrs : ibarrs (w_s (b_w b)) M;
    (* r4 (                ): the runtime's static cells (__asan_memcpy / __asan_memset's, the UAR flag and its .got
       slot, the layout cells; the shadow base again, as in ibshadow) *)
    bm_rt : RtCellsA.rt_cellsA M;
    (* r5 (                ): no mapped byte in a read-only segment, and the asan_win of the window and the input
       buffers (Callee6a r3's, for __asan_memcpy) *)
    bm_inv : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M;
    bm_awin : Callee6a.asan_win M W WN /\ (0 < INN -> Callee6a.asan_win M INP INN)
              /\ (0 < NN -> Callee6a.asan_win M NIN NN) }.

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

  (** what an arm may write: the slots and save area, `next`, the callees' stack and its shadow, the state, the
      z_stream's first 56 bytes, the ctx's served flag and out()'s counters, the window *)
  Definition ib_mframe (M M' : word -> option byte) : Prop :=
    (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 40)
          -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IB_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 56)
          -> ~ ((CP + 12 <= bv_unsigned x < CP + 36) \/ (CP + 40 <= bv_unsigned x < CP + 48))
          -> ~ (W <= bv_unsigned x < W + WN)
          -> M' x = M x).

  (** the walk state with put replaced (r5): STORED's copy loop relates memory to the state with frame 288's put *)
  Definition setput (w : iw) (p : Z) : iw := wset_r w (irset_put (w_r w) p).
  Definition bput (b : ibst) (p : Z) : ibst := bset_w b (setput (b_w b) p).
  Lemma bput_id : forall b : ibst, bput b (ir_put (w_r (b_w b))) = b.
  Proof. intros [[s c [nx hv pt lf hd bt i o rt]] bi bo]. reflexivity. Qed.

  (** an arm's end: back at the head on BOk (left in s6, mode in memory), or at inf_leave on BOut (ret in s6, its
      END-twin in s3, left in the frame). r5: on BOut IBMEM holds up to put (bput): inf_leave never reads put, and
      STORED's copy loop keeps put in s2, so frame 288 may hold an older one there *)
  Definition ib_arm_post {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_mframe M M' /\
    match res with
    (* zlib 1.4 (unit-d           ): back at pcb_disp (+ 0x378) the head has already spilled left (`sd s3,392(s1)`
       at + 0x374; at 1.3.1 the dispatch did it), so the arm's end states that cell too *)
    | BOk _ _ b' => pc' = pcb_disp /\ (exists I0', IBMEM b' I0' M') /\ IBHEAD (b_w b') R' /\ IBVARS (b_w b') R'
                    /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b')))
    (* zlib 1.4 (unit-d           ,             's              , "IBFIX set"): inf_leave stores strm->next_in
       through s6 (`sd a0,0(s6)` at + 0x27c4), so BOut gives IBFIX (s6 = strm) where it gave IBFIXL *)
    | BOut _ b' => pc' = pcb_leave /\ (exists I0' p', IBMEM (bput b' p') I0' M') /\ IBFIX R' /\ IBVARSL (b_w b') R'
                 /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b')))
                 /\ getr R' 19 = zw (ir_ret (w_r (b_w b')))
                 /\ getr R' 24 = zw (if ir_ret (w_r (b_w b')) =? Z_STREAM_END then Z_BUF_ERROR else ir_ret (w_r (b_w b')))
    end.
End Ctx.
End FXG.

(* ibarrs across stores elsewhere: peel each wbytes (the side goals are the stores' separations), then the hypothesis
   (IbCtx6p's) *)
Ltac arrs_w H :=
  lazymatch goal with
  | |- ibarrs _ _ (wbytes _ _ _) =>
      apply ibarrs_wbytes; [lia | lia | lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; lia
                           | rewrite ?length_Z_to_le_bytes; lia | arrs_w H]
  | |- _ => exact H
  end.
