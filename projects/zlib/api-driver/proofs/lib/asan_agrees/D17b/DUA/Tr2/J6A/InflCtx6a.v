(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                                  (b) for J6A (            's YES       ): loop_postA states memory for InflCallC.lfix stop w' (one line) and this text Requires J6U/InflCallC; nothing else changed *)
(*                    the      tree's InflCtx6a (md5                                 ) with the kind-(i) zlib 1.4 code facts only: LFIXA, LFIXLA, LVARSA, LREGA_arm, ENTRYA (            's choice B,       ) *)
(*                    from InflCtx6a.v (md5                                 ), numerals remapped 0x2734=0x2684,0x29ac=0x28f4,0xef4=0xed4,0x1264=0x11e4,0xcb0=0xc9c,0x1598=0x165c *)
(* reloc14 b73ec0e22e534dbfd9389a58be45927a *)
(* inflate() on ASan, G0 (g-residue,           ,          ): the walk context and the arm / loop statements on the dsl
   ASan image (set 16, AddrA), the footprint-form twin of              (      's, gzip included) with ZIB_A's ASan layer
   (J6BA/IbCtx6a). STATEMENTS ONLY, draft r0 for          's fit. The code is mapped in                             
   (offsets from AddrA.f_inflate).
   - The frame: the save area at sp - 640 (s0 = sp), the slots off FA = s1 = (sp - 640) & -32 (60-odd CONST slots
     written once in the entry: ia_fslots), and ASan's frame for the one addressable local, hbuf[4], at NF (shadow
     f1 f1 f1 f1 04 f3 f3 f3). NF and the callees' sp CSP are constants of the call (as on inflateBack: the arms hold for
     any NF / CSP; only the entry and the epilogue look at the use-after-return flag).
   - The C locals: next in the frame at FA + 496 (the dispatch reloads s5 from it), put at FA + 424, out at FA + 432,
     ret at FA + 288; hold, bits, have, left in s10, s3, s8, t5. At an arm's entry (after the jump table) s5 = next too.
   - An arm statement runs from the arm's pc to the next arm's pc (through the dispatch head +0x46c and the jump table),
     to inf_leave (+0x4c04, after the shadow check of &next_out), or to the return (+0x4f20), as J6U's arm_stmt: C's
     fallthroughs (FLAGS -> TIME -> ..., LEN -> LENEXT, DIST -> DISTEXT) are inside one arm's run, which is how J6U's
     `dispatch` reads them.
   - strm->msg: some value (as IbCtx6a; the whole-call contract decides what it must be). gz_header: none (head = 0, as
     J6U's arm_stmt0).
   The model is J6U's: InflateArms' `dispatch ivar_16 flush`, `inf_loop`, J6U's LX / same_blocks, InflateInvC's pinvc; ivar_16 is the driver's set-16 zlib.
   r6: ictxA's last field ia_FK bounds frame 432's fake-frame address (LEN's fast path reloads a0 from it).
   r7 (note a0-fk-1700;          's fit       ,          ): a0 holds that fake frame through the whole loop (the
   dispatch head and the goto-inf_leave trampolines leave it alone, the calls reload it from frame 432) and the leave's
   no-call path and the return block read it without a reload, so LFIXA, LFIXLA and LREGA_ret state
   `getr R 10 = zw FK`, last.
   r9 (KEEP,          ): icvA gains the heap's layout ca_L and the caller's live blocks ca_LB, last. MFRAMEA's scratch
   exception spares keepA: the live blocks, their fake frames' shadow, and the fake stack's fixed bytes. So inflate's
   body gives FrameA.fk_keep_out and the fixed bytes kept (EXT's KEEP and FLAGS premises).
   r10 (the header layer's interface,          ; U's E13,        option A): icvA gains state->head, ca_hd, last, and
   LMEMA's scalars read the head cell as ca_hd (was 0), so every arm holds with or without a gz_header. A header arm
   (HEAD .. HCRC) with none states arm_stmtA0 (ca_hd = 0, U's arm_stmt0); with one, J6A/InflHdSA's harm_stmtA. The
   loop statement takes ca_hd = 0 (U's loop_stmt). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface.   (* r9: KEEP *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflCallC.   (* zlib 1.4, ruling (b): ndfix / lfix (image-free) *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** ** Code points (            ) *)
Definition pca_inflate : Z := AddrA.f_inflate.
Definition pca_disp : Z := (addr! (AddrA.f_inflate + 0x46c)).    (* the dispatch head: shadow check, mode, the table *)
Definition pca_leave : Z := (addr! (AddrA.f_inflate + 0x4b5c)).  (* inf_leave's RESTORE, after next_out's shadow check *)
Definition pca_ret : Z := (addr! (AddrA.f_inflate + 0x4e88)).    (* the hbuf frame retired, a0 = s11, the epilogue *)
Definition pca_default : Z := (addr! (AddrA.f_inflate + 0x4b20)).  (* a mode above MEM (SYNC): the switch's default *)
(* the jump table ([a1115], 31 words): each mode's arm *)
Definition pca_arm (m : Z) : Z :=
  if m =? HEAD then (addr! (AddrA.f_inflate + 0x4c4))
  else if m =? FLAGS then (addr! (AddrA.f_inflate + 0x7b4))
  else if m =? TIME then (addr! (AddrA.f_inflate + 0x820))
  else if m =? OS then (addr! (AddrA.f_inflate + 0x66c))
  else if m =? EXLEN then (addr! (AddrA.f_inflate + 0xa6c))
  else if m =? EXTRA then (addr! (AddrA.f_inflate + 0x1f6c))
  else if m =? NAME then (addr! (AddrA.f_inflate + 0x2684))
  else if m =? COMMENT then (addr! (AddrA.f_inflate + 0x28f4))
  else if m =? HCRC then (addr! (AddrA.f_inflate + 0x2b4c))
  else if m =? DICTID then (addr! (AddrA.f_inflate + 0x9fc))
  else if m =? DICT then (addr! (AddrA.f_inflate + 0xed4))
  else if m =? TYPE then (addr! (AddrA.f_inflate + 0xf7c))
  else if m =? TYPEDO then (addr! (AddrA.f_inflate + 0xf8c))
  else if m =? STORED then (addr! (AddrA.f_inflate + 0xacc))
  else if m =? COPY_ then (addr! (AddrA.f_inflate + 0x11cc))
  else if m =? COPY then (addr! (AddrA.f_inflate + 0x11e4))
  else if m =? TABLE then (addr! (AddrA.f_inflate + 0x554))
  else if m =? LENLENS then (addr! (AddrA.f_inflate + 0xc9c))
  else if m =? CODELENS then (addr! (AddrA.f_inflate + 0x165c))
  else if m =? LEN_ then (addr! (AddrA.f_inflate + 0x2e3c))
  else if m =? LEN then (addr! (AddrA.f_inflate + 0x2e54))
  else if m =? LENEXT then (addr! (AddrA.f_inflate + 0x5e0))
  else if m =? DIST then (addr! (AddrA.f_inflate + 0x33b4))
  else if m =? DISTEXT then (addr! (AddrA.f_inflate + 0x5c0))
  else if m =? MATCH then (addr! (AddrA.f_inflate + 0x3810))
  else if m =? LIT then (addr! (AddrA.f_inflate + 0x9a4))
  else if m =? CHECK then (addr! (AddrA.f_inflate + 0xb44))
  else if m =? LENGTH then (addr! (AddrA.f_inflate + 0x23d0))
  else if m =? DONE then (addr! (AddrA.f_inflate + 0x4a1c))
  else if m =? BAD then (addr! (AddrA.f_inflate + 0x4b50))
  else if m =? MEM then (addr! (AddrA.f_inflate + 0x4b18))
  else pca_default.

(* the save area [sp - 640, sp) (offsets from sp - 640), and the slots' base FA *)
Definition IA_SAVE : Z := 640.
Definition ia_saved : list (Z * Z) :=
  [(1, 632); (8, 624); (9, 616); (18, 608); (19, 600); (20, 592); (21, 584); (22, 576); (23, 568);
   (24, 560); (25, 552); (26, 544); (27, 536)].
Definition fa_ofA (sp : Z) : Z := Z.land (sp - IA_SAVE) (-32).
(* the hbuf frame [NF, NF + 64) and the stack the callees may use below CSP *)
Definition IA_NFR : Z := 64.
Definition IA_CSTK : Z := 16384.
(* inflate.c's fixed tables and code-length order (read with a shadow check) *)
Definition IA_LENFIX : Z := AddrA.d_inflate__fixedtables__lenfix.
Definition IA_DISTFIX : Z := AddrA.d_inflate__fixedtables__distfix.
Definition IA_ORDER : Z := AddrA.d_inflate__order.
(* hbuf's shadow: left redzone, 4 addressable bytes, right redzone *)
Definition ia_hbuf_sh : list byte :=
  map (Z_to_bv 8) [0xf1; 0xf1; 0xf1; 0xf1; 4; 0xf3; 0xf3; 0xf3].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** ** The call's constants *)
Record icvA : Type := ICVA {
  ca_sp : Z;              (* the caller's sp *)
  ca_R0 : bvmap 5 word;   (* the registers at entry *)
  ca_ZP : Z;              (* strm *)
  ca_S : Z;               (* strm->state *)
  ca_I0 : Z;              (* the input buffer (next_in at the call's start) *)
  ca_P0 : Z;              (* the output buffer (next_out at the call's start) *)
  ca_WB : Z;              (* state->window (0 before the first allocation) *)
  ca_NI : Z;              (* the input's length *)
  ca_NO : Z;              (* the output's length *)
  ca_WN : Z;              (* the window's length *)
  ca_flush : Z;
  ca_TOT0 : Z;
  ca_fa : Z; ca_ff : Z; ca_opq : Z;   (* zalloc, zfree, opaque *)
  ca_NF : Z;              (* the hbuf frame [NF, NF + 64): the real-stack FA - 64 or a fake frame *)
  ca_CSP : Z;             (* the callees' sp: they use [CSP - IA_CSTK, CSP) *)
  ca_SCR : list (Z * Z);  (* the runtime's scratch ranges a callee may leave changed (fake region, its shadow) *)
  ca_FK : Z;              (* frame 432: the fake frame's address (the flag set), or 0 *)
  (* r9 (KEEP,          ): the heap's layout and the caller's live blocks, which the arms keep (keepA) *)
  ca_L : ABase.alayout;
  ca_LB : list ABase.ablock;
  (* r10: state->head, the gz_header record (0: none); the call never changes it *)
  ca_hd : Z }.

Section Ctx.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation flush := (ca_flush v). Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation ZA := (ca_fa v). Local Abbreviation ZF := (ca_ff v). Local Abbreviation OPQ := (ca_opq v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** the call's ranges and separations (J6U's ictx, with IbCtx6a's stack pieces and layout facts) *)
  Record ictxA : Prop := ICTXA {
    ia_ret : bv_unsigned (getr R0 1) mod 2 = 0;
    ia_sp : AddrA.img_hi + IA_SAVE + 32 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0 /\ sp <= 2 ^ 47;
    ia_NF : AddrA.img_hi <= NF /\ NF + IA_NFR <= 2 ^ 47 /\ NF mod 32 = 0;
    ia_CSP : AddrA.img_hi + IA_CSTK <= CSP /\ CSP <= 2 ^ 47 /\ CSP mod 16 = 0;
    ia_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63 /\ ZP mod 8 = 0;
    ia_S : 0 < S /\ S + 7176 < 2 ^ 63 /\ S mod 16 = 0;
    ia_I0 : 0 < I0 /\ I0 + NI < 2 ^ 63 /\ 4 <= NI < 2 ^ 31;   (* U's E9p (             ): I0 = next_in - 4, NI counts the pad *)
    ia_P0 : 0 < P0 /\ P0 + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31;
    ia_WB : 0 <= WB /\ WB + WN < 2 ^ 63 /\ (WN = 0 /\ WB = 0 \/ 0 < WN <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0);
    ia_flush : 0 <= flush <= 6;
    ia_TOT0 : 0 <= TOT0 < 2 ^ 64;
    ia_hooks : 0 <= ZA < 2 ^ 64 /\ 0 <= ZF < 2 ^ 64 /\ 0 <= OPQ < 2 ^ 64;
    (* the three stack pieces (slots and save area [FA, sp), the hbuf frame, the callees' stack), pairwise apart *)
    ia_d_fN : NF + IA_NFR <= FA \/ sp <= NF;
    ia_d_fC : CSP <= FA \/ sp <= CS;
    ia_d_NC : NF + IA_NFR <= CS \/ CSP <= NF;
    (* everything else apart from the three stack pieces *)
    ia_d_sZ : forall x, ZP <= x < ZP + 112 -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR);
    ia_d_sS : forall x, S <= x < S + 7176 -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR);
    ia_d_sI : forall x, I0 <= x < I0 + NI -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR);
    ia_d_sP : forall x, P0 <= x < P0 + NO -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR);
    ia_d_sW : forall x, WB <= x < WB + WN -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR);
    ia_d_ZS : sep ZP 112 S 7176;
    ia_d_ZI : sep ZP 112 I0 NI;
    ia_d_ZO : sep ZP 112 P0 NO;
    ia_d_ZW : sep ZP 112 WB WN;
    ia_d_SI : 0 < NI -> sep S 7176 I0 NI;
    ia_d_SP : 0 < NO -> sep S 7176 P0 NO;
    ia_d_SW : sep S 7176 WB WN;
    ia_d_IP : sep I0 NI P0 NO;
    ia_d_IW : 0 < NI -> sep I0 NI WB WN;
    ia_d_PW : 0 < NO -> sep P0 NO WB WN;
    (* above the image *)
    ia_o_Z : AddrA.img_hi <= ZP;
    ia_o_S : AddrA.img_hi <= S;
    ia_o_I : 0 < NI -> AddrA.img_hi <= I0;
    ia_o_P : 0 < NO -> AddrA.img_hi <= P0;
    ia_o_W : 0 < WN -> AddrA.img_hi <= WB;
    (* the layout (DUA/LayoutA): every range the call reads or writes is client memory *)
    ia_am : amem_rng CS IA_CSTK /\ amem_rng FA (sp - FA) /\ amem_rng NF IA_NFR /\ amem_rng ZP 112 /\ amem_rng S 7176
            /\ amem_rng I0 NI /\ (0 < NO -> amem_rng P0 NO) /\ (0 < WN -> amem_rng WB WN) /\ amem_rng IA_LENFIX 2048
            /\ amem_rng IA_DISTFIX 128 /\ amem_rng IA_ORDER 38 /\ amem_rng A_SHGOT 8 /\ amem_rng A_SHVAR 8;
    (* the shadow bytes the callees poison and give back (their stack's) miss the shadow facts LMEMA keeps *)
    ia_sh_CN : shadow_of CS + Z.of_nat (nshz CS IA_CSTK) <= shadow_of NF \/ shadow_of NF + 8 <= shadow_of CS;
    ia_sh_Cx : forall P len, (P, len) = (ZP, 112) \/ (P, len) = (S, 7176) \/ (P, len) = (I0, NI) \/ (P, len) = (P0, NO)
                             \/ (P, len) = (WB, WN) \/ (P, len) = (IA_LENFIX, 2048) \/ (P, len) = (IA_DISTFIX, 128)
                             \/ (P, len) = (IA_ORDER, 38) ->
               shadow_of CS + Z.of_nat (nshz CS IA_CSTK) <= shadow_of P \/ shadow_of P + Z.of_nat (nshz P len) <= shadow_of CS;
    ia_CShi : HIGHMEM_LO <= CS;
    ia_W8 : (WB + WN) mod 8 = 0;
    (* frame 432: the fake frame __asan_stack_malloc_N gave, or 0 *)
    ia_FK : 0 <= FK < 2 ^ 63 }.

  (** the frame's constants (            , the CONST slots, all written once in the entry) *)
  Definition ia_fslots : list (Z * Z) :=
    (* zlib 1.4 (                 , STATEMENT EDIT): the slot numbers are the 1.4 entry's, read off the 1.4 code
       (+0x250 .. +0x468) by                  ; the same run on the 1.3.1 code gives the 1.3.1 list back. The
       entries keep the 1.3.1 order (each value at its new slot); (72, S) is new at 1.4 (the state pointer itself,
       stored at +0x42c; the DIST arm reloads it). *)
    [(8, ZP + 32); (16, S + 32); (24, S + 68); (32, S + 680); (56, NF + 32); (64, S + 7168); (80, S + 1384);
     (88, S + 808); (96, S + 160); (104, S + 24); (128, S + 144); (136, S + 152); (144, S + 148); (40, S + 88);
     (160, S + 7160); (48, S + 80); (152, S + 76); (192, S + 128); (168, flush - 5); (176, S + 136); (120, S + 140);
     (184, S + 120); (216, S + 116); (200, S + 112); (208, S + 156); (224, ZP + 48); (232, flush); (240, S + 7164);
     (248, S + 72); (256, ZP + 40); (264, S + 96); (272, ZP + 24); (280, ZP + 8); (296, S + 48);
     (304, shadow_of (ZP + 32)); (312, shadow_of (ZP + 8)); (320, shadow_of (S + 96)); (328, shadow_of ZP);
     (352, S + 12); (336, NI - 4); (344, ZP + 96); (360, shadow_of (ZP + 24)); (368, shadow_of (S + 104)); (376, S + 104);
     (384, S + 16); (400, S + 168); (392, S + 40); (408, S + 8); (456, S + 28); (448, shadow_of (S + 8));
     (440, -16180); (464, S + 108); (480, S + 56); (472, BAD); (528, NF); (416, FK); (72, S)].
  (* 416 (1.3.1: 432) holds the fake frame (0 on the real stack): FK, a call constant; the LEN fast path reloads a0
     from it *)
  Definition iframeA (M : word -> option byte) : Prop :=
    (forall r o, In (r, o) ia_saved -> cell s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
    /\ (forall o c, In (o, c) ia_fslots -> cell s6a_segs M (FA + o) 8 c).

  (** the z_stream (J6U's izs6; r8: strm->msg one of the model message's strings, MsgA.msgA_ok, as srep's zmsg) *)
  Definition izsA (M : word -> option byte) (c : icall) : Prop :=
    cell s6a_segs M (ZP + 0) 8 (I0 + ic_next_in c) /\ cell s6a_segs M (ZP + 8) 4 (ic_avail_in c)
    /\ cell s6a_segs M (ZP + 16) 8 (ic_total_in c)
    /\ cell s6a_segs M (ZP + 24) 8 (P0 + ic_next_out c) /\ cell s6a_segs M (ZP + 32) 4 (ic_avail_out c)
    /\ cell s6a_segs M (ZP + 40) 8 (ic_total_out c)
    /\ (exists ma, cell s6a_segs M (ZP + 48) 8 ma /\ MsgA.msgA_ok (ic_msg c) ma)
    /\ cell s6a_segs M (ZP + 56) 8 S
    /\ cell s6a_segs M (ZP + 64) 8 ZA /\ cell s6a_segs M (ZP + 72) 8 ZF /\ cell s6a_segs M (ZP + 80) 8 OPQ
    /\ cell s6a_segs M (ZP + 96) 8 (ic_adler c)
    /\ cell s6a_segs M (ZP + 88) 4 (ic_data_type c).

  (** the shadow facts: every range the call reads or writes, the tables, hbuf's frame, the callees' stack *)
  Definition iashA (M : word -> option byte) : Prop :=
    shz0 s6a_segs M S 7176 /\ shz0 s6a_segs M ZP 112
    /\ (0 < NI -> shz s6a_segs M I0 NI) /\ (0 < NO -> shz s6a_segs M P0 NO) /\ (0 < WN -> shz s6a_segs M WB WN)
    /\ shz0 s6a_segs M IA_LENFIX 2048 /\ shz0 s6a_segs M IA_DISTFIX 128 /\ shz s6a_segs M IA_ORDER 38
    /\ Arr.u8ro s6a_segs M (shadow_of NF) ia_hbuf_sh
    /\ StackA.stk_shz0 s6a_segs M CSP IA_CSTK.

  (** the memory (J6U's LMEM over the ASan image, with the frame's VAR cells and the ASan facts) *)
  Record LMEMA (w : iw) (M : word -> option byte) : Prop := LMA {
    la_rod : roda_clear M;
    la_sc : isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M S (ISP ZP WB) (iset_head (w_s w) (ca_hd v));   (* r10 *)
    la_lens : cells s6a_segs M (S + 168) 2 2 320 (arr_get (is_lens (w_s w)));
    la_work : cells s6a_segs M (S + 808) 2 2 288 (arr_get (is_work (w_s w)));
    la_codes : cells s6a_segs M (S + 1384) 4 4 1444 (arr_get (is_codes (w_s w)));
    la_win : WN <> 0 -> cells s6a_segs M WB 1 1 WN (arr_get (is_window (w_s w)));
    la_in : cells s6a_segs M I0 1 1 NI (arr_get (ic_input (w_c w)));
    la_out : cells s6a_segs M P0 1 1 (ir_put (w_r w)) (arr_get (ic_outbuf (w_c w)));
    la_zs : izsA M (w_c w);
    la_fr : iframeA M;
    (* the frame's VAR cells: put, next, out, ret (left is in t5) *)
    la_putc : cell s6a_segs M (FA + 424) 8 (P0 + ir_put (w_r w));
    la_nextc : cell s6a_segs M (FA + 496) 8 (I0 + ir_next (w_r w));
    la_outc : cell s6a_segs M (FA + 432) 8 (ir_out (w_r w));
    la_retc : cell s6a_segs M (FA + 288) 8 (ir_ret (w_r w));
    la_sh : iashA M;
    la_rt : RtCellsA.rt_cellsA M;
    la_inv : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M;
    la_awin : (0 < WN -> Callee6a.asan_win M WB WN) /\ (0 < NI -> Callee6a.asan_win M I0 NI)
              /\ (0 < NO -> Callee6a.asan_win M P0 NO);
    la_map_f : mapped M FA (sp - FA);
    la_map_N : mapped M NF IA_NFR;
    la_map_Z : mapped M ZP 112;
    la_map_S : mapped M S 7176;
    la_map_P : mapped M P0 NO;
    la_map_W : WN <> 0 -> mapped M WB WN;
    la_map_cs : mapped M CS IA_CSTK }.

  (** the model's side conditions (J6U's LX, word for word with WN) *)
  Definition live_modeA (m : Z) : Prop := m <> SYNC.
  Definition bk_okA (m bk : Z) : Prop := (m = LENEXT -> 0 <= bk <= 64) /\ (m = DIST -> 0 <= bk <= 128).
  Definition LXA (w : iw) : Prop :=
    let s := w_s w in let c := w_c w in let r := w_r w in
    (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s))
     \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
    /\ (((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23)
        /\ (WN = 0 \/ (1 <= is_wbits s /\ WN = 2 ^ is_wbits s))) /\ live_modeA (is_mode s)
    /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r = ir_left r)
        \/ (is_flags s = -1 /\ is_wrap s = 0)
        \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
    /\ ir_in r = NI /\ - 2 ^ 31 <= ir_ret r < 2 ^ 31
    /\ - 1 <= ic_msg c <= 27
    /\ (is_havedict s = 0 \/ is_havedict s = 1)
    /\ bk_okA (is_mode s) (is_back s)
    /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).

  (** the registers every arm keeps or re-establishes (            ) *)
  Definition LFIXA (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF)
    /\ getr R 1 = zw (S + 8) /\ getr R 30 = zw (shadow_of (S + 8))
    /\ getr R 31 = zw (S + 108) /\ getr R 28 = zw (S + 28) /\ getr R 7 = zw (S + 56)
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 10 = zw FK.
  (* the C locals in registers: next (s10), have (s11), hold (s4), bits (s3), left (t4) at zlib 1.4 (      
                 x29 = t4; `lw t4,32(s2)` at f_inflate + 0x2a0) *)
  #[using="v"]
  Definition LVARSA (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r).
  (* at an arm's entry, what the dispatch sets. 1.3.1: s11 = Z_DATA_ERROR, ra = (S + 48) >> 3, frame 504 =
     (S + 92) >> 3. zlib 1.4 (                 ): s7 = Z_DATA_ERROR (`li s7,-3`, f_inflate + 0x4a8). ra keeps S + 8
     (LFIXA). The dispatch's last two shifts are stored: frame 504 = (S + 56) >> 3 (`srl a2,t2,0x3; sd a2,504(s1)`,
     + 0x4b0 / + 0x4b4), and frame 488 = (S + 108) >> 3 (`srl a2,t6,0x3; sd a2,488(s1)`, + 0x4b8 / + 0x4bc), which a2
     still holds at the `jr a1`. So the fourth conjunct, which was ra's, is now a2's. ENTRYA carries both cells. *)
  Definition LREGA_arm (w : iw) (R : bvmap 5 word) : Prop :=
    LFIXA R /\ LVARSA w R /\ getr R 23 = zw (-3) /\ getr R 12 = zw (Z.shiftr (S + 108) 3).
  (* at inf_leave (+0x4c04) t3 and t6 are dead (r4,               ;                   ): LFIXA without them.
     CODELENS's leave paths arrive with t3 = a pointer or a bit count, and t6 = left. *)
  Definition LFIXLA (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF)
    /\ getr R 1 = zw (S + 8) /\ getr R 30 = zw (shadow_of (S + 8))
    /\ getr R 28 = zw (S + 28)
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 10 = zw FK.
  Lemma LFIXLA_of : forall R, LFIXA R -> LFIXLA R.
  Proof.
    intros R (A2 & A8 & A9 & A18 & A25 & A23 & A20 & A7 & A22 & A28 & A29 & A31 & A3 & A4 & A10).
    repeat split; assumption.
  Qed.
  (* at inf_leave (+0x4c04): RESTORE reads frame 448 (put) and s5 / s8 / s10 / s3 / t5; ret in s11 *)
  Definition LREGA_leave (w : iw) (R : bvmap 5 word) : Prop :=
    LFIXLA R /\ LVARSA w R /\ getr R 23 = zw (ir_ret (w_r w)).
  (* at the return (+0x4f20): rc in s11, a0 = the fake frame (frame 432) *)
  Definition LREGA_ret (rc : Z) (R : bvmap 5 word) : Prop :=
    getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 24 = zw (shadow_of NF) /\ getr R 25 = zw NF
    /\ getr R 23 = zw rc /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 10 = zw FK.

  (** J6U's same_blocks *)
  Definition same_blocksA (s s' : inflate_state) : Prop :=
    is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s /\ is_wbits s * is_wbits s' = is_wbits s * is_wbits s.

  (** r9 (KEEP,          ): the bytes of the scratch ranges an arm still keeps: the caller's live blocks and their
      fake frames' shadow (FrameA.fk_keep's), and the fake stack's fixed bytes, stack_size_log / needs_gc_ and every
      slot flag (DUA/FrameShA's fk_hdr_same / fk_flags_same) *)
  Definition fk_metaA (a : Z) : Prop :=
    (ABase.al_fake (ca_L v) + 88 <= a < ABase.al_fake (ca_L v) + 97)
    \/ (exists c pos, 0 <= c < AFake_iface.FK_NCLS /\ 0 <= pos < AFake_iface.fk_nframes c
                      /\ a = AFake_iface.fk_flag (ca_L v) c pos).
  Definition keepA (a : Z) : Prop :=
    ABase.in_block (ca_LB v) a \/ (exists a', ABase.in_fake (ca_LB v) a' /\ a = shadow_of a') \/ fk_metaA a.
  Definition scr_keepA (a : Z) : Prop := ~ in_franges (ca_SCR v) a \/ keepA a.

  (** what an arm may write: the slots and save area, hbuf, the callees' stack and its shadow, the state, the
      z_stream, the output from put0 to put1, and the scratch ranges but keepA (r9) *)
  Definition MFRAMEA (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 36) -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 112)
          -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1) -> scr_keepA (bv_unsigned x)
          -> M' x = M x).

  (** an arm's entry: memory, the model's side conditions, the registers, frame 504 *)
  Definition ENTRYA (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMA w M /\ LXA w /\ LREGA_arm w R /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3).

  (* LMEMA with frame 496 stale (r5): next lives in s5 / t0 / s3 inside an arm and goes back to frame 496 only before
     the dispatch, which reloads s5 from it; the leave paths keep it in s5 (RESTORE reads s5, not frame 496) *)
  Definition LMEMAN (w : iw) (M : word -> option byte) : Prop :=
    exists n0, LMEMA (wset_r w (irset_next (w_r w) n0)) M.
  Lemma LMEMAN_of : forall w M, LMEMA w M -> LMEMAN w M.
  Proof. intros [s c r] M H. exists (ir_next r). destruct r; exact H. Qed.
  (* r11 (                     ,    (A)       ): at a stop (inf_leave, the return) ret lives in s11, which
     LREGA_leave and LREGA_ret state, and frame 296 is dead. DONE sets s11 := 1 and BAD keeps s11 = -3; neither
     stores frame 296. So the stop post states LMEMA with next AND ret's frame slot stale. *)
  Definition LMEMANS (w : iw) (M : word -> option byte) : Prop :=
    exists n0 rt, LMEMA (wset_r w (irset_ret (irset_next (w_r w) n0) rt)) M.
  Lemma LMEMANS_of : forall w M, LMEMAN w M -> LMEMANS w M.
  Proof. intros [s c r] M (n0 & H). exists n0, (ir_ret r). destruct r; exact H. Qed.
  (* zlib 1.4 (                 ;             's YES         J6A takes        (b) as J6U did): memory at the loop's
     stop is [InflCallC.lfix stop w'], which is w' except at SRet Z_NEED_DICT: there the DICT arm added the frame's
     `in` (frame 336 = NI - 4, the plain avail_in) less have to total_in, where the padded record's ir_in is NI. *)
  Definition loop_postA (w0 : iw) (stop : istop) (w' : iw) (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    LMEMANS (InflCallC.lfix stop w') M' /\ LXA w' /\ same_blocksA (w_s w0) (w_s w')
    /\ match stop with
       | SLeave => LREGA_leave w' R'
       | SRet rc => LREGA_ret rc R' /\ rc <> Z_OK /\ - 2 ^ 31 <= rc < 2 ^ 31
                    /\ ic_next_out (w_c w') = ir_put (w_r w')
       end.
  Definition stop_pcA (stop : istop) : Z := match stop with SLeave => pca_leave | SRet _ => pca_ret end.

  Definition arm_postA (w : iw) (M : word -> option byte) (res : ares unit)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match res with
    | ARun _ w' => pc' = pca_arm (is_mode (w_s w')) /\ ENTRYA w' R' M'
                   /\ same_blocksA (w_s w) (w_s w') /\ MFRAMEA (ir_put (w_r w)) (ir_put (w_r w')) M M'
    | ALeave w' => pc' = pca_leave /\ loop_postA w SLeave w' R' M' /\ MFRAMEA (ir_put (w_r w)) (ir_put (w_r w')) M M'
    | ARet rc w' => pc' = pca_ret /\ loop_postA w (SRet rc) w' R' M' /\ MFRAMEA (ir_put (w_r w)) (ir_put (w_r w')) M M'
    end.
End Ctx.
#[global] Coercion LMEMANS_of : LMEMAN >-> LMEMANS.

(** the footprint (IbFp6a's IBFP for inflate's objects) *)
Section Fp.
  Variable v : icvA.
  Definition ia_objs : list (Z * Z) :=
    [(fa_ofA (ca_sp v), ca_sp v - fa_ofA (ca_sp v)); (ca_NF v, IA_NFR); (ca_ZP v, 112); (ca_S v, 7176);
     (ca_CSP v - IA_CSTK, IA_CSTK)].
  Record IAFP (RNG : footprint) : Prop := IAF {
    fa_obj : forall P L, In (P, L) ia_objs -> rng RNG P L;
    fa_in : 0 < ca_NI v -> rng RNG (ca_I0 v) (ca_NI v);
    fa_out : 0 < ca_NO v -> rng RNG (ca_P0 v) (ca_NO v);
    fa_win : 0 < ca_WN v -> rng RNG (ca_WB v) (ca_WN v);
    fa_img : rng RNG (addr! AddrA.img_lo) (addr! (AddrA.img_hi - AddrA.img_lo));
    fa_sh : forall P L, (In (P, L) ia_objs \/ ((P, L) = (ca_I0 v, ca_NI v) /\ 0 < ca_NI v)
                          \/ ((P, L) = (ca_P0 v, ca_NO v) /\ 0 < ca_NO v) \/ ((P, L) = (ca_WB v, ca_WN v) /\ 0 < ca_WN v)) ->
            rng RNG (shadow_of P) (Z.of_nat (nshz P L));
    fa_shimg : rng RNG (shadow_of (addr! AddrA.img_lo)) (Z.of_nat (nshz (addr! AddrA.img_lo) (addr! (AddrA.img_hi - AddrA.img_lo))));
    (* r11 (              ; YES g-residue       , FIT                 ): the 64-aligned shadow windows of the input's
       and the output's sub-ranges, as __asan_memcpy's contract (IbMcF6a) asks; COPY's call *)
    fa_wsh_in : forall P n, ca_I0 v <= P -> P + n <= ca_I0 v + ca_NI v -> 0 < n -> CalleeF6a.win_shad_rng RNG P n;
    fa_wsh_out : forall P n, ca_P0 v <= P -> P + n <= ca_P0 v + ca_NO v -> 0 < n -> CalleeF6a.win_shad_rng RNG P n }.
End Fp.

(** ** The statements: one arm, and the loop (J6U's arm_stmt / loop_stmt in the footprint form) *)
Section Stmts.
  Definition arm_stmtA (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

  (** r10 (U's arm_stmt0): a header arm (HEAD .. HCRC) with no gz_header, ca_hd v = 0; with one, InflHdSA's
      harm_stmtA *)
  Definition arm_stmtA0 (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ca_hd v = 0 ->
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

  Lemma arm_stmtA0_of : forall m, arm_stmtA m -> arm_stmtA0 m.
  Proof. intros m H. unfold arm_stmtA0. intros v RNG w R M _. exact (H v RNG w R M). Qed.

  Definition loop_stmtA : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ca_hd v = 0 ->   (* r10 (U's loop_stmt): no gz_header *)
      ictxA v -> IAFP v RNG ->
      ENTRYA v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      let '(stop, w') := inf_loop ivar_16 (ca_flush v) w in
      exists R' M',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm (is_mode (w_s w)))) M s6a_rom) (mkst R' (zw (stop_pcA stop)) M' s6a_rom)
        /\ loop_postA v w stop w' R' M'
        /\ MFRAMEA v (ir_put (w_r w)) (ir_put (w_r w')) M M'.
End Stmts.
End FXG.
