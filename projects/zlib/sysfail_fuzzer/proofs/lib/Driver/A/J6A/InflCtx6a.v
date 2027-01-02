(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflCtx6a to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/InflCtx6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require MsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition pca_inflate : Z := AddrAS.f_inflate.
Definition pca_disp : Z := (addr! (AddrAS.f_inflate + 0x46c)).
Definition pca_leave : Z := (addr! (AddrAS.f_inflate + 0x4b5c)).
Definition pca_ret : Z := (addr! (AddrAS.f_inflate + 0x4e88)).
Definition pca_default : Z := (addr! (AddrAS.f_inflate + 0x4b20)).

Definition pca_arm (m : Z) : Z :=
  if m =? HEAD then (addr! (AddrAS.f_inflate + 0x4c4))
  else if m =? FLAGS then (addr! (AddrAS.f_inflate + 0x7b4))
  else if m =? TIME then (addr! (AddrAS.f_inflate + 0x820))
  else if m =? OS then (addr! (AddrAS.f_inflate + 0x66c))
  else if m =? EXLEN then (addr! (AddrAS.f_inflate + 0xa6c))
  else if m =? EXTRA then (addr! (AddrAS.f_inflate + 0x1f6c))
  else if m =? NAME then (addr! (AddrAS.f_inflate + 0x2684))
  else if m =? COMMENT then (addr! (AddrAS.f_inflate + 0x28f4))
  else if m =? HCRC then (addr! (AddrAS.f_inflate + 0x2b4c))
  else if m =? DICTID then (addr! (AddrAS.f_inflate + 0x9fc))
  else if m =? DICT then (addr! (AddrAS.f_inflate + 0xed4))
  else if m =? TYPE then (addr! (AddrAS.f_inflate + 0xf7c))
  else if m =? TYPEDO then (addr! (AddrAS.f_inflate + 0xf8c))
  else if m =? STORED then (addr! (AddrAS.f_inflate + 0xacc))
  else if m =? COPY_ then (addr! (AddrAS.f_inflate + 0x11cc))
  else if m =? COPY then (addr! (AddrAS.f_inflate + 0x11e4))
  else if m =? TABLE then (addr! (AddrAS.f_inflate + 0x554))
  else if m =? LENLENS then (addr! (AddrAS.f_inflate + 0xc9c))
  else if m =? CODELENS then (addr! (AddrAS.f_inflate + 0x165c))
  else if m =? LEN_ then (addr! (AddrAS.f_inflate + 0x2e3c))
  else if m =? LEN then (addr! (AddrAS.f_inflate + 0x2e54))
  else if m =? LENEXT then (addr! (AddrAS.f_inflate + 0x5e0))
  else if m =? DIST then (addr! (AddrAS.f_inflate + 0x33b4))
  else if m =? DISTEXT then (addr! (AddrAS.f_inflate + 0x5c0))
  else if m =? MATCH then (addr! (AddrAS.f_inflate + 0x3810))
  else if m =? LIT then (addr! (AddrAS.f_inflate + 0x9a4))
  else if m =? CHECK then (addr! (AddrAS.f_inflate + 0xb44))
  else if m =? LENGTH then (addr! (AddrAS.f_inflate + 0x23d0))
  else if m =? DONE then (addr! (AddrAS.f_inflate + 0x4a1c))
  else if m =? BAD then (addr! (AddrAS.f_inflate + 0x4b50))
  else if m =? MEM then (addr! (AddrAS.f_inflate + 0x4b18))
  else pca_default.

Definition IA_SAVE : Z := 640.
Definition ia_saved : list (Z * Z) :=
  [(1, 632); (8, 624); (9, 616); (18, 608); (19, 600); (20, 592); (21, 584); (22, 576); (23, 568);
   (24, 560); (25, 552); (26, 544); (27, 536)].
Definition fa_ofA (sp : Z) : Z := Z.land (sp - IA_SAVE) (-32).

Definition IA_NFR : Z := 64.
Definition IA_CSTK : Z := 16384.

Definition IA_LENFIX : Z := AddrAS.d_inflate__fixedtables__lenfix.
Definition IA_DISTFIX : Z := AddrAS.d_inflate__fixedtables__distfix.
Definition IA_ORDER : Z := AddrAS.d_inflate__order.

Definition ia_hbuf_sh : list byte :=
  map (Z_to_bv 8) [0xf1; 0xf1; 0xf1; 0xf1; 4; 0xf3; 0xf3; 0xf3].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Record icvA : Type := ICVA {
  ca_sp : Z;
  ca_R0 : bvmap 5 word;
  ca_ZP : Z;
  ca_S : Z;
  ca_I0 : Z;
  ca_P0 : Z;
  ca_WB : Z;
  ca_NI : Z;
  ca_NO : Z;
  ca_WN : Z;
  ca_flush : Z;
  ca_TOT0 : Z;
  ca_fa : Z; ca_ff : Z; ca_opq : Z;
  ca_NF : Z;
  ca_CSP : Z;
  ca_SCR : list (Z * Z);
  ca_FK : Z;

  ca_L : ABase.alayout;
  ca_LB : list ABase.ablock;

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

  Record ictxA : Prop := ICTXA {
    ia_ret : bv_unsigned (getr R0 1) mod 2 = 0;
    ia_sp : AddrAS.img_hi + IA_SAVE + 32 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0 /\ sp <= 2 ^ 47;
    ia_NF : AddrAS.img_hi <= NF /\ NF + IA_NFR <= 2 ^ 47 /\ NF mod 32 = 0;
    ia_CSP : AddrAS.img_hi + IA_CSTK <= CSP /\ CSP <= 2 ^ 47 /\ CSP mod 16 = 0;
    ia_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63 /\ ZP mod 8 = 0;
    ia_S : 0 < S /\ S + 7176 < 2 ^ 63 /\ S mod 16 = 0;
    ia_I0 : 0 < I0 /\ I0 + NI < 2 ^ 63 /\ 4 <= NI < 2 ^ 31;
    ia_P0 : 0 < P0 /\ P0 + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31;
    ia_WB : 0 <= WB /\ WB + WN < 2 ^ 63 /\ (WN = 0 /\ WB = 0 \/ 0 < WN <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0);
    ia_flush : 0 <= flush <= 6;
    ia_TOT0 : 0 <= TOT0 < 2 ^ 64;
    ia_hooks : 0 <= ZA < 2 ^ 64 /\ 0 <= ZF < 2 ^ 64 /\ 0 <= OPQ < 2 ^ 64;

    ia_d_fN : NF + IA_NFR <= FA \/ sp <= NF;
    ia_d_fC : CSP <= FA \/ sp <= CS;
    ia_d_NC : NF + IA_NFR <= CS \/ CSP <= NF;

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

    ia_o_Z : AddrAS.img_hi <= ZP;
    ia_o_S : AddrAS.img_hi <= S;
    ia_o_I : 0 < NI -> AddrAS.img_hi <= I0;
    ia_o_P : 0 < NO -> AddrAS.img_hi <= P0;
    ia_o_W : 0 < WN -> AddrAS.img_hi <= WB;

    ia_am : amem_rng CS IA_CSTK /\ amem_rng FA (sp - FA) /\ amem_rng NF IA_NFR /\ amem_rng ZP 112 /\ amem_rng S 7176
            /\ amem_rng I0 NI /\ (0 < NO -> amem_rng P0 NO) /\ (0 < WN -> amem_rng WB WN) /\ amem_rng IA_LENFIX 2048
            /\ amem_rng IA_DISTFIX 128 /\ amem_rng IA_ORDER 38 /\ amem_rng A_SHGOT 8 /\ amem_rng A_SHVAR 8;

    ia_sh_CN : shadow_of CS + Z.of_nat (nshz CS IA_CSTK) <= shadow_of NF \/ shadow_of NF + 8 <= shadow_of CS;
    ia_sh_Cx : forall P len, (P, len) = (ZP, 112) \/ (P, len) = (S, 7176) \/ (P, len) = (I0, NI) \/ (P, len) = (P0, NO)
                             \/ (P, len) = (WB, WN) \/ (P, len) = (IA_LENFIX, 2048) \/ (P, len) = (IA_DISTFIX, 128)
                             \/ (P, len) = (IA_ORDER, 38) ->
               shadow_of CS + Z.of_nat (nshz CS IA_CSTK) <= shadow_of P \/ shadow_of P + Z.of_nat (nshz P len) <= shadow_of CS;
    ia_CShi : HIGHMEM_LO <= CS;
    ia_W8 : (WB + WN) mod 8 = 0;

    ia_FK : 0 <= FK < 2 ^ 63 }.

  Definition ia_fslots : list (Z * Z) :=

    [(8, ZP + 32); (16, S + 32); (24, S + 68); (32, S + 680); (56, NF + 32); (64, S + 7168); (80, S + 1384);
     (88, S + 808); (96, S + 160); (104, S + 24); (128, S + 144); (136, S + 152); (144, S + 148); (40, S + 88);
     (160, S + 7160); (48, S + 80); (152, S + 76); (192, S + 128); (168, flush - 5); (176, S + 136); (120, S + 140);
     (184, S + 120); (216, S + 116); (200, S + 112); (208, S + 156); (224, ZP + 48); (232, flush); (240, S + 7164);
     (248, S + 72); (256, ZP + 40); (264, S + 96); (272, ZP + 24); (280, ZP + 8); (296, S + 48);
     (304, shadow_of (ZP + 32)); (312, shadow_of (ZP + 8)); (320, shadow_of (S + 96)); (328, shadow_of ZP);
     (352, S + 12); (336, NI - 4); (344, ZP + 96); (360, shadow_of (ZP + 24)); (368, shadow_of (S + 104)); (376, S + 104);
     (384, S + 16); (400, S + 168); (392, S + 40); (408, S + 8); (456, S + 28); (448, shadow_of (S + 8));
     (440, -16180); (464, S + 108); (480, S + 56); (472, BAD); (528, NF); (416, FK); (72, S)].

  Definition iframeA (M : word -> option byte) : Prop :=
    (forall r o, In (r, o) ia_saved -> cell s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
    /\ (forall o c, In (o, c) ia_fslots -> cell s6a_segs M (FA + o) 8 c).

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

  Definition iashA (M : word -> option byte) : Prop :=
    shz0 s6a_segs M S 7176 /\ shz0 s6a_segs M ZP 112
    /\ (0 < NI -> shz s6a_segs M I0 NI) /\ (0 < NO -> shz s6a_segs M P0 NO) /\ (0 < WN -> shz s6a_segs M WB WN)
    /\ shz0 s6a_segs M IA_LENFIX 2048 /\ shz0 s6a_segs M IA_DISTFIX 128 /\ shz s6a_segs M IA_ORDER 38
    /\ Arr.u8ro s6a_segs M (shadow_of NF) ia_hbuf_sh
    /\ StackA.stk_shz0 s6a_segs M CSP IA_CSTK.

  Record LMEMA (w : iw) (M : word -> option byte) : Prop := LMA {
    la_rod : roda_clear M;
    la_sc : isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M S (ISP ZP WB) (iset_head (w_s w) (ca_hd v));
    la_lens : cells s6a_segs M (S + 168) 2 2 320 (arr_get (is_lens (w_s w)));
    la_work : cells s6a_segs M (S + 808) 2 2 288 (arr_get (is_work (w_s w)));
    la_codes : cells s6a_segs M (S + 1384) 4 4 1444 (arr_get (is_codes (w_s w)));
    la_win : WN <> 0 -> cells s6a_segs M WB 1 1 WN (arr_get (is_window (w_s w)));
    la_in : cells s6a_segs M I0 1 1 NI (arr_get (ic_input (w_c w)));
    la_out : cells s6a_segs M P0 1 1 (ir_put (w_r w)) (arr_get (ic_outbuf (w_c w)));
    la_zs : izsA M (w_c w);
    la_fr : iframeA M;

    la_putc : cell s6a_segs M (FA + 424) 8 (P0 + ir_put (w_r w));
    la_nextc : cell s6a_segs M (FA + 496) 8 (I0 + ir_next (w_r w));
    la_outc : cell s6a_segs M (FA + 432) 8 (ir_out (w_r w));
    la_retc : cell s6a_segs M (FA + 288) 8 (ir_ret (w_r w));
    la_sh : iashA M;
    la_rt : RtCellsA.rt_cellsA M;
    la_inv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs M;
    la_awin : (0 < WN -> Callee6a.asan_win M WB WN) /\ (0 < NI -> Callee6a.asan_win M I0 NI)
              /\ (0 < NO -> Callee6a.asan_win M P0 NO);
    la_map_f : mapped M FA (sp - FA);
    la_map_N : mapped M NF IA_NFR;
    la_map_Z : mapped M ZP 112;
    la_map_S : mapped M S 7176;
    la_map_P : mapped M P0 NO;
    la_map_W : WN <> 0 -> mapped M WB WN;
    la_map_cs : mapped M CS IA_CSTK }.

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

  Definition LFIXA (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF)
    /\ getr R 1 = zw (S + 8) /\ getr R 30 = zw (shadow_of (S + 8))
    /\ getr R 31 = zw (S + 108) /\ getr R 28 = zw (S + 28) /\ getr R 7 = zw (S + 56)
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 10 = zw FK.

  #[using="v"]
  Definition LVARSA (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r).

  Definition LREGA_arm (w : iw) (R : bvmap 5 word) : Prop :=
    LFIXA R /\ LVARSA w R /\ getr R 23 = zw (-3) /\ getr R 12 = zw (Z.shiftr (S + 108) 3).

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

  Definition LREGA_leave (w : iw) (R : bvmap 5 word) : Prop :=
    LFIXLA R /\ LVARSA w R /\ getr R 23 = zw (ir_ret (w_r w)).

  Definition LREGA_ret (rc : Z) (R : bvmap 5 word) : Prop :=
    getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 24 = zw (shadow_of NF) /\ getr R 25 = zw NF
    /\ getr R 23 = zw rc /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 10 = zw FK.

  Definition same_blocksA (s s' : inflate_state) : Prop :=
    is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s /\ is_wbits s * is_wbits s' = is_wbits s * is_wbits s.

  Definition fk_metaA (a : Z) : Prop :=
    (ABase.al_fake (ca_L v) + 88 <= a < ABase.al_fake (ca_L v) + 97)
    \/ (exists c pos, 0 <= c < AFake_iface.FK_NCLS /\ 0 <= pos < AFake_iface.fk_nframes c
                      /\ a = AFake_iface.fk_flag (ca_L v) c pos).
  Definition keepA (a : Z) : Prop :=
    ABase.in_block (ca_LB v) a \/ (exists a', ABase.in_fake (ca_LB v) a' /\ a = shadow_of a') \/ fk_metaA a.
  Definition scr_keepA (a : Z) : Prop := ~ in_franges (ca_SCR v) a \/ keepA a.

  Definition MFRAMEA (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 36) -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 112)
          -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1) -> scr_keepA (bv_unsigned x)
          -> M' x = M x).

  Definition ENTRYA (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMA w M /\ LXA w /\ LREGA_arm w R /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3).

  Definition LMEMAN (w : iw) (M : word -> option byte) : Prop :=
    exists n0, LMEMA (wset_r w (irset_next (w_r w) n0)) M.
  Lemma LMEMAN_of : forall w M, LMEMA w M -> LMEMAN w M.
  Proof. intros [s c r] M H. exists (ir_next r). destruct r; exact H. Qed.

  Definition LMEMANS (w : iw) (M : word -> option byte) : Prop :=
    exists n0 rt, LMEMA (wset_r w (irset_ret (irset_next (w_r w) n0) rt)) M.
  Lemma LMEMANS_of : forall w M, LMEMAN w M -> LMEMANS w M.
  Proof. intros [s c r] M (n0 & H). exists n0, (ir_ret r). destruct r; exact H. Qed.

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
    fa_img : rng RNG (addr! AddrAS.img_lo) (addr! (AddrAS.img_hi - AddrAS.img_lo));
    fa_sh : forall P L, (In (P, L) ia_objs \/ ((P, L) = (ca_I0 v, ca_NI v) /\ 0 < ca_NI v)
                          \/ ((P, L) = (ca_P0 v, ca_NO v) /\ 0 < ca_NO v) \/ ((P, L) = (ca_WB v, ca_WN v) /\ 0 < ca_WN v)) ->
            rng RNG (shadow_of P) (Z.of_nat (nshz P L));
    fa_shimg : rng RNG (shadow_of (addr! AddrAS.img_lo)) (Z.of_nat (nshz (addr! AddrAS.img_lo) (addr! (AddrAS.img_hi - AddrAS.img_lo))));

    fa_wsh_in : forall P n, ca_I0 v <= P -> P + n <= ca_I0 v + ca_NI v -> 0 < n -> CalleeF6a.win_shad_rng RNG P n;
    fa_wsh_out : forall P n, ca_P0 v <= P -> P + n <= ca_P0 v + ca_NO v -> 0 < n -> CalleeF6a.win_shad_rng RNG P n }.
End Fp.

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
      ca_hd v = 0 ->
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
