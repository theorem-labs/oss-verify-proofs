(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Definition pcb_ib : Z := AddrAS.f_inflateBack.
Definition pcb_disp : Z := (addr! (AddrAS.f_inflateBack + 0x378)).
Definition pcb_setbad : Z := (addr! (AddrAS.f_inflateBack + 0x364)).
Definition pcb_leave : Z := (addr! (AddrAS.f_inflateBack + 0x2764)).
Definition pcb_epi : Z := (addr! (AddrAS.f_inflateBack + 0x27e8)).
Definition pcb_ret : Z := (addr! (AddrAS.f_inflateBack + 0x2850)).
Definition pcb_arm (m : Z) : Z :=
  if m =? TYPE then (addr! (AddrAS.f_inflateBack + 0x3c0))
  else if m =? STORED then (addr! (AddrAS.f_inflateBack + 0x490))
  else if m =? TABLE then (addr! (AddrAS.f_inflateBack + 0x410))
  else if m =? LEN then (addr! (AddrAS.f_inflateBack + 0x14d4))
  else if m =? DONE then (addr! (AddrAS.f_inflateBack + 0x28a8))
  else if m =? BAD then (addr! (AddrAS.f_inflateBack + 0x289c))
  else pcb_leave.
Definition IB_SAVE : Z := 576.
Definition ib_saved : list (Z * Z) :=
  [(1, 568); (8, 560); (9, 552); (18, 544); (19, 536); (20, 528); (21, 520); (22, 512); (23, 504);
   (24, 496); (25, 488); (26, 480); (27, 472)].
Definition fa_of (sp : Z) : Z := Z.land (sp - IB_SAVE) (-32).
Definition IB_NFR : Z := 64.
Definition IB_CSTK : Z := 16384.
Definition RODA_LO : Z := AddrAS.seg0_lo.
Definition RODA_HI : Z := AddrAS.seg1_hi.
Definition roda_clear (mem : word -> option byte) : Prop :=
  forall x : word, RODA_LO <= bv_unsigned x < RODA_HI -> mem x = None.
Definition IB_LENFIX : Z := AddrAS.d_infback__fixedtables__lenfix.
Definition IB_DISTFIX : Z := AddrAS.d_infback__fixedtables__distfix.
Definition IB_ORDER : Z := AddrAS.d_inflateBack__order.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Record ibcv : Type := IBCV {
  bc_sp : Z;
  bc_R0 : bvmap 5 word;
  bc_ZP : Z;
  bc_S : Z;
  bc_CP : Z;
  bc_W : Z;
  bc_WN : Z;
  bc_NIN : Z;
  bc_INP : Z;
  bc_INN : Z;
  bc_NN : Z;
  bc_NF : Z;
  bc_CSP : Z               }.
Section Ctx.
  Variable v : ibcv.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation R0 := (bc_R0 v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation NIN := (bc_NIN v). Local Abbreviation INP := (bc_INP v).
  Local Abbreviation INN := (bc_INN v). Local Abbreviation NN := (bc_NN v). Local Abbreviation NF := (bc_NF v).
  Local Abbreviation CSP := (bc_CSP v).
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation CS := (bc_CSP v - IB_CSTK).
  Record ibctx : Prop := IBCTX {
    bx_ret : bv_unsigned (getr R0 1) mod 2 = 0;
    bx_sp : AddrAS.img_hi + IB_SAVE + 32 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0 /\ sp <= 2 ^ 47;
    bx_NF : AddrAS.img_hi <= NF /\ NF + IB_NFR <= 2 ^ 47 /\ NF mod 32 = 0;
    bx_CSP : AddrAS.img_hi + IB_CSTK <= CSP /\ CSP <= 2 ^ 47 /\ CSP mod 16 = 0;
    bx_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63 /\ ZP mod 8 = 0;
    bx_S : 0 < S /\ S + 7176 < 2 ^ 63 /\ S mod 16 = 0;
    bx_CP : 0 < CP /\ CP + 48 < 2 ^ 63 /\ CP mod 8 = 0;
    bx_W : 0 < W /\ W + WN < 2 ^ 63 /\ 0 < WN < 2 ^ 31;
    bx_d_fN : NF + IB_NFR <= FA \/ sp <= NF;
    bx_d_fC : CSP <= FA \/ sp <= CS;
    bx_d_NC : NF + IB_NFR <= CS \/ CSP <= NF;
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
    bx_o_Z : AddrAS.img_hi <= ZP;
    bx_o_C : AddrAS.img_hi <= CP;
    bx_o_S : AddrAS.img_hi <= S;
    bx_o_W : AddrAS.img_hi <= W;
    bx_am : amem_rng CS IB_CSTK /\ amem_rng FA (sp - FA) /\ amem_rng NF IB_NFR /\ amem_rng ZP 112 /\ amem_rng S 7176
            /\ amem_rng CP 48 /\ amem_rng W WN /\ amem_rng INP INN /\ amem_rng NIN NN /\ amem_rng IB_LENFIX 2048
            /\ amem_rng IB_DISTFIX 128 /\ amem_rng IB_ORDER 38 /\ amem_rng A_SHGOT 8 /\ amem_rng A_SHVAR 8;
    bx_sh_CN : shadow_of CS + Z.of_nat (nshz CS IB_CSTK) <= shadow_of NF \/ shadow_of NF + 8 <= shadow_of CS;
    bx_sh_Cx : forall P len, (P, len) = (ZP, 112) \/ (P, len) = (S, 7176) \/ (P, len) = (CP, 48) \/ (P, len) = (W, WN)
                             \/ (P, len) = (INP, INN) \/ (P, len) = (NIN, NN) \/ (P, len) = (IB_LENFIX, 2048)
                             \/ (P, len) = (IB_DISTFIX, 128) \/ (P, len) = (IB_ORDER, 38) ->
               shadow_of CS + Z.of_nat (nshz CS IB_CSTK) <= shadow_of P \/ shadow_of P + Z.of_nat (nshz P len) <= shadow_of CS;
    bx_CShi : HIGHMEM_LO <= CS;
    bx_W8 : (W + WN) mod 8 = 0 }.
  Definition ib_fslots : list (Z * Z) :=
    [(8, S + 680); (24, STORED); (40, S + 116); (48, S + 112); (56, S + 808); (64, TYPE); (72, ZP + 32);
     (96, NF); (104, shadow_of NF); (120, S + 140); (128, S + 160); (136, 65535); (144, S + 96);
     (152, ZP + 24); (160, S + 104); (176, CP); (168, S + 128); (192, shadow_of (ZP + 48)); (200, ZP + 48);
     (208, shadow_of (S + 12)); (216, S + 12); (224, S + 152); (384, S + 156); (232, S + 148);
     (248, shadow_of ZP); (256, ZP + 8); (272, BAD); (304, shadow_of (S + 88)); (312, S + 88); (288, S + 76);
     (184, AddrAS.f_ib_out); (280, shadow_of (S + 76)); (264, ZP); (320, shadow_of (S + 72)); (328, S + 72);
     (352, - TYPE); (376, S + 144); (360, shadow_of (S + 8)); (368, S + 8); (80, S + 1384); (432, CP);
     (408, S + 136); (416, S + 108); (424, S + 120); (400, AddrAS.f_ib_in); (440, S + 168); (464, NF); (112, NF);
     (16, S)].
  Definition ibframe (M : word -> option byte) : Prop :=
    (forall r o, In (r, o) ib_saved -> cell s6a_segs M (sp - IB_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
    /\ (forall o c, In (o, c) ib_fslots -> cell s6a_segs M (FA + o) 8 c).
  Definition IBFIX (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 23 = zw (NF + 32) /\ getr R 25 = zw SHB
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 22 = zw ZP.
  Definition IBFIXL (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 23 = zw (NF + 32) /\ getr R 25 = zw SHB
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.
  Lemma IBFIX_L : forall R, IBFIX R -> IBFIXL R.
  Proof. intros R (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _). repeat split; assumption. Qed.
  Definition IBHEAD (w : iw) (R : bvmap 5 word) : Prop :=
    IBFIX R /\ getr R 26 = zw AddrAS.f_ib_in /\ getr R 19 = zw (ir_left (w_r w)).
  Definition IBARM (R : bvmap 5 word) : Prop :=
    IBFIX R /\ getr R 20 = zw (Z.shiftr (S + 108) 3) /\ getr R 26 = zw AddrAS.f_ib_in /\ getr R 19 = zw (-2)
    /\ getr R 24 = zw (-2).
  Definition IBVARS (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 27 = zw (ir_hold r) /\ getr R 18 = zw (ir_bits r) /\ getr R 21 = zw (ir_have r)
    /\ getr R 12 = zw (W + ir_put r).
  #[using="v"]
  Definition IBVARSL (w : iw) (R : bvmap 5 word) : Prop :=
    getr R 21 = zw (ir_have (w_r w)).
  Definition ibst : Type := @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst.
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
    bm_put : exists p0 : Z, cell s6a_segs M (FA + 296) 8 p0;
    bm_inrng : 0 <= ir_have (w_r (b_w b))
               /\ (ir_have (w_r (b_w b)) = 0
                   \/ (NIN <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= NIN + NN)
                   \/ (INP <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= INP + INN));
    bm_ctx : cell s6a_segs M CP 8 INP /\ cell s6a_segs M (CP + 8) 4 (zlength (snd (b_i b)))
             /\ cell s6a_segs M (CP + 12) 4 (if fst (b_i b) then 1 else 0)
             /\ cell s6a_segs M (CP + 16) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b)) /\ cell s6a_segs M (CP + 24) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls (b_o b))
             /\ cell s6a_segs M (CP + 32) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_stopped (b_o b)) /\ cell s6a_segs M (CP + 40) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h (b_o b));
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
    bm_rt : RtCellsA.rt_cellsA M;
    bm_inv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs M;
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
  Definition ib_mframe (M M' : word -> option byte) : Prop :=
    (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 40)
          -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IB_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 56)
          -> ~ ((CP + 12 <= bv_unsigned x < CP + 36) \/ (CP + 40 <= bv_unsigned x < CP + 48))
          -> ~ (W <= bv_unsigned x < W + WN)
          -> M' x = M x).
  Definition setput (w : iw) (p : Z) : iw := wset_r w (irset_put (w_r w) p).
  Definition bput (b : ibst) (p : Z) : ibst := bset_w b (setput (b_w b) p).
  Lemma bput_id : forall b : ibst, bput b (ir_put (w_r (b_w b))) = b.
  Proof. intros [[s c [nx hv pt lf hd bt i o rt]] bi bo]. reflexivity. Qed.
  Definition ib_arm_post {A : Type} (res : @bres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_mframe M M' /\
    match res with
    | BOk _ _ b' => pc' = pcb_disp /\ (exists I0', IBMEM b' I0' M') /\ IBHEAD (b_w b') R' /\ IBVARS (b_w b') R'
                    /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b')))
    | BOut _ b' => pc' = pcb_leave /\ (exists I0' p', IBMEM (bput b' p') I0' M') /\ IBFIX R' /\ IBVARSL (b_w b') R'
                 /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b')))
                 /\ getr R' 19 = zw (ir_ret (w_r (b_w b')))
                 /\ getr R' 24 = zw (if ir_ret (w_r (b_w b')) =? Z_STREAM_END then Z_BUF_ERROR else ir_ret (w_r (b_w b')))
    end.
End Ctx.
End FXG.
Ltac arrs_w H :=
  lazymatch goal with
  | |- ibarrs _ _ (wbytes _ _ _) =>
      apply ibarrs_wbytes; [lia | lia | lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; lia
                           | rewrite ?length_Z_to_le_bytes; lia | arrs_w H]
  | |- _ => exact H
  end.
