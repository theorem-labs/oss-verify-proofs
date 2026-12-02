(*                    (ASan deflate side, footprint form;           item 1):        's D6A/DeflCallFw6a.call_fw6a in
   the footprint form, call_fw6aF: the fill_window call at any lz strategy frame, over the kit's footprint
   DeflKitF6a.DKF and the image's shadow (read_buf's crc32 reads the crc tables' shadow; DKF does not hold it), through
   FillWinF6aG.fill_window_correctA. fill_window's footprint FWF at SP = sp - FR comes from DKF: the stack window
   [SP - 4416, SP) lies in [sp - K, sp) since FR + 4416 <= K. The rest of this text is        's.
          's header: the fill_window call at ANY lz strategy frame on the dsl ASan image, the
   twin of                         a DKHA frame (K, FR) with FR + 4416 <= K (fill_window's 320-byte frame and the
   4 KiB runtime window its __asan_memcpy / __asan_memset calls use below it). Beside U's DI, the walk keeps AF6a:
   fill_window changes only its LF (DeflKitA6a.AF_agree_gen). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufK6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6aW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkBridgeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aProofF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* DeflCall6u's lia helper *)
Local Ltac lia_min :=
  first [ solve [ repeat match goal with H : _ \/ _ |- _ => clear H end; lia ]
        | match goal with D : _ \/ _ |- _ =>
            solve [ repeat match goal with H : _ \/ _ |- _ => tryif constr_eq H D then fail else clear H end; lia ] end
        | lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the state's arrays across a change that misses [S + 212, S + 5881) (DeflSlow6u_8.arrays_agree_out6u's) *)
Lemma arrays_agree_out6aF : forall F m m' S s,
  dsl_arrays s6a_segs m S s -> agree_out F m m' ->
  (forall x, in_franges F x -> ~ (S + 212 <= x < S + 5881)) ->
  0 <= S -> S + 5968 <= 2 ^ 64 ->
  dsl_arrays s6a_segs m' S s.
Proof using.   (* pin (           ): the port's closed arity, no Section variable (About, c24) *)
  intros F m m' S s H Hag HF HS0 HS1.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). unfold dsl_arrays.
  repeat split;
    first [ eapply cells_agree_out; [exact Hag | intros x Hx Hin; apply (HF x Hin); lia | cbn; lia | lia | lia | eassumption]
          | intros j Hj; eapply cell_agree_out; [exact Hag | intros x Hx Hin; apply (HF x Hin); cbn in Hx; lia | lia | cbn; lia | apply A6; exact Hj] ].
Qed.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z)
          (RNG : footprint).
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
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
(* the frame: own frame FR, callee area K - FR, deep enough for fill_window and its runtime window *)
(*       , the both image, FORM (b) (          's        of            a stack budget is written from the laid
   names): the callee's own constant, = 4464 by its lemma FW_STK_val: fill_window's frame 288 + read_buf's
   frame 80 + the 4 KiB runtime window; the ASan text has the literal 4416 = 320 + 4096.  A taker proves it
   by `rewrite ?FillWin6aA.FW_STK_val; unfold ..; lia` *)
Hypothesis HKF : FR + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK <= K.
Hypothesis HFR0 : 0 < FR.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
(* the footprint: the kit's, which holds the image's shadow since DeflKitF6a r2 (                ,               ) *)
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HIS : rng RNG IMGSH6A_RLO IMGSH6A_RLEN := dkf_imgsh _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Local Abbreviation GD := (DeflKit6a.GD S p zp ds sp K FR).
Local Abbreviation GDo := (DeflKit6a.GDo S p zp ds sp K FR).

Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6a ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

Let GDI : forall x, in_franges GD x -> IMG6A_LO <= x < IMG6A_HI -> False := GD_img _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac mappedF i H :=
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H;
  unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Abbreviation in_GDo := (DeflKit6a.in_GDo S p zp ds sp K FR).
Local Abbreviation in_Fd := (DeflKit6a.in_Fd S p zp ds sp K).
Local Abbreviation in_GD := (DeflKit6a.in_GD S p zp ds sp K FR).

(** fill_window's ub_pre (DeflCall6u.UBP_ds's) *)
Lemma UBP_dsAF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Proof using ROM mem S p zp ds flush ra sp K FR HA.   (* pin (           ): the port's closed arity (About, c24) *)
  constructor; [exact (zrh_S8 _ _ _ _ _ _ _ HL) | exact (zrh_S1 _ _ _ _ _ _ _ HL) | exact (zrh_strm1 _ _ _ _ _ _ _ HL)
              | exact (zrh_strm8 _ _ _ _ _ _ _ HL) | exact (zrh_HD2 _ _ _ _ _ _ _ HL) | exact (zrh_PV2 _ _ _ _ _ _ _ HL)
              | exact (zrh_I0 _ _ _ _ _ _ _ HL)].
Qed.

Local Abbreviation LFW X := (FillWin6aA.LF S SP p X).

Lemma call_fw6aF : forall regs m1 m X (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI X ->
  fw_wf ws hs X -> ds_lookahead X < MIN_LOOKAHEAD -> rb_wrap (ds_wrap X) ->
  getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw S ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f_fill_window) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (fill_window X) /\ AF m'
    /\ fw_wf ws hs (fill_window X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI (fill_window X)
    /\ getr R 2 = zw SP
    /\ (forall a w v, cell s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m' a w v)
    /\ (forall r : reg, reg_in r FillWinF6aG.fw_clobA = false -> getr R r = getr regs r).
(*         the arity rule: the closed type takes every Section Hypothesis, in declaration order (the takers
   pass them by position) *)
Proof using HA HKF HFR0 AMEMCPY AMEMSET HF.
  intros regs m1 m X ra' HDI HAF Hret HBS HWFX Hlook Hwrap P1 P2 P10.
  (*         HKF in form (b): the proof reads its number through the callee's lemma *)
  pose proof HKF as HKFn. rewrite FillWin6aA.FW_STK_val in HKFn.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold dsl_pendA in Hpend. rewrite Epbl in Hpend.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  mappedF 2%nat M2. mappedF 3%nat M3. mappedF 4%nat M4. mappedF 6%nat M6.
  assert (HFW : fw_pre s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc FillWin6aA.FW_STK
                  m S SP p zp X).
  { unfold FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK. constructor.
    - unfold zst. split; [exact Hsc|]. split; [exact Cw|]. split; [exact Cp|]. split; [exact Ch|].
      split; [exact Zs | exact Zi].
    - rewrite Ews, Ehs. exact HWFX.
    - exact Hlook.
    - intros x Hx. apply MF. lia_min.
    - intros x Hx. apply MS. unfold ds6_SIZE, dsl_SIZE in *. lia_min.
    - rewrite Ews. intros x Hx. apply HGR. apply M2. lia_min.
    - rewrite Ews. intros x Hx. apply HGR. apply M3. lia_min.
    - rewrite Ehs. intros x Hx. apply HGR. apply M4. lia_min.
    - intros x Hx. apply HGR. apply M6. unfold zsl_SIZE in Hx. lia_min.
    - lia_min.
    - unfold dsl_SIZE. lia_min.
    - rewrite Ews. lia_min.
    - rewrite Ews. lia_min.
    - rewrite Ehs. lia_min.
    - unfold zsl_SIZE. lia_min.
    - rewrite Ein. lia_min.
    - unfold fw_regions. rewrite Ews, Ehs, Ein. unfold dsl_SIZE, zsl_SIZE. cbn [apart_all apart_from].
      repeat split; unfold apart; cbn [fst snd];
      [ apartF 0%nat 1%nat A; lia_min | apartF 0%nat 2%nat A; lia_min | apartF 0%nat 3%nat A; lia_min | apartF 0%nat 4%nat A; lia_min
      | apartF 0%nat 6%nat A; lia_min | apartF 0%nat 8%nat A; lia_min
      | apartF 1%nat 2%nat A; lia_min | apartF 1%nat 3%nat A; lia_min | apartF 1%nat 4%nat A; lia_min | apartF 1%nat 6%nat A; lia_min | apartF 1%nat 8%nat A; lia_min
      | apartF 2%nat 3%nat A; lia_min | apartF 2%nat 4%nat A; lia_min | apartF 2%nat 6%nat A; lia_min | apartF 2%nat 8%nat A; lia_min
      | apartF 3%nat 4%nat A; lia_min | apartF 3%nat 6%nat A; lia_min | apartF 3%nat 8%nat A; lia_min
      | apartF 4%nat 6%nat A; lia_min | apartF 4%nat 8%nat A; lia_min
      | apartF 6%nat 8%nat A; lia_min ]. }
  assert (HLFI : forall x, in_franges (LFW X) x -> IMG6A_LO <= x < IMG6A_HI -> False).
  { intros x Hx. apply GDI. apply in_GD. unfold FillWin6aA.LF, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK in Hx. rewrite Ews, Ehs in Hx.
    cbn in Hx. lia_min. }
  (* the ASan facts fill_window takes: the shadow (SHW) and the band (FWAM) at the call's frame *)
  unfold HIGHMEM_LO in HHI.
  assert (HSHW : FillWin6aA.SHW S p zp X SP m).
  { unfold FillWin6aA.SHW. rewrite Ews, Ehs, Ein.
    split; [exact RTC|]. split; [exact TB|].
    split; [eapply shz0_sub; [exact H1 | unfold ds6_SIZE, dsl_SIZE; lia..]|].
    split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H6|]. split; [exact HI|].
    split; [unfold stk_shz0 in *; eapply shz0_sub; [exact H8 | unfold FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK; lia..]|].
    split; [exact WW | exact WIN]. }
  assert (HAM : FillWin6aA.FWAM S p zp X SP).
  { pose proof (regions_amem_in _ _ _ _ _ _ _ _ _ _ _ HA) as AIN. unfold amem_rng, SHB, HIGHMEM_LO in AIN, A0, A1, A2, A3, A4, A5, A6, A7.
    unfold FillWin6aA.FWAM, amem_rng, SHB, HIGHMEM_LO, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK. rewrite Ews, Ehs, Ein.
    unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in *. repeat split; first [assumption | lia_min]. }
  (* fill_window's footprint at SP, from the kit's *)
  assert (HFWF : FWF RNG S SP p zp X).
  { pose proof (dkf_open _ _ _ _ _ _ _ HF)
      as (FI & FK & FS & FW & FP & FH & _ & FZ & _ & FSw & FWw & FPw & FHw & _ & FZw & _ & FN & FNw).
    unfold FWF, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK, IMG6A_RLO, IMG6A_RLEN. rewrite Ews, Ehs, Ein.
    unfold ds6_SIZE in FS, FSw. unfold dsl_SIZE.
    split; [exact FI|]. split; [exact HIS|]. split; [eapply rng_sub; [exact FK | lia_min | lia_min]|].
    repeat (split; [assumption|]). exact FNw. }
  (*       , the both image: the both contract's Section premises in ITS declaration order (.. AMEMSET HUBT HINP RBUF
     HLFimg): UBSan's UBT from the kit, read_buf's contract from its walk; no Hwrap *)
  destruct (FillWinF6aG.fill_window_correctA m S SP p zp X ra' regs ROM RNG Hret HFW HFWF
              (zrh_HD _ _ _ _ _ _ _ HL) (zrh_PV _ _ _ _ _ _ _ HL) HRD HRL UBP_dsAF HSHW HAM AMEMCPY AMEMSET
              (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)
              ltac:(rewrite Ein; exact (zrh_I _ _ _ _ _ _ _ HL))
              (ReadBufB6aW.read_buf_run6aF_ok AMEMCPY CkBridgeA.adler32_run6aF_okD CkBridgeA.crc32_run6aF_okD)
              HLFI P1 P2 P10 HBS)
    as (R & m' & Hms & R2 & Hfr & Hzst & HWF' & HK & HBS' & Hag & HGR' & HROM').
  exists R, m'. split; [exact Hms|].
  set (X' := fill_window X) in *.
  pose proof (fw_rest_fill_window X) as EK. fold X' in EK. unfold fw_rest in EK.
  injection EK as Kstatus Kpending_buf Kpending_buf_size Kpending_out Kpending Kwrap Kgzhead Kgzindex Kmethod Klast_flush Kw_size Kw_bits Kw_mask Kwindow_size Khash_size Khash_bits Khash_mask Khash_shift Kmatch_length Kprev_match Kmatch_available Kprev_length Kmax_chain_length Kmax_lazy_match Klevel Kstrategy Kgood_match Knice_match Kdyn_ltree_fc Kdyn_ltree_dl Kdyn_dtree_fc Kdyn_dtree_dl Kbl_tree_fc Kbl_tree_dl Kl_max_code Kd_max_code Kbl_max_code Kbl_count Kheap Kheap_len Kheap_max Kdepth Klit_bufsize Ksym_next Ksym_end Kopt_len Kstatic_len Kmatches Kbi_buf Kbi_valid Kinput Kout_rev Kavail_out Ktotal_out Kmsg Kdata_type.
  destruct HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  destruct Hzst as (Hsc' & Cw' & Cp' & Ch' & Zs' & Zi').
  assert (HFG : forall x, in_franges (LFW X) x -> in_franges (GDo (ds_strm X)) x).
  { intros x Hx. apply in_GDo. unfold FillWin6aA.LF, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]].
    first [ (left; lia_min) | lia_min ].
    lia_min. lia_min. lia_min. lia_min. lia_min. lia_min. lia_min. lia_min. lia_min. lia_min. }
  assert (HFM : forall x : word, in_franges (LFW X) (bv_unsigned x) -> m x <> None).
  { intros x Hx. unfold FillWin6aA.LF, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]];
      first [ apply MF; lia_min | apply MS; unfold ds6_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ]. }
  split.
  { split.
    { unfold BR. split; [exact Hsc'|].
      split.
      { unfold ds6a_arrays, dsl_arrays in *. rewrite Kdyn_ltree_fc, Kdyn_ltree_dl, Kdyn_dtree_fc, Kdyn_dtree_dl, Kbl_tree_fc, Kbl_tree_dl, Kbl_count, Kheap, Kdepth.
        eapply (arrays_agree_out6aF (LFW X) m m'); [exact Har | exact Hag | | lia_min | lia_min].
        intros x Hx. unfold FillWin6aA.LF, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
        apartF 1%nat 2%nat A12. apartF 1%nat 3%nat A13. apartF 1%nat 4%nat A14. apartF 1%nat 6%nat A16. apartF 0%nat 1%nat A01.
        destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]]; lia_min. }
      split; [unfold tree_lens in *; rewrite Kdyn_ltree_fc, Kdyn_ltree_dl, Kdyn_dtree_fc, Kdyn_dtree_dl, Kbl_tree_fc, Kbl_tree_dl, Kbl_count, Kheap, Kdepth; exact Hlens|].
      split.
      { rewrite Kpending_buf. eapply cells_agree_out; [exact Hag | | cbn; lia_min | lia_min | lia_min | exact Hpend].
        intros x Hx Hin. unfold FillWin6aA.LF, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK in Hin. rewrite Ews, Ehs in Hin. cbn in Hin.
        apartF 1%nat 5%nat A15. apartF 2%nat 5%nat A25. apartF 3%nat 5%nat A35. apartF 4%nat 5%nat A45. apartF 5%nat 6%nat A56. apartF 0%nat 5%nat A05.
        destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]]]]]]; lia_min. }
      split; [rewrite Kpending_buf; exact Epbl|].
      split.
      { eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag |]].
        intros x Hx. apply in_Fd. unfold FillWin6aA.LF, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
        destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]].
        first [ (left; lia_min) | lia_min ].
        lia_min. lia_min. lia_min. lia_min. lia_min. lia_min. lia_min. lia_min. lia_min. lia_min. }
      split; [intros x Hx; apply HGR'; apply MS; exact Hx|]. split; [intros x Hx; apply HGR'; apply MP; exact Hx|].
      intros x Hx. apply HGR'. apply HGR0. exact Hx. }
    split; [| rewrite Kw_size, Khash_size, Klit_bufsize; exact (conj Ews (conj Ehs Elbs))].
    unfold DeflKit6a.RZ.
    split; [exact Cw'|]. split; [exact Cp'|]. split; [exact Ch'|]. split; [exact Zs'|]. split; [exact Zi'|].
    split.
    { unfold zsl_outA6a, cs_output in *. rewrite Kout_rev. eapply cells_agree_out; [exact Hag | | cbn; lia_min | lia_min | lia_min | exact Zo].
      intros x Hx Hin. unfold FillWin6aA.LF, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK in Hin. rewrite Ews, Ehs in Hin. cbn in Hin.
      apartF 1%nat 7%nat A17. apartF 2%nat 7%nat A27. apartF 3%nat 7%nat A37. apartF 4%nat 7%nat A47. apartF 6%nat 7%nat A67. apartF 0%nat 7%nat A07.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]]]]]]; lia_min. }
    split.
    { unfold DeflKit6a.RZmisc. split; [exact (trees_rod_clear_agree R6a _ m m' HRC Hag HFM)|].
      split; [exact HROM'|].
      split; [unfold DeflKit6a.GDo; rewrite Kout_rev; eapply agree_out_trans; [exact HAG | eapply agree_out_weaken; [exact Hag | exact HFG]]|].
      split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
      intros x Hx. apply HGR'. apply HGR. exact Hx. }
    unfold DeflKit6a.CST. rewrite Kwl, Kpl, Khl, Kin, Kout_rev, Kavail_out, Ews, Ehs. repeat split; first [reflexivity | assumption | lia_min]. }
  split.
  { (* AF: fill_window changed only its LF, which lies in LowMem / HighMem and outside the image *)
    apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA (LFW X) m m' HAF Hag).
    - intros x Hx. unfold FillWin6aA.LF, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
      unfold amem_rng, SHB, HIGHMEM_LO in A0, A1, A2, A3, A4, A5, A6, A7. unfold SHB, HIGHMEM_LO.
      unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in *.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]]; lia_min.
    - intros x Hx Hi. exact (HLFI x Hx Hi). }
  split; [rewrite <- Ews, <- Ehs; exact HWF'|]. split; [exact HBS'|]. split; [exact R2|]. split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out s6a_segs (LFW X) m m' a w v Hag); [| lia_min | lia_min | exact Hc].
  intros x Hx Hin. unfold FillWin6aA.LF, FillWin6aA.FW_STK, FillWin6aA.FW_FRAME, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, Callee6a.AM_STK in Hin. rewrite Ews, Ehs in Hin. cbn in Hin.
  apartF 0%nat 1%nat A01. apartF 0%nat 2%nat A02. apartF 0%nat 3%nat A03. apartF 0%nat 4%nat A04. apartF 0%nat 6%nat A06.
  destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]]]]]]; lia_min.
Qed.

End Walk.
End FXG.
