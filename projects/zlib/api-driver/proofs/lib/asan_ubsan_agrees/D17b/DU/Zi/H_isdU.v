(*         (Part D, ZI_SD,           ): the machine pieces of inflateSetDictionary(strm, dictionary, dictLength) on the
   graded UBSan build (AddrU.f_inflateSetDictionary, 87 lines): the stream checks (inflateStateCheck inlined, the two
   alignment traps), the wrap / DICT test, the two adler32 calls and the check compare, the pointer test on
   dictionary + dictLength, the updatewindow call, mode = MEM or havedict = 1, the exit.
   Frame (48 bytes at sp - 48): +8 s3, +16 s2, +24 s1, +32 s0, +40 ra. Registers: s0 = dictionary, s1 = dictLength,
   s2 = the state, s3 = strm. The state's head at S: strm (0), mode (8), last, wrap (16), havedict (20), flags, dmax,
   check (32). Addresses only through AddrU. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import H_updwinU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac brc :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if negb (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) then _ else ?e) ?fc ?rv ?m ?ro) =>
      change (evt segs Q (MS R F e fc rv m ro))
  end.
Local Ltac brv :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if ?c then ?t else ?e) ?fc ?rv ?m ?ro) =>
      let v := eval vm_compute in c in
      lazymatch v with
      | true => change (evt segs Q (MS R F t fc rv m ro))
      | false => change (evt segs Q (MS R F e fc rv m ro))
      end
  end.
Local Ltac brf := first [brc | let B := fresh "B" in br_f B; try clear B | idtac].
Local Ltac brt := first [brc | let B := fresh "B" in br_t B; try clear B | idtac].

Definition U_ISD : Z := AddrU.f_inflateSetDictionary.
Definition U_ISD_RA_A1 : Z := (addr! (AddrU.f_inflateSetDictionary + 0xcc)).   (** ra of the first adler32 *)
Definition U_ISD_RA_A2 : Z := (addr! (AddrU.f_inflateSetDictionary + 0xd8)).   (** ra of the second adler32 *)
Definition U_ISD_UW : Z := (addr! (AddrU.f_inflateSetDictionary + 0xec)).      (** the pointer test, then updatewindow *)
Definition U_ISD_RA_UW : Z := (addr! (AddrU.f_inflateSetDictionary + 0x10c)).   (** ra of updatewindow *)
(* zlib 1.4 (                 ; read off the 1.4 UBSan image,                U inflateSetDictionary, 79 instructions):
   - the epilogue sits at + 0x54 (every exit branches or jumps there);
   - NEW: `beqz a1,+0x54` at + 0x70: dictionary = NULL returns Z_STREAM_ERROR (the entry pieces take 0 < dp);
   - the mode test is `mode - 16212 <u -32` after it;
   - the state's head: strm 0, mode 8, last 12, wrap 16, reqwrap 20, havedict 24, flags 28, dmax 32, 4 bytes of
     padding, check 40 (1.3.1: havedict 20, flags 24, dmax 28, check 32): [isd_cells] gains reqwrap and the padding. *)
Definition U_ISD_EXIT : Z := (addr! (AddrU.f_inflateSetDictionary + 0x54)).   (** the epilogue *)
Definition U_ADLER32 : Z := AddrU.f_adler32.
Definition ISD_DICT : Z := 16190.    (** InflateState.DICT *)
Definition ISD_MEM : Z := 16210.     (** InflateState.MEM *)

(** [addw a5, mode, -16180] as the stepper renders it *)
Lemma mode_off : forall x, 16180 - 2^31 <= x < 16180 + 2^31 -> bv_swrap 32 (x + 18446744073709535436) = x - 16180.
Proof.
  intros x Hx. replace (x + 18446744073709535436) with ((x - 16180) + 4294967296 * 4294967296) by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  replace (x - 16180 + 4294967296 * 4294967296 + 2147483648) with ((x - 16180 + 2147483648) + 4294967296 * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

(** [addw a5, mode, -16212] as the stepper renders it (zlib 1.4's mode test) *)
Lemma mode_off2 : forall x, 16212 - 2^31 <= x < 16212 + 2^31 -> bv_swrap 32 (x + 18446744073709535404) = x - 16212.
Proof.
  intros x Hx. replace (x + 18446744073709535404) with ((x - 16212) + 4294967296 * 4294967296) by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  replace (x - 16212 + 4294967296 * 4294967296 + 2147483648) with ((x - 16212 + 2147483648) + 4294967296 * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

(** the state's head (S .. S + 48) as inflateSetDictionary reads and writes it (zlib 1.4: reqwrap at 20, 4 bytes of
    padding before check) *)
Definition isd_cells (strm mode last wrap rqw havedict flags dmax : Z) (ipad : list byte) (check : Z) : list cell :=
  [C8 (Z_to_bv 64 strm); C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 last); C4 (Z_to_bv 64 wrap); C4 (Z_to_bv 64 rqw);
   C4 (Z_to_bv 64 havedict); C4 (Z_to_bv 64 flags); C4 (Z_to_bv 64 dmax); CB 4 ipad; C8 (Z_to_bv 64 check)].

Section IsdU.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.
  (** zlib 1.4: the head's reqwrap word and its 4 padding bytes, the same before and after every piece *)
  Variables (rqw : Z) (ipad : list byte).

  Definition isd_frame (m : word -> option byte) (junk : list byte) (x1 x8 x9 x18 x19 : word) : Prop :=
    rw_cells psegs m (sp + -48) [CB 8 junk; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

  (** the facts every entry lemma needs: the frame carved, the z_stream's three cells, the state's head *)
  Definition isd_pre (m : word -> option byte) (za zf mode last wrap havedict flags dmax check : Z) : Prop :=
    stk psegs m lo sp /\ mem_inv psegs m
    /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegs m S (isd_cells pv mode last wrap rqw havedict flags dmax ipad check)
    /\ 0 < za < 2^64 /\ 0 < zf < 2^64 /\ 16180 <= mode <= 16211 /\ -2^31 <= wrap < 2^31
    /\ 0 <= last < 2^32 /\ 0 <= havedict < 2^32 /\ 0 <= flags < 2^32 /\ 0 <= dmax < 2^32 /\ 0 <= check < 2^64.

  (** what every entry lemma's continuation gets *)
  Definition isd_post (m m' : word -> option byte) (junk : list byte) (x1 x8 x9 x18 x19 : word)
      (za zf mode last wrap havedict flags dmax check : Z) : Prop :=
    munch [(sp - 48, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (sp + -48)
    /\ isd_frame m' junk x1 x8 x9 x18 x19
    /\ rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegs m' (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegs m' (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegs m' S (isd_cells pv mode last wrap rqw havedict flags dmax ipad check).

  Ltac isd_prologue m ST :=
    unfold U_ISD, isd_frame, isd_cells in *;
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH); pose proof PVA as PVA'; pose proof SA as SA';
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
    let MU := fresh "MU" in let WM := fresh "WM" in
    pose proof (munch_refl [(sp - 48, sp)] m) as MU; pose proof (wmono_refl psegs m) as WM;
    zstep; carve_frame 48%nat ST; do 5 zstep;
    zstep; zstep; zstep; brf;
    zstep; rewrite (land7_mod8 pv) by lia; zstep; brf;
    zstep; zstep; brf;
    zstep; zstep; brf;
    zstep; zstep; brf;
    zstep; rewrite (land7_mod8 S) by lia; zstep; brf;
    (* zlib 1.4: `beq a4,a3,+0x70` is TAKEN on a linked state; then `beqz a1` (dictionary = NULL) is not *)
    zstep; zstep; brt;
    zstep; brf.

  Ltac isd_fin K :=
    lazymatch goal with H : rw_cells psegs _ (sp + -48) _ |- _ =>
      eapply K; unfold isd_post, isd_frame;
      repeat match goal with |- _ /\ _ => split end;
      first [exact H| assumption | match goal with |- ?G => idtac "LEFT" G end]
    end.

  Lemma isd_enter_se :forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len : Z) (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_pre m za zf mode last wrap havedict flags dmax check -> 0 < dp < 2^64 -> 0 <= len < 2^64 ->
    wrap <> 0 -> mode <> ISD_DICT ->
    (forall (m' : word -> option byte) (junk : list byte) (z14 z15 z16 : word),
       isd_post m m' junk x1 x8 x9 x18 x19 za zf mode last wrap havedict flags dmax check ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 dp) (Z_to_bv 64 len) (Z_to_bv 64 pv)
                  z14 z15 z16 x17 (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_ISD_EXIT) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_ISD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR & WR & LR & HR & FLR & DMR & CKR) DPR LNR WNZ MND K.
    unfold U_ISD_EXIT, ISD_DICT in *.
    isd_prologue m ST.
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (mode_off2 mode) by lia. brf.
    zstep. rewrite (sx32_small wrap) by lia. zstep. brf.
    (* lui a5 ; addw a5 (DICT) ; bne a4,a5 -> the epilogue (a0 = -2) *)
    zstep. zstep. zstep. brt.
    isd_fin K.
  Qed.

  (** [isd_enter_dict]: mode = DICT (whatever wrap is): adler32(0, NULL, 0) *)
  Lemma isd_enter_dict : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len : Z) (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_pre m za zf mode last wrap havedict flags dmax check -> 0 < dp < 2^64 -> 0 <= len < 2^64 ->
    mode = ISD_DICT ->
    (forall (m' : word -> option byte) (junk : list byte) (z13 z14 z15 z16 : word),
       isd_post m m' junk x1 x8 x9 x18 x19 za zf mode last wrap havedict flags dmax check ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_ISD_RA_A1) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 dp) (Z_to_bv 64 len)
                  (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) z13 z14 z15 z16 x17 (Z_to_bv 64 S) (Z_to_bv 64 pv)
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_ADLER32) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_ISD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR & WR & LR & HR & FLR & DMR & CKR) DPR LNR MD K.
    unfold U_ISD_RA_A1, U_ADLER32, ISD_DICT in *. subst mode.
    isd_prologue m ST.
    zstep. try rewrite (sx32_small 16190) by lia. zstep. zstep. zstep. zstep. zstep. first [brv | brf].
    zstep. rewrite (sx32_small wrap) by lia. zstep.
    destruct (Z.eq_dec wrap 0) as [W0|WNZ].
    - (* wrap = 0: +0xa4: lui a0 ; addw a0 (DICT) ; bne a4,a0 not taken ; +0xb0 *)
      subst wrap. first [brv | brt]. zstep. zstep. zstep. first [brv | brf].
      do 7 zstep. isd_fin K.
    - (* wrap <> 0: lui a5 ; addw a5 (DICT) ; bne a4,a5 not taken ; j +0xb0 *)
      brf. zstep. zstep. zstep. first [brv | brf]. zstep.
      do 7 zstep. isd_fin K.
  Qed.

  (** [isd_enter_raw]: wrap = 0 and mode <> DICT: no dictionary id; to the pointer test *)
  Lemma isd_enter_raw : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len : Z) (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_pre m za zf mode last wrap havedict flags dmax check -> 0 < dp < 2^64 -> 0 <= len < 2^64 ->
    wrap = 0 -> mode <> ISD_DICT ->
    (forall (m' : word -> option byte) (junk : list byte) (z10 z14 z15 z16 : word),
       isd_post m m' junk x1 x8 x9 x18 x19 za zf mode last wrap havedict flags dmax check ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 x8 x9 z10 (Z_to_bv 64 dp) (Z_to_bv 64 len) (Z_to_bv 64 pv)
                  z14 z15 z16 x17 (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_ISD_UW) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_ISD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR & WR & LR & HR & FLR & DMR & CKR) DPR LNR W0 MND K.
    unfold U_ISD_UW, ISD_DICT in *. subst wrap.
    isd_prologue m ST.
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (mode_off2 mode) by lia. brf.
    zstep. zstep. brv. zstep. zstep. zstep. brt.
    isd_fin K.
  Qed.

  (** [isd_ad1]: back from adler32(0, NULL, 0) = 1: adler32(1, dictionary, dictLength) *)
  Lemma isd_ad1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len : Z)
      (y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 dp) (Z_to_bv 64 len)
               (Z_to_bv 64 1) (Z_to_bv 64 dp) (Z_to_bv 64 len) y13 y14 y15 y16 y17 (Z_to_bv 64 S) (Z_to_bv 64 pv)
               y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_ADLER32) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_ISD_RA_A1) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 dp) (Z_to_bv 64 len)
               (Z_to_bv 64 1) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 S) (Z_to_bv 64 pv)
               y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_ISD_RA_A1) fc None m (seg_rom psegs)).
  Proof.
    intros until y31. intros K. unfold U_ISD_RA_A1, U_ISD_RA_A2, U_ADLER32 in *.
    zstep. zstep. zstep. exact K.
  Qed.

  (** [isd_ad2_bad] / [isd_ad2_ok]: back from adler32 with the dictionary id v: v <> check -> Z_DATA_ERROR; else to the
      pointer test *)
  Lemma isd_ad2_bad : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len v pv' mode last wrap havedict flags dmax check : Z)
      (y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    rw_cells psegs m S (isd_cells pv' mode last wrap rqw havedict flags dmax ipad check) ->
    0 <= v < 2^64 -> 0 <= check < 2^64 -> v <> check ->
    (forall z13 z14 : word,
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 dp) (Z_to_bv 64 len)
                  (Z_to_bv 64 (-3)) (Z_to_bv 64 dp) (Z_to_bv 64 len) z13 z14 y15 y16 y17 (Z_to_bv 64 S) (Z_to_bv 64 pv)
                  y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 U_ISD_EXIT) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 dp) (Z_to_bv 64 len)
               (Z_to_bv 64 v) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 S) (Z_to_bv 64 pv)
               y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_ISD_RA_A2) fc None m (seg_rom psegs)).
  Proof.
    intros until y31. intros HC VR CR NE K. unfold U_ISD_RA_A2, U_ISD_EXIT, isd_cells in *.
    destruct SS as (S0 & S8 & SH).
    zstep. zstep. zstep. zstep. zstep. brt. zstep. zstep. apply K.
  Qed.

  Lemma isd_ad2_ok : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len pv' mode last wrap havedict flags dmax check : Z)
      (y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    rw_cells psegs m S (isd_cells pv' mode last wrap rqw havedict flags dmax ipad check) -> 0 <= check < 2^64 ->
    (forall z14 : word,
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 dp) (Z_to_bv 64 len)
                  (Z_to_bv 64 check) (Z_to_bv 64 dp) (Z_to_bv 64 len) (Z_to_bv 64 pv) z14 y15 y16 y17 (Z_to_bv 64 S) (Z_to_bv 64 pv)
                  y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 U_ISD_UW) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 dp) (Z_to_bv 64 len)
               (Z_to_bv 64 check) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 S) (Z_to_bv 64 pv)
               y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_ISD_RA_A2) fc None m (seg_rom psegs)).
  Proof.
    intros until y31. intros HC CR K. unfold U_ISD_RA_A2, U_ISD_UW, isd_cells in *.
    destruct SS as (S0 & S8 & SH).
    zstep. zstep. zstep. zstep. zstep. brf. apply K.
  Qed.

  (** [isd_uw]: the pointer test on dictionary + dictLength (no wrap, not NULL); updatewindow(strm, end, dictLength) *)
  Lemma isd_uw : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len : Z)
      (y1 y3 y4 y5 y6 y7 y8 y9 y10 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < dp -> 0 <= len < 2^32 -> dp + len < 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_ISD_RA_UW) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 y8 y9
               (Z_to_bv 64 pv) (Z_to_bv 64 (dp + len)) (Z_to_bv 64 len) (Z_to_bv 64 pv) (Z_to_bv 64 (dp + len)) y15 y16 y17
               (Z_to_bv 64 S) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 y8 y9 y10 (Z_to_bv 64 dp) (Z_to_bv 64 len) (Z_to_bv 64 pv) y14 y15 y16 y17
               (Z_to_bv 64 S) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_ISD_UW) fc None m (seg_rom psegs)).
  Proof.
    intros until y31. intros DP LN NO K. unfold U_ISD_UW, U_ISD_RA_UW, U_UW in *.
    (* zlib 1.4: sll / srl (dictLength) ; add a4 = end ; beqz a4 (trap) ; bltu a4,a1 (trap) ; mv ; mv ; jal *)
    zstep. zstep. rewrite (Z.mod_small len 4294967296) by lia. zstep. zstep. brf.
    zstep. brf.
    zstep. zstep. zstep. replace (len + dp) with (dp + len) by lia. exact K.
  Qed.

  (** [isd_uw_fail]: updatewindow returned 1: mode = MEM; return Z_MEM_ERROR *)
  Lemma isd_uw_fail : forall (Q : machine_state -> Prop) (m : word -> option byte) (pv' mode last wrap havedict flags dmax check : Z)
      (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    rw_cells psegs m S (isd_cells pv' mode last wrap rqw havedict flags dmax ipad check) ->
    (forall m' : word -> option byte,
       munch [(S + 8, S + 12)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' S (isd_cells pv' ISD_MEM last wrap rqw havedict flags dmax ipad check) ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 (-4)) y11 y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 S) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 U_ISD_EXIT) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 1) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 S) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 U_ISD_RA_UW)) fc None m (seg_rom psegs)).
  Proof.
    intros until y31. intros HC K. unfold U_ISD_RA_UW, U_ISD_EXIT, ISD_MEM, isd_cells in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 8, S + 12)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. brv. zstep. zstep. zstep. zstep. zstep. eapply K; assumption.
  Qed.

  (** [isd_uw_ok]: updatewindow returned 0: havedict = 1; return Z_OK *)
  Lemma isd_uw_ok : forall (Q : machine_state -> Prop) (m : word -> option byte) (pv' mode last wrap havedict flags dmax check : Z)
      (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    rw_cells psegs m S (isd_cells pv' mode last wrap rqw havedict flags dmax ipad check) ->
    (forall m' : word -> option byte,
       munch [(S + 24, S + 28)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' S (isd_cells pv' mode last wrap rqw 1 flags dmax ipad check) ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 0) (Z_to_bv 64 1) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 S) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 U_ISD_EXIT) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 S) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 U_ISD_RA_UW)) fc None m (seg_rom psegs)).
  Proof.
    intros until y31. intros HC K. unfold U_ISD_RA_UW, U_ISD_EXIT, isd_cells in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 24, S + 28)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* beqz a0 taken ; +0x12c: li a1,1 ; sw a1,24(s2) ; j the epilogue *)
    zstep. brv. zstep. zstep. zstep. eapply K; assumption.
  Qed.

  (** [isd_exit]: +0x120: the epilogue; ret *)
  Lemma isd_exit : forall (Q : machine_state -> Prop) (m : word -> option byte) (junk : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y9 y18 y19 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> isd_frame m junk x1 x8 x9 x18 x19 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_ISD_EXIT) fc None m (seg_rom psegs)).
  Proof.
    intros until y19. intros ST MI FR K. unfold U_ISD_EXIT, isd_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 6 zstep. release_frame FR ST sp. zstep.
    apply evt_done. apply K. exact ST.
  Qed.
End IsdU.
