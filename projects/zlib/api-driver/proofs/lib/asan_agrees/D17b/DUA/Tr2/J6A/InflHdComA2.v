(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (H3, inflate() on ASan, COMMENT with the header record,           ): COMMENT's byte loop with head = H <> 0
   against                        (scan_store with dostore = true), the twin of           's                / Com2.
   - cmT: the registers at the tail +0x2ad8; cmhI: the loop's memory invariant (LMEMA at state->length, the record at
     the scan's buffer, MFRAMEAH from the loop's entry memory, the buffer kept, crc32's tables' shadow, frame 240 and
     frame 504);
   - cmh_A: one trip's shadow checks and body (InflGzComA1.icm_pre, then icm_bn / icm_bm / icm_bs);
   - cmh_loop: the whole scan, each trip's tail by icm_tail.
   zlib 1.4 (                  , on       's 1.4 InflGzComA1 / ComA3): STATEMENT CHANGE of cmhI (its one user is
   InflHdComA3, mine): left stays in t4 (cmA), so frame 240 is gone; the two frame cells are 488 = (S + 108) >> 3 (the
   body's) and 504 = (S + 56) >> 3 (icm_pre's &head shadow) where 1.3.1 had frame 504 = (S + 92) >> 3; length at
   S + 108; the body reloads t2 from frame 480. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ientF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdComA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHd3 InflHdCom2.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** a buffer's shadow window covers its bytes' shadow *)
Lemma win_shad_sub : forall RNG p n, CalleeF6a.win_shad_rng RNG p n -> 0 <= p -> 0 < n ->
  rng RNG (p / 2 ^ 3 + 2147450880) ((p + n - 1) / 2 ^ 3 - p / 2 ^ 3 + 1).
Proof.
  intros RNG p n W Hp Hn. pose proof (A_ientF.wsr_shF RNG p n Hp Hn W) as K.
  eapply rng_sub; [exact K | |]; rewrite ShadowSym.shadow_of_div; unfold nshz; rewrite ?Z.shiftr_div_pow2 by lia;
    change (2 ^ 3) with 8; [lia | rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); lia].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section HL.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Abbreviation H := (ca_hd v).

  (** at the tail: also a1 = next + k, a5 = k + 1, a4 = have *)
  Definition cmT (r : iregs) (k : Z) (R : bvmap 5 word) : Prop :=
    cmA v r k R /\ getr R 11 = zw (I0 + ir_next r + k) /\ getr R 15 = zw (k + 1) /\ getr R 14 = zw (ir_have r).

  (** the loop's memory, from the loop's entry memory M0 and the record g0 *)
  Definition cmhI (s : inflate_state) (c : icall) (r : iregs) (hb : hbufsA) (g0 : gz_header) (M0 : word -> option byte)
             (len : Z) (buf : option (list Z)) (M : word -> option byte) : Prop :=
    LMEMA v (mkW (iset_length s len) c r) M /\ hrepA6 M H hb (gzh_set_comment g0 buf)
    /\ MFRAMEAH v hb g0 (ir_put r) (ir_put r) M0 M /\ ZiHdKept.hbuf_kept (gzh_comment g0) buf /\ 0 <= len < 2 ^ 32
    /\ ck_tabs_shz0 M /\ cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) /\ cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3).

  Local Ltac cmt_close :=
    unfold cmT, cmA, LFIXCA; repeat match goal with |- _ /\ _ => split end;
    first [ (iaA_keepr; assumption) | match goal with |- ?G => idtac "CMT" G end ].

  (** one trip, from the loop's head to the tail *)
  Lemma cmh_A : forall (s : inflate_state) (c : icall) (r : iregs) (k len : Z) (buf : option (list Z)) hb g0
                       (R : bvmap 5 word) (M0 M : word -> option byte),
    H <> 0 -> hctxA v RNG hb g0 -> RGA v (mkW s c r) -> 0 <= k < ir_have r -> cmL v r k R ->
    cmhI s c r hb g0 M0 len buf M ->
    exists R1 M1 len1 buf1,
      mstepsF s6a_segs RNG (mkst R (zw icm_L) M s6a_rom) (mkst R1 (zw icm_T) M1 s6a_rom)
      /\ cmT r k R1 /\ getr R1 22 = zw (arr_get (ic_input c) (ir_next r + k))
      /\ cmhI s c r hb g0 M0 len1 buf1 M1
      /\ (match buf with
          | Some l => if len <? gzh_comm_max g0
                      then (wrap32 (len + 1), Some (buf_upd l len [arr_get (ic_input c) (ir_next r + k)]))
                      else (len, buf)
          | None => (len, buf)
          end) = (len1, buf1).
  Proof using C FP.
    intros s c r k len buf hb g0 R M0 M HH0 HC0 RG Hk HL HI.
    destruct HL as (HA & G11 & G12 & G14).
    pose proof HA as (HF & G29 & G24 & G26 & G19 & G21 & G27 & G13 & G1 & G30).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F28 & F29 & F31 & F3 & F4 & F10).
    destruct HI as (HM & HR & HMF & K & Hlr & TB & C488 & C504).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs.
    pose proof (la_sh _ _ _ HM) as (ZS & _ & Zi & _). specialize (Zi ltac:(lia)). assert (AmI4 : LayoutA.amem_rng I0 NI) by (unfold LayoutA.amem_rng in *; lia).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48.
    pose proof (isl_length _ _ _ _ _ _ _ Sc) as C92. cbn [iset_head iset_length is_length w_s] in C92.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    set (gk := gzh_set_comment g0 buf) in HR.
    pose proof (hctxA_setc v RNG hb g0 buf HC0 K) as HCk. fold gk in HCk.
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & ZH & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ccm & Ccmm
                      & _ & _ & _ & _ & _ & _ & Rcmm & _ & _ & _ & _ & _ & _ & _ & Bc).
    unfold gk in Ccm, Ccmm, Rcmm, Bc. cbn [gzh_comment gzh_comm_max gzh_set_comment optrA] in Ccm, Ccmm, Rcmm, Bc.
    pose proof HCk as (HD & _ & _ & _ & _ & _ & Fc & _ & _ & _ & RH & RHs & _ & _ & Oc & _).
    unfold gk in Fc, Oc. cbn [gzh_comment gzh_comm_max gzh_set_comment] in Fc, Oc.
    assert (H47 : H + 80 <= 2 ^ 47) by (clear - Ham; unfold amem_rng, SHB, HIGHMEM_LO in Ham; lia).
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia) Hhal ltac:(lia) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
    set (b := arr_get (ic_input c) (ir_next r + k)).
    assert (Hb : 0 <= b < 256) by (apply Rin; lia).
    pose proof (la_in _ _ _ HM (ir_next r + k) ltac:(lia)) as Cy. cbn [w_c] in Cy. fold b in Cy.
    replace (I0 + 1 * (ir_next r + k)) with (I0 + ir_next r + k) in Cy by lia.
    pose proof (icm_pre M R (I0 + ir_next r + k) (k + 1) S I0 NI FA) as W1. iaA_feed W1.
    destruct W1 as (R1 & MS1 & P15 & Fr1).
    assert (HIc : cmhI s c r hb g0 M0 len buf M) by exact (conj HM (conj HR (conj HMF (conj K (conj Hlr (conj TB (conj C488 C504))))))).
    destruct buf as [l|].
    - (* a comment buffer at p = hba_c hb *)
      destruct Bc as (Bp0 & Bp1 & Bp2 & Bp3 & Bp4 & Bp5 & Bp6 & Bp7 & Bp8 & Bp9).
      cbn [obuf_fitA] in Fc.
      set (p := hba_c hb) in *. set (mx := gzh_comm_max g0) in *.
      destruct (Z_lt_le_dec len mx) as [Lt | Ge].
      + (* the two stores *)
        assert (Hl0 : 0 < zlength l) by lia.
        destruct (Oc Hl0) as (RB & RW).
        pose proof (win_shad_sub RNG p (zlength l) RW ltac:(lia) Hl0) as RBs.
        specialize (Bp9 Hl0).
        assert (WB : forall x : word, p <= bv_unsigned x < p + zlength l -> M x <> None) by (intros x Hx; apply Bp7; exact Hx).
        assert (HpB : p + zlength l <= 2 ^ 47) by (clear - Bp4; unfold amem_rng, SHB, HIGHMEM_LO in Bp4; lia).
        assert (WS92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None)
          by (intros x Hx; apply (la_map_S _ _ _ HM); lia).
        pose proof (icm_bs M R1 FA S (I0 + ir_next r + k) b I0 NI) as W. iaA_feed W.
        specialize (W H). iaA_feed W. specialize (W p len mx). iaA_feed W. specialize (W (zlength l)). iaA_feed W.
        destruct W as (R2 & MS2 & P22 & Fr2).
        set (Ma := wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len + 1))).
        set (M1 := wbytes Ma (zw (p + len)) (Z_to_le_bytes 1 b)).
        (* the invariant after the two stores *)
        pose proof (lmemA_upd_length v (mkW (iset_length s len) c r) M (len + 1) C HM ltac:(cbn [w_r]; lia)) as HMa.
        cbn [wset_s w_s w_c w_r] in HMa. rewrite InflHdCom2.iset_length_twice in HMa. fold Ma in HMa.
        pose proof (hrepA6_S v C RNG hb gk M (S + 108) (Z_to_le_bytes 4 (len + 1)) HCk HR ltac:(lia)
                      ltac:(rewrite length_Z_to_le_bytes'; cbn; lia)) as HRa. fold Ma in HRa.
        assert (Hin1 : forall x, p + len <= x < p + len + Z.of_nat (length (Z_to_le_bytes 1 b)) -> hfpA6 H hb gk x).
        { intros x Hx. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. right; right; right. unfold gk.
          cbn [gzh_comment gzh_set_comment obuf_inA]. lia. }
        pose proof (lmemA_hfp v C RNG (mkW (iset_length s (len + 1)) c r) hb gk Ma (p + len) (Z_to_le_bytes 1 b) HMa HCk HRa
                      Hin1 ltac:(intros x Hx; unfold Ma; apply wbytes_grows, WB; rewrite length_Z_to_le_bytes' in Hx;
                                 cbn in Hx; lia)
                      ltac:(lia) ltac:(rewrite length_Z_to_le_bytes'; cbn; lia) ltac:(cbn [w_r]; lia)) as HM1.
        fold M1 in HM1.
        pose proof (hrepA6_stc v RNG hb gk Ma l len b HCk HRa ltac:(unfold gk; reflexivity) ltac:(lia) Hb) as HR1.
        unfold gk in HR1. rewrite InflHdCom2.gzh_set_comment_twice in HR1. fold p M1 in HR1.
        destruct K as (l0 & E0 & EL0).
        assert (HMF1 : MFRAMEAH v hb g0 (ir_put r) (ir_put r) M0 M1).
        { unfold M1. apply (mfah_wb v hb g0 _ M0 Ma); [| | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
          - unfold Ma. apply (mfah_wb v hb g0 _ M0 M); [exact HMF | | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
            intros x Hx. left. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. lia.
          - intros x Hx. right. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. right; right; right. rewrite E0.
            cbn [obuf_inA]. unfold zlength in *. lia. }
        assert (FC1 : forall y, in_franges [(S + 108, 4); (p + len, 1)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
        { intros y Hy. cbn [in_franges] in Hy. destruct Hy as [Hy|[Hy|[]]].
          - exists S, 7176. split; [exact AmS | lia].
          - exists p, (zlength l). split; [exact Bp4 | lia]. }
        assert (AG1 : agree_out [(S + 108, 4); (p + len, 1)] M M1).
        { unfold M1, Ma. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
          - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
            intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
          - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
        assert (DBF : forall x, p <= x < p + zlength l -> ~ (FA <= x < sp)).
        { intros x Hx. destruct (HD x ltac:(right; right; right; unfold gk; cbn [gzh_comment gzh_set_comment obuf_inA]; lia))
            as (N1 & _). exact N1. }
        exists R2, M1, (len + 1), (Some (buf_upd l len [b])).
        split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
        split; [cmt_close|]. split; [exact P22|].
        split.
        { split; [exact HM1|]. split; [exact HR1|]. split; [exact HMF1|].
          split; [exists l0; split; [exact E0 | rewrite <- EL0; unfold zlength in *;
                                     rewrite InflHd3.buf_upd1_eq, InflHd3.length_upd1 by lia; reflexivity]|].
          split; [lia|].
          split; [exact (ck_tabs_client M M1 _ FC1 AG1 TB)|].
          pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
          split.
          - eapply (cell_agree_out _ _ M M1); [exact AG1 | | lia | lia | exact C488].
            intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]]; [lia|].
            apply (DBF y ltac:(lia)). lia.
          - eapply (cell_agree_out _ _ M M1); [exact AG1 | | lia | lia | exact C504].
            intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]]; [lia|].
            apply (DBF y ltac:(lia)). lia. }
        rewrite (proj2 (Z.ltb_lt len mx) Lt). rewrite wrap32_id by lia. reflexivity.
      + (* length >= comm_max: no store *)
        pose proof (icm_bm M R1 FA S (I0 + ir_next r + k) b I0 NI) as W. iaA_feed W.
        specialize (W H). iaA_feed W. specialize (W p len mx). iaA_feed W.
        destruct W as (R2 & MS2 & P22 & Fr2).
        exists R2, M, len, (Some l). split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
        split; [cmt_close|]. split; [exact P22|].
        split; [exact HIc|].
        rewrite (proj2 (Z.ltb_ge len mx) Ge). reflexivity.
    - (* head->comment NULL *)
      pose proof (icm_bn M R1 S (I0 + ir_next r + k) b I0 NI) as W. iaA_feed W.
      specialize (W H). iaA_feed W.
      destruct W as (R2 & MS2 & P22 & Fr2).
      exists R2, M, len, None. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      split; [cmt_close|]. split; [exact P22|].
      split; [exact HIc | reflexivity].
  Qed.

  (** the whole scan from trip k: the exit is scan_store's result *)
  Lemma cmh_loop : forall n (s : inflate_state) (c : icall) (r : iregs) (k x len : Z) (buf : option (list Z)) hb g0
                          (R : bvmap 5 word) (M0 M : word -> option byte) cp lb ln bf,
    H <> 0 -> hctxA v RNG hb g0 -> RGA v (mkW s c r) -> 0 <= k < ir_have r ->
    (Z.to_nat (ir_have r - k) <= n)%nat -> cmL v r k R -> cmhI s c r hb g0 M0 len buf M ->
    loopZ (ir_have r - k) (InflHdCom2.ss_step (ic_input c) (ir_next r) (ir_have r) (gzh_comm_max g0)) (k, x, len, buf)
      = (cp, lb, ln, bf) ->
    exists R1 M1,
      mstepsF s6a_segs RNG (mkst R (zw icm_L) M s6a_rom) (mkst R1 (zw icm_X) M1 s6a_rom)
      /\ cmA v r cp R1 /\ getr R1 22 = zw lb /\ cmhI s c r hb g0 M0 ln bf M1
      /\ k < cp <= ir_have r /\ 0 <= lb < 256.
  Proof using C FP.
    induction n as [|n IH]; intros s c r k x len buf hb g0 R M0 M cp lb ln bf HH0 HC RG Hk Hn HL HI Hlp; [lia|].
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HI0 & I47 & HNI & _).
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Rin; lia).
    destruct (cmh_A s c r k len buf hb g0 R M0 M HH0 HC RG Hk HL HI)
      as (R1 & M1 & len1 & buf1 & Hms1 & HT1 & H22 & HI1 & Eup).
    pose proof HT1 as (HA1 & T11 & T15 & T14).
    pose proof HA1 as (HF1 & T30 & T24 & T26 & T19 & T21 & T27 & T13 & T1 & T30s).
    pose proof HF1 as (K2 & K8 & K9 & K18 & K25 & K23 & K20 & K28 & K29 & K31 & K3 & K4 & K10).
    destruct (icm_tail RNG M1 R1 (I0 + ir_next r + k) k (ir_have r) (arr_get (ic_input c) (ir_next r + k))
                T21 T11 T27 H22 T15 T14 ltac:(lia) ltac:(lia) ltac:(lia) Hby)
      as (R2 & Hms2 & U21 & U27 & U11 & Fr2).
    assert (HA2 : cmA v r (k + 1) R2).
    { unfold cmA, LFIXCA. repeat match goal with |- _ /\ _ => split end;
        first [ (rewrite U21; f_equal; lia) | (rewrite U27; reflexivity) | (iaA_keepr; assumption)
              | match goal with |- ?G => idtac "HA2" G end ]. }
    rewrite loopZ_step in Hlp by lia. unfold InflHdCom2.ss_step at 1 in Hlp. rewrite Eup in Hlp. cbv beta iota in Hlp.
    rewrite (wrap32_id (k + 1)) in Hlp by lia.
    destruct (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r)) eqn:CT; try rewrite CT in Hms2.
    - (* back to the head *)
      destruct (U11 eq_refl) as (U11a & U12a).
      apply andb_prop in CT. destruct CT as [_ C2]. apply Z.ltb_lt in C2.
      replace (ir_have r - k - 1) with (ir_have r - (k + 1)) in Hlp by lia.
      assert (HL2 : cmL v r (k + 1) R2).
      { split; [exact HA2|]. split; [rewrite U11a; f_equal; lia|]. split; [rewrite U12a; f_equal; lia|].
        iaA_keepr; exact T14. }
      destruct (IH s c r (k + 1) (arr_get (ic_input c) (ir_next r + k)) len1 buf1 hb g0 R2 M0 M1 cp lb ln bf HH0 HC RG
                  ltac:(lia) ltac:(lia) HL2 HI1 Hlp)
        as (R3 & M3 & Hms3 & HA3 & H33 & HI3 & Hcp & Hlb).
      exists R3, M3. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
      split; [exact HA3|]. split; [exact H33|]. split; [exact HI3|]. split; [lia | exact Hlb].
    - (* out of the loop *)
      injection Hlp as <- <- <- <-.
      exists R2, M1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HA2|]. split; [iaA_keepr; exact H22|]. split; [exact HI1|]. split; [lia | exact Hby].
  Qed.
End HL.
End FXG.
