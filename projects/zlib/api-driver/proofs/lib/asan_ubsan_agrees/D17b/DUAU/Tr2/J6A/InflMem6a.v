(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*                      (                          helper;          's handover       ,         ;            MINE):     ,
   proof text only, NO STATEMENT CHANGED: the eight shadow-range membership side proofs `ltac:(cbn; tauto)` of the iashA split
   (In (P, len) ia_shz_rngs) are `ltac:(cbn; repeat first [left; reflexivity | right])`: tauto searched the disjunction chain
   over the whole context, more per list position (1.1 -> 9.5 s u per sentence; file 32.5 -> 3.6 s u). *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image edition of                 (ASan text md5                                 ), a hand twin. Changed against the ASan text: the Require lines (Both/); ia_saved_rng (568 .. 664: the save area of frame 672); ia_fslots_rng and ia_frd (the both frame: InflCtx6a.ia_fslots of the both image, its five VAR cells ret 264, out 424, put 464, left 496, next 536, and the slots the arms store to, 8 / 16 / 232 / 320 / 512, which stay outside ia_frd); lmemA_agree proves the new field la_leftc. Other comments are the ASan text and may name ASan numbers. *)
(* inflate() on ASan, G0 (g-residue,           ): the ranges LMEMA reads (ia_rd) and LMEMA across a change that misses
   them (lmemA_agree), the twins of J6BA/IbMem6a's ib_rd / ibmem_agree for InflCtx6a's memory relation. Every arm's
   stores and callee runs go through it: a change outside ia_rd keeps LMEMA for the same walk state; the fields a store
   restates are re-proved by the arm itself. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma fa_ofA_eq : forall sp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp = (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE) / 32 * 32.
Proof.
  intros sp. unfold fa_ofA. change (-32) with (Z.lnot (Z.ones 5)).
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma fa_ofA_bounds : forall sp, sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE - 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp mod 32 = 0.
Proof.
  intros sp. rewrite fa_ofA_eq. pose proof (Z.div_mod (sp - IA_SAVE) 32 ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound (sp - IA_SAVE) 32 ltac:(lia)) as B.
  split; [lia|]. apply Z.mod_mul. lia.
Qed.

Lemma ia_saved_rng : forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> 568 <= o <= 664.
Proof.
  intros r o H. unfold ia_saved in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as _ <-; lia|]). contradiction.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* zlib 1.4 (                 , STATEMENT EDIT): the 1.4 frame (InflCtx6a.ia_fslots): CONST slots 8 .. 104, 120 .. 280,
   296 .. 416, 440 .. 480 and 528; the VAR cells ret 288, put 424, out 432, next 496; the arms' temporaries 0, 112, 488,
   504 (                  on the 1.4 code after +0x46c: stores to 0, 112, 288, 424, 432, 488, 496, 504 only). *)
(* b2, both image: the CONST slots of the both frame (InflCtx6a.ia_fslots, 58 pairs): 24 .. 224, 240 .. 312 without 264, 328 .. 504 without 424 / 464 / 496, 520, 528 and 560. Three parts, as on ASan: the second names three runs. *)
Lemma ia_fslots_rng : forall v o c, In (o, c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots v) -> (24 <= o <= 224) \/ (240 <= o <= 312 \/ 328 <= o <= 504 \/ 520 <= o <= 528) \/ o = 560.
Proof.
  intros v o c H. unfold ia_fslots in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as <- _; lia|]). contradiction.
Qed.

Section Mem.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  (** the objects whose shadow LMEMA states *)
  Definition ia_shz_rngs : list (Z * Z) :=
    [(ZP, 112); (S, 7176); (I0, NI); (P0, NO); (WB, WN); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_LENFIX, 2048); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_DISTFIX, 128); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_ORDER, 38)].

  (** every range LMEMA reads: the image, the frame's CONST slots and its put / next / out / ret cells (not the arms'
      temporaries 0 / 112 / 488 / 504 .. 528 at 1.4), the save area, the z_stream, the state, the input, the output, the
      window, their shadows and the tables', hbuf's frame shadow *)
  (* b2, both image: the frame ranges LMEMA reads are [24, 232), [240, 320), [328, 512), [520, 544) and NF cell [560, 568); the five VAR cells (ret 264, out 424, put 464, left 496, next 536) are all in the second part. Outside: the slots the arms store to after the entry (              on the both listing, base s1: more than one store at 8, 16, 232, 320, 512) and the untouched 0, 544, 552. The four-part shape of the ASan text stays. *)
  Definition ia_frd (a n : Z) : Prop :=
    (* zlib 1.4: [8, 112), [120, 488) and next's cell [496, 504) (1.3.1: [24, 240), [248, 504)); the second part is a
       disjunction so that the four-part shape stays *)
    (FA + 24 <= a /\ a + n <= FA + 232)
    \/ (FA + 240 <= a /\ a + n <= FA + 320 \/ FA + 328 <= a /\ a + n <= FA + 512 \/ FA + 520 <= a /\ a + n <= FA + 544)
    \/ (FA + 560 <= a /\ a + n <= FA + 568)
    \/ (sp - 104 <= a /\ a + n <= sp).
  Definition ia_rd (a n : Z) : Prop :=
    (0 <= a /\ a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) \/ ia_frd a n \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ (I0 <= a /\ a + n <= I0 + NI) \/ (P0 <= a /\ a + n <= P0 + NO)
    \/ (WB <= a /\ a + n <= WB + WN)
    \/ (exists P len, In (P, len) ia_shz_rngs /\ 0 < len /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P /\ n = Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len))
    \/ (a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF /\ n = 8).

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
  Local Ltac shz_in := right; right; right; right; right; right; right; left.

  (** any change that misses every range LMEMA reads keeps LMEMA (the walk state unchanged) *)
  Lemma lmemA_agree : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M M' : word -> option byte) (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' ->
    (forall a n, ia_rd a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges F a n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M'.
  Proof.
    intros w M M' F C HM HA HG Hinv DJ Hstk Hput.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    destruct HM as [Mrod Msc Mlens Mwork Mcodes Mwin Min Mout Mzs Mfr Mputc Mnextc Moutc Mretc Mleftc Msh Mrt Minv Mawin
                    MmF MmN MmZ MmS MmP MmW Mmcs].
    assert (T : forall a (w0 : nat) v0, ia_rd a (Z.of_nat w0) -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 Hr Ha Haw Hc. exact (cell_agree_out s6a_segs F M M' a w0 v0 HA (DJ _ _ Hr) Ha Haw Hc). }
    constructor.
    - intros x Hx. rewrite (HA x); [exact (Mrod x Hx)|].
      apply (DJ 0 AddrAU.img_hi); [left; lia | unfold RODA_LO, RODA_HI in Hx; lia].
    - apply (isl_scalars_agree s6a_segs IA_LENFIX IA_DISTFIX F M M' S _ _ Msc HA); [| lia | unfold isl_SIZE; lia].
      apply DJ. right; right; right; left. unfold isl_SIZE. lia.
    - eapply cells_agree_out; [exact HA | apply DJ; right; right; right; left; lia | lia | lia | lia | exact Mlens].
    - eapply cells_agree_out; [exact HA | apply DJ; right; right; right; left; lia | lia | lia | lia | exact Mwork].
    - eapply cells_agree_out; [exact HA | apply DJ; right; right; right; left; lia | lia | lia | lia | exact Mcodes].
    - intros HW. eapply cells_agree_out; [exact HA | apply DJ; right; right; right; right; right; right; left; lia
                                         | lia | lia | lia | exact (Mwin HW)].
    - eapply cells_agree_out; [exact HA | apply DJ; right; right; right; right; left; lia | lia | lia | lia | exact Min].
    - eapply cells_agree_out; [exact HA | apply DJ; right; right; right; right; right; left; lia | lia | lia | lia
                              | exact Mout].
    - destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & (ma & Zm & Zok) & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      unfold izsA.
      split; [apply T; [right; right; left; zl | lia | zl | exact Z0]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z8]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z16]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z24]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z32]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z40]|].
      split; [exists ma; split; [apply T; [right; right; left; zl | lia | zl | exact Zm] | exact Zok]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z56]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z64]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z72]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z80]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z96]|].
      apply T; [right; right; left; zl | lia | zl | exact Z88].
    - destruct Mfr as (Fsv & Fsl). split.
      + intros r o Hin. specialize (Fsv r o Hin). pose proof (ia_saved_rng r o Hin) as Ho.
        unfold IA_SAVE in *. apply T; [right; left; unfold ia_frd; right; right; right; zl | lia | | exact Fsv]; zl.
      + intros o c Hin. specialize (Fsl o c Hin). pose proof (ia_fslots_rng v o c Hin) as Ho.
        apply T; [right; left; unfold ia_frd | lia | | exact Fsl]; [destruct Ho as [Ho|[Ho|Ho]]; [left | right; left
                                                                                                 | right; right; left]
                                                                     | ]; zl.
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact Mputc].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact Mnextc].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact Moutc].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact Mretc].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact Mleftc].
    - destruct Msh as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & _).
      assert (DS : forall P len, In (P, len) ia_shz_rngs -> 0 < len ->
                   disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len Hin Hl. apply DJ. shz_in. exists P, len. tauto. }
      unfold iashA.
      split; [exact (shz0_agree s6a_segs F M M' S 7176 HA (DS S 7176 ltac:(cbn; repeat first [left; reflexivity | right]) ltac:(lia)) Ss)|].
      split; [exact (shz0_agree s6a_segs F M M' ZP 112 HA (DS ZP 112 ltac:(cbn; repeat first [left; reflexivity | right]) ltac:(lia)) Sz)|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' I0 NI ltac:(lia) Hn HA (DS I0 NI ltac:(cbn; repeat first [left; reflexivity | right]) Hn) (Si Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' P0 NO ltac:(lia) Hn HA (DS P0 NO ltac:(cbn; repeat first [left; reflexivity | right]) Hn) (Sp Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' WB WN ltac:(lia) Hn HA (DS WB WN ltac:(cbn; repeat first [left; reflexivity | right]) Hn) (Sw Hn))|].
      split; [exact (shz0_agree s6a_segs F M M' IA_LENFIX 2048 HA (DS IA_LENFIX 2048 ltac:(cbn; repeat first [left; reflexivity | right]) ltac:(lia)) Slf)|].
      split; [exact (shz0_agree s6a_segs F M M' IA_DISTFIX 128 HA (DS IA_DISTFIX 128 ltac:(cbn; repeat first [left; reflexivity | right]) ltac:(lia)) Sdf)|].
      split; [exact (shz_agree s6a_segs F M M' IA_ORDER 38 ltac:(unfold IA_ORDER; lia) ltac:(lia) HA
                       (DS IA_ORDER 38 ltac:(cbn; repeat first [left; reflexivity | right]) ltac:(lia)) Sor)|].
      split; [|exact Hstk].
      apply (u8ro_agree s6a_segs F M M' (shadow_of NF) ia_hbuf_sh HA); [| exact Shb].
      apply DJ. right; right; right; right; right; right; right; right. split; [reflexivity | reflexivity].
    - exact (rt_cellsA_agree F M M' HA ltac:(intros x Hx; apply (DJ 0 AddrAU.img_hi); [left; lia | lia]) Mrt).
    - exact Hinv.
    - destruct Mawin as (A1 & A2 & A3).
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A1 H))|].
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A2 H)) | intros H; exact (asan_win_grow M M' _ _ HG (A3 H))].
    - intros x Hx. exact (HG x (MmF x Hx)).
    - intros x Hx. exact (HG x (MmN x Hx)).
    - intros x Hx. exact (HG x (MmZ x Hx)).
    - intros x Hx. exact (HG x (MmS x Hx)).
    - intros x Hx. exact (HG x (MmP x Hx)).
    - intros HW x Hx. exact (HG x (MmW HW x Hx)).
    - intros x Hx. exact (HG x (Mmcs x Hx)).
  Qed.
End Mem.
End FXG.
