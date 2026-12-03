(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* inflate() on ASan, G0 (g-residue,           ): the ranges LMEMA reads (ia_rd) and LMEMA across a change that misses
   them (lmemA_agree), the twins of J6BA/IbMem6a's ib_rd / ibmem_agree for InflCtx6a's memory relation. Every arm's
   stores and callee runs go through it: a change outside ia_rd keeps LMEMA for the same walk state; the fields a store
   restates are re-proved by the arm itself. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma fa_ofA_eq : forall sp, fa_ofA sp = (sp - IA_SAVE) / 32 * 32.
Proof.
  intros sp. unfold fa_ofA. change (-32) with (Z.lnot (Z.ones 5)).
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma fa_ofA_bounds : forall sp, sp - IA_SAVE - 31 <= fa_ofA sp <= sp - IA_SAVE /\ fa_ofA sp mod 32 = 0.
Proof.
  intros sp. rewrite fa_ofA_eq. pose proof (Z.div_mod (sp - IA_SAVE) 32 ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound (sp - IA_SAVE) 32 ltac:(lia)) as B.
  split; [lia|]. apply Z.mod_mul. lia.
Qed.

Lemma ia_saved_rng : forall r o, In (r, o) ia_saved -> 536 <= o <= 632.
Proof.
  intros r o H. unfold ia_saved in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as _ <-; lia|]). contradiction.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* zlib 1.4 (                 , STATEMENT EDIT): the 1.4 frame (InflCtx6a.ia_fslots): CONST slots 8 .. 104, 120 .. 280,
   296 .. 416, 440 .. 480 and 528; the VAR cells ret 288, put 424, out 432, next 496; the arms' temporaries 0, 112, 488,
   504 (                  on the 1.4 code after +0x46c: stores to 0, 112, 288, 424, 432, 488, 496, 504 only). *)
Lemma ia_fslots_rng : forall v o c, In (o, c) (ia_fslots v) -> (8 <= o <= 104) \/ (120 <= o <= 480) \/ o = 528.
Proof.
  intros v o c H. unfold ia_fslots in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as <- _; lia|]). contradiction.
Qed.

Section Mem.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** the objects whose shadow LMEMA states *)
  Definition ia_shz_rngs : list (Z * Z) :=
    [(ZP, 112); (S, 7176); (I0, NI); (P0, NO); (WB, WN); (IA_LENFIX, 2048); (IA_DISTFIX, 128); (IA_ORDER, 38)].

  (** every range LMEMA reads: the image, the frame's CONST slots and its put / next / out / ret cells (not the arms'
      temporaries 0 / 112 / 488 / 504 .. 528 at 1.4), the save area, the z_stream, the state, the input, the output, the
      window, their shadows and the tables', hbuf's frame shadow *)
  Definition ia_frd (a n : Z) : Prop :=
    (* zlib 1.4: [8, 112), [120, 488) and next's cell [496, 504) (1.3.1: [24, 240), [248, 504)); the second part is a
       disjunction so that the four-part shape stays *)
    (FA + 8 <= a /\ a + n <= FA + 112)
    \/ (FA + 120 <= a /\ a + n <= FA + 488 \/ FA + 496 <= a /\ a + n <= FA + 504)
    \/ (FA + 528 <= a /\ a + n <= FA + 536)
    \/ (sp - 104 <= a /\ a + n <= sp).
  Definition ia_rd (a n : Z) : Prop :=
    (0 <= a /\ a + n <= AddrA.img_hi) \/ ia_frd a n \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ (I0 <= a /\ a + n <= I0 + NI) \/ (P0 <= a /\ a + n <= P0 + NO)
    \/ (WB <= a /\ a + n <= WB + WN)
    \/ (exists P len, In (P, len) ia_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of NF /\ n = 8).

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
  Local Ltac shz_in := right; right; right; right; right; right; right; left.
  (*                speed edit (proof only): In (P, len) ia_shz_rngs by syntactic position. `cbn; tauto` tried every
     earlier disjunct through a failing conversion (3.2 .. 9.2 s u at the list's tail, round c5c) *)
  Local Ltac shz_mem :=
    unfold ia_shz_rngs;
    repeat lazymatch goal with
           | |- In ?x (?y :: _) => tryif constr_eq x y then apply in_eq else apply in_cons
           end.

  (** any change that misses every range LMEMA reads keeps LMEMA (the walk state unchanged) *)
  Lemma lmemA_agree : forall (w : iw) (M M' : word -> option byte) (F : franges),
    ictxA v -> LMEMA v w M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ia_rd a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' CSP IA_CSTK ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v w M'.
  Proof.
    intros w M M' F C HM HA HG Hinv DJ Hstk Hput.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    destruct HM as [Mrod Msc Mlens Mwork Mcodes Mwin Min Mout Mzs Mfr Mputc Mnextc Moutc Mretc Msh Mrt Minv Mawin
                    MmF MmN MmZ MmS MmP MmW Mmcs].
    assert (T : forall a (w0 : nat) v0, ia_rd a (Z.of_nat w0) -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 Hr Ha Haw Hc. exact (cell_agree_out s6a_segs F M M' a w0 v0 HA (DJ _ _ Hr) Ha Haw Hc). }
    constructor.
    - intros x Hx. rewrite (HA x); [exact (Mrod x Hx)|].
      apply (DJ 0 AddrA.img_hi); [left; lia | unfold RODA_LO, RODA_HI in Hx; lia].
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
    - destruct Msh as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & _).
      assert (DS : forall P len, In (P, len) ia_shz_rngs -> 0 < len ->
                   disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len Hin Hl. apply DJ. shz_in. exists P, len. tauto. }
      unfold iashA.
      split; [exact (shz0_agree s6a_segs F M M' S 7176 HA (DS S 7176 ltac:(shz_mem) ltac:(lia)) Ss)|].
      split; [exact (shz0_agree s6a_segs F M M' ZP 112 HA (DS ZP 112 ltac:(shz_mem) ltac:(lia)) Sz)|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' I0 NI ltac:(lia) Hn HA (DS I0 NI ltac:(shz_mem) Hn) (Si Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' P0 NO ltac:(lia) Hn HA (DS P0 NO ltac:(shz_mem) Hn) (Sp Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' WB WN ltac:(lia) Hn HA (DS WB WN ltac:(shz_mem) Hn) (Sw Hn))|].
      split; [exact (shz0_agree s6a_segs F M M' IA_LENFIX 2048 HA (DS IA_LENFIX 2048 ltac:(shz_mem) ltac:(lia)) Slf)|].
      split; [exact (shz0_agree s6a_segs F M M' IA_DISTFIX 128 HA (DS IA_DISTFIX 128 ltac:(shz_mem) ltac:(lia)) Sdf)|].
      split; [exact (shz_agree s6a_segs F M M' IA_ORDER 38 ltac:(unfold IA_ORDER; lia) ltac:(lia) HA
                       (DS IA_ORDER 38 ltac:(shz_mem) ltac:(lia)) Sor)|].
      split; [|exact Hstk].
      apply (u8ro_agree s6a_segs F M M' (shadow_of NF) ia_hbuf_sh HA); [| exact Shb].
      apply DJ. right; right; right; right; right; right; right; right. split; [reflexivity | reflexivity].
    - exact (rt_cellsA_agree F M M' HA ltac:(intros x Hx; apply (DJ 0 AddrA.img_hi); [left; lia | lia]) Mrt).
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
