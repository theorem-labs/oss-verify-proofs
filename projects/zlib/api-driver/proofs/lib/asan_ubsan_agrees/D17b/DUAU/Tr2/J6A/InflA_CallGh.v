From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst MState Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require UpdWin6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_UwF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallAh.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdLoopATH.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the record across a leave leg's change set *)
Section Leave.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable hb : hbufsA.
  Local Abbreviation S := (ca_S v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Lemma hrepA6_leave : forall RNG M M' g g' F,
    hctxA v RNG hb g -> ZiHdKept.hrel g g' -> hrepA6 M (ca_hd v) hb g' ->
    agree_out (stk_out CSP IA_CSTK ++ F) M M' -> (forall x, M x <> None -> M' x <> None) ->
    (forall a n, In (a, n) F -> amem_rng a n /\ (forall x, hfpA6 (ca_hd v) hb g x -> ~ (a <= x < a + n))) ->
    hrepA6 M' (ca_hd v) hb g'.
  Proof using C.
    intros RNG M M' g g' F HC K HR AG GR HF.
    pose proof (ia_am v C) as (Am_C & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    destruct HC as (HCf & _).
    pose proof HR as (Hh0 & Hhal & Hh80 & _ & Ham & _).
    pose proof (hfpA6_hrel M (ca_hd v) hb g g' K HR) as SUB.
    assert (HB : ca_hd v + 80 <= CS).
    { destruct (HCf (ca_hd v + 79) ltac:(left; lia)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L). lia. }
    assert (CS8 : CS mod 8 = 0) by (unfold IA_CSTK; clear - CC3; Z.div_mod_to_equations; lia).
    apply (hrepA6_agree _ M M' (ca_hd v) hb g' HR AG GR).
    - intros x Hin Hfp. pose proof (SUB x Hfp) as Hfp0. destruct (HCf x Hfp0) as (_ & _ & N3 & _).
      unfold stk_out in Hin. cbn [app in_franges] in Hin.
      destruct Hin as [Hin|[Hin|Hin]].
      + apply N3. lia.
      + destruct (hfpA6_amem M _ hb g' x HR Hfp) as (a & n & Ha & Hx).
        exact (client_not_shadow CS IA_CSTK a n x Am_C Ha ltac:(unfold IA_CSTK; lia) Hx Hin).
      + destruct (in_franges_In F x Hin) as (a & n & Hi & Hr). destruct (HF a n Hi) as (_ & D).
        exact (D x Hfp0 Hr).
    - intros y Hy Hin. unfold stk_out in Hin. cbn [app in_franges] in Hin.
      destruct Hin as [Hin|[Hin|Hin]].
      + exact (client_not_shadow (ca_hd v) 80 CS IA_CSTK y Ham Am_C ltac:(lia) Hin Hy).
      + exact (shadow_rng_apart (ca_hd v) 80 CS IA_CSTK y ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold IA_CSTK; lia)
                 (or_introl (conj HB CS8)) Hy Hin).
      + destruct (in_franges_In F y Hin) as (a & n & Hi & Hr). destruct (HF a n Hi) as (Ha & _).
        exact (client_not_shadow (ca_hd v) 80 a n y Ham Ha ltac:(lia) Hr Hy).
    - (* r2 (       , InflHdSA r2): the buffers' shadow, off the callees' stack, its shadow and the client ranges *)
      apply (obufs_shA_of _ M _ hb g' HR). intros p [l|] Bo Hin; [| exact I]. cbn [obufA obuf_inA obuf_shA0] in *.
      destruct Bo as (Bp0 & _ & _ & _ & Bam & _). intros Hl y Hy Hf.
      assert (HBe : p + zlength l <= CS).
      { destruct (HCf (p + zlength l - 1) (SUB _ (Hin (p + zlength l - 1) ltac:(lia))))
          as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L). lia. }
      unfold stk_out in Hf. cbn [app in_franges] in Hf.
      destruct Hf as [Hf|[Hf|Hf]].
      + exact (client_not_shadow p (zlength l) CS IA_CSTK y Bam Am_C Hl ltac:(lia) Hy).
      + exact (shadow_rng_apart p (zlength l) CS IA_CSTK y ltac:(lia) ltac:(lia) Hl ltac:(unfold IA_CSTK; lia)
                 (or_introl (conj HBe CS8)) Hy Hf).
      + destruct (in_franges_In F y Hf) as (a & n & Hi & Hr). destruct (HF a n Hi) as (Ha & _).
        exact (client_not_shadow p (zlength l) a n y Bam Ha Hl Hr Hy).
  Qed.

  (** the leave's two client-range lists (tail_uwA / tail_skipA's, then uw_allA's) *)
  Lemma leave_F1 : forall RNG g, hctxA v RNG hb g ->
    forall a n, In (a, n) [(ZP, 112); (S, 7176)] ->
      amem_rng a n /\ (forall x, hfpA6 (ca_hd v) hb g x -> ~ (a <= x < a + n)).
  Proof using C.
    intros RNG g (HCf & _) a n Hi. pose proof (ia_am v C) as (_ & _ & _ & Am_Z & Am_S & _).
    cbn [In] in Hi. destruct Hi as [E|[E|[]]]; injection E as <- <-; split.
    - exact Am_Z.
    - intros x Hx. destruct (HCf x Hx) as (_ & _ & _ & _ & N5 & _). exact N5.
    - exact Am_S.
    - intros x Hx. destruct (HCf x Hx) as (_ & _ & _ & N4 & _). exact N4.
  Qed.

  Lemma leave_F2 : forall RNG g, hctxA v RNG hb g ->
    forall a n, In (a, n) [(S + 68, 28); (WB, WN)] ->
      amem_rng a n /\ (forall x, hfpA6 (ca_hd v) hb g x -> ~ (a <= x < a + n)).
  Proof using C.
    intros RNG g (HCf & _) a n Hi. pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _ & _ & Am_W & _).
    pose proof (ia_WB v C) as (W0 & W1 & W2).
    cbn [In] in Hi. destruct Hi as [E|[E|[]]]; injection E as <- <-; split.
    - unfold amem_rng in *. lia.
    - intros x Hx. destruct (HCf x Hx) as (_ & _ & _ & N4 & _). intros Y. apply N4. lia.
    - destruct (Z_lt_le_dec 0 WN) as [L|L]; [exact (Am_W L)|].
      destruct W2 as [(E1 & E2)|(E1 & _)]; [| lia]. rewrite E1, E2. unfold amem_rng, SHB. left. lia.
    - intros x Hx. destruct (HCf x Hx) as (_ & _ & _ & _ & _ & _ & _ & N8 & _). exact N8.
  Qed.
End Leave.

Section CallGh.
  Context {rc : runConstT}.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPHTH : InflHdLoopATH.hloop_stmtATH HPS.   (* rH *)
  Hypothesis HDN : ca_hd v <> 0.
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.
  Hypothesis MC : CalleeR6a.asan_memcpy_run6aR.
  Hypothesis UWW : A_updwinStmt.auwA_enterW.
  Hypothesis UWF : A_updwinStmt.auwA_from_win.
  Variable hb : hbufsA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation flush := (ca_flush v). Local Abbreviation ZA := (ca_fa v).
  Local Abbreviation ZF := (ca_ff v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** call_finA over the header loop: the leave runs on the head-erased record whd (fst x') 0 *)
  Lemma call_finAh : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (R : bvmap 5 word)
                            (M : word -> option byte) (flagp : Z) (g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.rfull R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.CMEMA v s c M ->
    (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4 ->
    0 < FK -> NF = FK -> CSP = FA -> sp < 2 ^ 47 ->
    0 < ZA -> 0 < ZF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c = 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c = NI - 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c = NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkpA v RNG flagp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hfit g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
    (* read through the body's frame, the final record's footprint included *)
    (forall (M2 : word -> option byte) (g' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header) (put1 : Z),
       put1 <= NO -> (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g x) ->
       (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallAh.bodyXAH v hb g' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) put1 (bv_unsigned x) -> M2 x = M x) ->
       (forall x, M x <> None -> M2 x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkfA v M2 flagp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M2) ->
    (* rH: the heap fact read through the entry's change and the header loop's frame *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallAh.hpkAH v HPS hb RNG M g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) ->
    (* the model's facts at the loop's stop, on the head-erased record *)
    (let '(stop, x') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.inf_loop_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v), g) in
     stop = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0)) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.lv_bndA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0))
     /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LvR3a.needvA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0)) = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallG.uw_preA v RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0))) ->
    (let '(stop, x') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.inf_loop_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v), g) in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x')) <= NO) ->
    let '(stop, x') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.inf_loop_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v), g) in
    let '(wf, rcf) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallG.finA v stop (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0) in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG
      (fun ms' => exists (R' : bvmap 5 word) (M' : word -> option byte),
         ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 1))) (-2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv7a.lv_memEF M' NF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) flagp) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0))
         /\ (forall rc0, stop = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SRet rc0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (fst x')) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x')))
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMANS v wf M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (rcf mod 2 ^ 64)
         /\ (forall q o, In (q, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' (Z_to_bv 5 q) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 q))
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4
         /\ (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallAh.bodyXAH v hb (snd x') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))) (bv_unsigned x) ->
                              ~ (WB <= bv_unsigned x < WB + WN) -> M' x = M x)
         /\ (forall x, M x <> None -> M' x <> None)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkfA v M' flagp
         /\ (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallAh.bodyXAH0 v hb (snd x') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))) (bv_unsigned x) ->
                              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.scr_keepA v (bv_unsigned x) -> ~ (WB <= bv_unsigned x < WB + WN) -> M' x = M x)
         (* the record *)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (fst x')) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb (snd x') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g (snd x'))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.en_SMRET) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom).
  Proof using ADLER C CRC HDN LOOPHTH MC UWF UWW.
    intros RNG s c R M flagp g HRF FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC Hsp HZA HZF Hm Hhold
      Hbits Hni Hno Hai Hao HX HP FKP HC HF HR KEEP HPK MODEL PUTB.
    pose proof (call_stopAh v C HPS LOOPHTH HDN hb RNG s c R M g FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC
                  HZA HZF Hm Hhold Hbits Hni Hno Hai Hao HX HP HC HF HR
                  (fun M2 p Hp HK HG => proj2 (KEEP M2 g p Hp (fun x H => H) HK HG)) HPK) as L.
    destruct (inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g)) as [stop x'].
    destruct L as (R2 & M2 & MS2 & (HLP & HHD & HRP & HREL) & BK & GR2 & Hput & BK0).
    pose proof HLP as (_ & HLX & HLS & HLR).
    (* r1 (                 ): the final record's footprint lies in the entry's *)
    pose proof (hfpA6_hrel M2 (ca_hd v) hb g (snd x') HREL HRP) as SUBX.
    destruct (KEEP M2 (snd x') (ir_put (w_r (fst x'))) PUTB SUBX BK GR2) as (FKF2 & CKT2).
    (* the leave's and updatewindow's change sets lie inside the body's *)
    assert (SUBL : forall x, in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x ->
                   bodyXAH v hb (snd x') (ir_put (w_r (W1A s c))) (ir_put (w_r (fst x'))) x).
    { intros x Hx. unfold stk_out in Hx. cbn [app in_franges] in Hx. unfold bodyXAH. left. unfold bodyXA.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[]]]]].
      - do 4 right; left; lia.
      - do 5 right; left; exact Hx.
      - do 7 right; left; lia.
      - do 6 right; left; lia. }
    assert (KEEPL : forall M4 : word -> option byte,
              agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M2 M4 ->
              forall x : word, ~ bodyXAH v hb (snd x') (ir_put (w_r (W1A s c))) (ir_put (w_r (fst x'))) (bv_unsigned x) ->
              M4 x = M x).
    { intros M4 AG x Hx. rewrite (AG x); [exact (BK x Hx)|]. intros Hin. exact (Hx (SUBL _ Hin)). }
    assert (SUBL0 : forall x, in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x ->
                    bodyXAH0 v hb (snd x') (ir_put (w_r (W1A s c))) (ir_put (w_r (fst x'))) x).
    { intros x Hx. unfold stk_out in Hx. cbn [app in_franges] in Hx. unfold bodyXAH0. left. unfold bodyXA0.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[]]]]].
      - do 4 right; left; lia.
      - do 5 right; left; exact Hx.
      - do 7 right; left; lia.
      - do 6 right; left; lia. }
    assert (KEEPL0 : forall M4 : word -> option byte,
              agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M2 M4 ->
              forall x : word, ~ bodyXAH0 v hb (snd x') (ir_put (w_r (W1A s c))) (ir_put (w_r (fst x'))) (bv_unsigned x) ->
              scr_keepA v (bv_unsigned x) -> M4 x = M x).
    { intros M4 AG x Hx HK. rewrite (AG x); [exact (BK0 x Hx HK)|]. intros Hin. exact (Hx (SUBL0 _ Hin)). }
    (* the record across the leave's first leg *)
    assert (HRL : forall M4 : word -> option byte,
              agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M2 M4 ->
              (forall x, M2 x <> None -> M4 x <> None) -> hrepA6 M4 (ca_hd v) hb (snd x')).
    { intros M4 AG GR. exact (hrepA6_leave v C hb RNG M2 M4 g (snd x') _ HC HREL HRP AG GR (leave_F1 v C hb RNG g HC)). }
    destruct stop as [|rc0]; swap 1 2.
    - (* the loop returned: the return block *)
      cbn [finA].
      destruct (tail_retA v C RNG (W1A s c) rc0 (whd (fst x') 0) R2 M2 flagp FP HLP (eq_sym HKN) Hsp FKF2 FKP)
        as (R' & MS & D2 & D10 & Dsv & D3 & D4).
      exists (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF M2 NF (shadow_of NF) flagp) s6a_rom).
      split; [eapply mstepsF_trans; [exact MS2 | exact MS]|].
      exists R', M2. split; [reflexivity|].
      split; [exact HLX|]. split; [exact HLS|].
      split; [intros rc1 _; destruct HLR as (_ & _ & _ & HNO); exact HNO|].
      split; [exact (proj1 HLP)|]. split; [exact D2|]. split; [rewrite zw_mod; exact D10|]. split; [exact Dsv|].
      split; [exact D3|]. split; [exact D4|].
      split; [intros x Hx _; exact (BK x Hx)|]. split; [exact GR2|]. split; [exact FKF2|].
      split; [intros x Hx HK _; exact (BK0 x Hx HK)|].
      split; [exact HHD|]. split; [exact HRP | exact HREL].
    - (* the loop left *)
      destruct (MODEL eq_refl HLX HLS) as (B & UWP).
      destruct x' as [[s1' c1 r1] g''].
      unfold whd in *. cbn [fst snd w_s w_c w_r] in *.
      set (s1 := iset_head s1' 0) in *.
      cbn [finA w_s w_c w_r slA clA].
      destruct (needvA v s1 r1) eqn:NV.
      + (* updatewindow, the window set *)
        pose proof (UWP eq_refl) as UP. unfold uw_preA, slA, clA in UP. cbn [w_s w_c w_r] in UP.
        destruct UP as (W0 & W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12 & W13).
        destruct (tail_uwA v C ADLER CRC RNG (W1A s c) s1 c1 r1 R2 M2 FP HLP CKT2 B NV)
          as (R3 & M4 & rt & MS3 & HM4 & AG4 & GR4 & U1 & U2 & U10 & U11 & U12 & U8 & U9 & U18 & U21 & U24 & U27
              & U19 & U26 & U3 & U4).
        pose proof (HRL M4 AG4 GR4) as HR4.
        pose proof (msteps_rfull s6a_segs _ _ (mstepsF_msteps s6a_segs RNG _ _ (mstepsF_trans _ _ _ _ _ MS2 MS3)) HRF)
          as HR3. cbn [ms_regs mkst] in HR3.
        destruct HR3 as (y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18
                         & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ER3).
        subst R3.
        destruct (BridgeKit.getr_mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23
                    y24 y25 y26 y27 y28 y29 y30 y31)
          as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19
              & g20 & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
        rewrite g1 in U1. rewrite g2 in U2. rewrite g10 in U10. rewrite g11 in U11. rewrite g12 in U12.
        rewrite g8 in U8. rewrite g9 in U9. rewrite g18 in U18. rewrite g19 in U19.
        rewrite g21 in U21. rewrite g24 in U24. rewrite g26 in U26. rewrite g27 in U27.
        (* the both image (s5, as my InflA_CallG): s4 (x20), s6 (x22), s7 (x23) and s9 (x25) are not read after the
           call *)
        subst y1 y2 y10 y11 y12 y8 y9 y18 y19 y21 y24 y26 y27.
        set (sl := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s1 r1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c1 r1) r1) in *.
        set (cl := cLA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s1 r1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c1 r1) r1) in *.
        destruct B as (Bput & Bnx & Bhv & Blo & Bn & Bout & Bhd & Bbt & Btin & Btout & Btot & Bw & Bfl & Bck & Bla & Bmd
                       & Bob & Bhv4 & Bret & Bws).
        (* run to updatewindow's entry, then uw_allA, then the leg after it *)
        pose proof (mstepsF_trans _ _ _ _ _ MS2 MS3) as MS23.
        set (copy := ir_out r1 - ir_left r1) in *.
        pose (Pk := fun ms : machine_state =>
          exists (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
            ms = MS (mkR (zw lv5_RU) (zw CSP) y3 y4 t0 t1 t2 (zw sp) (zw FA) (zw 0) a1 a2 a3 a4 a5 a6 a7
                         (zw ZP) (zw flush) y20 (zw (ir_have r1)) y22 y23 (zw (shadow_of NF)) y25
                         (zw (ir_ret r1)) (zw NF) t3 t4 t5 t6)
                    fp_regs (ret_pc (zw lv5_RU)) fp_csr None m' s6a_rom
            /\ LMEMA v (mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc sl (ic_outbuf cl) (ir_put r1) copy) cl (irset_ret r1 rt)) m'
            /\ agree_out (stk_out CSP IA_CSTK ++ [(S + 68, 28); (WB, WN)]) M4 m'
            /\ (forall x, M4 x <> None -> m' x <> None)).
        assert (E : evtF s6a_segs RNG Pk
                      (mkst (mkR (zw lv5_RU) (zw CSP) y3 y4 y5 y6 y7 (zw sp) (zw FA) (zw ZP) (zw (P0 + ir_put r1))
                                 (zw copy) y13 y14 y15 y16 y17 (zw ZP) (zw flush) y20 (zw (ir_have r1)) y22
                                 y23 (zw (shadow_of NF)) y25 (zw (ir_ret r1)) (zw NF) y28 y29 y30 y31)
                            (zw AddrAU.f_updatewindow) M4 s6a_rom)).
        { refine (uw_allA v MC UWW UWF RNG sl cl (irset_ret r1 rt) M4 fp_regs fp_csr Pk copy y3 y4 y5 y6 y7
                    (zw sp) (zw FA) y13 y14 y15 y16 y17 (zw ZP) (zw flush) y20 (zw (ir_have r1)) y22 y23
                    (zw (shadow_of NF)) y25 (zw (ir_ret r1)) (zw NF)
                    y28 y29 y30 y31 C FP HM4 W0 W1 W2 W3 W4 W5 W6 W7 W8 W9 W10 W11 W12 W13 _).
          intros m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HLM AGU GRU.
          exists m', t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6.
          split; [reflexivity|]. split; [exact HLM|]. split; [exact AGU | exact GRU]. }
        eapply evtF_cut.
        { destruct E as (ms'' & HS & HQ). exists ms''. split; [eapply mstepsF_trans; [exact MS23 | exact HS] | exact HQ]. }
        intros ms' (m' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & EMS & HLM & AGU & GRU).
        subst ms'.
        change (ret_pc (zw lv5_RU)) with (ret_pc (Z_to_bv 64 lv5_RU)).
        rewrite (ret_pc_even lv5_RU) by (unfold lv5_RU; first [lia | reflexivity]).
        (* the hbuf frame's facts at m': through the body's frame to M4, then across updatewindow's change set *)
        pose proof (KEEPL M4 AG4) as BK4.
        destruct (KEEP M4 g'' (ir_put r1) PUTB SUBX BK4 ltac:(intros x Hx; exact (GR4 x (GR2 x Hx))))
          as ((WN4 & C564 & WF4) & _).
        pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_am v C) as (Am_C & _ & Am_N & _).
        pose proof (ia_d_NC v C) as DNC. pose proof (ia_d_sS v C) as DSS. pose proof (ia_d_sW v C) as DSW.
        assert (C56' : cell s6a_segs m' (NF + 56) 8 flagp).
        { apply (cell_agree_out _ _ _ _ _ _ _ AGU); [| lia | unfold IA_NFR in CN2; lia | exact C564].
          intros y Hy Hin. unfold stk_out in Hin. cbn [app in_franges] in Hin. cbn in Hy.
          destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
          - unfold IA_NFR in DNC. lia.
          - exact (no_shadow_inS NF IA_NFR (CSP - IA_CSTK) IA_CSTK y Am_N Am_C ltac:(unfold IA_CSTK; lia)
                     ltac:(unfold IA_NFR; lia) Hin).
          - destruct (DSS y ltac:(lia)) as (_ & _ & N). apply N. unfold IA_NFR. lia.
          - destruct (DSW y Hin) as (_ & _ & N). apply N. unfold IA_NFR. lia. }
        assert (FKF' : fkfA v m' flagp).
        { split; [intros x Hx; exact (GRU x (WN4 x Hx))|]. split; [exact C56'|]. intros x Hx. exact (GRU x (WF4 x Hx)). }
        destruct (uw_ret_okA v C RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc sl (ic_outbuf cl) (ir_put r1) copy) cl r1 rt
                    (mkR (zw lv5_RU) (zw CSP) y3 y4 t0 t1 t2 (zw sp) (zw FA) (zw 0) a1 a2 a3 a4 a5 a6 a7
                         (zw ZP) (zw flush) y20 (zw (ir_have r1)) y22 y23 (zw (shadow_of NF)) y25
                         (zw (ir_ret r1)) (zw NF) t3 t4 t5 t6)
                    m' flagp FP HLM (eq_sym HKN) Hsp FKF' FKP Blo Bout (conj (proj1 Bhv) Bhv4) Bret
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
          as (R' & MS' & D2 & D10 & Dsv & D3 & D4).
        destruct (BridgeKit.getr_mkR (zw lv5_RU) (zw CSP) y3 y4 t0 t1 t2 (zw sp) (zw FA) (zw 0) a1 a2 a3 a4 a5 a6 a7
                    (zw ZP) (zw flush) y20 (zw (ir_have r1)) y22 y23 (zw (shadow_of NF)) y25
                    (zw (ir_ret r1)) (zw NF) t3 t4 t5 t6)
          as (_ & _ & h3 & h4 & _).
        rewrite g3 in U3. rewrite g4 in U4.
        exists (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF m' NF (shadow_of NF) flagp) s6a_rom).
        split; [exact MS'|].
        exists R', m'. split; [reflexivity|].
        split; [exact HLX|]. split; [exact HLS|]. split; [intros rc1 X; discriminate X|].
        split; [exists (ir_next r1), rt; cbn [wset_r w_r]; rewrite irset_next_selfA; exact HLM|]. split; [exact D2|]. split; [rewrite zw_mod; exact D10|]. split; [exact Dsv|].
        split; [rewrite D3, h3; exact U3|]. split; [rewrite D4, h4; exact U4|].
        split.
        { intros x Hx Hw. rewrite (AGU x); [exact (BK4 x Hx)|].
          intros Hin. unfold stk_out in Hin. cbn [app in_franges] in Hin. apply Hx. unfold bodyXAH. left. unfold bodyXA.
          destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
          - do 4 right; left; lia.
          - do 5 right; left; exact Hin.
          - do 6 right; left; lia.
          - exfalso; exact (Hw Hin). }
        split; [intros x Hx; exact (GRU x (GR4 x (GR2 x Hx)))|]. split; [exact FKF'|].
        split.
        { intros x Hx HK Hw. rewrite (AGU x); [exact (KEEPL0 M4 AG4 x Hx HK)|].
          intros Hin. unfold stk_out in Hin. cbn [app in_franges] in Hin. apply Hx. unfold bodyXAH0. left. unfold bodyXA0.
          destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
          * do 4 right; left; lia.
          * do 5 right; left; exact Hin.
          * do 6 right; left; lia.
          * exfalso; exact (Hw Hin). }
        split; [exact HHD|].
        split; [exact (hrepA6_leave v C hb RNG M4 m' g g'' _ HC HREL HR4 AGU GRU (leave_F2 v C hb RNG g HC))
               | exact HREL].
      + (* no updatewindow: the skip *)
        destruct (tail_skipA v C ADLER CRC RNG (W1A s c) s1 c1 r1 R2 M2 flagp FP HLP (eq_sym HKN) Hsp CKT2 FKF2 FKP B NV)
          as (R' & M4 & rt & MS4 & D2 & D10 & Dsv & D3 & D4 & HM4 & AG4 & GR4).
        pose proof (KEEPL M4 AG4) as BK4.
        destruct (KEEP M4 g'' (ir_put r1) PUTB SUBX BK4 ltac:(intros x Hx; exact (GR4 x (GR2 x Hx)))) as (FKF4 & _).
        exists (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF M4 NF (shadow_of NF) flagp) s6a_rom).
        split; [eapply mstepsF_trans; [exact MS2 | exact MS4]|].
        exists R', M4. split; [reflexivity|].
        split; [exact HLX|]. split; [exact HLS|]. split; [intros rc1 X; discriminate X|].
        split; [exists (ir_next r1), rt; cbn [wset_r w_r]; rewrite irset_next_selfA; exact HM4|]. split; [exact D2|]. split; [rewrite zw_mod; exact D10|]. split; [exact Dsv|].
        split; [exact D3|]. split; [exact D4|].
        split; [intros x Hx _; exact (BK4 x Hx)|].
        split; [intros x Hx; exact (GR4 x (GR2 x Hx))|]. split; [exact FKF4|].
        split; [intros x Hx HK _; exact (KEEPL0 M4 AG4 x Hx HK)|].
        split; [exact HHD|]. split; [exact (HRL M4 AG4 GR4) | exact HREL].
  Qed.
End CallGh.
End FXG.
