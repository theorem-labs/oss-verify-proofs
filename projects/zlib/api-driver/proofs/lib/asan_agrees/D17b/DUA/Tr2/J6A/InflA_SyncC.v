(*                    zlib 1.4 edition of the      tree's InflA_SyncC (driver dsl-ASan image): the 1.4 entry registers and my 1.4 InflA_SyncB / InflA_LvR8a.               *)
(* inflate() on ASan, case S (g-residue,           ): the whole call from __asan_stack_malloc_0's return for a SYNC
   entry on the fake-frame path: InflA_SyncB.ia_entry_sync to the return block (s11 = Z_STREAM_ERROR), then
   InflA_LvR8a.lv_T7A_fake (the fake frame released, a0 = Z_STREAM_ERROR). The fake frame's facts the return block
   reads come through the entry's frame (bodyXA at put 0, as InflA_CallG's read-through premise). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMemS6a InflA_Lv7a InflA_LvR8a InflA_En1a InflA_En5a InflA_En6a InflA_CallB InflA_CallF InflA_SyncB.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section CallS.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation ZA := (ca_fa v). Local Abbreviation ZF := (ca_ff v). Local Abbreviation flush := (ca_flush v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** the entry's change set lies inside the body's (at put 0 to 0) *)
  Lemma en_bodyA : forall (M M' : word -> option byte), agree_out (en_F v ++ [(S + 8, 4)]) M M' ->
    forall x : word, ~ bodyXA v 0 0 (bv_unsigned x) -> M' x = M x.
  Proof.
    intros M M' HA x Hx. apply HA. unfold en_F. cbn [app in_franges]. intros H. unfold bodyXA in Hx.
    destruct H as [H|[H|[H|[H|[H|[]]]]]]; apply Hx.
    - left; lia.
    - right; left; exact H.
    - do 3 right; left; exact H.
    - do 4 right; left; lia.
    - do 6 right; left; lia.
  Qed.

  (** the same for bodyXA0 (InflA_CallF r4), the keep clause's set *)
  Lemma en_body0A : forall (M M' : word -> option byte), agree_out (en_F v ++ [(S + 8, 4)]) M M' ->
    forall x : word, ~ bodyXA0 v 0 0 (bv_unsigned x) -> M' x = M x.
  Proof.
    intros M M' HA x Hx. apply HA. unfold en_F. cbn [app in_franges]. intros H. unfold bodyXA0 in Hx.
    destruct H as [H|[H|[H|[H|[H|[]]]]]]; apply Hx.
    - left; lia.
    - right; left; exact H.
    - do 3 right; left; exact H.
    - do 4 right; left; lia.
    - do 6 right; left; lia.
  Qed.

  Lemma call_syncA : forall (RNG : footprint) (s : inflate_state) (c : icall) (R : bvmap 5 word)
                            (M : word -> option byte) (flagp : Z),
    IAFP v RNG -> CMEMA v s c M ->
    (forall r o, In (r, o) ia_saved -> cell s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
    (* zlib 1.4 (                 ): flush in s6 (x22), SHB in s5 (x21) *)
    getr R 2 = zw FA -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 22 = zw flush ->
    getr R 21 = zw SHB -> getr R 10 = zw FK -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->
    0 < FK -> NF = FK -> CSP = FA -> sp < 2 ^ 47 ->
    0 < ZA -> 0 < ZF -> is_mode s = SYNC -> 0 <= is_hold s < 2 ^ 64 -> 0 <= is_bits s < 64 ->
    ic_next_in c = 4 -> ic_next_out c = 0 -> ic_avail_in c = NI - 4 -> ic_avail_out c = NO ->
    fkpA v RNG flagp ->
    (* read through the entry's frame *)
    (forall (M2 : word -> option byte),
       (forall x : word, ~ bodyXA v 0 0 (bv_unsigned x) -> M2 x = M x) ->
       (forall x, M x <> None -> M2 x <> None) -> fkfA v M2 flagp) ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom)
        (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF M' NF (shadow_of NF) flagp) s6a_rom)
      /\ LMEMA v (W1A s c) M'
      /\ getr R' 2 = zw sp /\ getr R' 10 = zw (Z_STREAM_ERROR mod 2 ^ 64)
      /\ (forall q o, In (q, o) ia_saved -> getr R' (Z_to_bv 5 q) = getr R0 (Z_to_bv 5 q))
      /\ getr R' 3 = getr R0 3 /\ getr R' 4 = getr R0 4
      /\ agree_out (en_F v ++ [(S + 8, 4)]) M M' /\ (forall x, M x <> None -> M' x <> None)
      /\ fkfA v M' flagp.
  Proof.
    intros RNG s c R M flagp FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC Hsp HZA HZF Hm Hhold Hbits
      Hni Hno Hai Hao FKP KEEP.
    destruct (ia_entry_sync v RNG s c R M C FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4
                (or_intror (conj HK0 (conj HKN HKC))) HZA HZF Hm Hhold Hbits Hni Hno Hai Hao)
      as (R1 & M1 & MS1 & HM1 & H8 & H24 & H25 & H10 & H23 & H3 & H4 & AG1 & GR1).
    pose proof (KEEP M1 (en_bodyA M M1 AG1) GR1) as FKF.
    pose proof FKF as (WNs & C56 & WF).
    pose proof FKP as (Hfl & DFS & DFN & AmL & Rfl).
    destruct (lv_T7A_fake v RNG _ _ _ R1 M1 (Z_STREAM_ERROR mod 2 ^ 64) flagp C FP HM1 (eq_sym HKN) Hsp WNs C56 Hfl
                DFS DFN AmL WF Rfl H8 H24 H25 H10 ltac:(rewrite zw_mod; exact H23)
                ltac:(apply Z.mod_pos_bound; lia))
      as (R' & MS & B2 & B10 & Bsv & BF).
    exists R', M1. split; [eapply mstepsF_trans; [exact MS1 | exact MS]|].
    split; [exact HM1|]. split; [exact B2|]. split; [exact B10|]. split; [exact Bsv|].
    split; [rewrite (BF 3%bv eq_refl); exact H3|]. split; [rewrite (BF 4%bv eq_refl); exact H4|].
    split; [exact AG1|]. split; [exact GR1 | exact FKF].
  Qed.
End CallS.
End FXG.
